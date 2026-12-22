module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-!
# Constant-Coefficient Polynomial Differential Operators on the Real Line

This module develops constant-coefficient polynomial differential operators `Polynomial.evalDiffOp`
acting on complex-valued functions `f : ℝ → ℂ` of a real variable under standard Lean axioms:

1. **Definition and linearity**: `Polynomial.evalDiffOp Q f p` applies a complex polynomial `Q(D)`
   in the real derivative `D = d/dp` to `f : ℝ → ℂ` at `p : ℝ`. We establish its `@[simp]`
   evaluation rules on `0`, `1`, `C c`, `X`, `P + Q`, and `c • Q`, together with scalar linearity
   in the function argument (`Polynomial.evalDiffOp_const_mul`).
2. **Operator composition and exponential eigenfunctions**: `Polynomial.evalDiffOp_mul` proves
   `(P * Q)(D) f = P(D) (Q(D) f)` for smooth functions `ContDiff ℝ ⊤ f`, and
   `Polynomial.evalDiffOp_cexp` proves `Q(D) (t ↦ exp (c * t)) p = Q.eval c * exp (c * p)`.
3. **Differentiation under parametric exponential integrals and filter limits**:
   `Polynomial.evalDiffOp_intervalIntegral_cexp` and `Polynomial.evalDiffOp_integral_cexp` push
   `Q(D)` inside finite-interval Laplace/Fourier integrals and real-line Fourier integrals with
   rapidly decaying weights, and `Polynomial.tendsto_evalDiffOp_of_natDegree_le` passes limits
   through `evalDiffOp` under a uniform degree bound.
4. **Concrete witnesses**: explicit checks on `Q = X ^ 2 + 1` applied to `exp (c * t)` and on the
   factorization `(X - 1)(X + 1) = X ^ 2 - 1`.

## Main declarations

* `Polynomial.evalDiffOp`, `Polynomial.evalDiffOp_def`: constant-coefficient polynomial
  differential operator `Q(d/dp)` on `ℝ → ℂ`.
* `Polynomial.evalDiffOp_zero`, `Polynomial.evalDiffOp_one`, `Polynomial.evalDiffOp_C`,
  `Polynomial.evalDiffOp_X`, `Polynomial.evalDiffOp_add`, `Polynomial.evalDiffOp_smul`,
  `Polynomial.evalDiffOp_const_mul`: algebraic and scalar linearity rules for `evalDiffOp`.
* `Polynomial.evalDiffOp_mul`: operator composition `(P * Q)(D) f = P(D) (Q(D) f)` for
  `ContDiff ℝ ⊤ f`.
* `Polynomial.evalDiffOp_cexp`: action on complex exponentials `t ↦ exp (c * t)`.
* `Polynomial.evalDiffOp_intervalIntegral_cexp`: differentiation under a finite interval
  integral `∫ x in a..b, exp (c * x * t) * g x`.
* `Polynomial.evalDiffOp_integral_cexp`: differentiation under a real-line integral
  `∫ x', exp (c * x' * t) * g x'` for `c.re = 0` and rapidly decaying `g`.
* `Polynomial.tendsto_evalDiffOp_of_natDegree_le`: filter convergence of `evalDiffOp (P t) (f t) p`
  when `(P t).natDegree ≤ d` eventually.
* `Polynomial.evalDiffOp_witness_cexp`, `Polynomial.evalDiffOp_witness_mul`: concrete witnesses.

## Source correspondence

* Hörmander, *The Analysis of Linear Partial Differential Operators II*, Springer (1983),
  Chapter X (constant-coefficient differential operators and Fourier–Laplace integrals).

## References

* S. M. Nagiyev, A. M. Jafarova, E. I. Jafarov, *The Wigner function of a semiconfined harmonic
  oscillator model with a position-dependent effective mass*, arXiv:2302.12673 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Nat Topology ContDiff Interval

namespace Polynomial

/-! ### 1. Definition, Algebraic Rules, and Operator Composition -/

/-- Evaluation of the constant-coefficient polynomial differential operator `Q(d/dp)` on a
function `f : ℝ → ℂ` at `p : ℝ`. -/
def evalDiffOp (Q : ℂ[X]) (f : ℝ → ℂ) (p : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * iteratedDeriv j f p

/-- Definitional expansion of `Polynomial.evalDiffOp`. -/
theorem evalDiffOp_def (Q : ℂ[X]) (f : ℝ → ℂ) (p : ℝ) :
    evalDiffOp Q f p =
      ∑ j ∈ Finset.range (Q.natDegree + 1), Q.coeff j * iteratedDeriv j f p := by
  rfl

private lemma evalDiffOp_eq_sum_range_of_le {Q : ℂ[X]} {N : ℕ} (hQ : Q.natDegree ≤ N)
    (f : ℝ → ℂ) (p : ℝ) :
    evalDiffOp Q f p = ∑ j ∈ Finset.range (N + 1), Q.coeff j * iteratedDeriv j f p := by
  rw [evalDiffOp_def]
  refine sum_subset (range_mono (Nat.succ_le_succ hQ)) fun j hj hjn ↦ ?_
  rw [mem_range] at hj hjn
  rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

/-- The zero differential operator evaluates to `0`. -/
@[simp]
theorem evalDiffOp_zero (f : ℝ → ℂ) (p : ℝ) : evalDiffOp 0 f p = 0 := by
  simp [evalDiffOp_def]

/-- The identity differential operator `1` evaluates to `f p`. -/
@[simp]
theorem evalDiffOp_one (f : ℝ → ℂ) (p : ℝ) : evalDiffOp 1 f p = f p := by
  simp [evalDiffOp_def]

/-- A constant differential operator `C c` multiplies `f p` by `c`. -/
@[simp]
theorem evalDiffOp_C (c : ℂ) (f : ℝ → ℂ) (p : ℝ) : evalDiffOp (C c) f p = c * f p := by
  simp [evalDiffOp_def]

/-- The differentiation operator `X` evaluates to `deriv f p`. -/
@[simp]
theorem evalDiffOp_X (f : ℝ → ℂ) (p : ℝ) : evalDiffOp X f p = deriv f p := by
  rw [evalDiffOp_def, natDegree_X, sum_range_succ, range_one, sum_singleton]
  simp

/-- Additivity of `evalDiffOp` in the polynomial symbol. -/
@[simp]
theorem evalDiffOp_add (P Q : ℂ[X]) (f : ℝ → ℂ) (p : ℝ) :
    evalDiffOp (P + Q) f p = evalDiffOp P f p + evalDiffOp Q f p := by
  let N := max P.natDegree Q.natDegree
  have hsum_deg : (P + Q).natDegree ≤ N := natDegree_add_le P Q
  rw [evalDiffOp_eq_sum_range_of_le hsum_deg,
    evalDiffOp_eq_sum_range_of_le (le_max_left _ _),
    evalDiffOp_eq_sum_range_of_le (le_max_right _ _), ← sum_add_distrib]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [coeff_add, add_mul]

/-- Scalar homogeneity of `evalDiffOp` in the polynomial symbol. -/
@[simp]
theorem evalDiffOp_smul (c : ℂ) (Q : ℂ[X]) (f : ℝ → ℂ) (p : ℝ) :
    evalDiffOp (c • Q) f p = c * evalDiffOp Q f p := by
  rw [evalDiffOp_eq_sum_range_of_le (natDegree_smul_le c Q), evalDiffOp_def, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul, mul_assoc]

/-- Scalar homogeneity of `evalDiffOp` in the function argument:
`evalDiffOp Q (fun t ↦ a * f t) p = a * evalDiffOp Q f p`. -/
theorem evalDiffOp_const_mul (Q : ℂ[X]) (a : ℂ) (f : ℝ → ℂ) (p : ℝ) :
    evalDiffOp Q (fun t ↦ a * f t) p = a * evalDiffOp Q f p := by
  rw [evalDiffOp_def, evalDiffOp_def, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have hderiv : iteratedDeriv j (fun t : ℝ ↦ a * f t) p = a * iteratedDeriv j f p := by
    simpa only [Pi.smul_def, smul_eq_mul] using iteratedDeriv_const_smul_field a f (x := p) (n := j)
  rw [hderiv]
  ring

private lemma evalDiffOp_mul_X (Q : ℂ[X]) (f : ℝ → ℂ) (p : ℝ) :
    evalDiffOp (Q * X) f p = evalDiffOp Q (deriv f) p := by
  have hdeg : (Q * X).natDegree ≤ Q.natDegree + 1 := natDegree_mul_le.trans (by simp)
  rw [evalDiffOp_eq_sum_range_of_le hdeg, sum_range_succ',
    coeff_mul_X_zero, zero_mul, add_zero, evalDiffOp_def]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [coeff_mul_X, iteratedDeriv_succ']

private lemma deriv_evalDiffOp {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (Q : ℂ[X]) (p : ℝ) :
    deriv (evalDiffOp Q f) p = evalDiffOp (Q * X) f p := by
  have hhas : HasDerivAt (fun y : ℝ ↦ ∑ j ∈ range (Q.natDegree + 1),
        Q.coeff j * iteratedDeriv j f y)
      (∑ j ∈ range (Q.natDegree + 1), Q.coeff j * iteratedDeriv (j + 1) f p) p := by
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have hdiff : DifferentiableAt ℝ (iteratedDeriv j f) p :=
      (hf.differentiable_iteratedDeriv j (by simp)) p
    simpa [iteratedDeriv_succ] using (hdiff.hasDerivAt.const_mul (Q.coeff j))
  have hfun : (fun y : ℝ ↦ ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * iteratedDeriv j f y) =
      evalDiffOp Q f := rfl
  rw [hfun] at hhas
  rw [hhas.deriv, evalDiffOp_mul_X, evalDiffOp_def]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_succ']

/-- Operator composition law `(P * Q)(d/dp) f = P(d/dp) (Q(d/dp) f)` for smooth functions
`f : ℝ → ℂ`. -/
theorem evalDiffOp_mul {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (P Q : ℂ[X]) (p : ℝ) :
    evalDiffOp (P * Q) f p = evalDiffOp P (evalDiffOp Q f) p := by
  induction P using Polynomial.induction_on generalizing Q with
  | C a =>
    rw [← smul_eq_C_mul, evalDiffOp_smul, evalDiffOp_C]
  | add P₁ P₂ ih₁ ih₂ =>
    rw [add_mul, evalDiffOp_add, ih₁ Q, ih₂ Q, evalDiffOp_add]
  | monomial n a ih =>
    have hfun : evalDiffOp (Q * X) f = deriv (evalDiffOp Q f) := by
      ext y
      exact (deriv_evalDiffOp hf Q y).symm
    calc evalDiffOp (C a * X ^ (n + 1) * Q) f p
        = evalDiffOp (C a * X ^ n * X * Q) f p := by
          congr 1; rw [pow_succ]; ring
      _ = evalDiffOp (C a * X ^ n * (Q * X)) f p := by congr 1; ring
      _ = evalDiffOp (C a * X ^ n) (evalDiffOp (Q * X) f) p := ih (Q * X)
      _ = evalDiffOp (C a * X ^ n) (deriv (evalDiffOp Q f)) p := by rw [hfun]
      _ = evalDiffOp (C a * X ^ n * X) (evalDiffOp Q f) p := (evalDiffOp_mul_X _ _ _).symm
      _ = evalDiffOp (C a * X ^ (n + 1)) (evalDiffOp Q f) p := by
          congr 1; rw [pow_succ]; ring

private lemma iteratedDeriv_cexp_const_mul_ofReal (c : ℂ) (n : ℕ) (t : ℝ) :
    iteratedDeriv n (fun w : ℝ ↦ Complex.exp (c * (w : ℂ))) t =
      c ^ n * Complex.exp (c * (t : ℂ)) := by
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    have hfun : (iteratedDeriv n fun w : ℝ ↦ Complex.exp (c * (w : ℂ))) =
        fun w : ℝ ↦ c ^ n * Complex.exp (c * (w : ℂ)) := by
      ext w
      exact ih w
    have hd : HasDerivAt (fun w : ℝ ↦ c ^ n * Complex.exp (c * (w : ℂ)))
        (c ^ n * (Complex.exp (c * (t : ℂ)) * c)) t := by
      have h1 : HasDerivAt (fun w : ℝ ↦ c * (w : ℂ)) c t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
      exact h1.cexp.const_mul (c ^ n)
    rw [iteratedDeriv_succ, hfun, hd.deriv, pow_succ]
    ring

/-- Exponential eigenfunction identity:
`evalDiffOp Q (fun t ↦ exp (c * t)) p = Q.eval c * exp (c * p)`. -/
theorem evalDiffOp_cexp (Q : ℂ[X]) (c : ℂ) (p : ℝ) :
    evalDiffOp Q (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) p =
      Q.eval c * Complex.exp (c * (p : ℂ)) := by
  rw [evalDiffOp_def, eval_eq_sum_range, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [iteratedDeriv_cexp_const_mul_ofReal]
  ring

/-! ### 2. Parametric Exponential Integrals and Filter Limits -/

private lemma hasDerivAt_cexp_mul_ofReal (c : ℂ) (x t : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Complex.exp (c * (x : ℂ) * (w : ℂ)))
      (c * (x : ℂ) * Complex.exp (c * (x : ℂ) * (t : ℂ))) t := by
  have h1 : HasDerivAt (fun w : ℝ ↦ c * (x : ℂ) * (w : ℂ)) (c * (x : ℂ)) t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (c * (x : ℂ))
  simpa [mul_comm] using h1.cexp

private lemma iteratedDeriv_intervalIntegral_cexp_aux (c : ℂ) {a b : ℝ} {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume a b) (j : ℕ) (p : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ ∫ x in a..b, Complex.exp (c * (x : ℂ) * (t : ℂ)) * g x) p =
      ∫ x in a..b, (c * (x : ℂ)) ^ j * Complex.exp (c * (x : ℂ) * (p : ℂ)) * g x := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    have hfun : iteratedDeriv j
        (fun t : ℝ ↦ ∫ x in a..b, Complex.exp (c * (x : ℂ) * (t : ℂ)) * g x) =
        fun t : ℝ ↦ ∫ x in a..b, (c * (x : ℂ)) ^ j *
          Complex.exp (c * (x : ℂ) * (t : ℂ)) * g x := by
      ext t
      exact ih t
    rw [iteratedDeriv_succ, hfun]
    let M : ℝ := max |a| |b|
    let C : ℝ := ‖c‖ ^ (j + 1) * M ^ (j + 1) * Real.exp (‖c‖ * M * (|p| + 1))
    have hcont : ∀ (k : ℕ) (q : ℝ), Continuous fun x : ℝ ↦
        (c * (x : ℂ)) ^ k * Complex.exp (c * (x : ℂ) * (q : ℂ)) := fun k q ↦ by fun_prop
    have hint : ∀ (k : ℕ) (q : ℝ), IntervalIntegrable (fun x : ℝ ↦
        (c * (x : ℂ)) ^ k * Complex.exp (c * (x : ℂ) * (q : ℂ)) * g x) volume a b := by
      intro k q
      simpa only [mul_assoc] using hg.continuousOn_mul (hcont k q).continuousOn
    have hF_meas : ∀ᶠ (q : ℝ) in 𝓝 p, AEStronglyMeasurable (fun x : ℝ ↦
        (c * (x : ℂ)) ^ j * Complex.exp (c * (x : ℂ) * (q : ℂ)) * g x)
        (volume.restrict (Ι a b)) :=
      Filter.Eventually.of_forall fun q ↦
        (intervalIntegrable_iff.mp (hint j q)).aestronglyMeasurable
    have hbound : ∀ᵐ (x : ℝ) ∂volume, x ∈ Ι a b → ∀ (q : ℝ), q ∈ Metric.ball p 1 →
        ‖(c * (x : ℂ)) ^ (j + 1) * Complex.exp (c * (x : ℂ) * (q : ℂ)) * g x‖ ≤
          C * ‖g x‖ := by
      refine Filter.Eventually.of_forall fun (x : ℝ) hx (q : ℝ) hq ↦ ?_
      have hx_uIcc : x ∈ Set.uIcc a b := Set.uIoc_subset_uIcc hx
      have hxM : |x| ≤ M := by
        rw [abs_le]
        have h1 : -M ≤ min a b := le_min
          ((neg_le_neg (le_max_left |a| |b|)).trans (neg_abs_le a))
          ((neg_le_neg (le_max_right |a| |b|)).trans (neg_abs_le b))
        have h2 : max a b ≤ M := max_le
          ((le_abs_self a).trans (le_max_left |a| |b|))
          ((le_abs_self b).trans (le_max_right |a| |b|))
        exact ⟨h1.trans hx_uIcc.1, hx_uIcc.2.trans h2⟩
      have hq_bd : |q| ≤ |p| + 1 := by
        have := Metric.mem_ball.mp hq
        rw [Real.dist_eq] at this
        linarith [abs_sub_abs_le_abs_sub q p]
      have hM0 : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
      have hexp : ‖Complex.exp (c * (x : ℂ) * (q : ℂ))‖ ≤
          Real.exp (‖c‖ * M * (|p| + 1)) := by
        rw [Complex.norm_exp]
        refine Real.exp_le_exp.mpr ?_
        calc (c * (x : ℂ) * (q : ℂ)).re
            ≤ ‖c * (x : ℂ) * (q : ℂ)‖ := Complex.re_le_norm _
          _ = ‖c‖ * |x| * |q| := by
              rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ ‖c‖ * M * (|p| + 1) := by gcongr
      have hpow : ‖(c * (x : ℂ)) ^ (j + 1)‖ ≤ ‖c‖ ^ (j + 1) * M ^ (j + 1) := by
        rw [norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
        gcongr
      calc ‖(c * (x : ℂ)) ^ (j + 1) * Complex.exp (c * (x : ℂ) * (q : ℂ)) * g x‖
          = ‖(c * (x : ℂ)) ^ (j + 1)‖ * ‖Complex.exp (c * (x : ℂ) * (q : ℂ))‖ * ‖g x‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ (‖c‖ ^ (j + 1) * M ^ (j + 1)) * Real.exp (‖c‖ * M * (|p| + 1)) * ‖g x‖ := by
            gcongr
        _ = C * ‖g x‖ := by rfl
    have hdiff : ∀ᵐ (x : ℝ) ∂volume, x ∈ Ι a b → ∀ (q : ℝ), q ∈ Metric.ball p 1 →
        HasDerivAt (fun w : ℝ ↦ (c * (x : ℂ)) ^ j * Complex.exp (c * (x : ℂ) * (w : ℂ)) * g x)
          ((c * (x : ℂ)) ^ (j + 1) * Complex.exp (c * (x : ℂ) * (q : ℂ)) * g x) q := by
      refine Filter.Eventually.of_forall fun (x : ℝ) _ (q : ℝ) _ ↦ ?_
      have hd := ((hasDerivAt_cexp_mul_ofReal c x q).const_mul ((c * (x : ℂ)) ^ j)).mul_const (g x)
      refine hd.congr_deriv ?_
      rw [pow_succ]
      ring
    have hderiv := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (𝕜 := ℝ) (μ := volume) (a := a) (b := b)
      (F := fun (w : ℝ) (x : ℝ) ↦ (c * (x : ℂ)) ^ j * Complex.exp (c * (x : ℂ) * (w : ℂ)) * g x)
      (F' := fun (w : ℝ) (x : ℝ) ↦
        (c * (x : ℂ)) ^ (j + 1) * Complex.exp (c * (x : ℂ) * (w : ℂ)) * g x)
      (bound := fun x ↦ C * ‖g x‖)
      (Metric.ball_mem_nhds p zero_lt_one)
      hF_meas (hint j p) (intervalIntegrable_iff.mp (hint (j + 1) p)).aestronglyMeasurable
      hbound (hg.norm.const_mul C) hdiff
    exact hderiv.2.deriv

/-- Differentiation of a finite-interval Fourier/Laplace integral by `evalDiffOp`:
`evalDiffOp Q (fun t ↦ ∫ x in a..b, exp (c * x * t) * g x) p =
∫ x in a..b, Q.eval (c * x) * exp (c * x * p) * g x`. -/
theorem evalDiffOp_intervalIntegral_cexp (Q : ℂ[X]) (c : ℂ) {a b : ℝ} {g : ℝ → ℂ}
    (hg : IntervalIntegrable g volume a b) (p : ℝ) :
    evalDiffOp Q (fun t : ℝ ↦ ∫ x in a..b, Complex.exp (c * (x : ℂ) * (t : ℂ)) * g x) p =
      ∫ x in a..b, Q.eval (c * (x : ℂ)) * Complex.exp (c * (x : ℂ) * (p : ℂ)) * g x := by
  have hterm : ∀ j ∈ range (Q.natDegree + 1), IntervalIntegrable (fun x : ℝ ↦
      Q.coeff j * ((c * (x : ℂ)) ^ j * Complex.exp (c * (x : ℂ) * (p : ℂ)) * g x))
      volume a b := by
    intro j _
    have hcont : Continuous fun x : ℝ ↦
        Q.coeff j * (c * (x : ℂ)) ^ j * Complex.exp (c * (x : ℂ) * (p : ℂ)) := by fun_prop
    have hint := hg.continuousOn_mul hcont.continuousOn
    refine hint.congr fun x _ ↦ ?_
    ring
  rw [evalDiffOp_def]
  calc ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * iteratedDeriv j
        (fun t : ℝ ↦ ∫ x in a..b, Complex.exp (c * (x : ℂ) * (t : ℂ)) * g x) p
      = ∑ j ∈ range (Q.natDegree + 1),
          Q.coeff j * ∫ x in a..b, (c * (x : ℂ)) ^ j *
            Complex.exp (c * (x : ℂ) * (p : ℂ)) * g x := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [iteratedDeriv_intervalIntegral_cexp_aux c hg j p]
    _ = ∑ j ∈ range (Q.natDegree + 1), ∫ x in a..b,
          Q.coeff j * ((c * (x : ℂ)) ^ j * Complex.exp (c * (x : ℂ) * (p : ℂ)) * g x) := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← intervalIntegral.integral_const_mul]
    _ = ∫ x in a..b, ∑ j ∈ range (Q.natDegree + 1),
          Q.coeff j * ((c * (x : ℂ)) ^ j * Complex.exp (c * (x : ℂ) * (p : ℂ)) * g x) :=
        (intervalIntegral.integral_finsetSum hterm).symm
    _ = ∫ x in a..b, Q.eval (c * (x : ℂ)) * Complex.exp (c * (x : ℂ) * (p : ℂ)) * g x := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [eval_eq_sum_range, sum_mul, sum_mul]
        refine sum_congr rfl fun j _ ↦ by ring

private lemma norm_cexp_mul_ofReal_eq_one {c : ℂ} (hc : c.re = 0) (x t : ℝ) :
    ‖Complex.exp (c * (x : ℂ) * (t : ℂ))‖ = 1 := by
  rw [Complex.norm_exp]
  have hre : (c * (x : ℂ) * (t : ℂ)).re = 0 := by
    simp [Complex.mul_re, hc]
  rw [hre, Real.exp_zero]

private lemma integrable_cexp_mul_pow_mul {c : ℂ} (hc : c.re = 0) {g : ℝ → ℂ}
    (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ k : ℕ, Integrable (fun x' : ℝ ↦ ‖x'‖ ^ k * ‖g x'‖)) (j : ℕ) (p : ℝ) :
    Integrable fun x' : ℝ ↦
      (c * (x' : ℂ)) ^ j * Complex.exp (c * (x' : ℂ) * (p : ℂ)) * g x' := by
  have hcont : Continuous fun x' : ℝ ↦
      (c * (x' : ℂ)) ^ j * Complex.exp (c * (x' : ℂ) * (p : ℂ)) := by fun_prop
  have hmeas : AEStronglyMeasurable (fun x' : ℝ ↦
      (c * (x' : ℂ)) ^ j * Complex.exp (c * (x' : ℂ) * (p : ℂ)) * g x') volume :=
    hcont.aestronglyMeasurable.mul hgm
  refine ((hg j).const_mul (‖c‖ ^ j)).mono' hmeas (Filter.Eventually.of_forall fun x' ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real,
    norm_cexp_mul_ofReal_eq_one hc x' p, mul_one, mul_pow, mul_assoc]

private lemma iteratedDeriv_integral_cexp_aux {c : ℂ} (hc : c.re = 0) {g : ℝ → ℂ}
    (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ k : ℕ, Integrable (fun x' : ℝ ↦ ‖x'‖ ^ k * ‖g x'‖)) (j : ℕ) (p : ℝ) :
    iteratedDeriv j (fun t : ℝ ↦ ∫ x' : ℝ, Complex.exp (c * (x' : ℂ) * (t : ℂ)) * g x') p =
      ∫ x' : ℝ, (c * (x' : ℂ)) ^ j * Complex.exp (c * (x' : ℂ) * (p : ℂ)) * g x' := by
  induction j generalizing p with
  | zero => simp
  | succ j ih =>
    have hfun : iteratedDeriv j
        (fun t : ℝ ↦ ∫ x' : ℝ, Complex.exp (c * (x' : ℂ) * (t : ℂ)) * g x') =
        fun t : ℝ ↦ ∫ x' : ℝ, (c * (x' : ℂ)) ^ j *
          Complex.exp (c * (x' : ℂ) * (t : ℂ)) * g x' := by
      ext t
      exact ih t
    rw [iteratedDeriv_succ, hfun]
    have hF_meas : ∀ᶠ (q : ℝ) in 𝓝 p, AEStronglyMeasurable (fun x' : ℝ ↦
        (c * (x' : ℂ)) ^ j * Complex.exp (c * (x' : ℂ) * (q : ℂ)) * g x') volume :=
      Filter.Eventually.of_forall fun q ↦
        (integrable_cexp_mul_pow_mul hc hgm hg j q).aestronglyMeasurable
    have hint_p := integrable_cexp_mul_pow_mul hc hgm hg j p
    have hint_p' := integrable_cexp_mul_pow_mul hc hgm hg (j + 1) p
    have hbound : ∀ᵐ (x' : ℝ) ∂volume, ∀ (q : ℝ), q ∈ Set.univ →
        ‖(c * (x' : ℂ)) ^ (j + 1) * Complex.exp (c * (x' : ℂ) * (q : ℂ)) * g x'‖ ≤
          ‖c‖ ^ (j + 1) * (‖x'‖ ^ (j + 1) * ‖g x'‖) := by
      refine Filter.Eventually.of_forall fun (x' : ℝ) (q : ℝ) _ ↦ ?_
      rw [norm_mul, norm_mul, norm_pow, norm_mul, Complex.norm_real,
        norm_cexp_mul_ofReal_eq_one hc x' q, mul_one, mul_pow, mul_assoc]
    have hdiff : ∀ᵐ (x' : ℝ) ∂volume, ∀ (q : ℝ), q ∈ Set.univ →
        HasDerivAt (fun w : ℝ ↦
            (c * (x' : ℂ)) ^ j * Complex.exp (c * (x' : ℂ) * (w : ℂ)) * g x')
          ((c * (x' : ℂ)) ^ (j + 1) * Complex.exp (c * (x' : ℂ) * (q : ℂ)) * g x') q := by
      refine Filter.Eventually.of_forall fun (x' : ℝ) (q : ℝ) _ ↦ ?_
      have hd := ((hasDerivAt_cexp_mul_ofReal c x' q).const_mul ((c * (x' : ℂ)) ^ j)).mul_const
        (g x')
      refine hd.congr_deriv ?_
      rw [pow_succ]
      ring
    have hderiv := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := volume)
      (F := fun (w : ℝ) (x' : ℝ) ↦
        (c * (x' : ℂ)) ^ j * Complex.exp (c * (x' : ℂ) * (w : ℂ)) * g x')
      (F' := fun (w : ℝ) (x' : ℝ) ↦
        (c * (x' : ℂ)) ^ (j + 1) * Complex.exp (c * (x' : ℂ) * (w : ℂ)) * g x')
      (bound := fun x' ↦ ‖c‖ ^ (j + 1) * (‖x'‖ ^ (j + 1) * ‖g x'‖))
      Filter.univ_mem hF_meas hint_p hint_p'.aestronglyMeasurable
      hbound ((hg (j + 1)).const_mul (‖c‖ ^ (j + 1))) hdiff
    exact hderiv.2.deriv

/-- Differentiation of a real-line Fourier integral (`c.re = 0`) by `evalDiffOp` assuming all
polynomial moments `‖x'‖^k * ‖g x'‖` are integrable. -/
theorem evalDiffOp_integral_cexp (Q : ℂ[X]) {c : ℂ} (hc : c.re = 0) {g : ℝ → ℂ}
    (hgm : AEStronglyMeasurable g volume)
    (hg : ∀ k : ℕ, Integrable (fun x' : ℝ ↦ ‖x'‖ ^ k * ‖g x'‖)) (p : ℝ) :
    evalDiffOp Q (fun t : ℝ ↦ ∫ x' : ℝ, Complex.exp (c * (x' : ℂ) * (t : ℂ)) * g x') p =
      ∫ x' : ℝ, Q.eval (c * (x' : ℂ)) * Complex.exp (c * (x' : ℂ) * (p : ℂ)) * g x' := by
  have hterm : ∀ j ∈ range (Q.natDegree + 1), Integrable (fun x' : ℝ ↦
      Q.coeff j * ((c * (x' : ℂ)) ^ j * Complex.exp (c * (x' : ℂ) * (p : ℂ)) * g x')) :=
    fun j _ ↦ (integrable_cexp_mul_pow_mul hc hgm hg j p).const_mul (Q.coeff j)
  rw [evalDiffOp_def]
  calc ∑ j ∈ range (Q.natDegree + 1), Q.coeff j * iteratedDeriv j
        (fun t : ℝ ↦ ∫ x' : ℝ, Complex.exp (c * (x' : ℂ) * (t : ℂ)) * g x') p
      = ∑ j ∈ range (Q.natDegree + 1),
          Q.coeff j * ∫ x' : ℝ, (c * (x' : ℂ)) ^ j *
            Complex.exp (c * (x' : ℂ) * (p : ℂ)) * g x' := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [iteratedDeriv_integral_cexp_aux hc hgm hg j p]
    _ = ∑ j ∈ range (Q.natDegree + 1), ∫ x' : ℝ,
          Q.coeff j * ((c * (x' : ℂ)) ^ j * Complex.exp (c * (x' : ℂ) * (p : ℂ)) * g x') := by
        refine sum_congr rfl fun j _ ↦ ?_
        rw [← integral_const_mul]
    _ = ∫ x' : ℝ, ∑ j ∈ range (Q.natDegree + 1),
          Q.coeff j * ((c * (x' : ℂ)) ^ j * Complex.exp (c * (x' : ℂ) * (p : ℂ)) * g x') :=
        (integral_finsetSum _ hterm).symm
    _ = ∫ x' : ℝ, Q.eval (c * (x' : ℂ)) * Complex.exp (c * (x' : ℂ) * (p : ℂ)) * g x' := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x' ↦ ?_)
        dsimp only
        rw [eval_eq_sum_range, sum_mul, sum_mul]
        refine sum_congr rfl fun j _ ↦ by ring

/-- Passage to the limit under `evalDiffOp` when the polynomial degrees are eventually bounded by
`d`: if `(P t).coeff j → P₀.coeff j` and `iteratedDeriv j (f t) p → iteratedDeriv j f₀ p` for all
`j ≤ d`, then `evalDiffOp (P t) (f t) p → evalDiffOp P₀ f₀ p`. -/
theorem tendsto_evalDiffOp_of_natDegree_le {ι : Type*} {F : Filter ι} {d : ℕ}
    {P : ι → ℂ[X]} {P₀ : ℂ[X]} {f : ι → ℝ → ℂ} {f₀ : ℝ → ℂ} {p : ℝ}
    (hPdeg : ∀ᶠ t in F, (P t).natDegree ≤ d) (hP₀deg : P₀.natDegree ≤ d)
    (hP : ∀ j ≤ d, Tendsto (fun t ↦ (P t).coeff j) F (𝓝 (P₀.coeff j)))
    (hf : ∀ j ≤ d, Tendsto (fun t ↦ iteratedDeriv j (f t) p) F (𝓝 (iteratedDeriv j f₀ p))) :
    Tendsto (fun t ↦ evalDiffOp (P t) (f t) p) F (𝓝 (evalDiffOp P₀ f₀ p)) := by
  rw [evalDiffOp_eq_sum_range_of_le hP₀deg]
  have hsum : ∀ n ≤ d,
      Tendsto (fun t ↦ ∑ j ∈ range (n + 1), (P t).coeff j * iteratedDeriv j (f t) p) F
        (𝓝 (∑ j ∈ range (n + 1), P₀.coeff j * iteratedDeriv j f₀ p)) := by
    intro n hn
    induction n with
    | zero => simpa using (hP 0 (Nat.zero_le d)).mul (hf 0 (Nat.zero_le d))
    | succ k ih =>
      simp_rw [sum_range_succ _ (k + 1)]
      exact (ih (by omega)).add ((hP (k + 1) hn).mul (hf (k + 1) hn))
  refine (hsum d le_rfl).congr' ?_
  filter_upwards [hPdeg] with t ht
  exact (evalDiffOp_eq_sum_range_of_le ht (f t) p).symm

/-! ### 3. Concrete Witnesses -/

/-- Concrete witness for `evalDiffOp` on `Q = X ^ 2 + 1` and `t ↦ exp (c * t)`. -/
theorem evalDiffOp_witness_cexp (c : ℂ) (p : ℝ) :
    evalDiffOp (X ^ 2 + 1) (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) p =
      (c ^ 2 + 1) * Complex.exp (c * (p : ℂ)) := by
  have h := evalDiffOp_cexp (X ^ 2 + 1) c p
  simp only [eval_add, eval_pow, eval_X, eval_one] at h
  exact h

/-- Concrete composition witness for `evalDiffOp_mul` on `P = X - C 1`, `Q = X + C 1`. -/
theorem evalDiffOp_witness_mul {f : ℝ → ℂ} (hf : ContDiff ℝ ⊤ f) (p : ℝ) :
    evalDiffOp (X - C 1) (evalDiffOp (X + C 1) f) p =
      iteratedDeriv 2 f p - f p := by
  rw [← evalDiffOp_mul hf (X - C 1) (X + C 1) p]
  have hpoly : (X - C (1 : ℂ)) * (X + C 1) = X ^ 2 - 1 := by simp; ring
  rw [hpoly, sub_eq_add_neg, ← neg_one_smul ℂ (1 : ℂ[X]), evalDiffOp_add, evalDiffOp_smul,
    evalDiffOp_one, evalDiffOp_def, natDegree_X_pow]
  rw [sum_range_succ, sum_range_succ, range_one, sum_singleton]
  simp
  ring

end Polynomial

end
