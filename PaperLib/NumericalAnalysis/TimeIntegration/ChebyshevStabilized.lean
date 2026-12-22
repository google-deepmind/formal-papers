module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Damped Chebyshev Stabilized Runge–Kutta–Chebyshev Stability Theory

Algebraic and real-analytic stability theory for damped Chebyshev stabilized explicit
Runge–Kutta–Chebyshev (RKC / ROCK) methods (van der Houwen & Sommeijer 1980,
Verwer–Hundsdorfer–Sommeijer 1990).

## Main declarations

* `Polynomial.Chebyshev.one_sub_X_sq_mul_U_sq`,
  `Polynomial.Chebyshev.one_sub_sq_mul_eval_U_sq`,
  `Polynomial.Chebyshev.eval_U_real_ge_of_one_le`,
  `Polynomial.Chebyshev.eval_U_real_pos_of_one_le`,
  `Polynomial.Chebyshev.eval_derivative_T_real_ge_sq_of_one_le`,
  `Polynomial.Chebyshev.eval_derivative_T_real_pos_of_one_le`,
  `Polynomial.Chebyshev.eval_T_real_strictMonoOn`,
  `Polynomial.Chebyshev.abs_eval_T_real_lt_of_abs_lt`,
  `Polynomial.Chebyshev.abs_eval_T_real_le_of_abs_le`:
  Chebyshev Pell identity, lower bounds for `U_n` and `T_s'` on `[1, ∞)`, strict monotonicity of
  `T_s` on `[1, ∞)`, and sharp comparison bounds `|T_s(x)| ≤ T_s(y)` and `|T_s(x)| < T_s(y)`.
* `NumericalAnalysis.rkcBeta`, `NumericalAnalysis.rkcOmegaZero`,
  `NumericalAnalysis.rkcOmegaOne`, `NumericalAnalysis.rkcStabilityLimit`,
  `NumericalAnalysis.rkcStabilityPoly`:
  damped RKC parameters `β(ε)`, `ω₀(s, ε)`, `ω₁(s, ε)`, stability limit `ℓ_s^ε`, and damped
  Chebyshev stability polynomial `R_s^ε(z)` with their `_def`, zero-damping, single-stage,
  positivity, and endpoint derivative APIs (`hasDerivAt_rkcStabilityPoly`,
  `hasDerivAt_rkcStabilityPoly_zero`, `hasDerivAt_rkcStabilityPoly_neg_limit`).
* `NumericalAnalysis.rkcBeta_mul_sq_lt_rkcStabilityLimit`,
  `NumericalAnalysis.rkcBeta_mul_sq_le_rkcStabilityLimit`,
  `NumericalAnalysis.abs_rkcStabilityPoly_le_one`,
  `NumericalAnalysis.abs_rkcStabilityPoly_lt_one`:
  van der Houwen–Sommeijer quadratic stability domain lower bound `β(ε) s² < ℓ_s^ε` for `ε > 0`
  and contraction `|R_s^ε(z)| ≤ 1` on `[-ℓ_s^ε, 0]` (strict `< 1` on `(-ℓ_s^ε, 0)` for `ε > 0`).
* `NumericalAnalysis.rkcMu`, `NumericalAnalysis.rkcNu`, `NumericalAnalysis.rkcKappa`,
  `NumericalAnalysis.rkcNu_add_rkcKappa`, `NumericalAnalysis.rkc_linear_recurrence_eq`,
  `NumericalAnalysis.rkc_linear_recurrence_eq_stage`:
  damped Chebyshev three-term recurrence coefficients, partition of unity `ν_j + κ_j = 1`, and
  closed-form solution of the forced linear recurrence in terms of `T_j` and `U_{j-1}`.
* `NumericalAnalysis.rkcStabilityLimit_two_zero_damping`,
  `NumericalAnalysis.abs_rkcStabilityPoly_two_zero_damping_eq_one`:
  concrete `s = 2`, `ε = 0` sharpness witness showing `ℓ_2^0 = 8` and `|R_2^0(-4)| = 1`.

## References

* Assyr Abdulle, Lia Gander, Giacomo Rosilho de Souza, *Optimal explicit stabilized
  postprocessed $\tau$-leap method for the simulation of chemical kinetics*, arXiv:2106.09339
  (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

/-! ### Algebraic and Order Properties of Chebyshev Polynomials -/

namespace Polynomial.Chebyshev

open Polynomial

/-- Chebyshev Pell identity over an arbitrary commutative ring:
`(1 - X ^ 2) * U_{n - 1}(X) ^ 2 = 1 - T_n(X) ^ 2` for all `n : ℤ`. -/
theorem one_sub_X_sq_mul_U_sq (R : Type*) [CommRing R] (n : ℤ) :
    (1 - X ^ 2) * U R (n - 1) ^ 2 = 1 - T R n ^ 2 := by
  induction n using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hT := T_eq_X_mul_T_sub_pol_U R ((k : ℤ) - 1)
    have hU := U_eq_X_mul_U_add_T R ((k : ℤ) - 1)
    have hk1 : ((k : ℤ) - 1) + 2 = (k : ℤ) + 1 := by ring
    have hk2 : ((k : ℤ) - 1) + 1 = (k : ℤ) := by ring
    rw [hk1, hk2] at hT
    rw [hk2] at hU
    rw [show ((k : ℤ) + 1) - 1 = (k : ℤ) by ring]
    linear_combination
      (norm := ring_nf)
      (1 - (X : R[X]) ^ 2) * (U R (k : ℤ) + X * U R ((k : ℤ) - 1) + T R (k : ℤ)) * hU
      + (T R ((k : ℤ) + 1) + X * T R (k : ℤ) - (1 - (X : R[X]) ^ 2) * U R ((k : ℤ) - 1)) * hT
      + ih
  | pred k ih =>
    have hT := T_eq_X_mul_T_sub_pol_U R (-(k : ℤ) - 2)
    have hU := U_eq_X_mul_U_add_T R (-(k : ℤ) - 2)
    have hk1 : (-(k : ℤ) - 2) + 2 = -(k : ℤ) := by ring
    have hk2 : (-(k : ℤ) - 2) + 1 = -(k : ℤ) - 1 := by ring
    rw [hk1, hk2] at hT
    rw [hk2] at hU
    rw [show -(k : ℤ) - 1 - 1 = -(k : ℤ) - 2 by ring]
    linear_combination
      (norm := ring_nf)
      -(1 - (X : R[X]) ^ 2) * (U R (-(k : ℤ) - 1) + X * U R (-(k : ℤ) - 2)
        + T R (-(k : ℤ) - 1)) * hU
      - (T R (-(k : ℤ)) + X * T R (-(k : ℤ) - 1)
        - (1 - (X : R[X]) ^ 2) * U R (-(k : ℤ) - 2)) * hT
      + ih

/-- Evaluated Chebyshev Pell identity over an arbitrary commutative ring:
`(1 - x ^ 2) * (U_{n - 1}(x)) ^ 2 = 1 - (T_n(x)) ^ 2` for all `n : ℤ` and `x : R`. -/
theorem one_sub_sq_mul_eval_U_sq (R : Type*) [CommRing R] (n : ℤ) (x : R) :
    (1 - x ^ 2) * ((U R (n - 1)).eval x) ^ 2 = 1 - ((T R n).eval x) ^ 2 := by
  have h := congr_arg (Polynomial.eval x) (one_sub_X_sq_mul_U_sq R n)
  simpa only [eval_mul, eval_sub, eval_one, eval_pow, eval_X] using h

/-- Lower bound for real Chebyshev polynomials of the second kind on `[1, ∞)`:
`(n : ℝ) + 1 ≤ (U ℝ n).eval x` for all `n : ℕ` and `1 ≤ x`. -/
theorem eval_U_real_ge_of_one_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (n : ℝ) + 1 ≤ (U ℝ n).eval x := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [Nat.cast_one, U_one, eval_mul, eval_ofNat, eval_X]
    linarith
  | more k ih0 _ =>
    have hrec := congr_arg (Polynomial.eval x) (U_eq_two_mul_T_add_U ℝ (k : ℤ))
    have hT : 1 ≤ (T ℝ ((k : ℤ) + 2)).eval x := one_le_eval_T_real ((k : ℤ) + 2) hx
    simp only [eval_add, eval_mul, eval_ofNat] at hrec
    push_cast at hrec ⊢
    linarith

/-- Strict positivity of real Chebyshev polynomials of the second kind on `[1, ∞)`. -/
theorem eval_U_real_pos_of_one_le (n : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    0 < (U ℝ n).eval x := by
  have h := eval_U_real_ge_of_one_le n hx
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  linarith

/-- Lower bound for the derivative of real Chebyshev polynomials of the first kind on `[1, ∞)`:
`(s : ℝ) ^ 2 ≤ (derivative (T ℝ s)).eval x` for all `s : ℕ` and `1 ≤ x`. -/
theorem eval_derivative_T_real_ge_sq_of_one_le (s : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (s : ℝ) ^ 2 ≤ (Polynomial.derivative (T ℝ s)).eval x := by
  cases s with
  | zero => simp
  | succ k =>
    rw [T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast]
    have hU := eval_U_real_ge_of_one_le k hx
    have hcast : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) := by omega
    rw [hcast]
    have hs : (0 : ℝ) ≤ (k + 1 : ℕ) := Nat.cast_nonneg _
    have hstep : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) ≤ ((k + 1 : ℕ) : ℝ) * (U ℝ k).eval x :=
      mul_le_mul_of_nonneg_left hU hs
    have hsq : ((k + 1 : ℕ) : ℝ) ^ 2 = ((k + 1 : ℕ) : ℝ) * ((k : ℝ) + 1) := by
      push_cast
      ring
    linarith

/-- Strict positivity of the derivative of `T_s` on `[1, ∞)` for every `s ≥ 1`. -/
theorem eval_derivative_T_real_pos_of_one_le {s : ℕ} (hs : 1 ≤ s) {x : ℝ} (hx : 1 ≤ x) :
    0 < (Polynomial.derivative (T ℝ s)).eval x := by
  have h := eval_derivative_T_real_ge_sq_of_one_le s hx
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  nlinarith

/-- For `s ≥ 1`, the real Chebyshev polynomial `T_s` is strictly increasing on `[1, ∞)`. -/
theorem eval_T_real_strictMonoOn {s : ℕ} (hs : 1 ≤ s) :
    StrictMonoOn (fun x ↦ (T ℝ s).eval x) (Set.Ici 1) := by
  intro x hx y hy hxy
  have hx1 : 1 ≤ x := hx
  have hy1 : 1 ≤ y := hy
  have hax : 0 ≤ Real.arcosh x := Real.arcosh_nonneg hx1
  have hay : 0 ≤ Real.arcosh y := Real.arcosh_nonneg hy1
  have hlt : Real.arcosh x < Real.arcosh y :=
    (Real.arcosh_lt_arcosh (by linarith) (by linarith)).mpr hxy
  have hspos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  dsimp only
  rw [← Real.cosh_arcosh hx1, ← Real.cosh_arcosh hy1, T_real_cosh, T_real_cosh]
  simp only [Int.cast_natCast]
  exact Real.cosh_strictMonoOn (mul_nonneg hspos.le hax) (mul_nonneg hspos.le hay)
    (mul_lt_mul_of_pos_left hlt hspos)

/-- Strict modulus comparison for real Chebyshev polynomials `T_s` (`s ≥ 1`): if `1 < y` and
`|x| < y`, then `|T_s(x)| < T_s(y)`. -/
theorem abs_eval_T_real_lt_of_abs_lt {s : ℕ} (hs : 1 ≤ s) {x y : ℝ} (hy : 1 < y) (hxy : |x| < y) :
    |(T ℝ s).eval x| < (T ℝ s).eval y := by
  by_cases hx1 : |x| ≤ 1
  · have hle : |(T ℝ s).eval x| ≤ 1 := abs_eval_T_real_le_one s hx1
    have hlt : 1 < (T ℝ s).eval y := one_lt_eval_T_real (by omega) hy
    exact lt_of_le_of_lt hle hlt
  · push Not at hx1
    have habs_eq : |(T ℝ s).eval x| = (T ℝ s).eval |x| := by
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0]
        have hpos : 0 ≤ (T ℝ s).eval x :=
          le_trans zero_le_one
            (one_le_eval_T_real s (le_of_lt (by rwa [abs_of_nonneg hx0] at hx1)))
        exact abs_of_nonneg hpos
      · have hneg : 1 ≤ -x := le_of_lt (by rwa [abs_of_nonpos hx0] at hx1)
        have hpos : 0 ≤ (T ℝ s).eval (-x) := le_trans zero_le_one (one_le_eval_T_real s hneg)
        have hunit : |(((s : ℤ).negOnePow : ℤ) : ℝ)| = 1 := by
          rw [Int.cast_negOnePow_natCast, abs_pow, abs_neg, abs_one, one_pow]
        have hTneg : (T ℝ s).eval x = (s : ℤ).negOnePow * (T ℝ s).eval (-x) := by
          simpa only [neg_neg] using T_eval_neg ℝ s (-x)
        rw [abs_of_nonpos hx0, hTneg, abs_mul, hunit, one_mul, abs_of_nonneg hpos]
    rw [habs_eq]
    exact eval_T_real_strictMonoOn hs (le_of_lt hx1) (le_of_lt hy) hxy

/-- Non-strict modulus comparison for real Chebyshev polynomials `T_s`: if `1 ≤ y` and `|x| ≤ y`,
then `|T_s(x)| ≤ T_s(y)`. -/
theorem abs_eval_T_real_le_of_abs_le (s : ℕ) {x y : ℝ} (hy : 1 ≤ y) (hxy : |x| ≤ y) :
    |(T ℝ s).eval x| ≤ (T ℝ s).eval y := by
  cases s with
  | zero => simp
  | succ k =>
    rcases eq_or_lt_of_le hxy with heq | hlt
    · have habs_eq : |(T ℝ (k + 1 : ℕ)).eval x| = (T ℝ (k + 1 : ℕ)).eval |x| := by
        rcases le_total 0 x with hx0 | hx0
        · rw [abs_of_nonneg hx0]
          have h1 : 1 ≤ x := by linarith [abs_of_nonneg hx0]
          exact abs_of_nonneg (le_trans zero_le_one (one_le_eval_T_real _ h1))
        · have h1 : 1 ≤ -x := by linarith [abs_of_nonpos hx0]
          have hunit : |((((k + 1 : ℕ) : ℤ).negOnePow : ℤ) : ℝ)| = 1 := by
            rw [Int.cast_negOnePow_natCast, abs_pow, abs_neg, abs_one, one_pow]
          have hTneg : (T ℝ (k + 1 : ℕ)).eval x =
              ((k + 1 : ℕ) : ℤ).negOnePow * (T ℝ (k + 1 : ℕ)).eval (-x) := by
            simpa only [neg_neg] using T_eval_neg ℝ (k + 1 : ℕ) (-x)
          rw [abs_of_nonpos hx0, hTneg, abs_mul, hunit, one_mul,
            abs_of_nonneg (le_trans zero_le_one (one_le_eval_T_real _ h1))]
      rw [habs_eq, heq]
    · by_cases hy1 : y = 1
      · subst hy1
        have hle : |(T ℝ (k + 1 : ℕ)).eval x| ≤ 1 := abs_eval_T_real_le_one _ (le_of_lt hlt)
        simpa only [T_eval_one] using hle
      · have hylt : 1 < y := lt_of_le_of_ne hy (Ne.symm hy1)
        exact le_of_lt (abs_eval_T_real_lt_of_abs_lt (Nat.succ_pos k) hylt hlt)

end Polynomial.Chebyshev

/-! ### Damped Chebyshev Stabilized RKC Theory -/

namespace NumericalAnalysis

open Polynomial Polynomial.Chebyshev

/-! #### Elementary Hyperbolic Inequalities -/

private lemma one_add_sq_div_two_lt_cosh {u : ℝ} (hu : 0 < u) :
    1 + u ^ 2 / 2 < Real.cosh u := by
  let f : ℝ → ℝ := fun t ↦ Real.cosh t - (1 + t ^ 2 / 2)
  have hf_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (Real.sinh t - t) t := fun t _ ↦ by
    have h1 := Real.hasDerivAt_cosh t
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2 / 2) t t := by
      have hdiv : HasDerivAt (fun x : ℝ ↦ x ^ 2 / 2) t t := by
        convert hpow.div_const 2 using 1
        ring
      have hadd := (hasDerivAt_const t (1 : ℝ)).fun_add hdiv
      simpa only [zero_add] using hadd
    exact h1.fun_sub h2
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact (Real.continuous_cosh.sub
        (continuous_const.add ((continuous_pow 2).div_const 2))).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hf_deriv t ht).deriv, sub_pos]
      exact Real.self_lt_sinh_iff.mpr ht
  have hlt := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (le_of_lt hu) hu
  dsimp [f] at hlt
  simp only [Real.cosh_zero, zero_pow two_ne_zero, zero_div, add_zero, sub_self] at hlt
  linarith

private lemma tanh_lt_self {u : ℝ} (hu : 0 < u) :
    Real.tanh u < u := by
  let f : ℝ → ℝ := fun t ↦ t * Real.cosh t - Real.sinh t
  have hf_deriv : ∀ t ∈ Set.Ioi (0 : ℝ), HasDerivAt f (t * Real.sinh t) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ x * Real.cosh x) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).fun_mul (Real.hasDerivAt_cosh t)
    have h2 := Real.hasDerivAt_sinh t
    convert h1.fun_sub h2 using 1
    ring
  have hmono : StrictMonoOn f (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
    · exact ((continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh).continuousOn
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hf_deriv t ht).deriv]
      exact mul_pos ht (Real.sinh_pos_iff.mpr ht)
  have hlt := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (le_of_lt hu) hu
  dsimp [f] at hlt
  simp only [zero_mul, Real.sinh_zero, sub_self] at hlt
  rw [Real.tanh_eq_sinh_div_cosh, div_lt_iff₀ (Real.cosh_pos u)]
  linarith

private lemma self_sub_cube_div_three_lt_tanh {u : ℝ} (hu : 0 < u) :
    u - u ^ 3 / 3 < Real.tanh u := by
  let g : ℝ → ℝ := fun t ↦ Real.tanh t - (t - t ^ 3 / 3)
  have htanh_deriv : ∀ t : ℝ, HasDerivAt Real.tanh (1 / Real.cosh t ^ 2) t := fun t ↦ by
    have h := (Real.hasDerivAt_sinh t).fun_div (Real.hasDerivAt_cosh t)
      (ne_of_gt (Real.cosh_pos t))
    have heq : (fun x ↦ Real.sinh x / Real.cosh x) = Real.tanh := by
      ext x
      exact (Real.tanh_eq_sinh_div_cosh x).symm
    rw [heq] at h
    convert h using 1
    have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    have hnum : Real.cosh t * Real.cosh t - Real.sinh t * Real.sinh t = 1 := by
      simpa only [sq] using hcs
    rw [hnum]
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t ^ 2 - Real.tanh t ^ 2) t := fun t ↦ by
    have hpow : HasDerivAt (fun x : ℝ ↦ x ^ 3) (3 * t ^ 2) t := by
      simpa using hasDerivAt_pow 3 t
    have hdiv : HasDerivAt (fun x : ℝ ↦ x ^ 3 / 3) (t ^ 2) t := by
      convert hpow.div_const 3 using 1
      ring
    have hpoly : HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3) (1 - t ^ 2) t :=
      (hasDerivAt_id t).fun_sub hdiv
    convert (htanh_deriv t).fun_sub hpoly using 1
    have hcosh : Real.cosh t ≠ 0 := ne_of_gt (Real.cosh_pos t)
    have hcs : Real.cosh t ^ 2 - Real.sinh t ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq t
    rw [Real.tanh_eq_sinh_div_cosh]
    field_simp [hcosh]
    linarith
  have hcont : Continuous g := by
    have htanh_cont : Continuous Real.tanh := by
      have heq : Real.tanh = fun x ↦ Real.sinh x / Real.cosh x := by
        ext x
        exact Real.tanh_eq_sinh_div_cosh x
      rw [heq]
      exact Real.continuous_sinh.div Real.continuous_cosh (fun x ↦ ne_of_gt (Real.cosh_pos x))
    exact htanh_cont.sub (continuous_id.sub ((continuous_pow 3).div_const 3))
  have hmono : StrictMonoOn g (Set.Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont.continuousOn ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hg_deriv t).deriv]
    have ht_lt : Real.tanh t < t := tanh_lt_self ht
    have ht_pos : 0 < Real.tanh t := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos (Real.sinh_pos_iff.mpr ht) (Real.cosh_pos t)
    nlinarith
  have hlt := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) (le_of_lt hu) hu
  dsimp [g] at hlt
  simp only [Real.tanh_zero, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_self] at hlt
  linarith

/-! #### Damped RKC Stability Parameters and Polynomials -/

/-- Damped RKC quadratic stability-limit factor `β(ε) = 2 - 4 ε / 3`. -/
noncomputable def rkcBeta (ε : ℝ) : ℝ :=
  2 - 4 * ε / 3

/-- Definitional unfolding of `NumericalAnalysis.rkcBeta`. -/
theorem rkcBeta_def (ε : ℝ) : rkcBeta ε = 2 - 4 * ε / 3 := rfl

/-- At zero damping, `rkcBeta 0 = 2`. -/
@[simp, grind =]
theorem rkcBeta_zero : rkcBeta 0 = 2 := by
  rw [rkcBeta_def]
  norm_num

/-- Damped RKC shift parameter `ω₀(s, ε) = 1 + ε / s²`. -/
noncomputable def rkcOmegaZero (s : ℕ) (ε : ℝ) : ℝ :=
  1 + ε / (s : ℝ) ^ 2

/-- Definitional unfolding of `NumericalAnalysis.rkcOmegaZero`. -/
theorem rkcOmegaZero_def (s : ℕ) (ε : ℝ) : rkcOmegaZero s ε = 1 + ε / (s : ℝ) ^ 2 := rfl

/-- At zero damping, `rkcOmegaZero s 0 = 1`. -/
@[simp, grind =]
theorem rkcOmegaZero_zero_damping (s : ℕ) : rkcOmegaZero s 0 = 1 := by
  rw [rkcOmegaZero_def]
  simp

/-- For nonnegative damping `ε ≥ 0`, `1 ≤ rkcOmegaZero s ε`. -/
theorem one_le_rkcOmegaZero (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 1 ≤ rkcOmegaZero s ε := by
  rw [rkcOmegaZero_def]
  have hnonneg : 0 ≤ ε / (s : ℝ) ^ 2 := div_nonneg hε (sq_nonneg _)
  linarith

/-- For `s ≥ 1` and strictly positive damping `ε > 0`, `1 < rkcOmegaZero s ε`. -/
theorem one_lt_rkcOmegaZero {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    1 < rkcOmegaZero s ε := by
  rw [rkcOmegaZero_def]
  have hspos : (0 : ℝ) < (s : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (by omega)) 2
  have hpos : 0 < ε / (s : ℝ) ^ 2 := div_pos hε hspos
  linarith

/-- For nonnegative damping `ε ≥ 0`, `0 < rkcOmegaZero s ε`. -/
theorem rkcOmegaZero_pos (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) : 0 < rkcOmegaZero s ε :=
  lt_of_lt_of_le zero_lt_one (one_le_rkcOmegaZero s hε)

/-- Damped RKC slope normalization parameter `ω₁(s, ε) = T_s(ω₀(s, ε)) / T_s'(ω₀(s, ε))`. -/
noncomputable def rkcOmegaOne (s : ℕ) (ε : ℝ) : ℝ :=
  (T ℝ s).eval (rkcOmegaZero s ε) / (Polynomial.derivative (T ℝ s)).eval (rkcOmegaZero s ε)

/-- Definitional unfolding of `NumericalAnalysis.rkcOmegaOne`. -/
theorem rkcOmegaOne_def (s : ℕ) (ε : ℝ) :
    rkcOmegaOne s ε =
      (T ℝ s).eval (rkcOmegaZero s ε) / (Polynomial.derivative (T ℝ s)).eval (rkcOmegaZero s ε) :=
  rfl

/-- Second-kind Chebyshev representation of `ω₁(s, ε)` for `s ≥ 1`:
`ω₁(s, ε) = T_s(ω₀(s, ε)) / (s * U_{s - 1}(ω₀(s, ε)))`. -/
theorem rkcOmegaOne_eq_div_U {s : ℕ} (hs : 1 ≤ s) (ε : ℝ) :
    rkcOmegaOne s ε =
      (T ℝ s).eval (rkcOmegaZero s ε) /
        ((s : ℝ) * (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε)) := by
  rw [rkcOmegaOne_def, T_derivative_eq_U, eval_mul, eval_intCast, Int.cast_natCast]
  have hcast : ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) := by omega
  rw [hcast]

/-- At zero damping, `ω₁(s, 0) = 1 / s²` (for `s ≥ 1`, where `T_s'(1) = s² > 0`, and also at
`s = 0` where both sides equal `0`). -/
theorem rkcOmegaOne_zero_damping (s : ℕ) :
    rkcOmegaOne s 0 = 1 / (s : ℝ) ^ 2 := by
  rw [rkcOmegaOne_def, rkcOmegaZero_zero_damping, T_eval_one, derivative_T_eval_one,
    Int.cast_natCast]

/-- Single-stage slope normalization: `ω₁(1, ε) = ω₀(1, ε)`. -/
@[simp, grind =]
theorem rkcOmegaOne_one (ε : ℝ) : rkcOmegaOne 1 ε = rkcOmegaZero 1 ε := by
  rw [rkcOmegaOne_def]
  simp

/-- Positivity of `ω₁(s, ε)` for `s ≥ 1` and `ε ≥ 0`. -/
theorem rkcOmegaOne_pos {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    0 < rkcOmegaOne s ε := by
  rw [rkcOmegaOne_def]
  have hω0 : 1 ≤ rkcOmegaZero s ε := one_le_rkcOmegaZero s hε
  have hnum : 0 < (T ℝ s).eval (rkcOmegaZero s ε) :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_real s hω0)
  have hden : 0 < (Polynomial.derivative (T ℝ s)).eval (rkcOmegaZero s ε) :=
    eval_derivative_T_real_pos_of_one_le hs hω0
  exact div_pos hnum hden

/-- Nonvanishing of `ω₁(s, ε)` for `s ≥ 1` and `ε ≥ 0`. -/
theorem rkcOmegaOne_ne_zero {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    rkcOmegaOne s ε ≠ 0 :=
  ne_of_gt (rkcOmegaOne_pos hs hε)

/-- Negative real stability-interval length `ℓ_s^ε = 2 ω₀(s, ε) / ω₁(s, ε)`. -/
noncomputable def rkcStabilityLimit (s : ℕ) (ε : ℝ) : ℝ :=
  2 * rkcOmegaZero s ε / rkcOmegaOne s ε

/-- Definitional unfolding of `NumericalAnalysis.rkcStabilityLimit`. -/
theorem rkcStabilityLimit_def (s : ℕ) (ε : ℝ) :
    rkcStabilityLimit s ε = 2 * rkcOmegaZero s ε / rkcOmegaOne s ε := rfl

/-- Undamped stability limit for `s ≥ 1`: `ℓ_s^0 = 2 s²`. -/
theorem rkcStabilityLimit_zero_damping {s : ℕ} (hs : 1 ≤ s) :
    rkcStabilityLimit s 0 = 2 * (s : ℝ) ^ 2 := by
  rw [rkcStabilityLimit_def, rkcOmegaZero_zero_damping, rkcOmegaOne_zero_damping]
  have hsne : (s : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.cast_ne_zero.mpr (by omega))
  field_simp [hsne]

/-- Single-stage stability limit for `ε ≥ 0`: `ℓ_1^ε = 2`. -/
theorem rkcStabilityLimit_one {ε : ℝ} (hε : 0 ≤ ε) : rkcStabilityLimit 1 ε = 2 := by
  rw [rkcStabilityLimit_def, rkcOmegaOne_one]
  have hne : rkcOmegaZero 1 ε ≠ 0 := ne_of_gt (rkcOmegaZero_pos 1 hε)
  field_simp [hne]

/-- Positivity of the stability limit `ℓ_s^ε` for `s ≥ 1` and `ε ≥ 0`. -/
theorem rkcStabilityLimit_pos {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    0 < rkcStabilityLimit s ε := by
  rw [rkcStabilityLimit_def]
  exact div_pos (mul_pos two_pos (rkcOmegaZero_pos s hε)) (rkcOmegaOne_pos hs hε)

/-- Damped Chebyshev stability polynomial
`R_s^ε(z) = T_s(ω₀(s, ε) + ω₁(s, ε) z) / T_s(ω₀(s, ε))`. -/
noncomputable def rkcStabilityPoly (s : ℕ) (ε z : ℝ) : ℝ :=
  (T ℝ s).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z) / (T ℝ s).eval (rkcOmegaZero s ε)

/-- Definitional unfolding of `NumericalAnalysis.rkcStabilityPoly`. -/
theorem rkcStabilityPoly_def (s : ℕ) (ε z : ℝ) :
    rkcStabilityPoly s ε z =
      (T ℝ s).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z) / (T ℝ s).eval (rkcOmegaZero s ε) :=
  rfl

/-- Consistency at the origin: `R_s^ε(0) = 1` for all `s : ℕ` and `ε ≥ 0`. -/
theorem rkcStabilityPoly_zero (s : ℕ) {ε : ℝ} (hε : 0 ≤ ε) :
    rkcStabilityPoly s ε 0 = 1 := by
  rw [rkcStabilityPoly_def, mul_zero, add_zero]
  have hTpos : 0 < (T ℝ s).eval (rkcOmegaZero s ε) :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_real s (one_le_rkcOmegaZero s hε))
  exact div_self (ne_of_gt hTpos)

/-- Left stability-endpoint value: `R_s^ε(-ℓ_s^ε) = (-1) ^ s` for `s ≥ 1` and `ε ≥ 0`. -/
theorem rkcStabilityPoly_neg_limit {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    rkcStabilityPoly s ε (-rkcStabilityLimit s ε) = (-1 : ℝ) ^ s := by
  rw [rkcStabilityPoly_def, rkcStabilityLimit_def]
  have hω1 : rkcOmegaOne s ε ≠ 0 := rkcOmegaOne_ne_zero hs hε
  have harg : rkcOmegaZero s ε + rkcOmegaOne s ε * -(2 * rkcOmegaZero s ε / rkcOmegaOne s ε) =
      -rkcOmegaZero s ε := by
    field_simp [hω1]
    ring
  have hTpos : 0 < (T ℝ s).eval (rkcOmegaZero s ε) :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_real s (one_le_rkcOmegaZero s hε))
  rw [harg, T_eval_neg, Int.cast_negOnePow_natCast, mul_div_cancel_right₀ _ (ne_of_gt hTpos)]

/-- Undamped stability polynomial: `R_s^0(z) = T_s(1 + z / s²)` (for all `s : ℕ`, in particular
for `s ≥ 1`). -/
theorem rkcStabilityPoly_zero_damping (s : ℕ) (z : ℝ) :
    rkcStabilityPoly s 0 z = (T ℝ s).eval (1 + z / (s : ℝ) ^ 2) := by
  rw [rkcStabilityPoly_def, rkcOmegaZero_zero_damping, rkcOmegaOne_zero_damping, T_eval_one,
    div_one, one_div_mul_eq_div]

/-- Single-stage stability polynomial for `ε ≥ 0`: `R_1^ε(z) = 1 + z`. -/
theorem rkcStabilityPoly_one {ε : ℝ} (hε : 0 ≤ ε) (z : ℝ) :
    rkcStabilityPoly 1 ε z = 1 + z := by
  rw [rkcStabilityPoly_def, rkcOmegaOne_one]
  simp only [Nat.cast_one, T_one, eval_X]
  have hne : rkcOmegaZero 1 ε ≠ 0 := ne_of_gt (rkcOmegaZero_pos 1 hε)
  field_simp [hne]

/-- Derivative of the damped Chebyshev stability polynomial `R_s^ε` at an arbitrary `z : ℝ`. -/
theorem hasDerivAt_rkcStabilityPoly (s : ℕ) (ε z : ℝ) :
    HasDerivAt (rkcStabilityPoly s ε)
      (rkcOmegaOne s ε *
        (Polynomial.derivative (T ℝ s)).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z) /
        (T ℝ s).eval (rkcOmegaZero s ε)) z := by
  have hlin : HasDerivAt (fun w : ℝ ↦ rkcOmegaZero s ε + rkcOmegaOne s ε * w)
      (rkcOmegaOne s ε) z := by
    have hmul : HasDerivAt (fun w : ℝ ↦ rkcOmegaOne s ε * w) (rkcOmegaOne s ε) z := by
      simpa only [mul_one] using (hasDerivAt_id' z).const_mul (rkcOmegaOne s ε)
    simpa only [zero_add] using (hasDerivAt_const z (rkcOmegaZero s ε)).fun_add hmul
  have hcomp := ((T ℝ s).hasDerivAt (rkcOmegaZero s ε + rkcOmegaOne s ε * z)).comp z hlin
  have hdiv := hcomp.div_const ((T ℝ s).eval (rkcOmegaZero s ε))
  have hfun : (fun w ↦
      ((fun x ↦ (T ℝ s).eval x) ∘ fun y ↦ rkcOmegaZero s ε + rkcOmegaOne s ε * y) w /
        (T ℝ s).eval (rkcOmegaZero s ε)) = rkcStabilityPoly s ε := by
    ext w
    exact (rkcStabilityPoly_def s ε w).symm
  rw [hfun] at hdiv
  simpa only [mul_comm] using hdiv

/-- First-order consistency derivative at the origin: `(R_s^ε)'(0) = 1` for `s ≥ 1`, `ε ≥ 0`. -/
theorem hasDerivAt_rkcStabilityPoly_zero {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    HasDerivAt (rkcStabilityPoly s ε) 1 0 := by
  have h := hasDerivAt_rkcStabilityPoly s ε 0
  have hω0 : 1 ≤ rkcOmegaZero s ε := one_le_rkcOmegaZero s hε
  have hTne : (T ℝ s).eval (rkcOmegaZero s ε) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_eval_T_real s hω0))
  have hdne : (Polynomial.derivative (T ℝ s)).eval (rkcOmegaZero s ε) ≠ 0 :=
    ne_of_gt (eval_derivative_T_real_pos_of_one_le hs hω0)
  convert h using 1
  rw [mul_zero, add_zero, rkcOmegaOne_def]
  field_simp [hTne, hdne]

/-- Slope at the left stability endpoint: `(R_s^ε)'(-ℓ_s^ε) = -(-1) ^ s` for `s ≥ 1`, `ε ≥ 0`. -/
theorem hasDerivAt_rkcStabilityPoly_neg_limit {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    HasDerivAt (rkcStabilityPoly s ε) (-((-1 : ℝ) ^ s)) (-rkcStabilityLimit s ε) := by
  have h := hasDerivAt_rkcStabilityPoly s ε (-rkcStabilityLimit s ε)
  have hω0 : 1 ≤ rkcOmegaZero s ε := one_le_rkcOmegaZero s hε
  have hω1 : rkcOmegaOne s ε ≠ 0 := rkcOmegaOne_ne_zero hs hε
  have hTne : (T ℝ s).eval (rkcOmegaZero s ε) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_eval_T_real s hω0))
  have hdne : (Polynomial.derivative (T ℝ s)).eval (rkcOmegaZero s ε) ≠ 0 :=
    ne_of_gt (eval_derivative_T_real_pos_of_one_le hs hω0)
  have harg : rkcOmegaZero s ε + rkcOmegaOne s ε * -rkcStabilityLimit s ε = -rkcOmegaZero s ε := by
    rw [rkcStabilityLimit_def]
    field_simp [hω1]
    ring
  have hderiv_neg : (Polynomial.derivative (T ℝ s)).eval (-rkcOmegaZero s ε) =
      -((-1 : ℝ) ^ s) * (Polynomial.derivative (T ℝ s)).eval (rkcOmegaZero s ε) := by
    cases s with
    | zero => omega
    | succ k =>
      rw [T_derivative_eq_U, eval_mul, eval_mul, eval_intCast, eval_intCast, Int.cast_natCast]
      have hcast : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℕ) := by omega
      rw [hcast, U_eval_neg, Int.cast_negOnePow_natCast, pow_succ]
      ring
  convert h using 1
  rw [harg, hderiv_neg, rkcOmegaOne_def]
  field_simp [hTne, hdne]

/-! #### van der Houwen–Sommeijer Quadratic Stability Domain Theorem -/

/-- Strict van der Houwen–Sommeijer quadratic lower bound on the damped stability limit:
for every `s ≥ 1` and `ε > 0`, `β(ε) * s² < ℓ_s^ε`. -/
theorem rkcBeta_mul_sq_lt_rkcStabilityLimit {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) :
    rkcBeta ε * (s : ℝ) ^ 2 < rkcStabilityLimit s ε := by
  set ω₀ := rkcOmegaZero s ε with hω₀_def
  have hω₀_gt : 1 < ω₀ := one_lt_rkcOmegaZero hs hε
  set θ := Real.arcosh ω₀
  have hθ_pos : 0 < θ := Real.arcosh_pos hω₀_gt
  have hcosh_θ : Real.cosh θ = ω₀ := Real.cosh_arcosh (le_of_lt hω₀_gt)
  have hsinh_θ_pos : 0 < Real.sinh θ := Real.sinh_pos_iff.mpr hθ_pos
  have hcosh_θ_pos : 0 < Real.cosh θ := Real.cosh_pos θ
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  set u := (s : ℝ) * θ
  have hu_pos : 0 < u := mul_pos hs_pos hθ_pos
  have hcosh_u_pos : 0 < Real.cosh u := Real.cosh_pos u
  have hT_eq : (T ℝ s).eval ω₀ = Real.cosh u := by
    rw [← hcosh_θ, T_real_cosh, Int.cast_natCast]
  have hU_mul : (U ℝ (s - 1 : ℕ)).eval ω₀ * Real.sinh θ = Real.sinh u := by
    have h := U_real_cosh θ ((s - 1 : ℕ) : ℤ)
    rw [hcosh_θ, Int.cast_natCast] at h
    have hadd : ((s - 1 : ℕ) : ℝ) + 1 = (s : ℝ) := by
      have : s - 1 + 1 = s := Nat.sub_add_cancel hs
      exact_mod_cast this
    rw [hadd] at h
    exact h
  have hU_eq : (U ℝ (s - 1 : ℕ)).eval ω₀ = Real.sinh u / Real.sinh θ :=
    eq_div_of_mul_eq (ne_of_gt hsinh_θ_pos) hU_mul
  have hlimit_eq :
      rkcStabilityLimit s ε =
        2 * (s : ℝ) ^ 2 * (θ / Real.tanh θ) * (Real.tanh u / u) := by
    rw [rkcStabilityLimit_def, rkcOmegaOne_eq_div_U hs, ← hω₀_def, hT_eq, hU_eq, ← hcosh_θ,
      Real.tanh_eq_sinh_div_cosh θ, Real.tanh_eq_sinh_div_cosh u]
    have hθ_ne : θ ≠ 0 := ne_of_gt hθ_pos
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_pos
    have hsh_ne : Real.sinh θ ≠ 0 := ne_of_gt hsinh_θ_pos
    have hch_ne : Real.cosh θ ≠ 0 := ne_of_gt hcosh_θ_pos
    have hchu_ne : Real.cosh u ≠ 0 := ne_of_gt hcosh_u_pos
    have hshu_ne : Real.sinh u ≠ 0 := ne_of_gt (Real.sinh_pos_iff.mpr hu_pos)
    field_simp [hθ_ne, hu_ne, hs_ne, hsh_ne, hch_ne, hchu_ne, hshu_ne]
    rfl
  have hcosh_lb : 1 + θ ^ 2 / 2 < Real.cosh θ := one_add_sq_div_two_lt_cosh hθ_pos
  have hε_gt : u ^ 2 / 2 < ε := by
    have hω₀_eq : ω₀ = 1 + ε / (s : ℝ) ^ 2 := rkcOmegaZero_def s ε
    have hdiv_gt : θ ^ 2 / 2 < ε / (s : ℝ) ^ 2 := by linarith
    have hs2_pos : (0 : ℝ) < (s : ℝ) ^ 2 := pow_pos hs_pos 2
    have hmul := (lt_div_iff₀ hs2_pos).mp hdiv_gt
    have hu2 : u ^ 2 / 2 = θ ^ 2 / 2 * (s : ℝ) ^ 2 := by
      dsimp only [u]
      ring
    linarith
  have hbeta_lt : rkcBeta ε < 2 * (1 - u ^ 2 / 3) := by
    rw [rkcBeta_def]
    linarith
  have hs2_pos : (0 : ℝ) < (s : ℝ) ^ 2 := pow_pos hs_pos 2
  by_cases hsign : 1 - u ^ 2 / 3 ≤ 0
  · have hbeta_neg : rkcBeta ε < 0 := by linarith
    have hlim_pos : 0 < rkcStabilityLimit s ε := rkcStabilityLimit_pos hs (le_of_lt hε)
    have hmul_neg : rkcBeta ε * (s : ℝ) ^ 2 < 0 := mul_neg_of_neg_of_pos hbeta_neg hs2_pos
    exact lt_trans hmul_neg hlim_pos
  · push Not at hsign
    have htanh_θ_pos : 0 < Real.tanh θ := by
      rw [Real.tanh_eq_sinh_div_cosh]
      exact div_pos hsinh_θ_pos hcosh_θ_pos
    have h1_lt : 1 < θ / Real.tanh θ := (one_lt_div htanh_θ_pos).mpr (tanh_lt_self hθ_pos)
    have h2_lt : 1 - u ^ 2 / 3 < Real.tanh u / u := by
      rw [lt_div_iff₀ hu_pos]
      have h := self_sub_cube_div_three_lt_tanh hu_pos
      linarith
    have hprod_lt : 1 - u ^ 2 / 3 < (θ / Real.tanh θ) * (Real.tanh u / u) := by
      calc 1 - u ^ 2 / 3 = 1 * (1 - u ^ 2 / 3) := (one_mul _).symm
        _ < (θ / Real.tanh θ) * (Real.tanh u / u) :=
          mul_lt_mul'' h1_lt h2_lt zero_le_one (le_of_lt hsign)
    rw [hlimit_eq]
    have hstep : rkcBeta ε < 2 * (θ / Real.tanh θ) * (Real.tanh u / u) := by linarith
    have hmul := mul_lt_mul_of_pos_right hstep hs2_pos
    linarith

/-- Non-strict van der Houwen–Sommeijer quadratic lower bound on the stability limit:
for every `s ≥ 1` and `ε ≥ 0`, `β(ε) * s² ≤ ℓ_s^ε`. -/
theorem rkcBeta_mul_sq_le_rkcStabilityLimit {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) :
    rkcBeta ε * (s : ℝ) ^ 2 ≤ rkcStabilityLimit s ε := by
  rcases eq_or_lt_of_le hε with rfl | hpos
  · rw [rkcBeta_zero, rkcStabilityLimit_zero_damping hs]
  · exact le_of_lt (rkcBeta_mul_sq_lt_rkcStabilityLimit hs hpos)

/-- Stability bound on the closed negative real stability interval `[-ℓ_s^ε, 0]`:
`|R_s^ε(z)| ≤ 1` for every `s ≥ 1`, `ε ≥ 0`, and `z ∈ [-ℓ_s^ε, 0]`. -/
theorem abs_rkcStabilityPoly_le_one {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) {z : ℝ}
    (hz : z ∈ Set.Icc (-rkcStabilityLimit s ε) 0) :
    |rkcStabilityPoly s ε z| ≤ 1 := by
  rw [rkcStabilityPoly_def, abs_div]
  have hω0 : 1 ≤ rkcOmegaZero s ε := one_le_rkcOmegaZero s hε
  have hω1_pos : 0 < rkcOmegaOne s ε := rkcOmegaOne_pos hs hε
  have hT_pos : 0 < (T ℝ s).eval (rkcOmegaZero s ε) :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_real s hω0)
  rw [abs_of_pos hT_pos, div_le_one hT_pos]
  have hmul_lim : rkcOmegaOne s ε * rkcStabilityLimit s ε = 2 * rkcOmegaZero s ε := by
    rw [rkcStabilityLimit_def]
    exact mul_div_cancel₀ _ (ne_of_gt hω1_pos)
  have hlow : -rkcOmegaZero s ε ≤ rkcOmegaZero s ε + rkcOmegaOne s ε * z := by
    have h1 : rkcOmegaOne s ε * (-rkcStabilityLimit s ε) ≤ rkcOmegaOne s ε * z :=
      mul_le_mul_of_nonneg_left hz.1 (le_of_lt hω1_pos)
    linarith
  have hhigh : rkcOmegaZero s ε + rkcOmegaOne s ε * z ≤ rkcOmegaZero s ε := by
    have h2 : rkcOmegaOne s ε * z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hω1_pos) hz.2
    linarith
  exact abs_eval_T_real_le_of_abs_le s hω0 (abs_le.mpr ⟨hlow, hhigh⟩)

/-- Strict contraction on the open stability interval `(-ℓ_s^ε, 0)` under positive damping:
`|R_s^ε(z)| < 1` for every `s ≥ 1`, `ε > 0`, and `z ∈ (-ℓ_s^ε, 0)`. -/
theorem abs_rkcStabilityPoly_lt_one {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 < ε) {z : ℝ}
    (hz : z ∈ Set.Ioo (-rkcStabilityLimit s ε) 0) :
    |rkcStabilityPoly s ε z| < 1 := by
  rw [rkcStabilityPoly_def, abs_div]
  have hω0_gt : 1 < rkcOmegaZero s ε := one_lt_rkcOmegaZero hs hε
  have hω1_pos : 0 < rkcOmegaOne s ε := rkcOmegaOne_pos hs (le_of_lt hε)
  have hT_pos : 0 < (T ℝ s).eval (rkcOmegaZero s ε) :=
    lt_of_lt_of_le zero_lt_one (one_le_eval_T_real s (le_of_lt hω0_gt))
  rw [abs_of_pos hT_pos, div_lt_one hT_pos]
  have hmul_lim : rkcOmegaOne s ε * rkcStabilityLimit s ε = 2 * rkcOmegaZero s ε := by
    rw [rkcStabilityLimit_def]
    exact mul_div_cancel₀ _ (ne_of_gt hω1_pos)
  have hlow : -rkcOmegaZero s ε < rkcOmegaZero s ε + rkcOmegaOne s ε * z := by
    have h1 : rkcOmegaOne s ε * (-rkcStabilityLimit s ε) < rkcOmegaOne s ε * z :=
      mul_lt_mul_of_pos_left hz.1 hω1_pos
    linarith
  have hhigh : rkcOmegaZero s ε + rkcOmegaOne s ε * z < rkcOmegaZero s ε := by
    have h2 : rkcOmegaOne s ε * z < 0 := mul_neg_of_pos_of_neg hω1_pos hz.2
    linarith
  exact abs_eval_T_real_lt_of_abs_lt hs hω0_gt (abs_lt.mpr ⟨hlow, hhigh⟩)

/-! #### Three-Term Damped Chebyshev Recurrence Coefficients and Linear Solution -/

/-- Three-term RKC forcing coefficient
`μ_j(s, ε) = 2 ω₁(s, ε) T_{j - 1}(ω₀(s, ε)) / T_j(ω₀(s, ε))`. -/
noncomputable def rkcMu (s : ℕ) (ε : ℝ) (j : ℕ) : ℝ :=
  2 * rkcOmegaOne s ε * (T ℝ (j - 1 : ℕ)).eval (rkcOmegaZero s ε) /
    (T ℝ j).eval (rkcOmegaZero s ε)

/-- Definitional unfolding of `NumericalAnalysis.rkcMu`. -/
theorem rkcMu_def (s : ℕ) (ε : ℝ) (j : ℕ) :
    rkcMu s ε j =
      2 * rkcOmegaOne s ε * (T ℝ (j - 1 : ℕ)).eval (rkcOmegaZero s ε) /
        (T ℝ j).eval (rkcOmegaZero s ε) := rfl

/-- Three-term RKC primary recurrence coefficient
`ν_j(s, ε) = 2 ω₀(s, ε) T_{j - 1}(ω₀(s, ε)) / T_j(ω₀(s, ε))`. -/
noncomputable def rkcNu (s : ℕ) (ε : ℝ) (j : ℕ) : ℝ :=
  2 * rkcOmegaZero s ε * (T ℝ (j - 1 : ℕ)).eval (rkcOmegaZero s ε) /
    (T ℝ j).eval (rkcOmegaZero s ε)

/-- Definitional unfolding of `NumericalAnalysis.rkcNu`. -/
theorem rkcNu_def (s : ℕ) (ε : ℝ) (j : ℕ) :
    rkcNu s ε j =
      2 * rkcOmegaZero s ε * (T ℝ (j - 1 : ℕ)).eval (rkcOmegaZero s ε) /
        (T ℝ j).eval (rkcOmegaZero s ε) := rfl

/-- Three-term RKC secondary recurrence coefficient
`κ_j(s, ε) = -(T_{j - 2}(ω₀(s, ε)) / T_j(ω₀(s, ε)))`. -/
noncomputable def rkcKappa (s : ℕ) (ε : ℝ) (j : ℕ) : ℝ :=
  -((T ℝ (j - 2 : ℕ)).eval (rkcOmegaZero s ε) / (T ℝ j).eval (rkcOmegaZero s ε))

/-- Definitional unfolding of `NumericalAnalysis.rkcKappa`. -/
theorem rkcKappa_def (s : ℕ) (ε : ℝ) (j : ℕ) :
    rkcKappa s ε j =
      -((T ℝ (j - 2 : ℕ)).eval (rkcOmegaZero s ε) / (T ℝ j).eval (rkcOmegaZero s ε)) := rfl

/-- Partition of unity for the damped Chebyshev three-term recurrence:
`ν_j(s, ε) + κ_j(s, ε) = 1` for all `ε ≥ 0` and `j ≥ 2`. -/
theorem rkcNu_add_rkcKappa {s : ℕ} {ε : ℝ} (hε : 0 ≤ ε) {j : ℕ} (hj : 2 ≤ j) :
    rkcNu s ε j + rkcKappa s ε j = 1 := by
  rw [rkcNu_def, rkcKappa_def]
  have hω0 : 1 ≤ rkcOmegaZero s ε := one_le_rkcOmegaZero s hε
  have hTj : (T ℝ j).eval (rkcOmegaZero s ε) ≠ 0 :=
    ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_eval_T_real j hω0))
  have hrec := congr_arg (Polynomial.eval (rkcOmegaZero s ε)) (T_add_two ℝ ((j - 2 : ℕ) : ℤ))
  simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hrec
  have hj1 : ((j - 2 : ℕ) : ℤ) + 1 = ((j - 1 : ℕ) : ℤ) := by omega
  have hj2 : ((j - 2 : ℕ) : ℤ) + 2 = (j : ℤ) := by omega
  rw [hj1, hj2] at hrec
  field_simp [hTj]
  linarith

/-- Closed-form solution of the damped Chebyshev linear recurrence with affine stage-1 forcing:
for any `ε ≥ 0` and `z, c : ℝ`, any sequence `k : ℕ → ℝ` obeying the stage-1 initialization and
three-term recurrence `(ν_j + μ_j z) k_{j-1} + κ_j k_{j-2}` satisfies
`k j = T_j(ω₀ + ω₁ z) / T_j(ω₀) * k 0 + c / T_j(ω₀) * U_{j - 1}(ω₀ + ω₁ z)` for all `j : ℕ`. -/
theorem rkc_linear_recurrence_eq {s : ℕ} {ε : ℝ} (hε : 0 ≤ ε) (z c : ℝ) {k : ℕ → ℝ}
    (hk1 : k 1 = (1 + rkcOmegaOne s ε / rkcOmegaZero s ε * z) * k 0 + c / rkcOmegaZero s ε)
    (hrec : ∀ j, 2 ≤ j →
      k j = rkcNu s ε j * k (j - 1) + rkcKappa s ε j * k (j - 2) +
        rkcMu s ε j * z * k (j - 1)) :
    ∀ j : ℕ,
      k j =
        (T ℝ j).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z) /
            (T ℝ j).eval (rkcOmegaZero s ε) * k 0 +
          c / (T ℝ j).eval (rkcOmegaZero s ε) *
            (U ℝ ((j : ℤ) - 1)).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z) := by
  set ω₀ := rkcOmegaZero s ε with hω₀_def
  set ω₁ := rkcOmegaOne s ε with hω₁_def
  set w := ω₀ + ω₁ * z with hw_def
  have hω₀_ge : 1 ≤ ω₀ := one_le_rkcOmegaZero s hε
  have hω₀_ne : ω₀ ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hω₀_ge)
  intro j
  induction j using Nat.twoStepInduction with
  | zero =>
    simp
  | one =>
    rw [hk1]
    simp only [Nat.cast_one, T_one, eval_X, sub_self, U_zero, eval_one, mul_one]
    rw [hw_def]
    field_simp [hω₀_ne]
  | more m ih0 ih1 =>
    have hstep := hrec (m + 2) (by omega)
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega] at hstep
    rw [hstep, rkcNu_def, rkcKappa_def, rkcMu_def]
    simp only [Nat.add_sub_cancel, show m + 2 - 1 = m + 1 by omega]
    rw [← hω₀_def, ← hω₁_def, ih1, ih0]
    have hTm_ne : (T ℝ m).eval ω₀ ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_eval_T_real m hω₀_ge))
    have hTm1_ne : (T ℝ (m + 1 : ℕ)).eval ω₀ ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_eval_T_real (m + 1 : ℕ) hω₀_ge))
    have hTm2_ne : (T ℝ (m + 2 : ℕ)).eval ω₀ ≠ 0 :=
      ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_eval_T_real (m + 2 : ℕ) hω₀_ge))
    have hTrec := congr_arg (Polynomial.eval w) (T_add_two ℝ (m : ℤ))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hTrec
    have hUrec := congr_arg (Polynomial.eval w) (U_add_two ℝ ((m : ℤ) - 1))
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X] at hUrec
    have hm1 : (m : ℤ) + 1 = ((m + 1 : ℕ) : ℤ) := by omega
    have hm2 : (m : ℤ) + 2 = ((m + 2 : ℕ) : ℤ) := by omega
    have hu1 : ((m : ℤ) - 1) + 1 = ((m + 1 : ℕ) : ℤ) - 1 := by omega
    have hu2 : ((m : ℤ) - 1) + 2 = ((m + 2 : ℕ) : ℤ) - 1 := by omega
    rw [hm1, hm2] at hTrec
    rw [hu1, hu2] at hUrec
    field_simp [hTm_ne, hTm1_ne, hTm2_ne]
    rw [hTrec, hUrec, hw_def]
    ring

/-- Stage-`s` specialization of `NumericalAnalysis.rkc_linear_recurrence_eq` for `s ≥ 1`, expressing
`k s` in terms of `rkcStabilityPoly s ε z` and `U_{s - 1}(ω₀ + ω₁ z)`. -/
theorem rkc_linear_recurrence_eq_stage {s : ℕ} (hs : 1 ≤ s) {ε : ℝ} (hε : 0 ≤ ε) (z c : ℝ)
    {k : ℕ → ℝ}
    (hk1 : k 1 = (1 + rkcOmegaOne s ε / rkcOmegaZero s ε * z) * k 0 + c / rkcOmegaZero s ε)
    (hrec : ∀ j, 2 ≤ j →
      k j = rkcNu s ε j * k (j - 1) + rkcKappa s ε j * k (j - 2) +
        rkcMu s ε j * z * k (j - 1)) :
    k s =
      rkcStabilityPoly s ε z * k 0 +
        c / (T ℝ s).eval (rkcOmegaZero s ε) *
          (U ℝ (s - 1 : ℕ)).eval (rkcOmegaZero s ε + rkcOmegaOne s ε * z) := by
  have h := rkc_linear_recurrence_eq hε z c hk1 hrec s
  have hcast : ((s : ℤ) - 1) = ((s - 1 : ℕ) : ℤ) := by omega
  rw [hcast, ← rkcStabilityPoly_def] at h
  exact h

/-! #### Concrete Sharpness and Base-Case Witnesses -/

/-- Base-case witness: the two-stage undamped stability limit equals `8`. -/
theorem rkcStabilityLimit_two_zero_damping : rkcStabilityLimit 2 0 = 8 := by
  rw [rkcStabilityLimit_zero_damping (by decide : 1 ≤ 2)]
  norm_num

/-- Sharpness witness for positive damping: at `s = 2` and `ε = 0`, the interior point
`-4 ∈ (-8, 0)` achieves `|R_2^0(-4)| = 1`, showing that `ε > 0` cannot be relaxed to `ε ≥ 0` in
`abs_rkcStabilityPoly_lt_one`. -/
theorem abs_rkcStabilityPoly_two_zero_damping_eq_one : |rkcStabilityPoly 2 0 (-4)| = 1 := by
  rw [rkcStabilityPoly_zero_damping]
  have harg : (1 : ℝ) + (-4 : ℝ) / ((2 : ℕ) : ℝ) ^ 2 = 0 := by norm_num
  rw [harg]
  norm_num [T_two]

end NumericalAnalysis
