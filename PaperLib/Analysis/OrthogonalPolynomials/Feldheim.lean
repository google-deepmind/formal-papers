module

public import PaperLib.Analysis.RadonTransform.BesselZero
public import PaperLib.Analysis.OrthogonalPolynomials.Hermite
public import PaperLib.Analysis.OrthogonalPolynomials.Laguerre

import PaperLib.Analysis.SpecialFunctions.HankelLargeArg
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Feldheim's Cosine Transform, Szegő's Bound, and Bessel–Laguerre Decay

This module develops analytic integral representations and uniform envelope estimates for the
classical Laguerre polynomials `PaperLib.Polynomial.laguerre` via the physicists' Hermite
polynomials
`PaperLib.Polynomial.physicistsHermite` and the zero-order Bessel function `Real.besselJ 0`:

1. **Scaled Rodrigues formula**: the `n`-th derivative of `t ↦ exp (-(a * t)) * t ^ n` equals
   `n ! * exp (-(a * x)) * L_n(a * x)`.
2. **Feldheim's Hermite–Laguerre cosine transform**: full-line and half-line Gaussian cosine
   integrals of `H_n(t) ^ 2`, their specialization at `y = 0` yielding the Gaussian `L²` norms of
   `H_n`, and sharpness witnesses establishing necessity of the `exp (-y ^ 2 / 2)` damping factor.
3. **Szegő's exponential bound**: `|L_n(u)| ≤ exp (u / 2)` and
   `|exp (-u) * L_n(u)| ≤ exp (-u / 2)` for `0 ≤ u`, with equality at `u = 0` and `1 < |L_1(3)|`.
4. **Watson–Hankel global `J_0` bound, Hankel–Laplace integral, and uniform `(n * u) ^ (-1 / 4)`
   decay**: global bound `|J_0(z)| ≤ √(2 / (π * z))` for `0 < z`, the integral identity
   `exp (-u) * L_n(u) = (n !)⁻¹ * ∫ t in Ioi 0, exp (-t) * t ^ n * J_0(2 * √(u * t))` for `0 ≤ u`,
   and the uniform decay `|exp (-u) * L_n(u)| ≤ (√π * (n * u) ^ (1 / 4))⁻¹` for `1 ≤ n` and `0 < u`.

## Main declarations

* `Polynomial.iteratedDeriv_exp_neg_mul_pow`: scaled Rodrigues formula for
  `PaperLib.Polynomial.laguerre`.
* `Polynomial.integrable_exp_neg_sq_mul_physicistsHermite_sq_mul_cos`,
  `Polynomial.integrableOn_Ioi_exp_neg_sq_mul_physicistsHermite_sq_mul_cos`: integrability of the
  Feldheim integrand on `ℝ` and `Set.Ioi 0`.
* `Polynomial.integral_exp_neg_sq_mul_physicistsHermite_sq_mul_cos`,
  `Polynomial.integral_Ioi_exp_neg_sq_mul_physicistsHermite_sq_mul_cos`: Feldheim's cosine
  transform identity on `ℝ` and `Set.Ioi 0`.
* `Polynomial.integral_exp_neg_sq_mul_physicistsHermite_sq`,
  `Polynomial.integral_Ioi_exp_neg_sq_mul_physicistsHermite_sq`: Gaussian `L²` norms of
  `PaperLib.Polynomial.physicistsHermite` on `ℝ` and `Set.Ioi 0`.
* `Polynomial.integral_Ioi_feldheim_ne_without_exp_zero`,
  `Polynomial.integral_Ioi_feldheim_ne_without_exp_one`: sharpness witnesses showing that the
  factor `Real.exp (-y ^ 2 / 2)` cannot be omitted.
* `Polynomial.abs_aeval_laguerre_le_exp_div_two`, `Polynomial.abs_exp_neg_mul_aeval_laguerre_le`,
  `Polynomial.abs_aeval_laguerre_zero_eq_one`, `Polynomial.one_lt_abs_aeval_laguerre_one_three`:
  Szegő's exponential bound and boundary/growth witnesses.
* `Real.abs_besselJ_zero_le_sqrt_two_div_pi_mul`: global Watson–Hankel bound for `Real.besselJ 0`
  on `(0, ∞)`.
* `Polynomial.integrableOn_Ioi_exp_neg_mul_pow_mul_besselJ_zero`,
  `Polynomial.exp_neg_mul_aeval_laguerre_eq_integral_besselJ`,
  `Polynomial.abs_exp_neg_mul_aeval_laguerre_le_rpow`: Hankel–Laplace integral representation and
  uniform `(n * u) ^ (-1 / 4)` decay of `exp (-u) * L_n(u)`.

## References

* K. Castillo, *On the positivity of a certain function related with the Digamma function*,
  arXiv:2210.14693 (2022) (source licensed under CC0 1.0).
-/

@[expose] public section

open PaperLib.Polynomial

noncomputable section

open Filter Set MeasureTheory
open scoped Nat Topology Real

namespace Polynomial

/-! ### 1. Scaled Rodrigues Formula for Classical Laguerre Polynomials -/

/-- **Scaled Rodrigues formula for classical Laguerre polynomials**: for all `n : ℕ` and
`a, x : ℝ`, the `n`-th derivative of `t ↦ exp (-(a * t)) * t ^ n` at `x` equals
`n ! * exp (-(a * x)) * L_n(a * x)`. -/
theorem iteratedDeriv_exp_neg_mul_pow (n : ℕ) (a x : ℝ) :
    iteratedDeriv n (fun t : ℝ ↦ Real.exp (-(a * t)) * t ^ n) x =
      (n ! : ℝ) * Real.exp (-(a * x)) * (laguerre n).aeval (a * x) := by
  have hfun : (fun t : ℝ ↦ Real.exp (-(a * t)) * t ^ n) =
      (fun t : ℝ ↦ Real.exp ((-a) * t)) * (fun t : ℝ ↦ t ^ n) := by ext t; simp [neg_mul]
  rw [hfun, iteratedDeriv_mul (by fun_prop) (by fun_prop), laguerre_def, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkle : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hexp := congrFun (iteratedDeriv_exp_const_mul k (-a)) x
  have hpow : iteratedDeriv (n - k) (fun t : ℝ ↦ t ^ n) x =
      (n.descFactorial (n - k) : ℝ) * x ^ k := by
    simp [Nat.sub_sub_self hkle]
  have hfac : (k ! : ℝ) * (n.descFactorial (n - k) : ℝ) = (n ! : ℝ) := by
    exact_mod_cast (by
      simpa [Nat.sub_sub_self hkle] using Nat.factorial_mul_descFactorial (Nat.sub_le n k))
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [hexp, hpow, neg_mul, map_mul, aeval_C, map_pow, aeval_X]
  simp only [eq_ratCast, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_neg, Rat.cast_one,
    Rat.cast_natCast]
  rw [show (-a) ^ k = (-1 : ℝ) ^ k * a ^ k by rw [← neg_one_mul a, mul_pow], mul_pow]
  field_simp [hkf]
  rw [← hfac]; ring

/-! ### 2. Feldheim's Cosine Transform and Gaussian `L²` Norms -/

private lemma ofReal_aeval_int (q : ℤ[X]) (t : ℝ) :
    ((q.aeval t : ℝ) : ℂ) = q.aeval (t : ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p r hp hr => simp [hp, hr]
  | monomial k c => simp

private lemma integrable_pow_mul_exp_neg_sq (k : ℕ) :
    Integrable (fun t : ℝ ↦ |t| ^ k * Real.exp (-t ^ 2)) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := 1) zero_lt_one (s := (k : ℝ))
    (by linarith [k.cast_nonneg (α := ℝ)])
  refine h.norm.congr ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), neg_one_mul, Real.rpow_natCast,
    abs_pow]

private lemma integrable_cexp_neg_sq_mul_eval_mul_cexp (p : ℂ[X]) (ω : ℝ) :
    Integrable (fun t : ℝ ↦
      Complex.exp (-(t : ℂ) ^ 2) * p.eval (t : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    refine (hp.add hq).congr (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Pi.add_apply]; rw [eval_add]; ring
  | monomial k c =>
    simp only [eval_monomial]
    refine ((integrable_pow_mul_exp_neg_sq k).const_mul ‖c‖).mono'
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2) *
        (c * (t : ℂ) ^ k) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))
        |>.aestronglyMeasurable) (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp, norm_mul, norm_pow,
      Complex.norm_real, Real.norm_eq_abs, show (-(t : ℂ) ^ 2).re = -t ^ 2 by simp [sq],
      show (Complex.I * (ω : ℂ) * (t : ℂ)).re = 0 by simp, Real.exp_zero, mul_one]
    exact le_of_eq (by ring)

/-- For every `n : ℕ` and frequency `ω : ℝ`, the Gaussian-weighted Hermite cosine integrand
`t ↦ exp (-t ^ 2) * H_n(t) ^ 2 * cos (ω * t)` is Lebesgue integrable on `ℝ`. -/
theorem integrable_exp_neg_sq_mul_physicistsHermite_sq_mul_cos (n : ℕ) (ω : ℝ) :
    Integrable
      (fun t : ℝ ↦ Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 * Real.cos (ω * t)) := by
  let p : ℂ[X] := ((physicistsHermite n) ^ 2).map (Int.castRingHom ℂ)
  have hc := Complex.reCLM.integrable_comp (integrable_cexp_neg_sq_mul_eval_mul_cexp p ω)
  refine hc.congr (Eventually.of_forall fun t ↦ ?_)
  dsimp only [Function.comp_apply, Complex.reCLM_apply, p]
  have hp : (((physicistsHermite n) ^ 2).map (Int.castRingHom ℂ)).eval (t : ℂ) =
      ((((physicistsHermite n).aeval t : ℝ) ^ 2 : ℝ) : ℂ) := by
    rw [Polynomial.map_pow, eval_pow, ← algebraMap_int_eq, eval_map_algebraMap,
      ← ofReal_aeval_int, Complex.ofReal_pow]
  rw [hp, show -(t : ℂ) ^ 2 = ((-t ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
    show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    ← Complex.ofReal_mul, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

/-- For every `n : ℕ` and frequency `ω : ℝ`, `t ↦ exp (-t ^ 2) * H_n(t) ^ 2 * cos (ω * t)` is
integrable on `Set.Ioi 0`. -/
theorem integrableOn_Ioi_exp_neg_sq_mul_physicistsHermite_sq_mul_cos (n : ℕ) (ω : ℝ) :
    IntegrableOn
      (fun t : ℝ ↦ Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 * Real.cos (ω * t))
      (Set.Ioi 0) :=
  (integrable_exp_neg_sq_mul_physicistsHermite_sq_mul_cos n ω).integrableOn

private def feldheimShift (ω : ℝ) (p : ℂ[X]) : ℂ[X] :=
  derivative p + C (Complex.I * (ω : ℂ)) * p

private lemma hasDerivAt_cexp_neg_sq_mul_physicistsHermite (k : ℕ) (z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (-w ^ 2) * (physicistsHermite k).aeval w)
      (-Complex.exp (-z ^ 2) * (physicistsHermite (k + 1)).aeval z) z := by
  have h1 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-w ^ 2)) (Complex.exp (-z ^ 2) * (-(2 * z))) z :=
    by simpa using ((hasDerivAt_pow 2 z).neg).cexp
  refine (h1.mul ((physicistsHermite k).hasDerivAt_aeval z)).congr_deriv ?_
  have hs := congrArg (aeval z) (physicistsHermite_succ_eq_two_mul_X_sub_derivative k)
  simp only [map_sub, map_mul, map_ofNat, aeval_X] at hs
  linear_combination Complex.exp (-z ^ 2) * hs

private lemma integral_cexp_neg_sq_mul_physicistsHermite_succ_mul (k : ℕ) (ω : ℝ) (p : ℂ[X]) :
    (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2) * (physicistsHermite (k + 1)).aeval (t : ℂ) *
        p.eval (t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      ∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2) * (physicistsHermite k).aeval (t : ℂ) *
        (feldheimShift ω p).eval (t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  let F : ℂ → ℂ := fun z ↦
    Complex.exp (-z ^ 2) * (physicistsHermite k).aeval z *
      (p.eval z * Complex.exp (Complex.I * (ω : ℂ) * z))
  let F' : ℝ → ℂ := fun t ↦
    Complex.exp (-(t : ℂ) ^ 2) * (physicistsHermite k).aeval (t : ℂ) *
      (feldheimShift ω p).eval (t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) -
    Complex.exp (-(t : ℂ) ^ 2) * (physicistsHermite (k + 1)).aeval (t : ℂ) *
      p.eval (t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ F (s : ℂ)) (F' t) t := fun t ↦ by
    have hd1 := hasDerivAt_cexp_neg_sq_mul_physicistsHermite k (t : ℂ)
    have hd2 : HasDerivAt (fun z : ℂ ↦ p.eval z * Complex.exp (Complex.I * (ω : ℂ) * z))
        ((feldheimShift ω p).eval (t : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) (t : ℂ) := by
      refine (p.hasDerivAt (t : ℂ)).mul
        (((hasDerivAt_id' (t : ℂ)).const_mul (Complex.I * (ω : ℂ))).cexp) |>.congr_deriv ?_
      rw [feldheimShift, eval_add, eval_mul, eval_C]; ring
    exact ((hd1.mul hd2).comp_ofReal).congr_deriv (by dsimp only [F']; ring)
  have hint_term : ∀ (m : ℕ) (q : ℂ[X]), Integrable (fun t : ℝ ↦
      Complex.exp (-(t : ℂ) ^ 2) * (physicistsHermite m).aeval (t : ℂ) * q.eval (t : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := fun m q ↦
    (integrable_cexp_neg_sq_mul_eval_mul_cexp ((physicistsHermite m).map (Int.castRingHom ℂ) * q)
      ω).congr (Eventually.of_forall fun t ↦ by
        dsimp only; rw [eval_mul, ← algebraMap_int_eq, eval_map_algebraMap]; ring)
  have h1 := hint_term k (feldheimShift ω p)
  have h2 := hint_term (k + 1) p
  have hf : Integrable (fun s : ℝ ↦ F (s : ℂ)) :=
    (hint_term k p).congr (Eventually.of_forall fun t ↦ by dsimp only [F]; ring)
  have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (h1.sub h2) hf
  rw [integral_sub h1 h2] at hzero
  exact (sub_eq_zero.mp hzero).symm

private lemma integral_cexp_neg_sq_mul_physicistsHermite_mul (k : ℕ) (ω : ℝ) (p : ℂ[X]) :
    (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2) * (physicistsHermite k).aeval (t : ℂ) *
        p.eval (t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      ∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2) * ((feldheimShift ω)^[k] p).eval (t : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) := by
  induction k generalizing p with
  | zero => simp
  | succ k ih =>
    rw [integral_cexp_neg_sq_mul_physicistsHermite_succ_mul, ih (feldheimShift ω p),
      Function.iterate_succ_apply]

private lemma feldheimShift_iterate_one (ω : ℝ) (m : ℕ) :
    (feldheimShift ω)^[m] 1 = C ((Complex.I * (ω : ℂ)) ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, feldheimShift, derivative_C, zero_add, ← C_mul, pow_succ']

private lemma integral_cexp_neg_sq_mul_physicistsHermite_cexp (m : ℕ) (ω : ℝ) :
    (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2) * (physicistsHermite m).aeval (t : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      (Complex.I * (ω : ℂ)) ^ m * (√Real.pi : ℂ) * Complex.exp (-(ω : ℂ) ^ 2 / 4) := by
  have h := integral_cexp_neg_sq_mul_physicistsHermite_mul m ω 1
  simp only [eval_one, mul_one, feldheimShift_iterate_one, eval_C] at h
  rw [h, show (fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2) * (Complex.I * (ω : ℂ)) ^ m *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ (Complex.I * (ω : ℂ)) ^ m *
        (Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)) * Complex.exp (-(1 : ℂ) * (t : ℂ) ^ 2)) by
        ext t; rw [neg_one_mul]; ring,
    integral_const_mul, fourierIntegral_gaussian (by simp : 0 < (1 : ℂ).re) (ω : ℂ),
    div_one, mul_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow]
  ring

private lemma feldheimShift_iterate_apply (ω : ℝ) (n : ℕ) (p : ℂ[X]) :
    (feldheimShift ω)^[n] p =
      ∑ j ∈ Finset.range (n + 1),
        C ((n.choose j : ℂ) * (Complex.I * (ω : ℂ)) ^ (n - j)) * derivative^[j] p := by
  set c : ℂ := Complex.I * (ω : ℂ)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, feldheimShift, map_sum, Finset.mul_sum]
    have h1 : ∑ i ∈ Finset.range (n + 1),
          derivative (C ((n.choose i : ℂ) * c ^ (n - i)) * derivative^[i] p) =
        ∑ i ∈ Finset.range (n + 1), C ((n.choose i : ℂ) * c ^ (n - i)) * derivative^[i + 1] p :=
      Finset.sum_congr rfl fun i _ ↦ by rw [derivative_C_mul, Function.iterate_succ_apply']
    have h2 : ∑ i ∈ Finset.range (n + 1),
          C c * (C ((n.choose i : ℂ) * c ^ (n - i)) * derivative^[i] p) =
        ∑ i ∈ Finset.range (n + 1),
          C ((n.choose i : ℂ) * c ^ (n + 1 - i)) * derivative^[i] p :=
      Finset.sum_congr rfl fun i hi ↦ by
        have hile : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [← mul_assoc, ← C_mul, show n + 1 - i = (n - i) + 1 by omega, pow_succ']
        congr 2; ring
    rw [h1, h2]
    conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
    conv_lhs => rw [Finset.sum_range_succ, Finset.sum_range_succ' _ n]
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero, Nat.choose_self,
      Nat.sub_self, pow_zero, Function.iterate_zero, id_eq]
    have hmid : ∑ k ∈ Finset.range n,
          C ((n.choose k : ℂ) * c ^ (n - k)) * derivative^[k + 1] p +
        ∑ k ∈ Finset.range n,
          C ((n.choose (k + 1) : ℂ) * c ^ (n + 1 - (k + 1))) * derivative^[k + 1] p =
        ∑ k ∈ Finset.range n,
          C (((n + 1).choose (k + 1) : ℂ) * c ^ (n + 1 - (k + 1))) * derivative^[k + 1] p := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.succ_sub_succ_eq_sub, Nat.choose_succ_succ n k, Nat.cast_add, add_mul, C_add,
        add_mul]
    linear_combination hmid

/-- **Feldheim's Hermite–Laguerre cosine transform on `ℝ`**: for all `n : ℕ` and `y : ℝ`,
`∫ t : ℝ, exp (-t ^ 2) * H_n(t) ^ 2 * cos (√2 * y * t) =
√π * 2 ^ n * n ! * exp (-y ^ 2 / 2) * L_n(y ^ 2)`. -/
theorem integral_exp_neg_sq_mul_physicistsHermite_sq_mul_cos (n : ℕ) (y : ℝ) :
    ∫ t : ℝ, Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 * Real.cos (√2 * y * t) =
      √Real.pi * (2 : ℝ) ^ n * (n ! : ℝ) * Real.exp (-y ^ 2 / 2) * (laguerre n).aeval (y ^ 2) := by
  set ω : ℝ := √2 * y
  let HnC : ℂ[X] := (physicistsHermite n).map (Int.castRingHom ℂ)
  have hre : ∫ t : ℝ,
        Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 * Real.cos (ω * t) =
      (∫ t : ℝ, Complex.exp (-(t : ℂ) ^ 2) * (physicistsHermite n).aeval (t : ℂ) *
        HnC.eval (t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))).re := by
    have hint : Integrable (fun t : ℝ ↦
        Complex.exp (-(t : ℂ) ^ 2) * (physicistsHermite n).aeval (t : ℂ) *
          HnC.eval (t : ℂ) * Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) :=
      (integrable_cexp_neg_sq_mul_eval_mul_cexp (HnC * HnC) ω).congr
        (Eventually.of_forall fun t ↦ by
          dsimp only [HnC]; rw [eval_mul, ← algebraMap_int_eq, eval_map_algebraMap]; ring)
    have hcomm := Complex.reCLM.integral_comp_comm hint
    dsimp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only [Function.comp_apply, Complex.reCLM_apply, HnC]
    rw [← algebraMap_int_eq, eval_map_algebraMap, ← ofReal_aeval_int,
      show -(t : ℂ) ^ 2 = ((-t ^ 2 : ℝ) : ℂ) by push_cast; ring, ← Complex.ofReal_exp,
      show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      mul_assoc (Real.exp (-t ^ 2) : ℂ), ← sq, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [hre, integral_cexp_neg_sq_mul_physicistsHermite_mul n ω HnC]
  have hexp_sum : (fun t : ℝ ↦ Complex.exp (-(t : ℂ) ^ 2) *
        ((feldheimShift ω)^[n] HnC).eval (t : ℂ) *
        Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) =
      fun t : ℝ ↦ ∑ j ∈ Finset.range (n + 1),
        ((n.choose j : ℂ) * (Complex.I * (ω : ℂ)) ^ (n - j) *
          (2 : ℂ) ^ j * (n.descFactorial j : ℂ)) *
        (Complex.exp (-(t : ℂ) ^ 2) * (physicistsHermite (n - j)).aeval (t : ℂ) *
          Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))) := by
    ext t
    rw [feldheimShift_iterate_apply, eval_finsetSum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hdj : (derivative^[j] HnC).eval (t : ℂ) =
        (2 : ℂ) ^ j * (n.descFactorial j : ℂ) * (physicistsHermite (n - j)).aeval (t : ℂ) := by
      dsimp only [HnC]
      rw [iterate_derivative_map, iterate_derivative_physicistsHermite, zsmul_eq_mul,
        ← C_eq_intCast, Polynomial.map_mul, Polynomial.map_C, eval_mul, eval_C,
        ← algebraMap_int_eq, eval_map_algebraMap]
      simp
    rw [eval_mul, eval_C, hdj]; ring
  rw [hexp_sum, integral_finsetSum _ fun j _ ↦ by
    refine Integrable.const_mul ?_ _
    refine (integrable_cexp_neg_sq_mul_eval_mul_cexp
      ((physicistsHermite (n - j)).map (Int.castRingHom ℂ)) ω).congr
      (Eventually.of_forall fun t ↦ ?_)
    dsimp only; rw [← algebraMap_int_eq, eval_map_algebraMap]]
  have hsum_eval : (∑ j ∈ Finset.range (n + 1),
        ∫ t : ℝ, ((n.choose j : ℂ) * (Complex.I * (ω : ℂ)) ^ (n - j) *
            (2 : ℂ) ^ j * (n.descFactorial j : ℂ)) *
          (Complex.exp (-(t : ℂ) ^ 2) * (physicistsHermite (n - j)).aeval (t : ℂ) *
            Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ)))) =
      ((√Real.pi * (2 : ℝ) ^ n * (n ! : ℝ) * Real.exp (-y ^ 2 / 2) *
        (laguerre n).aeval (y ^ 2) : ℝ) : ℂ) := by
    simp_rw [integral_const_mul, integral_cexp_neg_sq_mul_physicistsHermite_cexp]
    rw [← Finset.sum_range_reflect _ (n + 1), laguerre_def, map_sum, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmle : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    have hsub2 : n - (n - m) = m := Nat.sub_sub_self hmle
    have hfac : (m ! : ℂ) * (n.descFactorial (n - m) : ℂ) = (n ! : ℂ) := by
      exact_mod_cast (by simpa [hsub2] using Nat.factorial_mul_descFactorial (Nat.sub_le n m))
    have hmf : (m ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hω_sq : (ω : ℂ) ^ 2 = 2 * (y : ℂ) ^ 2 := by
      dsimp only [ω]; push_cast
      rw [mul_pow, ← Complex.ofReal_pow, Real.sq_sqrt zero_le_two]; push_cast; ring
    have hIω : (Complex.I * (ω : ℂ)) ^ m * (Complex.I * (ω : ℂ)) ^ m =
        (-1 : ℂ) ^ m * (2 : ℂ) ^ m * ((y : ℂ) ^ 2) ^ m := by
      rw [← mul_pow, show (Complex.I * (ω : ℂ)) * (Complex.I * (ω : ℂ)) =
        Complex.I ^ 2 * (ω : ℂ) ^ 2 by ring, Complex.I_sq, hω_sq,
        show (-1 : ℂ) * (2 * (y : ℂ) ^ 2) = (-1 : ℂ) * 2 * (y : ℂ) ^ 2 by ring, mul_pow, mul_pow]
    have h2pow : (2 : ℂ) ^ (n - m) * (2 : ℂ) ^ m = (2 : ℂ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hmle]
    have hexp_eq : Complex.exp (-(ω : ℂ) ^ 2 / 4) = (Real.exp (-y ^ 2 / 2) : ℂ) := by
      rw [Complex.ofReal_exp, hω_sq]; congr 1; push_cast; ring
    rw [hsub2, Nat.choose_symm hmle, hexp_eq]
    simp only [map_mul, aeval_C, map_pow, aeval_X, eq_ratCast, Rat.cast_div, Rat.cast_mul,
      Rat.cast_pow, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Complex.ofReal_mul,
      Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_natCast]
    have hexp_rhs : Complex.exp (-(y : ℂ) ^ 2 / 2) = (Real.exp (-y ^ 2 / 2) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hexp_rhs]
    calc (n.choose m : ℂ) * (Complex.I * (ω : ℂ)) ^ m * (2 : ℂ) ^ (n - m) *
          (n.descFactorial (n - m) : ℂ) *
          ((Complex.I * (ω : ℂ)) ^ m * (√Real.pi : ℂ) * (Real.exp (-y ^ 2 / 2) : ℂ))
        = ((Complex.I * (ω : ℂ)) ^ m * (Complex.I * (ω : ℂ)) ^ m) *
          ((2 : ℂ) ^ (n - m) * (n.choose m : ℂ) * (n.descFactorial (n - m) : ℂ) *
            (√Real.pi : ℂ) * (Real.exp (-y ^ 2 / 2) : ℂ)) := by ring
      _ = ((2 : ℂ) ^ (n - m) * (2 : ℂ) ^ m) *
          ((-1 : ℂ) ^ m * (n.choose m : ℂ) * (n.descFactorial (n - m) : ℂ) *
            (√Real.pi : ℂ) * (Real.exp (-y ^ 2 / 2) : ℂ) * ((y : ℂ) ^ 2) ^ m) := by
          rw [hIω]; ring
      _ = (√Real.pi : ℂ) * (2 : ℂ) ^ n * (n ! : ℂ) * (Real.exp (-y ^ 2 / 2) : ℂ) *
          ((-1 : ℂ) ^ m * (n.choose m : ℂ) / (m ! : ℂ) * ((y : ℂ) ^ 2) ^ m) := by
          rw [h2pow]; field_simp [hmf]; rw [← hfac]; ring
  rw [hsum_eval, Complex.ofReal_re]

/-- **Feldheim's Hermite–Laguerre cosine transform on `(0, ∞)`**: for all `n : ℕ` and `y : ℝ`,
`∫ t in Set.Ioi 0, exp (-t ^ 2) * H_n(t) ^ 2 * cos (√2 * y * t) =
√π * 2 ^ (n - 1) * n ! * exp (-y ^ 2 / 2) * L_n(y ^ 2)`. -/
theorem integral_Ioi_exp_neg_sq_mul_physicistsHermite_sq_mul_cos (n : ℕ) (y : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 * Real.cos (√2 * y * t) =
      √Real.pi * (2 : ℝ) ^ ((n : ℤ) - 1) * (n ! : ℝ) * Real.exp (-y ^ 2 / 2) *
        (laguerre n).aeval (y ^ 2) := by
  let f : ℝ → ℝ := fun t ↦
    Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 * Real.cos (√2 * y * t)
  have heven : ∀ t : ℝ, f (-t) = f t := fun t ↦ by
    dsimp only [f]
    rw [neg_sq, physicistsHermite_aeval_neg, mul_pow, ← pow_mul, mul_comm n 2, pow_mul,
      neg_one_sq, one_pow, one_mul, mul_neg, Real.cos_neg]
  have hIic : ∫ t in Set.Iic (0 : ℝ), f t = ∫ t in Set.Ioi (0 : ℝ), f t := by
    calc ∫ t in Set.Iic (0 : ℝ), f t
        = ∫ t in Set.Ioi (0 : ℝ), f (-t) := by simpa [f] using (integral_comp_neg_Ioi 0 f).symm
      _ = ∫ t in Set.Ioi (0 : ℝ), f t :=
          setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ heven t
  have hfull := integral_exp_neg_sq_mul_physicistsHermite_sq_mul_cos n y
  change ∫ t : ℝ, f t = _ at hfull
  rw [← integral_add_compl measurableSet_Ioi
    (integrable_exp_neg_sq_mul_physicistsHermite_sq_mul_cos n (√2 * y)),
    compl_Ioi, hIic, ← two_mul] at hfull
  have hzpow : (2 : ℝ) ^ ((n : ℤ) - 1) = (2 : ℝ) ^ n / 2 := by
    rw [zpow_sub₀ two_ne_zero, zpow_natCast, zpow_one]
  change ∫ t in Set.Ioi (0 : ℝ), f t = _
  rw [hzpow]; linarith

/-- **Full-line Gaussian `L²` norm of physicists' Hermite polynomials**:
`∫ t : ℝ, exp (-t ^ 2) * H_n(t) ^ 2 = √π * 2 ^ n * n !`. -/
theorem integral_exp_neg_sq_mul_physicistsHermite_sq (n : ℕ) :
    ∫ t : ℝ, Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 =
      √Real.pi * (2 : ℝ) ^ n * (n ! : ℝ) := by
  simpa using integral_exp_neg_sq_mul_physicistsHermite_sq_mul_cos n 0

/-- **Half-line Gaussian `L²` norm of physicists' Hermite polynomials**:
`∫ t in Set.Ioi 0, exp (-t ^ 2) * H_n(t) ^ 2 = √π * 2 ^ (n - 1) * n !`. -/
theorem integral_Ioi_exp_neg_sq_mul_physicistsHermite_sq (n : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 =
      √Real.pi * (2 : ℝ) ^ ((n : ℤ) - 1) * (n ! : ℝ) := by
  simpa using integral_Ioi_exp_neg_sq_mul_physicistsHermite_sq_mul_cos n 0

/-- Sharpness witness at `n = 0`: for every `y ≠ 0`, omitting the Gaussian damping factor
`Real.exp (-y ^ 2 / 2)` falsifies Feldheim's half-line identity. -/
theorem integral_Ioi_feldheim_ne_without_exp_zero {y : ℝ} (hy : y ≠ 0) :
    ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-t ^ 2) * ((physicistsHermite 0).aeval t) ^ 2 * Real.cos (√2 * y * t) ≠
      √Real.pi * (2 : ℝ) ^ ((0 : ℤ) - 1) * (0 ! : ℝ) * (laguerre 0).aeval (y ^ 2) := by
  rw [integral_Ioi_exp_neg_sq_mul_physicistsHermite_sq_mul_cos 0 y, aeval_laguerre_zero]
  norm_num
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp : Real.exp (-y ^ 2 / 2) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith [sq_pos_of_ne_zero hy])
  intro heq; nlinarith

/-- Sharpness witness at `n = 1, y = 2`: omitting `Real.exp (-y ^ 2 / 2)` falsifies Feldheim's
half-line identity at positive degree. -/
theorem integral_Ioi_feldheim_ne_without_exp_one :
    ∫ t in Set.Ioi (0 : ℝ),
        Real.exp (-t ^ 2) * ((physicistsHermite 1).aeval t) ^ 2 * Real.cos (√2 * 2 * t) ≠
      √Real.pi * (2 : ℝ) ^ ((1 : ℤ) - 1) * (1 ! : ℝ) * (laguerre 1).aeval ((2 : ℝ) ^ 2) := by
  rw [integral_Ioi_exp_neg_sq_mul_physicistsHermite_sq_mul_cos 1 2, aeval_laguerre_one]
  norm_num
  have hpi : 0 < √Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have hexp : Real.exp (-2 : ℝ) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  intro heq; nlinarith

/-! ### 3. Szegő's Exponential Bound for Laguerre Polynomials -/

/-- **Szegő's exponential bound for Laguerre polynomials**: for all `n : ℕ` and `0 ≤ u`,
`|(laguerre n).aeval u| ≤ Real.exp (u / 2)`. -/
theorem abs_aeval_laguerre_le_exp_div_two (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |(laguerre n).aeval u| ≤ Real.exp (u / 2) := by
  set y : ℝ := √u
  have hy2 : y ^ 2 = u := Real.sq_sqrt hu
  set c : ℝ := √Real.pi * (2 : ℝ) ^ n * (n ! : ℝ)
  have hc : 0 < c := by positivity
  have h1 : c * Real.exp (-u / 2) * |(laguerre n).aeval u| =
      |∫ t : ℝ,
        Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 * Real.cos (√2 * y * t)| := by
    rw [integral_exp_neg_sq_mul_physicistsHermite_sq_mul_cos n y, hy2]
    have hprod : √Real.pi * (2 : ℝ) ^ n * (n ! : ℝ) * Real.exp (-u / 2) *
        (laguerre n).aeval u = (c * Real.exp (-u / 2)) * (laguerre n).aeval u := rfl
    rw [hprod, abs_mul, abs_of_pos (mul_pos hc (Real.exp_pos _))]
  have h2 : |∫ t : ℝ,
        Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 * Real.cos (√2 * y * t)| ≤ c := by
    calc |∫ t : ℝ,
          Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 * Real.cos (√2 * y * t)|
        ≤ ∫ t : ℝ,
            |Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 * Real.cos (√2 * y * t)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t : ℝ, Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 := by
          refine integral_mono
            (integrable_exp_neg_sq_mul_physicistsHermite_sq_mul_cos n (√2 * y)).abs ?_ fun t ↦ ?_
          · simpa using integrable_exp_neg_sq_mul_physicistsHermite_sq_mul_cos n 0
          · have hnn : 0 ≤ Real.exp (-t ^ 2) * ((physicistsHermite n).aeval t) ^ 2 := by positivity
            rw [abs_mul, abs_of_nonneg hnn]
            exact mul_le_of_le_one_right hnn (Real.abs_cos_le_one _)
      _ = c := integral_exp_neg_sq_mul_physicistsHermite_sq n
  have h3 : Real.exp (-u / 2) * |(laguerre n).aeval u| ≤ 1 := by
    refine le_of_mul_le_mul_left ?_ hc
    rwa [← mul_assoc, mul_one, h1]
  calc |(laguerre n).aeval u|
      = Real.exp (u / 2) * (Real.exp (-u / 2) * |(laguerre n).aeval u|) := by
        rw [← mul_assoc, ← Real.exp_add, show u / 2 + -u / 2 = 0 by ring, Real.exp_zero, one_mul]
    _ ≤ Real.exp (u / 2) * 1 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
    _ = Real.exp (u / 2) := mul_one _

/-- **Weighted Szegő bound**: for all `n : ℕ` and `0 ≤ u`,
`|Real.exp (-u) * (laguerre n).aeval u| ≤ Real.exp (-u / 2)`. -/
theorem abs_exp_neg_mul_aeval_laguerre_le (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |Real.exp (-u) * (laguerre n).aeval u| ≤ Real.exp (-u / 2) := by
  rw [abs_mul, abs_of_pos (Real.exp_pos (-u))]
  calc Real.exp (-u) * |(laguerre n).aeval u|
      ≤ Real.exp (-u) * Real.exp (u / 2) :=
        mul_le_mul_of_nonneg_left (abs_aeval_laguerre_le_exp_div_two n hu) (Real.exp_pos _).le
    _ = Real.exp (-u / 2) := by rw [← Real.exp_add]; congr 1; ring

/-- Sharpness witness for Szegő's bound at `u = 0`: `|(laguerre n).aeval 0| = 1` for every
`n : ℕ`. -/
theorem abs_aeval_laguerre_zero_eq_one (n : ℕ) :
    |(laguerre n).aeval (0 : ℝ)| = 1 := by simp

/-- Unboundedness witness without damping: `1 < |(laguerre 1).aeval 3|` since `L_1(3) = -2`. -/
theorem one_lt_abs_aeval_laguerre_one_three :
    1 < |(laguerre 1).aeval (3 : ℝ)| := by rw [aeval_laguerre_one]; norm_num

end Polynomial

/-! ### 4. Global Watson–Hankel Bound, Hankel–Laplace Integral, and Fourth-Root Decay -/

namespace Real

/-- **Global Watson–Hankel bound for `Real.besselJ 0`**: for every `0 < z`,
`|Real.besselJ 0 z| ≤ √(2 / (Real.pi * z))`. -/
theorem abs_besselJ_zero_le_sqrt_two_div_pi_mul {z : ℝ} (hz : 0 < z) :
    |Real.besselJ 0 z| ≤ √(2 / (Real.pi * z)) := by
  have hrep := Real.besselJ_eq_sqrt_mul_re_hankelAmplitude (ν := 0) (by norm_num) hz
  have hamp : ‖Complex.hankelAmplitude 0 z‖ ≤ 1 := by
    rw [Complex.hankelAmplitude_def,
      show ((0 : ℝ) : ℂ) + 1 / 2 = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
      show ((0 : ℝ) : ℂ) - 1 / 2 = ((1 / 2 - 1 : ℝ) : ℂ) by push_cast; ring,
      Complex.Gamma_ofReal, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.Gamma_pos_of_pos (by norm_num))]
    have hintC := Complex.hankelAmplitudeIntegrable_of_pos (ν := 0) (by norm_num) hz
    rw [Complex.hankelAmplitudeIntegrable_def,
      show ((0 : ℝ) : ℂ) - 1 / 2 = ((1 / 2 - 1 : ℝ) : ℂ) by push_cast; ring] at hintC
    have hintR : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ (1 / 2 - 1 : ℝ)) (Ioi 0) :=
      Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)
    have hint_le : ‖∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((1 / 2 - 1 : ℝ) : ℂ)) *
          (1 + Complex.I * (u : ℂ) / (2 * (z : ℂ))) ^ ((1 / 2 - 1 : ℝ) : ℂ)‖ ≤
        Real.Gamma (1 / 2) := by
      calc ‖∫ u in Ioi (0 : ℝ), (Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((1 / 2 - 1 : ℝ) : ℂ)) *
              (1 + Complex.I * (u : ℂ) / (2 * (z : ℂ))) ^ ((1 / 2 - 1 : ℝ) : ℂ)‖
          ≤ ∫ u in Ioi (0 : ℝ), ‖(Real.exp (-u) : ℂ) * ((u : ℂ) ^ ((1 / 2 - 1 : ℝ) : ℂ)) *
              (1 + Complex.I * (u : ℂ) / (2 * (z : ℂ))) ^ ((1 / 2 - 1 : ℝ) : ℂ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (1 / 2 - 1 : ℝ) := by
            refine setIntegral_mono_on hintC.norm hintR measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
            let w : ℂ := 1 + Complex.I * (u : ℂ) / (2 * (z : ℂ))
            have hw_re : w.re = 1 := by
              change (1 + Complex.I * (u : ℂ) / (2 * (z : ℂ))).re = 1
              rw [show 1 + Complex.I * (u : ℂ) / (2 * (z : ℂ)) =
                1 + ((u / (2 * z) : ℝ) : ℂ) * Complex.I by push_cast; ring,
                Complex.add_re, Complex.one_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
                add_zero]
            have hw1 : 1 ≤ ‖w‖ := by
              calc (1 : ℝ) = |w.re| := by rw [hw_re]; norm_num
                _ ≤ ‖w‖ := Complex.abs_re_le_norm w
            have hw_ne : w ≠ 0 := by intro h0; rw [h0, norm_zero] at hw1; linarith
            have hw_pow : ‖w ^ ((1 / 2 - 1 : ℝ) : ℂ)‖ ≤ 1 := by
              rw [Complex.norm_cpow_of_ne_zero hw_ne, Complex.ofReal_re, Complex.ofReal_im,
                mul_zero, Real.exp_zero, div_one]
              exact (Real.rpow_le_rpow_of_nonpos zero_lt_one hw1 (by norm_num)).trans_eq
                (Real.one_rpow _)
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _), ← Complex.ofReal_cpow hu.le, Complex.norm_real,
              Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hu _)]
            exact mul_le_of_le_one_right (by positivity) hw_pow
        _ = Real.Gamma (1 / 2) := (Real.Gamma_eq_integral (by norm_num : (0 : ℝ) < 1 / 2)).symm
    have hG_pos : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
    exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hG_pos.le)).trans_eq
      (inv_mul_cancel₀ hG_pos.ne')
  rw [hrep, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_of_le_one_right (Real.sqrt_nonneg _) ?_
  calc |(Complex.exp (Complex.I * (Real.hankelPhase 0 z : ℂ)) * Complex.hankelAmplitude 0 z).re|
      ≤ ‖Complex.exp (Complex.I * (Real.hankelPhase 0 z : ℂ)) * Complex.hankelAmplitude 0 z‖ :=
        Complex.abs_re_le_norm _
    _ = ‖Complex.hankelAmplitude 0 z‖ := by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
    _ ≤ 1 := hamp

end Real

namespace Polynomial

private lemma integrableOn_Ioi_exp_neg_mul_pow (m : ℕ) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ m) (Set.Ioi 0) := by
  have h := Real.GammaIntegral_convergent (s := (m : ℝ) + 1) (by positivity)
  refine h.congr_fun (fun t (_ht : 0 < t) ↦ ?_) measurableSet_Ioi
  dsimp only; rw [add_sub_cancel_right, Real.rpow_natCast]

private lemma integral_Ioi_exp_neg_mul_pow (m : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ m = (m ! : ℝ) := by
  have h := (Real.Gamma_eq_integral (s := (m : ℝ) + 1) (by positivity)).symm.trans
    (Real.Gamma_nat_eq_factorial m)
  refine (setIntegral_congr_fun measurableSet_Ioi fun t (_ht : 0 < t) ↦ ?_).trans h
  rw [add_sub_cancel_right, Real.rpow_natCast]

/-- For all `n : ℕ` and `0 ≤ u`, the Hankel–Laplace integrand
`t ↦ exp (-t) * t ^ n * J_0(2 * √(u * t))` is integrable on `Set.Ioi 0`. -/
theorem integrableOn_Ioi_exp_neg_mul_pow_mul_besselJ_zero (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ n * Real.besselJ 0 (2 * √(u * t)))
      (Set.Ioi 0) := by
  rcases hu.eq_or_lt with rfl | hu_pos
  · exact (integrableOn_Ioi_exp_neg_mul_pow n).congr_fun (fun t _ ↦ by simp) measurableSet_Ioi
  · have hcont : ContinuousOn
        (fun t : ℝ ↦ Real.exp (-t) * t ^ n * Real.besselJ 0 (2 * √(u * t))) (Set.Ioi 0) := by
      have hb : Continuous (Real.besselJ 0) := by simpa using Real.continuous_besselJ_natCast 0
      exact ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t) * t ^ n).mul
        (hb.comp (by fun_prop : Continuous fun t : ℝ ↦ 2 * √(u * t)))).continuousOn
    refine (integrableOn_Ioi_exp_neg_mul_pow n).mono'
      (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hpos : 0 < 2 * √(u * t) := by positivity
    have hJ : |Real.besselJ 0 (2 * √(u * t))| ≤ 1 := by
      simpa using Real.abs_besselJ_le_div_Gamma (by norm_num : (-1 / 2 : ℝ) < 0) hpos
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos ht n)]
    exact mul_le_of_le_one_right (by positivity) hJ

private lemma sum_choose_mul_choose_eq (n k : ℕ) :
    ∑ m ∈ Finset.range (n + 1), k.choose m * n.choose m = (n + k).choose k := by
  calc ∑ m ∈ Finset.range (n + 1), k.choose m * n.choose m
      = ∑ m ∈ Finset.range (n + 1), k.choose m * n.choose (n - m) :=
        Finset.sum_congr rfl fun m hm ↦ by
          rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
    _ = ∑ ij ∈ Finset.antidiagonal n, k.choose ij.1 * n.choose ij.2 :=
        (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j ↦ k.choose i * n.choose j) n).symm
    _ = (k + n).choose n := (Nat.add_choose_eq k n n).symm
    _ = (n + k).choose k := by rw [add_comm k n, ← Nat.choose_symm_add]

private lemma hasSum_exp_neg_mul_aeval_laguerre (n : ℕ) (u : ℝ) :
    HasSum (fun k : ℕ ↦ (-u) ^ k * ((n + k).choose k : ℝ) / (k ! : ℝ))
      (Real.exp (-u) * (laguerre n).aeval u) := by
  let g : ℕ → ℕ → ℝ := fun m k ↦
    (-u) ^ k / (k ! : ℝ) * ((k.choose m : ℝ) * (n.choose m : ℝ))
  have hg : ∀ m ∈ Finset.range (n + 1), HasSum (g m)
      (Real.exp (-u) * ((-1 : ℝ) ^ m * (n.choose m : ℝ) / (m ! : ℝ) * u ^ m)) := by
    intro m _
    have hzero : ∑ k ∈ Finset.range m, g m k = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        dsimp [g]; rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]; simp
    rw [← hasSum_nat_add_iff' m, hzero, sub_zero]
    have hexp : HasSum (fun j : ℕ ↦ (-u) ^ j / (j ! : ℝ)) (Real.exp (-u)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (-u)
    refine (hexp.mul_right ((-1 : ℝ) ^ m * (n.choose m : ℝ) / (m ! : ℝ) * u ^ m)).congr_fun
      fun j ↦ ?_
    dsimp [g]
    have hfac : ((j + m).choose m : ℝ) * (m ! : ℝ) * (j ! : ℝ) = ((j + m)! : ℝ) := by
      exact_mod_cast (by
        simpa [Nat.add_sub_cancel] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left m j))
    have hmf : (m ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hjf : (j ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hjmf : ((j + m)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (j + m).factorial_ne_zero
    rw [pow_add (-u) j m, show (-u) ^ m = (-1 : ℝ) ^ m * u ^ m by rw [← neg_one_mul u, mul_pow]]
    field_simp [hmf, hjf, hjmf]
    rw [← hfac]; ring
  have hsum := hasSum_sum hg
  have hrhs : ∑ m ∈ Finset.range (n + 1),
        Real.exp (-u) * ((-1 : ℝ) ^ m * (n.choose m : ℝ) / (m ! : ℝ) * u ^ m) =
      Real.exp (-u) * (laguerre n).aeval u := by
    rw [laguerre_def, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_mul, aeval_C, map_pow, aeval_X]; simp [eq_ratCast]
  rw [hrhs] at hsum
  refine hsum.congr_fun fun k ↦ ?_
  dsimp [g]; rw [← Finset.mul_sum]
  have hch : ∑ m ∈ Finset.range (n + 1), (k.choose m : ℝ) * (n.choose m : ℝ) =
      ((n + k).choose k : ℝ) := by exact_mod_cast sum_choose_mul_choose_eq n k
  rw [hch, mul_div_right_comm]

/-- **Hankel–Laplace integral representation of Laguerre polynomials**: for all `n : ℕ` and
`0 ≤ u`, `exp (-u) * L_n(u) = (n !)⁻¹ * ∫ t in Set.Ioi 0, exp (-t) * t ^ n * J_0(2 * √(u * t))`. -/
theorem exp_neg_mul_aeval_laguerre_eq_integral_besselJ (n : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    Real.exp (-u) * (laguerre n).aeval u =
      ((n ! : ℝ))⁻¹ *
        ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ n * Real.besselJ 0 (2 * √(u * t)) := by
  let F : ℕ → ℝ → ℝ := fun k t ↦
    ((-1 : ℝ) ^ k * u ^ k / ((k ! : ℝ) ^ 2)) * (Real.exp (-t) * t ^ (n + k))
  have hF_int : ∀ k : ℕ, Integrable (F k) (volume.restrict (Set.Ioi 0)) := fun k ↦
    (integrableOn_Ioi_exp_neg_mul_pow (n + k)).const_mul _
  have hnorm_int : ∀ k : ℕ, ∫ t in Set.Ioi (0 : ℝ), ‖F k t‖ =
      (n ! : ℝ) * (((n + k).choose k : ℝ) * u ^ k / (k ! : ℝ)) := fun k ↦ by
    have hcongr : ∫ t in Set.Ioi (0 : ℝ), ‖F k t‖ =
        (u ^ k / ((k ! : ℝ) ^ 2)) * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ (n + k) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      dsimp [F]
      rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg (pow_nonneg hu k), abs_of_pos (pow_pos (Nat.cast_pos.mpr k.factorial_pos) 2),
        abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos ht _)]
    rw [hcongr, integral_Ioi_exp_neg_mul_pow]
    have hfac : ((n + k).choose k : ℝ) * (k ! : ℝ) * (n ! : ℝ) = ((n + k)! : ℝ) := by
      exact_mod_cast (by
        simpa [Nat.add_sub_cancel] using
          Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n))
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hkf]; rw [← hfac]; ring
  have hF_sum : Summable fun k : ℕ ↦ ∫ t in Set.Ioi (0 : ℝ), ‖F k t‖ := by
    simp_rw [hnorm_int]
    refine Summable.mul_left (n ! : ℝ) ?_
    refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
      ((Real.summable_pow_div_factorial (2 * u)).mul_left ((2 : ℝ) ^ n))
    have hch : ((n + k).choose k : ℝ) ≤ (2 : ℝ) ^ (n + k) := by
      exact_mod_cast (n + k).choose_le_two_pow k
    calc ((n + k).choose k : ℝ) * u ^ k / (k ! : ℝ)
        ≤ (2 : ℝ) ^ (n + k) * u ^ k / (k ! : ℝ) := by gcongr
      _ = (2 : ℝ) ^ n * ((2 * u) ^ k / (k ! : ℝ)) := by rw [pow_add, mul_pow]; ring
  have hdom := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  have hpt : ∫ t in Set.Ioi (0 : ℝ), (∑' k : ℕ, F k t) =
      ∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ n * Real.besselJ 0 (2 * √(u * t)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hbessel : HasSum (fun k : ℕ ↦ F k t)
        (Real.exp (-t) * t ^ n * Real.besselJ 0 (2 * √(u * t))) := by
      have hs := (Real.hasSum_besselJ_natCast 0 (2 * √(u * t))).mul_left (Real.exp (-t) * t ^ n)
      simp only [Nat.cast_zero, add_zero] at hs
      refine hs.congr_fun fun k ↦ ?_
      dsimp [F]
      have hsq : (2 * √(u * t) / 2) ^ (2 * k) = u ^ k * t ^ k := by
        rw [mul_div_cancel_left₀ _ two_ne_zero, pow_mul, Real.sq_sqrt (mul_nonneg hu ht.le),
          mul_pow]
      rw [hsq, pow_add, sq (k ! : ℝ)]; ring
    exact hbessel.tsum_eq
  rw [hpt] at hdom
  have hdom' := hdom.mul_left ((n ! : ℝ))⁻¹
  refine (hasSum_exp_neg_mul_aeval_laguerre n u).unique (hdom'.congr_fun fun k ↦ ?_)
  dsimp [F]
  rw [integral_const_mul, integral_Ioi_exp_neg_mul_pow]
  have hfac : ((n + k).choose k : ℝ) * (k ! : ℝ) * (n ! : ℝ) = ((n + k)! : ℝ) := by
    exact_mod_cast (by
      simpa [Nat.add_sub_cancel] using
        Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left k n))
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  rw [show (-u) ^ k = (-1 : ℝ) ^ k * u ^ k by rw [← neg_one_mul u, mul_pow]]
  field_simp [hkf, hnf]; rw [← hfac]; ring

/-- **Uniform fourth-root Bessel–Laguerre decay**: for all `1 ≤ n` and `0 < u`,
`|Real.exp (-u) * (laguerre n).aeval u| ≤ (√Real.pi * ((n : ℝ) * u) ^ (1 / 4 : ℝ))⁻¹`. -/
theorem abs_exp_neg_mul_aeval_laguerre_le_rpow {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : 0 < u) :
    |Real.exp (-u) * (laguerre n).aeval u| ≤
      (√Real.pi * ((n : ℝ) * u) ^ (1 / 4 : ℝ))⁻¹ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le zero_lt_one hn)
  have hnf_pos : (0 : ℝ) < (n ! : ℝ) := Nat.cast_pos.mpr n.factorial_pos
  let g : ℝ → ℝ := fun t ↦ Real.exp (-t) * t ^ n * ((n : ℝ) / t) ^ (1 / 4 : ℝ)
  let M : ℝ → ℝ := fun t ↦
    (3 / 4 : ℝ) * (Real.exp (-t) * t ^ n) + ((n : ℝ) / 4) * (Real.exp (-t) * t ^ (n - 1))
  have hM_int : IntegrableOn M (Set.Ioi 0) :=
    ((integrableOn_Ioi_exp_neg_mul_pow n).const_mul (3 / 4)).add
      ((integrableOn_Ioi_exp_neg_mul_pow (n - 1)).const_mul ((n : ℝ) / 4))
  have hg_le_M : ∀ t ∈ Set.Ioi (0 : ℝ), g t ≤ M t := fun t (ht : 0 < t) ↦ by
    set z : ℝ := ((n : ℝ) / t) ^ (1 / 4 : ℝ)
    have hz4 : z ^ 4 = (n : ℝ) / t := by
      dsimp [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
    have hz_le : z ≤ 3 / 4 + z ^ 4 / 4 := by
      have hsq : 0 ≤ (z - 1) ^ 2 * ((z + 1) ^ 2 + 2) / 4 := by positivity
      linarith [show 3 / 4 + z ^ 4 / 4 - z = (z - 1) ^ 2 * ((z + 1) ^ 2 + 2) / 4 by ring]
    have htn : t ^ n * ((n : ℝ) / t) = (n : ℝ) * t ^ (n - 1) := by
      have hpow : t ^ n = t ^ (n - 1) * t := by conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      rw [hpow]; field_simp [ht.ne']
    calc g t = Real.exp (-t) * t ^ n * z := rfl
      _ ≤ Real.exp (-t) * t ^ n * (3 / 4 + z ^ 4 / 4) :=
          mul_le_mul_of_nonneg_left hz_le (by positivity)
      _ = M t := by dsimp [M]; rw [hz4]; linear_combination (Real.exp (-t) / 4) * htn
  have hg_int : IntegrableOn g (Set.Ioi 0) := by
    have hcont : ContinuousOn g (Set.Ioi 0) := fun t (ht : 0 < t) ↦
      (((by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-s) * s ^ n).continuousAt).mul
        ((continuousAt_const.div continuousAt_id ht.ne').rpow_const
          (Or.inl (div_ne_zero hn_pos.ne' ht.ne')))).continuousWithinAt
    refine hM_int.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hg_nn : 0 ≤ g t := by dsimp [g]; positivity
    rw [Real.norm_eq_abs, abs_of_nonneg hg_nn]; exact hg_le_M t ht
  have hg_int_le : ∫ t in Set.Ioi (0 : ℝ), g t ≤ (n ! : ℝ) := by
    have hfac1 : (n : ℝ) * ((n - 1)! : ℝ) = (n ! : ℝ) := by
      exact_mod_cast Nat.mul_factorial_pred (Nat.one_le_iff_ne_zero.mp hn)
    calc ∫ t in Set.Ioi (0 : ℝ), g t
        ≤ ∫ t in Set.Ioi (0 : ℝ), M t := setIntegral_mono_on hg_int hM_int measurableSet_Ioi hg_le_M
      _ = (3 / 4 : ℝ) * (n ! : ℝ) + ((n : ℝ) / 4) * ((n - 1)! : ℝ) := by
          dsimp [M]
          rw [integral_add ((integrableOn_Ioi_exp_neg_mul_pow n).const_mul _)
            ((integrableOn_Ioi_exp_neg_mul_pow (n - 1)).const_mul _),
            integral_const_mul, integral_const_mul, integral_Ioi_exp_neg_mul_pow,
            integral_Ioi_exp_neg_mul_pow]
      _ = (n ! : ℝ) := by linear_combination (1 / 4 : ℝ) * hfac1
  set c : ℝ := (√Real.pi * ((n : ℝ) * u) ^ (1 / 4 : ℝ))⁻¹
  have hc_nn : 0 ≤ c := by dsimp [c]; positivity
  have hpt_le : ∀ t ∈ Set.Ioi (0 : ℝ),
      |Real.exp (-t) * t ^ n * Real.besselJ 0 (2 * √(u * t))| ≤ c * g t := by
    intro t (ht : 0 < t)
    have h2pos : 0 < 2 * √(u * t) := by positivity
    have hJ := Real.abs_besselJ_zero_le_sqrt_two_div_pi_mul h2pos
    have hsimp : √(2 / (Real.pi * (2 * √(u * t)))) = c * ((n : ℝ) / t) ^ (1 / 4 : ℝ) := by
      have hut : √(u * t) = (u * t) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      have h14 : √((u * t) ^ (1 / 2 : ℝ)) = (u * t) ^ (1 / 4 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ u * t)]; norm_num
      have hsplit : ((n : ℝ) * u) ^ (1 / 4 : ℝ) * (t / (n : ℝ)) ^ (1 / 4 : ℝ) =
          (u * t) ^ (1 / 4 : ℝ) := by
        rw [← Real.mul_rpow (by positivity) (by positivity)]; congr 1; field_simp [hn_pos.ne']
      have hinv : (((n : ℝ) / t) ^ (1 / 4 : ℝ))⁻¹ = (t / (n : ℝ)) ^ (1 / 4 : ℝ) := by
        rw [← Real.inv_rpow (by positivity : 0 ≤ (n : ℝ) / t), inv_div]
      rw [show 2 / (Real.pi * (2 * √(u * t))) = (Real.pi * √(u * t))⁻¹ by
            field_simp [h2pos.ne', Real.pi_ne_zero],
        Real.sqrt_inv, Real.sqrt_mul Real.pi_pos.le, hut, h14, ← hsplit, ← hinv]
      dsimp [c]
      have hpi_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hnu_ne : ((n : ℝ) * u) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
      have hnt_ne : ((n : ℝ) / t) ^ (1 / 4 : ℝ) ≠ 0 := by positivity
      field_simp [hpi_ne, hnu_ne, hnt_ne]
    rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_pos (pow_pos ht n)]
    calc Real.exp (-t) * t ^ n * |Real.besselJ 0 (2 * √(u * t))|
        ≤ Real.exp (-t) * t ^ n * (c * ((n : ℝ) / t) ^ (1 / 4 : ℝ)) :=
          mul_le_mul_of_nonneg_left (hJ.trans_eq hsimp) (by positivity)
      _ = c * g t := by dsimp [g]; ring
  rw [exp_neg_mul_aeval_laguerre_eq_integral_besselJ n hu.le, abs_mul,
    abs_of_pos (inv_pos.mpr hnf_pos)]
  have hint_le : |∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ n * Real.besselJ 0 (2 * √(u * t))| ≤
      c * (n ! : ℝ) := by
    calc |∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ n * Real.besselJ 0 (2 * √(u * t))|
        ≤ ∫ t in Set.Ioi (0 : ℝ), |Real.exp (-t) * t ^ n * Real.besselJ 0 (2 * √(u * t))| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ t in Set.Ioi (0 : ℝ), c * g t :=
          setIntegral_mono_on (integrableOn_Ioi_exp_neg_mul_pow_mul_besselJ_zero n hu.le).abs
            (hg_int.const_mul c) measurableSet_Ioi hpt_le
      _ = c * ∫ t in Set.Ioi (0 : ℝ), g t := integral_const_mul c _
      _ ≤ c * (n ! : ℝ) := mul_le_mul_of_nonneg_left hg_int_le hc_nn
  exact (mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hnf_pos.le)).trans_eq
    (by field_simp [hnf_pos.ne'])

end Polynomial

end
