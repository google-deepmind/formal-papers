module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics

import Mathlib.Analysis.Normed.Group.Tannery
import TauCeti.Analysis.SpecialFunctions.Hypergeometric.Kummer.Transformation
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Balance
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CircleOfConvergence
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Contiguous
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.CubeArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Derivative
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Elementary
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.LargeParameter
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.ProductZeroOne
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Saalschutz
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Shift
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.SquareArgument
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Terminating
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.UnitArgumentThreeTerm
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.WellPoisedSums

/-!
# Regularized Real Kummer Confluent Hypergeometric Function and Pochhammer Generating Series

This module develops the real-variable analytic theory of the regularized Kummer confluent
hypergeometric function `Real.regularizedKummerM` (`₁F̃₁(a; b; x)`), which is entire in both
parameters and argument across the nonpositive integer poles of Euler's Gamma function:

1. **Definition, real compatibility, power series, smoothness, and `Real.kummerM` bridge**:
   real-axis compatibility `Real.complex_regularizedHGFun_singleton_ofReal`, special values at
   `x = 0` and `a = 0`, unconditional absolute convergence of the defining series
   `∑' n, (a)_n / (n! * Γ(b + n)) * x ^ n`, `C^∞`-smoothness on `ℝ`, Kummer's first
   transformation `Real.regularizedKummerM_kummer_transform`, and the Gamma bridge
   `Real.kummerM a b x = Γ(b) * Real.regularizedKummerM a b x` away from `b ∈ -ℕ`.
2. **Derivatives and contiguous relations**: termwise differentiation
   `deriv (Real.regularizedKummerM a b) x = a * Real.regularizedKummerM (a + 1) (b + 1) x`,
   three-term contiguous recurrences valid unconditionally across all `a, b, x : ℝ`, and scaled
   monomial-weight derivative formulas on `(0, ∞)`.
3. **Exponential Pochhammer generating series, finite binomial sum, and uniform decay**:
   exact evaluation `∑' n, x ^ n / n! * (1 - a - n)_k = (-1) ^ k * Γ(a) * ₁F̃₁(a; a - k; x)` for
   `a > 0`, finite binomial reduction at negative arguments `-u`, uniform `O(k ^ (-min a (1/2)))`
   decay on compact intervals `[0, U]`, and the bridge to `Real.kummerM a (a - k) x` when
   `a ∉ ℕ_{≥ 1}`.
4. **Large-`k` polynomial limit and explicit pole-parameter witness**: Tannery dominated
   convergence limit `Real.kummerM a (a - k) x → 1` as `k → ∞` for `a ∉ ℤ`, and the closed-form
   pole-parameter evaluation `Real.regularizedKummerM 1 0 x = x * exp x`.

## Main declarations

* `Real.regularizedKummerM`, `Real.regularizedKummerM_def`,
  `Real.complex_regularizedHGFun_singleton_ofReal`, `Real.regularizedKummerM_zero_right`,
  `Real.regularizedKummerM_zero_left`, `Real.summable_norm_regularizedKummerM_series`,
  `Real.hasSum_regularizedKummerM`, `Real.tsum_regularizedKummerM`,
  `Real.contDiff_regularizedKummerM`, `Real.continuous_regularizedKummerM`,
  `Real.regularizedKummerM_kummer_transform`, `Real.kummerM_eq_Gamma_mul_regularizedKummerM`,
  `Real.regularizedKummerM_self`.
* `Real.hasDerivAt_regularizedKummerM`, `Real.deriv_regularizedKummerM`,
  `Real.mul_regularizedKummerM_add_one`, `Real.sub_mul_regularizedKummerM_add_mul`,
  `Real.hasDerivAt_rpow_mul_regularizedKummerM_add_one`,
  `Real.hasDerivAt_rpow_sub_one_mul_regularizedKummerM`.
* `Real.summable_norm_pow_div_factorial_mul_ascPochhammer`,
  `Real.hasSum_pow_div_factorial_mul_ascPochhammer`,
  `Real.tsum_pow_div_factorial_mul_ascPochhammer`,
  `Real.neg_one_pow_mul_gamma_div_factorial_mul_regularizedKummerM_neg`,
  `Real.exists_abs_regularizedKummerM_neg_le_rpow`,
  `Real.neg_one_pow_mul_gamma_mul_regularizedKummerM_eq_kummerM`.
* `Real.tendsto_kummerM_sub_natCast`.
* `Real.regularizedKummerM_one_zero`, `Real.regularizedKummerM_one_zero_one_pos`.

## References

* Carl A. Wesolowski, Jane Alcorn, Geoffrey T. Tucker, *A series acceleration algorithm for the
  gamma-Pareto (type I) convolution and related functions of interest for pharmacokinetics*,
  arXiv:2109.04038 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Finset Polynomial Topology
open scoped ContDiff Nat

namespace Real

/-! ### Definition, Series Convergence, Smoothness, and `Real.kummerM` Bridge -/

/-- The real regularized Kummer confluent hypergeometric function
`₁F̃₁(a; b; x) = Re(Complex.regularizedHGFun {a} {b} x)`. -/
def regularizedKummerM (a b x : ℝ) : ℝ :=
  (Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ)).re

/-- Defining formula for `Real.regularizedKummerM` as the real part of
`Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ)`. -/
theorem regularizedKummerM_def (a b x : ℝ) :
    regularizedKummerM a b x = (Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ)).re :=
  (rfl)

private lemma ofReal_ascPochhammer_eval (a : ℝ) (n : ℕ) :
    (((ascPochhammer ℝ n).eval a : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (a : ℂ) := by
  induction n with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

private lemma ofReal_regularizedKummerM_term (a b x : ℝ) (n : ℕ) :
    ((((ascPochhammer ℝ n).eval a / ((n ! : ℝ) * Gamma (b + n)) * x ^ n : ℝ)) : ℂ) =
      Complex.regularizedHGFunCoeff {(a : ℂ)} {(b : ℂ)} n * (x : ℂ) ^ n := by
  simp [Complex.regularizedHGFunCoeff, ofReal_ascPochhammer_eval, ← Complex.Gamma_ofReal]

private lemma hasSum_ofReal_regularizedKummerM_series (a b x : ℝ) :
    HasSum
      (fun n : ℕ ↦ ((((ascPochhammer ℝ n).eval a / ((n ! : ℝ) * Gamma (b + n)) * x ^ n : ℝ)) : ℂ))
      (Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ)) :=
  (Complex.hasSum_regularizedHGFun (a := {(a : ℂ)}) (b := {(b : ℂ)}) (by simp) (x : ℂ)).congr_fun
    fun n ↦ ofReal_regularizedKummerM_term a b x n

/-- Unconditional convergence of the defining power series to `Real.regularizedKummerM a b x`
for all `a, b, x : ℝ`. -/
theorem hasSum_regularizedKummerM (a b x : ℝ) :
    HasSum (fun n : ℕ ↦ (ascPochhammer ℝ n).eval a / ((n ! : ℝ) * Gamma (b + n)) * x ^ n)
      (regularizedKummerM a b x) := by
  rw [regularizedKummerM_def]
  simpa only [Complex.ofReal_re] using
    Complex.hasSum_re (hasSum_ofReal_regularizedKummerM_series a b x)

/-- Every real-parameter, real-argument value of `Complex.regularizedHGFun {a} {b}` lies in `ℝ`
and coincides with `(Real.regularizedKummerM a b x : ℂ)`. -/
theorem complex_regularizedHGFun_singleton_ofReal (a b x : ℝ) :
    Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (x : ℂ) = (regularizedKummerM a b x : ℂ) :=
  (hasSum_ofReal_regularizedKummerM_series a b x).unique
    (Complex.hasSum_ofReal.mpr (hasSum_regularizedKummerM a b x))

/-- Origin evaluation `Real.regularizedKummerM a b 0 = (Real.Gamma b)⁻¹`, including at the
nonpositive integer poles where `(Real.Gamma b)⁻¹ = 0`. -/
@[simp, grind =]
theorem regularizedKummerM_zero_right (a b : ℝ) : regularizedKummerM a b 0 = (Gamma b)⁻¹ := by
  have h : Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} 0 = (((Gamma b)⁻¹ : ℝ) : ℂ) := by
    simp [Complex.regularizedHGFunCoeff, ← Complex.Gamma_ofReal]
  rw [regularizedKummerM_def, Complex.ofReal_zero, h, Complex.ofReal_re]

/-- Zero first-parameter evaluation `Real.regularizedKummerM 0 b x = (Real.Gamma b)⁻¹`. -/
@[simp, grind =]
theorem regularizedKummerM_zero_left (b x : ℝ) : regularizedKummerM 0 b x = (Gamma b)⁻¹ := by
  rw [← (hasSum_regularizedKummerM 0 b x).tsum_eq, tsum_eq_single 0]
  · simp
  · intro n hn
    simp [ascPochhammer_ne_zero_eval_zero ℝ hn]

/-- Absolute convergence of the defining power series for `Real.regularizedKummerM a b x` for
all `a, b, x : ℝ`. -/
theorem summable_norm_regularizedKummerM_series (a b x : ℝ) :
    Summable fun n : ℕ ↦ ‖(ascPochhammer ℝ n).eval a / ((n ! : ℝ) * Gamma (b + n)) * x ^ n‖ := by
  refine (Complex.summable_norm_regularizedHGFun (a := {(a : ℂ)}) (b := {(b : ℂ)}) (by simp)
    (x : ℂ)).congr fun n ↦ ?_
  rw [← ofReal_regularizedKummerM_term, Complex.norm_real]

/-- Series representation `∑' n, (a)_n / (n! * Γ(b + n)) * x ^ n = Real.regularizedKummerM a b x`
for all `a, b, x : ℝ`. -/
theorem tsum_regularizedKummerM (a b x : ℝ) :
    (∑' n : ℕ, (ascPochhammer ℝ n).eval a / ((n ! : ℝ) * Gamma (b + n)) * x ^ n) =
      regularizedKummerM a b x :=
  (hasSum_regularizedKummerM a b x).tsum_eq

/-- `Real.regularizedKummerM a b` is `C^n`-smooth (in particular `C^∞`-smooth) on `ℝ` for all
`a, b : ℝ` and every smoothness order `n : WithTop ℕ∞`. -/
theorem contDiff_regularizedKummerM (a b : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (regularizedKummerM a b) := by
  have hc : ContDiff ℝ n (Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)}) :=
    ((Complex.analyticOnNhd_regularizedHGFun_singleton (a : ℂ) (b : ℂ)).contDiff
      (n := n)).restrict_scalars ℝ
  exact Complex.reCLM.contDiff.comp (hc.comp Complex.ofRealCLM.contDiff)

/-- `Real.regularizedKummerM a b` is continuous on `ℝ` for all `a, b : ℝ`. -/
theorem continuous_regularizedKummerM (a b : ℝ) : Continuous (regularizedKummerM a b) :=
  (contDiff_regularizedKummerM a b (n := 0)).continuous

/-- **Kummer's first transformation** in regularized real form: for all `a, b, x : ℝ`,
`Real.regularizedKummerM a b x = Real.exp x * Real.regularizedKummerM (b - a) b (-x)`. -/
theorem regularizedKummerM_kummer_transform (a b x : ℝ) :
    regularizedKummerM a b x = exp x * regularizedKummerM (b - a) b (-x) := by
  have h := Complex.regularizedHGFun_singleton_eq_exp_mul (a : ℂ) (b : ℂ) (x : ℂ)
  rw [complex_regularizedHGFun_singleton_ofReal, ← Complex.ofReal_sub, ← Complex.ofReal_neg,
    complex_regularizedHGFun_singleton_ofReal, ← Complex.ofReal_exp, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- Gamma bridge `Real.kummerM a b x = Real.Gamma b * Real.regularizedKummerM a b x` whenever
`b + n ≠ 0` for all `n : ℕ`. -/
theorem kummerM_eq_Gamma_mul_regularizedKummerM (a : ℝ) {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0)
    (x : ℝ) :
    kummerM a b x = Gamma b * regularizedKummerM a b x := by
  have hbC : ∀ n : ℕ, (b : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hb n
  have h := Complex.kummerM_eq_Gamma_mul_regularizedHGFun (a : ℂ) hbC (x : ℂ)
  rw [complex_kummerM_ofReal, Complex.Gamma_ofReal, complex_regularizedHGFun_singleton_ofReal,
    ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

/-- Diagonal evaluation `Real.regularizedKummerM b b x = Real.exp x / Real.Gamma b` whenever
`b + n ≠ 0` for all `n : ℕ`. -/
theorem regularizedKummerM_self {b : ℝ} (hb : ∀ n : ℕ, b + n ≠ 0) (x : ℝ) :
    regularizedKummerM b b x = exp x / Gamma b := by
  have hGb : Gamma b ≠ 0 := Gamma_ne_zero fun k hk ↦ hb k (by linarith)
  have h := kummerM_eq_Gamma_mul_regularizedKummerM b hb x
  rw [kummerM_self hb x] at h
  exact (eq_div_iff hGb).mpr (by linear_combination -h)

/-! ### Derivatives and Contiguous Relations -/

private lemma eval_ascPochhammer_succ_left_real (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma inv_Gamma_eq_self_mul_inv_Gamma_add_one (u : ℝ) :
    (Gamma u)⁻¹ = u * (Gamma (u + 1))⁻¹ := by
  have h := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (u : ℂ)
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
    ← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_mul] at h
  exact Complex.ofReal_injective h

private lemma inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add_real (s : ℝ) (m : ℕ) :
    (Gamma s)⁻¹ = (ascPochhammer ℝ m).eval s * (Gamma (s + m))⁻¹ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [ih, inv_Gamma_eq_self_mul_inv_Gamma_add_one (s + m), ascPochhammer_succ_eval,
      Nat.cast_succ, add_assoc]
    ring

/-- Derivative of `Real.regularizedKummerM a b` in `HasDerivAt` form for all `a, b, x : ℝ`. -/
theorem hasDerivAt_regularizedKummerM (a b x : ℝ) :
    HasDerivAt (regularizedKummerM a b) (a * regularizedKummerM (a + 1) (b + 1) x) x := by
  have hc : HasDerivAt (fun t : ℝ ↦ Complex.regularizedHGFun {(a : ℂ)} {(b : ℂ)} (t : ℂ))
      ((a : ℂ) * Complex.regularizedHGFun {(a : ℂ) + 1} {(b : ℂ) + 1} (x : ℂ)) x := by
    simpa [mul_one] using
      (Complex.hasDerivAt_regularizedHGFun_singleton (a : ℂ) (b : ℂ) (x : ℂ)).comp_ofReal
  refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hc).congr_deriv ?_
  change (((a : ℂ) * Complex.regularizedHGFun {(a : ℂ) + 1} {(b : ℂ) + 1} (x : ℂ)).re) = _
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_add,
    complex_regularizedHGFun_singleton_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Derivative formula
`deriv (Real.regularizedKummerM a b) x = a * Real.regularizedKummerM (a + 1) (b + 1) x`
for all `a, b, x : ℝ`. -/
theorem deriv_regularizedKummerM (a b x : ℝ) :
    deriv (regularizedKummerM a b) x = a * regularizedKummerM (a + 1) (b + 1) x :=
  (hasDerivAt_regularizedKummerM a b x).deriv

/-- First contiguous recurrence
`x * Real.regularizedKummerM (a + 1) (b + 1) x =`
`Real.regularizedKummerM (a + 1) b x - Real.regularizedKummerM a b x` for all `a, b, x : ℝ`. -/
theorem mul_regularizedKummerM_add_one (a b x : ℝ) :
    x * regularizedKummerM (a + 1) (b + 1) x =
      regularizedKummerM (a + 1) b x - regularizedKummerM a b x := by
  have hsub := (hasSum_regularizedKummerM (a + 1) b x).sub (hasSum_regularizedKummerM a b x)
  rw [← hasSum_nat_add_iff' 1] at hsub
  simp only [range_one, sum_singleton, ascPochhammer_zero, eval_one, Nat.factorial_zero,
    Nat.cast_one, one_mul, Nat.cast_zero, add_zero, pow_zero, mul_one, sub_self, sub_zero] at hsub
  have hrhs := (hasSum_regularizedKummerM (a + 1) (b + 1) x).mul_left x
  refine (hrhs.congr_fun fun m ↦ ?_).unique hsub
  have hpoch : (ascPochhammer ℝ (m + 1)).eval (a + 1) - (ascPochhammer ℝ (m + 1)).eval a =
      ((m : ℝ) + 1) * (ascPochhammer ℝ m).eval (a + 1) := by
    rw [ascPochhammer_succ_eval, eval_ascPochhammer_succ_left_real]
    ring
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  rw [← sub_mul, ← sub_div, hpoch, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ,
    show b + ((m : ℝ) + 1) = b + 1 + m by ring, mul_assoc ((m : ℝ) + 1),
    mul_div_mul_left _ _ hm1, pow_succ]
  ring

/-- Second contiguous recurrence
`(b - a - 1) * Real.regularizedKummerM a b x + a * Real.regularizedKummerM (a + 1) b x =`
`Real.regularizedKummerM a (b - 1) x` for all `a, b, x : ℝ`. -/
theorem sub_mul_regularizedKummerM_add_mul (a b x : ℝ) :
    (b - a - 1) * regularizedKummerM a b x + a * regularizedKummerM (a + 1) b x =
      regularizedKummerM a (b - 1) x := by
  have hcomb := ((hasSum_regularizedKummerM a b x).mul_left (b - a - 1)).add
    ((hasSum_regularizedKummerM (a + 1) b x).mul_left a)
  refine hcomb.unique ((hasSum_regularizedKummerM a (b - 1) x).congr_fun fun n ↦ ?_)
  have hpoch : a * (ascPochhammer ℝ n).eval (a + 1) = (ascPochhammer ℝ n).eval a * (a + n) := by
    rw [← eval_ascPochhammer_succ_left_real, ascPochhammer_succ_eval]
  have hG : (Gamma (b - 1 + n))⁻¹ = (b - 1 + n) * (Gamma (b + n))⁻¹ := by
    simpa [show b - 1 + (n : ℝ) + 1 = b + n by ring] using
      inv_Gamma_eq_self_mul_inv_Gamma_add_one (b - 1 + n)
  simp only [div_eq_mul_inv, mul_inv]
  exact (calc (ascPochhammer ℝ n).eval a * ((n ! : ℝ)⁻¹ * (Gamma (b - 1 + n))⁻¹) * x ^ n
      = (ascPochhammer ℝ n).eval a * ((b - a - 1) + (a + n)) *
          ((n ! : ℝ)⁻¹ * (Gamma (b + n))⁻¹) * x ^ n := by rw [hG]; ring
    _ = (b - a - 1) * ((ascPochhammer ℝ n).eval a * ((n ! : ℝ)⁻¹ * (Gamma (b + n))⁻¹) * x ^ n) +
          (a * (ascPochhammer ℝ n).eval (a + 1)) *
            ((n ! : ℝ)⁻¹ * (Gamma (b + n))⁻¹) * x ^ n := by rw [hpoch]; ring
    _ = (b - a - 1) * ((ascPochhammer ℝ n).eval a * ((n ! : ℝ)⁻¹ * (Gamma (b + n))⁻¹) * x ^ n) +
          a * ((ascPochhammer ℝ n).eval (a + 1) * ((n ! : ℝ)⁻¹ * (Gamma (b + n))⁻¹) * x ^ n) := by
        ring).symm

private lemma mul_regularizedKummerM_add_one_add_mul (a c w : ℝ) :
    c * regularizedKummerM a (c + 1) w + a * w * regularizedKummerM (a + 1) (c + 2) w =
      regularizedKummerM a c w := by
  have h1 := mul_regularizedKummerM_add_one a (c + 1) w
  have h2 := sub_mul_regularizedKummerM_add_mul a (c + 1) w
  rw [show c + 1 + 1 = c + 2 by ring] at h1
  rw [show c + 1 - 1 = c by ring] at h2
  linear_combination a * h1 + h2

/-- Scaled monomial-weight derivative on `(0, ∞)`:
`d/dt (t ^ c * ₁F̃₁(a; c + 1; -r * t)) = t ^ (c - 1) * ₁F̃₁(a; c; -r * t)` for `t > 0`. -/
theorem hasDerivAt_rpow_mul_regularizedKummerM_add_one (a c r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ u ^ c * regularizedKummerM a (c + 1) (-r * u))
      (t ^ (c - 1) * regularizedKummerM a c (-r * t)) t := by
  have hpow : HasDerivAt (fun u : ℝ ↦ u ^ c) (c * t ^ (c - 1)) t :=
    hasDerivAt_rpow_const (Or.inl ht.ne')
  have harg : HasDerivAt (fun u : ℝ ↦ -r * u) (-r) t := by
    simpa using (hasDerivAt_id t).const_mul (-r)
  have hreg : HasDerivAt (fun u : ℝ ↦ regularizedKummerM a (c + 1) (-r * u))
      ((a * regularizedKummerM (a + 1) (c + 2) (-r * t)) * (-r)) t := by
    have hd := hasDerivAt_regularizedKummerM a (c + 1) (-r * t)
    rw [show c + 1 + 1 = c + 2 by ring] at hd
    exact hd.comp t harg
  refine (hpow.mul hreg).congr_deriv ?_
  have htpow : t ^ c = t ^ (c - 1) * t := by
    rw [← rpow_add_one ht.ne', sub_add_cancel]
  rw [htpow, ← mul_regularizedKummerM_add_one_add_mul a c (-r * t)]
  ring

/-- Shifted monomial-weight derivative on `(0, ∞)`:
`d/dt (t ^ (c - 1) * ₁F̃₁(a; c; -r * t)) =`
`t ^ (c - 2) * (₁F̃₁(a - 1; c - 1; -r * t) - r * t * ₁F̃₁(a; c; -r * t))` for `t > 0`. -/
theorem hasDerivAt_rpow_sub_one_mul_regularizedKummerM (a c r : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ u ^ (c - 1) * regularizedKummerM a c (-r * u))
      (t ^ (c - 2) *
        (regularizedKummerM (a - 1) (c - 1) (-r * t) - r * t * regularizedKummerM a c (-r * t)))
      t := by
  have hd := hasDerivAt_rpow_mul_regularizedKummerM_add_one a (c - 1) r ht
  rw [show c - 1 + 1 = c by ring, show c - 1 - 1 = c - 2 by ring] at hd
  refine hd.congr_deriv ?_
  have hrec := mul_regularizedKummerM_add_one (a - 1) (c - 1) (-r * t)
  rw [show a - 1 + 1 = a by ring, show c - 1 + 1 = c by ring] at hrec
  linear_combination -t ^ (c - 2) * hrec

/-! ### Exponential Pochhammer Generating Series, Finite Binomial Sum, and Uniform Decay -/

private lemma ascPochhammer_eval_one_sub (u : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval (1 - u) = (-1 : ℝ) ^ k * (ascPochhammer ℝ k).eval (u - k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [ascPochhammer_succ_eval, ih u, eval_ascPochhammer_succ_left_real, Nat.cast_succ,
      show u - ((k : ℝ) + 1) + 1 = u - k by ring, pow_succ]
    ring

private lemma ascPochhammer_eval_one_sub_sub_natCast {a : ℝ} (ha : 0 < a) (k n : ℕ) :
    (ascPochhammer ℝ k).eval (1 - a - n) =
      (-1 : ℝ) ^ k * Gamma a * ((ascPochhammer ℝ n).eval a / Gamma (a - k + n)) := by
  have han : 0 < a + n := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hGan_ne : Gamma (a + n) ≠ 0 := (Gamma_pos_of_pos han).ne'
  have hGa_ne : Gamma a ≠ 0 := (Gamma_pos_of_pos ha).ne'
  have h1 := inv_Gamma_eq_ascPochhammer_mul_inv_Gamma_add_real (a - k + n) k
  rw [show a - (k : ℝ) + n + k = a + n by ring] at h1
  have h2 : (ascPochhammer ℝ k).eval (a - k + n) = Gamma (a + n) * (Gamma (a - k + n))⁻¹ := by
    calc (ascPochhammer ℝ k).eval (a - k + n)
        = (ascPochhammer ℝ k).eval (a - k + n) * ((Gamma (a + n))⁻¹ * Gamma (a + n)) := by
          rw [inv_mul_cancel₀ hGan_ne, mul_one]
      _ = Gamma (a + n) * ((ascPochhammer ℝ k).eval (a - k + n) * (Gamma (a + n))⁻¹) := by ring
      _ = Gamma (a + n) * (Gamma (a - k + n))⁻¹ := by rw [← h1]
  have hGan : Gamma (a + n) = (ascPochhammer ℝ n).eval a * Gamma a :=
    (div_eq_iff hGa_ne).mp
      (Gamma_add_nat_div_Gamma_eq a fun m _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) m])
  rw [show 1 - a - (n : ℝ) = 1 - (a + n) by ring, ascPochhammer_eval_one_sub (a + n) k,
    show a + (n : ℝ) - k = a - k + n by ring, h2, hGan, div_eq_mul_inv]
  ring

/-- Absolute convergence of the exponential Pochhammer generating series
`∑' n, x ^ n / n! * (1 - a - n)_k` for `a > 0`, `k : ℕ`, and `x : ℝ`. -/
theorem summable_norm_pow_div_factorial_mul_ascPochhammer {a : ℝ} (ha : 0 < a) (k : ℕ) (x : ℝ) :
    Summable fun n : ℕ ↦ ‖x ^ n / (n ! : ℝ) * (ascPochhammer ℝ k).eval (1 - a - n)‖ := by
  refine ((summable_norm_regularizedKummerM_series a (a - k) x).mul_left
    ‖(-1 : ℝ) ^ k * Gamma a‖).congr fun n ↦ ?_
  rw [← norm_mul]
  congr 1
  rw [ascPochhammer_eval_one_sub_sub_natCast ha k n]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Evaluation of the exponential Pochhammer generating series in `HasSum` form: for `a > 0`,
`HasSum (fun n ↦ x ^ n / n! * (1 - a - n)_k) ((-1) ^ k * Γ(a) * ₁F̃₁(a; a - k; x))`. -/
theorem hasSum_pow_div_factorial_mul_ascPochhammer {a : ℝ} (ha : 0 < a) (k : ℕ) (x : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ n / (n ! : ℝ) * (ascPochhammer ℝ k).eval (1 - a - n))
      ((-1 : ℝ) ^ k * Gamma a * regularizedKummerM a (a - k) x) := by
  refine ((hasSum_regularizedKummerM a (a - k) x).mul_left ((-1 : ℝ) ^ k * Gamma a)).congr_fun
    fun n ↦ ?_
  rw [ascPochhammer_eval_one_sub_sub_natCast ha k n]
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- Closed form `∑' n, x ^ n / n! * (1 - a - n)_k = (-1) ^ k * Γ(a) * ₁F̃₁(a; a - k; x)`
for `a > 0`, `k : ℕ`, and `x : ℝ`. -/
theorem tsum_pow_div_factorial_mul_ascPochhammer {a : ℝ} (ha : 0 < a) (k : ℕ) (x : ℝ) :
    (∑' n : ℕ, x ^ n / (n ! : ℝ) * (ascPochhammer ℝ k).eval (1 - a - n)) =
      (-1 : ℝ) ^ k * Gamma a * regularizedKummerM a (a - k) x :=
  (hasSum_pow_div_factorial_mul_ascPochhammer ha k x).tsum_eq

private lemma ascPochhammer_eval_neg_nat_mul_factorial {k j : ℕ} (hjk : j ≤ k) :
    (ascPochhammer ℝ j).eval (-(k : ℝ)) * ((k - j)! : ℝ) = (-1 : ℝ) ^ j * (k ! : ℝ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjk' : j ≤ k := Nat.le_of_succ_le hjk
    have hsub : k - j = (k - (j + 1)) + 1 := by omega
    have hfac : ((k - j)! : ℝ) = ((k - j : ℕ) : ℝ) * ((k - (j + 1))! : ℝ) := by
      rw [hsub, Nat.factorial_succ, Nat.cast_mul, ← hsub]
    have hkj_ne : ((k - j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (show k - j ≠ 0 by omega)
    have hstep : -(k : ℝ) + (j : ℝ) = -((k - j : ℕ) : ℝ) := by
      rw [Nat.cast_sub hjk']; ring
    calc (ascPochhammer ℝ (j + 1)).eval (-(k : ℝ)) * ((k - (j + 1))! : ℝ)
        = (ascPochhammer ℝ j).eval (-(k : ℝ)) * (-(k : ℝ) + j) * ((k - (j + 1))! : ℝ) := by
          rw [ascPochhammer_succ_eval]
      _ = -((ascPochhammer ℝ j).eval (-(k : ℝ)) * (((k - j : ℕ) : ℝ) * ((k - (j + 1))! : ℝ))) := by
          rw [hstep]; ring
      _ = -((-1 : ℝ) ^ j * (k ! : ℝ)) := by rw [← hfac, ih hjk']
      _ = (-1 : ℝ) ^ (j + 1) * (k ! : ℝ) := by rw [pow_succ]; ring

/-- Finite binomial representation for `(-1) ^ k * Γ(a) / k! * ₁F̃₁(a; a - k; -u)` when `a > 0`. -/
theorem neg_one_pow_mul_gamma_div_factorial_mul_regularizedKummerM_neg {a : ℝ} (ha : 0 < a)
    (k : ℕ) (u : ℝ) :
    (-1 : ℝ) ^ k * Gamma a / (k ! : ℝ) * regularizedKummerM a (a - k) (-u) =
      exp (-u) * ∑ j ∈ range (k + 1),
        u ^ j / (j ! : ℝ) * ((ascPochhammer ℝ (k - j)).eval (1 - a) / ((k - j)! : ℝ)) := by
  rw [regularizedKummerM_kummer_transform a (a - k) (-u),
    show a - (k : ℝ) - a = -(k : ℝ) by ring, neg_neg,
    ← tsum_regularizedKummerM (-(k : ℝ)) (a - k) u,
    tsum_eq_sum (s := range (k + 1)) fun j hj ↦ by
      have hkj : k < j := Nat.lt_of_not_ge (Nat.lt_succ_iff.not.mp (mem_range.not.mp hj))
      have hz : (ascPochhammer ℝ j).eval (-(k : ℝ)) = 0 :=
        (ascPochhammer_eval_eq_zero_iff _ _).mpr ⟨k, hkj, by simp⟩
      simp [hz]]
  calc (-1 : ℝ) ^ k * Gamma a / (k ! : ℝ) *
        (exp (-u) * ∑ j ∈ range (k + 1),
          (ascPochhammer ℝ j).eval (-(k : ℝ)) / ((j ! : ℝ) * Gamma (a - k + j)) * u ^ j)
      = exp (-u) * ∑ j ∈ range (k + 1), ((-1 : ℝ) ^ k * Gamma a / (k ! : ℝ) *
          ((ascPochhammer ℝ j).eval (-(k : ℝ)) / ((j ! : ℝ) * Gamma (a - k + j)) * u ^ j)) := by
        rw [← mul_assoc, mul_comm (_ / _), mul_assoc, mul_sum]
    _ = exp (-u) * ∑ j ∈ range (k + 1),
          u ^ j / (j ! : ℝ) * ((ascPochhammer ℝ (k - j)).eval (1 - a) / ((k - j)! : ℝ)) := by
        congr 1
        refine sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
        have hk_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hkj_ne : ((k - j)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (k - j).factorial_ne_zero
        have hnegk : (-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (-(k : ℝ)) / (k ! : ℝ) =
            ((k - j)! : ℝ)⁻¹ := by
          have h1 := ascPochhammer_eval_neg_nat_mul_factorial hjk
          have h2 : (-1 : ℝ) ^ j * ((ascPochhammer ℝ j).eval (-(k : ℝ)) * ((k - j)! : ℝ)) =
              (k ! : ℝ) := by
            rw [h1, ← mul_assoc, ← pow_add, ← two_mul, Even.neg_one_pow ⟨j, two_mul j⟩, one_mul]
          field_simp [hk_ne, hkj_ne]
          linear_combination h2
        have hpoch := ascPochhammer_eval_one_sub_sub_natCast ha (k - j) 0
        simp only [Nat.cast_zero, sub_zero, add_zero, ascPochhammer_zero, eval_one] at hpoch
        rw [Nat.cast_sub hjk, show a - ((k : ℝ) - j) = a - k + j by ring] at hpoch
        have hpow_split : (-1 : ℝ) ^ k = (-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j) := by
          rw [← pow_add, Nat.add_sub_cancel' hjk]
        rw [hpoch, hpow_split]
        simp only [div_eq_mul_inv, mul_inv, one_mul]
        calc ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (k - j)) * Gamma a * (k ! : ℝ)⁻¹ *
              ((ascPochhammer ℝ j).eval (-(k : ℝ)) * ((j ! : ℝ)⁻¹ * (Gamma (a - k + j))⁻¹) * u ^ j)
            = ((-1 : ℝ) ^ j * (ascPochhammer ℝ j).eval (-(k : ℝ)) * (k ! : ℝ)⁻¹) *
                (u ^ j * (j ! : ℝ)⁻¹ * ((-1 : ℝ) ^ (k - j) * Gamma a * (Gamma (a - k + j))⁻¹)) := by
              ring
          _ = u ^ j * (j ! : ℝ)⁻¹ *
                ((-1 : ℝ) ^ (k - j) * Gamma a * (Gamma (a - k + j))⁻¹ * ((k - j)! : ℝ)⁻¹) := by
              rw [← div_eq_mul_inv, hnegk]; ring

private lemma exists_abs_ascPochhammer_div_factorial_le {a : ℝ} (ha : 0 < a) :
    ∃ C₀ > 0, ∀ m : ℕ,
      |(ascPochhammer ℝ m).eval (1 - a)| / (m ! : ℝ) ≤ C₀ / ((m : ℝ) + 1) ^ (min a (1 / 2)) := by
  let δ : ℝ := min a (1 / 2)
  have hδ_pos : 0 < δ := lt_min ha (by norm_num)
  have hδ_le_a : δ ≤ a := min_le_left _ _
  let x : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) ^ δ * (|(ascPochhammer ℝ m).eval (1 - a)| / (m ! : ℝ))
  let M₀ : ℕ := ⌈a⌉₊
  have hx_nonneg : ∀ m : ℕ, 0 ≤ x m := fun m ↦ by dsimp only [x]; positivity
  have hx_step : ∀ m ≥ M₀, x (m + 1) ≤ x m := by
    intro m hm
    let t : ℝ := (m : ℝ) + 1
    have ha_le_m : a ≤ (m : ℝ) := (Nat.le_ceil a).trans (by exact_mod_cast hm)
    have ht_gt_a : a < t := by dsimp only [t]; linarith
    have ht_pos : 0 < t := ha.trans ht_gt_a
    have hpow_eq : (((m + 1 : ℕ) : ℝ) + 1) ^ δ = t ^ δ * (1 + 1 / t) ^ δ := by
      have h1 : ((m + 1 : ℕ) : ℝ) + 1 = t * (1 + 1 / t) := by
        dsimp only [t]; push_cast; field_simp [ht_pos.ne']
      rw [h1, mul_rpow ht_pos.le (by positivity)]
    have hcoeff_eq : |(ascPochhammer ℝ (m + 1)).eval (1 - a)| / ((m + 1)! : ℝ) =
        (|(ascPochhammer ℝ m).eval (1 - a)| / (m ! : ℝ)) * (1 - a / t) := by
      have hpos_factor : 0 < 1 - a + (m : ℝ) := by dsimp only [t] at ht_gt_a; linarith
      rw [ascPochhammer_succ_eval, abs_mul, abs_of_pos hpos_factor, Nat.factorial_succ,
        Nat.cast_mul, show ((m + 1 : ℕ) : ℝ) = t by dsimp only [t]; push_cast; ring]
      have h1 : 1 - a + (m : ℝ) = t * (1 - a / t) := by
        dsimp only [t]; field_simp [ht_pos.ne']; ring
      rw [h1]
      field_simp [ht_pos.ne', (Nat.cast_ne_zero.mpr m.factorial_ne_zero : (m ! : ℝ) ≠ 0)]
    have h_one_add : (1 + 1 / t) ^ δ ≤ exp (δ / t) := by
      calc (1 + 1 / t) ^ δ
          ≤ (exp (1 / t)) ^ δ :=
            rpow_le_rpow (by positivity) (by linarith [add_one_le_exp (1 / t)]) hδ_pos.le
        _ = exp (δ / t) := by rw [← exp_mul, show (1 / t) * δ = δ / t by ring]
    have h_one_sub : 1 - a / t ≤ exp (-(δ / t)) := by
      have hle : 1 - a / t ≤ 1 - δ / t := by
        have : δ / t ≤ a / t := div_le_div_of_nonneg_right hδ_le_a ht_pos.le
        linarith
      exact hle.trans (by linarith [add_one_le_exp (-(δ / t))])
    have hprod_le : (1 + 1 / t) ^ δ * (1 - a / t) ≤ 1 := by
      have h1_nn : 0 ≤ 1 - a / t := by
        rw [sub_nonneg, div_le_one ht_pos]; exact ht_gt_a.le
      calc (1 + 1 / t) ^ δ * (1 - a / t)
          ≤ exp (δ / t) * exp (-(δ / t)) :=
            mul_le_mul h_one_add h_one_sub h1_nn (exp_pos _).le
        _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    have hxm_eq : x (m + 1) = x m * ((1 + 1 / t) ^ δ * (1 - a / t)) := by
      dsimp only [x]
      rw [hpow_eq, hcoeff_eq]
      ring
    rw [hxm_eq]
    exact mul_le_of_le_one_right (hx_nonneg m) hprod_le
  have hx_le_M₀ : ∀ m ≥ M₀, x m ≤ x M₀ := by
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    clear hm
    induction d with
    | zero => simp
    | succ d ih => exact (hx_step (M₀ + d) (Nat.le_add_right M₀ d)).trans ih
  let C₀ : ℝ := 1 + ∑ i ∈ range (M₀ + 1), x i
  have hC₀_pos : 0 < C₀ := by
    have hsum_nn : 0 ≤ ∑ i ∈ range (M₀ + 1), x i := sum_nonneg fun i _ ↦ hx_nonneg i
    dsimp only [C₀]; linarith
  refine ⟨C₀, hC₀_pos, fun m ↦ ?_⟩
  have hxm_le : x m ≤ C₀ := by
    rcases le_or_gt m M₀ with hm | hm
    · have hmem : m ∈ range (M₀ + 1) := mem_range.mpr (Nat.lt_succ_of_le hm)
      have hle_sum : x m ≤ ∑ i ∈ range (M₀ + 1), x i :=
        single_le_sum (fun i _ ↦ hx_nonneg i) hmem
      dsimp only [C₀]; linarith
    · have hmem : M₀ ∈ range (M₀ + 1) := mem_range.mpr (Nat.lt_succ_self M₀)
      have hle_sum : x M₀ ≤ ∑ i ∈ range (M₀ + 1), x i :=
        single_le_sum (fun i _ ↦ hx_nonneg i) hmem
      have hle_M₀ := hx_le_M₀ m hm.le
      dsimp only [C₀]; linarith
  have hm_pow_pos : 0 < ((m : ℝ) + 1) ^ δ := rpow_pos_of_pos (by positivity) δ
  rw [le_div_iff₀ hm_pow_pos, mul_comm]
  exact hxm_le

private lemma sum_pow_div_factorial_le_exp {u : ℝ} (hu : 0 ≤ u) (S : Finset ℕ) :
    ∑ j ∈ S, u ^ j / (j ! : ℝ) ≤ exp u := by
  have hexp : HasSum (fun j : ℕ ↦ u ^ j / (j ! : ℝ)) (exp u) := by
    rw [exp_eq_exp_ℝ]
    simpa only [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp u
  rw [← hexp.tsum_eq]
  exact hexp.summable.sum_le_tsum S fun j _ ↦ by positivity

private lemma sum_tail_pow_div_factorial_le {U : ℝ} (hU : 0 ≤ U) (N K : ℕ) :
    ∑ j ∈ (range (K + 1)).filter (fun j ↦ N ≤ j), U ^ j / (j ! : ℝ) ≤
      U ^ N / (N ! : ℝ) * exp U := by
  have hterm : ∀ j ∈ (range (K + 1)).filter (fun j ↦ N ≤ j),
      U ^ j / (j ! : ℝ) ≤ (U ^ N / (N ! : ℝ)) * (U ^ (j - N) / ((j - N)! : ℝ)) := by
    intro j hj
    have hNj : N ≤ j := (mem_filter.mp hj).2
    have hfac_nat : N ! * (j - N)! ≤ j ! := by
      have hchoose : 1 ≤ j.choose N := Nat.choose_pos hNj
      have hmul := Nat.choose_mul_factorial_mul_factorial hNj
      nlinarith
    have hfac : (N ! : ℝ) * ((j - N)! : ℝ) ≤ (j ! : ℝ) := by exact_mod_cast hfac_nat
    have hpow : U ^ j = U ^ N * U ^ (j - N) := by rw [← pow_add, Nat.add_sub_cancel' hNj]
    rw [hpow, div_mul_div_comm]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
  have hinj : ∀ x ∈ (range (K + 1)).filter (fun j ↦ N ≤ j),
      ∀ y ∈ (range (K + 1)).filter (fun j ↦ N ≤ j), x - N = y - N → x = y := by
    intro x hx y hy hxy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  calc ∑ j ∈ (range (K + 1)).filter (fun j ↦ N ≤ j), U ^ j / (j ! : ℝ)
      ≤ ∑ j ∈ (range (K + 1)).filter (fun j ↦ N ≤ j),
          (U ^ N / (N ! : ℝ)) * (U ^ (j - N) / ((j - N)! : ℝ)) := sum_le_sum hterm
    _ = (U ^ N / (N ! : ℝ)) *
          ∑ m ∈ ((range (K + 1)).filter (fun j ↦ N ≤ j)).image (fun j ↦ j - N),
            U ^ m / (m ! : ℝ) := by
        rw [← mul_sum, sum_image (f := fun m : ℕ ↦ U ^ m / (m ! : ℝ)) hinj]
    _ ≤ U ^ N / (N ! : ℝ) * exp U :=
        mul_le_mul_of_nonneg_left (sum_pow_div_factorial_le_exp hU _) (by positivity)

/-- Uniform algebraic decay `O(k ^ (-min a (1 / 2)))` of
`|(-1) ^ k * Γ(a) / k! * ₁F̃₁(a; a - k; -u)|` for `k ≥ 1` and `u ∈ [0, U]` when `a > 0` and
`U ≥ 0`. -/
theorem exists_abs_regularizedKummerM_neg_le_rpow {a : ℝ} (ha : 0 < a) {U : ℝ} (hU : 0 ≤ U) :
    ∃ C > 0, ∀ k : ℕ, 1 ≤ k → ∀ u ∈ Set.Icc (0 : ℝ) U,
      |(-1 : ℝ) ^ k * Gamma a / (k ! : ℝ) * regularizedKummerM a (a - k) (-u)| ≤
        C / (k : ℝ) ^ (min a (1 / 2)) := by
  let δ : ℝ := min a (1 / 2)
  have hδ_pos : 0 < δ := lt_min ha (by norm_num)
  have hδ_le_one : δ ≤ 1 := (min_le_right a (1 / 2)).trans (by norm_num)
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_abs_ascPochhammer_div_factorial_le ha
  let C : ℝ := C₀ * exp U * ((2 : ℝ) ^ δ + 2 * U * exp U)
  have hC_pos : 0 < C := by
    have h2 : 0 < (2 : ℝ) ^ δ := rpow_pos_of_pos zero_lt_two δ
    have hUexp : 0 ≤ 2 * U * exp U := by positivity
    exact mul_pos (mul_pos hC₀_pos (exp_pos U)) (by linarith)
  refine ⟨C, hC_pos, fun k hk u ⟨hu0, huU⟩ ↦ ?_⟩
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hk_pow_pos : 0 < (k : ℝ) ^ δ := rpow_pos_of_pos hk_pos δ
  rw [neg_one_pow_mul_gamma_div_factorial_mul_regularizedKummerM_neg ha k u, abs_mul,
    abs_of_pos (exp_pos (-u))]
  have hexp_neg_le : exp (-u) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have habs_sum :
      |∑ j ∈ range (k + 1),
          u ^ j / (j ! : ℝ) * ((ascPochhammer ℝ (k - j)).eval (1 - a) / ((k - j)! : ℝ))| ≤
        ∑ j ∈ range (k + 1),
          (u ^ j / (j ! : ℝ)) * (|(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ)) := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ u ^ j / (j ! : ℝ)), abs_div,
      abs_of_pos (by positivity : 0 < ((k - j)! : ℝ))]
  let m : ℕ := k / 2
  have hsplit : ∑ j ∈ range (k + 1),
      (u ^ j / (j ! : ℝ)) * (|(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ)) =
      (∑ j ∈ (range (k + 1)).filter (fun j ↦ j ≤ m),
        (u ^ j / (j ! : ℝ)) * (|(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ))) +
      (∑ j ∈ (range (k + 1)).filter (fun j ↦ ¬ j ≤ m),
        (u ^ j / (j ! : ℝ)) * (|(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ))) :=
    (sum_filter_add_sum_filter_not (range (k + 1)) (fun j ↦ j ≤ m) _).symm
  have hhead : ∑ j ∈ (range (k + 1)).filter (fun j ↦ j ≤ m),
      (u ^ j / (j ! : ℝ)) * (|(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ)) ≤
      (C₀ * (2 : ℝ) ^ δ * exp U) / (k : ℝ) ^ δ := by
    have hterm : ∀ j ∈ (range (k + 1)).filter (fun j ↦ j ≤ m),
        |(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ) ≤
          (C₀ * (2 : ℝ) ^ δ) / (k : ℝ) ^ δ := by
      intro j hj
      have hjm : j ≤ m := (mem_filter.mp hj).2
      have hhalf_nat : k ≤ 2 * (k - j + 1) := by dsimp only [m] at hjm; omega
      have hhalf : (k : ℝ) / 2 ≤ ((k - j : ℕ) : ℝ) + 1 := by
        have hcast : (k : ℝ) ≤ 2 * (((k - j : ℕ) : ℝ) + 1) := by exact_mod_cast hhalf_nat
        linarith
      have hpow_le : ((k : ℝ) / 2) ^ δ ≤ (((k - j : ℕ) : ℝ) + 1) ^ δ :=
        rpow_le_rpow (by positivity) hhalf hδ_pos.le
      have hhalf_pos : 0 < ((k : ℝ) / 2) ^ δ := rpow_pos_of_pos (by positivity) δ
      calc |(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ)
          ≤ C₀ / (((k - j : ℕ) : ℝ) + 1) ^ δ := hC₀ (k - j)
        _ ≤ C₀ / ((k : ℝ) / 2) ^ δ := div_le_div_of_nonneg_left hC₀_pos.le hhalf_pos hpow_le
        _ = (C₀ * (2 : ℝ) ^ δ) / (k : ℝ) ^ δ := by
            rw [div_rpow hk_pos.le zero_le_two, div_div_eq_mul_div]
    calc ∑ j ∈ (range (k + 1)).filter (fun j ↦ j ≤ m),
          (u ^ j / (j ! : ℝ)) * (|(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ))
        ≤ ∑ j ∈ (range (k + 1)).filter (fun j ↦ j ≤ m),
            (u ^ j / (j ! : ℝ)) * ((C₀ * (2 : ℝ) ^ δ) / (k : ℝ) ^ δ) :=
          sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left (hterm j hj) (by positivity)
      _ = (∑ j ∈ (range (k + 1)).filter (fun j ↦ j ≤ m), u ^ j / (j ! : ℝ)) *
            ((C₀ * (2 : ℝ) ^ δ) / (k : ℝ) ^ δ) := by rw [← sum_mul]
      _ ≤ exp U * ((C₀ * (2 : ℝ) ^ δ) / (k : ℝ) ^ δ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact (sum_pow_div_factorial_le_exp hu0 _).trans (exp_le_exp.mpr huU)
      _ = (C₀ * (2 : ℝ) ^ δ * exp U) / (k : ℝ) ^ δ := by ring
  have htail : ∑ j ∈ (range (k + 1)).filter (fun j ↦ ¬ j ≤ m),
      (u ^ j / (j ! : ℝ)) * (|(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ)) ≤
      (C₀ * exp U * (2 * U * exp U)) / (k : ℝ) ^ δ := by
    have hfilt : (range (k + 1)).filter (fun j ↦ ¬ j ≤ m) =
        (range (k + 1)).filter (fun j ↦ m + 1 ≤ j) :=
      filter_congr fun j _ ↦ by omega
    rw [hfilt]
    have hterm : ∀ j ∈ (range (k + 1)).filter (fun j ↦ m + 1 ≤ j),
        (u ^ j / (j ! : ℝ)) * (|(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ)) ≤
          (U ^ j / (j ! : ℝ)) * C₀ := by
      intro j _
      have hb_le : |(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ) ≤ C₀ := by
        have h1 : (1 : ℝ) ≤ (((k - j : ℕ) : ℝ) + 1) ^ δ :=
          one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (k - j)]) hδ_pos.le
        exact (hC₀ (k - j)).trans (div_le_self hC₀_pos.le h1)
      have hu_le : u ^ j / (j ! : ℝ) ≤ U ^ j / (j ! : ℝ) :=
        div_le_div_of_nonneg_right (pow_le_pow_left₀ hu0 huU j) (by positivity)
      exact mul_le_mul hu_le hb_le (by positivity) (by positivity)
    have hk_le_2N : (k : ℝ) ^ δ ≤ 2 * ((m + 1 : ℕ) : ℝ) := by
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hk_nat : k ≤ 2 * (m + 1) := by dsimp only [m]; omega
      calc (k : ℝ) ^ δ
          ≤ (k : ℝ) ^ (1 : ℝ) := rpow_le_rpow_of_exponent_le hk1 hδ_le_one
        _ = (k : ℝ) := rpow_one (k : ℝ)
        _ ≤ 2 * ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hk_nat
    have hUN_bound : (k : ℝ) ^ δ * (U ^ (m + 1) / ((m + 1)! : ℝ)) ≤ 2 * U * exp U := by
      have hm1_eq : ((m + 1 : ℕ) : ℝ) * (U ^ (m + 1) / ((m + 1)! : ℝ)) =
          U * (U ^ m / (m ! : ℝ)) := by
        rw [pow_succ', Nat.factorial_succ, Nat.cast_mul]
        have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hm1_ne]
      have hUm_le : U ^ m / (m ! : ℝ) ≤ exp U := by
        simpa using sum_pow_div_factorial_le_exp hU {m}
      calc (k : ℝ) ^ δ * (U ^ (m + 1) / ((m + 1)! : ℝ))
          ≤ (2 * ((m + 1 : ℕ) : ℝ)) * (U ^ (m + 1) / ((m + 1)! : ℝ)) :=
            mul_le_mul_of_nonneg_right hk_le_2N (by positivity)
        _ = 2 * (((m + 1 : ℕ) : ℝ) * (U ^ (m + 1) / ((m + 1)! : ℝ))) := by ring
        _ = 2 * (U * (U ^ m / (m ! : ℝ))) := by rw [hm1_eq]
        _ ≤ 2 * (U * exp U) := by gcongr
        _ = 2 * U * exp U := by ring
    have hUN_div : U ^ (m + 1) / ((m + 1)! : ℝ) ≤ (2 * U * exp U) / (k : ℝ) ^ δ :=
      (le_div_iff₀ hk_pow_pos).mpr (by linear_combination hUN_bound)
    calc ∑ j ∈ (range (k + 1)).filter (fun j ↦ m + 1 ≤ j),
          (u ^ j / (j ! : ℝ)) * (|(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ))
        ≤ ∑ j ∈ (range (k + 1)).filter (fun j ↦ m + 1 ≤ j), (U ^ j / (j ! : ℝ)) * C₀ :=
          sum_le_sum hterm
      _ = (∑ j ∈ (range (k + 1)).filter (fun j ↦ m + 1 ≤ j), U ^ j / (j ! : ℝ)) * C₀ := by
          rw [← sum_mul]
      _ ≤ (U ^ (m + 1) / ((m + 1)! : ℝ) * exp U) * C₀ :=
          mul_le_mul_of_nonneg_right (sum_tail_pow_div_factorial_le hU (m + 1) k) hC₀_pos.le
      _ ≤ ((2 * U * exp U) / (k : ℝ) ^ δ * exp U) * C₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hUN_div (exp_pos U).le) hC₀_pos.le
      _ = (C₀ * exp U * (2 * U * exp U)) / (k : ℝ) ^ δ := by ring
  calc exp (-u) * |∑ j ∈ range (k + 1),
        u ^ j / (j ! : ℝ) * ((ascPochhammer ℝ (k - j)).eval (1 - a) / ((k - j)! : ℝ))|
      ≤ 1 * (∑ j ∈ range (k + 1),
          (u ^ j / (j ! : ℝ)) * (|(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ))) :=
        mul_le_mul hexp_neg_le habs_sum (abs_nonneg _) zero_le_one
    _ = ∑ j ∈ range (k + 1),
          (u ^ j / (j ! : ℝ)) * (|(ascPochhammer ℝ (k - j)).eval (1 - a)| / ((k - j)! : ℝ)) :=
        one_mul _
    _ ≤ (C₀ * (2 : ℝ) ^ δ * exp U) / (k : ℝ) ^ δ +
          (C₀ * exp U * (2 * U * exp U)) / (k : ℝ) ^ δ := by
        rw [hsplit]; exact add_le_add hhead htail
    _ = C / (k : ℝ) ^ min a (1 / 2) := by dsimp only [C, δ]; ring

/-- Bridge `(-1) ^ k * Γ(a) * ₁F̃₁(a; a - k; x) = (1 - a)_k * ₁F₁(a; a - k; x)` when `a > 0`
and `a ≠ m + 1` for every `m : ℕ`. -/
theorem neg_one_pow_mul_gamma_mul_regularizedKummerM_eq_kummerM {a : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℕ, a ≠ (m + 1 : ℝ)) (k : ℕ) (x : ℝ) :
    (-1 : ℝ) ^ k * Gamma a * regularizedKummerM a (a - k) x =
      (ascPochhammer ℝ k).eval (1 - a) * kummerM a (a - k) x := by
  have hb : ∀ n : ℕ, (a - k) + n ≠ 0 := by
    intro n h
    have ha_eq : a = (k : ℝ) - (n : ℝ) := by linarith
    have hnk_real : (n : ℝ) < (k : ℝ) := by linarith
    have hnk : n < k := Nat.cast_lt.mp hnk_real
    have hm : (k : ℝ) - (n : ℝ) = ((k - n - 1 : ℕ) : ℝ) + 1 := by
      have hm_nat : (k - n - 1) + 1 = k - n := by omega
      have hm_cast : (((k - n - 1) + 1 : ℕ) : ℝ) = ((k - n : ℕ) : ℝ) := by rw [hm_nat]
      rw [← Nat.cast_sub hnk.le, ← hm_cast, Nat.cast_add, Nat.cast_one]
    exact ha_int (k - n - 1) (ha_eq.trans hm)
  have hGak_ne : Gamma (a - k) ≠ 0 := Gamma_ne_zero fun n hn ↦ hb n (by linarith)
  have hpoch := ascPochhammer_eval_one_sub_sub_natCast ha k 0
  simp only [Nat.cast_zero, sub_zero, add_zero, ascPochhammer_zero, eval_one] at hpoch
  have hG : (ascPochhammer ℝ k).eval (1 - a) * Gamma (a - k) = (-1 : ℝ) ^ k * Gamma a := by
    rw [hpoch]; field_simp [hGak_ne]
  rw [kummerM_eq_Gamma_mul_regularizedKummerM a hb x, ← mul_assoc, hG]

/-! ### Large-`k` Polynomial Limit -/

private lemma ascPochhammer_eval_eq_prod_range (s : ℝ) (j : ℕ) :
    (ascPochhammer ℝ j).eval s = ∏ i ∈ range j, (s + i) := by
  induction j with
  | zero => simp
  | succ j ih => rw [ascPochhammer_succ_eval, ih, prod_range_succ]

private lemma exists_nat_div_sub_bound {a : ℝ} (ha : ∀ m : ℤ, a ≠ m) :
    ∃ B > 0, ∀ m : ℕ, |(m : ℝ) / ((m : ℝ) - a)| ≤ B := by
  let z₀ : ℤ := ⌊a⌋
  have hz₀_lt : (z₀ : ℝ) < a := lt_of_le_of_ne (Int.floor_le a) (ha z₀).symm
  have ha_lt_z₁ : a < (z₀ : ℝ) + 1 := Int.lt_floor_add_one a
  let δ_a : ℝ := min (a - z₀) ((z₀ : ℝ) + 1 - a)
  have hδ_pos : 0 < δ_a := lt_min (sub_pos.mpr hz₀_lt) (sub_pos.mpr ha_lt_z₁)
  have hdist : ∀ m : ℕ, δ_a ≤ |(m : ℝ) - a| := by
    intro m
    rcases le_or_gt (m : ℤ) z₀ with hm | hm
    · have hmR : (m : ℝ) ≤ z₀ := by exact_mod_cast hm
      have hsub : (m : ℝ) - a ≤ 0 := by linarith
      rw [abs_of_nonpos hsub]
      exact (min_le_left _ _).trans (by linarith)
    · have hm1 : z₀ + 1 ≤ (m : ℤ) := hm
      have hmR : (z₀ : ℝ) + 1 ≤ m := by exact_mod_cast hm1
      have hsub : 0 ≤ (m : ℝ) - a := by linarith
      rw [abs_of_nonneg hsub]
      exact (min_le_right _ _).trans (by linarith)
  let M : ℕ := ⌈|a|⌉₊ + 1
  let B : ℝ := max 2 ((2 * (M : ℝ)) / δ_a)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_two (le_max_left _ _)
  refine ⟨B, hB_pos, fun m ↦ ?_⟩
  rw [abs_div, abs_of_nonneg (Nat.cast_nonneg m)]
  rcases le_or_gt (2 * M) m with hm | hm
  · have ha_le_M : |a| ≤ M := (Nat.le_ceil |a|).trans (by dsimp only [M]; norm_cast; omega)
    have hmR : 2 * (M : ℝ) ≤ m := by exact_mod_cast hm
    have hden_pos : 0 < (m : ℝ) / 2 := by
      have hM_pos : (0 : ℝ) < M := by dsimp only [M]; positivity
      linarith
    have hden_ge : (m : ℝ) / 2 ≤ |(m : ℝ) - a| := by
      have h1 : (m : ℝ) - |a| ≤ |(m : ℝ) - a| := by
        have := abs_sub_abs_le_abs_sub (m : ℝ) a
        rwa [abs_of_nonneg (Nat.cast_nonneg m)] at this
      linarith
    have hm_ne : (m : ℝ) ≠ 0 := by linarith
    calc (m : ℝ) / |(m : ℝ) - a|
        ≤ (m : ℝ) / ((m : ℝ) / 2) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg m) hden_pos hden_ge
      _ = 2 := by field_simp [hm_ne]
      _ ≤ B := le_max_left _ _
  · have hmR : (m : ℝ) ≤ 2 * (M : ℝ) := by exact_mod_cast hm.le
    calc (m : ℝ) / |(m : ℝ) - a|
        ≤ (2 * (M : ℝ)) / δ_a := div_le_div₀ (by positivity) hmR hδ_pos (hdist m)
      _ ≤ B := le_max_right _ _

/-- **Large-`k` polynomial limit**: when `a ≠ m` for every integer `m : ℤ`,
`Real.kummerM a (a - k) x → 1` as `k → ∞` for every `x : ℝ`. -/
theorem tendsto_kummerM_sub_natCast {a : ℝ} (ha : ∀ m : ℤ, a ≠ m) (x : ℝ) :
    Tendsto (fun k : ℕ ↦ kummerM a (a - k) x) atTop (𝓝 1) := by
  obtain ⟨B, hB_pos, hB⟩ := exists_nat_div_sub_bound ha
  let r : ℕ → ℕ → ℝ := fun k j ↦
    ∏ i ∈ range j, (((k - i : ℕ) : ℝ) / (((k - i : ℕ) : ℝ) - a))
  let F : ℕ → ℕ → ℝ := fun k j ↦ if j ≤ k then r k j * ((-x) ^ j / (j ! : ℝ)) else 0
  have hb : ∀ k n : ℕ, (a - k) + n ≠ 0 := fun k n h ↦
    ha ((k : ℤ) - (n : ℤ)) (by push_cast; linarith)
  have hkummer_eq : ∀ k : ℕ, kummerM a (a - k) x = exp x * ∑' j : ℕ, F k j := by
    intro k
    rw [kummerM_kummer_transform a (hb k) x, show a - (k : ℝ) - a = -(k : ℝ) by ring,
      kummerM_eq_Gamma_mul_regularizedKummerM (-(k : ℝ)) (hb k) (-x),
      ← tsum_regularizedKummerM (-(k : ℝ)) (a - k) (-x)]
    congr 1
    have hfin1 : (∑' j : ℕ, (ascPochhammer ℝ j).eval (-(k : ℝ)) /
        ((j ! : ℝ) * Gamma (a - k + j)) * (-x) ^ j) =
        ∑ j ∈ range (k + 1), (ascPochhammer ℝ j).eval (-(k : ℝ)) /
          ((j ! : ℝ) * Gamma (a - k + j)) * (-x) ^ j :=
      tsum_eq_sum fun j hj ↦ by
        have hkj : k < j := Nat.lt_of_not_ge (Nat.lt_succ_iff.not.mp (mem_range.not.mp hj))
        have hz : (ascPochhammer ℝ j).eval (-(k : ℝ)) = 0 :=
          (ascPochhammer_eval_eq_zero_iff _ _).mpr ⟨k, hkj, by simp⟩
        simp [hz]
    have hfin2 : (∑' j : ℕ, F k j) = ∑ j ∈ range (k + 1), F k j :=
      tsum_eq_sum fun j hj ↦ by
        have hkj : ¬ j ≤ k := Nat.lt_succ_iff.not.mp (mem_range.not.mp hj)
        simp [F, hkj]
    rw [hfin1, hfin2, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hGak_ne : Gamma (a - k) ≠ 0 := Gamma_ne_zero fun n hn ↦ hb k n (by linarith)
    have hGakj : Gamma (a - k + j) = (ascPochhammer ℝ j).eval (a - k) * Gamma (a - k) :=
      (div_eq_iff hGak_ne).mp
        (Gamma_add_nat_div_Gamma_eq (a - k) fun n hn ↦ hb k n (by linarith))
    have hsign_prod : (-1 : ℝ) ^ j = ∏ _ ∈ range j, (-1 : ℝ) := by simp
    have hnum : (ascPochhammer ℝ j).eval (-(k : ℝ)) =
        (-1 : ℝ) ^ j * ∏ i ∈ range j, ((k - i : ℕ) : ℝ) := by
      rw [ascPochhammer_eval_eq_prod_range, hsign_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := (mem_range.mp hi).le.trans hjk
      rw [Nat.cast_sub hik]; ring
    have hden : (ascPochhammer ℝ j).eval (a - k) =
        (-1 : ℝ) ^ j * ∏ i ∈ range j, (((k - i : ℕ) : ℝ) - a) := by
      rw [ascPochhammer_eval_eq_prod_range, hsign_prod, ← prod_mul_distrib]
      refine prod_congr rfl fun i hi ↦ ?_
      have hik : i ≤ k := (mem_range.mp hi).le.trans hjk
      rw [Nat.cast_sub hik]; ring
    have hden_ne : ∏ i ∈ range j, (((k - i : ℕ) : ℝ) - a) ≠ 0 :=
      prod_ne_zero_iff.mpr fun i _ ↦ sub_ne_zero.mpr (by exact_mod_cast (ha ((k - i : ℕ) : ℤ)).symm)
    have hsign_ne : (-1 : ℝ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
    have hratio : (ascPochhammer ℝ j).eval (-(k : ℝ)) / (ascPochhammer ℝ j).eval (a - k) =
        r k j := by
      rw [hnum, hden, mul_div_mul_left _ _ hsign_ne, ← prod_div_distrib]
    simp only [F, hjk, ↓reduceIte]
    rw [hGakj, ← hratio]
    field_simp [hGak_ne, mul_ne_zero hsign_ne hden_ne,
      (Nat.cast_ne_zero.mpr j.factorial_ne_zero : (j ! : ℝ) ≠ 0)]
  have hbound_sum : Summable (fun j : ℕ ↦ (B * |x|) ^ j / (j ! : ℝ)) :=
    summable_pow_div_factorial (B * |x|)
  have hF_lim : ∀ j : ℕ, Tendsto (fun k : ℕ ↦ F k j) atTop (𝓝 ((-x) ^ j / (j ! : ℝ))) := by
    intro j
    have hr_lim : Tendsto (fun k : ℕ ↦ r k j) atTop (𝓝 1) := by
      have hfactor : ∀ i ∈ range j,
          Tendsto (fun k : ℕ ↦ ((k - i : ℕ) : ℝ) / (((k - i : ℕ) : ℝ) - a)) atTop (𝓝 1) := by
        intro i _
        have h1 : Tendsto (fun k : ℕ ↦ 1 - (i : ℝ) / k) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        have h2 : Tendsto (fun k : ℕ ↦ 1 - ((i : ℝ) + a) / k) atTop (𝓝 (1 - 0)) :=
          tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop)
        rw [sub_zero] at h1 h2
        have hdiv : Tendsto (fun k : ℕ ↦ (1 - (i : ℝ) / k) / (1 - ((i : ℝ) + a) / k))
            atTop (𝓝 1) := by
          simpa [Pi.div_def] using h1.div h2 one_ne_zero
        refine hdiv.congr' ?_
        filter_upwards [eventually_gt_atTop i] with k hk
        have hk_pos : (0 : ℝ) < k := by exact_mod_cast Nat.lt_of_le_of_lt (Nat.zero_le i) hk
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        have hnum_eq : 1 - (i : ℝ) / k = ((k : ℝ) - i) / k := by field_simp [hk_ne]
        have hden_eq : 1 - ((i : ℝ) + a) / k = ((k : ℝ) - i - a) / k := by
          field_simp [hk_ne]; ring
        rw [Nat.cast_sub hk.le, hnum_eq, hden_eq, div_div_div_cancel_right₀ hk_ne]
      dsimp only [r]
      simpa only [prod_const_one] using tendsto_finsetProd (range j) hfactor
    have hmul := hr_lim.mul_const ((-x) ^ j / (j ! : ℝ))
    rw [one_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop j] with k hk
    simp [F, hk]
  have hF_bound : ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, ‖F k j‖ ≤ (B * |x|) ^ j / (j ! : ℝ) := by
    refine Eventually.of_forall fun k j ↦ ?_
    dsimp only [F]
    split_ifs with hjk
    · have hr_le : |r k j| ≤ B ^ j := by
        dsimp only [r]
        clear hjk
        induction j with
        | zero => simp
        | succ m ih =>
          rw [prod_range_succ, abs_mul, pow_succ]
          exact mul_le_mul ih (hB (k - m)) (abs_nonneg _) (pow_nonneg hB_pos.le m)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_neg,
        abs_of_pos (by positivity : 0 < (j ! : ℝ)), mul_pow, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hr_le (pow_nonneg (abs_nonneg x) j)) (by positivity)
    · rw [norm_zero]; positivity
  have htsum_lim := tendsto_tsum_of_dominated_convergence hbound_sum hF_lim hF_bound
  have hexp_neg : (∑' j : ℕ, (-x) ^ j / (j ! : ℝ)) = exp (-x) := by
    rw [exp_eq_exp_ℝ]
    simpa only [div_eq_inv_mul, smul_eq_mul] using
      (NormedSpace.expSeries_div_hasSum_exp (-x)).tsum_eq
  rw [hexp_neg] at htsum_lim
  have hprod := htsum_lim.const_mul (exp x)
  rw [← exp_add, add_neg_cancel, exp_zero] at hprod
  exact hprod.congr fun k ↦ (hkummer_eq k).symm

/-! ### Explicit Pole-Parameter Witness -/

/-- Explicit evaluation at the Gamma pole `b = 0`:
`Real.regularizedKummerM 1 0 x = x * Real.exp x` for all `x : ℝ`. -/
theorem regularizedKummerM_one_zero (x : ℝ) : regularizedKummerM 1 0 x = x * exp x := by
  have hrec := mul_regularizedKummerM_add_one 0 0 x
  rw [zero_add, regularizedKummerM_zero_left 0 x, Gamma_zero, inv_zero, sub_zero,
    regularizedKummerM_self (fun n ↦ by positivity) x, Gamma_one, div_one] at hrec
  exact hrec.symm

/-- Non-vacuity and strict positivity witness at the Gamma pole `b = 0`:
`0 < Real.regularizedKummerM 1 0 1`. -/
theorem regularizedKummerM_one_zero_one_pos : 0 < regularizedKummerM 1 0 1 := by
  rw [regularizedKummerM_one_zero, one_mul]
  exact exp_pos 1

end Real

end
