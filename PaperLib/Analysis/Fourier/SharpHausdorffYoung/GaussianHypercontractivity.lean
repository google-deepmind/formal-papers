/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fourier.HausdorffYoungLp
public import PaperLib.MeasureTheory.Integral.SharpYoung.OneDim

import PaperLib.Analysis.BooleanFunction.ChaosAsymptotics
import PaperLib.Analysis.BooleanFunction.ComplexHypercontractivity
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Fourier.FourierTransformDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.Holder
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Normed.Module.Annihilator
import TauCeti.MeasureTheory.Function.Lp.Dual
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp
import TauCeti.Probability.Moments.VanishingMoments
import TauCeti.RingTheory.Polynomial.Hermite.Derivative

/-!
# One-Dimensional Babenko–Beckner Sharp Hausdorff–Young Inequality

This module establishes Babenko–Beckner's sharp Hausdorff–Young inequality on $\mathbb{R}$: for
every exponent $1 \le p \le 2$ with conjugate exponent $p' = p / (p - 1)$ and every
$f \in L^p(\mathbb{R}, \mathbb{C})$,

$$\|\mathcal{F} f\|_{L^{p'}(\mathbb{R})} \le C_p \|f\|_{L^p(\mathbb{R})},$$

where $C_p = \mathrm{becknerYoungConst}(p) = \bigl(p^{1/p} / (p')^{1/p'}\bigr)^{1/2} \le 1$ (with
strict improvement $C_p < 1$ for $1 < p < 2$), and equality holds on the standard Gaussian
$x \mapsto e^{-\pi x^2}$.

The proof proceeds without external black boxes via:
1. Strict concavity of $(1 - c)\log(1 - c) - c\log c$ on $[0, 1/2]$, giving $C_p < 1$ for
   $1 < p < 2$;
2. Exact inductive Hermite–Gaussian Fourier transform computation
   $\mathcal{F}\bigl(x \mapsto h_d(\sqrt{2\pi p}\, x) e^{-\pi x^2}\bigr)(\xi) =
   (-i)^d (p - 1)^{d/2} h_d(\sqrt{2\pi p'}\, \xi) e^{-\pi \xi^2}$;
3. Central limit passage from Weissler's complex hypercontractivity on the discrete hypercube at
   purely imaginary parameter $z = -i\sqrt{p - 1}$ to finite linear combinations of normalized
   Hermite polynomials under the standard Gaussian measure $\gamma$;
4. Completeness of the Hermite–Gaussian span in $L^p(\mathbb{R}, \mathbb{C})$ via $L^p$ duality
   and Carleman/moment determinacy (`TauCeti.ae_eq_zero_of_forall_moment_eq_zero`).

## Main declarations

* `MeasureTheory.becknerYoungConst_one`, `MeasureTheory.becknerYoungConst_lt_one`,
  `MeasureTheory.becknerYoungConst_le_one`,
  `MeasureTheory.becknerYoungConst_three_div_two_lt_one`: exact bounds $C_p \le 1$ for
  $1 \le p \le 2$ and strict improvement $C_p < 1$ for $1 < p < 2$.
* `MeasureTheory.norm_fourierTransformLp_oneDim_le_becknerYoungConst`,
  `MeasureTheory.eLpNorm_fourierTransformLp_oneDim_le_becknerYoungConst`: sharp Babenko–Beckner
  inequality for `MeasureTheory.fourierTransformLp` on $\mathbb{R}$.
* `MeasureTheory.Integrable.eLpNorm_fourier_oneDim_le_becknerYoungConst`: sharp Babenko–Beckner
  inequality for the Fourier integral of integrable functions on $\mathbb{R}$.
* `MeasureTheory.eLpNorm_fourier_gaussian_pi_eq_becknerYoungConst`: exact Gaussian extremizer
  witness for all $1 \le p \le 2$.

## References

* Bivek Gupta, Amit K. Verma, *Short time quaternion quadratic phase Fourier transform and its
  uncertainty principles*, arXiv:2204.09017 (2022) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal FourierTransform SchwartzMap BigOperators BooleanFunction

/-! ### Section 1: Bounds on `becknerYoungConst` for `1 ≤ p ≤ 2` -/

/-- At `p = 1`, `becknerYoungConst 1 = 1`. -/
@[simp]
theorem becknerYoungConst_one : becknerYoungConst 1 = 1 := by
  rw [becknerYoungConst_def]
  norm_num

private lemma mul_log_lt_one_sub_mul_log {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1 / 2) :
    c * Real.log c < (1 - c) * Real.log (1 - c) := by
  let h : ℝ → ℝ := fun x ↦ (1 - x) * Real.log (1 - x) - x * Real.log x
  have hcont : Continuous h :=
    (Real.continuous_mul_log.comp (continuous_const.sub continuous_id)).sub Real.continuous_mul_log
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) (1 / 2),
      deriv h x = -Real.log (x * (1 - x)) - 2 := fun x hx ↦ by
    have hx0 : x ≠ 0 := hx.1.ne'
    have h1x0 : 1 - x ≠ 0 := by linarith [hx.2]
    have hx_pos : 0 < x := hx.1
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.log (1 - t))
        (-(Real.log (1 - x) + 1)) x := by
      have hsub : HasDerivAt (fun t : ℝ ↦ (1 : ℝ) - t) (-1) x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)
      exact ((Real.hasDerivAt_mul_log h1x0).comp x hsub).congr_deriv (by ring)
    have hd2 := Real.hasDerivAt_mul_log hx0
    have hd := hd1.fun_sub hd2
    rw [hd.deriv, Real.log_mul hx_pos.ne' h1x_pos.ne']
    ring
  have hanti : StrictAntiOn (deriv h) (interior (Icc (0 : ℝ) (1 / 2))) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [hderiv x hx, hderiv y hy]
    have hx_pos : 0 < x * (1 - x) := mul_pos hx.1 (by linarith [hx.2])
    have hy_pos : 0 < y * (1 - y) := mul_pos hy.1 (by linarith [hy.2])
    have hprod : x * (1 - x) < y * (1 - y) := by
      have : y * (1 - y) - x * (1 - x) = (y - x) * (1 - (x + y)) := by ring
      nlinarith [hx.2, hy.2]
    linarith [Real.log_lt_log hx_pos hprod]
  have hconc : StrictConcaveOn ℝ (Icc (0 : ℝ) (1 / 2)) h :=
    hanti.strictConcaveOn_of_deriv (convex_Icc 0 (1 / 2)) hcont.continuousOn
  have hc_mem : (1 - 2 * c) • (0 : ℝ) + (2 * c) • (1 / 2 : ℝ) = c := by
    simp only [smul_eq_mul]
    ring
  have hlt := @hconc.2 0 (left_mem_Icc.mpr (by norm_num)) (1 / 2)
    (right_mem_Icc.mpr (by norm_num)) (by norm_num) (1 - 2 * c) (2 * c)
    (by linarith) (by linarith) (by ring)
  have h0 : h 0 = 0 := by simp [h]
  have hhalf : h (1 / 2) = 0 := by
    dsimp [h]
    norm_num
  rw [hc_mem, h0, hhalf, smul_zero, smul_zero, add_zero] at hlt
  dsimp [h] at hlt
  linarith

/-- For every `1 < p < 2`, Beckner's constant is strictly less than `1`. -/
theorem becknerYoungConst_lt_one {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2) :
    becknerYoungConst p < 1 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let c' : ℝ := 1 / p
  have hc'0 : 0 < c' := by positivity
  have hc'half : 1 / 2 < c' := one_div_lt_one_div_of_lt hp_pos hp2
  have hc'1 : c' < 1 := div_lt_one hp_pos |>.mpr hp1
  let c : ℝ := 1 - c'
  have hc0 : 0 < c := sub_pos.mpr hc'1
  have hchalf : c < 1 / 2 := by linarith
  have hp_eq : p = 1 / c' := by simp [c']
  rw [hp_eq, becknerYoungConst_one_div hc'0 hc'1]
  refine (Real.sqrt_lt' (by norm_num)).mpr ?_
  rw [one_pow, div_lt_one (Real.rpow_pos_of_pos hc'0 c'), Real.rpow_def_of_pos hc0,
    Real.rpow_def_of_pos hc'0]
  dsimp [c]
  have hml := mul_log_lt_one_sub_mul_log hc0 hchalf
  have h1c_eq : 1 - c = c' := by dsimp [c]; ring
  rw [h1c_eq] at hml
  exact Real.exp_lt_exp.mpr (by simpa [mul_comm] using hml)

/-- For every `1 ≤ p ≤ 2`, `becknerYoungConst p ≤ 1`. -/
theorem becknerYoungConst_le_one {p : ℝ} (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    becknerYoungConst p ≤ 1 := by
  rcases hp1.eq_or_lt with rfl | hp1'
  · simp
  rcases hp2.eq_or_lt with rfl | hp2'
  · simp
  exact (becknerYoungConst_lt_one hp1' hp2').le

/-- At `p = 3 / 2`, Beckner's constant satisfies `becknerYoungConst (3 / 2) < 1`. -/
theorem becknerYoungConst_three_div_two_lt_one : becknerYoungConst (3 / 2) < 1 :=
  becknerYoungConst_lt_one (by norm_num) (by norm_num)

/-! ### Section 2: Hermite–Gaussian Schwartz Basis and Exact Fourier Transform -/

section HermiteGaussianFourier

private lemma integrable_poly_mul_gaussianPi (q : Polynomial ℝ) :
    Integrable (fun x : ℝ ↦ q.eval x * Real.exp (-Real.pi * x ^ 2)) volume := by
  have hw : (2 * Real.pi)⁻¹ ≠ 0 := inv_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have h := TauCeti.integrable_eval_mul_gaussianEnvelope 0 q
    (w := ⟨(2 * Real.pi)⁻¹, by positivity⟩) (ne_of_apply_ne ((↑) : ℝ≥0 → ℝ) hw)
  refine h.congr (ae_of_all _ fun x ↦ ?_)
  simp only [sub_zero]
  change Polynomial.eval x q * Real.exp (-x ^ 2 / (2 * (2 * Real.pi)⁻¹)) =
    Polynomial.eval x q * Real.exp (-Real.pi * x ^ 2)
  congr 2
  field_simp [Real.pi_ne_zero]

private lemma integrable_hermiteScaled (a : ℝ) (d : ℕ) :
    Integrable (fun x : ℝ ↦
      (Polynomial.aeval (a * x) (Polynomial.hermite d) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) volume := by
  let q : Polynomial ℝ := (TauCeti.hermiteℝ d).comp (Polynomial.C a * Polynomial.X)
  have hreal := integrable_poly_mul_gaussianPi q
  have hcast :
      (fun x : ℝ ↦
        (Polynomial.aeval (a * x) (Polynomial.hermite d) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) =
      fun x : ℝ ↦ ((q.eval x * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) := by
    funext x
    simp only [q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      TauCeti.eval_hermiteℝ, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow]
  rw [hcast]
  exact Complex.ofRealCLM.integrable_comp hreal

private lemma integrable_id_mul_hermiteScaled (a : ℝ) (d : ℕ) :
    Integrable (fun x : ℝ ↦
      (x : ℂ) * ((Polynomial.aeval (a * x) (Polynomial.hermite d) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2))) volume := by
  let q : Polynomial ℝ := Polynomial.X * ((TauCeti.hermiteℝ d).comp (Polynomial.C a * Polynomial.X))
  have hreal := integrable_poly_mul_gaussianPi q
  have hcast :
      (fun x : ℝ ↦
        (x : ℂ) * ((Polynomial.aeval (a * x) (Polynomial.hermite d) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2))) =
      fun x : ℝ ↦ ((q.eval x * Real.exp (-Real.pi * x ^ 2) : ℝ) : ℂ) := by
    funext x
    simp only [q, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_C,
      TauCeti.eval_hermiteℝ, Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg,
      Complex.ofReal_pow, mul_assoc]
  rw [hcast]
  exact Complex.ofRealCLM.integrable_comp hreal

private lemma hasDerivAt_hermiteScaled (b : ℝ) (d : ℕ) (ξ : ℝ) :
    HasDerivAt
      (fun t : ℝ ↦ (Polynomial.aeval (b * t) (Polynomial.hermite d) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2))
      ((b * (d : ℂ) * (Polynomial.aeval (b * ξ) (Polynomial.hermite (d - 1)) : ℂ) -
        2 * Real.pi * (ξ : ℂ) * (Polynomial.aeval (b * ξ) (Polynomial.hermite d) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2)) ξ := by
  let p : Polynomial ℝ := (TauCeti.hermiteℝ d).comp (Polynomial.C b * Polynomial.X)
  have hp_eval : ∀ t : ℝ, Polynomial.aeval (b * t) (Polynomial.hermite d) = p.eval t :=
    fun t ↦ by
      simp [p, Polynomial.eval_comp, TauCeti.eval_hermiteℝ]
  have hp_deriv : HasDerivAt p.eval (p.derivative.eval ξ) ξ := p.hasDerivAt ξ
  have hp_deriv_val : p.derivative.eval ξ =
      b * (d : ℝ) * Polynomial.aeval (b * ξ) (Polynomial.hermite (d - 1)) := by
    have hcomp : p.derivative =
        ((TauCeti.hermiteℝ d).derivative.comp (Polynomial.C b * Polynomial.X)) *
          Polynomial.C b := by
      simp only [p, Polynomial.derivative_comp, Polynomial.derivative_mul, Polynomial.derivative_C,
        zero_mul, one_mul, add_zero, Polynomial.derivative_X, mul_comm]
    have herm_eq : ∀ k, TauCeti.hermiteℝ k = (Polynomial.hermite k).map (Int.castRingHom ℝ) :=
      fun k ↦ Polynomial.funext fun x ↦ by
        rw [TauCeti.eval_hermiteℝ, ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]
    have hder_eq : (TauCeti.hermiteℝ d).derivative =
        (d : ℝ) • TauCeti.hermiteℝ (d - 1) := by
      rw [herm_eq d, herm_eq (d - 1), Polynomial.derivative_map, Polynomial.derivative_hermite]
      rw [Polynomial.map_mul, Polynomial.map_natCast, Algebra.smul_def,
        Polynomial.algebraMap_eq, map_natCast]
    rw [hcomp, hder_eq, Polynomial.eval_mul, Polynomial.eval_comp, Polynomial.eval_smul,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul,
      TauCeti.eval_hermiteℝ]
    ring
  have hp_c : HasDerivAt
      (fun t : ℝ ↦ (Polynomial.aeval (b * t) (Polynomial.hermite d) : ℂ))
      ((b * (d : ℝ) * Polynomial.aeval (b * ξ) (Polynomial.hermite (d - 1)) : ℝ) : ℂ) ξ := by
    have h1 : HasDerivAt (fun t : ℝ ↦ p.eval t)
        (b * (d : ℝ) * Polynomial.aeval (b * ξ) (Polynomial.hermite (d - 1))) ξ :=
      hp_deriv_val ▸ hp_deriv
    have h2 : HasDerivAt (fun t : ℝ ↦ ((p.eval t : ℝ) : ℂ))
        ((b * (d : ℝ) * Polynomial.aeval (b * ξ) (Polynomial.hermite (d - 1)) : ℝ) : ℂ) ξ :=
      h1.ofReal_comp
    simpa only [hp_eval] using h2
  have hexp_c : HasDerivAt (fun t : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2))
      ((-(2 : ℂ) * Real.pi * (ξ : ℂ)) * Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2)) ξ := by
    have hid : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 ξ :=
      (hasDerivAt_id ξ).ofReal_comp
    have hpow : HasDerivAt (fun t : ℝ ↦ (t : ℂ) ^ 2) (2 * (ξ : ℂ)) ξ := by
      convert hid.pow 2 using 1
      ring
    have hmul := hpow.const_mul (-(Real.pi : ℂ))
    convert hmul.cexp using 1
    ring
  convert hp_c.mul hexp_c using 1
  push_cast
  ring

private lemma hermite_real_recurrence (a x : ℝ) (d : ℕ) :
    (Polynomial.aeval (a * x) (Polynomial.hermite (d + 1)) : ℂ) =
      (a : ℂ) * (x : ℂ) * (Polynomial.aeval (a * x) (Polynomial.hermite d) : ℂ) -
        (d : ℂ) * (Polynomial.aeval (a * x) (Polynomial.hermite (d - 1)) : ℂ) := by
  have h1 : Polynomial.hermite (d + 1) =
      Polynomial.X * Polynomial.hermite d - (d : Polynomial ℤ) * Polynomial.hermite (d - 1) := by
    rw [Polynomial.hermite_succ, Polynomial.derivative_hermite]
  have h2 := congrArg (Polynomial.aeval (a * x)) h1
  simp only [map_sub, map_mul, Polynomial.aeval_X, map_natCast] at h2
  have h2c := congrArg (fun r : ℝ ↦ (r : ℂ)) h2
  push_cast at h2c
  simpa only [mul_assoc] using h2c

private lemma fourier_hermiteScaled {p : ℝ} (hp : 1 < p) (d : ℕ) (ξ : ℝ) :
    𝓕 (fun x : ℝ ↦ (Polynomial.aeval (Real.sqrt (2 * Real.pi * p) * x)
        (Polynomial.hermite d) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) ξ =
      (-Complex.I) ^ d * (Real.sqrt (p - 1) : ℂ) ^ d *
        (Polynomial.aeval (Real.sqrt (2 * Real.pi * (p / (p - 1))) * ξ)
          (Polynomial.hermite d) : ℂ) * Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp
  have hp_pos : 0 < p := zero_lt_one.trans hp
  let q : ℝ := p / (p - 1)
  have hq_pos : 0 < q := div_pos hp_pos hp_sub
  let a : ℝ := Real.sqrt (2 * Real.pi * p)
  let b : ℝ := Real.sqrt (2 * Real.pi * q)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by positivity)
  let F : ℕ → ℝ → ℂ := fun k x ↦
    (Polynomial.aeval (a * x) (Polynomial.hermite k) : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)
  let G : ℕ → ℝ → ℂ := fun k t ↦
    (Polynomial.aeval (b * t) (Polynomial.hermite k) : ℂ) *
      Complex.exp (-(Real.pi : ℂ) * (t : ℂ) ^ 2)
  have hmain : ∀ k : ℕ, ∀ t : ℝ,
      𝓕 (F k) t = (-Complex.I) ^ k * (Real.sqrt (p - 1) : ℂ) ^ k * G k t := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      cases k with
      | zero =>
        intro t
        have h0 : F 0 = fun x : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (1 : ℂ) * (x : ℂ) ^ 2) := by
          funext x
          simp [F]
        rw [h0, fourier_gaussian_pi (b := (1 : ℂ)) (by simp)]
        simp [G, div_self]
      | succ k =>
        intro t
        have hrec_F : F (k + 1) = fun x : ℝ ↦
            (a : ℂ) * ((x : ℂ) * F k x) - (k : ℂ) * F (k - 1) x := by
          funext x
          simp only [F]
          rw [hermite_real_recurrence a x k]
          ring
        have hint_xF : Integrable (fun x : ℝ ↦ (x : ℂ) * F k x) volume :=
          integrable_id_mul_hermiteScaled a k
        have hint_aF : Integrable (fun x : ℝ ↦ (a : ℂ) * ((x : ℂ) * F k x)) volume :=
          hint_xF.const_mul (a : ℂ)
        have hint_kF : Integrable (fun x : ℝ ↦ (k : ℂ) * F (k - 1) x) volume :=
          (integrable_hermiteScaled a (k - 1)).const_mul (k : ℂ)
        have hF_sub : 𝓕 (F (k + 1)) t =
            (a : ℂ) * 𝓕 (fun x : ℝ ↦ (x : ℂ) * F k x) t -
              (k : ℂ) * 𝓕 (F (k - 1)) t := by
          rw [hrec_F]
          change 𝓕 ((fun x : ℝ ↦ (a : ℂ) * ((x : ℂ) * F k x)) -
              fun x : ℝ ↦ (k : ℂ) * F (k - 1) x) t = _
          rw [Integrable.fourier_sub hint_aF hint_kF, Pi.sub_apply,
            show (fun x : ℝ ↦ (a : ℂ) * ((x : ℂ) * F k x)) =
              (a : ℂ) • (fun x : ℝ ↦ (x : ℂ) * F k x) from rfl,
            show (fun x : ℝ ↦ (k : ℂ) * F (k - 1) x) = (k : ℂ) • F (k - 1) from rfl,
            Real.fourier_const_smul, Real.fourier_const_smul]
          simp [smul_eq_mul]
        have hderiv_F : deriv (𝓕 (F k)) t =
            (-2 * Real.pi * Complex.I) * 𝓕 (fun x : ℝ ↦ (x : ℂ) * F k x) t := by
          have hd := congrFun (Real.deriv_fourier (integrable_hermiteScaled a k)
            (by simpa only [Complex.real_smul] using hint_xF)) t
          rw [hd]
          have hfn : (fun x : ℝ ↦ (-2 * Real.pi * Complex.I * (x : ℂ)) • F k x) =
              (-2 * Real.pi * Complex.I) • (fun x : ℝ ↦ (x : ℂ) * F k x) := by
            funext x
            simp only [Pi.smul_apply, smul_eq_mul]
            ring
          rw [hfn, Real.fourier_const_smul]
          simp [smul_eq_mul]
        have hfactor_a : (a : ℂ) * 𝓕 (fun x : ℝ ↦ (x : ℂ) * F k x) t =
            (Complex.I * (a : ℂ) / (2 * Real.pi)) * deriv (𝓕 (F k)) t := by
          rw [hderiv_F]
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          field_simp [hpi, Complex.I_ne_zero]
          rw [Complex.I_sq]
          ring
        have hFk_eq : 𝓕 (F k) =
            fun u : ℝ ↦ ((-Complex.I) ^ k * (Real.sqrt (p - 1) : ℂ) ^ k) * G k u :=
          funext (ih k (Nat.lt_succ_self k))
        have hderiv_Fk : deriv (𝓕 (F k)) t =
            ((-Complex.I) ^ k * (Real.sqrt (p - 1) : ℂ) ^ k) * deriv (G k) t := by
          rw [hFk_eq, deriv_const_mul _ (hasDerivAt_hermiteScaled b k t).differentiableAt]
        have hderiv_Gk : deriv (G k) t =
            ((b : ℂ) - 2 * Real.pi / (b : ℂ)) * (k : ℂ) * G (k - 1) t -
              (2 * Real.pi / (b : ℂ)) * G (k + 1) t := by
          rw [(hasDerivAt_hermiteScaled b k t).deriv]
          have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
          have hrec_G := hermite_real_recurrence b t k
          have hbt : (b : ℂ) * (t : ℂ) * (Polynomial.aeval (b * t) (Polynomial.hermite k) : ℂ) =
              (Polynomial.aeval (b * t) (Polynomial.hermite (k + 1)) : ℂ) +
                (k : ℂ) * (Polynomial.aeval (b * t) (Polynomial.hermite (k - 1)) : ℂ) := by
            rw [hrec_G]; ring
          have h2pi_t : 2 * (Real.pi : ℂ) * (t : ℂ) *
                (Polynomial.aeval (b * t) (Polynomial.hermite k) : ℂ) =
              (2 * (Real.pi : ℂ) / (b : ℂ)) *
                ((b : ℂ) * (t : ℂ) * (Polynomial.aeval (b * t) (Polynomial.hermite k) : ℂ)) := by
            field_simp [hb_c]
          rw [h2pi_t, hbt]
          simp only [G]
          ring
        have ha_sq : a ^ 2 = 2 * Real.pi * p := Real.sq_sqrt (by positivity)
        have hb_sq : b ^ 2 = 2 * Real.pi * q := Real.sq_sqrt (by positivity)
        have h_ab : a / b = Real.sqrt (p - 1) := by
          rw [← Real.sqrt_div (by positivity)]
          congr 1
          dsimp [q]
          field_simp [hp_sub.ne']
        have h_pq_rel : a / (2 * Real.pi) * (b - 2 * Real.pi / b) = (Real.sqrt (p - 1))⁻¹ := by
          have hb2 : b ^ 2 = 2 * Real.pi * (p / (p - 1)) := hb_sq
          have h1 : a / (2 * Real.pi) * (b - 2 * Real.pi / b) =
              (a * (b ^ 2 - 2 * Real.pi)) / (2 * Real.pi * b) := by
            field_simp [Real.pi_ne_zero, hb_pos.ne']
          rw [h1, hb2]
          have h2 : 2 * Real.pi * (p / (p - 1)) - 2 * Real.pi = 2 * Real.pi / (p - 1) := by
            field_simp [hp_sub.ne']; ring
          rw [h2, show a * (2 * Real.pi / (p - 1)) / (2 * Real.pi * b) =
              (a / b) / (p - 1) by field_simp [Real.pi_ne_zero, hb_pos.ne', hp_sub.ne'], h_ab]
          have hs_ne : Real.sqrt (p - 1) ≠ 0 := (Real.sqrt_pos.mpr hp_sub).ne'
          calc Real.sqrt (p - 1) / (p - 1)
              = Real.sqrt (p - 1) / (Real.sqrt (p - 1) * Real.sqrt (p - 1)) := by
                  rw [Real.mul_self_sqrt hp_sub.le]
            _ = (Real.sqrt (p - 1))⁻¹ := by field_simp [hs_ne]
        have h_main_coeff : (Complex.I * (a : ℂ) / (2 * Real.pi)) *
            ((-Complex.I) ^ k * (Real.sqrt (p - 1) : ℂ) ^ k * -(2 * Real.pi / (b : ℂ))) =
            (-Complex.I) ^ (k + 1) * (Real.sqrt (p - 1) : ℂ) ^ (k + 1) := by
          have h1 : (Complex.I * (a : ℂ) / (2 * Real.pi)) * -(2 * Real.pi / (b : ℂ)) =
              (-Complex.I) * (Real.sqrt (p - 1) : ℂ) := by
            have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
            have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb_pos.ne'
            rw [← h_ab]
            push_cast
            field_simp [hpi, hb_c]
          rw [pow_succ, pow_succ]
          calc (Complex.I * (a : ℂ) / (2 * Real.pi)) *
                ((-Complex.I) ^ k * (Real.sqrt (p - 1) : ℂ) ^ k * -(2 * Real.pi / (b : ℂ)))
              = ((Complex.I * (a : ℂ) / (2 * Real.pi)) * -(2 * Real.pi / (b : ℂ))) *
                  ((-Complex.I) ^ k * (Real.sqrt (p - 1) : ℂ) ^ k) := by ring
            _ = (-Complex.I * (Real.sqrt (p - 1) : ℂ)) *
                  ((-Complex.I) ^ k * (Real.sqrt (p - 1) : ℂ) ^ k) := by rw [h1]
            _ = _ := by ring
        rw [hF_sub, hfactor_a, hderiv_Fk, hderiv_Gk]
        cases k with
        | zero =>
          simp only [Nat.cast_zero, mul_zero, zero_mul, sub_zero, zero_sub, Nat.zero_add]
          rw [← h_main_coeff]
          ring
        | succ m =>
          have ih_m := ih m (by omega) t
          rw [show m + 1 - 1 = m by omega, ih_m]
          have h_cancel : (Complex.I * (a : ℂ) / (2 * Real.pi)) *
              ((-Complex.I) ^ (m + 1) * (Real.sqrt (p - 1) : ℂ) ^ (m + 1) *
                ((b : ℂ) - 2 * Real.pi / (b : ℂ))) -
              (-Complex.I) ^ m * (Real.sqrt (p - 1) : ℂ) ^ m = 0 := by
            have hrel_c : (a : ℂ) / (2 * Real.pi) * ((b : ℂ) - 2 * Real.pi / (b : ℂ)) =
                (Real.sqrt (p - 1) : ℂ)⁻¹ := by
              have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) h_pq_rel
              push_cast at hc
              exact hc
            have hs_ne : (Real.sqrt (p - 1) : ℂ) ≠ 0 :=
              Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp_sub).ne'
            have hI : Complex.I * (-Complex.I) = 1 := by
              rw [mul_neg, Complex.I_mul_I, neg_neg]
            calc (Complex.I * (a : ℂ) / (2 * Real.pi)) *
                  ((-Complex.I) ^ (m + 1) * (Real.sqrt (p - 1) : ℂ) ^ (m + 1) *
                    ((b : ℂ) - 2 * Real.pi / (b : ℂ))) -
                  (-Complex.I) ^ m * (Real.sqrt (p - 1) : ℂ) ^ m
                = (Complex.I * (-Complex.I)) * (-Complex.I) ^ m *
                    ((a : ℂ) / (2 * Real.pi) * ((b : ℂ) - 2 * Real.pi / (b : ℂ)) *
                      (Real.sqrt (p - 1) : ℂ)) * (Real.sqrt (p - 1) : ℂ) ^ m -
                    (-Complex.I) ^ m * (Real.sqrt (p - 1) : ℂ) ^ m := by
                    rw [pow_succ, pow_succ]
                    ring
              _ = 1 * (-Complex.I) ^ m * ((Real.sqrt (p - 1) : ℂ)⁻¹ * (Real.sqrt (p - 1) : ℂ)) *
                    (Real.sqrt (p - 1) : ℂ) ^ m -
                    (-Complex.I) ^ m * (Real.sqrt (p - 1) : ℂ) ^ m := by
                    rw [hI, hrel_c]
              _ = 0 := by
                    rw [inv_mul_cancel₀ hs_ne]
                    ring
          calc (Complex.I * (a : ℂ) / (2 * Real.pi)) *
                ((-Complex.I) ^ (m + 1) * (Real.sqrt (p - 1) : ℂ) ^ (m + 1) *
                  (((b : ℂ) - 2 * Real.pi / (b : ℂ)) * ((m + 1 : ℕ) : ℂ) * G m t -
                    2 * Real.pi / (b : ℂ) * G (m + 1 + 1) t)) -
                ((m + 1 : ℕ) : ℂ) * ((-Complex.I) ^ m * (Real.sqrt (p - 1) : ℂ) ^ m * G m t)
              = ((Complex.I * (a : ℂ) / (2 * Real.pi)) *
                  ((-Complex.I) ^ (m + 1) * (Real.sqrt (p - 1) : ℂ) ^ (m + 1) *
                    -(2 * Real.pi / (b : ℂ)))) * G (m + 1 + 1) t +
                  ((m + 1 : ℕ) : ℂ) *
                    ((Complex.I * (a : ℂ) / (2 * Real.pi)) *
                      ((-Complex.I) ^ (m + 1) * (Real.sqrt (p - 1) : ℂ) ^ (m + 1) *
                        ((b : ℂ) - 2 * Real.pi / (b : ℂ))) -
                      (-Complex.I) ^ m * (Real.sqrt (p - 1) : ℂ) ^ m) * G m t := by ring
            _ = (-Complex.I) ^ (m + 1 + 1) * (Real.sqrt (p - 1) : ℂ) ^ (m + 1 + 1) *
                  G (m + 1 + 1) t := by
                rw [h_main_coeff, h_cancel, mul_zero, zero_mul, add_zero]
  simpa only [F, G, q, a, b, mul_assoc] using hmain d ξ

private lemma hasTemperateGrowth_eval_complex (q : Polynomial ℝ) :
    Function.HasTemperateGrowth fun x : ℝ ↦ ((Polynomial.eval x q : ℝ) : ℂ) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    convert hp.add hq using 1
    ext x
    simp
  | monomial k c =>
    have hm : Function.HasTemperateGrowth ((fun _ : ℝ ↦ (c : ℂ)) * (fun x : ℝ ↦ (x : ℂ)) ^ k) :=
      (Function.HasTemperateGrowth.const (c : ℂ)).mul
        ((Complex.hasTemperateGrowth_ofReal.comp Function.HasTemperateGrowth.id').pow k)
    convert hm using 1
    ext x
    simp

private noncomputable def hermiteGaussianSchwartz (b : ℝ) (d : ℕ) : 𝓢(ℝ, ℂ) :=
  let q : Polynomial ℝ :=
    Polynomial.C (Real.sqrt (d.factorial : ℝ))⁻¹ *
      ((TauCeti.hermiteℝ d).comp (Polynomial.C (Real.sqrt (2 * Real.pi * b)) * Polynomial.X))
  SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ ((Polynomial.eval x q : ℝ) : ℂ))
    (SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos))

private lemma hermiteGaussianSchwartz_apply (b : ℝ) (d : ℕ) (x : ℝ) :
    hermiteGaussianSchwartz b d x =
      (normHermite d (Real.sqrt (2 * Real.pi * b) * x) : ℂ) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := by
  let q : Polynomial ℝ :=
    Polynomial.C (Real.sqrt (d.factorial : ℝ))⁻¹ *
      ((TauCeti.hermiteℝ d).comp (Polynomial.C (Real.sqrt (2 * Real.pi * b)) * Polynomial.X))
  change SchwartzMap.smulLeftCLM ℂ (fun t : ℝ ↦ ((Polynomial.eval t q : ℝ) : ℂ))
      (SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos)) x = _
  rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_eval_complex q),
    SchwartzMap.gaussian_apply, smul_eq_mul, Real.norm_eq_abs,
    show ((|x| : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 from by exact_mod_cast sq_abs x]
  simp only [q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, Polynomial.eval_X,
    normHermite_eq_eval_hermiteℝ, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv]

private lemma fourier_hermiteGaussianSchwartz {p : ℝ} (hp : 1 < p) (d : ℕ) :
    𝓕 (hermiteGaussianSchwartz p d) =
      ((-Complex.I) ^ d * (Real.sqrt (p - 1) : ℂ) ^ d) •
        hermiteGaussianSchwartz (p / (p - 1)) d := by
  ext ξ
  rw [SchwartzMap.fourier_coe, smul_apply, smul_eq_mul,
    hermiteGaussianSchwartz_apply (p / (p - 1)) d ξ]
  have hfn : (hermiteGaussianSchwartz p d : ℝ → ℂ) =
      ((Real.sqrt (d.factorial : ℝ) : ℂ))⁻¹ • fun x : ℝ ↦
        (Polynomial.aeval (Real.sqrt (2 * Real.pi * p) * x) (Polynomial.hermite d) : ℂ) *
          Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := by
    funext x
    rw [hermiteGaussianSchwartz_apply p d x, Pi.smul_apply, smul_eq_mul,
      normHermite_def, Complex.ofReal_div]
    ring
  rw [hfn, Real.fourier_const_smul, Pi.smul_apply, smul_eq_mul, fourier_hermiteScaled hp d ξ,
    normHermite_def, Complex.ofReal_div]
  ring

end HermiteGaussianFourier

/-! ### Section 3: Gaussian Complex Hypercontractivity via Rademacher CLT -/

section GaussianHypercontractivity

open BooleanFunction

private lemma cubeLpNorm_pow_rademacherSum_div_sqrt_le {n : ℕ} (hn : 1 ≤ n) (k : ℕ)
    {r : ℝ} (hr : 0 < r) :
    cubeLpNorm r (fun x : (Fin n → Bool) ↦ (rademacherSum n x / Real.sqrt n) ^ k) ≤
      Real.sqrt (max 2 ((k : ℝ) * r) - 1) ^ k := by
  cases k with
  | zero => simp [cubeLpNorm_const hr]
  | succ k =>
    have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hpow_eq : cubeLpNorm r (fun x : (Fin n → Bool) ↦
          (rademacherSum n x / Real.sqrt n) ^ (k + 1)) =
        cubeLpNorm (((k + 1 : ℕ) : ℝ) * r)
          (fun x : (Fin n → Bool) ↦ rademacherSum n x / Real.sqrt n) ^ (k + 1) := by
      rw [cubeLpNorm_def, cubeLpNorm_def,
        show (fun x : (Fin n → Bool) ↦ |(rademacherSum n x / Real.sqrt n) ^ (k + 1)| ^ r) =
          fun x ↦ |rademacherSum n x / Real.sqrt n| ^ (((k + 1 : ℕ) : ℝ) * r) from
            funext fun x ↦ by
              rw [abs_pow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)],
        ← Real.rpow_natCast,
        ← Real.rpow_mul (cubeExpect_nonneg fun x ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1
      field_simp [hk_pos.ne', hr.ne']
    rw [hpow_eq]
    exact pow_le_pow_left₀ (cubeLpNorm_nonneg _ _)
      ((cubeLpNorm_mono (mul_pos hk_pos hr) (le_max_right 2 _) _).trans
        (cubeLpNorm_rademacherSum_div_sqrt_le hn (le_max_left 2 _))) (k + 1)

private lemma tendsto_cubeLpNorm_chaos_sub_normHermite (d : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    Tendsto (fun n : ℕ ↦ cubeLpNorm r (fun x : (Fin n → Bool) ↦
        elemSymmWalshChaosReal n d x - normHermite d (rademacherSum n x / Real.sqrt n)))
      atTop (𝓝 0) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let δ : ℕ → ℕ → ℝ := fun n k ↦
    (Real.sqrt ((n : ℝ) ^ d / ((d.factorial : ℝ) * (n.choose d : ℝ))) *
      (elemSymmPoly n d).coeff k - (TauCeti.hermiteℝ d).coeff k) / Real.sqrt (d.factorial : ℝ)
  have hδ : ∀ k, Tendsto (fun n ↦ |δ n k|) atTop (𝓝 0) := fun k ↦ by
    have hc := (Real.continuous_sqrt.tendsto 1).comp (tendsto_pow_div_factorial_mul_choose d)
    simpa only [δ, Function.comp_def, Real.sqrt_one, one_mul, sub_self, zero_div, abs_zero] using
      (((hc.mul (tendsto_coeff_elemSymmPoly d k)).sub
        (tendsto_const_nhds (x := (TauCeti.hermiteℝ d).coeff k))).div_const _).abs
  have hupper : Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.range (d + 1),
      |δ n k| * Real.sqrt (max 2 ((k : ℝ) * r) - 1) ^ k) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.range (d + 1)) fun k _ ↦
      (by simpa using (hδ k).mul_const (Real.sqrt (max 2 ((k : ℝ) * r) - 1) ^ k) :
        Tendsto (fun n : ℕ ↦ |δ n k| * Real.sqrt (max 2 ((k : ℝ) * r) - 1) ^ k) atTop (𝓝 0))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ cubeLpNorm_nonneg _ _) ?_ hupper
  filter_upwards [eventually_ge_atTop (max d 1)] with n hn
  rw [show (fun x : (Fin n → Bool) ↦
      elemSymmWalshChaosReal n d x - normHermite d (rademacherSum n x / Real.sqrt n)) =
      fun x ↦ ∑ k ∈ Finset.range (d + 1), δ n k * (rademacherSum n x / Real.sqrt n) ^ k from
    funext fun x ↦ elemSymmWalshChaosReal_sub_normHermite_eq_sum (le_of_max_le_right hn)
      (le_of_max_le_left hn) x]
  have hsum_le : ∀ (t : Finset ℕ) (f : ℕ → (Fin n → Bool) → ℝ),
      cubeLpNorm r (fun x ↦ ∑ k ∈ t, f k x) ≤ ∑ k ∈ t, cubeLpNorm r (f k) := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact (cubeLpNorm_zero hr_pos).le
    | @insert a t ha ih =>
      intro f
      rw [show (fun x ↦ ∑ k ∈ insert a t, f k x) = f a + fun x ↦ ∑ k ∈ t, f k x from
        funext fun x ↦ Finset.sum_insert ha, Finset.sum_insert ha]
      exact (cubeLpNorm_add_le hr (f a) _).trans (add_le_add le_rfl (ih f))
  refine (hsum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [cubeLpNorm_smul hr_pos]
  exact mul_le_mul_of_nonneg_left
    (cubeLpNorm_pow_rademacherSum_div_sqrt_le (le_of_max_le_right hn) k hr_pos) (abs_nonneg _)

private lemma exists_bound_cubeExpect_norm_sum_normHermite_rpow (s : Finset ℕ) (a : ℕ → ℂ)
    {q : ℝ} (hq : 1 ≤ q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 1 ≤ n →
      cubeExpect (fun x : (Fin n → Bool) ↦
        ‖∑ d ∈ s, a d * (normHermite d (rademacherSum n x / Real.sqrt n) : ℂ)‖ ^ q) ≤ B := by
  have hq_pos : 0 < q := zero_lt_one.trans_le hq
  let M : ℕ → ℝ := fun d ↦
    (Real.sqrt (d.factorial : ℝ))⁻¹ * ∑ k ∈ Finset.range (d + 1),
      |(TauCeti.hermiteℝ d).coeff k| * Real.sqrt (max 2 ((k : ℝ) * q) - 1) ^ k
  have hM_nn : ∀ d, 0 ≤ M d := fun d ↦
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity)
  let B₀ : ℝ := ∑ d ∈ s, ‖a d‖ * M d
  have hB₀_nn : 0 ≤ B₀ := Finset.sum_nonneg fun d _ ↦ mul_nonneg (norm_nonneg _) (hM_nn d)
  refine ⟨B₀ ^ q, Real.rpow_nonneg hB₀_nn q, fun n hn ↦ ?_⟩
  have hterm : ∀ d : ℕ,
      cubeLpNorm q (fun x : (Fin n → Bool) ↦
        normHermite d (rademacherSum n x / Real.sqrt n)) ≤ M d := fun d ↦ by
    have hdeg := Polynomial.natDegree_le_iff_degree_le.mpr (TauCeti.degree_hermiteℝ d).le
    rw [show (fun x : (Fin n → Bool) ↦ normHermite d (rademacherSum n x / Real.sqrt n)) =
        fun x ↦ (Real.sqrt (d.factorial : ℝ))⁻¹ * ∑ k ∈ Finset.range (d + 1),
          (TauCeti.hermiteℝ d).coeff k * (rademacherSum n x / Real.sqrt n) ^ k from
        funext fun x ↦ by
          rw [normHermite_eq_eval_hermiteℝ,
            Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg), div_eq_inv_mul],
      cubeLpNorm_smul hq_pos, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hsum_le : ∀ (t : Finset ℕ) (f : ℕ → (Fin n → Bool) → ℝ),
        cubeLpNorm q (fun x ↦ ∑ k ∈ t, f k x) ≤ ∑ k ∈ t, cubeLpNorm q (f k) := by
      intro t
      induction t using Finset.induction_on with
      | empty =>
        intro _
        simp only [Finset.sum_empty]
        exact (cubeLpNorm_zero hq_pos).le
      | @insert i t hi ih =>
        intro f
        rw [show (fun x ↦ ∑ k ∈ insert i t, f k x) = f i + fun x ↦ ∑ k ∈ t, f k x from
          funext fun x ↦ Finset.sum_insert hi, Finset.sum_insert hi]
        exact (cubeLpNorm_add_le hq (f i) _).trans (add_le_add le_rfl (ih f))
    refine (hsum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
    rw [cubeLpNorm_smul hq_pos]
    exact mul_le_mul_of_nonneg_left (cubeLpNorm_pow_rademacherSum_div_sqrt_le hn k hq_pos)
      (abs_nonneg _)
  have hnorm_q : cubeLpNormC q (fun x : (Fin n → Bool) ↦
      ∑ d ∈ s, a d * (normHermite d (rademacherSum n x / Real.sqrt n) : ℂ)) ≤ B₀ := by
    refine (cubeLpNormC_sum_le hq s _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    rw [cubeLpNormC_smul hq_pos, cubeLpNormC_ofReal_eq_cubeLpNorm]
    exact mul_le_mul_of_nonneg_left (hterm d) (norm_nonneg _)
  rw [← cubeLpNormC_rpow hq_pos]
  exact Real.rpow_le_rpow (cubeLpNormC_nonneg _ _) hnorm_q hq_pos.le

private lemma tendsto_cubeLpNormC_sum_elemSymmWalshChaos {r : ℝ} (hr : 1 ≤ r)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    Tendsto (fun n : ℕ ↦
      cubeLpNormC r (fun x : (Fin n → Bool) ↦ ∑ d ∈ s, a d * elemSymmWalshChaos n d x))
      atTop (𝓝 ((∫ y : ℝ, ‖∑ d ∈ s, a d * (normHermite d y : ℂ)‖ ^ r
        ∂gaussianReal 0 1) ^ (1 / r))) := by
  have hr_pos : 0 < r := zero_lt_one.trans_le hr
  let P : ℝ → ℂ := fun y ↦ ∑ d ∈ s, a d * (normHermite d y : ℂ)
  let F : (n : ℕ) → (Fin n → Bool) → ℂ := fun n x ↦ ∑ d ∈ s, a d * elemSymmWalshChaos n d x
  let G : (n : ℕ) → (Fin n → Bool) → ℂ := fun n x ↦ P (rademacherSum n x / Real.sqrt n)
  have hP_cont : Continuous P := continuous_finsetSum s fun d _ ↦
    continuous_const.mul (Complex.continuous_ofReal.comp (continuous_normHermite d))
  have hP_mem : ∀ {q : ℝ}, 1 ≤ q → MemLp P (ENNReal.ofReal q) (gaussianReal 0 1) := by
    intro q hq
    rw [show P = ∑ d ∈ s, fun y : ℝ ↦ a d * (normHermite d y : ℂ) from
      funext fun y ↦ by simp [P]]
    refine memLp_finsetSum' s fun d _ ↦ ?_
    have hmd : MemLp (fun y : ℝ ↦ (normHermite d y : ℂ)) (ENNReal.ofReal q) (gaussianReal 0 1) :=
      Complex.ofRealCLM.comp_memLp' (memLp_normHermite_gaussianReal d ENNReal.ofReal_ne_top)
    exact hmd.const_smul (a d)
  have hg_int : Integrable (fun y : ℝ ↦ ‖P y‖ ^ r) (gaussianReal 0 1) := by
    have hr0 : ENNReal.ofReal r ≠ 0 := by simp [hr_pos]
    have hmem := (integrable_norm_rpow_iff (hP_mem hr).aestronglyMeasurable hr0
      ENNReal.ofReal_ne_top).mpr (hP_mem hr)
    simpa only [ENNReal.toReal_ofReal hr_pos.le] using hmem
  have hg2_int : Integrable (fun y : ℝ ↦ (‖P y‖ ^ r) ^ 2) (gaussianReal 0 1) := by
    have hr2 : 1 ≤ 2 * r := by linarith
    have hr20 : ENNReal.ofReal (2 * r) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
    have hmem := (integrable_norm_rpow_iff (hP_mem hr2).aestronglyMeasurable hr20
      ENNReal.ofReal_ne_top).mpr (hP_mem hr2)
    refine hmem.congr (ae_of_all _ fun y ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (by linarith), ← Real.rpow_two,
      ← Real.rpow_mul (norm_nonneg _), mul_comm r 2]
  obtain ⟨B, hB_nn, hB⟩ := exists_bound_cubeExpect_norm_sum_normHermite_rpow s a
    (q := 2 * r) (by linarith)
  have h_sub_min : ∀ {u M : ℝ}, 0 ≤ u → 0 < M → 0 ≤ u - min u M ∧ u - min u M ≤ u ^ 2 / M :=
    fun {u M} hu hM ↦ by
      refine ⟨sub_nonneg.mpr (min_le_left u M), ?_⟩
      rcases le_or_gt u M with h | h
      · rw [min_eq_left h, sub_self]
        positivity
      · rw [min_eq_right h.le, le_div_iff₀ hM]
        nlinarith
  have hmom : Tendsto (fun n : ℕ ↦ cubeExpect (fun x : (Fin n → Bool) ↦ ‖G n x‖ ^ r))
      atTop (𝓝 (∫ y : ℝ, ‖P y‖ ^ r ∂gaussianReal 0 1)) := by
    let g : ℝ → ℝ := fun y ↦ ‖P y‖ ^ r
    let g2 : ℝ → ℝ := fun y ↦ g y ^ 2
    have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ Real.rpow_nonneg (norm_nonneg _) r
    have hg2_eq : ∀ y, g y ^ 2 = ‖P y‖ ^ (2 * r) := fun y ↦ by
      dsimp [g]
      rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg _), mul_comm]
    let Q : ℝ := ∫ y : ℝ, g y ^ 2 ∂gaussianReal 0 1
    rw [Metric.tendsto_atTop]
    intro ε hε
    let M : ℝ := 2 * (B + Q + 1) / ε
    have hQ_nn : 0 ≤ Q := integral_nonneg fun _ ↦ sq_nonneg _
    have hM : 0 < M := div_pos (by linarith) hε
    have htail : (B + Q) / M < ε / 2 := by
      rw [div_lt_iff₀ hM]
      dsimp [M]
      linarith [show ε / 2 * (2 * (B + Q + 1) / ε) = B + Q + 1 by field_simp [hε.ne']]
    let gM : ℝ → ℝ := fun y ↦ min (g y) M
    have hgM_cont : Continuous gM :=
      ((hP_cont.norm).rpow_const fun _ ↦ Or.inr hr_pos.le).min continuous_const
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp
      (tendsto_cubeExpect_comp_rademacherSum_div_sqrt hgM_cont
        ⟨M, fun y ↦ by rw [abs_of_nonneg (le_min (hg_nn y) hM.le)]; exact min_le_right _ _⟩)
      (ε / 2) (half_pos hε)
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    let S : (Fin n → Bool) → ℝ := fun x ↦ rademacherSum n x / Real.sqrt n
    have hdistM : |cubeExpect (fun x ↦ gM (S x)) - ∫ y, gM y ∂gaussianReal 0 1| < ε / 2 := by
      simpa [Real.dist_eq, S] using hN₀ n (le_of_max_le_left hn)
    have hdisc : |cubeExpect (fun x ↦ g (S x)) - cubeExpect (fun x ↦ gM (S x))| ≤ B / M := by
      rw [← cubeExpect_sub, abs_of_nonneg
        (cubeExpect_nonneg fun _ ↦ (h_sub_min (hg_nn _) hM).1)]
      refine (cubeExpect_mono fun _ ↦ (h_sub_min (hg_nn _) hM).2).trans ?_
      simp_rw [hg2_eq, div_eq_inv_mul]
      rw [cubeExpect_smul]
      exact (mul_le_mul_of_nonneg_left (hB n (le_of_max_le_right hn)) (by positivity)).trans_eq
        (by ring)
    have hgM_int : Integrable gM (gaussianReal 0 1) :=
      hg_int.mono' hgM_cont.aestronglyMeasurable (ae_of_all _ fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hg_nn y) hM.le)]; exact min_le_left _ _)
    have hcont : |∫ y, g y ∂gaussianReal 0 1 - ∫ y, gM y ∂gaussianReal 0 1| ≤ Q / M := by
      rw [← integral_sub hg_int hgM_int,
        abs_of_nonneg (integral_nonneg fun y ↦ (h_sub_min (hg_nn y) hM).1)]
      exact (integral_mono (hg_int.sub hgM_int) (hg2_int.div_const M)
        fun y ↦ (h_sub_min (hg_nn y) hM).2).trans_eq (integral_div M _)
    rw [Real.dist_eq]
    have h1 := abs_sub_le (cubeExpect fun x ↦ g (S x)) (cubeExpect fun x ↦ gM (S x))
      (∫ y, g y ∂gaussianReal 0 1)
    have h2 := abs_sub_le (cubeExpect fun x ↦ gM (S x)) (∫ y, gM y ∂gaussianReal 0 1)
      (∫ y, g y ∂gaussianReal 0 1)
    rw [abs_sub_comm (∫ y, gM y ∂gaussianReal 0 1)] at h2
    change |cubeExpect (fun x ↦ g (S x)) - ∫ y, g y ∂gaussianReal 0 1| < ε
    linarith [show B / M + Q / M = (B + Q) / M by ring]
  have hcont_inv : Continuous fun t : ℝ ↦ t ^ (1 / r) :=
    continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)
  have hG_lim : Tendsto (fun n ↦ cubeLpNormC r (G n)) atTop
      (𝓝 ((∫ y : ℝ, ‖P y‖ ^ r ∂gaussianReal 0 1) ^ (1 / r))) := by
    simpa only [Function.comp_def, cubeLpNormC_def] using (hcont_inv.tendsto _).comp hmom
  have hFG_diff : Tendsto (fun n : ℕ ↦ cubeLpNormC r (fun x ↦ F n x - G n x)) atTop (𝓝 0) := by
    have hsum_lim : Tendsto (fun n : ℕ ↦ ∑ d ∈ s, ‖a d‖ * cubeLpNorm r (fun x : (Fin n → Bool) ↦
        elemSymmWalshChaosReal n d x - normHermite d (rademacherSum n x / Real.sqrt n)))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum s fun d _ ↦ (by
        simpa using (tendsto_cubeLpNorm_chaos_sub_normHermite d hr).const_mul ‖a d‖ :
        Tendsto (fun n : ℕ ↦ ‖a d‖ * cubeLpNorm r (fun x : (Fin n → Bool) ↦
          elemSymmWalshChaosReal n d x - normHermite d (rademacherSum n x / Real.sqrt n)))
          atTop (𝓝 0))
    refine squeeze_zero (fun _ ↦ cubeLpNormC_nonneg _ _) (fun n ↦ ?_) hsum_lim
    have hrew : (fun x : (Fin n → Bool) ↦ F n x - G n x) =
        fun x ↦ ∑ d ∈ s, a d *
          ((elemSymmWalshChaosReal n d x - normHermite d (rademacherSum n x / Real.sqrt n) : ℝ) :
            ℂ) := by
      funext x
      simp only [F, G, P, ← Finset.sum_sub_distrib, Complex.ofReal_sub, elemSymmWalshChaos_def]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    rw [hrew]
    refine (cubeLpNormC_sum_le hr s _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
    rw [cubeLpNormC_smul hr_pos, cubeLpNormC_ofReal_eq_cubeLpNorm]
  have hzero : Tendsto (fun n ↦ cubeLpNormC r (F n) - cubeLpNormC r (G n)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) hFG_diff)
    have h1 := cubeLpNormC_add_le hr (G n) (fun x ↦ F n x - G n x)
    have h2 := cubeLpNormC_add_le hr (F n) (fun x ↦ -(F n x - G n x))
    rw [show (G n + fun x ↦ F n x - G n x) = F n from funext fun _ ↦ by simp] at h1
    rw [show (F n + fun x ↦ -(F n x - G n x)) = G n from funext fun _ ↦ by simp,
      cubeLpNormC_neg] at h2
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith, by linarith⟩
  simpa [F] using hzero.add hG_lim

private lemma gaussian_hypercontractivity_poly {p : ℝ} (hp1 : 1 < p) (hp2 : p < 2)
    (s : Finset ℕ) (a : ℕ → ℂ) :
    (∫ y : ℝ, ‖∑ d ∈ s, a d * ((-Complex.I) ^ d * (Real.sqrt (p - 1) : ℂ) ^ d) *
        (normHermite d y : ℂ)‖ ^ (p / (p - 1)) ∂gaussianReal 0 1) ^ (1 / (p / (p - 1))) ≤
      (∫ y : ℝ, ‖∑ d ∈ s, a d * (normHermite d y : ℂ)‖ ^ p ∂gaussianReal 0 1) ^ (1 / p) := by
  have hp_sub : 0 < p - 1 := sub_pos.mpr hp1
  let q : ℝ := p / (p - 1)
  have hq2 : 2 ≤ q := (le_div_iff₀ hp_sub).mpr (by linarith)
  have hq1 : 1 ≤ q := by linarith
  let t : ℝ := -Real.sqrt (p - 1)
  have ht : |t| ≤ min (Real.sqrt (p - 1)) (1 / Real.sqrt (q - 1)) := by
    have hq_sub : q - 1 = 1 / (p - 1) := by dsimp [q]; field_simp [hp_sub.ne']; ring
    rw [hq_sub, Real.sqrt_div zero_le_one, Real.sqrt_one, one_div_one_div, min_self]
    simp [t, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hlim_q : Tendsto (fun n : ℕ ↦ cubeLpNormC q (fun x : (Fin n → Bool) ↦
      ∑ d ∈ s, (a d * ((-Complex.I) ^ d * (Real.sqrt (p - 1) : ℂ) ^ d)) *
        elemSymmWalshChaos n d x))
      atTop (𝓝 ((∫ y : ℝ, ‖∑ d ∈ s, a d * ((-Complex.I) ^ d * (Real.sqrt (p - 1) : ℂ) ^ d) *
        (normHermite d y : ℂ)‖ ^ q ∂gaussianReal 0 1) ^ (1 / q))) :=
    tendsto_cubeLpNormC_sum_elemSymmWalshChaos hq1 s _
  have hlim_p := tendsto_cubeLpNormC_sum_elemSymmWalshChaos hp1.le s a
  refine le_of_tendsto_of_tendsto hlim_q hlim_p (Eventually.of_forall fun n ↦ ?_)
  let Fn : (Fin n → Bool) → ℂ := fun x ↦ ∑ d ∈ s, a d * elemSymmWalshChaos n d x
  have hnoise : complexNoiseOp (Complex.I * (t : ℂ)) Fn =
      fun x ↦ ∑ d ∈ s, (a d * ((-Complex.I) ^ d * (Real.sqrt (p - 1) : ℂ) ^ d)) *
        elemSymmWalshChaos n d x := by
    rw [complexNoiseOp_sum]
    funext x
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [complexNoiseOp_smul, (isWalshHomogeneous_elemSymmWalshChaos n d).complexNoiseOp_eq]
    simp only [Pi.smul_apply, smul_eq_mul, t, Complex.ofReal_neg, mul_neg]
    ring
  simpa only [← hnoise] using cubeLpNormC_complexNoiseOp_I_mul_le hp1.le hp2.le hq2 ht Fn

end GaussianHypercontractivity

/-! ### Section 4: `L^r(ℝ)` to `L^r(gaussianReal 0 1)` Scaling & Density -/

section ScalingAndDensity

private lemma eLpNorm_hermiteCombination {b : ℝ} (hb : 1 ≤ b) (s : Finset ℕ) (c : ℕ → ℂ) :
    eLpNorm (fun x : ℝ ↦
      (∑ d ∈ s, c d * (normHermite d (Real.sqrt (2 * Real.pi * b) * x) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) (ENNReal.ofReal b) volume =
      ENNReal.ofReal (b ^ (-(1 / (2 * b))) *
        (∫ y : ℝ, ‖∑ d ∈ s, c d * (normHermite d y : ℂ)‖ ^ b ∂gaussianReal 0 1) ^ (1 / b)) := by
  have hb_pos : 0 < b := zero_lt_one.trans_le hb
  have hP_cont : Continuous fun y : ℝ ↦ ∑ d ∈ s, c d * (normHermite d y : ℂ) :=
    continuous_finsetSum s fun d _ ↦
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_normHermite d))
  let P : ℝ → ℂ := fun y ↦ ∑ d ∈ s, c d * (normHermite d y : ℂ)
  let f : ℝ → ℂ := fun x ↦ P (Real.sqrt (2 * Real.pi * b) * x) *
    Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)
  have hf_schwartz : f = ⇑(∑ d ∈ s, c d • hermiteGaussianSchwartz b d) := by
    funext x
    simp only [sum_apply, smul_apply, smul_eq_mul,
      hermiteGaussianSchwartz_apply, Finset.sum_mul, f, P]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hb_ne0 : ENNReal.ofReal b ≠ 0 := by simp [hb_pos]
  have hf_mem : MemLp f (ENNReal.ofReal b) volume := by
    rw [hf_schwartz]
    exact SchwartzMap.memLp _ _ hb_ne0 volume
  have hf_int : Integrable (fun x : ℝ ↦ ‖f x‖ ^ b) volume := by
    have h :=
      (integrable_norm_rpow_iff hf_mem.aestronglyMeasurable hb_ne0 ENNReal.ofReal_ne_top).mpr hf_mem
    simpa only [ENNReal.toReal_ofReal hb_pos.le] using h
  have hf_norm_eq : ∀ x : ℝ,
      ‖f x‖ ^ b = ‖P (Real.sqrt (2 * Real.pi * b) * x)‖ ^ b *
        Real.exp (-b * Real.pi * x ^ 2) := fun x ↦ by
    have hexp_norm :
        ‖Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)‖ = Real.exp (-Real.pi * x ^ 2) := by
      rw [show -(Real.pi : ℂ) * (x : ℂ) ^ 2 = ((-Real.pi * x ^ 2 : ℝ) : ℂ) by push_cast; ring,
        Complex.norm_exp, Complex.ofReal_re]
    rw [show f x = P (Real.sqrt (2 * Real.pi * b) * x) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) from rfl, norm_mul, hexp_norm,
      Real.mul_rpow (norm_nonneg _) (Real.exp_pos _).le, ← Real.exp_mul]
    congr 2
    ring
  let scale : ℝ := Real.sqrt (2 * Real.pi * b)
  have hscale_pos : 0 < scale := Real.sqrt_pos.mpr (by positivity)
  have hscale_sq : scale ^ 2 = 2 * Real.pi * b := Real.sq_sqrt (by positivity)
  have hg_comp : (fun x : ℝ ↦ ‖f x‖ ^ b) =
      fun x : ℝ ↦ ‖P (scale * x)‖ ^ b * Real.exp (-(scale * x) ^ 2 / 2) := by
    funext x
    rw [hf_norm_eq]
    congr 2
    rw [mul_pow, hscale_sq]
    field_simp [Real.pi_ne_zero]
  have hint_scale :
      ∫ x : ℝ, ‖f x‖ ^ b =
        b ^ (-(1 / 2 : ℝ)) * ∫ y : ℝ, ‖P y‖ ^ b ∂gaussianReal 0 1 := by
    rw [hg_comp, Measure.integral_comp_mul_left
      (fun u : ℝ ↦ ‖P u‖ ^ b * Real.exp (-u ^ 2 / 2)) scale]
    rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
    simp_rw [toReal_gaussianPDF, gaussianPDFReal_def, NNReal.coe_one, mul_one, sub_zero,
      smul_eq_mul]
    have hrew : (fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-u ^ 2 / 2) * ‖P u‖ ^ b) =
        fun u : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (‖P u‖ ^ b * Real.exp (-u ^ 2 / 2)) := by
      funext u
      ring
    have hscale_inv : scale⁻¹ = b ^ (-(1 / 2 : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹ := by
      rw [show scale = Real.sqrt b * Real.sqrt (2 * Real.pi) by
            dsimp [scale]
            rw [← Real.sqrt_mul (by positivity)]
            congr 1; ring,
          mul_inv, Real.sqrt_eq_rpow b, ← Real.rpow_neg hb_pos.le]
    rw [hrew, integral_const_mul, abs_of_pos (inv_pos.mpr hscale_pos), ← mul_assoc, hscale_inv]
  have hrpow_norm :
      (eLpNorm f (ENNReal.ofReal b) volume).toReal =
        b ^ (-(1 / (2 * b))) * (∫ y : ℝ, ‖P y‖ ^ b ∂gaussianReal 0 1) ^ (1 / b) := by
    rw [toReal_eLpNorm,
      lpNorm_eq_integral_norm_rpow_toReal hb_ne0 ENNReal.ofReal_ne_top hf_mem.aestronglyMeasurable,
      ENNReal.toReal_ofReal hb_pos.le, hint_scale,
      Real.mul_rpow (Real.rpow_nonneg hb_pos.le _)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _),
      ← Real.rpow_mul hb_pos.le]
    simp only [one_div]
    congr 2
    ring
  rw [← ENNReal.ofReal_toReal hf_mem.eLpNorm_ne_top, hrpow_norm]

private lemma hermiteℝ_eq_map (d : ℕ) :
    TauCeti.hermiteℝ d = (Polynomial.hermite d).map (Int.castRingHom ℝ) :=
  Polynomial.funext fun x ↦ by
    rw [TauCeti.eval_hermiteℝ, ← algebraMap_int_eq, Polynomial.eval_map_algebraMap]

private lemma polynomial_span_hermite_scaled {c : ℝ} (hc : c ≠ 0) (k : ℕ) :
    ∃ (α : ℕ → ℝ), (Polynomial.X : Polynomial ℝ) ^ k =
      ∑ d ∈ Finset.range (k + 1),
        Polynomial.C (α d) * ((TauCeti.hermiteℝ d).comp (Polynomial.C c * Polynomial.X)) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    let P : ℕ → Polynomial ℝ := fun d ↦
      (TauCeti.hermiteℝ d).comp (Polynomial.C c * Polynomial.X)
    have hdeg_P : ∀ d, (P d).natDegree ≤ d := fun d ↦ by
      refine (Polynomial.natDegree_comp_le).trans ?_
      have h1 : (TauCeti.hermiteℝ d).natDegree ≤ d :=
        Polynomial.natDegree_le_iff_degree_le.mpr (TauCeti.degree_hermiteℝ d).le
      have h2 : (Polynomial.C c * Polynomial.X).natDegree ≤ 1 := by
        simpa using (Polynomial.natDegree_C_mul_le c Polynomial.X).trans (by simp)
      nlinarith
    have hcoeff_P : (P k).coeff k = c ^ k := by
      have hk_deg : (TauCeti.hermiteℝ k).natDegree = k :=
        Polynomial.natDegree_eq_of_degree_eq_some (TauCeti.degree_hermiteℝ k)
      have hmonic : (TauCeti.hermiteℝ k).coeff k = 1 := by
        rw [hermiteℝ_eq_map, ← algebraMap_int_eq, Polynomial.coeff_map,
          Polynomial.coeff_hermite_self]
        simp
      have hcX : (Polynomial.C c * Polynomial.X).natDegree = 1 :=
        Polynomial.natDegree_C_mul_X c hc
      have hlead_cX : (Polynomial.C c * Polynomial.X).leadingCoeff = c := by
        rw [Polynomial.leadingCoeff_C_mul_X]
      have hlead_P : (P k).leadingCoeff = (TauCeti.hermiteℝ k).leadingCoeff * c ^ k := by
        dsimp [P]
        rw [Polynomial.leadingCoeff_comp (by rw [hcX]; norm_num), hlead_cX, hk_deg]
      have hdeg_eq : (P k).natDegree = k := by
        dsimp [P]
        rw [Polynomial.natDegree_comp, hk_deg, hcX, mul_one]
      calc (P k).coeff k = (P k).coeff (P k).natDegree := by rw [hdeg_eq]
        _ = (P k).leadingCoeff := rfl
        _ = (TauCeti.hermiteℝ k).coeff (TauCeti.hermiteℝ k).natDegree * c ^ k := hlead_P
        _ = c ^ k := by rw [hk_deg, hmonic, one_mul]
    let R : Polynomial ℝ := Polynomial.X ^ k - Polynomial.C ((c ^ k)⁻¹) * P k
    have hR_deg : R.natDegree < k ∨ R = 0 := by
      by_cases hR0 : R = 0
      · exact Or.inr hR0
      · left
        have hle : R.natDegree ≤ k :=
          (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
            ((Polynomial.natDegree_C_mul_le _ _).trans (hdeg_P k)))
        refine lt_of_le_of_ne hle fun heq ↦ ?_
        have hlc : R.coeff k = 0 := by
          simp only [R, Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C_mul,
            hcoeff_P, inv_mul_cancel₀ (pow_ne_zero k hc), sub_self]
        exact hR0 (Polynomial.leadingCoeff_eq_zero.mp (by rw [Polynomial.leadingCoeff, heq, hlc]))
    have hR_sum : ∃ β : ℕ → ℝ, R = ∑ d ∈ Finset.range k, Polynomial.C (β d) * P d := by
      rcases hR_deg with hlt | hR0
      · have hR_exp : R = ∑ j ∈ Finset.range k, Polynomial.C (R.coeff j) * Polynomial.X ^ j := by
          simpa only [Polynomial.C_mul_X_pow_eq_monomial] using (Polynomial.as_sum_range' R k hlt)
        have hex : ∀ j : ℕ, ∃ α : ℕ → ℝ, j < k →
            Polynomial.X ^ j = ∑ d ∈ Finset.range (j + 1), Polynomial.C (α d) * P d := fun j ↦
          if hj : j < k then let ⟨α, hα⟩ := ih j hj; ⟨α, fun _ ↦ hα⟩
          else ⟨fun _ ↦ 0, fun h ↦ absurd h hj⟩
        choose γ hγ using hex
        refine ⟨fun d ↦ ∑ j ∈ Finset.range k, if d ≤ j then R.coeff j * γ j d else 0, ?_⟩
        calc R = ∑ j ∈ Finset.range k, Polynomial.C (R.coeff j) * Polynomial.X ^ j := hR_exp
          _ = ∑ j ∈ Finset.range k, ∑ d ∈ Finset.range (j + 1),
                Polynomial.C (R.coeff j * γ j d) * P d := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              rw [hγ j (Finset.mem_range.mp hj), Finset.mul_sum]
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [← mul_assoc, ← Polynomial.C_mul]
          _ = ∑ j ∈ Finset.range k, ∑ d ∈ Finset.range k,
                Polynomial.C (if d ≤ j then R.coeff j * γ j d else 0) * P d := by
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              have hj_lt : j < k := Finset.mem_range.mp hj
              rw [← Finset.sum_subset (Finset.range_mono (by omega : j + 1 ≤ k))]
              · refine Finset.sum_congr rfl fun d hd ↦ ?_
                have hd_le : d ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
                simp [hd_le]
              · intro d _ hd_not
                have hd_gt : j < d := by
                  by_contra hle
                  exact hd_not (Finset.mem_range.mpr (by omega))
                simp [not_le.mpr hd_gt]
          _ = ∑ d ∈ Finset.range k, ∑ j ∈ Finset.range k,
                Polynomial.C (if d ≤ j then R.coeff j * γ j d else 0) * P d := by
              rw [Finset.sum_comm]
          _ = _ := by
              refine Finset.sum_congr rfl fun d _ ↦ ?_
              rw [← Finset.sum_mul, ← map_sum]
      · exact ⟨fun _ ↦ 0, by simp [hR0]⟩
    obtain ⟨β, hβ⟩ := hR_sum
    refine ⟨fun d ↦ if d = k then (c ^ k)⁻¹ else β d, ?_⟩
    rw [show (Polynomial.X : Polynomial ℝ) ^ k = R + Polynomial.C ((c ^ k)⁻¹) * P k from by
        dsimp [R]; ring,
      hβ, Finset.sum_range_succ]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      simp [P, (Finset.mem_range.mp hd).ne]
    · simp [P]

private lemma dense_span_hermiteGaussianSchwartz {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp2 : p < 2) :
    Dense (Submodule.span ℂ (Set.range fun d : ℕ ↦
      (hermiteGaussianSchwartz p.toReal d).toLp p volume) :
        Set (Lp ℂ p (volume : Measure ℝ))) := by
  let q_enn : ℝ≥0∞ := p.conjExponent
  have hp_top : p ≠ ∞ := (hp2.trans ENNReal.ofNat_lt_top).ne
  have hp_ne0 : p ≠ 0 := (zero_lt_one.trans hp1).ne'
  have hp_real_1 : 1 < p.toReal := by
    simpa using ENNReal.toReal_strict_mono hp_top hp1
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real_1
  have hp_eq : ENNReal.ofReal p.toReal = p := ENNReal.ofReal_toReal hp_top
  have : Fact (1 ≤ q_enn) := ⟨le_self_add⟩
  have : q_enn.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp.out).symm
  let S : Submodule ℂ (Lp ℂ p (volume : Measure ℝ)) :=
    Submodule.span ℂ (Set.range fun d : ℕ ↦
      (hermiteGaussianSchwartz p.toReal d).toLp p volume)
  rw [Submodule.dense_iff_orthogonalBilin_topDualPairing_flip_eq_bot]
  ext Λ
  simp only [Submodule.mem_bot, Submodule.mem_orthogonalBilin, LinearMap.flip_apply,
    topDualPairing_apply]
  refine ⟨fun hΛ ↦ ?_, fun hΛ _ _ ↦ by simp [hΛ]⟩
  let g : Lp ℂ q_enn (volume : Measure ℝ) :=
    (Lp.dualEquiv ℂ volume q_enn p hp_top).symm Λ
  have hg_pairing : ∀ u : Lp ℂ p (volume : Measure ℝ), ∫ x : ℝ, g x * u x = Λ u :=
    fun u ↦ Lp.integral_dualEquiv_symm_mul hp_top Λ u
  have hg_herm : ∀ d : ℕ, ∫ x : ℝ, (g : ℝ → ℂ) x * hermiteGaussianSchwartz p.toReal d x = 0 := by
    intro d
    have h0 : Λ ((hermiteGaussianSchwartz p.toReal d).toLp p volume) = 0 :=
      hΛ _ (Submodule.subset_span ⟨d, rfl⟩)
    rw [← hg_pairing] at h0
    refine (integral_congr_ae ?_).symm.trans h0
    filter_upwards [SchwartzMap.coeFn_toLp (hermiteGaussianSchwartz p.toReal d) hp_ne0 volume]
      with x hx
    rw [hx]
  have hc_pos : 0 < Real.sqrt (2 * Real.pi * p.toReal) := Real.sqrt_pos.mpr (by positivity)
  have hmom_c : ∀ k : ℕ,
      ∫ x : ℝ, (x : ℂ) ^ k *
        (Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) * (g : ℝ → ℂ) x) = 0 := by
    intro k
    obtain ⟨α, hα⟩ := polynomial_span_hermite_scaled hc_pos.ne' k
    have hfun : (fun x : ℝ ↦ (x : ℂ) ^ k *
        (Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) * (g : ℝ → ℂ) x)) =
        fun x : ℝ ↦ ∑ d ∈ Finset.range (k + 1),
          ((α d * Real.sqrt (d.factorial : ℝ) : ℝ) : ℂ) *
            ((g : ℝ → ℂ) x * hermiteGaussianSchwartz p.toReal d x) := by
      funext x
      have hx := congrArg (Polynomial.eval x) hα
      simp only [Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp, TauCeti.eval_hermiteℝ] at hx
      have hxc := congrArg (fun r : ℝ ↦ (r : ℂ)) hx
      push_cast at hxc
      rw [hxc, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [hermiteGaussianSchwartz_apply, normHermite_def]
      have hfac : (Real.sqrt (d.factorial : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr d.factorial_pos)).ne'
      push_cast
      field_simp [hfac]
    have hint_term : ∀ d ∈ Finset.range (k + 1),
        Integrable (fun x : ℝ ↦ ((α d * Real.sqrt (d.factorial : ℝ) : ℝ) : ℂ) *
          ((g : ℝ → ℂ) x * hermiteGaussianSchwartz p.toReal d x)) volume := by
      intro d _
      have hmem1 : MemLp (g : ℝ → ℂ) q_enn volume := Lp.memLp g
      have hmem2 : MemLp (hermiteGaussianSchwartz p.toReal d : ℝ → ℂ) p volume :=
        (hermiteGaussianSchwartz p.toReal d).memLp p hp_ne0 volume
      have hmul : Integrable (fun x : ℝ ↦ (g : ℝ → ℂ) x * hermiteGaussianSchwartz p.toReal d x)
          volume :=
        memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1 hmem1 hmem2)
      exact hmul.const_mul _
    rw [hfun, integral_finsetSum _ hint_term]
    exact Finset.sum_eq_zero fun d _ ↦ by rw [integral_const_mul, hg_herm d, mul_zero]
  let w : ℝ → ℝ := fun x ↦ Real.exp (1 * |x| - Real.pi * x ^ 2)
  have hw_memLp : MemLp w p volume := by
    have hle : ∀ x : ℝ, ‖w x‖ ^ p.toReal ≤
        Real.exp p.toReal * Real.exp (-(p.toReal * Real.pi / 2) * x ^ 2) := by
      intro x
      have h1 : |x| ≤ 1 + (Real.pi / 2) * x ^ 2 := by
        have hpi2 : 1 ≤ Real.pi / 2 := by linarith [Real.two_le_pi]
        nlinarith [sq_nonneg (|x| - 1), sq_abs x, sq_nonneg x]
      have h2 : 1 * |x| - Real.pi * x ^ 2 ≤ 1 - (Real.pi / 2) * x ^ 2 := by linarith
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_mul, ← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left h2 hp_pos.le
      linarith
    have hdom : Integrable (fun x : ℝ ↦
        Real.exp p.toReal * Real.exp (-(p.toReal * Real.pi / 2) * x ^ 2)) volume :=
      (integrable_exp_neg_mul_sq (by positivity : 0 < p.toReal * Real.pi / 2)).const_mul _
    have hint_rpow : Integrable (fun x : ℝ ↦ ‖w x‖ ^ p.toReal) volume := by
      refine hdom.mono' (by fun_prop) (ae_of_all _ fun x ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact hle x
    exact (integrable_norm_rpow_iff
      (Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable
      hp_ne0 hp_top).mp hint_rpow
  have hcomp_zero : ∀ comp : ℂ →L[ℝ] ℝ,
      (fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2) * comp ((g : ℝ → ℂ) x)) =ᵐ[volume] 0 := by
    intro comp
    have hcomp_mem : MemLp (fun x : ℝ ↦ comp ((g : ℝ → ℂ) x)) q_enn volume :=
      comp.comp_memLp' (Lp.memLp g)
    have hexp_int : Integrable (fun x : ℝ ↦ Real.exp (1 * |x|) *
        (Real.exp (-Real.pi * x ^ 2) * comp ((g : ℝ → ℂ) x))) volume := by
      have hmul : Integrable (fun x : ℝ ↦ w x * comp ((g : ℝ → ℂ) x)) volume :=
        memLp_one_iff_integrable.mp
          ((ContinuousLinearMap.mul ℝ ℝ).memLp_of_bilin 1 hw_memLp hcomp_mem)
      refine hmul.congr (ae_of_all _ fun x ↦ ?_)
      dsimp [w]
      rw [sub_eq_add_neg, Real.exp_add, mul_assoc, neg_mul]
    have hmom_real : ∀ k : ℕ,
        ∫ x : ℝ, x ^ k * (Real.exp (-Real.pi * x ^ 2) * comp ((g : ℝ → ℂ) x)) = 0 := by
      intro k
      have hint_c : Integrable (fun x : ℝ ↦ (x : ℂ) ^ k *
          (Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) * (g : ℝ → ℂ) x)) volume := by
        have hmon : Function.HasTemperateGrowth fun x : ℝ ↦ (x : ℂ) ^ k :=
          (Complex.hasTemperateGrowth_ofReal.comp Function.HasTemperateGrowth.id').pow k
        let φ : 𝓢(ℝ, ℂ) := SchwartzMap.smulLeftCLM ℂ (fun x : ℝ ↦ (x : ℂ) ^ k)
          (SchwartzMap.gaussian (V := ℝ) (b := (Real.pi : ℂ)) (by simpa using Real.pi_pos))
        have hmul := memLp_one_iff_integrable.mp ((ContinuousLinearMap.mul ℂ ℂ).memLp_of_bilin 1
          (φ.memLp p hp_ne0 volume) (Lp.memLp g))
        refine hmul.congr (ae_of_all _ fun x ↦ ?_)
        simp only [φ, ContinuousLinearMap.mul_apply', SchwartzMap.smulLeftCLM_apply_apply hmon,
          SchwartzMap.gaussian_apply, smul_eq_mul, Real.norm_eq_abs]
        rw [show ((|x| : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 from by exact_mod_cast sq_abs x]
        ring
      have hcomp_c := congrArg comp (hmom_c k)
      rw [← comp.integral_comp_comm hint_c, map_zero] at hcomp_c
      refine hcomp_c.symm.trans (integral_congr_ae (ae_of_all _ fun x ↦ ?_)) |>.symm
      dsimp only
      rw [show (x : ℂ) ^ k * (Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) * (g : ℝ → ℂ) x) =
          (x ^ k * Real.exp (-Real.pi * x ^ 2)) • (g : ℝ → ℂ) x by
        rw [Complex.real_smul]
        push_cast
        ring]
      rw [comp.map_smul, smul_eq_mul]
      ring
    exact TauCeti.ae_eq_zero_of_forall_moment_eq_zero _ ⟨1, one_pos, hexp_int⟩ hmom_real
  have hg_zero : g = 0 := by
    ext
    filter_upwards [hcomp_zero Complex.reCLM, hcomp_zero Complex.imCLM,
      Lp.coeFn_zero ℂ q_enn volume] with x hxre hxim hz0
    simp only [Pi.zero_apply, Complex.reCLM_apply, Complex.imCLM_apply] at hxre hxim hz0
    have hre0 : ((g : ℝ → ℂ) x).re = 0 :=
      (mul_eq_zero.mp hxre).resolve_left (Real.exp_pos _).ne'
    have him0 : ((g : ℝ → ℂ) x).im = 0 :=
      (mul_eq_zero.mp hxim).resolve_left (Real.exp_pos _).ne'
    rw [hz0]
    exact Complex.ext hre0 him0
  simpa [g] using (Lp.dualEquiv ℂ volume q_enn p hp_top).symm.injective
    (by simp [g, hg_zero])

end ScalingAndDensity

/-! ### Section 5: Public 1D Babenko–Beckner Sharp Hausdorff–Young Theorems -/

/-- **One-dimensional Babenko–Beckner sharp Hausdorff–Young inequality (operator norm)**:
for every `1 ≤ p ≤ 2`, the `Lᵖ` Fourier transform on `ℝ` satisfies
`‖fourierTransformLp ℝ p hp₂‖ ≤ becknerYoungConst p.toReal`. -/
theorem norm_fourierTransformLp_oneDim_le_becknerYoungConst {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp₂ : p ≤ 2) :
    ‖fourierTransformLp ℝ p hp₂‖ ≤ becknerYoungConst p.toReal := by
  rcases hp.out.eq_or_lt with rfl | hp1
  · simpa [becknerYoungConst_one] using norm_fourierTransformLp_le hp₂
  rcases hp₂.eq_or_lt with rfl | hp2
  · simpa [becknerYoungConst_two] using norm_fourierTransformLp_le le_rfl
  have hp_real_1 : 1 < p.toReal := by
    have : (1 : ℝ≥0∞).toReal < p.toReal :=
      ENNReal.toReal_strict_mono (hp2.trans ENNReal.ofNat_lt_top).ne hp1
    simpa using this
  have hp_real_2 : p.toReal < 2 := by
    have : p.toReal < (2 : ℝ≥0∞).toReal :=
      ENNReal.toReal_strict_mono ENNReal.ofNat_ne_top hp2
    simpa using this
  have hp_eq : ENNReal.ofReal p.toReal = p :=
    ENNReal.ofReal_toReal (hp2.trans ENNReal.ofNat_lt_top).ne
  let q_real : ℝ := p.toReal / (p.toReal - 1)
  have hpq_real : p.toReal.HolderConjugate q_real :=
    (Real.holderConjugate_iff_eq_conjExponent hp_real_1).mpr rfl
  have hq_eq : ENNReal.ofReal q_real = p.conjExponent := by
    have hconj_real : p.toReal.HolderConjugate p.conjExponent.toReal :=
      ENNReal.HolderConjugate.toReal hp_real_1
    rw [Real.holderConjugate_iff_eq_conjExponent hp_real_1] at hconj_real
    have hqt : q_real = p.conjExponent.toReal := hconj_real.symm
    rw [hqt, ENNReal.ofReal_toReal]
    exact (ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p |>.mpr hp1).ne
  have hC_nn : 0 ≤ becknerYoungConst p.toReal := (becknerYoungConst_pos hp_real_1).le
  refine ContinuousLinearMap.opNorm_le_bound _ hC_nn fun u ↦ ?_
  let S : Submodule ℂ (Lp ℂ p (volume : Measure ℝ)) :=
    Submodule.span ℂ (Set.range fun d : ℕ ↦ (hermiteGaussianSchwartz p.toReal d).toLp p volume)
  have hdense : Dense (S : Set (Lp ℂ p (volume : Measure ℝ))) :=
    dense_span_hermiteGaussianSchwartz hp1 hp2
  refine hdense.induction (fun v hv ↦ ?_)
    (isClosed_le (fourierTransformLp ℝ p hp₂).continuous.norm
      (continuous_const.mul continuous_norm)) u
  rcases Finsupp.mem_span_range_iff_exists_finsupp.mp hv with ⟨coeff, hv_eq⟩
  let s : Finset ℕ := coeff.support
  let c : ℕ → ℂ := fun d ↦ coeff d
  let φ : 𝓢(ℝ, ℂ) := ∑ d ∈ s, c d • hermiteGaussianSchwartz p.toReal d
  have hφ_toLp : φ.toLp p volume = v := by
    rw [← hv_eq, Finsupp.sum]
    dsimp only [φ, c, s]
    simp_rw [← SchwartzMap.toLpCLM_apply (𝕜 := ℂ)]
    rw [map_sum]
    simp_rw [map_smul]
  rw [← hφ_toLp, fourierTransformLp_toLp_schwartz hp₂ φ, Lp.norm_def, Lp.norm_def]
  have hφ_lp : eLpNorm (φ.toLp p volume : ℝ → ℂ) p volume = eLpNorm (φ : ℝ → ℂ) p volume :=
    eLpNorm_congr_ae (SchwartzMap.coeFn_toLp φ (zero_lt_one.trans hp1).ne' volume)
  have hFφ_lp : eLpNorm ((𝓕 φ).toLp p.conjExponent volume : ℝ → ℂ) p.conjExponent volume =
      eLpNorm (𝓕 (φ : ℝ → ℂ)) p.conjExponent volume := by
    have hq_ne0 : p.conjExponent ≠ 0 := (zero_lt_one.trans_le le_self_add).ne'
    rw [eLpNorm_congr_ae (SchwartzMap.coeFn_toLp (𝓕 φ) hq_ne0 volume)]
    exact eLpNorm_congr_ae (ae_of_all _ fun ξ ↦ congrFun (SchwartzMap.fourier_coe φ) ξ)
  rw [hφ_lp, hFφ_lp]
  have hφ_coe : (φ : ℝ → ℂ) = fun x : ℝ ↦
      (∑ d ∈ s, c d * (normHermite d (Real.sqrt (2 * Real.pi * p.toReal) * x) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2) := by
    funext x
    simp only [φ, sum_apply, smul_apply, smul_eq_mul,
      hermiteGaussianSchwartz_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hFφ_coe : 𝓕 (φ : ℝ → ℂ) = fun ξ : ℝ ↦
      (∑ d ∈ s, (c d * ((-Complex.I) ^ d * (Real.sqrt (p.toReal - 1) : ℂ) ^ d)) *
        (normHermite d (Real.sqrt (2 * Real.pi * q_real) * ξ) : ℂ)) *
        Complex.exp (-(Real.pi : ℂ) * (ξ : ℂ) ^ 2) := by
    have hF_sch : 𝓕 φ = ∑ d ∈ s, (c d * ((-Complex.I) ^ d * (Real.sqrt (p.toReal - 1) : ℂ) ^ d)) •
        hermiteGaussianSchwartz q_real d := by
      dsimp only [φ]
      rw [← SchwartzMap.fourierTransformCLM_apply ℂ, map_sum]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_smul, SchwartzMap.fourierTransformCLM_apply,
        fourier_hermiteGaussianSchwartz hp_real_1 d, smul_smul]
    rw [← SchwartzMap.fourier_coe, hF_sch]
    funext ξ
    simp only [sum_apply, smul_apply, smul_eq_mul,
      hermiteGaussianSchwartz_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ ↦ by ring
  have hL := eLpNorm_hermiteCombination (b := q_real) (by linarith [hpq_real.symm.lt]) s
    (fun d ↦ c d * ((-Complex.I) ^ d * (Real.sqrt (p.toReal - 1) : ℂ) ^ d))
  have hR := eLpNorm_hermiteCombination (b := p.toReal) hp_real_1.le s c
  rw [hq_eq] at hL
  rw [hp_eq] at hR
  rw [← hFφ_coe] at hL
  rw [← hφ_coe] at hR
  rw [hL, hR]
  have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real_1
  have hq_pos : 0 < q_real := hpq_real.symm.pos
  have hL_nn : 0 ≤ q_real ^ (-(1 / (2 * q_real))) *
      (∫ y : ℝ, ‖∑ d ∈ s, c d * ((-Complex.I) ^ d * (Real.sqrt (p.toReal - 1) : ℂ) ^ d) *
        (normHermite d y : ℂ)‖ ^ q_real ∂gaussianReal 0 1) ^ (1 / q_real) :=
    mul_nonneg (Real.rpow_nonneg hq_pos.le _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
  have hR_nn : 0 ≤ p.toReal ^ (-(1 / (2 * p.toReal))) *
      (∫ y : ℝ, ‖∑ d ∈ s, c d * (normHermite d y : ℂ)‖ ^ p.toReal ∂gaussianReal 0 1) ^
        (1 / p.toReal) :=
    mul_nonneg (Real.rpow_nonneg hp_pos.le _)
      (Real.rpow_nonneg (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _) _)
  rw [ENNReal.toReal_ofReal hL_nn, ENNReal.toReal_ofReal hR_nn]
  have hhyper := gaussian_hypercontractivity_poly hp_real_1 hp_real_2 s c
  have hhyper' :
      (∫ y : ℝ, ‖∑ d ∈ s, c d * ((-Complex.I) ^ d * (Real.sqrt (p.toReal - 1) : ℂ) ^ d) *
          (normHermite d y : ℂ)‖ ^ q_real ∂gaussianReal 0 1) ^ (1 / q_real) ≤
        (∫ y : ℝ, ‖∑ d ∈ s, c d * (normHermite d y : ℂ)‖ ^ p.toReal ∂gaussianReal 0 1) ^
          (1 / p.toReal) := by
    simpa only [q_real] using hhyper
  have hC_eq : q_real ^ (-(1 / (2 * q_real))) =
      becknerYoungConst p.toReal * p.toReal ^ (-(1 / (2 * p.toReal))) := by
    rw [becknerYoungConst_eq_of_holderConjugate hpq_real, Real.sqrt_eq_rpow,
      Real.div_rpow (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hq_pos.le,
      show 1 / p.toReal * (1 / 2 : ℝ) = 1 / (2 * p.toReal) by ring,
      show 1 / q_real * (1 / 2 : ℝ) = 1 / (2 * q_real) by ring,
      Real.rpow_neg hp_pos.le, Real.rpow_neg hq_pos.le]
    field_simp [(Real.rpow_pos_of_pos hp_pos _).ne', (Real.rpow_pos_of_pos hq_pos _).ne']
  calc q_real ^ (-(1 / (2 * q_real))) *
        (∫ y : ℝ, ‖∑ d ∈ s, c d * ((-Complex.I) ^ d * (Real.sqrt (p.toReal - 1) : ℂ) ^ d) *
          (normHermite d y : ℂ)‖ ^ q_real ∂gaussianReal 0 1) ^ (1 / q_real)
      ≤ q_real ^ (-(1 / (2 * q_real))) *
          (∫ y : ℝ, ‖∑ d ∈ s, c d * (normHermite d y : ℂ)‖ ^ p.toReal ∂gaussianReal 0 1) ^
            (1 / p.toReal) :=
          mul_le_mul_of_nonneg_left hhyper' (Real.rpow_nonneg hq_pos.le _)
    _ = becknerYoungConst p.toReal *
          (p.toReal ^ (-(1 / (2 * p.toReal))) *
            (∫ y : ℝ, ‖∑ d ∈ s, c d * (normHermite d y : ℂ)‖ ^ p.toReal ∂gaussianReal 0 1) ^
              (1 / p.toReal)) := by
          rw [hC_eq, mul_assoc]

/-- **One-dimensional Babenko–Beckner sharp Hausdorff–Young inequality (`eLpNorm` on `Lp`)**:
for every `1 ≤ p ≤ 2` and `f : Lp ℂ p volume`,
`eLpNorm (fourierTransformLp ℝ p hp₂ f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume`. -/
theorem eLpNorm_fourierTransformLp_oneDim_le_becknerYoungConst {p : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hp₂ : p ≤ 2) (f : Lp ℂ p (volume : Measure ℝ)) :
    eLpNorm (fourierTransformLp ℝ p hp₂ f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume := by
  have h1 : 1 ≤ p.toReal := by
    simpa using ENNReal.toReal_mono (hp₂.trans_lt ENNReal.ofNat_lt_top).ne hp.out
  have hC_nn : 0 ≤ becknerYoungConst p.toReal := by
    rcases h1.eq_or_lt with h | h
    · rw [← h, becknerYoungConst_one]
      norm_num
    · exact (becknerYoungConst_pos h).le
  have hnorm : ‖fourierTransformLp ℝ p hp₂ f‖ ≤ becknerYoungConst p.toReal * ‖f‖ :=
    (ContinuousLinearMap.le_opNorm _ f).trans
      (mul_le_mul_of_nonneg_right (norm_fourierTransformLp_oneDim_le_becknerYoungConst hp₂)
        (norm_nonneg f))
  rw [Lp.norm_def, Lp.norm_def, ← ENNReal.toReal_ofReal hC_nn,
    ← ENNReal.toReal_mul] at hnorm
  refine (ENNReal.toReal_le_toReal (Lp.eLpNorm_ne_top _) ?_).mp hnorm
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (Lp.eLpNorm_ne_top f)

/-- **One-dimensional Babenko–Beckner sharp Hausdorff–Young inequality (integrable functions)**:
for every `f : ℝ → ℂ` with `Integrable f volume` and every `1 ≤ p ≤ 2`,
`eLpNorm (𝓕 f) p.conjExponent volume ≤`
`ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume`. -/
theorem Integrable.eLpNorm_fourier_oneDim_le_becknerYoungConst {f : ℝ → ℂ} (hf : Integrable f)
    {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 f) p.conjExponent volume ≤
      ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm f p volume := by
  by_cases htop : eLpNorm f p volume = ∞
  · have h1 : 1 ≤ p.toReal := by
      simpa using ENNReal.toReal_mono (hp₂.trans_lt ENNReal.ofNat_lt_top).ne hp₁
    have hC_pos : 0 < becknerYoungConst p.toReal := by
      rcases h1.eq_or_lt with h | h
      · rw [← h, becknerYoungConst_one]
        exact one_pos
      · exact becknerYoungConst_pos h
    rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC_pos).ne']
    exact le_top
  · have hfp : MemLp f p volume :=
      (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hp₁)).mpr (lt_top_iff_ne_top.mpr htop)
    have : Fact (1 ≤ p) := ⟨hp₁⟩
    rw [← eLpNorm_congr_ae (fourierTransformLp_eq_fourier_ae hp₂ hf hfp),
      ← eLpNorm_congr_ae hfp.coeFn_toLp]
    exact eLpNorm_fourierTransformLp_oneDim_le_becknerYoungConst hp₂ (hfp.toLp f)

/-- **Exact Gaussian extremizer for 1D Babenko–Beckner**: for every `1 ≤ p ≤ 2`, the standard
Gaussian `x ↦ Complex.exp (-π x^2)` achieves equality in the 1D Babenko–Beckner inequality. -/
theorem eLpNorm_fourier_gaussian_pi_eq_becknerYoungConst {p : ℝ≥0∞} (hp₁ : 1 ≤ p) (hp₂ : p ≤ 2) :
    eLpNorm (𝓕 fun x : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) p.conjExponent volume =
      ENNReal.ofReal (becknerYoungConst p.toReal) *
        eLpNorm (fun x : ℝ ↦ Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) p volume := by
  let g : ℝ → ℂ := fun x ↦ Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)
  have hFg : 𝓕 g = g := by
    have h := fourier_gaussian_pi (b := (1 : ℂ)) (by simp)
    simpa [g, mul_one, div_one] using h
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  change eLpNorm (𝓕 g) p.conjExponent volume =
    ENNReal.ofReal (becknerYoungConst p.toReal) * eLpNorm g p volume
  rw [hFg]
  rcases hp₁.eq_or_lt with rfl | hp1
  · have hconj1 : (1 : ℝ≥0∞).conjExponent = ∞ :=
      ENNReal.HolderConjugate.conjExponent_eq (h := .one_top)
    rw [hconj1, ENNReal.toReal_one, becknerYoungConst_one, ENNReal.ofReal_one, one_mul]
    have hL1 : eLpNorm g 1 volume = 1 := by
      have hg_int : Integrable g volume := by
        simpa [g] using integrable_cexp_quadratic (b := (Real.pi : ℂ))
          (by simpa using Real.pi_pos) 0 0
      rw [eLpNorm_one_eq_lintegral_eNorm hg_cont.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm hg_int]
      have hnorm : (fun x : ℝ ↦ ‖g x‖) = fun x : ℝ ↦ Real.exp (-Real.pi * x ^ 2) := by
        funext x
        rw [show g x = Complex.exp (((-Real.pi * x ^ 2 : ℝ) : ℂ)) by
          dsimp [g]; push_cast; ring, Complex.norm_exp, Complex.ofReal_re]
      rw [hnorm, integral_gaussian Real.pi, div_self Real.pi_ne_zero, Real.sqrt_one,
        ENNReal.ofReal_one]
    have hLinf : eLpNorm g ∞ volume = 1 := by
      rw [eLpNorm_exponent_top hg_cont.aestronglyMeasurable]
      refine le_antisymm ?_ ?_
      · refine eLpNormEssSup_le_of_ae_eNorm_bound (ae_of_all _ fun x ↦ ?_)
        rw [show g x = Complex.exp (((-Real.pi * x ^ 2 : ℝ) : ℂ)) by
          dsimp [g]; push_cast; ring,
          ← ofReal_norm, ENNReal.ofReal_le_one,
          Complex.norm_exp, Complex.ofReal_re]
        exact Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos, sq_nonneg x])
      · by_contra! hlt
        let c : ℝ≥0∞ := eLpNormEssSup g volume
        have hae : ∀ᵐ x ∂volume, ‖g x‖ₑ ≤ c := ae_le_essSup
        have hc_lt : c < 1 := hlt
        have hopen : IsOpen {x : ℝ | c < ‖g x‖ₑ} :=
          isOpen_lt continuous_const (continuous_eNorm.comp hg_cont)
        have h0_mem : (0 : ℝ) ∈ {x : ℝ | c < ‖g x‖ₑ} := by simpa [g] using hc_lt
        have hpos : 0 < volume {x : ℝ | c < ‖g x‖ₑ} := hopen.measure_pos volume ⟨0, h0_mem⟩
        have hzero : volume {x : ℝ | c < ‖g x‖ₑ} = 0 := by
          simpa only [not_not] using ae_iff.mp (hae.mono fun x hx ↦ not_lt.mpr hx)
        exact hpos.ne' hzero
    rw [hLinf, hL1]
  · have hp_real_1 : 1 < p.toReal := by
      have : (1 : ℝ≥0∞).toReal < p.toReal :=
        ENNReal.toReal_strict_mono (hp₂.trans_lt ENNReal.ofNat_lt_top).ne hp1
      simpa using this
    have hp_eq : ENNReal.ofReal p.toReal = p :=
      ENNReal.ofReal_toReal (hp₂.trans_lt ENNReal.ofNat_lt_top).ne
    have : Fact (1 ≤ p) := ⟨hp₁⟩
    have hconj_real : p.toReal.HolderConjugate p.conjExponent.toReal :=
      ENNReal.HolderConjugate.toReal hp_real_1
    have hq_ne_top : p.conjExponent ≠ ∞ :=
      (ENNReal.HolderConjugate.lt_top_iff_one_lt p.conjExponent p |>.mpr hp1).ne
    have hq_eq : ENNReal.ofReal p.conjExponent.toReal = p.conjExponent :=
      ENNReal.ofReal_toReal hq_ne_top
    have hg_eq : ∀ b : ℝ,
        (fun x : ℝ ↦ (∑ d ∈ ({0} : Finset ℕ), (1 : ℂ) *
            (normHermite d (Real.sqrt (2 * Real.pi * b) * x) : ℂ)) *
          Complex.exp (-(Real.pi : ℂ) * (x : ℂ) ^ 2)) = g := fun b ↦ by
      funext x
      simp [g]
    have hLp := eLpNorm_hermiteCombination (b := p.toReal) hp_real_1.le {0} (fun _ ↦ 1)
    have hLq := eLpNorm_hermiteCombination (b := p.conjExponent.toReal)
      hconj_real.symm.lt.le {0} (fun _ ↦ 1)
    rw [hg_eq p.toReal, hp_eq] at hLp
    rw [hg_eq p.conjExponent.toReal, hq_eq] at hLq
    have hnorm1 : ∀ r : ℝ,
        (∫ y : ℝ, ‖∑ d ∈ ({0} : Finset ℕ), (1 : ℂ) * (normHermite d y : ℂ)‖ ^ r
          ∂gaussianReal 0 1) ^ (1 / r) = 1 := fun r ↦ by
      simp
    rw [hnorm1 p.toReal, mul_one] at hLp
    rw [hnorm1 p.conjExponent.toReal, mul_one] at hLq
    rw [hLp, hLq]
    have hp_pos : 0 < p.toReal := zero_lt_one.trans hp_real_1
    have hq_pos : 0 < p.conjExponent.toReal := hconj_real.symm.pos
    have hC_nn : 0 ≤ becknerYoungConst p.toReal := (becknerYoungConst_pos hp_real_1).le
    rw [← ENNReal.ofReal_mul hC_nn]
    congr 1
    rw [becknerYoungConst_eq_of_holderConjugate hconj_real, Real.sqrt_eq_rpow,
      Real.div_rpow (Real.rpow_nonneg hp_pos.le _) (Real.rpow_nonneg hq_pos.le _),
      ← Real.rpow_mul hp_pos.le, ← Real.rpow_mul hq_pos.le,
      show 1 / p.toReal * (1 / 2 : ℝ) = 1 / (2 * p.toReal) by ring,
      show 1 / p.conjExponent.toReal * (1 / 2 : ℝ) = 1 / (2 * p.conjExponent.toReal) by ring,
      Real.rpow_neg hp_pos.le, Real.rpow_neg hq_pos.le]
    field_simp [(Real.rpow_pos_of_pos hp_pos _).ne', (Real.rpow_pos_of_pos hq_pos _).ne']

end MeasureTheory
