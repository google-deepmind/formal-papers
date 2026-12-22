module

public import PaperLib.Analysis.OrthogonalPolynomials.GenLaguerre
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import PaperLib.Analysis.SpecialFunctions.Airy
import Mathlib.Analysis.Analytic.Order

/-!
# Special-Function Specializations and Limits of Kummer's Confluent Hypergeometric Function

This module develops the classical special-function identities and asymptotic limits connecting
Kummer's confluent hypergeometric function `Complex.kummerM` (`₁F₁`) to Bessel functions of the
first kind, the Gauss error function, Euler's Gamma function, and generalized Laguerre polynomials:

1. **Kummer–Bessel identities**: for `a + n ≠ 0` (`n : ℕ`),
   `M(a / 2, a, 2 i w) = exp (i w) Γ((a + 1) / 2) ₀F̃₁(; (a + 1) / 2; -(w / 2)²)` on `ℂ`, together
   with its Bessel-function forms for nonzero complex `w` and positive real parameters.
2. **Error-function representation**:
   `(TauCeti.Real.erf x : ℂ) = 2 x / √π * M(1 / 2, 3 / 2, -x²)` for all `x : ℝ`.
3. **Gamma limit formula**: for `0 < a`, `(z ^ a / a) * M(a, a + 1, -z) → Γ(a)` as `z → +∞`.
4. **Generalized Laguerre polynomial bridge**: terminating finite-sum formula for `M(-n, b, z)`,
   the identification `L_n^{(α)}(z) = (α + 1)_n / n! * M(-n, α + 1, z)`, and explicit degree-`2`
   formulas for `Polynomial.genLaguerre K α 2`.
5. **Elementary witness**: `M(1, 2, z) = (exp z - 1) / z` for `z ≠ 0`.

## Main declarations

* `Complex.kummerM_half_eq_exp_mul_regularizedHGFun`,
  `Complex.kummerM_half_eq_exp_mul_besselJ`,
  `Complex.kummerM_half_mul_I_eq_exp_mul_besselJ`: complex and real Kummer–Bessel identities.
* `Complex.erf_eq_mul_kummerM`: Gauss error function in terms of `Complex.kummerM`.
* `Complex.tendsto_rpow_div_mul_kummerM_atTop`: Euler Gamma limit of `z ^ a / a * M(a, a + 1, -z)`.
* `Polynomial.kummerM_neg_natCast_eq_sum`, `Polynomial.genLaguerre_eval_eq_mul_kummerM`,
  `Polynomial.genLaguerre_two`, `Polynomial.eval_genLaguerre_two`: terminating Kummer series and
  generalized Laguerre polynomial bridge and degree-`2` closed forms.
* `Complex.kummerM_one_two`: elementary exponential witness `M(1, 2, z) = (exp z - 1) / z`.

## References

* O. Mustafa, *PDM Klein-Gordon particles in Gödel-type Som-Raychaudhuri cosmic string spacetime
  background*, arXiv:2204.13298 (2022) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial
open scoped Nat Topology Interval

/-! ### Section 1: Kummer–Bessel identities -/

namespace Complex

private lemma analyticOnNhd_kummerBesselLHS {a : ℂ} (ha : ∀ n : ℕ, a + n ≠ 0) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ exp (-I * w) * kummerM (a / 2) a (2 * I * w)) Set.univ := by
  have h1 : AnalyticOnNhd ℂ (fun w : ℂ ↦ exp (-I * w)) Set.univ :=
    fun w _ ↦ (analyticAt_const.mul analyticAt_id).cexp
  have h2 : AnalyticOnNhd ℂ (fun w : ℂ ↦ kummerM (a / 2) a (2 * I * w)) Set.univ :=
    fun w _ ↦ (analyticOnNhd_kummerM (a / 2) ha (2 * I * w) trivial).comp
      (analyticAt_const.mul analyticAt_id)
  exact h1.mul h2

private lemma analyticOnNhd_kummerBesselRHS (a : ℂ) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦
      Gamma ((a + 1) / 2) * regularizedHGFun 0 {(a + 1) / 2} (-(w / 2) ^ 2)) Set.univ := by
  have hq : AnalyticOnNhd ℂ (fun w : ℂ ↦ -(w / 2) ^ 2) Set.univ :=
    fun w _ ↦ ((analyticAt_id.div analyticAt_const two_ne_zero).pow 2).neg
  exact analyticOnNhd_const.mul
    (fun w _ ↦ (analyticAt_regularizedHGFun_zero _).comp (hq w trivial))

private lemma kummerBessel_ode_aux {a : ℂ} (ha : ∀ n : ℕ, a + n ≠ 0) (w : ℂ) :
    let f : ℂ → ℂ := fun z ↦ exp (-I * z) * kummerM (a / 2) a (2 * I * z)
    w * deriv (deriv f) w + a * deriv f w + w * f w = 0 := by
  intro f
  let M : ℂ → ℂ := kummerM (a / 2) a
  have hMdiff : ∀ z : ℂ, DifferentiableAt ℂ M z :=
    fun z ↦ (analyticOnNhd_kummerM (a / 2) ha z trivial).differentiableAt
  have hM'diff : ∀ z : ℂ, DifferentiableAt ℂ (deriv M) z := fun z ↦ by
    have hfun : deriv M = fun u ↦ (a / 2) / a * kummerM (a / 2 + 1) (a + 1) u :=
      funext (deriv_kummerM (a / 2) ha)
    have ha1 : ∀ n : ℕ, a + 1 + n ≠ 0 := fun n ↦ by
      simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using ha (n + 1)
    rw [hfun]
    exact ((analyticOnNhd_kummerM (a / 2 + 1) ha1 z trivial).differentiableAt).const_mul _
  have hd_f : ∀ z : ℂ, HasDerivAt f
      (exp (-I * z) * (-I * M (2 * I * z) + 2 * I * deriv M (2 * I * z))) z := fun z ↦ by
    have he : HasDerivAt (fun u ↦ exp (-I * u)) (exp (-I * z) * (-I)) z := by
      simpa using ((hasDerivAt_id z).const_mul (-I)).cexp
    have hMc : HasDerivAt (fun u ↦ M (2 * I * u)) (deriv M (2 * I * z) * (2 * I)) z := by
      simpa [Function.comp_def] using
        (hMdiff (2 * I * z)).hasDerivAt.comp z ((hasDerivAt_id z).const_mul (2 * I))
    refine (he.mul hMc).congr_deriv ?_
    ring
  have hf' : deriv f = fun z ↦
      exp (-I * z) * (-I * M (2 * I * z) + 2 * I * deriv M (2 * I * z)) :=
    funext fun z ↦ (hd_f z).deriv
  have hd_f' : HasDerivAt (deriv f)
      (exp (-I * w) * (-M (2 * I * w) + 4 * deriv M (2 * I * w) -
        4 * deriv (deriv M) (2 * I * w))) w := by
    rw [hf']
    have he : HasDerivAt (fun u ↦ exp (-I * u)) (exp (-I * w) * (-I)) w := by
      simpa using ((hasDerivAt_id w).const_mul (-I)).cexp
    have hMc : HasDerivAt (fun u ↦ M (2 * I * u)) (deriv M (2 * I * w) * (2 * I)) w := by
      simpa [Function.comp_def] using
        (hMdiff (2 * I * w)).hasDerivAt.comp w ((hasDerivAt_id w).const_mul (2 * I))
    have hM'c : HasDerivAt (fun u ↦ deriv M (2 * I * u))
        (deriv (deriv M) (2 * I * w) * (2 * I)) w := by
      simpa [Function.comp_def] using
        (hM'diff (2 * I * w)).hasDerivAt.comp w ((hasDerivAt_id w).const_mul (2 * I))
    refine (he.mul ((hMc.const_mul (-I)).add (hM'c.const_mul (2 * I)))).congr_deriv ?_
    dsimp only [Pi.add_apply]
    linear_combination
      (exp (-I * w) * M (2 * I * w) - 4 * exp (-I * w) * deriv M (2 * I * w) +
        4 * exp (-I * w) * deriv (deriv M) (2 * I * w)) * I_sq
  have hode := kummerM_ode (a / 2) ha (2 * I * w)
  rw [hd_f'.deriv, congr_fun hf' w]
  dsimp only [f, M] at hode ⊢
  linear_combination 2 * I * exp (-I * w) * hode +
    (4 * w * exp (-I * w) * deriv M (2 * I * w) -
      4 * w * exp (-I * w) * deriv (deriv M) (2 * I * w)) * I_sq

private lemma kummerBessel_rhs_ode_aux (a w : ℂ) :
    let g : ℂ → ℂ := fun z ↦
      Gamma ((a + 1) / 2) * regularizedHGFun 0 {(a + 1) / 2} (-(z / 2) ^ 2)
    w * deriv (deriv g) w + a * deriv g w + w * g w = 0 := by
  intro g
  set b : ℂ := (a + 1) / 2
  have hd_g : ∀ z : ℂ, HasDerivAt g
      (Gamma b * (-(z / 2) * regularizedHGFun 0 {b + 1} (-(z / 2) ^ 2))) z := fun z ↦ by
    have hq : HasDerivAt (fun u : ℂ ↦ -(u / 2) ^ 2) (-(z / 2)) z :=
      (((hasDerivAt_id' z).div_const 2).pow 2).neg.congr_deriv (by ring)
    have hF := (hasDerivAt_regularizedHGFun_zero_singleton b (-(z / 2) ^ 2)).comp z hq
    refine (hF.const_mul (Gamma b)).congr_deriv ?_
    ring
  have hg' : deriv g = fun z ↦
      Gamma b * (-(z / 2) * regularizedHGFun 0 {b + 1} (-(z / 2) ^ 2)) :=
    funext fun z ↦ (hd_g z).deriv
  have hd_g' : HasDerivAt (deriv g)
      (Gamma b * (-(1 / 2) * regularizedHGFun 0 {b + 1} (-(w / 2) ^ 2) +
        (w / 2) ^ 2 * regularizedHGFun 0 {b + 1 + 1} (-(w / 2) ^ 2))) w := by
    rw [hg']
    have hq : HasDerivAt (fun u : ℂ ↦ -(u / 2) ^ 2) (-(w / 2)) w :=
      (((hasDerivAt_id' w).div_const 2).pow 2).neg.congr_deriv (by ring)
    have hF := (hasDerivAt_regularizedHGFun_zero_singleton (b + 1) (-(w / 2) ^ 2)).comp w hq
    have hlin : HasDerivAt (fun u : ℂ ↦ -(u / 2)) (-(1 / 2)) w :=
      ((hasDerivAt_id' w).div_const 2).neg
    refine ((hlin.mul hF).const_mul (Gamma b)).congr_deriv ?_
    dsimp only [Function.comp_apply]
    ring
  have hcontig := regularizedHGFun_zero_singleton_eq_mul_add_mul b (-(w / 2) ^ 2)
  rw [show b + 2 = b + 1 + 1 by ring] at hcontig
  rw [hd_g'.deriv, congr_fun hg' w]
  have hgw : g w = Gamma b * regularizedHGFun 0 {b} (-(w / 2) ^ 2) := rfl
  have ha_eq : a = 2 * b - 1 := by dsimp [b]; ring
  rw [hgw]
  linear_combination w * Gamma b * hcontig +
    (-(w / 2) * Gamma b * regularizedHGFun 0 {b + 1} (-(w / 2) ^ 2)) * ha_eq

private lemma iteratedDeriv_id_mul_zero {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h Set.univ) (n : ℕ) :
    iteratedDeriv n (fun z : ℂ ↦ z * h z) 0 =
      if n = 0 then 0 else (n : ℂ) * iteratedDeriv (n - 1) h 0 := by
  have hcd : ContDiffAt ℂ n h 0 := (hh 0 trivial).contDiffAt
  have hid : ContDiffAt ℂ n (fun z : ℂ ↦ z) 0 := contDiffAt_id
  rw [iteratedDeriv_fun_mul hid hcd]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [sum_eq_single 1]
    · simp [iteratedDeriv_succ]
    · intro k hk hk1
      have h0 : iteratedDeriv k (fun z : ℂ ↦ z) 0 = 0 := by
        cases k with
        | zero => simp
        | succ j =>
          cases j with
          | zero => exact absurd rfl hk1
          | succ r =>
            rw [iteratedDeriv_succ', iteratedDeriv_succ']
            have hd1 : deriv (fun z : ℂ ↦ z) = fun _ ↦ (1 : ℂ) := deriv_id''
            rw [hd1,
              show deriv (fun _ : ℂ ↦ (1 : ℂ)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _]
            simp
      simp [h0]
    · intro h1; exact absurd (mem_range.mpr (by omega)) h1

private lemma eq_zero_of_bessel_like_ode {h : ℂ → ℂ} (hh : AnalyticOnNhd ℂ h Set.univ)
    {a : ℂ} (ha : ∀ n : ℕ, a + n ≠ 0)
    (hode : ∀ w : ℂ, w * deriv (deriv h) w + a * deriv h w + w * h w = 0)
    (h0 : h 0 = 0) : ∀ w : ℂ, h w = 0 := by
  have hiter : ∀ n : ℕ, iteratedDeriv n h 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simpa using h0
      | succ m =>
        have hfun : (fun z : ℂ ↦ z * deriv (deriv h) z + a * deriv h z + z * h z) = 0 :=
          funext hode
        have hder : iteratedDeriv m
            (fun z : ℂ ↦ z * deriv (deriv h) z + a * deriv h z + z * h z) 0 = 0 := by
          rw [hfun]; simp
        have hcd0 : ContDiffAt ℂ m h 0 := (hh 0 trivial).contDiffAt
        have hcd1 : ContDiffAt ℂ m (deriv h) 0 := (hh.deriv 0 trivial).contDiffAt
        have hcd2 : ContDiffAt ℂ m (deriv (deriv h)) 0 := (hh.deriv.deriv 0 trivial).contDiffAt
        have h1 : ContDiffAt ℂ m (fun z : ℂ ↦ z * deriv (deriv h) z) 0 := contDiffAt_id.mul hcd2
        have h2 : ContDiffAt ℂ m (fun z : ℂ ↦ a * deriv h z) 0 := contDiffAt_const.mul hcd1
        have h3 : ContDiffAt ℂ m (fun z : ℂ ↦ z * h z) 0 := contDiffAt_id.mul hcd0
        rw [iteratedDeriv_fun_add (h1.add h2) h3, iteratedDeriv_fun_add h1 h2,
          iteratedDeriv_id_mul_zero hh.deriv.deriv m,
          iteratedDeriv_id_mul_zero hh m,
          iteratedDeriv_const_mul a hcd1] at hder
        have hterm1 : (if m = 0 then (0 : ℂ)
            else (m : ℂ) * iteratedDeriv (m - 1) (deriv (deriv h)) 0) =
            (m : ℂ) * iteratedDeriv (m + 1) h 0 := by
          cases m with
          | zero => simp
          | succ r =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
        have hterm3 : (if m = 0 then (0 : ℂ) else (m : ℂ) * iteratedDeriv (m - 1) h 0) = 0 := by
          cases m with
          | zero => simp
          | succ r =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [ih r (by omega), mul_zero]
        rw [hterm1, hterm3, add_zero, ← iteratedDeriv_succ'] at hder
        have hfac : (a + m) * iteratedDeriv (m + 1) h 0 = 0 := by linear_combination hder
        exact (mul_eq_zero.mp hfac).resolve_left (ha m)
  have hord : analyticOrderAt h 0 = ⊤ := by
    by_contra hne
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    have hlt := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hh 0 trivial)
      (n := k + 1)).mpr (fun i _ ↦ hiter i)
    rw [← hk] at hlt
    exact absurd (Nat.cast_le.mp hlt) (by omega)
  have hev := (analyticOrderAt_eq_top.mp hord)
  intro w
  exact hh.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hev trivial

/-- **Kummer–Bessel identity (regularized `₀F₁` form)**: for `a : ℂ` with `a + n ≠ 0` for all
`n : ℕ` and every `w : ℂ`,
`kummerM (a / 2) a (2 * I * w) = exp (I * w) * Γ((a + 1) / 2) * ₀F̃₁(; (a + 1) / 2; -(w / 2)²)`. -/
theorem kummerM_half_eq_exp_mul_regularizedHGFun {a : ℂ} (ha : ∀ n : ℕ, a + n ≠ 0) (w : ℂ) :
    kummerM (a / 2) a (2 * I * w) =
      exp (I * w) * Gamma ((a + 1) / 2) *
        regularizedHGFun 0 {(a + 1) / 2} (-(w / 2) ^ 2) := by
  let f : ℂ → ℂ := fun z ↦ exp (-I * z) * kummerM (a / 2) a (2 * I * z)
  let g : ℂ → ℂ := fun z ↦ Gamma ((a + 1) / 2) * regularizedHGFun 0 {(a + 1) / 2} (-(z / 2) ^ 2)
  have hf_an : AnalyticOnNhd ℂ f Set.univ := analyticOnNhd_kummerBesselLHS ha
  have hg_an : AnalyticOnNhd ℂ g Set.univ := analyticOnNhd_kummerBesselRHS a
  have hfg_an : AnalyticOnNhd ℂ (fun z ↦ f z - g z) Set.univ := hf_an.sub hg_an
  have hha : ∀ n : ℕ, (a + 1) / 2 ≠ -(n : ℂ) := fun n heq ↦ by
    apply ha (2 * n + 1)
    push_cast
    linear_combination 2 * heq
  have hGne : Gamma ((a + 1) / 2) ≠ 0 := Gamma_ne_zero hha
  have h0 : f 0 - g 0 = 0 := by
    simp only [f, g, mul_zero, exp_zero, kummerM_zero_right, one_mul, zero_div, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, regularizedHGFun_zero,
      regularizedHGFunCoeff_zero_singleton, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
      add_zero]
    rw [mul_inv_cancel₀ hGne, sub_self]
  have hode : ∀ z : ℂ,
      z * deriv (deriv (fun u ↦ f u - g u)) z + a * deriv (fun u ↦ f u - g u) z +
        z * (f z - g z) = 0 := fun z ↦ by
    have hd1 : deriv (fun u ↦ f u - g u) = fun u ↦ deriv f u - deriv g u :=
      funext fun u ↦ deriv_sub (hf_an u trivial).differentiableAt (hg_an u trivial).differentiableAt
    have hd2 : deriv (deriv (fun u ↦ f u - g u)) z = deriv (deriv f) z - deriv (deriv g) z := by
      rw [hd1]
      exact deriv_sub (hf_an.deriv z trivial).differentiableAt
        (hg_an.deriv z trivial).differentiableAt
    rw [hd2, congr_fun hd1 z]
    linear_combination kummerBessel_ode_aux ha z - kummerBessel_rhs_ode_aux a z
  have hfg := sub_eq_zero.mp (eq_zero_of_bessel_like_ode hfg_an ha hode h0 w)
  have hmul := congrArg (fun u ↦ exp (I * w) * u) hfg
  dsimp only [f, g] at hmul
  rw [← mul_assoc, ← exp_add, show I * w + -I * w = 0 by ring, exp_zero, one_mul] at hmul
  rw [hmul, mul_assoc]

/-- **Kummer–Bessel identity (complex Bessel form)**: for `a : ℂ` with `a + n ≠ 0` for all `n : ℕ`
and nonzero `w : ℂ`,
`kummerM (a / 2) a (2 * I * w) = exp (I * w) * Γ((a + 1) / 2) * (w / 2)^((1 - a) / 2) *
J_{(a - 1) / 2}(w)`. -/
theorem kummerM_half_eq_exp_mul_besselJ {a : ℂ} (ha : ∀ n : ℕ, a + n ≠ 0) {w : ℂ} (hw : w ≠ 0) :
    kummerM (a / 2) a (2 * I * w) =
      exp (I * w) * Gamma ((a + 1) / 2) * (w / 2) ^ ((1 - a) / 2) * besselJ ((a - 1) / 2) w := by
  have hw2 : w / 2 ≠ 0 := div_ne_zero hw two_ne_zero
  rw [kummerM_half_eq_exp_mul_regularizedHGFun ha w, besselJ_def]
  dsimp only
  rw [show (a - 1) / 2 + 1 = (a + 1) / 2 by ring]
  calc exp (I * w) * Gamma ((a + 1) / 2) * regularizedHGFun 0 {(a + 1) / 2} (-(w / 2) ^ 2)
      = exp (I * w) * Gamma ((a + 1) / 2) *
          (((w / 2) ^ ((1 - a) / 2) * (w / 2) ^ ((a - 1) / 2)) *
            regularizedHGFun 0 {(a + 1) / 2} (-(w / 2) ^ 2)) := by
        rw [← cpow_add _ _ hw2, show (1 - a) / 2 + (a - 1) / 2 = 0 by ring, cpow_zero, one_mul]
    _ = _ := by ring

/-- **Kummer–Bessel identity (positive real parameters)**: for `a, b, x > 0`,
`kummerM (a / 2) a (I * b * x) = exp (I * b * x / 2) * Γ((a + 1) / 2) * (b x / 4)^((1 - a) / 2) *
J_{(a - 1) / 2}(b x / 2)`. -/
theorem kummerM_half_mul_I_eq_exp_mul_besselJ {a b x : ℝ} (ha : 0 < a) (hb : 0 < b) (hx : 0 < x) :
    kummerM ((a : ℂ) / 2) (a : ℂ) (I * b * x) =
      exp (I * b * x / 2) * (Real.Gamma ((a + 1) / 2) : ℂ) *
        (((b * x / 4) ^ ((1 - a) / 2) : ℝ) : ℂ) *
        (Real.besselJ ((a - 1) / 2) (b * x / 2) : ℂ) := by
  have haC : ∀ n : ℕ, (a : ℂ) + n ≠ 0 := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hbx : 0 < b * x / 2 := by positivity
  have hbx4 : 0 ≤ b * x / 4 := by positivity
  have hw_ne : ((b * x / 2 : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr hbx.ne'
  have h := kummerM_half_eq_exp_mul_besselJ haC hw_ne
  rw [show 2 * I * ((b * x / 2 : ℝ) : ℂ) = I * (b : ℂ) * (x : ℂ) by push_cast; ring,
    show I * ((b * x / 2 : ℝ) : ℂ) = I * (b : ℂ) * (x : ℂ) / 2 by push_cast; ring,
    show (((a : ℂ) + 1) / 2) = (((a + 1) / 2 : ℝ) : ℂ) by push_cast; ring,
    Gamma_ofReal,
    show ((b * x / 2 : ℝ) : ℂ) / 2 = ((b * x / 4 : ℝ) : ℂ) by push_cast; ring,
    show (1 - (a : ℂ)) / 2 = (((1 - a) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← ofReal_cpow hbx4,
    show ((a : ℂ) - 1) / 2 = (((a - 1) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Real.ofReal_besselJ_of_pos ((a - 1) / 2) hbx] at h
  exact h

/-! ### Section 2: Error function representation and Gamma limit -/

private lemma half_add_nat_ne_zero (c : ℝ) (hc : 0 < c) : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n h ↦ by
  have hre := congrArg Complex.re h
  simp only [add_re, ofReal_re, natCast_re, zero_re] at hre
  linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma ascPochhammer_one_half_div_three_halves (n : ℕ) :
    (ascPochhammer ℂ n).eval (1 / 2 : ℂ) / (ascPochhammer ℂ n).eval (3 / 2 : ℂ) =
      1 / (2 * (n : ℂ) + 1) := by
  have h32 : ∀ k : ℕ, (3 / 2 : ℂ) + k ≠ 0 := by
    simpa using half_add_nat_ne_zero (3 / 2) (by norm_num)
  induction n with
  | zero => simp
  | succ k ih =>
    have hpk : (ascPochhammer ℂ k).eval (3 / 2 : ℂ) ≠ 0 := by
      rw [Ne, ascPochhammer_eval_eq_zero_iff]
      rintro ⟨j, _, hj⟩
      exact h32 j (by linear_combination hj)
    have h2k1 : 2 * (k : ℂ) + 1 ≠ 0 := by
      have := half_add_nat_ne_zero (1 / 2) (by norm_num) k
      intro h; apply this; push_cast; linear_combination h / 2
    have h2k3 : 2 * ((k + 1 : ℕ) : ℂ) + 1 ≠ 0 := by
      have := half_add_nat_ne_zero (3 / 2) (by norm_num) k
      intro h; apply this; push_cast at h ⊢; linear_combination h / 2
    rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, mul_div_mul_comm, ih]
    push_cast
    field_simp [h2k1, h2k3]
    ring

/-- **Error-function representation via `Complex.kummerM`**: for every `x : ℝ`,
`(TauCeti.Real.erf x : ℂ) = 2 * x / √π * kummerM (1 / 2) (3 / 2) (-x ^ 2)`. -/
theorem erf_eq_mul_kummerM (x : ℝ) :
    (TauCeti.Real.erf x : ℂ) =
      2 * (x : ℂ) / (√Real.pi : ℂ) * kummerM (1 / 2) (3 / 2) (-(x : ℂ) ^ 2) := by
  have hb : ∀ n : ℕ, (3 / 2 : ℂ) + n ≠ 0 := by
    simpa using half_add_nat_ne_zero (3 / 2) (by norm_num)
  let G : ℝ → ℂ := fun t ↦ (t : ℂ) * kummerM (1 / 2) (3 / 2) (-(t : ℂ) ^ 2)
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (exp (-(t : ℂ) ^ 2)) t := fun t ↦ by
    have hM_an : AnalyticOnNhd ℂ (kummerM (1 / 2) (3 / 2)) Set.univ :=
      analyticOnNhd_kummerM (1 / 2) hb
    have hcomp_diff : DifferentiableAt ℂ (fun z : ℂ ↦ z * kummerM (1 / 2) (3 / 2) (-z ^ 2)) t :=
      differentiableAt_id.mul
        ((hM_an (-(t : ℂ) ^ 2) trivial).differentiableAt.comp (t : ℂ)
          (differentiableAt_id.pow 2).neg)
    have hderivC : HasDerivAt (fun z : ℂ ↦ z * kummerM (1 / 2) (3 / 2) (-z ^ 2))
        (exp (-(t : ℂ) ^ 2)) t := by
      have hseries : ∀ z : ℂ, HasSum (fun n : ℕ ↦
            (-1 : ℂ) ^ n * z ^ (2 * n + 1) / ((2 * (n : ℂ) + 1) * (n ! : ℂ)))
          (z * kummerM (1 / 2) (3 / 2) (-z ^ 2)) := fun z ↦ by
        refine ((hasSum_kummerM (1 / 2) hb (-z ^ 2)).mul_left z).congr_fun fun n ↦ ?_
        rw [← div_div ((ascPochhammer ℂ n).eval (1 / 2 : ℂ)),
          ascPochhammer_one_half_div_three_halves n,
          show (-z ^ 2) ^ n = (-1 : ℂ) ^ n * z ^ (2 * n) by
            rw [show -z ^ 2 = (-1 : ℂ) * z ^ 2 by ring, mul_pow, pow_mul],
          pow_succ]
        have h2n1 : 2 * (n : ℂ) + 1 ≠ 0 := by
          have := half_add_nat_ne_zero (1 / 2) (by norm_num) n
          intro h; apply this; push_cast; linear_combination h / 2
        have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        field_simp [h2n1, hn_ne]
      have hfun : (fun z : ℂ ↦ z * kummerM (1 / 2) (3 / 2) (-z ^ 2)) =
          fun z ↦ ∑' n : ℕ, (-1 : ℂ) ^ n * z ^ (2 * n + 1) / ((2 * (n : ℂ) + 1) * (n ! : ℂ)) :=
        funext fun z ↦ (hseries z).tsum_eq.symm
      set R : ℝ := ‖(t : ℂ)‖ + 1
      have hR : 0 ≤ R := by positivity
      have hsum_dom : Summable fun n : ℕ ↦ R * (R ^ 2) ^ n / (n ! : ℝ) := by
        simpa only [mul_div_assoc] using (Real.summable_pow_div_factorial (R ^ 2)).mul_left R
      have hhd := hasSum_deriv_of_summable_norm hsum_dom
        (F := fun (n : ℕ) (z : ℂ) ↦
          (-1 : ℂ) ^ n * z ^ (2 * n + 1) / ((2 * (n : ℂ) + 1) * (n ! : ℂ)))
        (U := Metric.ball 0 R)
        (fun n ↦ ((((differentiable_pow (2 * n + 1)).const_mul _).div_const _)).differentiableOn)
        Metric.isOpen_ball
        (fun n z hz ↦ by
          have hzR : ‖z‖ ≤ R := by
            rw [Metric.mem_ball, dist_zero_right] at hz; exact hz.le
          have h2n1_norm : (1 : ℝ) ≤ ‖2 * (n : ℂ) + 1‖ := by
            rw [show 2 * (n : ℂ) + 1 = ((2 * n + 1 : ℕ) : ℂ) by push_cast; ring,
              Complex.norm_natCast]
            exact_mod_cast Nat.succ_pos (2 * n)
          rw [norm_div, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
            norm_pow, Complex.norm_natCast]
          calc ‖z‖ ^ (2 * n + 1) / (‖2 * (n : ℂ) + 1‖ * (n ! : ℝ))
              ≤ R ^ (2 * n + 1) / (1 * (n ! : ℝ)) := by gcongr
            _ = R * (R ^ 2) ^ n / (n ! : ℝ) := by rw [pow_succ', pow_mul, one_mul])
        (z := (t : ℂ)) (by simp [R])
      rw [← hfun] at hhd
      have hexp : HasSum (fun n : ℕ ↦ (-(t : ℂ) ^ 2) ^ n / (n ! : ℂ)) (exp (-(t : ℂ) ^ 2)) := by
        rw [exp_eq_exp_ℂ]
        simpa only [div_eq_inv_mul, smul_eq_mul] using
          NormedSpace.expSeries_div_hasSum_exp (-(t : ℂ) ^ 2)
      have hder_eq : deriv (fun z : ℂ ↦ z * kummerM (1 / 2) (3 / 2) (-z ^ 2)) t =
          exp (-(t : ℂ) ^ 2) := by
        refine hhd.unique (hexp.congr_fun fun n ↦ ?_)
        have h2n1 : 2 * (n : ℂ) + 1 ≠ 0 := by
          have := half_add_nat_ne_zero (1 / 2) (by norm_num) n
          intro h; apply this; push_cast; linear_combination h / 2
        have h1 : HasDerivAt (fun u : ℂ ↦
            (-1 : ℂ) ^ n * u ^ (2 * n + 1) / ((2 * (n : ℂ) + 1) * (n ! : ℂ)))
            ((-1 : ℂ) ^ n * (((2 * n + 1 : ℕ) : ℂ) * (t : ℂ) ^ (2 * n)) /
              ((2 * (n : ℂ) + 1) * (n ! : ℂ))) t :=
          ((hasDerivAt_pow (2 * n + 1) (t : ℂ)).const_mul _).div_const _
        rw [h1.deriv, (show (-(t : ℂ) ^ 2) ^ n = (-1 : ℂ) ^ n * (t : ℂ) ^ (2 * n) by
          rw [show -(t : ℂ) ^ 2 = (-1 : ℂ) * (t : ℂ) ^ 2 by ring, mul_pow, pow_mul])]
        push_cast; field_simp [h2n1]
      exact hder_eq ▸ hcomp_diff.hasDerivAt
    exact hderivC.comp_ofReal
  have hdiff_zero : ∀ t : ℝ, HasDerivAt
      (fun u : ℝ ↦ (TauCeti.Real.erf u : ℂ) - (2 / (√Real.pi : ℂ)) * G u) 0 t := fun t ↦ by
    have h1 : HasDerivAt (fun u : ℝ ↦ (TauCeti.Real.erf u : ℂ))
        (((2 / √Real.pi * Real.exp (-t ^ 2) : ℝ) : ℂ)) t :=
      (TauCeti.Real.hasDerivAt_erf t).ofReal_comp
    have h2 : HasDerivAt (fun u : ℝ ↦ (2 / (√Real.pi : ℂ)) * G u)
        ((2 / (√Real.pi : ℂ)) * exp (-(t : ℂ) ^ 2)) t :=
      (hG_deriv t).const_mul (2 / (√Real.pi : ℂ))
    refine (h1.sub h2).congr_deriv ?_
    push_cast [ofReal_exp]; ring
  have hconst := is_const_of_deriv_eq_zero
    (fun t ↦ (hdiff_zero t).differentiableAt) (fun t ↦ (hdiff_zero t).deriv) x 0
  have hzero : (TauCeti.Real.erf 0 : ℂ) - (2 / (√Real.pi : ℂ)) * G 0 = 0 := by
    simp [G]
  rw [hzero] at hconst
  dsimp only [G] at hconst
  linear_combination hconst

/-- **Gamma limit formula**: for `0 < a`, as `z → +∞`,
`(z ^ a / a) * kummerM a (a + 1) (-z) → Γ(a)`. -/
theorem tendsto_rpow_div_mul_kummerM_atTop {a : ℝ} (ha : 0 < a) :
    Tendsto
      (fun z : ℝ ↦ ((z ^ a / a : ℝ) : ℂ) * kummerM (a : ℂ) ((a : ℂ) + 1) (-(z : ℂ)))
      atTop (𝓝 (Real.Gamma a : ℂ)) := by
  have hev : (fun z : ℝ ↦ ((z ^ a / a : ℝ) : ℂ) * kummerM (a : ℂ) ((a : ℂ) + 1) (-(z : ℂ)))
      =ᶠ[atTop] fun z : ℝ ↦ ((∫ u in (0 : ℝ)..z, Real.exp (-u) * u ^ (a - 1) : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
    have hcast : (a : ℂ) + 1 = ((a + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hcast, kummerM_eq_euler_integral ha (lt_add_one a) (-(z : ℂ))]
    have hpref : ((z ^ a / a : ℝ) : ℂ) *
        ((Real.Gamma (a + 1) : ℂ) / ((Real.Gamma a : ℂ) * (Real.Gamma (a + 1 - a) : ℂ))) =
        ((z ^ a : ℝ) : ℂ) := by
      rw [show a + 1 - a = 1 by ring]
      simp only [Real.Gamma_one, ofReal_one, mul_one, Real.Gamma_add_one ha.ne']
      have hGa : Real.Gamma a ≠ 0 := (Real.Gamma_pos_of_pos ha).ne'
      push_cast; field_simp [ha.ne', hGa]
    rw [← mul_assoc, hpref]
    have hcongr : ∀ᵐ t ∂volume, t ∈ Ι (0 : ℝ) 1 →
        exp (-(z : ℂ) * t) * (t : ℂ) ^ ((a : ℂ) - 1) *
          (1 - (t : ℂ)) ^ ((a + 1 - a : ℝ) - 1 : ℂ) =
        ((Real.exp (-(z * t)) * t ^ (a - 1) : ℝ) : ℂ) := by
      filter_upwards with t ht
      rw [Set.uIoc_of_le zero_le_one] at ht
      rw [show (a + 1 - a : ℝ) = 1 by ring, ofReal_one, sub_self, cpow_zero, mul_one,
        show -(z : ℂ) * (t : ℂ) = ((-(z * t) : ℝ) : ℂ) by push_cast; ring, ← ofReal_exp,
        show (a : ℂ) - 1 = ((a - 1 : ℝ) : ℂ) by push_cast; ring, ← ofReal_cpow ht.1.le,
        ofReal_mul]
    rw [intervalIntegral.integral_congr_ae hcongr, intervalIntegral.integral_ofReal, ← ofReal_mul]
    congr 1
    have hsub := intervalIntegral.integral_comp_mul_left
      (fun u : ℝ ↦ Real.exp (-u) * u ^ (a - 1)) hz.ne' (a := (0 : ℝ)) (b := 1)
    rw [mul_zero, mul_one, smul_eq_mul] at hsub
    have hmul : z * ∫ t in (0 : ℝ)..1, Real.exp (-(z * t)) * (z * t) ^ (a - 1) =
        ∫ u in (0 : ℝ)..z, Real.exp (-u) * u ^ (a - 1) := by
      rw [hsub]; field_simp [hz.ne']
    rw [← hmul, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards with t ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    rw [Real.mul_rpow hz.le ht.1.le]
    have hzp : z * z ^ (a - 1) = z ^ a := by
      nth_rw 1 [← Real.rpow_one z]
      rw [← Real.rpow_add hz, add_sub_cancel]
    linear_combination -Real.exp (-(z * t)) * t ^ (a - 1) * hzp
  have hreal : Tendsto (fun z : ℝ ↦ ∫ u in (0 : ℝ)..z, Real.exp (-u) * u ^ (a - 1))
      atTop (𝓝 (Real.Gamma a)) := by
    rw [Real.Gamma_eq_integral ha]
    exact intervalIntegral_tendsto_integral_Ioi 0 (Real.GammaIntegral_convergent ha) tendsto_id
  exact (continuous_ofReal.tendsto (Real.Gamma a) |>.comp hreal).congr' hev.symm

/-! ### Section 3: Terminating Kummer series, generalized Laguerre bridge, and witness -/

/-- **Concrete witness**: `kummerM 1 2 z = (exp z - 1) / z` for `z ≠ 0`. -/
theorem kummerM_one_two {z : ℂ} (hz : z ≠ 0) : kummerM 1 2 z = (exp z - 1) / z := by
  have hb : ∀ n : ℕ, (2 : ℂ) + n ≠ 0 := by
    simpa using half_add_nat_ne_zero 2 zero_lt_two
  have hsum : HasSum (fun n : ℕ ↦ z ^ n / ((n + 1)! : ℂ)) (kummerM 1 2 z) := by
    refine (hasSum_kummerM 1 hb z).congr_fun fun n ↦ ?_
    have h1 : (ascPochhammer ℂ n).eval (1 : ℂ) = (n ! : ℂ) := by simp
    have h2 : (ascPochhammer ℂ n).eval (2 : ℂ) = ((n + 1)! : ℂ) := by
      clear * -
      induction n with
      | zero => simp
      | succ k ih =>
        rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]
        push_cast; ring
    have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [h1, h2]; field_simp [hn_ne]
  have hmul : HasSum (fun n : ℕ ↦ z ^ (n + 1) / ((n + 1)! : ℂ)) (z * kummerM 1 2 z) :=
    (hsum.mul_left z).congr_fun fun n ↦ by rw [pow_succ']; ring
  have hexp : HasSum (fun n : ℕ ↦ z ^ n / (n ! : ℂ)) (exp z) := by
    rw [exp_eq_exp_ℂ]
    simpa only [div_eq_inv_mul, smul_eq_mul] using NormedSpace.expSeries_div_hasSum_exp z
  have hshift := (hasSum_nat_add_iff' 1).mpr hexp
  simp only [range_one, sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one,
    div_one] at hshift
  rw [eq_div_iff hz, mul_comm]
  exact hmul.unique hshift

end Complex

namespace Polynomial

private lemma ascPochhammer_neg_natCast_eq_zero {n k : ℕ} (hk : n < k) :
    (ascPochhammer ℂ k).eval (-(n : ℂ)) = 0 := by
  rw [ascPochhammer_eval_eq_zero_iff]
  exact ⟨n, hk, by ring⟩

private lemma ascPochhammer_neg_natCast_eq {n k : ℕ} (hk : k ≤ n) :
    (ascPochhammer ℂ k).eval (-(n : ℂ)) =
      (-1 : ℂ) ^ k * ((n ! : ℂ) / ((n - k)! : ℂ)) := by
  induction k with
  | zero => simp [Nat.cast_ne_zero.mpr n.factorial_ne_zero]
  | succ j ih =>
    have hjn : j ≤ n := Nat.le_of_succ_le hk
    have hsub : n - j = (n - (j + 1)) + 1 := by omega
    have hfac_ne : ((n - (j + 1))! : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (n - (j + 1)).factorial_ne_zero
    have hnj_ne : ((n - j : ℕ) : ℂ) ≠ 0 := by
      have : 0 < n - j := by omega
      exact_mod_cast this.ne'
    rw [ascPochhammer_succ_eval, ih hjn, pow_succ]
    have hfac : ((n - j)! : ℂ) = ((n - j : ℕ) : ℂ) * ((n - (j + 1))! : ℂ) := by
      rw [hsub, Nat.factorial_succ]; push_cast; ring
    have hcast : -((n : ℂ)) + (j : ℂ) = -((n - j : ℕ) : ℂ) := by
      rw [Nat.cast_sub hjn]; ring
    rw [hfac, hcast]
    field_simp [hfac_ne, hnj_ne]

private lemma factorial_mul_choose_eq_ascPochhammer_complex (r : ℂ) (m : ℕ) :
    (m ! : ℂ) * Ring.choose (r + m - 1) m = (ascPochhammer ℂ m).eval r := by
  have h1 : (m ! : ℂ) * Ring.multichoose r m = (ascPochhammer ℕ m).smeval r := by
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r m
  rwa [Ring.multichoose_eq, ascPochhammer_smeval_eq_eval] at h1

private lemma ascPochhammer_eval_mul_split (c : ℂ) {n k : ℕ} (hk : k ≤ n) :
    (ascPochhammer ℂ n).eval c =
      (ascPochhammer ℂ k).eval c * (ascPochhammer ℂ (n - k)).eval (c + k) := by
  have hmul := (congrArg (eval c) (ascPochhammer_mul ℂ k (n - k))).symm
  rwa [eval_mul, show (X + (k : ℂ[X])) = (X + (k : ℕ[X])).map (algebraMap ℕ ℂ) by simp,
    ascPochhammer_eval_comp, eval₂_add, eval₂_X, eval₂_natCast, Nat.add_sub_of_le hk] at hmul

/-- **Terminating Kummer series**: for any `n : ℕ` and `b, z : ℂ` (unconditionally in `b`, since
`(-n)_k = 0` for `k > n`), `Complex.kummerM (-n) b z` reduces to the finite sum over `k ≤ n`. -/
theorem kummerM_neg_natCast_eq_sum (n : ℕ) (b z : ℂ) :
    Complex.kummerM (-(n : ℂ)) b z =
      ∑ k ∈ range (n + 1),
        (ascPochhammer ℂ k).eval (-(n : ℂ)) / ((ascPochhammer ℂ k).eval b * (k ! : ℂ)) * z ^ k := by
  rw [Complex.kummerM_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hnk : n < k := by
    simp only [mem_range, not_lt] at hk; omega
  rw [ascPochhammer_neg_natCast_eq_zero hnk, zero_div, zero_mul]

/-- **Generalized Laguerre polynomial bridge to `Complex.kummerM`**: for `n : ℕ`, `α, z : ℂ` with
`α + 1 + k ≠ 0` for all `k < n`,
`(genLaguerre ℂ α n).eval z = (α + 1)_n / n! * Complex.kummerM (-n) (α + 1) z`. -/
theorem genLaguerre_eval_eq_mul_kummerM (n : ℕ) {α : ℂ} (hα : ∀ k < n, α + 1 + k ≠ 0) (z : ℂ) :
    (genLaguerre ℂ α n).eval z =
      (ascPochhammer ℂ n).eval (α + 1) / (n ! : ℂ) * Complex.kummerM (-(n : ℂ)) (α + 1) z := by
  rw [genLaguerre_def, eval_finsetSum, kummerM_neg_natCast_eq_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  simp only [eval_mul, eval_C, eval_pow, eval_X]
  have hpoch_k : (ascPochhammer ℂ k).eval (α + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]
    rintro ⟨j, hjk, hj⟩
    exact hα j (lt_of_lt_of_le hjk hkn) (by linear_combination hj)
  have hsplit := ascPochhammer_eval_mul_split (α + 1) hkn
  have hchoose := factorial_mul_choose_eq_ascPochhammer_complex (α + 1 + k) (n - k)
  rw [show α + 1 + (k : ℂ) + ((n - k : ℕ) : ℂ) - 1 = α + n by
    rw [Nat.cast_sub hkn]; ring] at hchoose
  rw [ascPochhammer_neg_natCast_eq hkn, hsplit, ← hchoose]
  have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hn_ne : (n ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hnk_ne : ((n - k)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  field_simp [hpoch_k, hk_ne, hn_ne, hnk_ne]

/-- Explicit quadratic formula for `Polynomial.genLaguerre K α 2`. -/
theorem genLaguerre_two (K : Type*) [Field K] [CharZero K] (α : K) :
    genLaguerre K α 2 =
      C (1 / 2 : K) * (X ^ 2 - C (2 * (α + 2)) * X + C ((α + 1) * (α + 2))) := by
  rw [genLaguerre_def, sum_range_succ, sum_range_succ, sum_range_one]
  have hch2 : Ring.choose (α + 2) 2 = (1 / 2 : K) * ((α + 1) * (α + 2)) := by
    have h := Ring.choose_smul_choose (α + 2) (show 1 ≤ 2 by norm_num)
    simp only [Nat.choose_one_right, Ring.choose_one_right, Nat.reduceSub, Nat.cast_one,
      nsmul_eq_mul] at h
    push_cast at h
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp [h2]
    linear_combination h
  have h1 : -(α + 2) = (1 / 2 : K) * -(2 * (α + 2)) := by
    have h2 : (2 : K) ≠ 0 := two_ne_zero
    field_simp [h2]
  simp only [Nat.cast_ofNat, Nat.sub_zero, Nat.reduceSub, Nat.sub_self, pow_zero, pow_one,
    Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one, div_one, one_mul,
    mul_one, Ring.choose_zero_right, Ring.choose_one_right, hch2, neg_one_sq]
  rw [show (-1 : K) * (α + 2) = -(α + 2) by ring, h1]
  simp only [map_mul, map_add, map_neg, map_one, map_ofNat]
  ring

/-- Explicit quadratic evaluation formula for `(Polynomial.genLaguerre K α 2).eval z`. -/
theorem eval_genLaguerre_two (K : Type*) [Field K] [CharZero K] (α z : K) :
    (genLaguerre K α 2).eval z = (z ^ 2 - 2 * (α + 2) * z + (α + 1) * (α + 2)) / 2 := by
  rw [genLaguerre_two]
  simp only [eval_mul, eval_add, eval_sub, eval_pow, eval_C, eval_X]
  ring

end Polynomial

end
