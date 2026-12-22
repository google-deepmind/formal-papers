module

public import PaperLib.Analysis.SpecialFunctions.Racah
public import Mathlib.Probability.Distributions.Beta

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Order
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Quadratic Transformations of `₂F₁` and Symmetric Beta–`₃F₂` Integrals

This module develops local and connected-domain uniqueness of analytic solutions of Gauss's
hypergeometric differential equation at `0`, Kummer's quadratic transformation for `₂F₁`, rising
Pochhammer duplication formulas, and symmetric binomial-weighted Beta–`₃F₂` integral evaluations on
`[-1, 1]`:

1. **Uniqueness of analytic solutions of Gauss's hypergeometric ODE at `0`**:
   over `𝕂` (`[RCLike 𝕂]`) under lower-parameter non-resonance `∀ n : ℕ, c + n ≠ 0`, any function
   analytic at `0` vanishing at `0` and satisfying Gauss's hypergeometric ODE near `0` vanishes on
   a neighborhood of `0` (`Hypergeometric.eventuallyEq_zero_of_gauss_ode`) and on any preconnected
   open analyticity domain containing `0` (`Hypergeometric.eqOn_zero_of_gauss_ode`), yielding an
   ODE characterization of `ordinaryHypergeometric a b c`
   (`Hypergeometric.eqOn_ordinaryHypergeometric_of_gauss_ode`).
2. **Kummer's quadratic transformation for `₂F₁`**: on the maximal real interval
   `-3 + 2 * √2 < v < 1` around `0` where both `v` and `4 * v / (1 + v) ^ 2` lie in `(-1, 1)` and
   `1 + v > 0` (`Real.abs_four_mul_div_one_add_sq_lt_one`),
   `₂F₁(a, a + 1 / 2; c; 4 * v / (1 + v) ^ 2) = (1 + v) ^ (2 * a) * ₂F₁(2 * a, 2 * a - c + 1; c; v)`
   (`Real.ordinaryHypergeometric_quadratic_kummer`) and its nonnegative specialization on `[0, 1)`
   (`Real.ordinaryHypergeometric_quadratic_kummer_of_nonneg`).
3. **Pochhammer duplication and symmetric Beta–`₃F₂` integral**: rising-factorial duplication
   `(α)_{2k} = 2 ^ (2 * k) * (α / 2)_k * ((α + 1) / 2)_k` (`Real.ascPochhammer_eval_two_mul`),
   even factorial factorization `(2 * k)! = 2 ^ (2 * k) * (1 / 2)_k * k!`
   (`Real.two_mul_factorial_eq_ascPochhammer`), their ratio
   (`Real.ascPochhammer_eval_two_mul_div_factorial`), the symmetric Beta integral
   `∫ t in (-1)..1, |t| ^ a * (1 - t ^ 2) ^ b = B((a + 1) / 2, b + 1)`
   (`Real.integral_abs_rpow_mul_one_sub_sq_rpow`), and the binomial-weighted `₃F₂` integral on
   `[-1, 1]` for `|u| < 1` (`Real.hasSum_integral_one_sub_mul_rpow_neg_abs_rpow`,
   `Real.integral_one_sub_mul_rpow_neg_abs_rpow_mul_one_sub_sq_rpow`).
4. **Concrete evaluations and non-resonance sharpness**: origin checks (`v = 0`, `u = 0`),
   closed-form evaluation `₂F₁(1 / 2, 1; 2; 8 / 9) = 3 / 2`
   (`Real.ordinaryHypergeometric_half_one_two_eight_ninths`), concrete Beta–`₃F₂` evaluation at
   `(a, b, α, u) = (0, 0, -2, 1 / 2)` (`Real.integral_one_sub_half_mul_sq`), and a resonant ODE
   counterexample at `(a, b, c) = (-1, 0, 0)` (`Hypergeometric.gauss_ode_resonant_counterexample`).

## Main declarations

* `Hypergeometric.eventuallyEq_zero_of_gauss_ode`, `Hypergeometric.eqOn_zero_of_gauss_ode`,
  `Hypergeometric.eqOn_ordinaryHypergeometric_of_gauss_ode`,
  `Hypergeometric.gauss_ode_resonant_counterexample`.
* `Real.abs_four_mul_div_one_add_sq_lt_one`, `Real.ordinaryHypergeometric_quadratic_kummer`,
  `Real.ordinaryHypergeometric_quadratic_kummer_of_nonneg`,
  `Real.ordinaryHypergeometric_quadratic_kummer_zero`,
  `Real.ordinaryHypergeometric_half_one_two_eight_ninths`.
* `Real.ascPochhammer_eval_two_mul`, `Real.two_mul_factorial_eq_ascPochhammer`,
  `Real.ascPochhammer_eval_two_mul_div_factorial`.
* `Real.intervalIntegrable_abs_rpow_mul_one_sub_sq_rpow`,
  `Real.integral_abs_rpow_mul_one_sub_sq_rpow`,
  `Real.intervalIntegrable_one_sub_mul_rpow_neg_abs_rpow_mul_one_sub_sq_rpow`,
  `Real.hasSum_integral_one_sub_mul_rpow_neg_abs_rpow`,
  `Real.integral_one_sub_mul_rpow_neg_abs_rpow_mul_one_sub_sq_rpow`,
  `Real.integral_one_sub_mul_rpow_neg_abs_rpow_zero`,
  `Real.integral_one_sub_half_mul_sq`.

## References

* Adel Khalfallah, Fathi Haggui, Miodrag Mateljević, *Khavinson conjecture for hyperbolic
  harmonic functions on the unit ball*, arXiv:2103.00638 (2021) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Finset MeasureTheory Polynomial Set
open scoped Interval Nat Topology

/-! ### 1. Uniqueness of Analytic Solutions of Gauss's Hypergeometric ODE at `0` -/

namespace Hypergeometric

section GaussODEUnique

variable {𝕂 : Type*} [RCLike 𝕂]

private lemma iteratedDeriv_id_mul_zero {h : 𝕂 → 𝕂} (hh : AnalyticAt 𝕂 h 0) (n : ℕ) :
    iteratedDeriv n (fun x : 𝕂 ↦ x * h x) 0 =
      if n = 0 then 0 else (n : 𝕂) * iteratedDeriv (n - 1) h 0 := by
  have hcd : ContDiffAt 𝕂 n h 0 := hh.contDiffAt
  have hid : ContDiffAt 𝕂 n (fun x : 𝕂 ↦ x) 0 := contDiffAt_id
  rw [iteratedDeriv_fun_mul hid hcd]
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [sum_eq_single 1]
    · simp [iteratedDeriv_succ]
    · intro k _ hk1
      have h0 : iteratedDeriv k (fun x : 𝕂 ↦ x) 0 = 0 := by
        cases k with
        | zero => simp
        | succ j =>
          cases j with
          | zero => exact absurd rfl hk1
          | succ r =>
            rw [iteratedDeriv_succ', iteratedDeriv_succ']
            have hd1 : deriv (fun x : 𝕂 ↦ x) = fun _ ↦ (1 : 𝕂) := deriv_id''
            rw [hd1,
              show deriv (fun _ : 𝕂 ↦ (1 : 𝕂)) = fun _ ↦ 0 from funext fun _ ↦ deriv_const _ _]
            simp
      simp [h0]
    · intro h1; exact absurd (Finset.mem_range.mpr (by omega)) h1

/-- **Local uniqueness of analytic solutions of Gauss's hypergeometric ODE at `0`**: over `𝕂`
(`[RCLike 𝕂]`), if `c + n ≠ 0` for all `n : ℕ`, `y : 𝕂 → 𝕂` is analytic at `0` with `y 0 = 0`,
and `x * (1 - x) * deriv (deriv y) x + (c - (a + b + 1) * x) * deriv y x - a * b * y x = 0` holds
for `x` near `0`, then `y =ᶠ[𝓝 0] 0`. -/
theorem eventuallyEq_zero_of_gauss_ode (a b : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0) {y : 𝕂 → 𝕂}
    (hy : AnalyticAt 𝕂 y 0) (hy0 : y 0 = 0)
    (hode : ∀ᶠ x in 𝓝 (0 : 𝕂),
      x * (1 - x) * deriv (deriv y) x + (c - (a + b + 1) * x) * deriv y x - a * b * y x = 0) :
    y =ᶠ[𝓝 0] 0 := by
  have hy1 : AnalyticAt 𝕂 (deriv y) 0 := hy.deriv
  have hy2 : AnalyticAt 𝕂 (deriv (deriv y)) 0 := hy1.deriv
  have hxy2 : AnalyticAt 𝕂 (fun x ↦ x * deriv (deriv y) x) 0 := analyticAt_id.mul hy2
  have hxy1 : AnalyticAt 𝕂 (fun x ↦ x * deriv y x) 0 := analyticAt_id.mul hy1
  have hiter : ∀ n : ℕ, iteratedDeriv n y 0 = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      cases n with
      | zero => simpa using hy0
      | succ m =>
        let L : 𝕂 → 𝕂 := fun x ↦
          (x * deriv (deriv y) x - x * (x * deriv (deriv y) x)) +
            (c * deriv y x - (a + b + 1) * (x * deriv y x)) - a * b * y x
        have hL_ev : L =ᶠ[𝓝 (0 : 𝕂)] 0 := by
          filter_upwards [hode] with x hx
          simp only [Pi.zero_apply, L]
          linear_combination hx
        have hL_der : iteratedDeriv m L 0 = 0 := by
          rw [hL_ev.iteratedDeriv_eq]; simp
        have hc_xy2 : ContDiffAt 𝕂 m (fun x ↦ x * deriv (deriv y) x) 0 := hxy2.contDiffAt
        have hc_xxy2 : ContDiffAt 𝕂 m (fun x ↦ x * (x * deriv (deriv y) x)) 0 :=
          contDiffAt_id.mul hc_xy2
        have hc_cy1 : ContDiffAt 𝕂 m (fun x ↦ c * deriv y x) 0 :=
          contDiffAt_const.mul hy1.contDiffAt
        have hc_axy1 : ContDiffAt 𝕂 m (fun x ↦ (a + b + 1) * (x * deriv y x)) 0 :=
          contDiffAt_const.mul hxy1.contDiffAt
        have hc_aby : ContDiffAt 𝕂 m (fun x ↦ a * b * y x) 0 :=
          contDiffAt_const.mul hy.contDiffAt
        dsimp only [L] at hL_der
        rw [iteratedDeriv_fun_sub ((hc_xy2.sub hc_xxy2).add (hc_cy1.sub hc_axy1)) hc_aby,
          iteratedDeriv_fun_add (hc_xy2.sub hc_xxy2) (hc_cy1.sub hc_axy1),
          iteratedDeriv_fun_sub hc_xy2 hc_xxy2,
          iteratedDeriv_fun_sub hc_cy1 hc_axy1,
          iteratedDeriv_id_mul_zero hy2 m,
          iteratedDeriv_id_mul_zero hxy2 m,
          iteratedDeriv_const_mul_field,
          iteratedDeriv_const_mul_field,
          iteratedDeriv_const_mul_field,
          iteratedDeriv_id_mul_zero hy1 m] at hL_der
        have ht1 : (if m = 0 then (0 : 𝕂)
            else (m : 𝕂) * iteratedDeriv (m - 1) (deriv (deriv y)) 0) =
            (m : 𝕂) * iteratedDeriv (m + 1) y 0 := by
          cases m with
          | zero => simp
          | succ r =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [← iteratedDeriv_succ', ← iteratedDeriv_succ']
        have ht2 : (if m = 0 then (0 : 𝕂)
            else (m : 𝕂) * iteratedDeriv (m - 1) (fun x ↦ x * deriv (deriv y) x) 0) = 0 := by
          cases m with
          | zero => simp
          | succ r =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
              iteratedDeriv_id_mul_zero hy2 r]
            cases r with
            | zero => simp
            | succ s =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              rw [← iteratedDeriv_succ', ← iteratedDeriv_succ', ih (s + 2) (by omega),
                mul_zero, mul_zero]
        have ht3 : (if m = 0 then (0 : 𝕂)
            else (m : 𝕂) * iteratedDeriv (m - 1) (deriv y) 0) = 0 := by
          cases m with
          | zero => simp
          | succ r =>
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            rw [← iteratedDeriv_succ', ih (r + 1) (by omega), mul_zero]
        have ht4 : iteratedDeriv m y 0 = 0 := ih m (by omega)
        rw [ht1, ht2, ht3, ht4, ← iteratedDeriv_succ'] at hL_der
        have hfac : (c + (m : 𝕂)) * iteratedDeriv (m + 1) y 0 = 0 := by
          linear_combination hL_der
        exact (mul_eq_zero.mp hfac).resolve_left (hc m)
  have hord : analyticOrderAt y 0 = ⊤ := by
    by_contra hne
    obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hne
    have hlt := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hy (n := k + 1)).mpr
      (fun i _ ↦ hiter i)
    rw [← hk] at hlt
    exact absurd (Nat.cast_le.mp hlt) (by omega)
  exact analyticOrderAt_eq_top.mp hord

/-- **Connected-domain zero-uniqueness for Gauss's hypergeometric ODE**: if `U ⊆ 𝕂` is open and
preconnected with `0 ∈ U`, `c + n ≠ 0` (`∀ n : ℕ`), `y` is analytic on neighborhoods of `U` with
`y 0 = 0`, and `y` satisfies Gauss's hypergeometric ODE near `0`, then `y x = 0` for all `x ∈ U`. -/
theorem eqOn_zero_of_gauss_ode (a b : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0) {U : Set 𝕂}
    (hU_pre : IsPreconnected U) (h0U : (0 : 𝕂) ∈ U) {y : 𝕂 → 𝕂} (hy : AnalyticOnNhd 𝕂 y U)
    (hy0 : y 0 = 0)
    (hode : ∀ᶠ x in 𝓝 (0 : 𝕂),
      x * (1 - x) * deriv (deriv y) x + (c - (a + b + 1) * x) * deriv y x - a * b * y x = 0) :
    EqOn y 0 U :=
  hy.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_pre h0U
    (eventuallyEq_zero_of_gauss_ode a b hc (hy 0 h0U) hy0 hode)

/-- **ODE characterization of `ordinaryHypergeometric a b c`** on any open preconnected
neighborhood `U ⊆ Metric.ball 0 1` of `0` when `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem eqOn_ordinaryHypergeometric_of_gauss_ode (a b : 𝕂) {c : 𝕂} (hc : ∀ n : ℕ, c + n ≠ 0)
    {U : Set 𝕂} (hU_open : IsOpen U) (hU_pre : IsPreconnected U) (h0U : (0 : 𝕂) ∈ U)
    (hU_ball : U ⊆ Metric.ball 0 1) {y : 𝕂 → 𝕂} (hy : AnalyticOnNhd 𝕂 y U) (hy0 : y 0 = 1)
    (hode : ∀ x ∈ U,
      x * (1 - x) * deriv (deriv y) x + (c - (a + b + 1) * x) * deriv y x - a * b * y x = 0) :
    EqOn y (ordinaryHypergeometric a b c) U := by
  let F : 𝕂 → 𝕂 := ordinaryHypergeometric a b c
  have hF : AnalyticOnNhd 𝕂 F U :=
    (TauCeti.analyticOnNhd_ordinaryHypergeometric 𝕂 a b c).mono hU_ball
  let d : 𝕂 → 𝕂 := fun x ↦ y x - F x
  have hd : AnalyticOnNhd 𝕂 d U := hy.sub hF
  have hd0 : d 0 = 0 := by simp [d, F, hy0, ordinaryHypergeometric_zero]
  have hd_ode : ∀ x ∈ U,
      x * (1 - x) * deriv (deriv d) x + (c - (a + b + 1) * x) * deriv d x - a * b * d x = 0 := by
    intro x hx
    have hnorm : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hU_ball hx
    have hF_ode := ordinaryHypergeometric_ode a b hc hnorm
    have hd1_eq : deriv d =ᶠ[𝓝 x] fun w ↦ deriv y w - deriv F w := by
      filter_upwards [hU_open.mem_nhds hx] with w hw
      exact deriv_sub (hy w hw).differentiableAt (hF w hw).differentiableAt
    have hd1 : deriv d x = deriv y x - deriv F x := hd1_eq.self_of_nhds
    have hd2 : deriv (deriv d) x = deriv (deriv y) x - deriv (deriv F) x := by
      rw [hd1_eq.deriv_eq]
      exact deriv_sub (hy.deriv x hx).differentiableAt (hF.deriv x hx).differentiableAt
    dsimp only [d]
    rw [hd1, hd2]
    linear_combination hode x hx - hF_ode
  have hd_ev : ∀ᶠ x in 𝓝 (0 : 𝕂),
      x * (1 - x) * deriv (deriv d) x + (c - (a + b + 1) * x) * deriv d x - a * b * d x = 0 :=
    Filter.eventually_of_mem (hU_open.mem_nhds h0U) hd_ode
  intro x hx
  exact sub_eq_zero.mp (eqOn_zero_of_gauss_ode a b hc hU_pre h0U hd hd0 hd_ev hx)

end GaussODEUnique

end Hypergeometric

/-! ### 2. Kummer's Quadratic Transformation for `₂F₁` -/

namespace Real

section KummerQuadratic

private lemma neg_three_add_two_mul_sqrt_two_lt_zero : (-3 : ℝ) + 2 * √2 < 0 := by
  have hlt : 2 * √2 < 3 := by
    have hsq : (2 * √2) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; norm_num
    nlinarith [Real.sqrt_nonneg 2]
  linarith

private lemma neg_one_lt_neg_three_add_two_mul_sqrt_two : (-1 : ℝ) < -3 + 2 * √2 := by
  have hgt : (1 : ℝ) < √2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  linarith

/-- Domain bounds for Kummer's quadratic rational map: for `-3 + 2 * √2 < v` and `v < 1`, one has
`0 < 1 + v`, `|v| < 1`, and `|4 * v / (1 + v) ^ 2| < 1`. -/
theorem abs_four_mul_div_one_add_sq_lt_one {v : ℝ} (hv_lo : -3 + 2 * √2 < v) (hv_hi : v < 1) :
    0 < 1 + v ∧ |v| < 1 ∧ |4 * v / (1 + v) ^ 2| < 1 := by
  have hv_gt_neg_one : -1 < v := neg_one_lt_neg_three_add_two_mul_sqrt_two.trans hv_lo
  have h1v : 0 < 1 + v := by linarith
  have hv_abs : |v| < 1 := abs_lt.mpr ⟨hv_gt_neg_one, hv_hi⟩
  have hsq_pos : 0 < (1 + v) ^ 2 := sq_pos_of_pos h1v
  refine ⟨h1v, hv_abs, abs_lt.mpr ⟨?_, ?_⟩⟩
  · rw [lt_div_iff₀ hsq_pos]
    have hv3 : 2 * √2 < v + 3 := by linarith
    have h8 : (8 : ℝ) < (v + 3) ^ 2 := by
      have hsq : (2 * √2) ^ 2 < (v + 3) ^ 2 :=
        sq_lt_sq' (by nlinarith [Real.sqrt_nonneg 2]) hv3
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      linarith
    nlinarith
  · rw [div_lt_iff₀ hsq_pos]
    have h1mv : 0 < (1 - v) ^ 2 := sq_pos_of_pos (sub_pos.mpr hv_hi)
    nlinarith

private lemma analyticAt_one_add_rpow (p : ℝ) {v : ℝ} (hv : 0 < 1 + v) :
    AnalyticAt ℝ (fun t : ℝ ↦ (1 + t) ^ p) v := by
  have hlog : AnalyticAt ℝ (fun t : ℝ ↦ Real.log (1 + t)) v :=
    (analyticAt_const.add analyticAt_id).log hv
  refine ((hlog.mul (analyticAt_const (v := p))).rexp).congr ?_
  have hopen : IsOpen {t : ℝ | 0 < 1 + t} := isOpen_lt continuous_const (by fun_prop)
  filter_upwards [hopen.mem_nhds hv] with t ht
  exact (Real.rpow_def_of_pos ht p).symm

private lemma hasDerivAt_one_add_rpow (p : ℝ) {v : ℝ} (hv : 0 < 1 + v) :
    HasDerivAt (fun t : ℝ ↦ (1 + t) ^ p) (p * (1 + v) ^ (p - 1)) v := by
  simpa using ((hasDerivAt_id v).const_add (1 : ℝ)).rpow_const (p := p) (Or.inl hv.ne')

private lemma hasDerivAt_quadMap {v : ℝ} (hv : 0 < 1 + v) :
    HasDerivAt (fun t : ℝ ↦ 4 * t / (1 + t) ^ 2) (4 * (1 - v) / (1 + v) ^ 3) v := by
  have hne : (1 + v) ^ 2 ≠ 0 := (sq_pos_of_pos hv).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ 4 * t) 4 v := by
    simpa using (hasDerivAt_id v).const_mul (4 : ℝ)
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 2) (2 * (1 + v)) v :=
    ((hasDerivAt_pow 2 (1 + v)).comp v ((hasDerivAt_id v).const_add (1 : ℝ))).congr_deriv
      (by push_cast; ring)
  refine (hnum.div hden hne).congr_deriv ?_
  field_simp [hv.ne']; ring

private lemma hasDerivAt_quadMap_deriv {v : ℝ} (hv : 0 < 1 + v) :
    HasDerivAt (fun t : ℝ ↦ 4 * (1 - t) / (1 + t) ^ 3) (8 * (v - 2) / (1 + v) ^ 4) v := by
  have hne : (1 + v) ^ 3 ≠ 0 := (pow_pos hv 3).ne'
  have hnum : HasDerivAt (fun t : ℝ ↦ 4 * (1 - t)) (-4) v :=
    (((hasDerivAt_id v).const_sub (1 : ℝ)).const_mul (4 : ℝ)).congr_deriv (by ring)
  have hden : HasDerivAt (fun t : ℝ ↦ (1 + t) ^ 3) (3 * (1 + v) ^ 2) v :=
    ((hasDerivAt_pow 3 (1 + v)).comp v ((hasDerivAt_id v).const_add (1 : ℝ))).congr_deriv
      (by push_cast; ring)
  refine (hnum.div hden hne).congr_deriv ?_
  field_simp [hv.ne']; ring

/-- **Kummer's quadratic transformation for `₂F₁`**: if `c + n ≠ 0` for all `n : ℕ` and
`-3 + 2 * √2 < v` and `v < 1`, then
`₂F₁(a, a + 1 / 2; c; 4 * v / (1 + v) ^ 2) = (1 + v) ^ (2 * a) * ₂F₁(2 * a, 2 * a - c + 1; c; v)`.
-/
theorem ordinaryHypergeometric_quadratic_kummer (a : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {v : ℝ} (hv_lo : -3 + 2 * √2 < v) (hv_hi : v < 1) :
    ordinaryHypergeometric a (a + 1 / 2) c (4 * v / (1 + v) ^ 2) =
      (1 + v) ^ (2 * a) * ordinaryHypergeometric (2 * a) (2 * a - c + 1) c v := by
  let U : Set ℝ := Ioo (-3 + 2 * √2) 1
  let qmap : ℝ → ℝ := fun t ↦ 4 * t / (1 + t) ^ 2
  let F : ℝ → ℝ := ordinaryHypergeometric a (a + 1 / 2) c
  let Y : ℝ → ℝ := fun t ↦ (1 + t) ^ (-2 * a) * F (qmap t)
  have h0U : (0 : ℝ) ∈ U := ⟨neg_three_add_two_mul_sqrt_two_lt_zero, zero_lt_one⟩
  have hU_ball : U ⊆ Metric.ball (0 : ℝ) 1 := fun t ht ↦ by
    simpa [Metric.mem_ball, dist_zero_right] using
      (abs_four_mul_div_one_add_sq_lt_one ht.1 ht.2).2.1
  have hq_an : ∀ t ∈ U, AnalyticAt ℝ qmap t := fun t ht ↦ by
    have h1t : 0 < 1 + t := (abs_four_mul_div_one_add_sq_lt_one ht.1 ht.2).1
    exact (analyticAt_const.mul analyticAt_id).div
      ((analyticAt_const.add analyticAt_id).pow 2) (sq_pos_of_pos h1t).ne'
  have hY_an : AnalyticOnNhd ℝ Y U := fun t ht ↦ by
    obtain ⟨h1t, _, hqt⟩ := abs_four_mul_div_one_add_sq_lt_one ht.1 ht.2
    have hF_an : AnalyticAt ℝ F (qmap t) :=
      TauCeti.analyticOnNhd_ordinaryHypergeometric ℝ a (a + 1 / 2) c (qmap t)
        (by simpa [Metric.mem_ball, dist_zero_right] using hqt)
    exact (analyticAt_one_add_rpow (-2 * a) h1t).mul (hF_an.comp (hq_an t ht))
  have hY0 : Y 0 = 1 := by simp [Y, F, qmap, ordinaryHypergeometric_zero]
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
  let F1 : ℝ → ℝ := fun z ↦
    a * (a + 1 / 2) / c * ordinaryHypergeometric (a + 1) (a + 1 / 2 + 1) (c + 1) z
  let F2 : ℝ → ℝ := fun z ↦
    (a * (a + 1 / 2) / c) * ((a + 1) * (a + 1 / 2 + 1) / (c + 1) *
      ordinaryHypergeometric (a + 1 + 1) (a + 1 / 2 + 1 + 1) (c + 1 + 1) z)
  let Y1 : ℝ → ℝ := fun t ↦
    -2 * a * (1 + t) ^ (-2 * a - 1) * F (qmap t) +
      (1 + t) ^ (-2 * a) * (4 * (1 - t) / (1 + t) ^ 3 * F1 (qmap t))
  have hdY : ∀ t ∈ U, HasDerivAt Y (Y1 t) t := fun t ht ↦ by
    obtain ⟨h1t, _, hqt⟩ := abs_four_mul_div_one_add_sq_lt_one ht.1 ht.2
    have hq_norm : ‖qmap t‖ < 1 := by simpa [Real.norm_eq_abs] using hqt
    have hdF : HasDerivAt F (F1 (qmap t)) (qmap t) :=
      hasDerivAt_ordinaryHypergeometric a (a + 1 / 2) hc hq_norm
    refine ((hasDerivAt_one_add_rpow (-2 * a) h1t).mul
      (hdF.comp t (hasDerivAt_quadMap h1t))).congr_deriv ?_
    dsimp only [Y1, Function.comp_apply]; ring
  have hdY_eq : ∀ t ∈ U, deriv Y =ᶠ[𝓝 t] Y1 := fun t ht ↦ by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs using (hdY s hs).deriv
  have hY_ode : ∀ t ∈ U,
      t * (1 - t) * deriv (deriv Y) t +
        (c - (2 * a + (2 * a - c + 1) + 1) * t) * deriv Y t -
        (2 * a) * (2 * a - c + 1) * Y t = 0 := by
    intro t ht
    obtain ⟨h1t, _, hqt⟩ := abs_four_mul_div_one_add_sq_lt_one ht.1 ht.2
    have hq_norm : ‖qmap t‖ < 1 := by simpa [Real.norm_eq_abs] using hqt
    have hdF : HasDerivAt F (F1 (qmap t)) (qmap t) :=
      hasDerivAt_ordinaryHypergeometric a (a + 1 / 2) hc hq_norm
    have hdF1 : HasDerivAt F1 (F2 (qmap t)) (qmap t) :=
      (hasDerivAt_ordinaryHypergeometric (a + 1) (a + 1 / 2 + 1) hc1 hq_norm).const_mul _
    have hdF_eq : deriv F =ᶠ[𝓝 (qmap t)] F1 := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (show qmap t ∈ Metric.ball (0 : ℝ) 1 by
        simpa [Metric.mem_ball, dist_zero_right] using hqt)] with z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      exact deriv_ordinaryHypergeometric a (a + 1 / 2) hc (by simpa [Real.norm_eq_abs] using hz)
    have hF1_val : F1 (qmap t) = deriv F (qmap t) := hdF.deriv.symm
    have hF2_val : F2 (qmap t) = deriv (deriv F) (qmap t) := by
      rw [hdF_eq.deriv_eq, hdF1.deriv]
    have hd_term1 : HasDerivAt (fun s ↦ -2 * a * (1 + s) ^ (-2 * a - 1) * F (qmap s))
        ((-2 * a) * ((-2 * a - 1) * (1 + t) ^ (-2 * a - 1 - 1)) * F (qmap t) +
          (-2 * a * (1 + t) ^ (-2 * a - 1)) * (F1 (qmap t) * (4 * (1 - t) / (1 + t) ^ 3))) t :=
      (((hasDerivAt_one_add_rpow (-2 * a - 1) h1t).const_mul (-2 * a)).mul
        (hdF.comp t (hasDerivAt_quadMap h1t))).congr_deriv
          (by dsimp only [Function.comp_apply])
    have hd_term2 : HasDerivAt
        (fun s ↦ (1 + s) ^ (-2 * a) * (4 * (1 - s) / (1 + s) ^ 3 * F1 (qmap s)))
        ((-2 * a * (1 + t) ^ (-2 * a - 1)) * (4 * (1 - t) / (1 + t) ^ 3 * F1 (qmap t)) +
          (1 + t) ^ (-2 * a) * ((8 * (t - 2) / (1 + t) ^ 4) * F1 (qmap t) +
            (4 * (1 - t) / (1 + t) ^ 3) * (F2 (qmap t) * (4 * (1 - t) / (1 + t) ^ 3)))) t :=
      ((hasDerivAt_one_add_rpow (-2 * a) h1t).mul
        ((hasDerivAt_quadMap_deriv h1t).mul
          (hdF1.comp t (hasDerivAt_quadMap h1t)))).congr_deriv
            (by dsimp only [Pi.mul_apply, Function.comp_apply])
    have hd2Y : HasDerivAt (deriv Y)
        ((-2 * a) * ((-2 * a - 1) * (1 + t) ^ (-2 * a - 1 - 1)) * F (qmap t) +
          (-2 * a * (1 + t) ^ (-2 * a - 1)) * (F1 (qmap t) * (4 * (1 - t) / (1 + t) ^ 3)) +
          ((-2 * a * (1 + t) ^ (-2 * a - 1)) * (4 * (1 - t) / (1 + t) ^ 3 * F1 (qmap t)) +
            (1 + t) ^ (-2 * a) * ((8 * (t - 2) / (1 + t) ^ 4) * F1 (qmap t) +
              (4 * (1 - t) / (1 + t) ^ 3) * (F2 (qmap t) * (4 * (1 - t) / (1 + t) ^ 3))))) t :=
      (hd_term1.add hd_term2).congr_of_eventuallyEq (hdY_eq t ht)
    have hrp1 : (1 + t) ^ (-2 * a - 1) = (1 + t) ^ (-2 * a) / (1 + t) := by
      rw [sub_eq_add_neg, Real.rpow_add h1t, Real.rpow_neg_one, div_eq_mul_inv]
    have hrp2 : (1 + t) ^ (-2 * a - 1 - 1) = (1 + t) ^ (-2 * a) / (1 + t) ^ 2 := by
      rw [sub_eq_add_neg (-2 * a - 1) 1, Real.rpow_add h1t, hrp1, Real.rpow_neg_one]
      field_simp [h1t.ne']
    have hF_ode := ordinaryHypergeometric_ode a (a + 1 / 2) hc hq_norm
    change qmap t * (1 - qmap t) * deriv (deriv F) (qmap t) +
      (c - (a + (a + 1 / 2) + 1) * qmap t) * deriv F (qmap t) -
      a * (a + 1 / 2) * F (qmap t) = 0 at hF_ode
    rw [hd2Y.deriv, (hdY t ht).deriv]
    dsimp only [Y1, Y]
    rw [hF1_val, hF2_val, hrp1, hrp2]
    dsimp only [qmap] at hF_ode ⊢
    have h1t_ne : 1 + t ≠ 0 := h1t.ne'
    have hpull : t * (1 - t) *
        ((-2 * a) * ((-2 * a - 1) * ((1 + t) ^ (-2 * a) / (1 + t) ^ 2)) * F (4 * t / (1 + t) ^ 2) +
          (-2 * a * ((1 + t) ^ (-2 * a) / (1 + t))) *
            (deriv F (4 * t / (1 + t) ^ 2) * (4 * (1 - t) / (1 + t) ^ 3)) +
          ((-2 * a * ((1 + t) ^ (-2 * a) / (1 + t))) *
            (4 * (1 - t) / (1 + t) ^ 3 * deriv F (4 * t / (1 + t) ^ 2)) +
            (1 + t) ^ (-2 * a) * ((8 * (t - 2) / (1 + t) ^ 4) * deriv F (4 * t / (1 + t) ^ 2) +
              (4 * (1 - t) / (1 + t) ^ 3) *
                (deriv (deriv F) (4 * t / (1 + t) ^ 2) * (4 * (1 - t) / (1 + t) ^ 3))))) +
        (c - (2 * a + (2 * a - c + 1) + 1) * t) *
          (-2 * a * ((1 + t) ^ (-2 * a) / (1 + t)) * F (4 * t / (1 + t) ^ 2) +
            (1 + t) ^ (-2 * a) * (4 * (1 - t) / (1 + t) ^ 3 * deriv F (4 * t / (1 + t) ^ 2))) -
        2 * a * (2 * a - c + 1) * ((1 + t) ^ (-2 * a) * F (4 * t / (1 + t) ^ 2)) =
      (1 + t) ^ (-2 * a) * (4 * (1 - t) / (1 + t) ^ 2) *
        (4 * t / (1 + t) ^ 2 * (1 - 4 * t / (1 + t) ^ 2) * deriv (deriv F) (4 * t / (1 + t) ^ 2) +
          (c - (a + (a + 1 / 2) + 1) * (4 * t / (1 + t) ^ 2)) * deriv F (4 * t / (1 + t) ^ 2) -
          a * (a + 1 / 2) * F (4 * t / (1 + t) ^ 2)) := by
      field_simp [h1t_ne]; ring
    rw [hpull, hF_ode, mul_zero]
  have heq := Hypergeometric.eqOn_ordinaryHypergeometric_of_gauss_ode (2 * a) (2 * a - c + 1) hc
    isOpen_Ioo (convex_Ioo _ _).isPreconnected h0U hU_ball hY_an hY0 hY_ode ⟨hv_lo, hv_hi⟩
  have h1v : 0 < 1 + v := (abs_four_mul_div_one_add_sq_lt_one hv_lo hv_hi).1
  have hrpow_mul : (1 + v) ^ (2 * a) * (1 + v) ^ (-2 * a) = 1 := by
    rw [← Real.rpow_add h1v, show 2 * a + -2 * a = 0 by ring, Real.rpow_zero]
  dsimp only [Y, F, qmap] at heq
  calc ordinaryHypergeometric a (a + 1 / 2) c (4 * v / (1 + v) ^ 2)
      = ((1 + v) ^ (2 * a) * (1 + v) ^ (-2 * a)) *
          ordinaryHypergeometric a (a + 1 / 2) c (4 * v / (1 + v) ^ 2) := by rw [hrpow_mul, one_mul]
    _ = (1 + v) ^ (2 * a) * ((1 + v) ^ (-2 * a) *
          ordinaryHypergeometric a (a + 1 / 2) c (4 * v / (1 + v) ^ 2)) := by ring
    _ = (1 + v) ^ (2 * a) * ordinaryHypergeometric (2 * a) (2 * a - c + 1) c v := by rw [heq]

/-- Nonnegative specialization of **Kummer's quadratic transformation**: for `0 ≤ v < 1` and
`c + n ≠ 0` (`∀ n : ℕ`),
`₂F₁(a, a + 1 / 2; c; 4 * v / (1 + v) ^ 2) = (1 + v) ^ (2 * a) * ₂F₁(2 * a, 2 * a - c + 1; c; v)`.
-/
theorem ordinaryHypergeometric_quadratic_kummer_of_nonneg (a : ℝ) {c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v < 1) :
    ordinaryHypergeometric a (a + 1 / 2) c (4 * v / (1 + v) ^ 2) =
      (1 + v) ^ (2 * a) * ordinaryHypergeometric (2 * a) (2 * a - c + 1) c v :=
  ordinaryHypergeometric_quadratic_kummer a hc
    (neg_three_add_two_mul_sqrt_two_lt_zero.trans_le hv0) hv1

end KummerQuadratic

/-! ### 3. Pochhammer Duplication and Symmetric Beta–`₃F₂` Integral -/

section PochhammerAndBeta3F2

/-- **Pochhammer duplication formula**: for every `α : ℝ` and `k : ℕ`,
`(ascPochhammer ℝ (2 * k)).eval α =`
`2 ^ (2 * k) * (ascPochhammer ℝ k).eval (α / 2) * (ascPochhammer ℝ k).eval ((α + 1) / 2)`. -/
theorem ascPochhammer_eval_two_mul (α : ℝ) (k : ℕ) :
    (ascPochhammer ℝ (2 * k)).eval α =
      2 ^ (2 * k) * (ascPochhammer ℝ k).eval (α / 2) *
        (ascPochhammer ℝ k).eval ((α + 1) / 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, ascPochhammer_succ_eval,
      ascPochhammer_succ_eval, ih, pow_add, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
    push_cast
    ring

/-- **Even factorial Pochhammer identity**: for every `k : ℕ`,
`((2 * k)! : ℝ) = 2 ^ (2 * k) * (ascPochhammer ℝ k).eval (1 / 2) * (k !)`. -/
theorem two_mul_factorial_eq_ascPochhammer (k : ℕ) :
    ((2 * k)! : ℝ) = 2 ^ (2 * k) * (ascPochhammer ℝ k).eval (1 / 2) * (k ! : ℝ) := by
  have h := ascPochhammer_eval_two_mul 1 k
  rw [ascPochhammer_eval_one, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, ascPochhammer_eval_one] at h
  exact h

/-- **Even binomial-coefficient Pochhammer ratio**: for every `α : ℝ` and `k : ℕ`,
`(α)_{2k} / (2k)! = ((α / 2)_k * ((α + 1) / 2)_k) / ((1 / 2)_k * k!)`. -/
theorem ascPochhammer_eval_two_mul_div_factorial (α : ℝ) (k : ℕ) :
    (ascPochhammer ℝ (2 * k)).eval α / ((2 * k)! : ℝ) =
      (ascPochhammer ℝ k).eval (α / 2) * (ascPochhammer ℝ k).eval ((α + 1) / 2) /
        ((ascPochhammer ℝ k).eval (1 / 2) * (k ! : ℝ)) := by
  have h2 : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hhalf : (ascPochhammer ℝ k).eval (1 / 2 : ℝ) ≠ 0 :=
    (ascPochhammer_pos k (1 / 2 : ℝ) (by positivity)).ne'
  have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  rw [ascPochhammer_eval_two_mul, two_mul_factorial_eq_ascPochhammer]
  field_simp [h2, hhalf, hfac]

private lemma image_sq_Ioo_zero_one : (fun t : ℝ ↦ t ^ 2) '' Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 := by
  ext s; constructor
  · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
    exact ⟨sq_pos_of_pos ht0, by nlinarith⟩
  · intro ⟨hs0, hs1⟩
    exact ⟨√s, ⟨Real.sqrt_pos.mpr hs0, by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hs0.le hs1⟩,
      Real.sq_sqrt hs0.le⟩

private lemma injOn_sq_Ioo_zero_one : InjOn (fun t : ℝ ↦ t ^ 2) (Ioo (0 : ℝ) 1) :=
  fun _ hx _ hy h ↦ by nlinarith [hx.1, hy.1]

private lemma hasDerivWithinAt_sq_Ioo (t : ℝ) :
    HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * t) (Ioo (0 : ℝ) 1) t :=
  ((hasDerivAt_pow 2 t).congr_deriv
    (show ((2 : ℕ) : ℝ) * t ^ (2 - 1) = 2 * t by push_cast; ring)).hasDerivWithinAt

private lemma abs_deriv_sq_smul_beta_kernel {a b t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    |2 * t| • ((t ^ 2) ^ ((a + 1) / 2 - 1) * (1 - t ^ 2) ^ ((b + 1) - 1)) =
      2 * (|t| ^ a * (1 - t ^ 2) ^ b) := by
  have ht0 : 0 < t := ht.1
  have hpow : t * (t ^ 2) ^ ((a + 1) / 2 - 1) = t ^ a := by
    rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]
    calc t * t ^ ((2 : ℕ) * ((a + 1) / 2 - 1))
        = t ^ (1 : ℝ) * t ^ ((2 : ℕ) * ((a + 1) / 2 - 1)) := by rw [Real.rpow_one]
      _ = t ^ (1 + (2 : ℕ) * ((a + 1) / 2 - 1)) := (Real.rpow_add ht0 _ _).symm
      _ = t ^ a := by congr 1; push_cast; ring
  rw [smul_eq_mul, abs_of_pos (by positivity), abs_of_pos ht0, add_sub_cancel_right]
  linear_combination 2 * (1 - t ^ 2) ^ b * hpow

/-- Interval integrability of the symmetric power-weighted Beta kernel
`t ↦ |t| ^ a * (1 - t ^ 2) ^ b` on `[-1, 1]` for `-1 < a` and `-1 < b`. -/
theorem intervalIntegrable_abs_rpow_mul_one_sub_sq_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    IntervalIntegrable (fun t : ℝ ↦ |t| ^ a * (1 - t ^ 2) ^ b) volume (-1) 1 := by
  let w : ℝ → ℝ := fun t ↦ |t| ^ a * (1 - t ^ 2) ^ b
  have hbeta : IntegrableOn
      (fun s : ℝ ↦ s ^ ((a + 1) / 2 - 1) * (1 - s) ^ ((b + 1) - 1)) (Ioo (0 : ℝ) 1) :=
    TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.mpr ⟨by linarith, by linarith⟩
  have hpull := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ hasDerivWithinAt_sq_Ioo t) injOn_sq_Ioo_zero_one
    (fun s : ℝ ↦ s ^ ((a + 1) / 2 - 1) * (1 - s) ^ ((b + 1) - 1))).mp
      (by rwa [image_sq_Ioo_zero_one])
  have hw_Ioo : IntegrableOn w (Ioo (0 : ℝ) 1) := by
    have h2 : IntegrableOn (fun x ↦ 2⁻¹ * (2 * (|x| ^ a * (1 - x ^ 2) ^ b))) (Ioo (0 : ℝ) 1) :=
      (hpull.congr_fun (fun t ht ↦ abs_deriv_sq_smul_beta_kernel ht)
        measurableSet_Ioo).const_mul (2⁻¹ : ℝ)
    refine h2.congr_fun (fun t _ ↦ ?_) measurableSet_Ioo
    dsimp only [w]; ring
  have hw_pos : IntervalIntegrable w volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mpr hw_Ioo
  have hw_neg : IntervalIntegrable w volume (-1) 0 := by
    have h := (hw_pos.comp_sub_left 0).symm
    simpa only [w, zero_sub, abs_neg, neg_sq, sub_zero] using h
  exact hw_neg.trans hw_pos

private lemma integral_mul_abs_rpow_mul_one_sub_sq_rpow_eq {a b : ℝ} (ha : -1 < a) (hb : -1 < b)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-1 : ℝ) 1)) :
    (∫ t in (-1 : ℝ)..1, g t * |t| ^ a * (1 - t ^ 2) ^ b) =
      ∫ s in (0 : ℝ)..1, ((g (√s) + g (-√s)) / 2) *
        (s ^ ((a + 1) / 2 - 1) * (1 - s) ^ ((b + 1) - 1)) := by
  let w : ℝ → ℝ := fun t ↦ |t| ^ a * (1 - t ^ 2) ^ b
  have hw_all : IntervalIntegrable w volume (-1) 1 :=
    intervalIntegrable_abs_rpow_mul_one_sub_sq_rpow ha hb
  have hgw_all : IntervalIntegrable (fun t ↦ g t * w t) volume (-1) 1 :=
    hw_all.continuousOn_mul (by rwa [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)])
  have hgw_neg : IntervalIntegrable (fun t ↦ g t * w t) volume (-1) 0 :=
    hgw_all.mono_set (uIcc_subset_uIcc left_mem_uIcc (by norm_num [Set.uIcc_of_le]))
  have hgw_pos : IntervalIntegrable (fun t ↦ g t * w t) volume 0 1 :=
    hgw_all.mono_set (uIcc_subset_uIcc (by norm_num [Set.uIcc_of_le]) right_mem_uIcc)
  have hgw_symm : IntervalIntegrable (fun t ↦ g (-t) * w t) volume 0 1 := by
    have h := (hgw_neg.comp_sub_left 0).symm
    simpa only [w, zero_sub, abs_neg, neg_sq, sub_zero, neg_neg] using h
  have hfold_neg : (∫ t in (-1 : ℝ)..0, g t * w t) = ∫ t in (0 : ℝ)..1, g (-t) * w t := by
    simpa only [neg_zero, w, abs_neg, neg_sq] using
      (intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := 1) (fun t ↦ g t * w t)).symm
  have hsplit : (∫ t in (-1 : ℝ)..1, g t * |t| ^ a * (1 - t ^ 2) ^ b) =
      ∫ t in (0 : ℝ)..1, (g t + g (-t)) * w t := by
    have heq : (fun t ↦ g t * |t| ^ a * (1 - t ^ 2) ^ b) = fun t ↦ g t * w t :=
      funext fun _ ↦ mul_assoc _ _ _
    rw [heq, ← intervalIntegral.integral_add_adjacent_intervals hgw_neg hgw_pos, hfold_neg,
      ← intervalIntegral.integral_add hgw_symm hgw_pos]
    exact intervalIntegral.integral_congr fun t _ ↦ by ring
  rw [hsplit]
  let H : ℝ → ℝ := fun s ↦
    ((g (√s) + g (-√s)) / 2) * (s ^ ((a + 1) / 2 - 1) * (1 - s) ^ ((b + 1) - 1))
  have hchg := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
    (fun t _ ↦ hasDerivWithinAt_sq_Ioo t) injOn_sq_Ioo_zero_one H
  rw [image_sq_Ioo_zero_one] at hchg
  rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo, hchg]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  dsimp only [H, w]
  have hker := abs_deriv_sq_smul_beta_kernel (a := a) (b := b) ht
  rw [smul_eq_mul] at hker ⊢
  rw [Real.sqrt_sq ht.1.le]
  linear_combination ((g t + g (-t)) / 2) * hker.symm

/-- **Symmetric power-weighted Beta integral on `[-1, 1]`**: for `-1 < a` and `-1 < b`,
`∫ t in (-1)..1, |t| ^ a * (1 - t ^ 2) ^ b = ProbabilityTheory.beta ((a + 1) / 2) (b + 1)`. -/
theorem integral_abs_rpow_mul_one_sub_sq_rpow {a b : ℝ} (ha : -1 < a) (hb : -1 < b) :
    (∫ t in (-1 : ℝ)..1, |t| ^ a * (1 - t ^ 2) ^ b) =
      ProbabilityTheory.beta ((a + 1) / 2) (b + 1) := by
  have h := integral_mul_abs_rpow_mul_one_sub_sq_rpow_eq ha hb
    (g := fun _ ↦ 1) continuousOn_const
  have h1 : ((1 : ℝ) + 1) / 2 = 1 := by norm_num
  simp only [h1, one_mul] at h
  rw [h, TauCeti.integral_rpow_mul_one_sub_rpow (by linarith) (by linarith)]

private lemma neg_one_pow_mul_ringChoose_neg (α : ℝ) (n : ℕ) :
    (-1 : ℝ) ^ n * Ring.choose (-α) n = (ascPochhammer ℝ n).eval α / (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hprev : (-1 : ℝ) ^ n * Ring.choose (-α) n * (n ! : ℝ) = (ascPochhammer ℝ n).eval α :=
      (eq_div_iff (Nat.cast_ne_zero.mpr n.factorial_ne_zero)).mp ih
    have hchoose : ((n + 1 : ℕ) : ℝ) * Ring.choose (-α) (n + 1) =
        Ring.choose (-α) n * (-α - n) := by
      simpa only [Nat.choose_succ_self_right, Nat.add_sub_cancel_left, Ring.choose_one_right,
        nsmul_eq_mul] using Ring.choose_smul_choose (-α) (Nat.le_add_right n 1)
    rw [eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)), pow_succ,
      ascPochhammer_succ_eval, Nat.factorial_succ, Nat.cast_mul]
    linear_combination (-1 : ℝ) ^ n * (n ! : ℝ) * (-hchoose) + (α + (n : ℝ)) * hprev

private lemma hasSum_one_sub_rpow_neg (α : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun m : ℕ ↦ (ascPochhammer ℝ m).eval α / (m ! : ℝ) * y ^ m) ((1 - y) ^ (-α)) := by
  have hy_ball : -y ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero, abs_neg]
    exact ENNReal.ofReal_lt_one.mpr hy
  have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -α)).hasSum hy_ball
  rw [zero_add, ← sub_eq_add_neg] at h
  refine h.congr_fun fun m ↦ ?_
  simp only [binomialSeries_apply, List.ofFn_const, List.prod_replicate, smul_eq_mul]
  rw [neg_eq_neg_one_mul y, mul_pow, ← mul_assoc, mul_comm (Ring.choose (-α) m),
    neg_one_pow_mul_ringChoose_neg]

private lemma hasSum_even_binomial (α : ℝ) {y : ℝ} (hy : |y| < 1) :
    HasSum (fun k : ℕ ↦ (ascPochhammer ℝ (2 * k)).eval α / ((2 * k)! : ℝ) * (y ^ 2) ^ k)
      (((1 - y) ^ (-α) + (1 + y) ^ (-α)) / 2) := by
  have h1 := hasSum_one_sub_rpow_neg α hy
  have h2 : HasSum (fun m : ℕ ↦ (ascPochhammer ℝ m).eval α / (m ! : ℝ) * (-y) ^ m)
      ((1 + y) ^ (-α)) := by
    simpa [sub_neg_eq_add] using hasSum_one_sub_rpow_neg α (y := -y) (by rwa [abs_neg])
  have havg : HasSum
      (fun m : ℕ ↦ ((ascPochhammer ℝ m).eval α / (m ! : ℝ) * (y ^ m + (-y) ^ m)) / 2)
      (((1 - y) ^ (-α) + (1 + y) ^ (-α)) / 2) :=
    ((h1.add h2).div_const 2).congr_fun fun m ↦ by ring
  have hinj : Function.Injective (fun k : ℕ ↦ 2 * k) := mul_right_injective₀ two_ne_zero
  have hvanish : ∀ m ∉ Set.range (fun k : ℕ ↦ 2 * k),
      ((ascPochhammer ℝ m).eval α / (m ! : ℝ) * (y ^ m + (-y) ^ m)) / 2 = 0 := by
    intro m hm
    have hodd : Odd m := Nat.not_even_iff_odd.mp fun ⟨k, hk⟩ ↦ hm ⟨k, by dsimp only; omega⟩
    rw [hodd.neg_pow, add_neg_cancel, mul_zero, zero_div]
  refine ((hinj.hasSum_iff hvanish).mpr havg).congr_fun fun k ↦ ?_
  dsimp only [Function.comp_apply]
  have hev : (-y) ^ (2 * k) = y ^ (2 * k) := Even.neg_pow ⟨k, by omega⟩ y
  rw [hev, pow_mul]
  ring

private lemma summable_norm_even_binomial (α : ℝ) {u : ℝ} (hu : |u| < 1) :
    Summable (fun k : ℕ ↦ ‖(ascPochhammer ℝ (2 * k)).eval α / ((2 * k)! : ℝ) * (u ^ 2) ^ k‖) := by
  have hrad := TauCeti.one_le_radius_ordinaryHypergeometricSeries ℝ α 1 1
  have hmem : |u| ∈ Metric.eball (0 : ℝ) (ordinaryHypergeometricSeries ℝ α 1 1).radius :=
    Metric.eball_subset_eball hrad (by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs, abs_abs]
      exact ENNReal.ofReal_lt_one.mpr hu)
  have hfull : Summable (fun m : ℕ ↦ ‖(ascPochhammer ℝ m).eval α / (m ! : ℝ) * u ^ m‖) := by
    refine ((ordinaryHypergeometricSeries ℝ α 1 1).summable_norm_apply hmem).congr fun m ↦ ?_
    have hm_pos : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
    simp only [ordinaryHypergeometricSeries_apply_eq, smul_eq_mul, Real.norm_eq_abs,
      ascPochhammer_eval_one, abs_mul, abs_inv, abs_div, abs_pow, abs_abs, abs_of_pos hm_pos]
    field_simp [hm_pos.ne']
  refine (hfull.comp_injective (mul_right_injective₀ two_ne_zero)).congr fun k ↦ ?_
  simp only [Function.comp_apply, pow_mul]

private lemma beta_add_nat_left {p q : ℝ} (hp : 0 < p) (hpq : 0 < p + q) (k : ℕ) :
    ProbabilityTheory.beta (p + k) q =
      (ascPochhammer ℝ k).eval p / (ascPochhammer ℝ k).eval (p + q) *
        ProbabilityTheory.beta p q := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpk : p + (k : ℝ) ≠ 0 := by positivity
    have hpqk : p + (k : ℝ) + q ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hpq_ne : (ascPochhammer ℝ k).eval (p + q) ≠ 0 :=
      (ascPochhammer_pos k (p + q) hpq).ne'
    rw [Nat.cast_succ, ← add_assoc, ProbabilityTheory.beta_add_one_left hpk hpqk, ih,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval,
      show p + q + (k : ℝ) = p + (k : ℝ) + q by ring]
    field_simp [hpqk, hpq_ne]

/-- Interval integrability of `(1 - u * t) ^ (-α) * |t| ^ a * (1 - t ^ 2) ^ b` on `[-1, 1]` for
`-1 < a`, `-1 < b`, `|u| < 1`, and `α : ℝ`. -/
theorem intervalIntegrable_one_sub_mul_rpow_neg_abs_rpow_mul_one_sub_sq_rpow
    {a b u : ℝ} (α : ℝ) (ha : -1 < a) (hb : -1 < b) (hu : |u| < 1) :
    IntervalIntegrable (fun t : ℝ ↦ (1 - u * t) ^ (-α) * |t| ^ a * (1 - t ^ 2) ^ b)
      volume (-1) 1 := by
  have hg : ContinuousOn (fun t : ℝ ↦ (1 - u * t) ^ (-α)) (uIcc (-1 : ℝ) 1) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
    rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at ht
    have hut : |u * t| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg u) (abs_le.mpr ht)).trans_lt hu
    linarith [(abs_lt.mp hut).2]
  exact ((intervalIntegrable_abs_rpow_mul_one_sub_sq_rpow ha hb).continuousOn_mul hg).congr
    fun t _ ↦ by ring

/-- **`HasSum` series representation of the symmetric Beta–`₃F₂` binomial integral**: for
`-1 < a`, `-1 < b`, `|u| < 1`, and `α : ℝ`, the series of `₃F₂` terms multiplied by
`B((a + 1) / 2, b + 1)` converges to
`∫ t in (-1)..1, (1 - u * t) ^ (-α) * |t| ^ a * (1 - t ^ 2) ^ b`. -/
theorem hasSum_integral_one_sub_mul_rpow_neg_abs_rpow
    {a b u : ℝ} (α : ℝ) (ha : -1 < a) (hb : -1 < b) (hu : |u| < 1) :
    HasSum
      (fun k : ℕ ↦ ProbabilityTheory.beta ((a + 1) / 2) (b + 1) *
        Hypergeometric.generalizedCoeff
          ![α / 2, (α + 1) / 2, (a + 1) / 2] ![1 / 2, (a + 3) / 2 + b] (u ^ 2) k)
      (∫ t in (-1 : ℝ)..1, (1 - u * t) ^ (-α) * |t| ^ a * (1 - t ^ 2) ^ b) := by
  have hp : 0 < (a + 1) / 2 := by linarith
  have hq : 0 < b + 1 := by linarith
  have hpq : 0 < (a + 3) / 2 + b := by linarith
  have hg_cont : ContinuousOn (fun t : ℝ ↦ (1 - u * t) ^ (-α)) (Icc (-1 : ℝ) 1) := by
    refine ContinuousOn.rpow_const (by fun_prop) fun t ht ↦ Or.inl ?_
    have hut : |u * t| < 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg u) (abs_le.mpr ht)).trans_lt hu
    linarith [(abs_lt.mp hut).2]
  rw [integral_mul_abs_rpow_mul_one_sub_sq_rpow_eq ha hb hg_cont]
  have hbeta_sum := hasSum_beta_power_series hp hq (summable_norm_even_binomial α hu)
    (f := fun s ↦ (((1 - u * √s) ^ (-α) + (1 + u * √s) ^ (-α)) / 2) *
      (s ^ ((a + 1) / 2 - 1) * (1 - s) ^ ((b + 1) - 1)))
    fun s ⟨hs0, hs1⟩ ↦ by
      have hsqrt1 : √s < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hs0.le hs1
      have hus : |u * √s| < 1 := by
        rw [abs_mul, abs_of_pos (Real.sqrt_pos.mpr hs0)]
        exact (mul_le_of_le_one_right (abs_nonneg u) hsqrt1.le).trans_lt hu
      have hev := (hasSum_even_binomial α hus).mul_right
        (s ^ ((a + 1) / 2 - 1) * (1 - s) ^ ((b + 1) - 1))
      refine hev.congr_fun fun k ↦ ?_
      rw [smul_eq_mul, mul_pow, Real.sq_sqrt hs0.le, mul_pow]
      ring
  have hsimp_neg : ∀ s : ℝ, 1 - u * -√s = 1 + u * √s := fun s ↦ by ring
  simp_rw [hsimp_neg]
  refine hbeta_sum.congr_fun fun k ↦ ?_
  rw [smul_eq_mul, beta_add_nat_left hp (by linarith : 0 < (a + 1) / 2 + (b + 1)) k,
    show (a + 1) / 2 + (b + 1) = (a + 3) / 2 + b by ring,
    ascPochhammer_eval_two_mul_div_factorial, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  have hhalf_ne : (ascPochhammer ℝ k).eval (1 / 2 : ℝ) ≠ 0 :=
    (ascPochhammer_pos k (1 / 2 : ℝ) (by positivity)).ne'
  have hpq_ne : (ascPochhammer ℝ k).eval ((a + 3) / 2 + b) ≠ 0 :=
    (ascPochhammer_pos k ((a + 3) / 2 + b) hpq).ne'
  have hfac_ne : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  field_simp [hhalf_ne, hpq_ne, hfac_ne]

/-- **Symmetric Beta–`₃F₂` binomial integral on `[-1, 1]`**: for `-1 < a`, `-1 < b`, `|u| < 1`,
and `α : ℝ`,
`∫ t in (-1)..1, (1 - u * t) ^ (-α) * |t| ^ a * (1 - t ^ 2) ^ b =`
`B((a + 1) / 2, b + 1) * ₃F₂(α / 2, (α + 1) / 2, (a + 1) / 2; 1 / 2, (a + 3) / 2 + b; u ^ 2)`. -/
theorem integral_one_sub_mul_rpow_neg_abs_rpow_mul_one_sub_sq_rpow
    {a b u : ℝ} (α : ℝ) (ha : -1 < a) (hb : -1 < b) (hu : |u| < 1) :
    (∫ t in (-1 : ℝ)..1, (1 - u * t) ^ (-α) * |t| ^ a * (1 - t ^ 2) ^ b) =
      ProbabilityTheory.beta ((a + 1) / 2) (b + 1) *
        Hypergeometric.generalized
          ![α / 2, (α + 1) / 2, (a + 1) / 2] ![1 / 2, (a + 3) / 2 + b] (u ^ 2) := by
  have hB_pos : 0 < ProbabilityTheory.beta ((a + 1) / 2) (b + 1) :=
    ProbabilityTheory.beta_pos (by linarith) (by linarith)
  have hsum := hasSum_integral_one_sub_mul_rpow_neg_abs_rpow α ha hb hu
  have hcoeff : HasSum
      (fun k : ℕ ↦ Hypergeometric.generalizedCoeff
        ![α / 2, (α + 1) / 2, (a + 1) / 2] ![1 / 2, (a + 3) / 2 + b] (u ^ 2) k)
      ((ProbabilityTheory.beta ((a + 1) / 2) (b + 1))⁻¹ *
        ∫ t in (-1 : ℝ)..1, (1 - u * t) ^ (-α) * |t| ^ a * (1 - t ^ 2) ^ b) :=
    (hsum.mul_left (ProbabilityTheory.beta ((a + 1) / 2) (b + 1))⁻¹).congr_fun fun k ↦
      (inv_mul_cancel_left₀ hB_pos.ne' _).symm
  rw [Hypergeometric.generalized_def, hcoeff.tsum_eq, mul_inv_cancel_left₀ hB_pos.ne']

end PochhammerAndBeta3F2

/-! ### 4. Concrete Evaluations and Non-Resonance Sharpness -/

section Witnesses

/-- Origin sanity check (`v = 0`) for Kummer's quadratic transformation: `0` lies strictly inside
`(-3 + 2 * √2, 1)` and both sides evaluate to `1`. -/
theorem ordinaryHypergeometric_quadratic_kummer_zero (a c : ℝ) :
    (-3 + 2 * √2 < (0 : ℝ) ∧ (0 : ℝ) < 1) ∧
      ordinaryHypergeometric a (a + 1 / 2) c (4 * (0 : ℝ) / (1 + 0) ^ 2) = 1 ∧
      (1 + (0 : ℝ)) ^ (2 * a) * ordinaryHypergeometric (2 * a) (2 * a - c + 1) c 0 = 1 :=
  ⟨⟨neg_three_add_two_mul_sqrt_two_lt_zero, zero_lt_one⟩,
    by simp [ordinaryHypergeometric_zero],
    by simp [ordinaryHypergeometric_zero]⟩

/-- Closed-form evaluation of a non-terminating hypergeometric series via Kummer's quadratic
transformation at `(a, c, v) = (1 / 2, 2, 1 / 2)`:
`ordinaryHypergeometric (1 / 2) 1 2 (8 / 9) = 3 / 2`. -/
theorem ordinaryHypergeometric_half_one_two_eight_ninths :
    ordinaryHypergeometric (1 / 2 : ℝ) 1 2 (8 / 9 : ℝ) = 3 / 2 := by
  have hc : ∀ n : ℕ, (2 : ℝ) + (n : ℝ) ≠ 0 := fun n ↦ by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hk := ordinaryHypergeometric_quadratic_kummer_of_nonneg (1 / 2 : ℝ) hc
    (v := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have harg : (4 * (1 / 2 : ℝ) / (1 + 1 / 2) ^ 2) = 8 / 9 := by norm_num
  have hb1 : (1 / 2 : ℝ) + 1 / 2 = 1 := by norm_num
  have ha2 : 2 * (1 / 2 : ℝ) = 1 := by norm_num
  have hb2 : 2 * (1 / 2 : ℝ) - 2 + 1 = 0 := by norm_num
  have hzero_param : ordinaryHypergeometric (1 : ℝ) 0 2 (1 / 2 : ℝ) = 1 := by
    rw [ordinaryHypergeometric_eq_tsum]; dsimp only
    rw [tsum_eq_single 0]
    · simp
    · intro n hn
      simp [ascPochhammer_ne_zero_eval_zero ℝ hn]
  rw [harg, hb1, hb2, ha2, hzero_param, Real.rpow_one] at hk
  rw [hk]; norm_num

/-- Origin specialization (`u = 0`) of
`Real.integral_one_sub_mul_rpow_neg_abs_rpow_mul_one_sub_sq_rpow` recovering
`B((a + 1) / 2, b + 1)`. -/
theorem integral_one_sub_mul_rpow_neg_abs_rpow_zero {a b : ℝ} (α : ℝ) (ha : -1 < a) (hb : -1 < b) :
    (∫ t in (-1 : ℝ)..1, (1 - (0 : ℝ) * t) ^ (-α) * |t| ^ a * (1 - t ^ 2) ^ b) =
      ProbabilityTheory.beta ((a + 1) / 2) (b + 1) := by
  rw [integral_one_sub_mul_rpow_neg_abs_rpow_mul_one_sub_sq_rpow α ha hb (by simp)]
  simp

/-- Concrete nonzero-parameter evaluation of the Beta–`₃F₂` integral at
`(a, b, α, u) = (0, 0, -2, 1 / 2)`:
`∫ t in (-1)..1, (1 - (1 / 2) * t) ^ 2 * |t| ^ 0 * (1 - t ^ 2) ^ 0 = 13 / 6`. -/
theorem integral_one_sub_half_mul_sq :
    (∫ t in (-1 : ℝ)..1, (1 - (1 / 2 : ℝ) * t) ^ (2 : ℝ) * |t| ^ (0 : ℝ) * (1 - t ^ 2) ^ (0 : ℝ)) =
      13 / 6 := by
  have h := integral_one_sub_mul_rpow_neg_abs_rpow_mul_one_sub_sq_rpow (-2 : ℝ)
    (a := 0) (b := 0) (u := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  rw [neg_neg] at h
  rw [h]
  have hterm : Hypergeometric.generalized
      ![(-2 : ℝ) / 2, ((-2 : ℝ) + 1) / 2, ((0 : ℝ) + 1) / 2]
      ![(1 / 2 : ℝ), ((0 : ℝ) + 3) / 2 + 0] ((1 / 2 : ℝ) ^ 2) =
      Hypergeometric.terminatingGeneralized 1
        ![(-2 : ℝ) / 2, ((-2 : ℝ) + 1) / 2, ((0 : ℝ) + 1) / 2]
        ![(1 / 2 : ℝ), ((0 : ℝ) + 3) / 2 + 0] ((1 / 2 : ℝ) ^ 2) :=
    (Hypergeometric.terminatingGeneralized_eq_generalized (m := 1) (i₀ := 0) _ _ (by norm_num)).symm
  have hbeta : ProbabilityTheory.beta (((0 : ℝ) + 1) / 2) (0 + 1) = 2 := by
    rw [zero_add, ProbabilityTheory.beta_one_right (by positivity)]
    norm_num
  rw [hterm, hbeta, Hypergeometric.terminatingGeneralized_def, sum_range_succ, sum_range_one,
    Hypergeometric.generalizedCoeff_zero, Hypergeometric.generalizedCoeff_def,
    Fin.prod_univ_three, Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    ascPochhammer_one, eval_X, pow_one, Nat.factorial_one, Nat.cast_one, one_mul]
  norm_num

end Witnesses

end Real

namespace Hypergeometric

/-- **Sharpness of lower-parameter non-resonance in `eventuallyEq_zero_of_gauss_ode`**: at the
resonant parameter tuple `(a, b, c) = (-1, 0, 0)` (where `c + 0 = 0`), the analytic function
`y(x) = x` satisfies `y 0 = 0` and Gauss's hypergeometric ODE for every `x : ℝ`, yet `y` is not
eventually zero near `0`. -/
theorem gauss_ode_resonant_counterexample :
    AnalyticAt ℝ (fun x : ℝ ↦ x) 0 ∧
      (fun x : ℝ ↦ x) 0 = 0 ∧
      (∀ x : ℝ,
        x * (1 - x) * deriv (deriv (fun t : ℝ ↦ t)) x +
          ((0 : ℝ) - ((-1 : ℝ) + 0 + 1) * x) * deriv (fun t : ℝ ↦ t) x -
          (-1 : ℝ) * 0 * (fun t : ℝ ↦ t) x = 0) ∧
      ¬ ((fun x : ℝ ↦ x) =ᶠ[𝓝 (0 : ℝ)] 0) := by
  refine ⟨analyticAt_id, rfl, fun x ↦ ?_, ?_⟩
  · have hd1 : deriv (fun t : ℝ ↦ t) = fun _ ↦ (1 : ℝ) := deriv_id''
    rw [hd1, deriv_const]
    ring
  · intro hev
    obtain ⟨ε, hε, hsub⟩ := Metric.eventually_nhds_iff.mp hev
    have hmem : dist (ε / 2) (0 : ℝ) < ε := by
      rw [dist_zero_right, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have hzero : ε / 2 = 0 := hsub hmem
    linarith

end Hypergeometric

end
