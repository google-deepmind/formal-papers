module

public import PaperLib.Analysis.SpecialFunctions.ComplexDilogarithm
public import PaperLib.Analysis.SpecialFunctions.RogersDilogarithm.Basic

import PaperLib.Analysis.SpecialFunctions.RogersDilogarithm.Series
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# The Real Rogers Dilogarithm and Five-Term Functional Equations

This module establishes the holomorphic five-term functional equation for the principal complex
dilogarithm `TauCeti.Polylog.polylog 2` on the open unit polydisk and develops the real analytic
and functional-equation theory of `Real.rogersDilog`, the analytic extension of the canonical real
Rogers dilogarithm `Real.rogersDilogarithm` to $(-\infty, 1]$:
* the holomorphic five-term functional equation for $\mathrm{Li}_2(x) + \mathrm{Li}_2(y)$ on
  $\{(x, y) \in \mathbb{C}^2 : \|x\| < 1,\ \|y\| < 1\}$;
* `Real.rogersDilog x = (TauCeti.Polylog.polylog 2 (x : ℂ)).re + (1/2) * log x * log (1 - x)`,
  its real closed-interval power-series connection on $[-1, 1]$, its agreement
  `Real.rogersDilog_eq_rogersDilogarithm` with `Real.rogersDilogarithm` on $[-1, 1]$, and exact
  values at $0$, $1$, and $-1$;
* differentiability on $(-\infty, 1) \setminus \{0\}$ with strictly positive derivative
  $\mathrm{L}'(x) = -\frac{\log(1 - x)}{2x} - \frac{\log|x|}{2(1 - x)} > 0$, continuity and strict
  monotonicity on $(-\infty, 1]$, and strict sign consequences on $(-\infty, 0)$ and $(0, 1]$;
* Euler's reflection identity on $[0, 1]$, Landen's transformation on $(-\infty, 1)$, and the
  duplication identity on $(-1, 1]$;
* Rogers' five-term functional equation on $\{(x, y) \in [0, 1]^2 : x y < 1\}$, its
  cleared-denominator form, boundary sharpness at $(1, 1)$, and classical evaluations at $1/2$,
  $(\sqrt{5} - 1)/2$, and $(3 - \sqrt{5})/2$ factored onto `Real.rogersDilogarithm`.

## Main declarations

* `TauCeti.Polylog.polylog_two_five_term`
* `Real.rogersDilog`, `Real.rogersDilog_def`, `Real.hasSum_polylog_two_ofReal_re`,
  `Real.rogersDilog_eq_rogersDilogarithm`, `Real.rogersDilog_zero`, `Real.rogersDilog_one`,
  `Real.rogersDilog_neg_one`
* `Real.hasDerivAt_rogersDilog`, `Real.deriv_rogersDilog_pos`,
  `Real.continuousOn_rogersDilog_Iic`, `Real.strictMonoOn_rogersDilog_Iic`,
  `Real.rogersDilog_pos`, `Real.rogersDilog_nonneg`, `Real.rogersDilog_neg`
* `Real.rogersDilog_add_rogersDilog_one_sub`, `Real.rogersDilog_one_sub`,
  `Real.rogersDilog_div_sub_one`, `Real.rogersDilog_neg_eq`, `Real.rogersDilog_sq`,
  `Real.rogersDilog_sq_of_eq`
* `Real.rogersDilog_five_term`, `Real.rogersDilog_five_term_of_eq`,
  `Real.rogersDilog_five_term_ne_at_one_one`
* `Real.rogersDilog_one_half`, `Real.rogersDilog_inv_goldenRatio`,
  `Real.rogersDilog_sq_inv_goldenRatio`

## References

* Cetin Hakimoglu-Brown, *On a conjecture due to Kanade related to Nahm sums*, arXiv:2603.00836
  (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### Holomorphic Five-Term Functional Equation for the Complex Dilogarithm -/

namespace TauCeti.Polylog

open Complex Set

private lemma re_one_sub_pos_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 0 < (1 - z).re := by
  have hle : z.re ≤ ‖z‖ := (le_abs_self z.re).trans (Complex.abs_re_le_norm z)
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma one_sub_mem_slitPlane_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) :
    1 - z ∈ Complex.slitPlane :=
  Or.inl (re_one_sub_pos_of_norm_lt_one hz)

private lemma one_sub_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : 1 - z ≠ 0 :=
  Complex.slitPlane_ne_zero (one_sub_mem_slitPlane_of_norm_lt_one hz)

private lemma div_mem_slitPlane_and_log_sub {a b : ℂ} (ha : 0 < a.re) (hb : 0 < b.re) :
    a / b ∈ Complex.slitPlane ∧ Complex.log (a / b) = Complex.log a - Complex.log b := by
  have ha_slit : a ∈ Complex.slitPlane := Or.inl ha
  have hb_slit : b ∈ Complex.slitPlane := Or.inl hb
  have ha0 : a ≠ 0 := Complex.slitPlane_ne_zero ha_slit
  have hb0 : b ≠ 0 := Complex.slitPlane_ne_zero hb_slit
  have hbinv_re : 0 < b⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hb (Complex.normSq_pos.mpr hb0)
  have hbinv0 : b⁻¹ ≠ 0 := inv_ne_zero hb0
  have ha_arg : |Complex.arg a| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl ha)
  have hbinv_arg : |Complex.arg b⁻¹| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hbinv_re)
  rw [abs_lt] at ha_arg hbinv_arg
  have hsum_mem : Complex.arg a + Complex.arg b⁻¹ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨by linarith, by linarith⟩
  have harg_add : Complex.arg (a * b⁻¹) = Complex.arg a + Complex.arg b⁻¹ :=
    Complex.arg_mul ha0 hbinv0 hsum_mem
  have hdiv_slit : a / b ∈ Complex.slitPlane := by
    rw [div_eq_mul_inv, Complex.mem_slitPlane_iff_arg]
    refine ⟨?_, mul_ne_zero ha0 hbinv0⟩
    rw [harg_add]
    linarith
  refine ⟨hdiv_slit, ?_⟩
  rw [div_eq_mul_inv, Complex.log_mul ha0 hbinv0 hsum_mem,
    Complex.log_inv b (Complex.slitPlane_arg_ne_pi hb_slit), sub_eq_add_neg]

private lemma polylog_two_five_term_slit_and_log {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    1 - x * (1 - y) / (1 - x * y) ∈ Complex.slitPlane ∧
      Complex.log (1 - x * (1 - y) / (1 - x * y)) =
        Complex.log (1 - x) - Complex.log (1 - x * y) := by
  have hxy : ‖x * y‖ < 1 := by
    rw [norm_mul]
    calc ‖x‖ * ‖y‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hy.le (norm_nonneg x)
      _ < 1 := by linarith
  have h1xy0 : 1 - x * y ≠ 0 := one_sub_ne_zero_of_norm_lt_one hxy
  have hrew : 1 - x * (1 - y) / (1 - x * y) = (1 - x) / (1 - x * y) := by
    field_simp [h1xy0]; ring
  rw [hrew]
  exact div_mem_slitPlane_and_log_sub (re_one_sub_pos_of_norm_lt_one hx)
    (re_one_sub_pos_of_norm_lt_one hxy)

private lemma hasDerivAt_five_term_u {x y : ℂ} (h1xy0 : 1 - x * y ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ x * (1 - w) / (1 - x * w)) (x * (x - 1) / (1 - x * y) ^ 2) y := by
  have hnum : HasDerivAt (fun w : ℂ ↦ x * (1 - w)) (-x) y :=
    (((hasDerivAt_id y).const_sub (1 : ℂ)).const_mul x).congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - x * w) (-x) y :=
    (((hasDerivAt_id y).const_mul x).const_sub (1 : ℂ)).congr_deriv (by ring)
  refine (hnum.div hden h1xy0).congr_deriv ?_
  have h1yx0 : 1 - y * x ≠ 0 := by rwa [mul_comm]
  field_simp; ring

private lemma hasDerivAt_five_term_v {x y : ℂ} (h1xy0 : 1 - x * y ≠ 0) :
    HasDerivAt (fun w : ℂ ↦ w * (1 - x) / (1 - x * w)) ((1 - x) / (1 - x * y) ^ 2) y := by
  have hnum : HasDerivAt (fun w : ℂ ↦ w * (1 - x)) (1 - x) y :=
    ((hasDerivAt_id y).mul_const (1 - x)).congr_deriv (by ring)
  have hden : HasDerivAt (fun w : ℂ ↦ 1 - x * w) (-x) y :=
    (((hasDerivAt_id y).const_mul x).const_sub (1 : ℂ)).congr_deriv (by ring)
  refine (hnum.div hden h1xy0).congr_deriv ?_
  have h1yx0 : 1 - y * x ≠ 0 := by rwa [mul_comm]
  field_simp; ring

/-- Holomorphic five-term functional equation for the principal complex dilogarithm on the open
unit polydisk $\{(x, y) \in \mathbb{C}^2 : \|x\| < 1,\ \|y\| < 1\}$:
$$\mathrm{Li}_2(x) + \mathrm{Li}_2(y) = \mathrm{Li}_2(x y) +
\mathrm{Li}_2\!\left(\frac{x(1 - y)}{1 - x y}\right) +
\mathrm{Li}_2\!\left(\frac{y(1 - x)}{1 - x y}\right) +
\bigl(\log(1 - x) - \log(1 - x y)\bigr)\bigl(\log(1 - y) - \log(1 - x y)\bigr).$$ -/
theorem polylog_two_five_term {x y : ℂ} (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) :
    polylog 2 x + polylog 2 y =
      polylog 2 (x * y) + polylog 2 (x * (1 - y) / (1 - x * y)) +
        polylog 2 (y * (1 - x) / (1 - x * y)) +
        (Complex.log (1 - x) - Complex.log (1 - x * y)) *
          (Complex.log (1 - y) - Complex.log (1 - x * y)) := by
  by_cases hx0 : x = 0
  · subst hx0; simp
  let F : ℂ → ℂ := fun w ↦
    polylog 2 x + polylog 2 w - polylog 2 (x * w) -
      polylog 2 (x * (1 - w) / (1 - x * w)) - polylog 2 (w * (1 - x) / (1 - x * w)) -
      (Complex.log (1 - x) - Complex.log (1 - x * w)) *
        (Complex.log (1 - w) - Complex.log (1 - x * w))
  have hF_deriv : ∀ w ∈ Metric.ball (0 : ℂ) 1, HasDerivAt F 0 w := by
    intro w hw
    have hw_lt : ‖w‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hxw_lt : ‖x * w‖ < 1 := by
      rw [norm_mul]
      calc ‖x‖ * ‖w‖ ≤ ‖x‖ * 1 := mul_le_mul_of_nonneg_left hw_lt.le (norm_nonneg x)
        _ < 1 := by linarith
    have h1x_slit := one_sub_mem_slitPlane_of_norm_lt_one hx
    have h1w_slit := one_sub_mem_slitPlane_of_norm_lt_one hw_lt
    have h1xw_slit := one_sub_mem_slitPlane_of_norm_lt_one hxw_lt
    have h1x0 := Complex.slitPlane_ne_zero h1x_slit
    have h1w0 := Complex.slitPlane_ne_zero h1w_slit
    have h1xw0 := Complex.slitPlane_ne_zero h1xw_slit
    obtain ⟨hu_slit, hu_log⟩ := polylog_two_five_term_slit_and_log hx hw_lt
    obtain ⟨hv_slit_sym, hv_log_sym⟩ := polylog_two_five_term_slit_and_log hw_lt hx
    have hv_slit : 1 - w * (1 - x) / (1 - x * w) ∈ Complex.slitPlane := by
      simpa only [mul_comm x w] using hv_slit_sym
    have hv_log : Complex.log (1 - w * (1 - x) / (1 - x * w)) =
        Complex.log (1 - w) - Complex.log (1 - x * w) := by
      simpa only [mul_comm x w] using hv_log_sym
    have hu0 : x * (1 - w) / (1 - x * w) ≠ 0 :=
      div_ne_zero (mul_ne_zero hx0 h1w0) h1xw0
    have hd_u := (hasDerivAt_polylog_two hu_slit hu0).comp w (hasDerivAt_five_term_u h1xw0)
    have hd_log_w : HasDerivAt (fun z : ℂ ↦ Complex.log (1 - z)) (-1 / (1 - w)) w :=
      ((hasDerivAt_id w).const_sub (1 : ℂ)).clog h1w_slit
    have hd_log_xw : HasDerivAt (fun z : ℂ ↦ Complex.log (1 - x * z)) (-x / (1 - x * w)) w := by
      have hlin : HasDerivAt (fun z : ℂ ↦ 1 - x * z) (-x) w :=
        (((hasDerivAt_id w).const_mul x).const_sub (1 : ℂ)).congr_deriv (by ring)
      exact hlin.clog h1xw_slit
    have hd_A : HasDerivAt (fun z : ℂ ↦ Complex.log (1 - x) - Complex.log (1 - x * z))
        (x / (1 - x * w)) w :=
      (hd_log_xw.const_sub (Complex.log (1 - x))).congr_deriv (by ring)
    have hd_B : HasDerivAt (fun z : ℂ ↦ Complex.log (1 - z) - Complex.log (1 - x * z))
        (-1 / (1 - w) - (-x / (1 - x * w))) w := hd_log_w.sub hd_log_xw
    have hd_prod := hd_A.mul hd_B
    by_cases hw0 : w = 0
    · subst hw0
      have hd_x_add_w : HasDerivAt (fun z : ℂ ↦ polylog 2 x + polylog 2 z) 1 0 :=
        hasDerivAt_polylog_two_zero.const_add (polylog 2 x)
      have hd_xw : HasDerivAt (fun z : ℂ ↦ polylog 2 (x * z)) (1 * x) 0 := by
        have hx0_mul : x * (0 : ℂ) = 0 := mul_zero x
        exact (hx0_mul.symm ▸ hasDerivAt_polylog_two_zero).comp (0 : ℂ)
          (((hasDerivAt_id (0 : ℂ)).const_mul x).congr_deriv (mul_one x))
      have hd_v : HasDerivAt (fun z : ℂ ↦ polylog 2 (z * (1 - x) / (1 - x * z)))
          (1 * ((1 - x) / (1 - x * 0) ^ 2)) 0 := by
        have hv0 : (0 : ℂ) * (1 - x) / (1 - x * 0) = 0 := by simp
        exact (hv0.symm ▸ hasDerivAt_polylog_two_zero).comp (0 : ℂ) (hasDerivAt_five_term_v h1xw0)
      refine ((((hd_x_add_w.sub hd_xw).sub hd_u).sub hd_v).sub hd_prod).congr_deriv ?_
      rw [hu_log]
      simp only [mul_zero, sub_zero, Complex.log_one, div_one, one_pow, mul_one]
      field_simp; ring
    · have hd_x_add_w : HasDerivAt (fun z : ℂ ↦ polylog 2 x + polylog 2 z)
          (-Complex.log (1 - w) / w) w :=
        (hasDerivAt_polylog_two h1w_slit hw0).const_add (polylog 2 x)
      have hd_xw : HasDerivAt (fun z : ℂ ↦ polylog 2 (x * z))
          ((-Complex.log (1 - x * w) / (x * w)) * x) w :=
        (hasDerivAt_polylog_two h1xw_slit (mul_ne_zero hx0 hw0)).comp w
          (((hasDerivAt_id w).const_mul x).congr_deriv (mul_one x))
      have hv0 : w * (1 - x) / (1 - x * w) ≠ 0 :=
        div_ne_zero (mul_ne_zero hw0 h1x0) h1xw0
      have hd_v := (hasDerivAt_polylog_two hv_slit hv0).comp w (hasDerivAt_five_term_v h1xw0)
      have h1wx0 : 1 - w * x ≠ 0 := by rwa [mul_comm]
      refine ((((hd_x_add_w.sub hd_xw).sub hd_u).sub hd_v).sub hd_prod).congr_deriv ?_
      rw [hu_log, hv_log]
      field_simp; ring
  have hconst : F y = F 0 :=
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball (0 : ℂ) 1).isPreconnected
      (fun w hw ↦ (hF_deriv w hw).differentiableAt.differentiableWithinAt)
      (fun w hw ↦ (hF_deriv w hw).deriv)
      (by simpa [Metric.mem_ball, dist_zero_right] using hy)
      (Metric.mem_ball_self zero_lt_one)
  have hF0 : F 0 = 0 := by simp [F]
  rw [hF0] at hconst
  dsimp only [F] at hconst
  linear_combination hconst

end TauCeti.Polylog

/-! ### The Real Rogers Dilogarithm, Calculus, Functional Equations, and Special Values -/

namespace Real

open Filter Set TauCeti.Polylog
open scoped Topology

/-- The unnormalized real Rogers dilogarithm
$\mathrm{L}(x) = \mathrm{Re}\,\mathrm{Li}_2(x) + \frac{1}{2}\log|x|\,\log|1 - x|$, satisfying
$\mathrm{L}(x) = \mathrm{Re}\,\mathrm{Li}_2(x) + \frac{1}{2}\log|x|\,\log(1 - x)$ on $(-\infty, 1]$
with $\mathrm{L}(0) = 0$ and $\mathrm{L}(1) = \pi^2 / 6$. -/
noncomputable def rogersDilog (x : ℝ) : ℝ :=
  (TauCeti.Polylog.polylog 2 (x : ℂ)).re + (1 / 2 : ℝ) * Real.log x * Real.log (1 - x)

/-- Definitional unfolding of `Real.rogersDilog`. -/
theorem rogersDilog_def (x : ℝ) :
    rogersDilog x =
      (TauCeti.Polylog.polylog 2 (x : ℂ)).re + (1 / 2 : ℝ) * Real.log x * Real.log (1 - x) := by
  rfl

/-- Real power-series expansion of $\mathrm{Re}\,\mathrm{Li}_2(x)$ on $[-1, 1]$:
$\sum_{n=0}^{\infty} \frac{x^{n+1}}{(n + 1)^2} = \mathrm{Re}\,\mathrm{Li}_2(x)$. -/
theorem hasSum_polylog_two_ofReal_re {x : ℝ} (hx : |x| ≤ 1) :
    HasSum (fun n : ℕ ↦ x ^ (n + 1) / ((n + 1 : ℝ) ^ 2))
      (TauCeti.Polylog.polylog 2 (x : ℂ)).re := by
  have hz : ‖(x : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hx
  have hre := Complex.reCLM.hasSum (hasSum_polylog_two hz)
  refine hre.congr_fun fun n ↦ ?_
  have hcast : ((x : ℂ) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)) =
      ((x ^ (n + 1) / ((n + 1 : ℝ) ^ 2) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.reCLM_apply, Complex.ofReal_re]

/-- On $[-1, 1]$, `Real.rogersDilog` agrees with the canonical power-series Rogers
dilogarithm `Real.rogersDilogarithm`. -/
theorem rogersDilog_eq_rogersDilogarithm {x : ℝ} (hx : |x| ≤ 1) :
    rogersDilog x = rogersDilogarithm x := by
  have hsum_re := hasSum_polylog_two_ofReal_re hx
  have hsum_mz := MultipleZeta.hasSum_polylog_of_abs_le_one le_rfl hx
  rw [rogersDilog_def, rogersDilogarithm_def, hsum_re.unique hsum_mz]

/-- The Rogers dilogarithm vanishes at $0$: $\mathrm{L}(0) = 0$. -/
@[simp, grind =]
theorem rogersDilog_zero : rogersDilog 0 = 0 := by
  rw [rogersDilog_eq_rogersDilogarithm (by norm_num), rogersDilogarithm_zero]

/-- Basel evaluation of the Rogers dilogarithm: $\mathrm{L}(1) = \pi^2 / 6$. -/
@[simp, grind =]
theorem rogersDilog_one : rogersDilog 1 = π ^ 2 / 6 := by
  rw [rogersDilog_eq_rogersDilogarithm (by norm_num), rogersDilogarithm_one]

/-- Alternating Basel evaluation of the Rogers dilogarithm: $\mathrm{L}(-1) = -\pi^2 / 12$. -/
@[simp, grind =]
theorem rogersDilog_neg_one : rogersDilog (-1) = -(π ^ 2 / 12) := by
  rw [rogersDilog, Complex.ofReal_neg, Complex.ofReal_one, polylog_two_neg_one, Real.log_neg_eq_log,
    Real.log_one, mul_zero, zero_mul, add_zero]
  have hcast : -(π ^ 2 / 12 : ℂ) = ((-(π ^ 2 / 12) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-! #### Derivative, Continuity, Strict Monotonicity, and Sign on $(-\infty, 1]$ -/

/-- Derivative of the real Rogers dilogarithm on $(-\infty, 1) \setminus \{0\}$:
$\mathrm{L}'(x) = -\frac{\log(1 - x)}{2x} - \frac{\log|x|}{2(1 - x)}$. -/
theorem hasDerivAt_rogersDilog {x : ℝ} (hx1 : x < 1) (hx0 : x ≠ 0) :
    HasDerivAt rogersDilog (-Real.log (1 - x) / (2 * x) - Real.log x / (2 * (1 - x))) x := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
  have h1x_slit : 1 - (x : ℂ) ∈ Complex.slitPlane :=
    Or.inl (by simp only [Complex.sub_re, Complex.one_re, Complex.ofReal_re]; exact h1x_pos)
  have hxC0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx0
  have hd_polyC : HasDerivAt (fun t : ℝ ↦ polylog 2 (t : ℂ))
      (-Complex.log (1 - (x : ℂ)) / (x : ℂ)) x := by
    have h := ((hasDerivAt_polylog_two h1x_slit hxC0).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt
      x (Complex.ofRealCLM.hasDerivAt)
    simpa [Function.comp_def] using h
  have hd_re : HasDerivAt (fun t : ℝ ↦ (polylog 2 (t : ℂ)).re) (-Real.log (1 - x) / x) x := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd_polyC
    have hval : (-Complex.log (1 - (x : ℂ)) / (x : ℂ)).re = -Real.log (1 - x) / x := by
      rw [show 1 - (x : ℂ) = ((1 - x : ℝ) : ℂ) by push_cast; rfl,
        ← Complex.ofReal_log h1x_pos.le]
      have hcast : (-(Real.log (1 - x) : ℂ) / (x : ℂ)) =
          ((-Real.log (1 - x) / x : ℝ) : ℂ) := by push_cast; rfl
      rw [hcast, Complex.ofReal_re]
    simpa [Function.comp_def, hval] using h
  have hd_log1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
  have hd_log2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1 / (1 - x)) x :=
    ((hasDerivAt_id x).const_sub (1 : ℝ)).log h1x_pos.ne'
  have hd_corr : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t * Real.log (1 - t))
      ((1 / 2 : ℝ) * x⁻¹ * Real.log (1 - x) +
        (1 / 2 : ℝ) * Real.log x * (-1 / (1 - x))) x :=
    ((hd_log1.const_mul (1 / 2 : ℝ)).mul hd_log2).congr_deriv (by ring)
  refine (hd_re.add hd_corr).congr_deriv ?_
  have h1x_ne : 1 - x ≠ 0 := h1x_pos.ne'
  field_simp; ring

private lemma continuousAt_log_mul_log_one_sub_zero :
    ContinuousAt (fun t : ℝ ↦ Real.log t * Real.log (1 - t)) 0 := by
  rw [continuousAt_iff_punctured_nhds, Real.log_zero, zero_mul]
  have hmul : Tendsto (fun t : ℝ ↦ t * Real.log t) (𝓝[≠] 0) (𝓝 0) := by
    have h := Real.continuous_mul_log.continuousAt (x := 0)
    rw [ContinuousAt, zero_mul] at h
    exact h.mono_left nhdsWithin_le_nhds
  have hslope : Tendsto (fun t : ℝ ↦ Real.log (1 - t) / t) (𝓝[≠] 0) (𝓝 (-1)) := by
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.log (1 - t)) (-1) 0 :=
      (((hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)).log (by norm_num)).congr_deriv (by norm_num)
    refine (hasDerivAt_iff_tendsto_slope_zero.mp hderiv).congr fun t ↦ ?_
    simp [div_eq_inv_mul]
  have hprod : Tendsto (fun t : ℝ ↦ (t * Real.log t) * (Real.log (1 - t) / t))
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_mul] using hmul.mul hslope
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0 : t ≠ 0 := Set.mem_compl_singleton_iff.mp ht
  field_simp

private lemma continuousAt_rogersDilog_zero : ContinuousAt rogersDilog 0 := by
  have h1 : ContinuousAt (fun t : ℝ ↦ (polylog 2 (t : ℂ)).re) 0 := by
    have h0 : ContinuousAt (polylog 2) (0 : ℂ) :=
      continuousOn_polylog_two_closedBall.continuousAt (Metric.closedBall_mem_nhds 0 zero_lt_one)
    rw [← Complex.ofReal_zero] at h0
    exact Complex.continuous_re.continuousAt.comp
      (h0.comp Complex.continuous_ofReal.continuousAt)
  have h2 : ContinuousAt (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.log t * Real.log (1 - t)) 0 :=
    ((continuousAt_const (y := (1 / 2 : ℝ))).mul continuousAt_log_mul_log_one_sub_zero).congr
      (Eventually.of_forall fun _ ↦ (mul_assoc _ _ _).symm)
  exact h1.add h2

/-- The Rogers dilogarithm is continuous on $(-\infty, 1]$. -/
theorem continuousOn_rogersDilog_Iic : ContinuousOn rogersDilog (Set.Iic 1) := by
  intro x hx
  rcases eq_or_lt_of_le hx with rfl | hx1
  · have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[≤] (1 : ℝ) := by
      rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
      exact ⟨Set.Ioi 0, Ioi_mem_nhds zero_lt_one, fun t ht ↦ ⟨ht.1.le, ht.2⟩⟩
    have hcont : ContinuousWithinAt rogersDilogarithm (Set.Iic 1) 1 :=
      (continuousOn_rogersDilogarithm 1 ⟨zero_le_one, le_rfl⟩).mono_of_mem_nhdsWithin hmem
    refine hcont.congr_of_eventuallyEq ?_ (rogersDilog_eq_rogersDilogarithm (by norm_num))
    filter_upwards [hmem] with t ht
    exact rogersDilog_eq_rogersDilogarithm (abs_le.mpr ⟨by linarith [ht.1], ht.2⟩)
  · by_cases hx0 : x = 0
    · subst hx0; exact continuousAt_rogersDilog_zero.continuousWithinAt
    · exact (hasDerivAt_rogersDilog hx1 hx0).continuousAt.continuousWithinAt

/-- Strict positivity of the derivative of the Rogers dilogarithm on $(-\infty, 1) \setminus \{0\}$:
$-\frac{\log(1 - x)}{2x} - \frac{\log|x|}{2(1 - x)} > 0$. -/
theorem deriv_rogersDilog_pos {x : ℝ} (hx1 : x < 1) (hx0 : x ≠ 0) :
    0 < -Real.log (1 - x) / (2 * x) - Real.log x / (2 * (1 - x)) := by
  rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
  · set t : ℝ := -x
    have ht : 0 < t := neg_pos.mpr hx_neg
    have h1t : 0 < 1 + t := by linarith
    have hx_eq : x = -t := by ring
    have hrew : -Real.log (1 - x) / (2 * x) - Real.log x / (2 * (1 - x)) =
        (Real.log (1 + t) + t * (Real.log (1 + t) - Real.log t)) / (2 * t * (1 + t)) := by
      rw [hx_eq, sub_neg_eq_add, Real.log_neg_eq_log]
      field_simp [ht.ne', h1t.ne']; ring
    rw [hrew]
    have hlog1t : 0 < Real.log (1 + t) := Real.log_pos (by linarith)
    have hlog_lt : Real.log t < Real.log (1 + t) := Real.log_lt_log ht (by linarith)
    exact div_pos (by nlinarith) (by positivity)
  · have h1x_pos : 0 < 1 - x := sub_pos.mpr hx1
    have hlog1 : Real.log (1 - x) < 0 := Real.log_neg h1x_pos (by linarith)
    have hlog2 : Real.log x < 0 := Real.log_neg hx_pos hx1
    have hterm1 : 0 < -Real.log (1 - x) / (2 * x) :=
      div_pos (neg_pos.mpr hlog1) (by positivity)
    have hterm2 : Real.log x / (2 * (1 - x)) < 0 :=
      div_neg_of_neg_of_pos hlog2 (by positivity)
    linarith

/-- The Rogers dilogarithm is strictly increasing on $(-\infty, 1]$. -/
theorem strictMonoOn_rogersDilog_Iic : StrictMonoOn rogersDilog (Set.Iic 1) := by
  have hneg : StrictMonoOn rogersDilog (Set.Iic 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Iic 0)
      (continuousOn_rogersDilog_Iic.mono (Set.Iic_subset_Iic.mpr zero_le_one)) fun x hx ↦ ?_
    rw [interior_Iic] at hx
    rw [(hasDerivAt_rogersDilog (hx.trans zero_lt_one) hx.ne).deriv]
    exact deriv_rogersDilog_pos (hx.trans zero_lt_one) hx.ne
  have hpos : StrictMonoOn rogersDilog (Set.Icc 0 1) := by
    intro a ha b hb hab
    rw [rogersDilog_eq_rogersDilogarithm (abs_le.mpr ⟨by linarith [ha.1], ha.2⟩),
      rogersDilog_eq_rogersDilogarithm (abs_le.mpr ⟨by linarith [hb.1], hb.2⟩)]
    exact strictMonoOn_rogersDilogarithm ha hb hab
  intro a ha b hb hab
  rcases le_or_gt b 0 with hb0 | hb0
  · exact hneg (hab.le.trans hb0) hb0 hab
  · rcases le_or_gt 0 a with ha0 | ha0
    · exact hpos ⟨ha0, ha⟩ ⟨hb0.le, hb⟩ hab
    · exact (hneg ha0.le le_rfl ha0).trans (hpos ⟨le_rfl, zero_le_one⟩ ⟨hb0.le, hb⟩ hb0)

/-- Strict positivity of the Rogers dilogarithm on $(0, 1]$. -/
theorem rogersDilog_pos {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) : 0 < rogersDilog x := by
  rw [rogersDilog_eq_rogersDilogarithm (abs_le.mpr ⟨by linarith, hx1⟩)]
  exact rogersDilogarithm_pos hx0 hx1

/-- Nonnegativity of the Rogers dilogarithm on $[0, 1]$. -/
theorem rogersDilog_nonneg {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ rogersDilog x := by
  rw [rogersDilog_eq_rogersDilogarithm (abs_le.mpr ⟨by linarith, hx1⟩)]
  exact rogersDilogarithm_nonneg hx0 hx1

/-- Strict negativity of the Rogers dilogarithm on $(-\infty, 0)$. -/
theorem rogersDilog_neg {x : ℝ} (hx : x < 0) : rogersDilog x < 0 := by
  simpa using strictMonoOn_rogersDilog_Iic (hx.le.trans zero_le_one) zero_le_one hx

/-! #### Euler Reflection, Landen Transformation, Duplication, and Five-Term Identity -/

/-- Euler's reflection identity for the Rogers dilogarithm on $[0, 1]$:
$\mathrm{L}(x) + \mathrm{L}(1 - x) = \frac{\pi^2}{6}$. -/
theorem rogersDilog_add_rogersDilog_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rogersDilog x + rogersDilog (1 - x) = π ^ 2 / 6 := by
  rw [rogersDilog_eq_rogersDilogarithm (abs_le.mpr ⟨by linarith, hx1⟩),
    rogersDilog_eq_rogersDilogarithm (abs_le.mpr ⟨by linarith, by linarith⟩)]
  exact rogersDilogarithm_add_one_sub hx0 hx1

/-- Solved form of Euler's reflection identity on $[0, 1]$:
$\mathrm{L}(1 - x) = \frac{\pi^2}{6} - \mathrm{L}(x)$. -/
theorem rogersDilog_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    rogersDilog (1 - x) = π ^ 2 / 6 - rogersDilog x := by
  linarith [rogersDilog_add_rogersDilog_one_sub hx0 hx1]

private lemma eq_of_hasDerivAt_zero_on_convex {D : Set ℝ} (hD : Convex ℝ D) {g : ℝ → ℝ}
      (hg : ContinuousOn g D) (hg' : ∀ x ∈ interior D, HasDerivAt g 0 x)
      {a b : ℝ} (ha : a ∈ D) (hb : b ∈ D) (hab : a ≤ b) : g a = g b := by
  have hmono : MonotoneOn g D :=
    monotoneOn_of_hasDerivWithinAt_nonneg hD hg
      (fun x hx ↦ (hg' x hx).hasDerivWithinAt) fun _ _ ↦ le_rfl
  have hanti : MonotoneOn (fun x ↦ -g x) D :=
    monotoneOn_of_hasDerivWithinAt_nonneg hD hg.neg
      (fun x hx ↦ ((hg' x hx).neg.congr_deriv neg_zero).hasDerivWithinAt) fun _ _ ↦ le_rfl
  linarith [hmono ha hb hab, hanti ha hb hab]

private lemma hasDerivAt_landen_sum_zero {x : ℝ} (hx : x < 1) (hx0 : x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ rogersDilog (t / (t - 1)) + rogersDilog t) 0 x := by
  have h1x_pos : 0 < 1 - x := sub_pos.mpr hx
  have h1x_ne : 1 - x ≠ 0 := h1x_pos.ne'
  have hx_sub_ne : x - 1 ≠ 0 := sub_ne_zero.mpr hx.ne
  have h1_sub_div : 1 - x / (x - 1) = 1 / (1 - x) := by field_simp; ring
  have hdiv_lt : x / (x - 1) < 1 := by
    have hpos : 0 < 1 - x / (x - 1) := by rw [h1_sub_div]; positivity
    linarith
  have hdiv_ne : x / (x - 1) ≠ 0 := div_ne_zero hx0 hx_sub_ne
  have hd_map : HasDerivAt (fun t : ℝ ↦ t / (t - 1)) (-1 / (x - 1) ^ 2) x := by
    refine ((hasDerivAt_id x).div ((hasDerivAt_id x).sub_const 1) hx_sub_ne).congr_deriv ?_
    dsimp only [id_eq]
    field_simp; ring
  have hd1 := (hasDerivAt_rogersDilog hdiv_lt hdiv_ne).comp x hd_map
  have hd2 := hasDerivAt_rogersDilog hx hx0
  refine (hd1.add hd2).congr_deriv ?_
  have hlog1 : Real.log (1 - x / (x - 1)) = -Real.log (1 - x) := by
    rw [h1_sub_div, one_div, Real.log_inv]
  have hlog2 : Real.log (x / (x - 1)) = Real.log x - Real.log (1 - x) := by
    rw [Real.log_div hx0 hx_sub_ne, show x - 1 = -(1 - x) by ring, Real.log_neg_eq_log]
  rw [hlog1, hlog2, h1_sub_div]
  field_simp; ring

/-- Landen's transformation for the Rogers dilogarithm on $(-\infty, 1)$:
$\mathrm{L}\!\left(\frac{x}{x - 1}\right) = -\mathrm{L}(x)$. -/
theorem rogersDilog_div_sub_one {x : ℝ} (hx : x < 1) :
    rogersDilog (x / (x - 1)) = -rogersDilog x := by
  let g : ℝ → ℝ := fun t ↦ rogersDilog (t / (t - 1)) + rogersDilog t
  have hg_cont : ContinuousOn g (Set.Iio 1) := by
    have hmap : ContinuousOn (fun t : ℝ ↦ t / (t - 1)) (Set.Iio 1) :=
      continuousOn_id.div (continuousOn_id.sub continuousOn_const)
        fun t ht ↦ sub_ne_zero.mpr (Set.mem_Iio.mp ht).ne
    have hmaps : MapsTo (fun t : ℝ ↦ t / (t - 1)) (Set.Iio 1) (Set.Iic 1) := by
      intro t ht
      have h1t : 0 < 1 - t := sub_pos.mpr ht
      have hsub : 1 - t / (t - 1) = 1 / (1 - t) := by
        field_simp [(sub_ne_zero.mpr (Set.mem_Iio.mp ht).ne), h1t.ne']; ring
      have hpos : 0 < 1 - t / (t - 1) := by rw [hsub]; positivity
      exact Set.mem_Iic.mpr (by linarith)
    exact (continuousOn_rogersDilog_Iic.comp hmap hmaps).add
      (continuousOn_rogersDilog_Iic.mono Set.Iio_subset_Iic_self)
  have hg0 : g 0 = 0 := by simp [g]
  have hgx : g x = 0 := by
    rcases le_or_gt x 0 with hx0 | hx0
    · rw [← hg0]
      refine eq_of_hasDerivAt_zero_on_convex (convex_Iic 0)
        (hg_cont.mono (Set.Iic_subset_Iio.mpr zero_lt_one)) ?_ hx0 le_rfl hx0
      intro t ht
      rw [interior_Iic] at ht
      exact hasDerivAt_landen_sum_zero (ht.trans zero_lt_one) ht.ne
    · rw [← hg0]
      refine (eq_of_hasDerivAt_zero_on_convex (convex_Ico 0 1)
        (hg_cont.mono Set.Ico_subset_Iio_self) ?_
        ⟨le_rfl, zero_lt_one⟩ ⟨hx0.le, hx⟩ hx0.le).symm
      intro t ht
      rw [interior_Ico] at ht
      exact hasDerivAt_landen_sum_zero ht.2 ht.1.ne'
  dsimp only [g] at hgx
  linarith

/-- Negative-argument Landen identity on $[0, \infty)$:
$\mathrm{L}(-u) = -\mathrm{L}\!\left(\frac{u}{1 + u}\right)$. -/
theorem rogersDilog_neg_eq {u : ℝ} (hu : 0 ≤ u) :
    rogersDilog (-u) = -rogersDilog (u / (1 + u)) := by
  have h := rogersDilog_div_sub_one (x := -u) (by linarith)
  have h1u : 1 + u ≠ 0 := by linarith
  have hnu : -u - 1 ≠ 0 := by linarith
  have hnu' : -1 - u ≠ 0 := by linarith
  have hdiv : (-u) / (-u - 1) = u / (1 + u) := by field_simp; ring
  rw [hdiv] at h
  linarith

private lemma polylog_two_add_neg_eq_half_sq {z : ℂ} (hz : ‖z‖ ≤ 1) :
    polylog 2 z + polylog 2 (-z) = (1 / 2 : ℂ) * polylog 2 (z ^ 2) := by
  let a : ℕ → ℂ := fun n ↦
    z ^ (n + 1) / ((n + 1 : ℂ) ^ 2) + (-z) ^ (n + 1) / ((n + 1 : ℂ) ^ 2)
  have hadd : HasSum a (polylog 2 z + polylog 2 (-z)) :=
    (hasSum_polylog_two hz).add (hasSum_polylog_two (by simpa using hz))
  have heven : HasSum (fun k : ℕ ↦ a (2 * k)) 0 := by
    have h0 : (fun k : ℕ ↦ a (2 * k)) = fun _ ↦ 0 := by
      funext k; dsimp only [a]
      have hneg : (-z) ^ (2 * k + 1) = -(z ^ (2 * k + 1)) := Odd.neg_pow ⟨k, rfl⟩ z
      rw [hneg]; ring
    rw [h0]; exact hasSum_zero
  have hz2 : ‖z ^ 2‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg z) hz
  have hodd : HasSum (fun k : ℕ ↦ a (2 * k + 1)) ((1 / 2 : ℂ) * polylog 2 (z ^ 2)) := by
    refine ((hasSum_polylog_two hz2).mul_left (1 / 2 : ℂ)).congr_fun fun k ↦ ?_
    dsimp only [a]
    have h1 : z ^ (2 * k + 1 + 1) = (z ^ 2) ^ (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
    have h2 : (-z) ^ (2 * k + 1 + 1) = (z ^ 2) ^ (k + 1) := by
      rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul, neg_sq]
    have hden : ((2 * k + 1 : ℕ) + 1 : ℂ) = 2 * (k + 1 : ℂ) := by push_cast; ring
    have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    rw [h1, h2, hden]; field_simp; ring
  simpa using hadd.unique (heven.even_add_odd hodd)

/-- Duplication identity for the Rogers dilogarithm on $(-1, 1]$:
$\mathrm{L}(x^2) = 2\,\mathrm{L}(x) - 2\,\mathrm{L}\!\left(\frac{x}{1 + x}\right)$. -/
theorem rogersDilog_sq {x : ℝ} (hx_gt : -1 < x) (hx_le : x ≤ 1) :
    rogersDilog (x ^ 2) = 2 * rogersDilog x - 2 * rogersDilog (x / (1 + x)) := by
  have h1x_pos : 0 < 1 + x := by linarith
  have hlanden : rogersDilog (-x) = -rogersDilog (x / (1 + x)) := by
    have h := rogersDilog_div_sub_one (x := -x) (by linarith)
    have hnx : -x - 1 ≠ 0 := by linarith
    have hnx' : -1 - x ≠ 0 := by linarith
    have hdiv : (-x) / (-x - 1) = x / (1 + x) := by field_simp; ring
    rw [hdiv] at h
    linarith
  suffices hdup : rogersDilog (x ^ 2) = 2 * rogersDilog x + 2 * rogersDilog (-x) by
    linarith
  rcases eq_or_lt_of_le hx_le with rfl | hx_lt
  · simp [rogersDilog_one, rogersDilog_neg_one]; ring
  · have hx_abs : |x| ≤ 1 := abs_le.mpr ⟨hx_gt.le, hx_lt.le⟩
    have hpoly := congrArg Complex.re
      (polylog_two_add_neg_eq_half_sq (z := (x : ℂ)) (by simpa [Complex.norm_real] using hx_abs))
    have hre_rhs : ((1 / 2 : ℂ) * polylog 2 ((x : ℂ) ^ 2)).re =
        (1 / 2 : ℝ) * (polylog 2 ((x ^ 2 : ℝ) : ℂ)).re := by
      rw [← Complex.ofReal_pow, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Complex.add_re, ← Complex.ofReal_neg, hre_rhs] at hpoly
    have hlog_sq : Real.log (x ^ 2) = 2 * Real.log x := by simp
    have hlog_one_sub : Real.log (1 - x ^ 2) = Real.log (1 - x) + Real.log (1 + x) := by
      rw [show 1 - x ^ 2 = (1 - x) * (1 + x) by ring,
        Real.log_mul (by linarith) h1x_pos.ne']
    rw [rogersDilog, rogersDilog, rogersDilog, sub_neg_eq_add, Real.log_neg_eq_log,
      hlog_sq, hlog_one_sub]
    linarith

/-- Cleared-denominator duplication identity for the Rogers dilogarithm on $(-1, 1]$. -/
theorem rogersDilog_sq_of_eq {x t₁ t₂ : ℝ} (hx_gt : -1 < x) (hx_le : x ≤ 1)
    (ht₁ : x ^ 2 = t₁) (ht₂ : x = t₂ * (1 + x)) :
    rogersDilog t₁ = 2 * rogersDilog x - 2 * rogersDilog t₂ := by
  have h1x : 1 + x ≠ 0 := by linarith
  have ht₂_eq : t₂ = x / (1 + x) := (eq_div_iff h1x).mpr ht₂.symm
  rw [← ht₁, ht₂_eq]
  exact rogersDilog_sq hx_gt hx_le

/-- Rogers' five-term functional equation on $\{(x, y) \in [0, 1]^2 : x y < 1\}$:
$$\mathrm{L}(x) + \mathrm{L}(y) = \mathrm{L}(x y) +
\mathrm{L}\!\left(\frac{x(1 - y)}{1 - x y}\right) +
\mathrm{L}\!\left(\frac{y(1 - x)}{1 - x y}\right).$$ -/
theorem rogersDilog_five_term {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x * y < 1) :
    rogersDilog x + rogersDilog y =
      rogersDilog (x * y) + rogersDilog (x * (1 - y) / (1 - x * y)) +
        rogersDilog (y * (1 - x) / (1 - x * y)) := by
  rcases eq_or_lt_of_le hx0 with rfl | hx_pos
  · simp
  rcases eq_or_lt_of_le hy0 with rfl | hy_pos
  · simp
  rcases eq_or_lt_of_le hx1 with rfl | hx_lt
  · have hy_lt : y < 1 := by simpa using hxy
    have h1y : 1 - y ≠ 0 := sub_ne_zero.mpr hy_lt.ne'
    simp [div_self h1y, add_comm]
  rcases eq_or_lt_of_le hy1 with rfl | hy_lt
  · have hx_lt' : x < 1 := by simpa using hxy
    have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hx_lt'.ne'
    simp [div_self h1x]
  have h1xy : 0 < 1 - x * y := sub_pos.mpr hxy
  have hxy_abs : |x * y| ≤ 1 := abs_le.mpr ⟨by nlinarith, hxy.le⟩
  have hu_abs : |x * (1 - y) / (1 - x * y)| ≤ 1 := by
    refine abs_le.mpr ⟨?_, (div_le_one h1xy).mpr (by nlinarith)⟩
    have hnonneg : 0 ≤ x * (1 - y) / (1 - x * y) :=
      div_nonneg (mul_nonneg hx_pos.le (by linarith)) h1xy.le
    linarith
  have hv_abs : |y * (1 - x) / (1 - x * y)| ≤ 1 := by
    refine abs_le.mpr ⟨?_, (div_le_one h1xy).mpr (by nlinarith)⟩
    have hnonneg : 0 ≤ y * (1 - x) / (1 - x * y) :=
      div_nonneg (mul_nonneg hy_pos.le (by linarith)) h1xy.le
    linarith
  rw [rogersDilog_eq_rogersDilogarithm (abs_le.mpr ⟨by linarith, hx_lt.le⟩),
    rogersDilog_eq_rogersDilogarithm (abs_le.mpr ⟨by linarith, hy_lt.le⟩),
    rogersDilog_eq_rogersDilogarithm hxy_abs,
    rogersDilog_eq_rogersDilogarithm hu_abs,
    rogersDilog_eq_rogersDilogarithm hv_abs]
  exact rogersDilogarithm_abel hx_pos hx_lt hy_pos hy_lt

/-- Cleared-denominator form of Rogers' five-term functional equation on
$\{(x, y) \in [0, 1]^2 : x y < 1\}$. -/
theorem rogersDilog_five_term_of_eq {x y t₁ t₂ t₃ : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1)
    (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (hxy : x * y < 1)
    (ht₁ : x * y = t₁) (ht₂ : x * (1 - y) = t₂ * (1 - t₁))
    (ht₃ : y * (1 - x) = t₃ * (1 - t₁)) :
    rogersDilog x + rogersDilog y =
      rogersDilog t₁ + rogersDilog t₂ + rogersDilog t₃ := by
  subst ht₁
  have h1xy : 1 - x * y ≠ 0 := sub_ne_zero.mpr hxy.ne'
  have ht₂_eq : t₂ = x * (1 - y) / (1 - x * y) := (eq_div_iff h1xy).mpr ht₂.symm
  have ht₃_eq : t₃ = y * (1 - x) / (1 - x * y) := (eq_div_iff h1xy).mpr ht₃.symm
  rw [ht₂_eq, ht₃_eq]
  exact rogersDilog_five_term hx0 hx1 hy0 hy1 hxy

/-! #### Classical Special Values and Boundary Sharpness at $(1, 1)$ -/

/-- Euler's midpoint evaluation of the Rogers dilogarithm: $\mathrm{L}(1 / 2) = \pi^2 / 12$. -/
theorem rogersDilog_one_half : rogersDilog (1 / 2) = π ^ 2 / 12 := by
  rw [rogersDilog_eq_rogersDilogarithm (by norm_num), rogersDilogarithm_one_half]

/-- Landen–Rogers evaluation at the inverse golden ratio:
$\mathrm{L}\!\left(\frac{\sqrt{5} - 1}{2}\right) = \frac{\pi^2}{10}$. -/
theorem rogersDilog_inv_goldenRatio :
    rogersDilog ((Real.sqrt 5 - 1) / 2) = π ^ 2 / 10 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hinv : (Real.sqrt 5 - 1) / 2 = Real.goldenRatio⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [Real.goldenRatio]
    linear_combination (1 / 4 : ℝ) * hsq5
  have hgt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hlt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  rw [hinv,
    rogersDilog_eq_rogersDilogarithm (abs_le.mpr ⟨by linarith [hinv], by linarith [hinv]⟩),
    rogersDilogarithm_inv_goldenRatio]

/-- Landen–Rogers evaluation at the squared inverse golden ratio:
$\mathrm{L}\!\left(\frac{3 - \sqrt{5}}{2}\right) = \frac{\pi^2}{15}$. -/
theorem rogersDilog_sq_inv_goldenRatio :
    rogersDilog ((3 - Real.sqrt 5) / 2) = π ^ 2 / 15 := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hinv2 : (3 - Real.sqrt 5) / 2 = (Real.goldenRatio ^ 2)⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    rw [Real.goldenRatio]
    linear_combination ((1 - Real.sqrt 5) / 8) * hsq5
  have hgt2 : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hlt3 : Real.sqrt 5 < 3 := by nlinarith [Real.sqrt_nonneg 5]
  rw [hinv2,
    rogersDilog_eq_rogersDilogarithm (abs_le.mpr ⟨by linarith [hinv2], by linarith [hinv2]⟩),
    rogersDilogarithm_inv_goldenRatio_sq]

/-- Sharpness witness for the strict inequality $x y < 1$ in `Real.rogersDilog_five_term`:
at $(x, y) = (1, 1) \in [0, 1]^2$, the left-hand side equals $\pi^2 / 3$ whereas the right-hand
side (under $0 / 0 = 0$) evaluates to $\pi^2 / 6$. -/
theorem rogersDilog_five_term_ne_at_one_one :
    rogersDilog 1 + rogersDilog 1 ≠
      rogersDilog (1 * 1) + rogersDilog (1 * (1 - 1) / (1 - 1 * 1)) +
        rogersDilog (1 * (1 - 1) / (1 - 1 * 1)) := by
  simp only [mul_one, sub_self, mul_zero, div_zero, rogersDilog_one, rogersDilog_zero, add_zero]
  intro h
  have hpi : 0 < π ^ 2 := sq_pos_of_pos Real.pi_pos
  linarith

end Real
