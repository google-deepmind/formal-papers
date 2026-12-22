module

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Contiguous
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import TauCeti.Analysis.SpecialFunctions.OrdinaryHypergeometric

/-!
# Half-Plane Pfaff Analytic Continuation, ODE, and DLMF 15.8.2 Inversion for `₂F₁`

This module develops the Pfaff analytic continuation of Gauss's ordinary hypergeometric function
`ordinaryHypergeometric` (`₂F₁`) to the complex left half-plane `{z : ℂ | z.re < 1 / 2}` and the
real half-line `Set.Iio (1 / 2 : ℝ)`, together with its differential equation, symmetry, DLMF
15.8.2 inversion formula (`z → 1 / z`) on negative real arguments, and large-argument asymptotics as
`x → -∞`:

1. **Complex half-plane Pfaff extension (`Complex.ordinaryHypergeometricPfaff`)**: defined by
   `(1 - z) ^ (-a) * ₂F₁(a, c - b; c; z / (z - 1))`, matching `₂F₁(a, b; c; z)` on
   `‖z‖ < 1` with `z.re < 1 / 2`, analytic on `{z : ℂ | z.re < 1 / 2}`, and satisfying the
   hypergeometric derivative formula, Gauss's ODE, parameter symmetry `a ↔ b`, and Euler's
   transformation across the full half-plane `{z : ℂ | z.re < 1 / 2}`.
2. **Real half-line Pfaff extension (`Real.ordinaryHypergeometricPfaff`)**: `C^∞` smoothness,
   termwise derivative, Gauss's ODE, symmetry, and Euler transformation on `Set.Iio (1 / 2 : ℝ)`.
3. **DLMF 15.8.2 inversion and `x → -∞` asymptotics**: unconditional proof of the two-branch
   inversion identity on `x < 0` (`Real.ordinaryHypergeometricPfaff_connection_inv`,
   `Real.ordinaryHypergeometricPfaff_inv_neg`, and `Real.ordinaryHypergeometricPfaff_inv_lt_neg_one`
   with convergent series at `1 / x ∈ (-1, 0)`), plus the leading-order limit and `O((-x) ^ (-min 1
   (b - a)))` remainder estimate as `x → -∞`.
4. **Non-vacuity and sharpness witnesses**: exact evaluation at `x = -2` (outside the unit disk)
   and a counterexample showing failure of DLMF 15.8.2 when `b - a ∈ ℤ`.

## Main declarations

* `Complex.ordinaryHypergeometricPfaff`, `Complex.ordinaryHypergeometricPfaff_def`,
  `Complex.ordinaryHypergeometricPfaff_zero`,
  `Complex.ordinaryHypergeometricPfaff_eq_of_norm_lt_one`,
  `Complex.analyticOnNhd_ordinaryHypergeometricPfaff`,
  `Complex.hasDerivAt_ordinaryHypergeometricPfaff`,
  `Complex.deriv_ordinaryHypergeometricPfaff`, `Complex.ordinaryHypergeometricPfaff_ode`,
  `Complex.ordinaryHypergeometricPfaff_symm`,
  `Complex.ordinaryHypergeometricPfaff_euler_transform`.
* `Real.ordinaryHypergeometricPfaff`, `Real.ordinaryHypergeometricPfaff_def`,
  `Real.ordinaryHypergeometricPfaff_zero`, `Real.ordinaryHypergeometricPfaff_ofReal`,
  `Real.ordinaryHypergeometricPfaff_eq_of_Ioo`, `Real.ordinaryHypergeometricPfaff_symm`,
  `Real.ordinaryHypergeometricPfaff_euler_transform`,
  `Real.contDiffOn_ordinaryHypergeometricPfaff`,
  `Real.hasDerivAt_ordinaryHypergeometricPfaff`, `Real.deriv_ordinaryHypergeometricPfaff`,
  `Real.ordinaryHypergeometricPfaff_ode`,
  `Real.ordinaryHypergeometricPfaff_connection_inv`, `Real.ordinaryHypergeometricPfaff_inv_neg`,
  `Real.ordinaryHypergeometricPfaff_inv_lt_neg_one`,
  `Real.tendsto_rpow_mul_ordinaryHypergeometricPfaff_atBot`,
  `Real.rpow_mul_ordinaryHypergeometricPfaff_sub_isBigO`.
* `Real.ordinaryHypergeometricPfaff_witness`,
  `Real.ordinaryHypergeometricPfaff_pole_counterexample`.

## References

* J. Brian Conrey, David W. Farmer, Chung-Hang Kwan, Yongxiao Lin, Caroline L.
  Turnage-Butterbaugh, *Short mollifiers of the Riemann zeta-function*, arXiv:2508.11108 (2025)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Asymptotics Set
open scoped Topology Real

/-! ### 1. Complex Half-Plane Pfaff Continuation -/

namespace Complex

/-- **Complex Pfaff analytic continuation** of Gauss's hypergeometric function `₂F₁(a, b; c; z)` to
the half-plane `{z : ℂ | z.re < 1 / 2}`, defined by
`(1 - z) ^ (-a) * ₂F₁(a, c - b; c; z / (z - 1))`. -/
def ordinaryHypergeometricPfaff (a b c z : ℂ) : ℂ :=
  (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1))

/-- Definitional expansion of `Complex.ordinaryHypergeometricPfaff`. -/
theorem ordinaryHypergeometricPfaff_def (a b c z : ℂ) :
    ordinaryHypergeometricPfaff a b c z =
      (1 - z) ^ (-a) * ordinaryHypergeometric a (c - b) c (z / (z - 1)) := rfl

/-- Evaluation of `Complex.ordinaryHypergeometricPfaff` at `z = 0`. -/
@[simp, grind =]
theorem ordinaryHypergeometricPfaff_zero (a b c : ℂ) :
    ordinaryHypergeometricPfaff a b c 0 = 1 := by
  simp [ordinaryHypergeometricPfaff_def]

/-- On `‖z‖ < 1` with `z.re < 1 / 2` and `c + n ≠ 0` (`∀ n : ℕ`),
`Complex.ordinaryHypergeometricPfaff` agrees with `ordinaryHypergeometric`. -/
theorem ordinaryHypergeometricPfaff_eq_of_norm_lt_one (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) (hzre : z.re < 1 / 2) :
    ordinaryHypergeometricPfaff a b c z = ordinaryHypergeometric a b c z := by
  have hz1 : z ≠ 1 := fun h ↦ by rw [h, one_re] at hzre; norm_num at hzre
  have hz_div : ‖z / (z - 1)‖ < 1 := (norm_div_sub_one_lt_one_iff hz1).mpr hzre
  exact (ordinaryHypergeometric_pfaff_transform a b hc hz hz_div).symm

private lemma isOpen_halfPlaneReLtHalf : IsOpen {z : ℂ | z.re < 1 / 2} :=
  isOpen_lt continuous_re continuous_const

private lemma isPreconnected_halfPlaneReLtHalf : IsPreconnected {z : ℂ | z.re < 1 / 2} := by
  refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
  simp only [Set.mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im,
    zero_mul, sub_zero] at hx hy ⊢
  have h1 : a * x.re + b * y.re < a * (1 / 2) + b * (1 / 2) := by
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; linarith
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      nlinarith
  have h2 : a * (1 / 2) + b * (1 / 2) = 1 / 2 := by linear_combination (1 / 2 : ℝ) * hab
  linarith

private lemma mem_slitPlane_one_sub_of_re_lt_half {z : ℂ} (hz : z.re < 1 / 2) :
    1 - z ∈ slitPlane :=
  Or.inl (by simp only [sub_re, one_re]; linarith)

/-- `Complex.ordinaryHypergeometricPfaff a b c` is complex-analytic on the open left half-plane
`{z : ℂ | z.re < 1 / 2}`. -/
theorem analyticOnNhd_ordinaryHypergeometricPfaff (a b c : ℂ) :
    AnalyticOnNhd ℂ (ordinaryHypergeometricPfaff a b c) {z : ℂ | z.re < 1 / 2} := by
  intro z hz
  have hzre : z.re < 1 / 2 := hz
  have hz1 : z - 1 ≠ 0 := by
    intro h
    have hre := congrArg re h
    simp only [sub_re, one_re, zero_re] at hre
    linarith
  have h1 : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w) ^ (-a)) z :=
    _root_.AnalyticAt.cpow (analyticAt_const.sub analyticAt_id) analyticAt_const
      (mem_slitPlane_one_sub_of_re_lt_half hzre)
  have hdiv : AnalyticAt ℂ (fun w : ℂ ↦ w / (w - 1)) z :=
    analyticAt_id.div (analyticAt_id.sub analyticAt_const) hz1
  have hz_div : ‖z / (z - 1)‖ < 1 :=
    (norm_div_sub_one_lt_one_iff (sub_ne_zero.mp hz1)).mpr hzre
  have hg : AnalyticAt ℂ (ordinaryHypergeometric a (c - b) c) (z / (z - 1)) :=
    TauCeti.analyticOnNhd_ordinaryHypergeometric ℂ a (c - b) c (z / (z - 1))
      (by simpa [Metric.mem_ball, dist_zero_right] using hz_div)
  have h2 : AnalyticAt ℂ (fun w : ℂ ↦ ordinaryHypergeometric a (c - b) c (w / (w - 1))) z :=
    AnalyticAt.comp (g := ordinaryHypergeometric a (c - b) c) (f := fun w : ℂ ↦ w / (w - 1))
      hg hdiv
  exact h1.mul h2

private lemma ordinaryHypergeometricPfaff_eventuallyEq_zero (a b : ℂ) {c : ℂ}
    (hc : ∀ n : ℕ, c + n ≠ 0) :
    ordinaryHypergeometricPfaff a b c =ᶠ[𝓝 (0 : ℂ)] ordinaryHypergeometric a b c := by
  have hopen : IsOpen (Metric.ball (0 : ℂ) (1 / 2)) := Metric.isOpen_ball
  filter_upwards [hopen.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))]
    with w hw
  rw [Metric.mem_ball, dist_zero_right] at hw
  have hw1 : ‖w‖ < 1 := lt_trans hw (by norm_num)
  have hwre : w.re < 1 / 2 := (re_le_norm w).trans_lt hw
  exact ordinaryHypergeometricPfaff_eq_of_norm_lt_one a b hc hw1 hwre

/-- Derivative value of `Complex.ordinaryHypergeometricPfaff a b c` on `{z : ℂ | z.re < 1 / 2}`
when `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem deriv_ordinaryHypergeometricPfaff (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz : z.re < 1 / 2) :
    deriv (ordinaryHypergeometricPfaff a b c) z =
      a * b / c * ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) z := by
  let U : Set ℂ := {w : ℂ | w.re < 1 / 2}
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hc (n + 1)
  have hL : AnalyticOnNhd ℂ (deriv (ordinaryHypergeometricPfaff a b c)) U :=
    (analyticOnNhd_ordinaryHypergeometricPfaff a b c).deriv_of_isOpen isOpen_halfPlaneReLtHalf
  have hR : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ a * b / c * ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) w) U :=
    analyticOnNhd_const.mul (analyticOnNhd_ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1))
  have hev : deriv (ordinaryHypergeometricPfaff a b c) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ a * b / c * ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) w := by
    have h0 := (ordinaryHypergeometricPfaff_eventuallyEq_zero a b hc).deriv
    have h1 := ordinaryHypergeometricPfaff_eventuallyEq_zero (a + 1) (b + 1) hc1
    have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h0, h1, hball] with w hw0 hw1 hwb
    rw [Metric.mem_ball, dist_zero_right] at hwb
    rw [hw0, hw1, deriv_ordinaryHypergeometric a b hc (lt_trans hwb (by norm_num))]
  exact hL.eqOn_of_preconnected_of_eventuallyEq hR isPreconnected_halfPlaneReLtHalf
    (by simp [U] : (0 : ℂ) ∈ U) hev hz

/-- Differentiability and exact derivative of `Complex.ordinaryHypergeometricPfaff a b c` on
`{z : ℂ | z.re < 1 / 2}` when `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem hasDerivAt_ordinaryHypergeometricPfaff (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz : z.re < 1 / 2) :
    HasDerivAt (ordinaryHypergeometricPfaff a b c)
      (a * b / c * ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) z) z := by
  have hda : DifferentiableAt ℂ (ordinaryHypergeometricPfaff a b c) z :=
    (analyticOnNhd_ordinaryHypergeometricPfaff a b c z hz).differentiableAt
  rw [← deriv_ordinaryHypergeometricPfaff a b hc hz]
  exact hda.hasDerivAt

/-- **Gauss's hypergeometric ODE** for `Complex.ordinaryHypergeometricPfaff` across the entire
half-plane `{z : ℂ | z.re < 1 / 2}` when `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem ordinaryHypergeometricPfaff_ode (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz : z.re < 1 / 2) :
    z * (1 - z) * deriv (deriv (ordinaryHypergeometricPfaff a b c)) z +
      (c - (a + b + 1) * z) * deriv (ordinaryHypergeometricPfaff a b c) z -
      a * b * ordinaryHypergeometricPfaff a b c z = 0 := by
  let U : Set ℂ := {w : ℂ | w.re < 1 / 2}
  let F : ℂ → ℂ := ordinaryHypergeometricPfaff a b c
  let G : ℂ → ℂ := fun w ↦
    w * (1 - w) * deriv (deriv F) w + (c - (a + b + 1) * w) * deriv F w - a * b * F w
  have hF : AnalyticOnNhd ℂ F U := analyticOnNhd_ordinaryHypergeometricPfaff a b c
  have hF1 : AnalyticOnNhd ℂ (deriv F) U := hF.deriv_of_isOpen isOpen_halfPlaneReLtHalf
  have hF2 : AnalyticOnNhd ℂ (deriv (deriv F)) U := hF1.deriv_of_isOpen isOpen_halfPlaneReLtHalf
  have hG : AnalyticOnNhd ℂ G U :=
    (((analyticOnNhd_id.mul (analyticOnNhd_const.sub analyticOnNhd_id)).mul hF2).add
      ((analyticOnNhd_const.sub (analyticOnNhd_const.mul analyticOnNhd_id)).mul hF1)).sub
      (analyticOnNhd_const.mul hF)
  have hev : G =ᶠ[𝓝 (0 : ℂ)] 0 := by
    have h0 := ordinaryHypergeometricPfaff_eventuallyEq_zero a b hc
    have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [h0, h0.deriv, h0.deriv.deriv, hball] with w hw0 hw1 hw2 hwb
    rw [Metric.mem_ball, dist_zero_right] at hwb
    simp only [G, F, hw0, hw1, hw2, Pi.zero_apply]
    exact ordinaryHypergeometric_ode a b hc (lt_trans hwb (by norm_num))
  exact hG.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_halfPlaneReLtHalf
    (by simp [U] : (0 : ℂ) ∈ U) hev hz

/-- **Upper-parameter symmetry** of `Complex.ordinaryHypergeometricPfaff` across `{z : ℂ | z.re < 1
/ 2}` when `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem ordinaryHypergeometricPfaff_symm (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz : z.re < 1 / 2) :
    ordinaryHypergeometricPfaff a b c z = ordinaryHypergeometricPfaff b a c z := by
  let U : Set ℂ := {w : ℂ | w.re < 1 / 2}
  have hev : ordinaryHypergeometricPfaff a b c =ᶠ[𝓝 (0 : ℂ)]
      ordinaryHypergeometricPfaff b a c := by
    filter_upwards [ordinaryHypergeometricPfaff_eventuallyEq_zero a b hc,
      ordinaryHypergeometricPfaff_eventuallyEq_zero b a hc] with w hwa hwb
    rw [hwa, hwb, ordinaryHypergeometric_symm]
  exact (analyticOnNhd_ordinaryHypergeometricPfaff a b c).eqOn_of_preconnected_of_eventuallyEq
    (analyticOnNhd_ordinaryHypergeometricPfaff b a c) isPreconnected_halfPlaneReLtHalf
    (by simp [U] : (0 : ℂ) ∈ U) hev hz

/-- **Euler transformation** for `Complex.ordinaryHypergeometricPfaff` across `{z : ℂ | z.re < 1 /
2}` when `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem ordinaryHypergeometricPfaff_euler_transform (a b : ℂ) {c : ℂ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {z : ℂ} (hz : z.re < 1 / 2) :
    ordinaryHypergeometricPfaff a b c z =
      (1 - z) ^ (c - a - b) * ordinaryHypergeometricPfaff (c - a) (c - b) c z := by
  let U : Set ℂ := {w : ℂ | w.re < 1 / 2}
  have hR : AnalyticOnNhd ℂ
      (fun w : ℂ ↦ (1 - w) ^ (c - a - b) * ordinaryHypergeometricPfaff (c - a) (c - b) c w) U := by
    intro w hw
    have hpow : AnalyticAt ℂ (fun u : ℂ ↦ (1 - u) ^ (c - a - b)) w :=
      _root_.AnalyticAt.cpow (analyticAt_const.sub analyticAt_id) analyticAt_const
        (mem_slitPlane_one_sub_of_re_lt_half hw)
    exact hpow.mul (analyticOnNhd_ordinaryHypergeometricPfaff (c - a) (c - b) c w hw)
  have hev : ordinaryHypergeometricPfaff a b c =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ (1 - w) ^ (c - a - b) * ordinaryHypergeometricPfaff (c - a) (c - b) c w := by
    have hball : Metric.ball (0 : ℂ) (1 / 2) ∈ 𝓝 (0 : ℂ) :=
      Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [ordinaryHypergeometricPfaff_eventuallyEq_zero a b hc,
      ordinaryHypergeometricPfaff_eventuallyEq_zero (c - a) (c - b) hc, hball] with w hw1 hw2 hwb
    rw [Metric.mem_ball, dist_zero_right] at hwb
    rw [hw1, hw2, ordinaryHypergeometric_euler_transform a b hc (lt_trans hwb (by norm_num))]
  exact (analyticOnNhd_ordinaryHypergeometricPfaff a b c).eqOn_of_preconnected_of_eventuallyEq
    hR isPreconnected_halfPlaneReLtHalf (by simp [U] : (0 : ℂ) ∈ U) hev hz

end Complex

/-! ### 2. Real Half-Line Pfaff Continuation, ODE, and DLMF 15.8.2 Inversion -/

namespace Real

/-- **Real Pfaff analytic continuation** of Gauss's hypergeometric function `₂F₁(a, b; c; x)` to
`Set.Iio (1 / 2 : ℝ)`, defined by `(1 - x) ^ (-a) * ₂F₁(a, c - b; c; x / (x - 1))`. -/
def ordinaryHypergeometricPfaff (a b c x : ℝ) : ℝ :=
  (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1))

/-- Definitional expansion of `Real.ordinaryHypergeometricPfaff`. -/
theorem ordinaryHypergeometricPfaff_def (a b c x : ℝ) :
    ordinaryHypergeometricPfaff a b c x =
      (1 - x) ^ (-a) * ordinaryHypergeometric a (c - b) c (x / (x - 1)) := rfl

/-- Evaluation of `Real.ordinaryHypergeometricPfaff` at `x = 0`. -/
@[simp, grind =]
theorem ordinaryHypergeometricPfaff_zero (a b c : ℝ) :
    ordinaryHypergeometricPfaff a b c 0 = 1 := by
  simp [ordinaryHypergeometricPfaff_def]

private lemma ofReal_ordinaryHypergeometric (u v w y : ℝ) :
    ((ordinaryHypergeometric u v w y : ℝ) : ℂ) =
      ordinaryHypergeometric (u : ℂ) (v : ℂ) (w : ℂ) (y : ℂ) := by
  rw [ordinaryHypergeometric_eq_tsum, ordinaryHypergeometric_eq_tsum, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  simp only [smul_eq_mul]
  push_cast
  have hpoch : ∀ r : ℝ, Complex.ofReal ((ascPochhammer ℝ n).eval r) =
      (ascPochhammer ℂ n).eval (r : ℂ) := fun r ↦ by
    change Complex.ofRealHom ((ascPochhammer ℝ n).eval r) = _
    rw [← Polynomial.eval_map_apply, ascPochhammer_map]
    rfl
  rw [hpoch u, hpoch v, hpoch w]

/-- Bridge between `Complex.ordinaryHypergeometricPfaff` on real points `x < 1 / 2` and
`Real.ordinaryHypergeometricPfaff`. -/
theorem ordinaryHypergeometricPfaff_ofReal (a b c : ℝ) {x : ℝ} (hx : x < 1 / 2) :
    Complex.ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ) =
      ((ordinaryHypergeometricPfaff a b c x : ℝ) : ℂ) := by
  have h1x : 0 ≤ 1 - x := by linarith
  have harg : (x : ℂ) / ((x : ℂ) - ((1 : ℝ) : ℂ)) = (((x / (x - 1) : ℝ)) : ℂ) := by
    rw [← Complex.ofReal_sub, ← Complex.ofReal_div]
  rw [Complex.ordinaryHypergeometricPfaff_def, ordinaryHypergeometricPfaff_def]
  push_cast
  rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_neg, Complex.ofReal_cpow h1x,
    harg, ← Complex.ofReal_sub, ← ofReal_ordinaryHypergeometric]

/-- On `(-1, 1 / 2)` with `c + n ≠ 0` (`∀ n : ℕ`), `Real.ordinaryHypergeometricPfaff` agrees
with `ordinaryHypergeometric`. -/
theorem ordinaryHypergeometricPfaff_eq_of_Ioo (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℝ} (hx₁ : -1 < x) (hx₂ : x < 1 / 2) :
    ordinaryHypergeometricPfaff a b c x = ordinaryHypergeometric a b c x :=
  (ordinaryHypergeometric_pfaff_transform a b hc hx₁ hx₂).symm

/-- **Upper-parameter symmetry** of `Real.ordinaryHypergeometricPfaff` on `x < 1 / 2` when
`c + n ≠ 0` (`∀ n : ℕ`). -/
theorem ordinaryHypergeometricPfaff_symm (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℝ} (hx : x < 1 / 2) :
    ordinaryHypergeometricPfaff a b c x = ordinaryHypergeometricPfaff b a c x := by
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hc n
  have hxC : ((x : ℂ)).re < 1 / 2 := by simpa using hx
  have hC := Complex.ordinaryHypergeometricPfaff_symm (a : ℂ) (b : ℂ) hcC hxC
  rw [ordinaryHypergeometricPfaff_ofReal a b c hx, ordinaryHypergeometricPfaff_ofReal b a c hx]
    at hC
  exact Complex.ofReal_injective hC

/-- **Euler transformation** for `Real.ordinaryHypergeometricPfaff` on `x < 1 / 2` when
`c + n ≠ 0` (`∀ n : ℕ`). -/
theorem ordinaryHypergeometricPfaff_euler_transform (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℝ} (hx : x < 1 / 2) :
    ordinaryHypergeometricPfaff a b c x =
      (1 - x) ^ (c - a - b) * ordinaryHypergeometricPfaff (c - a) (c - b) c x := by
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hc n
  have hxC : ((x : ℂ)).re < 1 / 2 := by simpa using hx
  have hC := Complex.ordinaryHypergeometricPfaff_euler_transform (a : ℂ) (b : ℂ) hcC hxC
  have h1x : 0 ≤ 1 - x := by linarith
  have hpow : ((1 : ℂ) - (x : ℂ)) ^ (((c - a - b : ℝ) : ℂ)) =
      (((1 - x) ^ (c - a - b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow h1x]
  have hcab : (c : ℂ) - (a : ℂ) - (b : ℂ) = ((c - a - b : ℝ) : ℂ) := by push_cast; rfl
  have hca : ((c : ℂ) - (a : ℂ)) = ((c - a : ℝ) : ℂ) := by push_cast; rfl
  have hcb : ((c : ℂ) - (b : ℂ)) = ((c - b : ℝ) : ℂ) := by push_cast; rfl
  rw [hcab, hca, hcb, ordinaryHypergeometricPfaff_ofReal a b c hx,
    ordinaryHypergeometricPfaff_ofReal (c - a) (c - b) c hx, hpow, ← Complex.ofReal_mul] at hC
  exact Complex.ofReal_injective hC

/-- `Real.ordinaryHypergeometricPfaff a b c` is `C^n` (for every `n : WithTop ℕ∞`, including `⊤`)
on `Set.Iio (1 / 2 : ℝ)`. -/
theorem contDiffOn_ordinaryHypergeometricPfaff (a b c : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (ordinaryHypergeometricPfaff a b c) (Iio (1 / 2 : ℝ)) := by
  let F : ℂ → ℂ := Complex.ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) (c : ℂ)
  have hF_ana : AnalyticOnNhd ℂ F {z : ℂ | z.re < 1 / 2} :=
    Complex.analyticOnNhd_ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) (c : ℂ)
  have hF_cd : ContDiffOn ℂ ⊤ F {z : ℂ | z.re < 1 / 2} :=
    (hF_ana.contDiffOn Complex.isOpen_halfPlaneReLtHalf.uniqueDiffOn).of_le le_top
  have hF_re : ContDiffOn ℝ ⊤ (fun t : ℝ ↦ (F (t : ℂ)).re) (Iio (1 / 2 : ℝ)) := by
    have hcomp : ContDiffOn ℝ ⊤ (F ∘ Complex.ofRealCLM) (Iio (1 / 2 : ℝ)) :=
      (hF_cd.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff.contDiffOn
        fun t ht ↦ by simpa using ht
    exact Complex.reCLM.contDiff.contDiffOn.comp hcomp (mapsTo_univ _ _)
  refine (hF_re.congr fun t ht ↦ ?_).of_le le_top
  simp only [F, ordinaryHypergeometricPfaff_ofReal a b c ht, Complex.ofReal_re]

private lemma deriv_ofReal_eq_re_deriv_complex {f : ℝ → ℝ} {F : ℂ → ℂ} {x : ℝ}
    (hx : x < 1 / 2) (hF : ∀ t : ℝ, t < 1 / 2 → F (t : ℂ) = (f t : ℂ))
    (hdiff : DifferentiableAt ℂ F (x : ℂ)) :
    HasDerivAt f (deriv F (x : ℂ)).re x ∧ deriv f x = (deriv F (x : ℂ)).re := by
  have hd_re : HasDerivAt (fun t : ℝ ↦ (F (t : ℂ)).re) (deriv F (x : ℂ)).re x := by
    have h1 : HasDerivAt (fun t : ℝ ↦ F (t : ℂ)) (deriv F (x : ℂ)) x :=
      hdiff.hasDerivAt.comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt x h1
  have hev : (fun t : ℝ ↦ (F (t : ℂ)).re) =ᶠ[𝓝 x] f := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
    rw [hF t ht, Complex.ofReal_re]
  have hdf := hd_re.congr_of_eventuallyEq hev.symm
  exact ⟨hdf, hdf.deriv⟩

/-- Exact derivative of `Real.ordinaryHypergeometricPfaff a b c` on `x < 1 / 2` when
`c + n ≠ 0` (`∀ n : ℕ`). -/
theorem hasDerivAt_ordinaryHypergeometricPfaff (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℝ} (hx : x < 1 / 2) :
    HasDerivAt (ordinaryHypergeometricPfaff a b c)
      (a * b / c * ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) x) x := by
  let F : ℂ → ℂ := Complex.ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) (c : ℂ)
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hc n
  have hxC : ((x : ℂ)).re < 1 / 2 := by simpa using hx
  have hdiff : DifferentiableAt ℂ F (x : ℂ) :=
    (Complex.analyticOnNhd_ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) (c : ℂ) (x : ℂ)
      hxC).differentiableAt
  have hd := (deriv_ofReal_eq_re_deriv_complex hx
    (fun t ht ↦ ordinaryHypergeometricPfaff_ofReal a b c ht) hdiff).1
  have hval : (deriv F (x : ℂ)).re =
      a * b / c * ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) x := by
    rw [Complex.deriv_ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) hcC hxC]
    have hnext := ordinaryHypergeometricPfaff_ofReal (a + 1) (b + 1) (c + 1) hx
    push_cast at hnext
    rw [hnext, show ((a : ℂ) * b / c *
        ((ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) x : ℝ) : ℂ)) =
        (((a * b / c * ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) x : ℝ) : ℂ)) by
      push_cast; rfl, Complex.ofReal_re]
  rwa [hval] at hd

/-- Derivative value of `Real.ordinaryHypergeometricPfaff a b c` on `x < 1 / 2` when
`c + n ≠ 0` (`∀ n : ℕ`). -/
theorem deriv_ordinaryHypergeometricPfaff (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℝ} (hx : x < 1 / 2) :
    deriv (ordinaryHypergeometricPfaff a b c) x =
      a * b / c * ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) x :=
  (hasDerivAt_ordinaryHypergeometricPfaff a b hc hx).deriv

/-- **Gauss's hypergeometric differential equation** for `Real.ordinaryHypergeometricPfaff` across
all `x < 1 / 2` when `c + n ≠ 0` (`∀ n : ℕ`). -/
theorem ordinaryHypergeometricPfaff_ode (a b : ℝ) {c : ℝ} (hc : ∀ n : ℕ, c + n ≠ 0)
    {x : ℝ} (hx : x < 1 / 2) :
    x * (1 - x) * deriv (deriv (ordinaryHypergeometricPfaff a b c)) x +
      (c - (a + b + 1) * x) * deriv (ordinaryHypergeometricPfaff a b c) x -
      a * b * ordinaryHypergeometricPfaff a b c x = 0 := by
  have hc1 : ∀ n : ℕ, (c + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℝ)] using hc (n + 1)
  have hnhd : deriv (ordinaryHypergeometricPfaff a b c) =ᶠ[𝓝 x]
      fun t ↦ a * b / c * ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) t := by
    filter_upwards [isOpen_Iio.mem_nhds hx] with t ht
    exact deriv_ordinaryHypergeometricPfaff a b hc ht
  rw [hnhd.deriv_eq, deriv_const_mul_field,
    deriv_ordinaryHypergeometricPfaff (a + 1) (b + 1) hc1 hx,
    deriv_ordinaryHypergeometricPfaff a b hc hx]
  let F : ℂ → ℂ := Complex.ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) (c : ℂ)
  have hcC : ∀ n : ℕ, (c : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hc n
  have hcC1 : ∀ n : ℕ, ((c : ℂ) + 1) + n ≠ 0 := fun n ↦ by
    simpa [add_assoc, Nat.cast_succ, add_comm (1 : ℂ)] using hcC (n + 1)
  have hxC : ((x : ℂ)).re < 1 / 2 := by simpa using hx
  have hode := Complex.ordinaryHypergeometricPfaff_ode (a : ℂ) (b : ℂ) hcC hxC
  have hd1 : deriv F (x : ℂ) =
      (a : ℂ) * b / c * Complex.ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) (x : ℂ) := by
    simpa using Complex.deriv_ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) hcC hxC
  have hFnhd : deriv F =ᶠ[𝓝 (x : ℂ)]
      fun w ↦ (a : ℂ) * b / c * Complex.ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) w := by
    filter_upwards [Complex.isOpen_halfPlaneReLtHalf.mem_nhds hxC] with w hw
    simpa using Complex.deriv_ordinaryHypergeometricPfaff (a : ℂ) (b : ℂ) hcC hw
  have hd2 : deriv (deriv F) (x : ℂ) =
      ((a : ℂ) * b / c) * (((a : ℂ) + 1) * ((b : ℂ) + 1) / ((c : ℂ) + 1) *
        Complex.ordinaryHypergeometricPfaff (a + 2) (b + 2) (c + 2) (x : ℂ)) := by
    rw [hFnhd.deriv_eq, deriv_const_mul_field]
    congr 1
    have h2' := Complex.deriv_ordinaryHypergeometricPfaff ((a : ℂ) + 1) ((b : ℂ) + 1) hcC1 hxC
    simpa [add_assoc, one_add_one_eq_two] using h2'
  have h0 := ordinaryHypergeometricPfaff_ofReal a b c hx
  have h1 := ordinaryHypergeometricPfaff_ofReal (a + 1) (b + 1) (c + 1) hx
  have h2 := ordinaryHypergeometricPfaff_ofReal (a + 2) (b + 2) (c + 2) hx
  push_cast at h1 h2
  have hode' : (x : ℂ) * (1 - (x : ℂ)) * (((a : ℂ) * b / c) * (((a : ℂ) + 1) * ((b : ℂ) + 1) /
      ((c : ℂ) + 1) * ((ordinaryHypergeometricPfaff (a + 2) (b + 2) (c + 2) x : ℝ) : ℂ))) +
    ((c : ℂ) - ((a : ℂ) + b + 1) * x) * (((a : ℂ) * b / c) *
      ((ordinaryHypergeometricPfaff (a + 1) (b + 1) (c + 1) x : ℝ) : ℂ)) -
    (a : ℂ) * b * ((ordinaryHypergeometricPfaff a b c x : ℝ) : ℂ) = 0 := by
    simpa only [F, hd2, hd1, h2, h1, h0] using hode
  have hre := congrArg Complex.re hode'
  norm_cast at hre
  simpa [add_assoc, one_add_one_eq_two] using hre

/-- **Two-branch Gamma connection inversion** (`z ↦ 1 / z`) for `Real.ordinaryHypergeometricPfaff`
on all `x < 0` when `c + n ≠ 0` (`∀ n : ℕ`) and `b - a ∉ ℤ`. -/
theorem ordinaryHypergeometricPfaff_connection_inv {a b c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hba : ∀ k : ℤ, b - a ≠ k) (hx : x < 0) :
    ordinaryHypergeometricPfaff a b c x =
      (Real.Gamma c * Real.Gamma (b - a) / (Real.Gamma (c - a) * Real.Gamma b)) *
          (-x) ^ (-a) * ordinaryHypergeometricPfaff a (a - c + 1) (a - b + 1) (1 / x) +
        (Real.Gamma c * Real.Gamma (a - b) / (Real.Gamma a * Real.Gamma (c - b))) *
          (-x) ^ (-b) * ordinaryHypergeometricPfaff b (b - c + 1) (b - a + 1) (1 / x) := by
  have hx1_pos : 0 < 1 - x := by linarith
  have hxneg_pos : 0 < -x := neg_pos.mpr hx
  have hx_sub_neg : x - 1 < 0 := by linarith
  have hw_mem : x / (x - 1) ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨div_pos_of_neg_of_neg hx hx_sub_neg, ?_⟩
    rw [div_lt_one_of_neg hx_sub_neg]
    linarith
  have hcab : ∀ k : ℤ, c - a - (c - b) ≠ k := fun k hk ↦ hba k (by linear_combination hk)
  have hconn := ordinaryHypergeometric_connection_one_sub hc hcab hw_mem
  have h1w : 1 - x / (x - 1) = 1 / (1 - x) := by
    field_simp [hx_sub_neg.ne, hx1_pos.ne']
    ring
  have h1inv : 1 - 1 / x = (1 - x) / (-x) := by
    field_simp [hx.ne]
    ring
  have hdivinv : (1 / x) / (1 / x - 1) = 1 / (1 - x) := by
    field_simp [hx.ne, hx_sub_neg.ne, hx1_pos.ne']
  have hp1 : (-x) ^ (-a) * (1 - 1 / x) ^ (-a) = (1 - x) ^ (-a) := by
    rw [h1inv, div_rpow hx1_pos.le hxneg_pos.le]
    field_simp [(rpow_pos_of_pos hxneg_pos (-a)).ne']
  have hp2 : (-x) ^ (-b) * (1 - 1 / x) ^ (-b) = (1 - x) ^ (-b) := by
    rw [h1inv, div_rpow hx1_pos.le hxneg_pos.le]
    field_simp [(rpow_pos_of_pos hxneg_pos (-b)).ne']
  have h1w_pow : (1 - x) ^ (-a) * (1 - x / (x - 1)) ^ (c - a - (c - b)) = (1 - x) ^ (-b) := by
    rw [h1w, one_div, inv_rpow hx1_pos.le, ← rpow_neg hx1_pos.le, ← rpow_add hx1_pos]
    congr 1
    ring
  have hccb : c - (c - b) = b := by ring
  have hpar3 : c - a - (c - b) = b - a := by ring
  rw [ordinaryHypergeometricPfaff_def, hconn, mul_add]
  congr 1
  · rw [ordinaryHypergeometricPfaff_def, hdivinv]
    have hpar1 : (a - b + 1) - (a - c + 1) = c - b := by ring
    have hpar2 : a + (c - b) - c + 1 = a - b + 1 := by ring
    rw [h1w, hpar1, hpar2, hccb, hpar3]
    linear_combination (Real.Gamma c * Real.Gamma (b - a) / (Real.Gamma (c - a) * Real.Gamma b)) *
      ordinaryHypergeometric a (c - b) (a - b + 1) (1 / (1 - x)) * (-hp1)
  · rw [ordinaryHypergeometricPfaff_def, hdivinv]
    have hpar1 : (b - a + 1) - (b - c + 1) = c - a := by ring
    have hpar2 : c - a - (c - b) + 1 = b - a + 1 := by ring
    have hsymm : ordinaryHypergeometric b (c - a) (b - a + 1) (1 / (1 - x)) =
        ordinaryHypergeometric (c - a) b (b - a + 1) (1 / (1 - x)) :=
      ordinaryHypergeometric_symm _ _ _ _
    rw [hpar1, hpar2, hccb, hsymm, h1w]
    calc (1 - x) ^ (-a) * ((1 / (1 - x)) ^ (c - a - (c - b)) *
            (Real.Gamma c * Real.Gamma (a + (c - b) - c) / (Real.Gamma a * Real.Gamma (c - b))) *
            ordinaryHypergeometric (c - a) b (b - a + 1) (1 / (1 - x)))
        = (Real.Gamma c * Real.Gamma (a - b) / (Real.Gamma a * Real.Gamma (c - b))) *
            ((1 - x) ^ (-a) * (1 / (1 - x)) ^ (c - a - (c - b))) *
            ordinaryHypergeometric (c - a) b (b - a + 1) (1 / (1 - x)) := by
          have ha_ab : a + (c - b) - c = a - b := by ring
          rw [ha_ab]; ring
      _ = (Real.Gamma c * Real.Gamma (a - b) / (Real.Gamma a * Real.Gamma (c - b))) *
            ((-x) ^ (-b) * (1 - 1 / x) ^ (-b)) *
            ordinaryHypergeometric (c - a) b (b - a + 1) (1 / (1 - x)) := by
          rw [← h1w, h1w_pow, hp2]
      _ = _ := by ring

/-- **DLMF 15.8.2 inversion formula** for `Real.ordinaryHypergeometricPfaff` on all `x < 0` when
`c + n ≠ 0` (`∀ n : ℕ`) and `b - a ∉ ℤ`. -/
theorem ordinaryHypergeometricPfaff_inv_neg {a b c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hba : ∀ k : ℤ, b - a ≠ k) (hx : x < 0) :
    Real.sin (Real.pi * (b - a)) / (Real.pi * Real.Gamma c) *
        ordinaryHypergeometricPfaff a b c x =
      (-x) ^ (-a) / (Real.Gamma b * Real.Gamma (c - a) * Real.Gamma (a - b + 1)) *
          ordinaryHypergeometricPfaff a (a - c + 1) (a - b + 1) (1 / x) -
        (-x) ^ (-b) / (Real.Gamma a * Real.Gamma (c - b) * Real.Gamma (b - a + 1)) *
          ordinaryHypergeometricPfaff b (b - c + 1) (b - a + 1) (1 / x) := by
  have hsin_ne : Real.sin (Real.pi * (b - a)) ≠ 0 := by
    rw [Ne, Real.sin_eq_zero_iff]
    rintro ⟨k, hk⟩
    exact hba k (mul_left_cancel₀ Real.pi_ne_zero (by linarith))
  have hGc_ne : Real.Gamma c ≠ 0 := by
    rw [Ne, Real.Gamma_eq_zero_iff]
    rintro ⟨m, hm⟩
    exact hc m (by linarith)
  have hGab1_ne : Real.Gamma (a - b + 1) ≠ 0 := by
    rw [Ne, Real.Gamma_eq_zero_iff]
    rintro ⟨m, hm⟩
    exact hba ((m : ℤ) + 1) (by push_cast; linarith)
  have hGba1_ne : Real.Gamma (b - a + 1) ≠ 0 := by
    rw [Ne, Real.Gamma_eq_zero_iff]
    rintro ⟨m, hm⟩
    exact hba (-(m + 1 : ℤ)) (by push_cast; linarith)
  have hrefl1 : Real.Gamma (b - a) * Real.Gamma (a - b + 1) =
      Real.pi / Real.sin (Real.pi * (b - a)) := by
    simpa [sub_eq_add_neg, add_assoc, add_comm (1 : ℝ)] using
      Real.Gamma_mul_Gamma_one_sub (b - a)
  have hrefl2 : Real.Gamma (a - b) * Real.Gamma (b - a + 1) =
      -(Real.pi / Real.sin (Real.pi * (b - a))) := by
    have h := Real.Gamma_mul_Gamma_one_sub (a - b)
    rw [show 1 - (a - b) = b - a + 1 by ring, show Real.pi * (a - b) = -(Real.pi * (b - a)) by ring,
      Real.sin_neg, div_neg] at h
    exact h
  have hGba_eq : Real.Gamma (b - a) =
      Real.pi / (Real.sin (Real.pi * (b - a)) * Real.Gamma (a - b + 1)) := by
    rw [eq_div_iff (mul_ne_zero hsin_ne hGab1_ne), mul_left_comm, hrefl1, mul_div_cancel₀ _ hsin_ne]
  have hGab_eq : Real.Gamma (a - b) =
      -(Real.pi / (Real.sin (Real.pi * (b - a)) * Real.Gamma (b - a + 1))) := by
    have h1 : Real.Gamma (a - b) * (Real.sin (Real.pi * (b - a)) * Real.Gamma (b - a + 1)) =
        -Real.pi := by
      rw [mul_left_comm, hrefl2, mul_neg, mul_div_cancel₀ _ hsin_ne]
    rw [← neg_div, eq_div_iff (mul_ne_zero hsin_ne hGba1_ne)]
    exact h1
  rw [ordinaryHypergeometricPfaff_connection_inv hc hba hx, mul_add, hGba_eq, hGab_eq]
  have hp1 : Real.sin (Real.pi * (b - a)) / (Real.pi * Real.Gamma c) *
      ((Real.Gamma c * (Real.pi / (Real.sin (Real.pi * (b - a)) * Real.Gamma (a - b + 1))) /
        (Real.Gamma (c - a) * Real.Gamma b)) * (-x) ^ (-a) *
        ordinaryHypergeometricPfaff a (a - c + 1) (a - b + 1) (1 / x)) =
      (-x) ^ (-a) / (Real.Gamma b * Real.Gamma (c - a) * Real.Gamma (a - b + 1)) *
        ordinaryHypergeometricPfaff a (a - c + 1) (a - b + 1) (1 / x) := by
    field_simp [hsin_ne, Real.pi_ne_zero, hGc_ne, hGab1_ne]
  have hp2 : Real.sin (Real.pi * (b - a)) / (Real.pi * Real.Gamma c) *
      ((Real.Gamma c * -(Real.pi / (Real.sin (Real.pi * (b - a)) * Real.Gamma (b - a + 1))) /
        (Real.Gamma a * Real.Gamma (c - b))) * (-x) ^ (-b) *
        ordinaryHypergeometricPfaff b (b - c + 1) (b - a + 1) (1 / x)) =
      -((-x) ^ (-b) / (Real.Gamma a * Real.Gamma (c - b) * Real.Gamma (b - a + 1)) *
        ordinaryHypergeometricPfaff b (b - c + 1) (b - a + 1) (1 / x)) := by
    field_simp [hsin_ne, Real.pi_ne_zero, hGc_ne, hGba1_ne]
  rw [hp1, hp2, ← sub_eq_add_neg]

/-- **DLMF 15.8.2 inversion formula with convergent `₂F₁(·; ·; ·; 1 / x)` series** on `x < -1`,
when `c + n ≠ 0` (`∀ n : ℕ`) and `b - a ∉ ℤ`. -/
theorem ordinaryHypergeometricPfaff_inv_lt_neg_one {a b c x : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hba : ∀ k : ℤ, b - a ≠ k) (hx : x < -1) :
    Real.sin (Real.pi * (b - a)) / (Real.pi * Real.Gamma c) *
        ordinaryHypergeometricPfaff a b c x =
      (-x) ^ (-a) / (Real.Gamma b * Real.Gamma (c - a) * Real.Gamma (a - b + 1)) *
          ordinaryHypergeometric a (a - c + 1) (a - b + 1) (1 / x) -
        (-x) ^ (-b) / (Real.Gamma a * Real.Gamma (c - b) * Real.Gamma (b - a + 1)) *
          ordinaryHypergeometric b (b - c + 1) (b - a + 1) (1 / x) := by
  have hx0 : x < 0 := hx.trans (by norm_num)
  have h1x_gt : -1 < 1 / x := (lt_div_iff_of_neg hx0).mpr (by linarith)
  have h1x_lt : 1 / x < 1 / 2 := (one_div_neg.mpr hx0).trans (by norm_num)
  have hc1 : ∀ n : ℕ, (a - b + 1) + n ≠ 0 := fun n hn ↦
    hba ((n : ℤ) + 1) (by push_cast; linarith)
  have hc2 : ∀ n : ℕ, (b - a + 1) + n ≠ 0 := fun n hn ↦
    hba (-(n + 1 : ℤ)) (by push_cast; linarith)
  have hinv := ordinaryHypergeometricPfaff_inv_neg hc hba hx0
  rwa [ordinaryHypergeometricPfaff_eq_of_Ioo a (a - c + 1) hc1 h1x_gt h1x_lt,
    ordinaryHypergeometricPfaff_eq_of_Ioo b (b - c + 1) hc2 h1x_gt h1x_lt] at hinv

private lemma ordinaryHypergeometric_sub_one_isBigO_atZero (α β : ℝ) {γ : ℝ}
    (hγ : ∀ n : ℕ, γ + n ≠ 0) :
    (fun w : ℝ ↦ ordinaryHypergeometric α β γ w - 1) =O[𝓝 (0 : ℝ)] id := by
  have hd : HasDerivAt (ordinaryHypergeometric α β γ)
      (α * β / γ * ordinaryHypergeometric (α + 1) (β + 1) (γ + 1) 0) 0 :=
    hasDerivAt_ordinaryHypergeometric α β hγ (by norm_num)
  have h := hd.isBigO_sub
  exact (by simpa only [ordinaryHypergeometric_zero, sub_zero] using h :
    (fun w : ℝ ↦ ordinaryHypergeometric α β γ w - 1) =O[𝓝 (0 : ℝ)] fun w ↦ w)

private lemma rpow_mul_inv_pfaff_sub_isBigO_atBot {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hba : ∀ k : ℤ, b - a ≠ k) (hab : a < b) :
    (fun x : ℝ ↦ (-x) ^ a * ordinaryHypergeometricPfaff a b c x -
        Real.Gamma c * Real.Gamma (b - a) / (Real.Gamma (c - a) * Real.Gamma b)) =O[atBot]
      fun x : ℝ ↦ (-x) ^ (-min (1 : ℝ) (b - a)) := by
  have h1x_atTop : Tendsto (fun x : ℝ ↦ 1 / x) atBot (𝓝 (0 : ℝ)) :=
    tendsto_const_nhds.div_atBot tendsto_id
  have hc1 : ∀ n : ℕ, (a - b + 1) + n ≠ 0 := fun n hn ↦
    hba ((n : ℤ) + 1) (by push_cast; linarith)
  have hc2 : ∀ n : ℕ, (b - a + 1) + n ≠ 0 := fun n hn ↦
    hba (-(n + 1 : ℤ)) (by push_cast; linarith)
  have ho1 := (ordinaryHypergeometric_sub_one_isBigO_atZero a (a - c + 1) hc1).comp_tendsto
    h1x_atTop
  have ho2 : (fun x : ℝ ↦ ordinaryHypergeometric b (b - c + 1) (b - a + 1) (1 / x)) =O[atBot]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hlim : Tendsto (fun x : ℝ ↦ ordinaryHypergeometric b (b - c + 1) (b - a + 1) (1 / x))
        atBot (𝓝 1) := by
      have hcont := (hasDerivAt_ordinaryHypergeometric b (b - c + 1) hc2
        (by norm_num : ‖(0 : ℝ)‖ < 1)).continuousAt
      have hlim' := hcont.tendsto.comp h1x_atTop
      rwa [ordinaryHypergeometric_zero] at hlim'
    exact hlim.isBigO_one ℝ
  let C1 : ℝ := Real.Gamma c * Real.Gamma (b - a) / (Real.Gamma (c - a) * Real.Gamma b)
  let C2 : ℝ := Real.Gamma c * Real.Gamma (a - b) / (Real.Gamma a * Real.Gamma (c - b))
  have hm_pos : 0 < min (1 : ℝ) (b - a) := lt_min zero_lt_one (sub_pos.mpr hab)
  have hid_bound : (fun x : ℝ ↦ (1 / x : ℝ)) =O[atBot]
      fun x : ℝ ↦ (-x) ^ (-min (1 : ℝ) (b - a)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_le_atBot (-1)] with x hx
    have hxneg : 1 ≤ -x := by linarith
    have hx_pos : 0 < -x := by linarith
    rw [Real.norm_eq_abs, abs_div, abs_one, abs_of_neg (by linarith : x < 0),
      Real.norm_of_nonneg (rpow_nonneg hx_pos.le _), one_mul, one_div,
      ← rpow_neg_one (-x)]
    exact rpow_le_rpow_of_exponent_le hxneg (by linarith [min_le_left (1 : ℝ) (b - a)])
  have hba_bound : (fun x : ℝ ↦ (-x) ^ (a - b)) =O[atBot]
      fun x : ℝ ↦ (-x) ^ (-min (1 : ℝ) (b - a)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_le_atBot (-1)] with x hx
    have hxneg : 1 ≤ -x := by linarith
    have hx_pos : 0 < -x := by linarith
    rw [Real.norm_of_nonneg (rpow_nonneg hx_pos.le _),
      Real.norm_of_nonneg (rpow_nonneg hx_pos.le _), one_mul]
    exact rpow_le_rpow_of_exponent_le hxneg (by linarith [min_le_right (1 : ℝ) (b - a)])
  have heq : (fun x : ℝ ↦ (-x) ^ a * ordinaryHypergeometricPfaff a b c x - C1) =ᶠ[atBot]
      fun x : ℝ ↦ C1 * (ordinaryHypergeometric a (a - c + 1) (a - b + 1) (1 / x) - 1) +
        C2 * ((-x) ^ (a - b) * ordinaryHypergeometric b (b - c + 1) (b - a + 1) (1 / x)) := by
    filter_upwards [eventually_lt_atBot (-1)] with x hx
    have hx0 : x < 0 := hx.trans (by norm_num)
    have hx_pos : 0 < -x := neg_pos.mpr hx0
    have h1x_gt : -1 < 1 / x := (lt_div_iff_of_neg hx0).mpr (by linarith)
    have h1x_lt : 1 / x < 1 / 2 := (one_div_neg.mpr hx0).trans (by norm_num)
    have hconn := ordinaryHypergeometricPfaff_connection_inv hc hba hx0
    rw [ordinaryHypergeometricPfaff_eq_of_Ioo a (a - c + 1) hc1 h1x_gt h1x_lt,
      ordinaryHypergeometricPfaff_eq_of_Ioo b (b - c + 1) hc2 h1x_gt h1x_lt] at hconn
    change (-x) ^ a * ordinaryHypergeometricPfaff a b c x - C1 = _
    rw [hconn, mul_add]
    have ha1 : (-x) ^ a * (-x) ^ (-a) = 1 := by
      rw [← rpow_add hx_pos, add_neg_cancel, rpow_zero]
    have hab1 : (-x) ^ a * (-x) ^ (-b) = (-x) ^ (a - b) := by
      rw [← rpow_add hx_pos, sub_eq_add_neg]
    calc (-x) ^ a * (C1 * (-x) ^ (-a) * ordinaryHypergeometric a (a - c + 1) (a - b + 1) (1 / x)) +
          (-x) ^ a * (C2 * (-x) ^ (-b) * ordinaryHypergeometric b (b - c + 1) (b - a + 1) (1 / x)) -
          C1
        = C1 * ((-x) ^ a * (-x) ^ (-a)) *
            ordinaryHypergeometric a (a - c + 1) (a - b + 1) (1 / x) +
          C2 * ((-x) ^ a * (-x) ^ (-b)) *
            ordinaryHypergeometric b (b - c + 1) (b - a + 1) (1 / x) - C1 := by ring
      _ = _ := by rw [ha1, hab1]; ring
  have hpart1 := (ho1.trans hid_bound).const_mul_left C1
  have hpart2 := ((hba_bound.mul ho2).congr_right fun x ↦ mul_one _).const_mul_left C2
  exact (hpart1.add hpart2).congr' heq.symm EventuallyEq.rfl

/-- **Asymptotic remainder estimate as `x → -∞`**: for `c + n ≠ 0` (`∀ n : ℕ`), `b - a ∉ ℤ`, and
`a < b`,
`(-x) ^ a * ordinaryHypergeometricPfaff a b c x - Γ(c) Γ(b - a) / (Γ(c - a) Γ(b))` is
`O((-x) ^ (-min 1 (b - a)))` as `x → -∞`. -/
theorem rpow_mul_ordinaryHypergeometricPfaff_sub_isBigO {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hba : ∀ k : ℤ, b - a ≠ k) (hab : a < b) :
    (fun x : ℝ ↦ (-x) ^ a * ordinaryHypergeometricPfaff a b c x -
        Real.Gamma c * Real.Gamma (b - a) / (Real.Gamma (c - a) * Real.Gamma b)) =O[atBot]
      fun x : ℝ ↦ (-x) ^ (-min (1 : ℝ) (b - a)) :=
  rpow_mul_inv_pfaff_sub_isBigO_atBot hc hba hab

/-- **Leading-order limit as `x → -∞`**: for `c + n ≠ 0` (`∀ n : ℕ`), `b - a ∉ ℤ`, and `a < b`,
`(-x) ^ a * ordinaryHypergeometricPfaff a b c x → Γ(c) Γ(b - a) / (Γ(c - a) Γ(b))`. -/
theorem tendsto_rpow_mul_ordinaryHypergeometricPfaff_atBot {a b c : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hba : ∀ k : ℤ, b - a ≠ k) (hab : a < b) :
    Tendsto (fun x : ℝ ↦ (-x) ^ a * ordinaryHypergeometricPfaff a b c x) atBot
      (𝓝 (Real.Gamma c * Real.Gamma (b - a) / (Real.Gamma (c - a) * Real.Gamma b))) := by
  have hm_pos : 0 < min (1 : ℝ) (b - a) := lt_min zero_lt_one (sub_pos.mpr hab)
  have hneg_atTop : Tendsto (fun x : ℝ ↦ -x) atBot atTop := tendsto_neg_atBot_atTop
  have hrpow_zero : Tendsto (fun x : ℝ ↦ (-x) ^ (-min (1 : ℝ) (b - a))) atBot (𝓝 0) :=
    (tendsto_rpow_neg_atTop hm_pos).comp hneg_atTop
  have hzero := (rpow_mul_ordinaryHypergeometricPfaff_sub_isBigO hc hba hab).trans_tendsto
    hrpow_zero
  simpa using hzero.add_const
    (Real.Gamma c * Real.Gamma (b - a) / (Real.Gamma (c - a) * Real.Gamma b))

/-! ### 3. Non-Vacuity and Sharpness Witnesses -/

/-- **Non-vacuity witness outside the unit disk**: at `a = -1`, `b = 1`, `c = 2`, `x = -2`,
`Real.ordinaryHypergeometricPfaff (-1) 1 2 (-2) = 2` (matching `1 - x / 2` beyond `x = -1`),
and parameter symmetry gives `Real.ordinaryHypergeometricPfaff 1 (-1) 2 (-2) = 2`. -/
theorem ordinaryHypergeometricPfaff_witness :
    ordinaryHypergeometricPfaff (-1 : ℝ) 1 2 (-2) = 2 ∧
      ordinaryHypergeometricPfaff (1 : ℝ) (-1) 2 (-2) = 2 := by
  have hc : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have hlhs : ordinaryHypergeometricPfaff (-1 : ℝ) 1 2 (-2) = 2 := by
    rw [ordinaryHypergeometricPfaff_def, show (-(-1 : ℝ)) = 1 by ring,
      show (1 - (-2 : ℝ)) ^ (1 : ℝ) = 3 by norm_num,
      show (2 : ℝ) - 1 = 1 by norm_num,
      show (-2 : ℝ) / ((-2 : ℝ) - 1) = (2 / 3 : ℝ) by norm_num,
      show (-1 : ℝ) = -((1 : ℕ) : ℝ) by simp,
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 1]
    simp [Finset.sum_range_succ, ordinaryHypergeometricCoefficient]
    norm_num
  have hsymm : ordinaryHypergeometricPfaff (1 : ℝ) (-1) 2 (-2) =
      ordinaryHypergeometricPfaff (-1 : ℝ) 1 2 (-2) :=
    ordinaryHypergeometricPfaff_symm 1 (-1) hc (by norm_num)
  exact ⟨hlhs, hsymm.trans hlhs⟩

/-- **Resonance sharpness counterexample for DLMF 15.8.2**: when `b - a = 1 ∈ ℤ` (at `a = 1`,
`b = 2`, `c = 3`, `x = -2`), `Real.sin (π * (b - a)) = 0` so the LHS of DLMF 15.8.2 vanishes while
the RHS evaluates to `-1 / 4 ≠ 0`, showing the non-integer hypothesis `b - a ∉ ℤ` in
`Real.ordinaryHypergeometricPfaff_inv_neg` cannot be dropped. -/
theorem ordinaryHypergeometricPfaff_pole_counterexample :
    Real.sin (Real.pi * ((2 : ℝ) - 1)) / (Real.pi * Real.Gamma 3) *
        ordinaryHypergeometricPfaff (1 : ℝ) 2 3 (-2) ≠
      (-(-2 : ℝ)) ^ (-(1 : ℝ)) /
            (Real.Gamma 2 * Real.Gamma (3 - 1) * Real.Gamma (1 - 2 + 1)) *
          ordinaryHypergeometricPfaff (1 : ℝ) (1 - 3 + 1) (1 - 2 + 1) (1 / (-2 : ℝ)) -
        (-(-2 : ℝ)) ^ (-(2 : ℝ)) /
            (Real.Gamma 1 * Real.Gamma (3 - 2) * Real.Gamma (2 - 1 + 1)) *
          ordinaryHypergeometricPfaff (2 : ℝ) (2 - 3 + 1) (2 - 1 + 1) (1 / (-2 : ℝ)) := by
  have hL : Real.sin (Real.pi * ((2 : ℝ) - 1)) / (Real.pi * Real.Gamma 3) *
      ordinaryHypergeometricPfaff (1 : ℝ) 2 3 (-2) = 0 := by
    simp [show (2 : ℝ) - 1 = 1 by norm_num]
  have hR1 : (-(-2 : ℝ)) ^ (-(1 : ℝ)) /
        (Real.Gamma 2 * Real.Gamma (3 - 1) * Real.Gamma (1 - 2 + 1)) *
      ordinaryHypergeometricPfaff (1 : ℝ) (1 - 3 + 1) (1 - 2 + 1) (1 / (-2 : ℝ)) = 0 := by
    simp [show (1 : ℝ) - 2 + 1 = 0 by norm_num]
  have hpf2 : ordinaryHypergeometricPfaff (2 : ℝ) (2 - 3 + 1) (2 - 1 + 1) (1 / (-2 : ℝ)) = 1 := by
    have hc : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
    rw [show (2 : ℝ) - 3 + 1 = 0 by norm_num, show (2 : ℝ) - 1 + 1 = 2 by norm_num,
      ordinaryHypergeometricPfaff_eq_of_Ioo 2 0 hc (by norm_num) (by norm_num),
      ordinaryHypergeometric_symm,
      show (0 : ℝ) = -((0 : ℕ) : ℝ) by simp,
      Hypergeometric.ordinaryHypergeometric_neg_natCast_eq_sum 0]
    simp [ordinaryHypergeometricCoefficient]
  have hG2 : Real.Gamma (2 : ℝ) = 1 := by
    simp
  have hR2 : (-(-2 : ℝ)) ^ (-(2 : ℝ)) /
        (Real.Gamma 1 * Real.Gamma (3 - 2) * Real.Gamma (2 - 1 + 1)) *
      ordinaryHypergeometricPfaff (2 : ℝ) (2 - 3 + 1) (2 - 1 + 1) (1 / (-2 : ℝ)) = 1 / 4 := by
    rw [hpf2, show (3 : ℝ) - 2 = 1 by norm_num, show (2 : ℝ) - 1 + 1 = 2 by norm_num,
      Real.Gamma_one, hG2]
    norm_num
  rw [hL, hR1, hR2]
  norm_num

end Real

end
