module

public import PaperLib.Analysis.SpecialFunctions.LegendreFirstKind.Basic

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Convex
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.RegularizedHypergeometric.Gauss

/-!
# Raising Operator, Rodrigues Formula, and Recurrences for Associated Legendre Functions

This module establishes the differential raising operator, the Rodrigues polynomial formula on
$(1, \infty)$, negative-order symmetry for integer degrees, the three-term degree and order
recurrences for `Complex.assocLegendreFirst` and `Real.assocLegendreFirst`, and the companion
derivative identities for `Polynomial.legendre`.

## Main declarations

* `Complex.hasDerivAt_regularizedGaussHGFun_arg`: termwise derivative of
  `regularizedGaussHGFun a b c` on `‖w‖ < 1`.
* `Real.hasDerivAt_assocLegendreFirst_right`, `Real.assocLegendreFirst_order_add_one`:
  argument derivative and raising operator
  $P_\nu^{\mu+1}(x) = \sqrt{x^2-1}\,\frac{d}{dx}P_\nu^\mu(x) -
  \frac{\mu x}{\sqrt{x^2-1}}P_\nu^\mu(x)$ on $(1, \infty)$.
* `Real.assocLegendreFirst_natCast_zero_order`,
  `Real.assocLegendreFirst_natCast_eq_rpow_mul_iterate_derivative_legendre`:
  $P_p^0(x) = P_p(x)$ and Rodrigues formula $P_p^m(x) = (x^2 - 1)^{m/2} P_p^{(m)}(x)$ on
  $(1, \infty)$.
* `Complex.assocLegendreFirst_natCast_neg_natCast`, `Real.assocLegendreFirst_natCast_neg_natCast`:
  negative-order symmetry $P_p^{-m} = \frac{(p - m)!}{(p + m)!} P_p^m$ for `m ≤ p`.
* `Complex.three_term_assocLegendreFirst`, `Real.three_term_assocLegendreFirst`,
  `Real.assocLegendreFirst_order_recurrence`: three-term degree and order recurrences.
* `Polynomial.derivative_legendre_succ_sub_pred`,
  `Polynomial.mul_iterate_derivative_legendre_sub_pred`: Legendre polynomial derivative identities.

## References

* Howard S. Cohl, *Fourier expansions for a logarithmic fundamental solution of the polyharmonic
  equation*, arXiv:1202.1811 (2012) (source licensed under CC-PDDC).
-/

@[expose] public section

noncomputable section

open Filter Finset Polynomial
open scoped Nat Real Topology

namespace Complex

private lemma ascPochhammer_ofReal' (n : ℕ) (r : ℝ) :
    (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) = (ascPochhammer ℂ n).eval (r : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih => simp [ascPochhammer_succ_eval, ih]

private lemma ascPochhammer_succ_left_eval {R : Type*} [CommRing R] (n : ℕ) (a : R) :
    (ascPochhammer R (n + 1)).eval a = a * (ascPochhammer R n).eval (a + 1) := by
  have h1 : (X + 1 : R[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ R) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_neg_natCast_mul_add (p j : ℕ) (hjp : j ≤ p) :
    (ascPochhammer ℂ j).eval (-(p : ℂ)) * (((p - j)! : ℕ) : ℂ) =
      (-1 : ℂ) ^ j * (p ! : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hjp' : j ≤ p := Nat.le_of_succ_le hjp
    have hfac : ((p - j)! : ℂ) = ((p - j : ℕ) : ℂ) * (((p - (j + 1))! : ℕ) : ℂ) := by
      have hsub : p - j = (p - (j + 1)) + 1 := by omega
      rw [hsub, Nat.factorial_succ]; push_cast; ring
    have ih' := ih hjp'
    rw [ascPochhammer_succ_eval, mul_assoc]
    have hmul : (-(p : ℂ) + (j : ℂ)) * (((p - (j + 1))! : ℕ) : ℂ) = -(((p - j)! : ℕ) : ℂ) := by
      rw [hfac, Nat.cast_sub hjp']; ring
    calc (ascPochhammer ℂ j).eval (-(p : ℂ)) * ((-(p : ℂ) + j) * (((p - (j + 1))! : ℕ) : ℂ))
        = -((ascPochhammer ℂ j).eval (-(p : ℂ)) * (((p - j)! : ℕ) : ℂ)) := by rw [hmul]; ring
      _ = (-1 : ℂ) ^ (j + 1) * (p ! : ℂ) := by rw [ih', pow_succ]; ring

private lemma ascPochhammer_natCast_succ_mul_factorial (p j : ℕ) :
    (ascPochhammer ℂ j).eval ((p : ℂ) + 1) * (p ! : ℂ) = ((p + j)! : ℂ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, mul_assoc, mul_comm ((p : ℂ) + 1 + j), ← mul_assoc, ih,
      show p + (j + 1) = (p + j) + 1 by ring, Nat.factorial_succ]
    push_cast; ring

/-! ### 1. Termwise Argument Derivative of `regularizedGaussHGFun` -/

/-- Termwise derivative in the argument `w` of `Complex.regularizedGaussHGFun a b c` on
`‖w‖ < 1`, given as `HasSum`. -/
theorem hasSum_deriv_regularizedGaussHGFun_arg (a b c : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ ↦ ((n : ℂ) + 1) *
        (((ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b) /
          ((n + 1)! * Gamma (c + (n + 1)))) * w ^ n)
      (deriv (regularizedGaussHGFun a b c) w) := by
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  let R : ℝ := (‖w‖ + 1) / 2
  have hR0 : 0 < R := by dsimp [R]; linarith
  have hR1 : R < 1 := by dsimp [R]; linarith
  have hwR : w ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]; dsimp [R]; linarith
  let C : ℕ → ℂ := fun m ↦ ((ascPochhammer ℂ m).eval a * (ascPochhammer ℂ m).eval b) /
    (m ! * Gamma (c + m))
  let g : ℕ → ℂ → ℂ := fun m z ↦ C m * z ^ m
  let g' : ℕ → ℂ → ℂ := fun m z ↦ (m : ℂ) * C m * z ^ (m - 1)
  have hg_deriv : ∀ m z, z ∈ Metric.ball (0 : ℂ) R → HasDerivAt (g m) (g' m z) z := fun m z _ ↦
    ((hasDerivAt_pow m z).const_mul (C m)).congr_deriv (by dsimp only [g']; ring)
  let r : ℝ := (R + 1) / 2
  have hr0 : 0 ≤ r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hRr : R < r := by dsimp [r]; linarith
  have hq : ‖R / r‖ < 1 := by
    rw [Real.norm_of_nonneg (div_nonneg hR0.le (by linarith)), div_lt_one (by linarith)]; exact hRr
  have hsum_q := summable_pow_mul_geometric_of_norm_lt_one 1 hq
  let M0 : ℝ := ∑' k : ℕ, (k : ℝ) ^ 1 * (R / r) ^ k
  have hsum_bd : Summable fun m : ℕ ↦ ‖C m‖ * ((m : ℝ) * R ^ (m - 1)) := by
    have hs := (((Complex.hasSum_regularizedGaussHGFun a b c (z := (r : ℂ))
      (by simpa [Complex.norm_real, abs_of_nonneg hr0] using hr1)).congr_fun fun m ↦ by
        rw [coeff_regularizedGaussHGFunSeries]).summable).norm.mul_left
      (M0 * R⁻¹)
    refine hs.of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
    cases m with
    | zero => simp only [CharP.cast_eq_zero, zero_mul, mul_zero]; positivity
    | succ k =>
      have hle : ((k + 1 : ℕ) : ℝ) * (R / r) ^ (k + 1) ≤ M0 := by
        simpa only [M0, pow_one] using hsum_q.le_tsum (k + 1) (fun j _ ↦ by positivity)
      rw [Nat.add_sub_cancel]
      calc ‖C (k + 1)‖ * (((k + 1 : ℕ) : ℝ) * R ^ k)
          = ‖C (k + 1)‖ * r ^ (k + 1) * (((k + 1 : ℕ) : ℝ) * (R / r) ^ (k + 1) * R⁻¹) := by
            rw [div_pow R r (k + 1), pow_succ R k]; field_simp [hR0.ne', (by linarith : r ≠ 0)]
        _ ≤ ‖C (k + 1)‖ * r ^ (k + 1) * (M0 * R⁻¹) := by gcongr
        _ = M0 * R⁻¹ * (‖C (k + 1)‖ * r ^ (k + 1)) := by ring
  let u : ℕ → ℝ := fun m ↦ ‖C m‖ * ((m : ℝ) * R ^ (m - 1))
  have hg_bound : ∀ m z, z ∈ Metric.ball (0 : ℂ) R → ‖g' m z‖ ≤ u m := by
    intro m z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    dsimp only [g', u]
    rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    calc (m : ℝ) * ‖C m‖ * ‖z‖ ^ (m - 1) ≤ (m : ℝ) * ‖C m‖ * R ^ (m - 1) := by gcongr
      _ = ‖C m‖ * ((m : ℝ) * R ^ (m - 1)) := by ring
  have hg0 : Summable (fun m ↦ g m 0) :=
    ((Complex.hasSum_regularizedGaussHGFun a b c (z := (0 : ℂ)) (by simp)).congr_fun fun m ↦ by
      rw [coeff_regularizedGaussHGFunSeries]).summable
  have hd := hasDerivAt_tsum_of_isPreconnected (t := Metric.ball (0 : ℂ) R) (y₀ := 0) hsum_bd
    Metric.isOpen_ball (convex_ball (0 : ℂ) R).isPreconnected hg_deriv hg_bound
    (Metric.mem_ball_self hR0) hg0 hwR
  have hd' : HasDerivAt (regularizedGaussHGFun a b c) (∑' m, g' m w) w :=
    hd.congr_of_eventuallyEq (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hwR)
      fun z hz ↦ ((Complex.hasSum_regularizedGaussHGFun a b c (lt_trans
        (by simpa [Metric.mem_ball, dist_zero_right] using hz) hR1)).congr_fun fun m ↦ by
          rw [coeff_regularizedGaussHGFunSeries]).tsum_eq.symm)
  have hsumm_g' : Summable (fun m ↦ g' m w) :=
    Summable.of_norm_bounded hsum_bd (fun m ↦ hg_bound m w hwR)
  have hhas : HasSum (fun n : ℕ ↦ g' (n + 1) w) (∑' m : ℕ, g' m w) := by
    rw [hsumm_g'.tsum_eq_zero_add]
    have hg0' : g' 0 w = 0 := by simp [g']
    rw [hg0', zero_add]
    exact ((summable_nat_add_iff 1).mpr hsumm_g').hasSum
  rw [hd'.deriv]
  refine hhas.congr_fun fun n ↦ ?_
  dsimp only [g', C]
  push_cast
  simp

/-- Termwise derivative in the argument `w` of `Complex.regularizedGaussHGFun a b c` on
`‖w‖ < 1`. -/
theorem hasDerivAt_regularizedGaussHGFun_arg (a b c : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasDerivAt (regularizedGaussHGFun a b c)
      (∑' n : ℕ, ((n : ℂ) + 1) *
        (((ascPochhammer ℂ (n + 1)).eval a * (ascPochhammer ℂ (n + 1)).eval b) /
          ((n + 1)! * Gamma (c + (n + 1)))) * w ^ n) w := by
  have hs := hasSum_deriv_regularizedGaussHGFun_arg a b c hw
  have han : DifferentiableAt ℂ (regularizedGaussHGFun a b c) w :=
    (analyticOnNhd_regularizedHGFun_of_card_eq_add_one (a := {a, b}) (b := {c}) rfl w
      (by rw [Metric.mem_eball, edist_dist, dist_zero_right]; exact ENNReal.ofReal_lt_one.mpr hw)
    ).differentiableAt
  rw [hs.tsum_eq]
  exact han.hasDerivAt

private lemma order_add_one_coeff (ν μ : ℂ) (n : ℕ) :
    (-μ + (n + 1 : ℂ)) * (((ascPochhammer ℂ (n + 1)).eval (-ν) *
        (ascPochhammer ℂ (n + 1)).eval (-ν - μ)) / ((n + 1)! * Gamma (1 - μ + (n + 1 : ℕ)))) +
      (ν - n) * (((ascPochhammer ℂ n).eval (-ν) * (ascPochhammer ℂ n).eval (-ν - μ)) /
        (n ! * Gamma (1 - μ + n))) =
      ((ascPochhammer ℂ (n + 1)).eval (-ν) * (ascPochhammer ℂ (n + 1)).eval (-ν - (μ + 1))) /
        ((n + 1)! * Gamma (1 - (μ + 1) + (n + 1 : ℕ))) := by
  have hG1 : (Gamma (1 - μ + (n : ℂ)))⁻¹ =
      (1 - μ + (n : ℂ)) * (Gamma (1 - μ + ((n + 1 : ℕ) : ℂ)))⁻¹ := by
    rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 - μ + (n : ℂ))]
    push_cast; ring_nf
  have hG2 : (Gamma (1 - (μ + 1) + ((n + 1 : ℕ) : ℂ)))⁻¹ =
      (1 - μ + (n : ℂ)) * (Gamma (1 - μ + ((n + 1 : ℕ) : ℂ)))⁻¹ := by
    rw [show (1 - (μ + 1) + ((n + 1 : ℕ) : ℂ)) = 1 - μ + (n : ℂ) by push_cast; ring]
    exact hG1
  have hP1 : (ascPochhammer ℂ (n + 1)).eval (-ν) =
      (ascPochhammer ℂ n).eval (-ν) * (-ν + (n : ℂ)) := ascPochhammer_succ_eval _ _
  have hP2 : (ascPochhammer ℂ (n + 1)).eval (-ν - μ) =
      (ascPochhammer ℂ n).eval (-ν - μ) * (-ν - μ + (n : ℂ)) := ascPochhammer_succ_eval _ _
  have hP3 : (ascPochhammer ℂ (n + 1)).eval (-ν - (μ + 1)) =
      (-ν - (μ + 1)) * (ascPochhammer ℂ n).eval (-ν - μ) := by
    rw [ascPochhammer_succ_left_eval, show (-ν - (μ + 1) + 1 : ℂ) = -ν - μ by ring]
  have hfac : (((n + 1)! : ℕ) : ℂ) = ((n : ℂ) + 1) * (n ! : ℂ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  simp only [div_eq_mul_inv, mul_inv]
  rw [hG1, hG2, hP1, hP2, hP3, hfac]
  have hn1_ne : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp [hn1_ne]
  ring

private lemma regularizedGaussHGFun_order_add_one (ν μ : ℂ) {w : ℂ} (hw : ‖w‖ < 1) :
    (ν * w - μ) * regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) w +
      w * (1 - w) * deriv (regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ)) w =
      regularizedGaussHGFun (-ν) (-ν - (μ + 1)) (1 - (μ + 1)) w := by
  let c : ℕ → ℂ := fun n ↦
    ((ascPochhammer ℂ n).eval (-ν) * (ascPochhammer ℂ n).eval (-ν - μ)) /
      (n ! * Gamma (1 - μ + n))
  let d : ℕ → ℂ := fun n ↦
    ((ascPochhammer ℂ n).eval (-ν) * (ascPochhammer ℂ n).eval (-ν - (μ + 1))) /
      (n ! * Gamma (1 - (μ + 1) + n))
  have hF := (Complex.hasSum_regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) hw).congr_fun fun n ↦ by
    rw [coeff_regularizedGaussHGFunSeries]
  have hF' := hasSum_deriv_regularizedGaussHGFun_arg (-ν) (-ν - μ) (1 - μ) hw
  have hR := (Complex.hasSum_regularizedGaussHGFun (-ν) (-ν - (μ + 1)) (1 - (μ + 1)) hw).congr_fun
    fun n ↦ by rw [coeff_regularizedGaussHGFunSeries]
  have h1 : HasSum (fun n : ℕ ↦ (-μ * c (n + 1)) * w ^ (n + 1))
      (-μ * regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) w - (-μ * c 0)) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr (hF.mul_left (-μ))
    simp only [Finset.sum_range_one, pow_zero, mul_one] at hshift
    exact hshift.congr_fun fun n ↦ by dsimp only [c]; ring
  have h2 : HasSum (fun n : ℕ ↦ (ν * c n) * w ^ (n + 1))
      (ν * w * regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) w) := by
    refine (hF.mul_left (ν * w)).congr_fun fun n ↦ ?_
    dsimp only [c]; rw [pow_succ]; ring
  have h3 : HasSum (fun n : ℕ ↦ ((n + 1 : ℂ) * c (n + 1)) * w ^ (n + 1))
      (w * deriv (regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ)) w) := by
    refine (hF'.mul_left w).congr_fun fun n ↦ ?_
    dsimp only [c]; push_cast; rw [pow_succ]; ring
  have h4 : HasSum (fun n : ℕ ↦ (-(n : ℂ) * c n) * w ^ (n + 1))
      (-(w * (w * deriv (regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ)) w))) := by
    have hwF' : HasSum (fun n : ℕ ↦ (n : ℂ) * c n * w ^ n)
        (w * deriv (regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ)) w) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [range_one, sum_singleton, Nat.cast_zero, zero_mul, sub_zero]
      exact h3.congr_fun fun n ↦ by push_cast; ring
    have hwF'' : HasSum (fun n : ℕ ↦ (-(n : ℂ) * c n) * w ^ (n + 1))
        (-w * (w * deriv (regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ)) w)) :=
      (hwF'.mul_left (-w)).congr_fun fun n ↦ by rw [pow_succ]; ring
    simpa only [neg_mul] using hwF''
  have hR_shift : HasSum (fun n : ℕ ↦ d (n + 1) * w ^ (n + 1))
      (regularizedGaussHGFun (-ν) (-ν - (μ + 1)) (1 - (μ + 1)) w - d 0) := by
    have hshift := (hasSum_nat_add_iff' 1).mpr hR
    simpa only [Finset.sum_range_one, pow_zero, mul_one] using hshift
  have hsum_lhs : HasSum (fun n : ℕ ↦ d (n + 1) * w ^ (n + 1))
      ((-μ * regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) w - -μ * c 0) +
        w * deriv (regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ)) w +
        ν * w * regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) w +
        -(w * (w * deriv (regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ)) w))) := by
    refine (((h1.add h3).add h2).add h4).congr_fun fun n ↦ ?_
    dsimp only [c, d]
    rw [← order_add_one_coeff ν μ n]
    ring
  have hd0 : -μ * c 0 = d 0 := by
    dsimp only [c, d]
    simp only [ascPochhammer_zero, eval_one, mul_one, Nat.factorial_zero, Nat.cast_one,
      Nat.cast_zero, add_zero, one_mul, div_eq_mul_inv]
    rw [show (1 - (μ + 1) : ℂ) = -μ by ring,
      one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-μ), show (-μ + 1 : ℂ) = 1 - μ by ring]
  have heq := hsum_lhs.unique hR_shift
  linear_combination heq + hd0

end Complex

namespace Real

/-! ### 2. Raising Operator and Rodrigues Polynomial Formula on `(1, ∞)` -/

/-- Argument derivative of `Real.assocLegendreFirst ν μ` on `(1, ∞)`, expressed in terms of
$P_\nu^{\mu+1}$ and $P_\nu^\mu$. -/
theorem hasDerivAt_assocLegendreFirst_right (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    HasDerivAt (assocLegendreFirst ν μ)
      ((assocLegendreFirst ν (μ + 1) x +
          μ * x / Real.sqrt (x ^ 2 - 1) * assocLegendreFirst ν μ x) / Real.sqrt (x ^ 2 - 1)) x := by
  have hx1_pos : 0 < x - 1 := sub_pos.mpr hx
  have hxp1_pos : 0 < x + 1 := by linarith
  have hx2_pos : 0 < x ^ 2 - 1 := by nlinarith
  have hsqrt_ne : Real.sqrt (x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hx2_pos).ne'
  have hzm1_ne : (x : ℂ) - 1 ≠ 0 := by exact_mod_cast hx1_pos.ne'
  have hzp1_ne : (x : ℂ) + 1 ≠ 0 := by exact_mod_cast hxp1_pos.ne'
  have hz_re1 : 1 < (x : ℂ).re := by simpa using hx
  have hz_re0 : 0 < (x : ℂ).re := by linarith
  have hz_slit1 : ((x : ℂ) + 1) / ((x : ℂ) - 1) ∈ Complex.slitPlane :=
    Or.inl (Complex.add_one_div_sub_one_re_pos hz_re1)
  have hz_slit2 : ((x : ℂ) + 1) / 2 ∈ Complex.slitPlane := Or.inl (by
    rw [show ((x : ℂ) + 1) / 2 = (((x + 1) / 2 : ℝ) : ℂ) by push_cast; ring, Complex.ofReal_re]
    linarith)
  have hu_deriv : HasDerivAt (fun z : ℂ ↦ (z + 1) / (z - 1)) (-2 / ((x : ℂ) - 1) ^ 2) x := by
    have h := ((hasDerivAt_id' (x : ℂ)).add_const 1).div
      ((hasDerivAt_id' (x : ℂ)).sub_const 1) hzm1_ne
    refine h.congr_deriv ?_; ring
  have hA : HasDerivAt (fun z : ℂ ↦ ((z + 1) / (z - 1)) ^ ((μ : ℂ) / 2))
      (((μ : ℂ) / 2) * (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2 - 1) *
        (-2 / ((x : ℂ) - 1) ^ 2)) x :=
    (hu_deriv.cpow_const hz_slit1).congr_deriv (by ring)
  have hB : HasDerivAt (fun z : ℂ ↦ ((z + 1) / 2) ^ (ν : ℂ))
      ((ν : ℂ) * (((x : ℂ) + 1) / 2) ^ ((ν : ℂ) - 1) * (1 / 2)) x := by
    have hv := (((hasDerivAt_id' (x : ℂ)).add_const 1).div_const (2 : ℂ)).cpow_const
      (c := (ν : ℂ)) hz_slit2
    refine hv.congr_deriv ?_; ring
  have hw_norm : ‖((x : ℂ) - 1) / ((x : ℂ) + 1)‖ < 1 :=
    Complex.norm_sub_one_div_add_one_lt_one hz_re0
  have hw_diff : DifferentiableAt ℂ
      (Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ)))
      (((x : ℂ) - 1) / ((x : ℂ) + 1)) :=
    (Complex.analyticOnNhd_regularizedHGFun_of_card_eq_add_one
      (a := {-(ν : ℂ), -(ν : ℂ) - (μ : ℂ)}) (b := {1 - (μ : ℂ)}) rfl
      (((x : ℂ) - 1) / ((x : ℂ) + 1)) (by
        rw [Metric.mem_eball, edist_dist, dist_zero_right]
        exact ENNReal.ofReal_lt_one.mpr hw_norm)).differentiableAt
  have hw_deriv : HasDerivAt (fun z : ℂ ↦ (z - 1) / (z + 1)) (2 / ((x : ℂ) + 1) ^ 2) x := by
    have h := ((hasDerivAt_id' (x : ℂ)).sub_const 1).div
      ((hasDerivAt_id' (x : ℂ)).add_const 1) hzp1_ne
    refine h.congr_deriv ?_; ring
  have hF : HasDerivAt
      (fun z : ℂ ↦ Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ))
        ((z - 1) / (z + 1)))
      (deriv (Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ)))
        (((x : ℂ) - 1) / ((x : ℂ) + 1)) * (2 / ((x : ℂ) + 1) ^ 2)) x :=
    hw_diff.hasDerivAt.comp (x : ℂ) hw_deriv
  have hC : HasDerivAt (Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ))
      ((-((μ : ℂ) / ((x : ℂ) ^ 2 - 1)) * (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) *
          (((x : ℂ) + 1) / 2) ^ (ν : ℂ) *
          Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ))
            (((x : ℂ) - 1) / ((x : ℂ) + 1))) +
        (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) *
          ((ν : ℂ) / ((x : ℂ) + 1) * (((x : ℂ) + 1) / 2) ^ (ν : ℂ)) *
          Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ))
            (((x : ℂ) - 1) / ((x : ℂ) + 1)) +
        (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) * (((x : ℂ) + 1) / 2) ^ (ν : ℂ) *
          (deriv (Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ)))
            (((x : ℂ) - 1) / ((x : ℂ) + 1)) * (2 / ((x : ℂ) + 1) ^ 2))) x := by
    have hprod := (hA.fun_mul hB).fun_mul hF
    have hfun : (fun z : ℂ ↦ (((z + 1) / (z - 1)) ^ ((μ : ℂ) / 2) * ((z + 1) / 2) ^ (ν : ℂ)) *
        Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ))
          ((z - 1) / (z + 1))) = Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) :=
      funext fun z ↦ (Complex.assocLegendreFirst_def (ν : ℂ) (μ : ℂ) z).symm
    rw [hfun] at hprod
    refine hprod.congr_deriv ?_
    have hu_ne : ((x : ℂ) + 1) / ((x : ℂ) - 1) ≠ 0 := div_ne_zero hzp1_ne hzm1_ne
    have hv_ne : ((x : ℂ) + 1) / 2 ≠ 0 := div_ne_zero hzp1_ne two_ne_zero
    have hcpA : (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2 - 1) =
        (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) *
          (((x : ℂ) - 1) / ((x : ℂ) + 1)) := by
      rw [sub_eq_add_neg ((μ : ℂ) / 2) 1, Complex.cpow_add _ _ hu_ne, Complex.cpow_neg,
        Complex.cpow_one, inv_div]
    have hcpB : (((x : ℂ) + 1) / 2) ^ ((ν : ℂ) - 1) =
        (((x : ℂ) + 1) / 2) ^ (ν : ℂ) * (2 / ((x : ℂ) + 1)) := by
      rw [sub_eq_add_neg (ν : ℂ) 1, Complex.cpow_add _ _ hv_ne, Complex.cpow_neg,
        Complex.cpow_one, inv_div]
    rw [hcpA, hcpB]
    have hx2_ne : (x : ℂ) ^ 2 - 1 ≠ 0 := by
      have : (x : ℂ) ^ 2 - 1 = ((x : ℂ) - 1) * ((x : ℂ) + 1) := by ring
      rw [this]; exact mul_ne_zero hzm1_ne hzp1_ne
    field_simp [hzm1_ne, hzp1_ne, hx2_ne]
    ring
  have hR_deriv : HasDerivAt (assocLegendreFirst ν μ) _ x :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (hC.comp_ofReal)
  refine hR_deriv.congr_deriv ?_
  dsimp only [Complex.reCLM_apply]
  apply Complex.ofReal_injective
  have hreal_rhs :
      (((assocLegendreFirst ν (μ + 1) x +
          μ * x / Real.sqrt (x ^ 2 - 1) * assocLegendreFirst ν μ x) /
        Real.sqrt (x ^ 2 - 1) : ℝ) : ℂ) =
      ((Complex.assocLegendreFirst (ν : ℂ) ((μ + 1 : ℝ) : ℂ) (x : ℂ) +
          (μ : ℂ) * (x : ℂ) / (Real.sqrt (x ^ 2 - 1) : ℂ) *
            Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) (x : ℂ)) /
        (Real.sqrt (x ^ 2 - 1) : ℂ)) := by
    rw [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_mul, ofReal_assocLegendreFirst ν (μ + 1) hx,
      ofReal_assocLegendreFirst ν μ hx]
  have hreal_lhs :
      ((((-((μ : ℂ) / ((x : ℂ) ^ 2 - 1)) * (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) *
          (((x : ℂ) + 1) / 2) ^ (ν : ℂ) *
          Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ))
            (((x : ℂ) - 1) / ((x : ℂ) + 1))) +
        (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) *
          ((ν : ℂ) / ((x : ℂ) + 1) * (((x : ℂ) + 1) / 2) ^ (ν : ℂ)) *
          Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ))
            (((x : ℂ) - 1) / ((x : ℂ) + 1)) +
        (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) * (((x : ℂ) + 1) / 2) ^ (ν : ℂ) *
          (deriv (Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ)))
            (((x : ℂ) - 1) / ((x : ℂ) + 1)) * (2 / ((x : ℂ) + 1) ^ 2))).re : ℝ) : ℂ) =
      ((-((μ : ℂ) / ((x : ℂ) ^ 2 - 1)) * (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) *
          (((x : ℂ) + 1) / 2) ^ (ν : ℂ) *
          Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ))
            (((x : ℂ) - 1) / ((x : ℂ) + 1))) +
        (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) *
          ((ν : ℂ) / ((x : ℂ) + 1) * (((x : ℂ) + 1) / 2) ^ (ν : ℂ)) *
          Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ))
            (((x : ℂ) - 1) / ((x : ℂ) + 1)) +
        (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) * (((x : ℂ) + 1) / 2) ^ (ν : ℂ) *
          (deriv (Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ)))
            (((x : ℂ) - 1) / ((x : ℂ) + 1)) * (2 / ((x : ℂ) + 1) ^ 2))) := by
    have hder_eq : deriv (Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ)) (x : ℂ) = _ := hC.deriv
    have him : (deriv (Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ)) (x : ℂ)).im = 0 := by
      have h_eq : (fun t : ℝ ↦ (Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) (t : ℂ)).im) =ᶠ[𝓝 x]
          fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds hx] with t ht
        exact Complex.assocLegendreFirst_ofReal_im ν μ ht
      have him_d : HasDerivAt
          (fun t : ℝ ↦ (Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) (t : ℂ)).im) 0 x :=
        (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq h_eq
      have him_d2 : HasDerivAt
          (fun t : ℝ ↦ (Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ) (t : ℂ)).im)
          (deriv (Complex.assocLegendreFirst (ν : ℂ) (μ : ℂ)) (x : ℂ)).im x :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt x (hC.deriv ▸ hC.comp_ofReal)
      exact him_d2.unique him_d
    rw [← hder_eq]
    exact Complex.ext rfl him.symm
  rw [hreal_lhs, hreal_rhs]
  have hord := Complex.regularizedGaussHGFun_order_add_one (ν : ℂ) (μ : ℂ) hw_norm
  have hsqrt_sq : (Real.sqrt (x ^ 2 - 1) : ℂ) ^ 2 = (x : ℂ) ^ 2 - 1 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hx2_pos.le, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_one]
  have hsqrt_cpow : (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ (((μ + 1 : ℝ) : ℂ) / 2) =
      (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) *
        ((Real.sqrt (x ^ 2 - 1) : ℂ) / ((x : ℂ) - 1)) := by
    have hcp : (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ (((μ + 1 : ℝ) : ℂ) / 2) =
        (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) *
          (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ (div_ne_zero hzp1_ne hzm1_ne)]
      congr 1; push_cast; ring
    rw [hcp]
    congr 1
    have h12 : (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((1 / 2 : ℝ) : ℂ) =
        ((Real.sqrt ((x + 1) / (x - 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_div,
        ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
    rw [h12, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div]
    congr 1
    rw [eq_div_iff hx1_pos.ne']
    nth_rw 2 [← Real.sqrt_sq hx1_pos.le]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hx1_pos.ne']; ring
  rw [Complex.assocLegendreFirst_def, Complex.assocLegendreFirst_def, hsqrt_cpow,
    Complex.ofReal_add, Complex.ofReal_one, ← hord]
  have hsqrtC_ne : (Real.sqrt (x ^ 2 - 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_ne
  have hx2C_ne : (x : ℂ) ^ 2 - 1 ≠ 0 := by
    rw [← hsqrt_sq]; exact pow_ne_zero 2 hsqrtC_ne
  field_simp [hsqrtC_ne, hzm1_ne, hzp1_ne, hx2C_ne]
  rw [hsqrt_sq]
  ring

/-- Raising operator for `Real.assocLegendreFirst` on `(1, ∞)`:
$P_\nu^{\mu+1}(x) = \sqrt{x^2-1} \frac{d}{dx} P_\nu^\mu(x) -
\frac{\mu x}{\sqrt{x^2-1}} P_\nu^\mu(x)$. -/
theorem assocLegendreFirst_order_add_one (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    assocLegendreFirst ν (μ + 1) x =
      Real.sqrt (x ^ 2 - 1) * deriv (assocLegendreFirst ν μ) x -
        (μ * x / Real.sqrt (x ^ 2 - 1)) * assocLegendreFirst ν μ x := by
  have hsqrt_ne : Real.sqrt (x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
  rw [(hasDerivAt_assocLegendreFirst_right ν μ hx).deriv]
  field_simp [hsqrt_ne]
  ring

/-- Degree-zero-order evaluation: for `p : ℕ` and `1 < x`,
`Real.assocLegendreFirst p 0 x = (Polynomial.legendre p).eval x`. -/
theorem assocLegendreFirst_natCast_zero_order (p : ℕ) {x : ℝ} (hx : 1 < x) :
    assocLegendreFirst (p : ℝ) 0 x = (Polynomial.legendre p).eval x := by
  have hlocal : ∀ y ∈ Set.Ioo (1 : ℝ) 3,
      assocLegendreFirst (p : ℝ) 0 y = (Polynomial.legendre p).eval y := by
    intro y hy
    have h0 : ∀ k : ℕ, (1 : ℝ) - 0 ≠ -k := fun k hk ↦ by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    rw [assocLegendreFirst_eq_ordinaryHypergeometric (p : ℝ) h0 hy.1 hy.2]
    simp only [sub_zero, Real.Gamma_one, inv_one, zero_div, Real.rpow_zero, mul_one, one_mul]
    have hball : ‖((((1 - y) / 2 : ℝ) : ℂ))‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [hy.1, hy.2]
    have hsum := hasSum_ordinaryHypergeometric (-(p : ℂ)) ((p : ℂ) + 1) (1 : ℂ) hball
    have hfin : ordinaryHypergeometric (-(p : ℂ)) ((p : ℂ) + 1) (1 : ℂ)
        ((((1 - y) / 2 : ℝ) : ℂ)) =
        ∑ k ∈ range (p + 1), (((-1 : ℂ) ^ k * (p.choose k : ℂ) * ((p + k).choose p : ℂ)) *
          ((((1 - y) / 2 : ℝ) : ℂ)) ^ k) := by
      rw [← hsum.tsum_eq, tsum_eq_sum (s := range (p + 1))]
      · refine sum_congr rfl fun k hk ↦ ?_
        have hkp : k ≤ p := Nat.lt_succ_iff.mp (mem_range.mp hk)
        have h1 : (ascPochhammer ℂ k).eval (-(p : ℂ)) * (((p - k)! : ℕ) : ℂ) =
            (-1 : ℂ) ^ k * (p ! : ℂ) :=
          Complex.ascPochhammer_neg_natCast_mul_add p k hkp
        have h2 : (ascPochhammer ℂ k).eval ((p : ℂ) + 1) * (p ! : ℂ) = ((p + k)! : ℂ) :=
          Complex.ascPochhammer_natCast_succ_mul_factorial p k
        have h1_poch : (ascPochhammer ℂ k).eval (1 : ℂ) = (k ! : ℂ) := by
          simp
        have hc1 : (p.choose k : ℂ) * (k ! : ℂ) * (((p - k)! : ℕ) : ℂ) = (p ! : ℂ) := by
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkp
        have hc2 : ((p + k).choose p : ℂ) * (p ! : ℂ) * (k ! : ℂ) = ((p + k)! : ℂ) := by
          have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right p k)
          rw [Nat.add_sub_cancel_left] at h
          exact_mod_cast h
        have hfac_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
        have hp_ne : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
        have hpk_ne : (((p - k)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (p - k).factorial_ne_zero
        congr 1
        unfold ordinaryHypergeometricCoefficient
        have he1 : (ascPochhammer ℂ k).eval (-(p : ℂ)) =
            (-1 : ℂ) ^ k * (p ! : ℂ) / (((p - k)! : ℕ) : ℂ) := eq_div_of_mul_eq hpk_ne h1
        have he2 : (ascPochhammer ℂ k).eval ((p : ℂ) + 1) = ((p + k)! : ℂ) / (p ! : ℂ) :=
          eq_div_of_mul_eq hp_ne h2
        have hch1 : (p.choose k : ℂ) = (p ! : ℂ) / ((k ! : ℂ) * (((p - k)! : ℕ) : ℂ)) :=
          eq_div_of_mul_eq (mul_ne_zero hfac_ne hpk_ne) (by linear_combination hc1)
        have hch2 : ((p + k).choose p : ℂ) = ((p + k)! : ℂ) / ((p ! : ℂ) * (k ! : ℂ)) :=
          eq_div_of_mul_eq (mul_ne_zero hp_ne hfac_ne) (by linear_combination hc2)
        rw [h1_poch, he1, he2, hch1, hch2]
        field_simp [hfac_ne, hp_ne, hpk_ne]
      · intro k hk
        rw [mem_range, not_lt] at hk
        have hp0 : (ascPochhammer ℂ k).eval (-(p : ℂ)) = 0 :=
          (ascPochhammer_eval_eq_zero_iff k (-(p : ℂ))).mpr ⟨p, hk, by ring⟩
        simp [ordinaryHypergeometricCoefficient, hp0]
    simp only [Complex.ofReal_zero, sub_zero, Complex.ofReal_natCast]
    rw [hfin, Complex.re_sum, Polynomial.legendre_eval, aeval_def, eval₂_eq_sum_range,
      natDegree_shiftedLegendre]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [coeff_shiftedLegendre]
    have hreal : (-1 : ℂ) ^ k * (p.choose k : ℂ) * ((p + k).choose p : ℂ) *
        ((((1 - y) / 2 : ℝ) : ℂ)) ^ k =
        ((((((-1 : ℤ) ^ k * (p.choose k : ℤ) * ((p + k).choose p : ℤ) : ℤ) : ℝ) *
          ((1 - y) / 2) ^ k : ℝ)) : ℂ) := by
      push_cast; ring
    rw [hreal, Complex.ofReal_re]
    push_cast; ring
  have hev_eq (r : ℝ) : (((Polynomial.legendre p).eval r : ℝ) : ℂ) =
      (Polynomial.legendre p).eval₂ (algebraMap ℝ ℂ) (r : ℂ) := by
    simpa [Polynomial.eval₂_id] using
      Polynomial.hom_eval₂ (Polynomial.legendre p) (RingHom.id ℝ) (algebraMap ℝ ℂ) r
  have han1 : AnalyticOnNhd ℂ (fun z : ℂ ↦ Complex.assocLegendreFirst (p : ℂ) 0 z)
      {z : ℂ | 1 < z.re} := Complex.analyticOnNhd_assocLegendreFirst_right (p : ℂ) 0
  have han2 : AnalyticOnNhd ℂ (fun z : ℂ ↦ (Polynomial.legendre p).eval₂ (algebraMap ℝ ℂ) z)
      {z : ℂ | 1 < z.re} := by
    have hfun : (fun z : ℂ ↦ (Polynomial.legendre p).eval₂ (algebraMap ℝ ℂ) z) =
        fun z ↦ ((Polynomial.legendre p).map (algebraMap ℝ ℂ)).eval z :=
      funext fun z ↦ (eval_map (algebraMap ℝ ℂ) z).symm
    rw [hfun]
    exact DifferentiableOn.analyticOnNhd
      (fun w _ ↦
        ((Polynomial.legendre p).map (algebraMap ℝ ℂ)).differentiable w |>.differentiableWithinAt)
      (isOpen_lt continuous_const Complex.continuous_re)
  have hconn : IsPreconnected {z : ℂ | 1 < z.re} := (convex_halfSpace_re_gt 1).isPreconnected
  have hfreq : ∃ᶠ z in 𝓝[≠] (2 : ℂ),
      Complex.assocLegendreFirst (p : ℂ) 0 z =
        (Polynomial.legendre p).eval₂ (algebraMap ℝ ℂ) z := by
    rw [Filter.frequently_iff]
    intro s hs
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hs
    let δ : ℝ := min (ε / 2) (1 / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (by norm_num)
    refine ⟨((2 + δ : ℝ) : ℂ), hsub ⟨?_, ?_⟩, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, show ((2 + δ : ℝ) : ℂ) - 2 = (δ : ℂ) by push_cast; ring,
        Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    · intro h
      have hre := congrArg Complex.re h
      simp only [Complex.ofReal_re] at hre
      norm_num at hre; linarith
    · have hy : 2 + δ ∈ Set.Ioo (1 : ℝ) 3 :=
        ⟨by linarith, by linarith [min_le_right (ε / 2) (1 / 2)]⟩
      have hloc := hlocal (2 + δ) hy
      have hC := congrArg (algebraMap ℝ ℂ) hloc
      simp only [Complex.coe_algebraMap] at hC
      rw [ofReal_assocLegendreFirst (p : ℝ) 0 hy.1, hev_eq (2 + δ)] at hC
      simpa [Complex.ofReal_natCast, Complex.ofReal_zero] using hC
  have heq := han1.eqOn_of_preconnected_of_frequently_eq han2 hconn (by simp) hfreq
  have hzx := @heq (x : ℂ) (by simpa using hx)
  dsimp only at hzx
  rw [← hev_eq x] at hzx
  have hC := congrArg Complex.re hzx
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_zero, ← assocLegendreFirst_def, Complex.ofReal_re]
    at hC
  exact hC

/-- Rodrigues polynomial formula on `(1, ∞)`: for all `p, m : ℕ` and `1 < x`,
$P_p^m(x) = (x^2 - 1)^{m/2} \frac{d^m}{dx^m} P_p(x)$. -/
theorem assocLegendreFirst_natCast_eq_rpow_mul_iterate_derivative_legendre (p m : ℕ) {x : ℝ}
    (hx : 1 < x) :
    assocLegendreFirst (p : ℝ) (m : ℝ) x =
      (x ^ 2 - 1) ^ ((m : ℝ) / 2) * (derivative^[m] (Polynomial.legendre p)).eval x := by
  induction m generalizing x with
  | zero => simp [assocLegendreFirst_natCast_zero_order p hx]
  | succ m ih =>
    have hx2_pos : 0 < x ^ 2 - 1 := by nlinarith
    have hsqrt_ne : Real.sqrt (x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hx2_pos).ne'
    have hd_rhs : HasDerivAt
        (fun t : ℝ ↦ (t ^ 2 - 1) ^ ((m : ℝ) / 2) * (derivative^[m] (Polynomial.legendre p)).eval t)
        (((m : ℝ) / 2) * (x ^ 2 - 1) ^ ((m : ℝ) / 2 - 1) * (2 * x) *
          (derivative^[m] (Polynomial.legendre p)).eval x +
          (x ^ 2 - 1) ^ ((m : ℝ) / 2) *
            (derivative^[m + 1] (Polynomial.legendre p)).eval x) x := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 - 1) ^ ((m : ℝ) / 2))
          (((m : ℝ) / 2) * (x ^ 2 - 1) ^ ((m : ℝ) / 2 - 1) * (2 * x)) x :=
        (((hasDerivAt_pow 2 x).sub_const 1).rpow_const (Or.inl hx2_pos.ne')).congr_deriv
          (by ring)
      have h2 : HasDerivAt (fun t : ℝ ↦ (derivative^[m] (Polynomial.legendre p)).eval t)
          ((derivative^[m + 1] (Polynomial.legendre p)).eval x) x := by
        rw [Function.iterate_succ_apply']
        exact (derivative^[m] (Polynomial.legendre p)).hasDerivAt x
      exact h1.mul h2
    have h_ev : assocLegendreFirst (p : ℝ) (m : ℝ) =ᶠ[𝓝 x]
        fun t : ℝ ↦ (t ^ 2 - 1) ^ ((m : ℝ) / 2) *
          (derivative^[m] (Polynomial.legendre p)).eval t := by
      filter_upwards [Ioi_mem_nhds hx] with t ht
      exact ih ht
    have hd_lhs := hd_rhs.congr_of_eventuallyEq h_ev
    rw [Nat.cast_succ, assocLegendreFirst_order_add_one (p : ℝ) (m : ℝ) hx, hd_lhs.deriv, ih hx]
    have hsqrt_rpow : Real.sqrt (x ^ 2 - 1) = (x ^ 2 - 1) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
    have hm_sub : (x ^ 2 - 1) ^ (1 / 2 : ℝ) * (x ^ 2 - 1) ^ ((m : ℝ) / 2 - 1) =
        (x ^ 2 - 1) ^ ((m : ℝ) / 2) / (x ^ 2 - 1) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hx2_pos, eq_div_iff (Real.rpow_pos_of_pos hx2_pos _).ne',
        ← Real.rpow_add hx2_pos]
      congr 1; ring
    have hm_add : (x ^ 2 - 1) ^ (1 / 2 : ℝ) * (x ^ 2 - 1) ^ ((m : ℝ) / 2) =
        (x ^ 2 - 1) ^ (((m : ℝ) + 1) / 2) := by
      rw [← Real.rpow_add hx2_pos]; congr 1; ring
    rw [hsqrt_rpow] at hsqrt_ne ⊢
    calc (x ^ 2 - 1) ^ (1 / 2 : ℝ) *
          (((m : ℝ) / 2) * (x ^ 2 - 1) ^ ((m : ℝ) / 2 - 1) * (2 * x) *
            (derivative^[m] (Polynomial.legendre p)).eval x +
          (x ^ 2 - 1) ^ ((m : ℝ) / 2) *
            (derivative^[m + 1] (Polynomial.legendre p)).eval x) -
        (m : ℝ) * x / (x ^ 2 - 1) ^ (1 / 2 : ℝ) *
          ((x ^ 2 - 1) ^ ((m : ℝ) / 2) * (derivative^[m] (Polynomial.legendre p)).eval x)
        = (m : ℝ) * x * ((x ^ 2 - 1) ^ (1 / 2 : ℝ) * (x ^ 2 - 1) ^ ((m : ℝ) / 2 - 1)) *
            (derivative^[m] (Polynomial.legendre p)).eval x +
          ((x ^ 2 - 1) ^ (1 / 2 : ℝ) * (x ^ 2 - 1) ^ ((m : ℝ) / 2)) *
            (derivative^[m + 1] (Polynomial.legendre p)).eval x -
          (m : ℝ) * x / (x ^ 2 - 1) ^ (1 / 2 : ℝ) *
            ((x ^ 2 - 1) ^ ((m : ℝ) / 2) * (derivative^[m] (Polynomial.legendre p)).eval x) := by
            ring
      _ = ((x ^ 2 - 1) ^ (((m : ℝ) + 1) / 2)) *
            (derivative^[m + 1] (Polynomial.legendre p)).eval x := by
          rw [hm_sub, hm_add]; ring

end Real

namespace Complex

/-! ### 3. Negative-Order Symmetry for Integer Degrees -/

/-- Negative-order symmetry for integer degrees and orders `m ≤ p`:
$P_p^{-m}(z) = \frac{(p - m)!}{(p + m)!} P_p^m(z)$ for `0 < z.re`. -/
theorem assocLegendreFirst_natCast_neg_natCast {p m : ℕ} (hmp : m ≤ p) {z : ℂ} (hz : 0 < z.re) :
    assocLegendreFirst (p : ℂ) (-(m : ℂ)) z =
      ((p - m)! : ℂ) / ((p + m)! : ℂ) * assocLegendreFirst (p : ℂ) (m : ℂ) z := by
  by_cases hz1 : z = 1
  · subst hz1
    rcases m with _ | m
    · have hp_ne : (p ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
      simp [hp_ne]
    · simp only [assocLegendreFirst_def, sub_self, div_zero, Nat.cast_succ]
      have hm_pos : (-(m + 1 : ℂ) / 2) ≠ 0 := by
        intro h; have := congrArg re h; simp at this; linarith
      have hm_pos2 : ((m + 1 : ℂ) / 2) ≠ 0 := by
        intro h; have := congrArg re h; simp at this; linarith
      rw [zero_cpow hm_pos, zero_cpow hm_pos2]; simp
  have hzm1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hzp1_ne : z + 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp only [add_re, one_re, zero_re] at this; linarith
  let u : ℂ := (z + 1) / (z - 1)
  let w : ℂ := (z - 1) / (z + 1)
  have hu_ne : u ≠ 0 := div_ne_zero hzp1_ne hzm1_ne
  have hw_eq : w = u⁻¹ := by dsimp [u, w]; rw [inv_div]
  have hs_pos := hasSum_assocLegendreFirst (p : ℂ) (m : ℂ) hz
  have hs_neg := hasSum_assocLegendreFirst (p : ℂ) (-(m : ℂ)) hz
  have hsum_pos : assocLegendreFirst (p : ℂ) (m : ℂ) z =
      u ^ ((m : ℂ) / 2) * ((z + 1) / 2) ^ (p : ℂ) *
        ∑ j ∈ range (p - m + 1),
          ((ascPochhammer ℂ (j + m)).eval (-(p : ℂ)) *
            (ascPochhammer ℂ (j + m)).eval (-(p : ℂ) - m)) /
            (((j + m)! : ℂ) * Gamma (1 - (m : ℂ) + (j + m : ℕ))) * w ^ (j + m) := by
    have hfin : ∑' k : ℕ, ((z + 1) / (z - 1)) ^ ((m : ℂ) / 2) * ((z + 1) / 2) ^ (p : ℂ) *
        (((ascPochhammer ℂ k).eval (-(p : ℂ)) * (ascPochhammer ℂ k).eval (-(p : ℂ) - m)) /
          (k ! * Gamma (1 - (m : ℂ) + k)) * w ^ k) =
        ∑ k ∈ range (p + 1), ((z + 1) / (z - 1)) ^ ((m : ℂ) / 2) * ((z + 1) / 2) ^ (p : ℂ) *
          (((ascPochhammer ℂ k).eval (-(p : ℂ)) * (ascPochhammer ℂ k).eval (-(p : ℂ) - m)) /
            (k ! * Gamma (1 - (m : ℂ) + k)) * w ^ k) := by
      refine tsum_eq_sum fun k hk ↦ ?_
      rw [mem_range, not_lt] at hk
      have hp0 : (ascPochhammer ℂ k).eval (-(p : ℂ)) = 0 :=
        (ascPochhammer_eval_eq_zero_iff k (-(p : ℂ))).mpr ⟨p, hk, by ring⟩
      simp only [hp0, zero_mul, zero_div, mul_zero]
    rw [← hs_pos.tsum_eq, hfin, ← mul_sum]
    congr 1
    have hzero : ∀ k ∈ range m,
        ((ascPochhammer ℂ k).eval (-(p : ℂ)) * (ascPochhammer ℂ k).eval (-(p : ℂ) - m)) /
          (k ! * Gamma (1 - (m : ℂ) + k)) * w ^ k = 0 := by
      intro k hk
      rw [mem_range] at hk
      have hG : Gamma (1 - (m : ℂ) + k) = 0 := by
        rw [show 1 - (m : ℂ) + k = -((m - k - 1 : ℕ) : ℂ) by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]; ring,
          Gamma_neg_nat_eq_zero]
      simp only [hG, mul_zero, div_zero, zero_mul]
    rw [← sum_range_add_sum_Ico _ (by omega : m ≤ p + 1), sum_eq_zero hzero, zero_add]
    refine sum_bij (fun k _ ↦ k - m) (fun k hk ↦ ?_) (fun k₁ hk₁ k₂ hk₂ h ↦ ?_)
      (fun j hj ↦ ?_) (fun k hk ↦ ?_)
    · rw [mem_Ico] at hk; rw [mem_range]; omega
    · rw [mem_Ico] at hk₁ hk₂; omega
    · rw [mem_range] at hj; exact ⟨j + m, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · rw [mem_Ico] at hk; rw [Nat.sub_add_cancel hk.1]
  have hsum_neg : assocLegendreFirst (p : ℂ) (-(m : ℂ)) z =
      u ^ (-(m : ℂ) / 2) * ((z + 1) / 2) ^ (p : ℂ) *
        ∑ j ∈ range (p - m + 1),
          ((ascPochhammer ℂ j).eval (-(p : ℂ)) *
            (ascPochhammer ℂ j).eval (-(p : ℂ) - -(m : ℂ))) /
            (j ! * Gamma (1 - -(m : ℂ) + j)) * w ^ j := by
    have hfin : ∑' j : ℕ, ((z + 1) / (z - 1)) ^ (-(m : ℂ) / 2) * ((z + 1) / 2) ^ (p : ℂ) *
        (((ascPochhammer ℂ j).eval (-(p : ℂ)) * (ascPochhammer ℂ j).eval (-(p : ℂ) - -(m : ℂ))) /
          (j ! * Gamma (1 - -(m : ℂ) + j)) * w ^ j) =
        ∑ j ∈ range (p - m + 1), ((z + 1) / (z - 1)) ^ (-(m : ℂ) / 2) * ((z + 1) / 2) ^ (p : ℂ) *
          (((ascPochhammer ℂ j).eval (-(p : ℂ)) * (ascPochhammer ℂ j).eval (-(p : ℂ) - -(m : ℂ))) /
            (j ! * Gamma (1 - -(m : ℂ) + j)) * w ^ j) := by
      refine tsum_eq_sum fun j hj ↦ ?_
      rw [mem_range, not_lt] at hj
      have hp0 : (ascPochhammer ℂ j).eval (-(p : ℂ) - -(m : ℂ)) = 0 :=
        (ascPochhammer_eval_eq_zero_iff j _).mpr ⟨p - m, hj, by rw [Nat.cast_sub hmp]; ring⟩
      simp only [hp0, mul_zero, zero_div, zero_mul]
    rw [← hs_neg.tsum_eq, hfin, ← mul_sum]
  have hcpow_w : u ^ (-(m : ℂ) / 2) = u ^ ((m : ℂ) / 2) * w ^ m := by
    rw [show -(m : ℂ) / 2 = (m : ℂ) / 2 + -(m : ℂ) by ring, cpow_add _ _ hu_ne, cpow_neg,
      cpow_natCast, hw_eq, inv_pow]
  rw [hsum_neg, hsum_pos, hcpow_w, mul_sum, mul_sum, mul_sum]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjpm : j ≤ p - m := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hjp : j ≤ p := le_trans hjpm (Nat.sub_le p m)
  have h1 : (ascPochhammer ℂ j).eval (-(p : ℂ)) * (((p - j)! : ℕ) : ℂ) =
      (-1 : ℂ) ^ j * (p ! : ℂ) := ascPochhammer_neg_natCast_mul_add p j hjp
  have h2 : (ascPochhammer ℂ j).eval (-((p - m : ℕ) : ℂ)) * (((p - m - j)! : ℕ) : ℂ) =
      (-1 : ℂ) ^ j * ((p - m)! : ℂ) := ascPochhammer_neg_natCast_mul_add (p - m) j hjpm
  have h3 : (ascPochhammer ℂ (j + m)).eval (-(p : ℂ)) * (((p - (j + m))! : ℕ) : ℂ) =
      (-1 : ℂ) ^ (j + m) * (p ! : ℂ) := ascPochhammer_neg_natCast_mul_add p (j + m) (by omega)
  have h4 : (ascPochhammer ℂ (j + m)).eval (-((p + m : ℕ) : ℂ)) *
      (((p + m - (j + m))! : ℕ) : ℂ) =
      (-1 : ℂ) ^ (j + m) * ((p + m)! : ℂ) :=
    ascPochhammer_neg_natCast_mul_add (p + m) (j + m) (by omega)
  have hG_pos : Gamma (1 - (m : ℂ) + (j + m : ℕ)) = (j ! : ℂ) := by
    rw [show (1 - (m : ℂ) + ((j + m : ℕ) : ℂ)) = (j : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  have hG_neg : Gamma (1 - -(m : ℂ) + j) = ((m + j)! : ℂ) := by
    rw [show (1 - -(m : ℂ) + (j : ℂ)) = ((m + j : ℕ) : ℂ) + 1 by push_cast; ring,
      Gamma_nat_eq_factorial]
  rw [hG_pos, hG_neg]
  have hn1 : (((p - j)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (p - j).factorial_ne_zero
  have hn2 : (((p - m - j)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (p - m - j).factorial_ne_zero
  have hn3 : (((p + m)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (p + m).factorial_ne_zero
  have hmj_ne : ((m + j)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + j).factorial_ne_zero
  have hj_ne : (j ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
  have hjm_ne : ((j + m)! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (j + m).factorial_ne_zero
  have heq1 : (ascPochhammer ℂ j).eval (-(p : ℂ)) =
      (-1 : ℂ) ^ j * (p ! : ℂ) / (((p - j)! : ℕ) : ℂ) := eq_div_of_mul_eq hn1 h1
  have heq2 : (ascPochhammer ℂ j).eval (-(p : ℂ) - -(m : ℂ)) =
      (-1 : ℂ) ^ j * ((p - m)! : ℂ) / (((p - m - j)! : ℕ) : ℂ) := by
    rw [show -(p : ℂ) - -(m : ℂ) = -((p - m : ℕ) : ℂ) by rw [Nat.cast_sub hmp]; ring]
    exact eq_div_of_mul_eq hn2 h2
  have heq3 : (ascPochhammer ℂ (j + m)).eval (-(p : ℂ)) =
      (-1 : ℂ) ^ (j + m) * (p ! : ℂ) / (((p - m - j)! : ℕ) : ℂ) := by
    rw [show p - m - j = p - (j + m) by omega]
    exact eq_div_of_mul_eq (by rw [show p - (j + m) = p - m - j by omega]; exact hn2) h3
  have heq4 : (ascPochhammer ℂ (j + m)).eval (-(p : ℂ) - m) =
      (-1 : ℂ) ^ (j + m) * ((p + m)! : ℂ) / (((p - j)! : ℕ) : ℂ) := by
    rw [show p + m - (j + m) = p - j by omega] at h4
    rw [show -(p : ℂ) - (m : ℂ) = -((p + m : ℕ) : ℂ) by push_cast; ring]
    exact eq_div_of_mul_eq hn1 h4
  rw [heq1, heq2, heq3, heq4, pow_add w j m, show m + j = j + m by ring]
  field_simp [hn1, hn2, hn3, hjm_ne, hj_ne, hmj_ne]
  have h2sq (n : ℕ) : ((-1 : ℂ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [h2sq j, h2sq (j + m)]; ring

end Complex

namespace Real

/-- Negative-order symmetry for integer degrees and orders `m ≤ p`:
$P_p^{-m}(x) = \frac{(p - m)!}{(p + m)!} P_p^m(x)$ for `1 < x`. -/
theorem assocLegendreFirst_natCast_neg_natCast {p m : ℕ} (hmp : m ≤ p) {x : ℝ} (hx : 1 < x) :
    assocLegendreFirst (p : ℝ) (-(m : ℝ)) x =
      ((p - m)! : ℝ) / ((p + m)! : ℝ) * assocLegendreFirst (p : ℝ) (m : ℝ) x := by
  have hC := Complex.assocLegendreFirst_natCast_neg_natCast hmp
    (z := (x : ℂ)) (by simpa using (by linarith : (0 : ℝ) < x))
  rw [assocLegendreFirst_def, Complex.ofReal_neg, Complex.ofReal_natCast, Complex.ofReal_natCast,
    hC, ← Complex.ofReal_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_div]
  have hR := ofReal_assocLegendreFirst (p : ℝ) (m : ℝ) hx
  rw [Complex.ofReal_natCast, Complex.ofReal_natCast] at hR
  rw [← hR, ← Complex.ofReal_mul, Complex.ofReal_re]

end Real

namespace Complex

/-! ### 4. Three-Term Degree and Order Recurrences -/

private lemma three_term_hypergeom_coeff (ν μ : ℂ) (n : ℕ) :
    (ν - μ + 1) * (((ascPochhammer ℂ n).eval (-(ν + 1)) *
        (ascPochhammer ℂ n).eval (-(ν + 1) - μ)) / (n ! * Gamma (1 - μ + n))) -
      (2 * ν + 1) * (((ascPochhammer ℂ n).eval (-ν) *
        (ascPochhammer ℂ n).eval (-ν - μ)) / (n ! * Gamma (1 - μ + n)) +
        (if n = 0 then 0 else
          ((ascPochhammer ℂ (n - 1)).eval (-ν) * (ascPochhammer ℂ (n - 1)).eval (-ν - μ)) /
            ((n - 1)! * Gamma (1 - μ + (n - 1 : ℕ))))) +
      (ν + μ) * (((ascPochhammer ℂ n).eval (-(ν - 1)) *
        (ascPochhammer ℂ n).eval (-(ν - 1) - μ)) / (n ! * Gamma (1 - μ + n)) -
        2 * (if n = 0 then 0 else
          ((ascPochhammer ℂ (n - 1)).eval (-(ν - 1)) *
            (ascPochhammer ℂ (n - 1)).eval (-(ν - 1) - μ)) /
            ((n - 1)! * Gamma (1 - μ + (n - 1 : ℕ)))) +
        (if n ≤ 1 then 0 else
          ((ascPochhammer ℂ (n - 2)).eval (-(ν - 1)) *
            (ascPochhammer ℂ (n - 2)).eval (-(ν - 1) - μ)) /
            ((n - 2)! * Gamma (1 - μ + (n - 2 : ℕ))))) = 0 := by
  rcases n with _ | _ | k
  · simp; ring
  · simp only [Nat.reduceEqDiff, ↓reduceIte, Nat.add_sub_cancel, Nat.factorial_zero,
      Nat.cast_one, Nat.cast_zero, add_zero, one_mul, ascPochhammer_succ_eval,
      ascPochhammer_zero, eval_one, le_refl, div_eq_mul_inv]
    rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 - μ)]
    rw [show (1 - μ + 1 : ℂ) = 1 - μ + ((1 : ℕ) : ℂ) by push_cast; ring]
    ring
  · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      show ¬ (k + 2 ≤ 1) by omega, show k + 2 - 2 = k by omega]
    have hfac2 : (((k + 2)! : ℕ) : ℂ) = ((k : ℂ) + 2) * ((k : ℂ) + 1) * (k ! : ℂ) := by
      rw [Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
    have hfac1 : (((k + 1)! : ℕ) : ℂ) = ((k : ℂ) + 1) * (k ! : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hG1 : (Gamma (1 - μ + ((k + 1 : ℕ) : ℂ)))⁻¹ =
        (1 - μ + ((k : ℂ) + 1)) * (Gamma (1 - μ + ((k + 2 : ℕ) : ℂ)))⁻¹ := by
      rw [show (1 - μ + ((k + 1 : ℕ) : ℂ)) = 1 - μ + ((k : ℂ) + 1) by push_cast; ring,
        one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 - μ + ((k : ℂ) + 1)),
        show 1 - μ + ((k : ℂ) + 1) + 1 = 1 - μ + ((k + 2 : ℕ) : ℂ) by push_cast; ring]
    have hG0 : (Gamma (1 - μ + (k : ℂ)))⁻¹ =
        (1 - μ + (k : ℂ)) * (1 - μ + ((k : ℂ) + 1)) * (Gamma (1 - μ + ((k + 2 : ℕ) : ℂ)))⁻¹ := by
      rw [one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 - μ + (k : ℂ)),
        show 1 - μ + (k : ℂ) + 1 = 1 - μ + ((k + 1 : ℕ) : ℂ) by push_cast; ring, hG1]
      ring
    have ha2 : (ascPochhammer ℂ (k + 2)).eval (-(ν + 1)) =
        (-ν - 1) * (-ν) * (ascPochhammer ℂ k).eval (-ν + 1) := by
      rw [ascPochhammer_succ_left_eval, ascPochhammer_succ_left_eval,
        show -(ν + 1) + 1 = -ν by ring]; ring
    have hb2 : (ascPochhammer ℂ (k + 2)).eval (-(ν + 1) - μ) =
        (-ν - μ - 1) * (-ν - μ) * (ascPochhammer ℂ k).eval (-ν - μ + 1) := by
      rw [ascPochhammer_succ_left_eval, ascPochhammer_succ_left_eval,
        show -(ν + 1) - μ + 1 = -ν - μ by ring]; ring
    have ha1_2 : (ascPochhammer ℂ (k + 2)).eval (-ν) =
        (-ν) * (ascPochhammer ℂ k).eval (-ν + 1) * (-ν + 1 + k) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_left_eval]; push_cast; ring
    have hb1_2 : (ascPochhammer ℂ (k + 2)).eval (-ν - μ) =
        (-ν - μ) * (ascPochhammer ℂ k).eval (-ν - μ + 1) * (-ν - μ + 1 + k) := by
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_left_eval]; push_cast; ring
    have ha1_1 : (ascPochhammer ℂ (k + 1)).eval (-ν) =
        (-ν) * (ascPochhammer ℂ k).eval (-ν + 1) := ascPochhammer_succ_left_eval k (-ν)
    have hb1_1 : (ascPochhammer ℂ (k + 1)).eval (-ν - μ) =
        (-ν - μ) * (ascPochhammer ℂ k).eval (-ν - μ + 1) := ascPochhammer_succ_left_eval k (-ν - μ)
    have ha0_2 : (ascPochhammer ℂ (k + 2)).eval (-(ν - 1)) =
        (ascPochhammer ℂ k).eval (-ν + 1) * (-ν + 1 + k) * (-ν + 2 + k) := by
      rw [show -(ν - 1) = -ν + 1 by ring, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      push_cast; ring
    have hb0_2 : (ascPochhammer ℂ (k + 2)).eval (-(ν - 1) - μ) =
        (ascPochhammer ℂ k).eval (-ν - μ + 1) * (-ν - μ + 1 + k) * (-ν - μ + 2 + k) := by
      rw [show -(ν - 1) - μ = -ν - μ + 1 by ring, ascPochhammer_succ_eval,
        ascPochhammer_succ_eval]
      push_cast; ring
    have ha0_1 : (ascPochhammer ℂ (k + 1)).eval (-(ν - 1)) =
        (ascPochhammer ℂ k).eval (-ν + 1) * (-ν + 1 + k) := by
      rw [show -(ν - 1) = -ν + 1 by ring, ascPochhammer_succ_eval]
    have hb0_1 : (ascPochhammer ℂ (k + 1)).eval (-(ν - 1) - μ) =
        (ascPochhammer ℂ k).eval (-ν - μ + 1) * (-ν - μ + 1 + k) := by
      rw [show -(ν - 1) - μ = -ν - μ + 1 by ring, ascPochhammer_succ_eval]
    have ha0_0 : (ascPochhammer ℂ k).eval (-(ν - 1)) = (ascPochhammer ℂ k).eval (-ν + 1) := by
      congr 1; ring
    have hb0_0 : (ascPochhammer ℂ k).eval (-(ν - 1) - μ) =
        (ascPochhammer ℂ k).eval (-ν - μ + 1) := by congr 1; ring
    simp only [div_eq_mul_inv, mul_inv]
    rw [hfac2, hfac1, hG1, hG0, ha2, hb2, ha1_2, hb1_2, ha1_1, hb1_1, ha0_2, hb0_2, ha0_1, hb0_1,
      ha0_0, hb0_0]
    have hk1_ne : (k : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have hk2_ne : (k : ℂ) + 2 ≠ 0 := by exact_mod_cast (k + 2).succ_ne_zero
    have hk_ne : (k ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    field_simp [hk1_ne, hk2_ne, hk_ne]
    ring

/-- Three-term degree recurrence for `Complex.assocLegendreFirst`:
$(\nu - \mu + 1) P_{\nu + 1}^\mu(z) - (2\nu + 1) z P_\nu^\mu(z) +
(\nu + \mu) P_{\nu - 1}^\mu(z) = 0$
for all $\nu, \mu \in \mathbb{C}$ and $\mathrm{Re}\,z > 0$. -/
theorem three_term_assocLegendreFirst (ν μ : ℂ) {z : ℂ} (hz : 0 < z.re) :
    (ν - μ + 1) * assocLegendreFirst (ν + 1) μ z -
      (2 * ν + 1) * z * assocLegendreFirst ν μ z +
      (ν + μ) * assocLegendreFirst (ν - 1) μ z = 0 := by
  by_cases hz1 : z = 1
  · subst hz1
    simp only [assocLegendreFirst_def, sub_self, zero_div, div_zero, mul_one, add_self_div_two,
      one_cpow, regularizedGaussHGFun_zero]
    by_cases hμ : μ = 0
    · subst hμ
      simp only [zero_div, cpow_zero, sub_zero]
      ring
    · have hμ2 : μ / 2 ≠ 0 := div_ne_zero hμ two_ne_zero
      rw [zero_cpow hμ2]; ring
  have hzm1_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  have hzp1_ne : z + 1 ≠ 0 := fun h ↦ by
    have := congrArg re h; simp only [add_re, one_re, zero_re] at this; linarith
  have h2_ne : (z + 1) / 2 ≠ 0 := div_ne_zero hzp1_ne two_ne_zero
  let w : ℂ := (z - 1) / (z + 1)
  have hw : ‖w‖ < 1 := norm_sub_one_div_add_one_lt_one hz
  have h1mw : 1 - w = 2 / (z + 1) := by dsimp [w]; field_simp [hzp1_ne]; ring
  have h1mw_ne : 1 - w ≠ 0 := by rw [h1mw]; exact div_ne_zero two_ne_zero hzp1_ne
  have h1pw : 1 + w = 2 * z / (z + 1) := by dsimp [w]; field_simp [hzp1_ne]; ring
  have hcp1 : ((z + 1) / 2) ^ (ν + 1) = ((z + 1) / 2) ^ ν * (1 - w)⁻¹ := by
    rw [cpow_add _ _ h2_ne, cpow_one, h1mw, inv_div]
  have hcp_1 : ((z + 1) / 2) ^ (ν - 1) = ((z + 1) / 2) ^ ν * (1 - w) := by
    rw [sub_eq_add_neg, cpow_add _ _ h2_ne, cpow_neg, cpow_one, h1mw, inv_div]
  have hz_eq : z = (1 + w) / (1 - w) := by
    rw [h1pw, h1mw]; field_simp [hzp1_ne]
  let F1 := regularizedGaussHGFun (-(ν + 1)) (-(ν + 1) - μ) (1 - μ) w
  let F0 := regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) w
  let Fm1 := regularizedGaussHGFun (-(ν - 1)) (-(ν - 1) - μ) (1 - μ) w
  have hrel : (ν - μ + 1) * F1 - (2 * ν + 1) * (1 + w) * F0 +
      (ν + μ) * (1 - w) ^ 2 * Fm1 = 0 := by
    let c1 : ℕ → ℂ := fun n ↦ ((ascPochhammer ℂ n).eval (-(ν + 1)) *
      (ascPochhammer ℂ n).eval (-(ν + 1) - μ)) / (n ! * Gamma (1 - μ + n))
    let c0 : ℕ → ℂ := fun n ↦ ((ascPochhammer ℂ n).eval (-ν) *
      (ascPochhammer ℂ n).eval (-ν - μ)) / (n ! * Gamma (1 - μ + n))
    let cm1 : ℕ → ℂ := fun n ↦ ((ascPochhammer ℂ n).eval (-(ν - 1)) *
      (ascPochhammer ℂ n).eval (-(ν - 1) - μ)) / (n ! * Gamma (1 - μ + n))
    have hs1 : HasSum (fun n ↦ c1 n * w ^ n) F1 :=
      (Complex.hasSum_regularizedGaussHGFun (-(ν + 1)) (-(ν + 1) - μ) (1 - μ) hw).congr_fun
        fun n ↦ by rw [coeff_regularizedGaussHGFunSeries]
    have hs0 : HasSum (fun n ↦ c0 n * w ^ n) F0 :=
      (Complex.hasSum_regularizedGaussHGFun (-ν) (-ν - μ) (1 - μ) hw).congr_fun
        fun n ↦ by rw [coeff_regularizedGaussHGFunSeries]
    have hsm1 : HasSum (fun n ↦ cm1 n * w ^ n) Fm1 :=
      (Complex.hasSum_regularizedGaussHGFun (-(ν - 1)) (-(ν - 1) - μ) (1 - μ) hw).congr_fun
        fun n ↦ by rw [coeff_regularizedGaussHGFunSeries]
    have hwF0 : HasSum (fun n : ℕ ↦ (if n = 0 then 0 else c0 (n - 1)) * w ^ n) (w * F0) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
      exact (hs0.mul_left w).congr_fun fun n ↦ by
        dsimp only [c0]; simp [pow_succ]; ring
    have hwFm1 : HasSum (fun n : ℕ ↦ (if n = 0 then 0 else cm1 (n - 1)) * w ^ n) (w * Fm1) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
      exact (hsm1.mul_left w).congr_fun fun n ↦ by
        dsimp only [cm1]; simp [pow_succ]; ring
    have hw2Fm1 : HasSum (fun n : ℕ ↦ (if n ≤ 1 then 0 else cm1 (n - 2)) * w ^ n)
        (w ^ 2 * Fm1) := by
      rw [← hasSum_nat_add_iff' 2]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, le_refl, Nat.reduceLeDiff,
        ↓reduceIte, zero_mul, add_zero, sub_zero]
      exact (hsm1.mul_left (w ^ 2)).congr_fun fun n ↦ by
        dsimp only [cm1]; simp [pow_add]; ring
    have hsum1 : HasSum (fun n ↦ ((ν - μ + 1) * c1 n) * w ^ n) ((ν - μ + 1) * F1) :=
      (hs1.mul_left (ν - μ + 1)).congr_fun fun n ↦ by ring
    have hsum2 : HasSum (fun n ↦ ((2 * ν + 1) * (c0 n + if n = 0 then 0 else c0 (n - 1))) * w ^ n)
        ((2 * ν + 1) * (1 + w) * F0) := by
      simpa only [show (2 * ν + 1) * (F0 + w * F0) = (2 * ν + 1) * (1 + w) * F0 by ring] using
        ((hs0.add hwF0).mul_left (2 * ν + 1)).congr_fun fun n ↦ by ring
    have hsum3 : HasSum (fun n ↦ ((ν + μ) * (cm1 n - 2 * (if n = 0 then 0 else cm1 (n - 1)) +
        (if n ≤ 1 then 0 else cm1 (n - 2)))) * w ^ n) ((ν + μ) * (1 - w) ^ 2 * Fm1) := by
      simpa only [show (ν + μ) * (Fm1 - 2 * (w * Fm1) + w ^ 2 * Fm1) =
          (ν + μ) * (1 - w) ^ 2 * Fm1 by ring] using
        (((hsm1.sub (hwFm1.mul_left 2)).add hw2Fm1).mul_left (ν + μ)).congr_fun fun n ↦ by ring
    have htot : HasSum (fun _ : ℕ ↦ (0 : ℂ))
        ((ν - μ + 1) * F1 - (2 * ν + 1) * (1 + w) * F0 + (ν + μ) * (1 - w) ^ 2 * Fm1) :=
      ((hsum1.sub hsum2).add hsum3).congr_fun fun n ↦ by
        symm
        calc
          _ = ((ν - μ + 1) * c1 n - (2 * ν + 1) * (c0 n + if n = 0 then 0 else c0 (n - 1)) +
                (ν + μ) * (cm1 n - 2 * (if n = 0 then 0 else cm1 (n - 1)) +
                  (if n ≤ 1 then 0 else cm1 (n - 2)))) * w ^ n := by ring
          _ = 0 * w ^ n := by dsimp only [c1, c0, cm1]; rw [three_term_hypergeom_coeff]
          _ = 0 := zero_mul _
    exact htot.unique hasSum_zero
  have hz_occ : (2 * ν + 1) * z = (2 * ν + 1) * ((1 + w) / (1 - w)) := by rw [hz_eq]
  rw [assocLegendreFirst_def, assocLegendreFirst_def, assocLegendreFirst_def, hcp1, hcp_1, hz_occ]
  change (ν - μ + 1) * (((z + 1) / (z - 1)) ^ (μ / 2) * (((z + 1) / 2) ^ ν * (1 - w)⁻¹) * F1) -
      (2 * ν + 1) * ((1 + w) / (1 - w)) *
        (((z + 1) / (z - 1)) ^ (μ / 2) * ((z + 1) / 2) ^ ν * F0) +
      (ν + μ) * (((z + 1) / (z - 1)) ^ (μ / 2) * (((z + 1) / 2) ^ ν * (1 - w)) * Fm1) = 0
  have hfac :
      (ν - μ + 1) * (((z + 1) / (z - 1)) ^ (μ / 2) * (((z + 1) / 2) ^ ν * (1 - w)⁻¹) * F1) -
        (2 * ν + 1) * ((1 + w) / (1 - w)) *
          (((z + 1) / (z - 1)) ^ (μ / 2) * ((z + 1) / 2) ^ ν * F0) +
        (ν + μ) * (((z + 1) / (z - 1)) ^ (μ / 2) * (((z + 1) / 2) ^ ν * (1 - w)) * Fm1) =
      (((z + 1) / (z - 1)) ^ (μ / 2) * ((z + 1) / 2) ^ ν * (1 - w)⁻¹) *
        ((ν - μ + 1) * F1 - (2 * ν + 1) * (1 + w) * F0 + (ν + μ) * (1 - w) ^ 2 * Fm1) := by
    field_simp [h1mw_ne]
  rw [hfac, hrel, mul_zero]

end Complex

namespace Real

/-- Three-term degree recurrence for `Real.assocLegendreFirst`:
$(\nu - \mu + 1) P_{\nu + 1}^\mu(x) - (2\nu + 1) x P_\nu^\mu(x) +
(\nu + \mu) P_{\nu - 1}^\mu(x) = 0$ for all $\nu, \mu \in \mathbb{R}$ and `1 < x`. -/
theorem three_term_assocLegendreFirst (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    (ν - μ + 1) * assocLegendreFirst (ν + 1) μ x -
      (2 * ν + 1) * x * assocLegendreFirst ν μ x +
      (ν + μ) * assocLegendreFirst (ν - 1) μ x = 0 := by
  have hC := Complex.three_term_assocLegendreFirst (ν : ℂ) (μ : ℂ) (z := (x : ℂ))
    (by simpa using (by linarith : (0 : ℝ) < x))
  have hre := congrArg Complex.re hC
  rw [Complex.zero_re] at hre
  have h1 := ofReal_assocLegendreFirst (ν + 1) μ hx
  have h0 := ofReal_assocLegendreFirst ν μ hx
  have hm1 := ofReal_assocLegendreFirst (ν - 1) μ hx
  push_cast at h1 h0 hm1
  rw [← h1, ← h0, ← hm1] at hre
  norm_cast at hre

/-- Three-term order recurrence for `Real.assocLegendreFirst`:
$P_\nu^{\mu + 1}(x) + \frac{2\mu x}{\sqrt{x^2 - 1}} P_\nu^\mu(x) =
(\nu + \mu)(\nu - \mu + 1) P_\nu^{\mu - 1}(x)$ for all $\nu, \mu \in \mathbb{R}$ and `1 < x`. -/
theorem assocLegendreFirst_order_recurrence (ν μ : ℝ) {x : ℝ} (hx : 1 < x) :
    assocLegendreFirst ν (μ + 1) x +
      (2 * μ * x / Real.sqrt (x ^ 2 - 1)) * assocLegendreFirst ν μ x =
      (ν + μ) * (ν - μ + 1) * assocLegendreFirst ν (μ - 1) x := by
  have hx1_pos : 0 < x - 1 := sub_pos.mpr hx
  have hxp1_pos : 0 < x + 1 := by linarith
  have hx2_pos : 0 < x ^ 2 - 1 := by nlinarith
  have hsqrt_ne : Real.sqrt (x ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr hx2_pos).ne'
  apply Complex.ofReal_injective
  rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_add, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
    ofReal_assocLegendreFirst ν (μ + 1) hx, ofReal_assocLegendreFirst ν μ hx,
    ofReal_assocLegendreFirst ν (μ - 1) hx]
  push_cast
  let w : ℂ := ((x : ℂ) - 1) / ((x : ℂ) + 1)
  have hw : ‖w‖ < 1 :=
    Complex.norm_sub_one_div_add_one_lt_one (by simpa using (by linarith : (0 : ℝ) < x))
  have hzm1_ne : (x : ℂ) - 1 ≠ 0 := by exact_mod_cast hx1_pos.ne'
  have hzp1_ne : (x : ℂ) + 1 ≠ 0 := by exact_mod_cast hxp1_pos.ne'
  have hu_ne : ((x : ℂ) + 1) / ((x : ℂ) - 1) ≠ 0 := div_ne_zero hzp1_ne hzm1_ne
  let cp_m1 := (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ (((μ : ℂ) - 1) / 2)
  have hcp0 : (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) =
      cp_m1 * ((Real.sqrt (x ^ 2 - 1) : ℂ) / ((x : ℂ) - 1)) := by
    dsimp [cp_m1]
    have hadd : (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((μ : ℂ) / 2) =
        (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ (((μ : ℂ) - 1) / 2) *
          (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((1 / 2 : ℝ) : ℂ) := by
      rw [← Complex.cpow_add _ _ hu_ne]; congr 1; push_cast; ring
    rw [hadd]; congr 1
    have h12 : (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ ((1 / 2 : ℝ) : ℂ) =
        ((Real.sqrt ((x + 1) / (x - 1)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_add, ← Complex.ofReal_sub, ← Complex.ofReal_div,
        ← Complex.ofReal_cpow (by positivity), Real.sqrt_eq_rpow]
    rw [h12, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_div]
    congr 1
    rw [eq_div_iff hx1_pos.ne']
    nth_rw 2 [← Real.sqrt_sq hx1_pos.le]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hx1_pos.ne']; ring
  have hcp1 : (((x : ℂ) + 1) / ((x : ℂ) - 1)) ^ (((μ : ℂ) + 1) / 2) =
      cp_m1 * (((x : ℂ) + 1) / ((x : ℂ) - 1)) := by
    dsimp [cp_m1]
    rw [show ((μ : ℂ) + 1) / 2 = ((μ : ℂ) - 1) / 2 + 1 by ring, Complex.cpow_add _ _ hu_ne,
      Complex.cpow_one]
  have hsqrtC_ne : (Real.sqrt (x ^ 2 - 1) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_ne
  let Fp1 := Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - ((μ : ℂ) + 1))
    (1 - ((μ : ℂ) + 1)) w
  let F0 := Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ)) (1 - (μ : ℂ)) w
  let Fm1 := Complex.regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - ((μ : ℂ) - 1))
    (1 - ((μ : ℂ) - 1)) w
  have hcoeff : ∀ n : ℕ,
      (if n = 0 then
        ((Complex.Gamma (1 - ((μ : ℂ) + 1)))⁻¹ + (μ : ℂ) * (Complex.Gamma (1 - (μ : ℂ)))⁻¹)
      else
        (((ascPochhammer ℂ n).eval (-(ν : ℂ)) *
            (ascPochhammer ℂ n).eval (-(ν : ℂ) - ((μ : ℂ) + 1))) /
            (n ! * Complex.Gamma (1 - ((μ : ℂ) + 1) + n)) +
          (μ : ℂ) * ((ascPochhammer ℂ n).eval (-(ν : ℂ)) *
            (ascPochhammer ℂ n).eval (-(ν : ℂ) - (μ : ℂ))) /
            (n ! * Complex.Gamma (1 - (μ : ℂ) + n)) +
          (μ : ℂ) * ((ascPochhammer ℂ (n - 1)).eval (-(ν : ℂ)) *
            (ascPochhammer ℂ (n - 1)).eval (-(ν : ℂ) - (μ : ℂ))) /
            ((n - 1)! * Complex.Gamma (1 - (μ : ℂ) + (n - 1 : ℕ))) -
          ((ν : ℂ) + (μ : ℂ)) * ((ν : ℂ) - (μ : ℂ) + 1) *
            ((ascPochhammer ℂ (n - 1)).eval (-(ν : ℂ)) *
              (ascPochhammer ℂ (n - 1)).eval (-(ν : ℂ) - ((μ : ℂ) - 1))) /
              ((n - 1)! * Complex.Gamma (1 - ((μ : ℂ) - 1) + (n - 1 : ℕ))))) = 0 := by
    intro n
    rcases n with _ | k
    · simp only [↓reduceIte]
      rw [show 1 - ((μ : ℂ) + 1) = -(μ : ℂ) by ring,
        Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (-(μ : ℂ)),
        show -(μ : ℂ) + 1 = 1 - (μ : ℂ) by ring]
      ring
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      rcases k with _ | m
      · simp only [zero_add, Nat.cast_zero, add_zero, Nat.factorial_zero, Nat.factorial_one,
          Nat.cast_one, one_mul, ascPochhammer_succ_eval, ascPochhammer_zero, eval_one,
          div_eq_mul_inv]
        have hG := Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 - (μ : ℂ))
        rw [show (1 - (μ : ℂ) + 1) = 2 - (μ : ℂ) by ring] at hG
        simp only [show (1 - ((μ : ℂ) + 1) + (1 : ℂ)) = 1 - (μ : ℂ) by ring,
          show (1 - ((μ : ℂ) - 1) : ℂ) = 2 - (μ : ℂ) by ring,
          show (1 - (μ : ℂ) + (1 : ℂ)) = 2 - (μ : ℂ) by ring, hG]
        ring
      · have hfac : (((m + 2)! : ℕ) : ℂ) = ((m : ℂ) + 2) * (((m + 1)! : ℕ) : ℂ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        have hG1 : (Complex.Gamma (1 - (μ : ℂ) + ((m + 1 : ℕ) : ℂ)))⁻¹ =
            (1 - (μ : ℂ) + ((m : ℂ) + 1)) *
              (Complex.Gamma (1 - (μ : ℂ) + ((m + 2 : ℕ) : ℂ)))⁻¹ := by
          rw [show 1 - (μ : ℂ) + ((m + 1 : ℕ) : ℂ) = 1 - (μ : ℂ) + ((m : ℂ) + 1) by push_cast; ring,
            Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (1 - (μ : ℂ) + ((m : ℂ) + 1)),
            show 1 - (μ : ℂ) + ((m : ℂ) + 1) + 1 = 1 - (μ : ℂ) + ((m + 2 : ℕ) : ℂ) by
              push_cast; ring]
        have hP_nu : (ascPochhammer ℂ (m + 2)).eval (-(ν : ℂ)) =
            (ascPochhammer ℂ (m + 1)).eval (-(ν : ℂ)) * (-(ν : ℂ) + (m + 1 : ℂ)) := by
          rw [ascPochhammer_succ_eval]; push_cast; rfl
        have hP_1 : (ascPochhammer ℂ (m + 2)).eval (-(ν : ℂ) - ((μ : ℂ) + 1)) =
            (-(ν : ℂ) - (μ : ℂ) - 1) * (-(ν : ℂ) - (μ : ℂ)) *
              (ascPochhammer ℂ m).eval (-(ν : ℂ) - (μ : ℂ) + 1) := by
          rw [Complex.ascPochhammer_succ_left_eval, Complex.ascPochhammer_succ_left_eval,
            show -(ν : ℂ) - ((μ : ℂ) + 1) + 1 = -(ν : ℂ) - (μ : ℂ) by ring]; ring
        have hP_0_2 : (ascPochhammer ℂ (m + 2)).eval (-(ν : ℂ) - (μ : ℂ)) =
            (-(ν : ℂ) - (μ : ℂ)) * (ascPochhammer ℂ m).eval (-(ν : ℂ) - (μ : ℂ) + 1) *
              (-(ν : ℂ) - (μ : ℂ) + 1 + m) := by
          rw [ascPochhammer_succ_eval, Complex.ascPochhammer_succ_left_eval]; push_cast; ring
        have hP_0_1 : (ascPochhammer ℂ (m + 1)).eval (-(ν : ℂ) - (μ : ℂ)) =
            (-(ν : ℂ) - (μ : ℂ)) * (ascPochhammer ℂ m).eval (-(ν : ℂ) - (μ : ℂ) + 1) :=
          Complex.ascPochhammer_succ_left_eval m (-(ν : ℂ) - (μ : ℂ))
        have hP_m1 : (ascPochhammer ℂ (m + 1)).eval (-(ν : ℂ) - ((μ : ℂ) - 1)) =
            (ascPochhammer ℂ m).eval (-(ν : ℂ) - (μ : ℂ) + 1) *
              (-(ν : ℂ) - (μ : ℂ) + 1 + m) := by
          rw [show -(ν : ℂ) - ((μ : ℂ) - 1) = -(ν : ℂ) - (μ : ℂ) + 1 by ring,
            ascPochhammer_succ_eval]
        have hG_a : Complex.Gamma (1 - ((μ : ℂ) + 1) + ((m + 2 : ℕ) : ℂ)) =
            Complex.Gamma (1 - (μ : ℂ) + ((m + 1 : ℕ) : ℂ)) := by
          congr 1; push_cast; ring
        have hG_b : Complex.Gamma (1 - ((μ : ℂ) - 1) + ((m + 1 : ℕ) : ℂ)) =
            Complex.Gamma (1 - (μ : ℂ) + ((m + 2 : ℕ) : ℂ)) := by
          congr 1; push_cast; ring
        simp only [div_eq_mul_inv, mul_inv]
        rw [hG_a, hG_b, hG1, hfac, hP_nu, hP_1, hP_0_2, hP_0_1, hP_m1]
        have hm2_ne : (m : ℂ) + 2 ≠ 0 := by exact_mod_cast (m + 2).succ_ne_zero
        have hm1_ne : (((m + 1)! : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (m + 1).factorial_ne_zero
        field_simp [hm2_ne, hm1_ne]
        ring
  have hF_rel : Fp1 + (μ : ℂ) * (1 + w) * F0 =
      ((ν : ℂ) + (μ : ℂ)) * ((ν : ℂ) - (μ : ℂ) + 1) * w * Fm1 := by
    let c1 : ℕ → ℂ := fun n ↦ ((ascPochhammer ℂ n).eval (-(ν : ℂ)) *
      (ascPochhammer ℂ n).eval (-(ν : ℂ) - ((μ : ℂ) + 1))) /
      (n ! * Complex.Gamma (1 - ((μ : ℂ) + 1) + n))
    let c0 : ℕ → ℂ := fun n ↦ ((ascPochhammer ℂ n).eval (-(ν : ℂ)) *
      (ascPochhammer ℂ n).eval (-(ν : ℂ) - (μ : ℂ))) / (n ! * Complex.Gamma (1 - (μ : ℂ) + n))
    let cm1 : ℕ → ℂ := fun n ↦ ((ascPochhammer ℂ n).eval (-(ν : ℂ)) *
      (ascPochhammer ℂ n).eval (-(ν : ℂ) - ((μ : ℂ) - 1))) /
      (n ! * Complex.Gamma (1 - ((μ : ℂ) - 1) + n))
    have hs1 : HasSum (fun n ↦ c1 n * w ^ n) Fp1 :=
      (Complex.hasSum_regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - ((μ : ℂ) + 1))
        (1 - ((μ : ℂ) + 1)) hw).congr_fun fun n ↦ by
          rw [Complex.coeff_regularizedGaussHGFunSeries]
    have hs0 : HasSum (fun n ↦ c0 n * w ^ n) F0 :=
      (Complex.hasSum_regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - (μ : ℂ))
        (1 - (μ : ℂ)) hw).congr_fun fun n ↦ by
          rw [Complex.coeff_regularizedGaussHGFunSeries]
    have hsm1 : HasSum (fun n ↦ cm1 n * w ^ n) Fm1 :=
      (Complex.hasSum_regularizedGaussHGFun (-(ν : ℂ)) (-(ν : ℂ) - ((μ : ℂ) - 1))
        (1 - ((μ : ℂ) - 1)) hw).congr_fun fun n ↦ by
          rw [Complex.coeff_regularizedGaussHGFunSeries]
    have hwF0 : HasSum (fun n : ℕ ↦ (if n = 0 then 0 else c0 (n - 1)) * w ^ n) (w * F0) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
      exact (hs0.mul_left w).congr_fun fun n ↦ by
        dsimp only [c0]; simp [pow_succ]; ring
    have hwFm1 : HasSum (fun n : ℕ ↦ (if n = 0 then 0 else cm1 (n - 1)) * w ^ n) (w * Fm1) := by
      rw [← hasSum_nat_add_iff' 1]
      simp only [Finset.sum_range_one, ↓reduceIte, zero_mul, sub_zero]
      exact (hsm1.mul_left w).congr_fun fun n ↦ by
        dsimp only [cm1]; simp [pow_succ]; ring
    have ha := (hs1.add (hs0.mul_left (μ : ℂ))).add (hwF0.mul_left (μ : ℂ))
    have hb := hwFm1.mul_left (((ν : ℂ) + (μ : ℂ)) * ((ν : ℂ) - (μ : ℂ) + 1))
    have hsum_eq : Fp1 + (μ : ℂ) * F0 + (μ : ℂ) * (w * F0) -
        ((ν : ℂ) + (μ : ℂ)) * ((ν : ℂ) - (μ : ℂ) + 1) * (w * Fm1) =
        Fp1 + (μ : ℂ) * (1 + w) * F0 -
          ((ν : ℂ) + (μ : ℂ)) * ((ν : ℂ) - (μ : ℂ) + 1) * w * Fm1 := by ring
    have htot : HasSum (fun _ : ℕ ↦ (0 : ℂ))
        (Fp1 + (μ : ℂ) * (1 + w) * F0 -
          ((ν : ℂ) + (μ : ℂ)) * ((ν : ℂ) - (μ : ℂ) + 1) * w * Fm1) := by
      rw [← hsum_eq]
      refine (ha.sub hb).congr_fun fun n ↦ ?_
      have hcn := hcoeff n
      dsimp only [c1, c0, cm1] at hcn ⊢
      rcases n with _ | k
      · simp only [↓reduceIte, pow_zero, mul_one, mul_zero, add_zero, sub_zero,
          ascPochhammer_zero, eval_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero,
          one_mul] at hcn ⊢
        simpa [one_div] using hcn.symm
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hcn ⊢
        have h0 := congrArg (· * w ^ (k + 1)) hcn
        rw [zero_mul] at h0
        symm
        rw [← h0]
        ring
    have h0 := htot.unique hasSum_zero
    linear_combination h0
  rw [Complex.assocLegendreFirst_def, Complex.assocLegendreFirst_def,
    Complex.assocLegendreFirst_def, hcp1, hcp0]
  change cp_m1 * (((x : ℂ) + 1) / ((x : ℂ) - 1)) * (((x : ℂ) + 1) / 2) ^ (ν : ℂ) * Fp1 +
      2 * (μ : ℂ) * (x : ℂ) / (Real.sqrt (x ^ 2 - 1) : ℂ) *
        (cp_m1 * ((Real.sqrt (x ^ 2 - 1) : ℂ) / ((x : ℂ) - 1)) *
          (((x : ℂ) + 1) / 2) ^ (ν : ℂ) * F0) =
      ((ν : ℂ) + (μ : ℂ)) * ((ν : ℂ) - (μ : ℂ) + 1) *
        (cp_m1 * (((x : ℂ) + 1) / 2) ^ (ν : ℂ) * Fm1)
  have h1pw : 1 + w = 2 * (x : ℂ) / ((x : ℂ) + 1) := by
    dsimp [w]; field_simp [hzp1_ne]; ring
  calc cp_m1 * (((x : ℂ) + 1) / ((x : ℂ) - 1)) * (((x : ℂ) + 1) / 2) ^ (ν : ℂ) * Fp1 +
        2 * (μ : ℂ) * (x : ℂ) / (Real.sqrt (x ^ 2 - 1) : ℂ) *
          (cp_m1 * ((Real.sqrt (x ^ 2 - 1) : ℂ) / ((x : ℂ) - 1)) *
            (((x : ℂ) + 1) / 2) ^ (ν : ℂ) * F0)
      = cp_m1 * (((x : ℂ) + 1) / ((x : ℂ) - 1)) * (((x : ℂ) + 1) / 2) ^ (ν : ℂ) *
          (Fp1 + (μ : ℂ) * (1 + w) * F0) := by
        rw [h1pw]; field_simp [hsqrtC_ne, hzm1_ne, hzp1_ne]
    _ = cp_m1 * (((x : ℂ) + 1) / ((x : ℂ) - 1)) * (((x : ℂ) + 1) / 2) ^ (ν : ℂ) *
          (((ν : ℂ) + (μ : ℂ)) * ((ν : ℂ) - (μ : ℂ) + 1) * w * Fm1) := by rw [hF_rel]
    _ = ((ν : ℂ) + (μ : ℂ)) * ((ν : ℂ) - (μ : ℂ) + 1) *
          (cp_m1 * (((x : ℂ) + 1) / 2) ^ (ν : ℂ) * Fm1) := by
        dsimp [w]; field_simp [hzm1_ne, hzp1_ne]

end Real

namespace Polynomial

/-! ### 5. Legendre Polynomial Derivative Identities -/

private lemma legendre_three_term (p : ℕ) (hp : 1 ≤ p) :
    C ((p : ℝ) + 1) * legendre (p + 1) - C (2 * (p : ℝ) + 1) * X * legendre p +
      C (p : ℝ) * legendre (p - 1) = 0 := by
  refine eq_of_infinite_eval_eq _ _ ((Set.Ioi_infinite (1 : ℝ)).mono fun x hx ↦ ?_)
  have hx1 : (1 : ℝ) < x := hx
  have hrec := Real.three_term_assocLegendreFirst (p : ℝ) 0 hx1
  have h1 := Real.assocLegendreFirst_natCast_zero_order (p + 1) hx1
  have h0 := Real.assocLegendreFirst_natCast_zero_order p hx1
  have hm1 := Real.assocLegendreFirst_natCast_zero_order (p - 1) hx1
  push_cast at h1 h0 hm1
  rw [sub_zero, add_zero, h1, h0,
    show ((p : ℝ) - 1) = ((p - 1 : ℕ) : ℝ) by rw [Nat.cast_sub hp, Nat.cast_one], hm1] at hrec
  simp only [Set.mem_ofPred_eq, eval_add, eval_sub, eval_mul, eval_C, eval_X, eval_zero]
  exact hrec

private lemma shiftedLegendre_deriv_coeff_int (p k : ℕ) (hp : 1 ≤ p) :
    ((k : ℤ) + 1) * ((shiftedLegendre (p + 1)).coeff (k + 1) -
        (shiftedLegendre (p - 1)).coeff (k + 1)) =
      (-2 : ℤ) * (2 * (p : ℤ) + 1) * (shiftedLegendre p).coeff k := by
  rw [coeff_shiftedLegendre, coeff_shiftedLegendre, coeff_shiftedLegendre]
  have hid :
      ((k : ℤ) + 1) * (((p + 1).choose (k + 1) : ℤ) * ((p + 1 + (k + 1)).choose (p + 1) : ℤ) -
        ((p - 1).choose (k + 1) : ℤ) * ((p - 1 + (k + 1)).choose (p - 1) : ℤ)) =
      2 * (2 * (p : ℤ) + 1) * (p.choose k : ℤ) * ((p + k).choose p : ℤ) := by
    by_cases hpk : p < k
    · simp [Nat.choose_eq_zero_of_lt (by omega : p + 1 < k + 1),
        Nat.choose_eq_zero_of_lt (by omega : p - 1 < k + 1), Nat.choose_eq_zero_of_lt hpk]
    · by_cases hkp : k = p
      · subst hkp
        rw [Nat.choose_self, Nat.choose_self, Nat.choose_eq_zero_of_lt (by omega : k - 1 < k + 1)]
        have hnat : (k + 1) * (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
          apply Nat.mul_right_cancel
            (Nat.mul_pos (Nat.factorial_pos (k + 1)) (Nat.factorial_pos (k + 1)))
          have hch1 : (2 * k + 2).choose (k + 1) * (k + 1)! * (k + 1)! = (2 * k + 2)! := by
            simpa [show 2 * k + 2 - (k + 1) = k + 1 by omega] using
              Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 2 by omega)
          have hch2 : (2 * k).choose k * k ! * k ! = (2 * k)! := by
            simpa [show 2 * k - k = k by omega] using
              Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
          calc (k + 1) * (2 * k + 2).choose (k + 1) * ((k + 1)! * (k + 1)!)
              = (k + 1) * ((2 * k + 2).choose (k + 1) * (k + 1)! * (k + 1)!) := by ring
            _ = (k + 1) * ((2 * k + 2) * (2 * k + 1) * (2 * k)!) := by
                rw [hch1, Nat.factorial_succ (2 * k + 1), Nat.factorial_succ (2 * k)]; ring
            _ = 2 * (2 * k + 1) * (2 * k).choose k * ((k + 1)! * (k + 1)!) := by
                rw [← hch2, Nat.factorial_succ k]; ring
        have hz : ((k : ℤ) + 1) * ((2 * k + 2).choose (k + 1) : ℤ) =
            2 * (2 * (k : ℤ) + 1) * ((2 * k).choose k : ℤ) := by exact_mod_cast hnat
        rw [show k + 1 + (k + 1) = 2 * k + 2 by omega, show k + k = 2 * k by omega]
        push_cast; linear_combination hz
      · by_cases hkp1 : k + 1 = p
        · obtain rfl : p = k + 1 := hkp1.symm
          rw [show (k + 1 + 1).choose (k + 1) = k + 2 by simp,
            Nat.choose_eq_zero_of_lt (by omega : k + 1 - 1 < k + 1),
            show (k + 1).choose k = k + 1 by simp]
          have hnat : (k + 1) * (k + 2) * (2 * k + 3).choose (k + 2) =
              2 * (2 * k + 3) * (k + 1) * (2 * k + 1).choose (k + 1) := by
            apply Nat.mul_right_cancel
              (Nat.mul_pos (Nat.factorial_pos (k + 2)) (Nat.factorial_pos (k + 1)))
            have hch1 : (2 * k + 3).choose (k + 2) * (k + 2)! * (k + 1)! = (2 * k + 3)! := by
              simpa [show 2 * k + 3 - (k + 2) = k + 1 by omega] using
                Nat.choose_mul_factorial_mul_factorial (show k + 2 ≤ 2 * k + 3 by omega)
            have hch2 : (2 * k + 1).choose (k + 1) * (k + 1)! * k ! = (2 * k + 1)! := by
              simpa [show 2 * k + 1 - (k + 1) = k by omega] using
                Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * k + 1 by omega)
            calc (k + 1) * (k + 2) * (2 * k + 3).choose (k + 2) * ((k + 2)! * (k + 1)!)
                = (k + 1) * (k + 2) *
                    ((2 * k + 3).choose (k + 2) * (k + 2)! * (k + 1)!) := by ring
              _ = (k + 1) * (k + 2) * ((2 * k + 3) * (2 * k + 2) * (2 * k + 1)!) := by
                  rw [hch1, Nat.factorial_succ (2 * k + 2), Nat.factorial_succ (2 * k + 1)]; ring
              _ = 2 * (2 * k + 3) * (k + 1) * (2 * k + 1).choose (k + 1) *
                    ((k + 2)! * (k + 1)!) := by
                  rw [← hch2, Nat.factorial_succ (k + 1), Nat.factorial_succ k]; ring
          have hz : ((k : ℤ) + 1) * (k + 2) * ((2 * k + 3).choose (k + 2) : ℤ) =
              2 * (2 * (k : ℤ) + 3) * (k + 1) * ((2 * k + 1).choose (k + 1) : ℤ) := by
            exact_mod_cast hnat
          rw [show k + 1 + 1 + (k + 1) = 2 * k + 3 by omega, show k + 1 + k = 2 * k + 1 by omega]
          push_cast; linear_combination hz
        · have hk2p : k + 2 ≤ p := by omega
          have hposZ : (((k + 1)! * (p - k)! * (k + 1)! : ℕ) : ℤ) ≠ 0 := by positivity
          apply Int.eq_of_mul_eq_mul_right hposZ
          have hN1 : (p + 1).choose (k + 1) * (p + 1 + (k + 1)).choose (p + 1) *
              ((k + 1)! * (p - k)! * (k + 1)!) = (p + k + 2)! := by
            rw [show p + 1 + (k + 1) = p + k + 2 by omega]
            have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ p + 1 by omega)
            have h2 := Nat.choose_mul_factorial_mul_factorial (show p + 1 ≤ p + k + 2 by omega)
            rw [show p + 1 - (k + 1) = p - k by omega] at h1
            rw [show p + k + 2 - (p + 1) = k + 1 by omega] at h2
            apply Nat.mul_right_cancel (Nat.factorial_pos (p + 1))
            calc (p + 1).choose (k + 1) * (p + k + 2).choose (p + 1) *
                  ((k + 1)! * (p - k)! * (k + 1)!) * (p + 1)!
                = ((p + 1).choose (k + 1) * (k + 1)! * (p - k)!) *
                    ((p + k + 2).choose (p + 1) * (p + 1)! * (k + 1)!) := by ring
              _ = (p + k + 2)! * (p + 1)! := by rw [h1, h2]; ring
          have hN2 : (p - 1).choose (k + 1) * (p - 1 + (k + 1)).choose (p - 1) *
              ((k + 1)! * (p - k)! * (k + 1)!) = (p - k) * (p - k - 1) * (p + k)! := by
            rw [show p - 1 + (k + 1) = p + k by omega]
            have h1 := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ p - 1 by omega)
            have h2 := Nat.choose_mul_factorial_mul_factorial (show p - 1 ≤ p + k by omega)
            rw [show p + k - (p - 1) = k + 1 by omega] at h2
            have ha : p - k = (p - k - 1) + 1 := by omega
            have hb : p - k - 1 = (p - 1 - (k + 1)) + 1 := by omega
            have hfac_pk : (p - k)! = (p - k) * (p - k - 1) * (p - 1 - (k + 1))! := by
              calc (p - k)! = ((p - k - 1) + 1) * (p - k - 1)! := by
                    nth_rw 1 [ha]; rw [Nat.factorial_succ]
                _ = (p - k) * (((p - 1 - (k + 1)) + 1) * (p - 1 - (k + 1))!) := by
                    rw [← ha]; nth_rw 1 [hb]; rw [Nat.factorial_succ]
                _ = (p - k) * (p - k - 1) * (p - 1 - (k + 1))! := by rw [← hb]; ring
            apply Nat.mul_right_cancel (Nat.factorial_pos (p - 1))
            calc (p - 1).choose (k + 1) * (p + k).choose (p - 1) *
                  ((k + 1)! * (p - k)! * (k + 1)!) * (p - 1)!
                = (p - k) * (p - k - 1) *
                    ((p - 1).choose (k + 1) * (k + 1)! * (p - 1 - (k + 1))!) *
                    ((p + k).choose (p - 1) * (p - 1)! * (k + 1)!) := by rw [hfac_pk]; ring
              _ = (p - k) * (p - k - 1) * (p + k)! * (p - 1)! := by rw [h1, h2]; ring
          have hN3 : p.choose k * (p + k).choose p * ((k + 1)! * (p - k)! * (k + 1)!) =
              (k + 1) * (k + 1) * (p + k)! := by
            have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ p by omega)
            have h2 := Nat.choose_mul_factorial_mul_factorial (show p ≤ p + k by omega)
            rw [show p + k - p = k by omega] at h2
            apply Nat.mul_right_cancel (Nat.factorial_pos p)
            calc p.choose k * (p + k).choose p * ((k + 1)! * (p - k)! * (k + 1)!) * p !
                = (k + 1) * (k + 1) * (p.choose k * k ! * (p - k)!) *
                    ((p + k).choose p * p ! * k !) := by rw [Nat.factorial_succ k]; ring
              _ = (k + 1) * (k + 1) * (p + k)! * p ! := by rw [h1, h2]; ring
          have hfac_pk2 : (p + k + 2)! = (p + k + 2) * (p + k + 1) * (p + k)! := by
            rw [Nat.factorial_succ (p + k + 1), Nat.factorial_succ (p + k)]; ring
          have hZ1 : ((p + 1).choose (k + 1) : ℤ) * ((p + 1 + (k + 1)).choose (p + 1) : ℤ) *
              (((k + 1)! * (p - k)! * (k + 1)! : ℕ) : ℤ) =
              ((p : ℤ) + k + 2) * ((p : ℤ) + k + 1) * ((p + k)! : ℤ) := by
            exact_mod_cast hN1.trans hfac_pk2
          have hZ2 : ((p - 1).choose (k + 1) : ℤ) * ((p - 1 + (k + 1)).choose (p - 1) : ℤ) *
              (((k + 1)! * (p - k)! * (k + 1)! : ℕ) : ℤ) =
              ((p : ℤ) - k) * ((p : ℤ) - k - 1) * ((p + k)! : ℤ) := by
            have hnatZ : ((p - 1).choose (k + 1) : ℤ) * ((p - 1 + (k + 1)).choose (p - 1) : ℤ) *
                (((k + 1)! * (p - k)! * (k + 1)! : ℕ) : ℤ) =
                ((p - k : ℕ) : ℤ) * ((p - k - 1 : ℕ) : ℤ) * ((p + k)! : ℤ) := by
              exact_mod_cast hN2
            rwa [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega),
              Nat.cast_one] at hnatZ
          have hZ3 : (p.choose k : ℤ) * ((p + k).choose p : ℤ) *
              (((k + 1)! * (p - k)! * (k + 1)! : ℕ) : ℤ) =
              ((k : ℤ) + 1) * ((k : ℤ) + 1) * ((p + k)! : ℤ) := by
            exact_mod_cast hN3
          calc ((k : ℤ) + 1) * (((p + 1).choose (k + 1) : ℤ) *
                  ((p + 1 + (k + 1)).choose (p + 1) : ℤ) -
                ((p - 1).choose (k + 1) : ℤ) * ((p - 1 + (k + 1)).choose (p - 1) : ℤ)) *
                (((k + 1)! * (p - k)! * (k + 1)! : ℕ) : ℤ)
              = ((k : ℤ) + 1) * (((p : ℤ) + k + 2) * ((p : ℤ) + k + 1) * ((p + k)! : ℤ) -
                  ((p : ℤ) - k) * ((p : ℤ) - k - 1) * ((p + k)! : ℤ)) := by
                linear_combination ((k : ℤ) + 1) * (hZ1 - hZ2)
            _ = 2 * (2 * (p : ℤ) + 1) * (((k : ℤ) + 1) * ((k : ℤ) + 1) * ((p + k)! : ℤ)) := by
                ring
            _ = 2 * (2 * (p : ℤ) + 1) * (p.choose k : ℤ) * ((p + k).choose p : ℤ) *
                  (((k + 1)! * (p - k)! * (k + 1)! : ℕ) : ℤ) := by
                linear_combination -(2 * (2 * (p : ℤ) + 1)) * hZ3
  rw [pow_succ (-1 : ℤ) k]
  linear_combination -((-1 : ℤ) ^ k) * hid

private lemma derivative_shiftedLegendre_succ_sub_pred (p : ℕ) (hp : 1 ≤ p) :
    derivative (shiftedLegendre (p + 1)) - derivative (shiftedLegendre (p - 1)) =
      C ((-2 : ℤ) * (2 * (p : ℤ) + 1)) * shiftedLegendre p := by
  ext k
  simp only [coeff_sub, coeff_derivative, coeff_C_mul]
  rw [← sub_mul, mul_comm, shiftedLegendre_deriv_coeff_int p k hp]

/-- Derivative difference identity for classical Legendre polynomials:
$P_{p + 1}' - P_{p - 1}' = (2p + 1) P_p$ for `1 ≤ p`. -/
theorem derivative_legendre_succ_sub_pred {p : ℕ} (hp : 1 ≤ p) :
    derivative (legendre (p + 1)) - derivative (legendre (p - 1)) =
      C (2 * (p : ℝ) + 1) * legendre p := by
  let q : ℝ[X] := C (1 / 2 : ℝ) * (1 - X)
  have hq' : derivative q = C (-1 / 2 : ℝ) := by
    dsimp [q]
    simp only [derivative_C_mul, derivative_sub, derivative_one, derivative_X, zero_sub, mul_neg,
      mul_one, ← C_neg]
    congr 1; ring
  rw [legendre_def, legendre_def, legendre_def, derivative_comp, derivative_comp, hq',
    ← mul_sub, ← sub_comp, derivative_map, derivative_map, ← Polynomial.map_sub,
    derivative_shiftedLegendre_succ_sub_pred p hp, Polynomial.map_mul, Polynomial.map_C,
    mul_comp, C_comp]
  simp only [eq_intCast, Int.cast_mul, Int.cast_neg, Int.cast_ofNat, Int.cast_add,
    Int.cast_natCast, Int.cast_one]
  rw [← mul_assoc, ← C_mul]
  congr 1; congr 1; ring

/-- Derivative identity relating $P_p^{(m)}$, $X P_p^{(m+1)}$, and $P_{p-1}^{(m+1)}$ for `1 ≤ p`:
$(p - m) P_p^{(m)} = X P_p^{(m + 1)} - P_{p - 1}^{(m + 1)}$. -/
theorem mul_iterate_derivative_legendre_sub_pred {p : ℕ} (hp : 1 ≤ p) (m : ℕ) :
    C ((p : ℝ) - m) * derivative^[m] (legendre p) =
      X * derivative^[m + 1] (legendre p) - derivative^[m + 1] (legendre (p - 1)) := by
  induction m with
  | zero =>
    simp only [Nat.cast_zero, sub_zero, Function.iterate_zero, id_eq]
    have h0 := congrArg derivative (legendre_three_term p hp)
    rw [mul_assoc (C (2 * (p : ℝ) + 1)) X, derivative_zero, derivative_add, derivative_sub,
      derivative_C_mul, derivative_C_mul, derivative_C_mul, derivative_mul, derivative_X,
      one_mul] at h0
    have hP1 : derivative (legendre (p + 1)) =
        C (2 * (p : ℝ) + 1) * legendre p + derivative (legendre (p - 1)) :=
      eq_add_of_sub_eq (derivative_legendre_succ_sub_pred hp)
    rw [hP1] at h0
    simp only [map_add, map_mul, map_ofNat, map_one] at h0 ⊢
    have hfac : (2 * C (p : ℝ) + 1) *
        (C (p : ℝ) * legendre p - (X * derivative (legendre p) - derivative (legendre (p - 1)))) =
        0 := by linear_combination h0
    have hne : (2 * C (p : ℝ) + 1) ≠ 0 := by
      rw [← C_ofNat, ← C_mul, ← C_1, ← C_add]
      exact C_ne_zero.mpr (by positivity)
    exact eq_of_sub_eq_zero ((mul_eq_zero.mp hfac).resolve_left hne)
  | succ m ih =>
    have hd := congrArg derivative ih
    rw [derivative_C_mul, derivative_sub, derivative_mul, derivative_X, one_mul,
      ← Function.iterate_succ_apply' derivative m (legendre p),
      ← Function.iterate_succ_apply' derivative (m + 1) (legendre p),
      ← Function.iterate_succ_apply' derivative (m + 1) (legendre (p - 1))] at hd
    have hC : C ((p : ℝ) - ((m : ℝ) + 1)) = C ((p : ℝ) - m) - C 1 := by
      rw [← C_sub]; congr 1; ring
    rw [Nat.cast_succ, hC, C_1, sub_mul, one_mul]
    linear_combination hd

end Polynomial
