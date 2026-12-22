module

public import PaperLib.Combinatorics.AlternatingPerm.Basic
public import PaperLib.Combinatorics.Enumerative.FelPolynomial.Identities
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic

import PaperLib.Combinatorics.Analytic.AlgebraicSingularity
import PaperLib.Combinatorics.Analytic.SingularityTransfer
import PaperLib.Combinatorics.Enumerative.DerivativePolynomial.Andre
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Asymptotics of Euler Zigzag Numbers via Meromorphic Singularity Transfer

This module proves the classical asymptotic formula for the Euler zigzag numbers
`Nat.eulerZigzag n` ($E_n = \lvert \mathrm{UD}_n \rvert$) and their exponential generating series
`PaperLib.PowerSeries.eulerZigzagSeries ℝ` by isolating the dominant simple pole of
$\sec z + \tan z = (1 + \sin z) / \cos z$ at $z = \pi / 2$ inside $\lvert z \rvert < 4$
(avoiding the conjugate singularity at $z = -\pi / 2$, where $1 + \sin(-\pi/2) = 0$, and the next
cosine zeros at $\pm 3\pi / 2$):

$$
  \frac{E_n}{n!} = \frac{4}{\pi} \left(\frac{2}{\pi}\right)^n + [X^n]\, h(X)
  \qquad \text{with } h \in \mathbb{R}\llbracket X \rrbracket
  \text{ holomorphic on } \lvert z \rvert < 3,
$$
whence $\frac{E_n}{n!} \sim 2 \left(\frac{2}{\pi}\right)^{n + 1}$,
$E_n \sim 2 \left(\frac{2}{\pi}\right)^{n + 1} n!$, and
$\lim_{n \to \infty} \frac{E_n}{n \, E_{n - 1}} = \frac{2}{\pi}$.

## Main declarations

* `PowerSeries.exists_onOpenDisc_three_eulerZigzagSeries_sub`: decomposition of
  `coeff n (eulerZigzagSeries ℝ)` into `(4 / Real.pi) * (2 / Real.pi) ^ n`
  plus a remainder series `h : ℝ⟦X⟧` satisfying `h.OnOpenDisc 3`.
* `PowerSeries.isLittleO_coeff_eulerZigzagSeries_sub`: super-exponential remainder decay
  `(coeff n (eulerZigzagSeries ℝ) - 2 * (2 / Real.pi) ^ (n + 1))`
  `=o[atTop] ((n : ℝ) ^ β * (2 / Real.pi) ^ n)` for every real `β`.
* `PowerSeries.isEquivalent_coeff_eulerZigzagSeries`,
  `Nat.isEquivalent_eulerZigzag_div_factorial`, `Nat.isEquivalent_eulerZigzag`:
  $E_n / n! \sim 2 (2 / \pi)^{n + 1}$ and $E_n \sim 2 (2 / \pi)^{n + 1} n!$.
* `Nat.tendsto_eulerZigzag_div_mul_pred`, `Nat.tendsto_mul_eulerZigzag_pred_div`,
  `Nat.tendsto_mul_eulerZigzag_sub_two_div`: ratio limits $E_n / (n E_{n - 1}) \to 2 / \pi$,
  $n E_{n - 1} / E_n \to \pi / 2$, and $n (n - 1) E_{n - 2} / E_n \to (\pi / 2)^2$.
* `Nat.eulerZigzag_div_factorial_zero_ne`: sharpness witness at `n = 0`.

## References

* Ran Pan, Jeffrey Remmel, *Counting alternating permutations with restricted prefix and
  suffix*, arXiv:2502.10727 (2025) (source licensed under CC BY 4.0).
-/

public section

open Filter Asymptotics
open scoped Nat Topology Asymptotics PowerSeries ENNReal

/-! ### Complex pole isolation on `Metric.ball 0 4` -/

private noncomputable def rhoHalfPi : ℂ := ((Real.pi / 2 : ℝ) : ℂ)

private noncomputable def cosQuo1 (z : ℂ) : ℂ :=
  Complex.simpleZeroQuotient Complex.cos rhoHalfPi z

private noncomputable def cosQuo2 (z : ℂ) : ℂ :=
  Complex.simpleZeroQuotient cosQuo1 (-rhoHalfPi) z

private noncomputable def numQuo1 (z : ℂ) : ℂ :=
  Complex.simpleZeroQuotient (fun w ↦ 1 + Complex.sin w) (-rhoHalfPi) z

private noncomputable def secAddTanPoleFactor (z : ℂ) : ℂ :=
  numQuo1 z / cosQuo2 z

private noncomputable def secAddTanRemainder (z : ℂ) : ℂ :=
  Complex.simpleZeroQuotient (fun w ↦ secAddTanPoleFactor w - secAddTanPoleFactor rhoHalfPi)
    rhoHalfPi z

private lemma one_lt_pi_div_two : (1 : ℝ) < Real.pi / 2 := by
  linarith [Real.pi_gt_d4]

private lemma pi_div_two_lt_three : Real.pi / 2 < 3 := by
  linarith [Real.pi_lt_d4]

private lemma four_lt_three_mul_pi_div_two : (4 : ℝ) < 3 * (Real.pi / 2) := by
  linarith [Real.pi_gt_d4]

private lemma rhoHalfPi_ne_zero : rhoHalfPi ≠ 0 := by
  have h : (0 : ℝ) < Real.pi / 2 := Real.pi_div_two_pos
  exact Complex.ofReal_ne_zero.mpr h.ne'

private lemma rhoHalfPi_mem_ball_four : rhoHalfPi ∈ Metric.ball (0 : ℂ) 4 := by
  rw [Metric.mem_ball, dist_zero_right, rhoHalfPi, Complex.norm_real, Real.norm_of_nonneg
    Real.pi_div_two_pos.le]
  exact pi_div_two_lt_three.trans (by norm_num)

private lemma neg_rhoHalfPi_mem_ball_four : -rhoHalfPi ∈ Metric.ball (0 : ℂ) 4 := by
  simpa using rhoHalfPi_mem_ball_four

private lemma cos_rhoHalfPi : Complex.cos rhoHalfPi = 0 := by
  rw [rhoHalfPi, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.cos_pi_div_two]

private lemma cos_neg_rhoHalfPi : Complex.cos (-rhoHalfPi) = 0 := by
  rw [Complex.cos_neg, cos_rhoHalfPi]

private lemma sin_rhoHalfPi : Complex.sin rhoHalfPi = 1 := by
  rw [rhoHalfPi, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.sin_pi_div_two]

private lemma one_add_sin_neg_rhoHalfPi : 1 + Complex.sin (-rhoHalfPi) = 0 := by
  rw [Complex.sin_neg, sin_rhoHalfPi]; ring

private lemma differentiableOn_cosQuo1 :
    DifferentiableOn ℂ cosQuo1 (Metric.ball 0 4) :=
  Complex.differentiableOn_simpleZeroQuotient Complex.differentiable_cos.differentiableOn
    rhoHalfPi_mem_ball_four rhoHalfPi_ne_zero cos_rhoHalfPi

private lemma cosQuo1_factor (z : ℂ) :
    (1 - z / rhoHalfPi) * cosQuo1 z = Complex.cos z :=
  Complex.one_sub_div_mul_simpleZeroQuotient rhoHalfPi_ne_zero cos_rhoHalfPi

private lemma cosQuo1_neg_rhoHalfPi : cosQuo1 (-rhoHalfPi) = 0 := by
  have h := cosQuo1_factor (-rhoHalfPi)
  rw [cos_neg_rhoHalfPi, neg_div, div_self rhoHalfPi_ne_zero, sub_neg_eq_add] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

private lemma differentiableOn_cosQuo2 :
    DifferentiableOn ℂ cosQuo2 (Metric.ball 0 4) :=
  Complex.differentiableOn_simpleZeroQuotient differentiableOn_cosQuo1
    neg_rhoHalfPi_mem_ball_four (neg_ne_zero.mpr rhoHalfPi_ne_zero) cosQuo1_neg_rhoHalfPi

private lemma cosQuo2_factor (z : ℂ) :
    (1 - z / (-rhoHalfPi)) * cosQuo2 z = cosQuo1 z :=
  Complex.one_sub_div_mul_simpleZeroQuotient (neg_ne_zero.mpr rhoHalfPi_ne_zero)
    cosQuo1_neg_rhoHalfPi

private lemma cosQuo1_rhoHalfPi : cosQuo1 rhoHalfPi = rhoHalfPi := by
  rw [cosQuo1, Complex.simpleZeroQuotient_self, Complex.deriv_cos, sin_rhoHalfPi]
  ring

private lemma cosQuo2_rhoHalfPi : cosQuo2 rhoHalfPi = rhoHalfPi / 2 := by
  have hne : rhoHalfPi ≠ -rhoHalfPi := by
    intro h
    have h2 : (2 : ℂ) * rhoHalfPi = 0 := by linear_combination h
    exact (mul_ne_zero (by norm_num) rhoHalfPi_ne_zero) h2
  rw [cosQuo2, Complex.simpleZeroQuotient_of_ne hne, cosQuo1_rhoHalfPi, div_neg,
    div_self rhoHalfPi_ne_zero, sub_neg_eq_add]
  norm_num

private lemma deriv_cosQuo1_neg_rhoHalfPi : deriv cosQuo1 (-rhoHalfPi) = 1 / 2 := by
  have hdiff_cosQuo1 : DifferentiableAt ℂ cosQuo1 (-rhoHalfPi) :=
    differentiableOn_cosQuo1.differentiableAt (Metric.isOpen_ball.mem_nhds
      neg_rhoHalfPi_mem_ball_four)
  have hlin : HasDerivAt (fun w : ℂ ↦ 1 - w / rhoHalfPi) (-rhoHalfPi⁻¹) (-rhoHalfPi) := by
    simpa [div_eq_mul_inv, sub_eq_add_neg] using
      ((hasDerivAt_id (-rhoHalfPi)).div_const rhoHalfPi).const_sub (1 : ℂ)
  have hprod := hlin.mul hdiff_cosQuo1.hasDerivAt
  change HasDerivAt (fun w : ℂ ↦ (1 - w / rhoHalfPi) * cosQuo1 w) _ (-rhoHalfPi) at hprod
  have hcos : HasDerivAt Complex.cos (-Complex.sin (-rhoHalfPi)) (-rhoHalfPi) :=
    Complex.hasDerivAt_cos (-rhoHalfPi)
  have heq : (fun w ↦ (1 - w / rhoHalfPi) * cosQuo1 w) = Complex.cos := by
    ext w; exact cosQuo1_factor w
  rw [heq] at hprod
  have hd := hprod.unique hcos
  rw [cosQuo1_neg_rhoHalfPi, mul_zero, zero_add, neg_div, div_self rhoHalfPi_ne_zero,
    sub_neg_eq_add, Complex.sin_neg, sin_rhoHalfPi, neg_neg] at hd
  linear_combination (1 / 2 : ℂ) * hd

private lemma cosQuo2_ne_zero {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 4) : cosQuo2 z ≠ 0 := by
  by_cases h1 : z = rhoHalfPi
  · subst h1; rw [cosQuo2_rhoHalfPi]; exact div_ne_zero rhoHalfPi_ne_zero (by norm_num)
  · by_cases h2 : z = -rhoHalfPi
    · subst h2
      rw [cosQuo2, Complex.simpleZeroQuotient_self, deriv_cosQuo1_neg_rhoHalfPi]
      exact mul_ne_zero (by simp [rhoHalfPi_ne_zero]) (by norm_num)
    · intro h0
      have hcos0 : Complex.cos z = 0 := by
        rw [← cosQuo1_factor z, ← cosQuo2_factor z, h0, mul_zero, mul_zero]
      obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos0
      have hk_norm : ‖z‖ = |2 * (k : ℝ) + 1| * (Real.pi / 2) := by
        have hk_cast : z = (((2 * (k : ℝ) + 1) * (Real.pi / 2) : ℝ) : ℂ) := by
          rw [hk]; push_cast; ring
        rw [hk_cast, Complex.norm_real, Real.norm_eq_abs, abs_mul,
          abs_of_pos Real.pi_div_two_pos]
      rw [Metric.mem_ball, dist_zero_right, hk_norm] at hz
      have h3 : |2 * (k : ℝ) + 1| < 3 := by
        nlinarith [four_lt_three_mul_pi_div_two]
      have hk_int : |2 * k + 1| < 3 := by
        exact_mod_cast h3
      have hk_lt := abs_lt.mp hk_int
      have hk_cases : k = 0 ∨ k = -1 := by omega
      rcases hk_cases with rfl | rfl
      · apply h1; rw [hk, rhoHalfPi]; push_cast; ring
      · apply h2; rw [hk, rhoHalfPi]; push_cast; ring

private lemma differentiableOn_numQuo1 :
    DifferentiableOn ℂ numQuo1 (Metric.ball 0 4) :=
  Complex.differentiableOn_simpleZeroQuotient
    (differentiable_const (1 : ℂ) |>.add Complex.differentiable_sin).differentiableOn
    neg_rhoHalfPi_mem_ball_four (neg_ne_zero.mpr rhoHalfPi_ne_zero) one_add_sin_neg_rhoHalfPi

private lemma numQuo1_factor (z : ℂ) :
    (1 - z / (-rhoHalfPi)) * numQuo1 z = 1 + Complex.sin z :=
  Complex.one_sub_div_mul_simpleZeroQuotient (neg_ne_zero.mpr rhoHalfPi_ne_zero)
    one_add_sin_neg_rhoHalfPi

private lemma numQuo1_rhoHalfPi : numQuo1 rhoHalfPi = 1 := by
  have h := numQuo1_factor rhoHalfPi
  rw [sin_rhoHalfPi, div_neg, div_self rhoHalfPi_ne_zero, sub_neg_eq_add] at h
  linear_combination (1 / 2 : ℂ) * h

private lemma differentiableOn_secAddTanPoleFactor :
    DifferentiableOn ℂ secAddTanPoleFactor (Metric.ball 0 4) :=
  differentiableOn_numQuo1.div differentiableOn_cosQuo2 fun _ hz ↦ cosQuo2_ne_zero hz

private lemma secAddTanPoleFactor_rhoHalfPi :
    secAddTanPoleFactor rhoHalfPi = ((4 / Real.pi : ℝ) : ℂ) := by
  rw [secAddTanPoleFactor, numQuo1_rhoHalfPi, cosQuo2_rhoHalfPi, rhoHalfPi]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp
  norm_num

private lemma differentiableOn_secAddTanRemainder :
    DifferentiableOn ℂ secAddTanRemainder (Metric.ball 0 4) :=
  Complex.differentiableOn_simpleZeroQuotient
    (differentiableOn_secAddTanPoleFactor.sub (differentiableOn_const _))
    rhoHalfPi_mem_ball_four rhoHalfPi_ne_zero (sub_self _)

private lemma secAddTan_decomposition_real {x : ℝ} (hx : |x| < Real.pi / 2) :
    Real.tan x + (Real.cos x)⁻¹ =
      (4 / Real.pi) / (1 - x / (Real.pi / 2)) + (secAddTanRemainder (x : ℂ)).re := by
  have hx_lt_pi2 : |x| < Real.pi / 2 := hx
  have hcos_pos : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo (abs_lt.mp hx_lt_pi2)
  have hcos_ne : (Real.cos x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcos_pos.ne'
  have hx_ne_rho : (x : ℂ) ≠ rhoHalfPi := by
    intro heq
    have hx_eq : x = Real.pi / 2 := Complex.ofReal_injective (by simpa [rhoHalfPi] using heq)
    rw [hx_eq, abs_of_pos Real.pi_div_two_pos] at hx_lt_pi2
    exact lt_irrefl _ hx_lt_pi2
  have hx_ne_neg_rho : (x : ℂ) ≠ -rhoHalfPi := by
    intro heq
    have hx_eq : x = -(Real.pi / 2) :=
      Complex.ofReal_injective (by simpa [rhoHalfPi] using heq)
    rw [hx_eq, abs_neg, abs_of_pos Real.pi_div_two_pos] at hx_lt_pi2
    exact lt_irrefl _ hx_lt_pi2
  have hx_ball : (x : ℂ) ∈ Metric.ball (0 : ℂ) 4 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hx_lt_pi2.trans (pi_div_two_lt_three.trans (by norm_num))
  have ha : 1 - (x : ℂ) / rhoHalfPi ≠ 0 := fun h0 ↦
    hx_ne_rho ((div_eq_one_iff_eq rhoHalfPi_ne_zero).mp (sub_eq_zero.mp h0).symm)
  have hb : 1 - (x : ℂ) / (-rhoHalfPi) ≠ 0 := fun h0 ↦
    hx_ne_neg_rho ((div_eq_one_iff_eq (neg_ne_zero.mpr rhoHalfPi_ne_zero)).mp
      (sub_eq_zero.mp h0).symm)
  have hQ₂_ne : cosQuo2 (x : ℂ) ≠ 0 := cosQuo2_ne_zero hx_ball
  have hG : secAddTanPoleFactor (x : ℂ) / (1 - (x : ℂ) / rhoHalfPi) =
      (1 + Complex.sin (x : ℂ)) / Complex.cos (x : ℂ) := by
    rw [secAddTanPoleFactor]
    have hnum := numQuo1_factor (x : ℂ)
    have hden : (1 - (x : ℂ) / rhoHalfPi) * ((1 - (x : ℂ) / (-rhoHalfPi)) * cosQuo2 (x : ℂ)) =
        Complex.cos (x : ℂ) := by
      rw [cosQuo2_factor, cosQuo1_factor]
    have hb' : 1 - -((x : ℂ) / rhoHalfPi) ≠ 0 := by simpa [div_neg] using hb
    rw [← hnum, ← hden, div_neg]
    field_simp [ha, hb', hQ₂_ne]
  have hH : secAddTanRemainder (x : ℂ) =
      (secAddTanPoleFactor (x : ℂ) - secAddTanPoleFactor rhoHalfPi) / (1 - (x : ℂ) / rhoHalfPi) :=
    Complex.simpleZeroQuotient_of_ne hx_ne_rho
  have hC : ((Real.tan x + (Real.cos x)⁻¹ : ℝ) : ℂ) =
      ((4 / Real.pi : ℝ) : ℂ) / (1 - (x : ℂ) / rhoHalfPi) + secAddTanRemainder (x : ℂ) := by
    have htrig : ((Real.tan x + (Real.cos x)⁻¹ : ℝ) : ℂ) =
        (1 + Complex.sin (x : ℂ)) / Complex.cos (x : ℂ) := by
      rw [Real.tan_eq_sin_div_cos]
      push_cast
      field_simp [hcos_ne]
      ring
    rw [htrig, ← hG, hH, secAddTanPoleFactor_rhoHalfPi]
    field_simp [ha]
    ring
  have hre := congrArg Complex.re hC
  rw [Complex.ofReal_re, Complex.add_re] at hre
  have hdiv : (((4 / Real.pi : ℝ) : ℂ) / (1 - (x : ℂ) / rhoHalfPi)).re =
      (4 / Real.pi) / (1 - x / (Real.pi / 2)) := by
    have hcast : ((4 / Real.pi : ℝ) : ℂ) / (1 - (x : ℂ) / rhoHalfPi) =
        (((4 / Real.pi) / (1 - x / (Real.pi / 2)) : ℝ) : ℂ) := by
      rw [rhoHalfPi]
      push_cast
      rfl
    rw [hcast, Complex.ofReal_re]
  rwa [hdiv] at hre

/-! ### Taylor coefficient matching and `OnOpenDisc 3` remainder bound -/

private noncomputable def secAddTanRemCoeff (n : ℕ) : ℝ :=
  (iteratedDeriv n secAddTanRemainder 0 / (n ! : ℂ)).re

private lemma norm_secAddTanRemCoeff_bound :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, |secAddTanRemCoeff n| ≤ M * (3 : ℝ)⁻¹ ^ n := by
  have hsph_compact : IsCompact (Metric.sphere (0 : ℂ) 3) := isCompact_sphere 0 3
  have hsph_sub : Metric.sphere (0 : ℂ) 3 ⊆ Metric.ball (0 : ℂ) 4 := fun z hz ↦ by
    rw [Metric.mem_sphere, dist_zero_right] at hz
    rw [Metric.mem_ball, dist_zero_right, hz]
    norm_num
  obtain ⟨M₀, hM₀⟩ := hsph_compact.exists_bound_of_continuousOn
    (differentiableOn_secAddTanRemainder.continuousOn.mono hsph_sub)
  refine ⟨max M₀ 0, le_max_right M₀ 0, fun n ↦ ?_⟩
  have hcauchy : ‖iteratedDeriv n secAddTanRemainder 0‖ ≤ (n ! : ℝ) * max M₀ 0 / (3 : ℝ) ^ n := by
    refine Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n (by norm_num)
      ⟨differentiableOn_secAddTanRemainder.mono (Metric.ball_subset_ball (by norm_num)),
        differentiableOn_secAddTanRemainder.continuousOn.mono
          (Metric.closure_ball_subset_closedBall.trans
            (Metric.closedBall_subset_ball (by norm_num)))⟩
      fun z hz ↦ (hM₀ z hz).trans (le_max_left M₀ 0)
  have hnorm_le :
      ‖iteratedDeriv n secAddTanRemainder 0 / (n ! : ℂ)‖ ≤ max M₀ 0 * (3 : ℝ)⁻¹ ^ n := by
    rw [norm_div, Complex.norm_natCast, div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos)]
    calc ‖iteratedDeriv n secAddTanRemainder 0‖
        ≤ (n ! : ℝ) * max M₀ 0 / (3 : ℝ) ^ n := hcauchy
      _ = max M₀ 0 * (3 : ℝ)⁻¹ ^ n * (n ! : ℝ) := by rw [inv_pow]; ring
  exact (Complex.abs_re_le_norm _).trans hnorm_le

private lemma hasFPowerSeriesOnBall_secAddTanRemainder_re :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ (secAddTanRemainder (x : ℂ)).re)
      (.ofScalars ℝ secAddTanRemCoeff) 0 1 := by
  obtain ⟨M, hM, hbound⟩ := norm_secAddTanRemCoeff_bound
  have hrad_ge : (1 : ℝ≥0∞) ≤ (FormalMultilinearSeries.ofScalars ℝ secAddTanRemCoeff).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ M fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    simp only [Real.norm_eq_abs, NNReal.coe_one, one_pow, mul_one]
    calc |secAddTanRemCoeff n| ≤ M * (3 : ℝ)⁻¹ ^ n := hbound n
      _ ≤ M * 1 := mul_le_mul_of_nonneg_left
          (pow_le_one₀ (by norm_num) (by norm_num)) hM
      _ = M := mul_one M
  refine ⟨hrad_ge, zero_lt_one, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one, Real.norm_eq_abs] at hy
  have hy_ball : (y : ℂ) ∈ Metric.ball (0 : ℂ) 4 := by
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hy.trans (by norm_num)
  have hC := Complex.hasSum_taylorSeries_on_ball differentiableOn_secAddTanRemainder hy_ball
  have hre := Complex.reCLM.hasSum hC
  rw [zero_add]
  refine hre.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq]
  simp only [Complex.reCLM_apply, sub_zero, smul_eq_mul, secAddTanRemCoeff]
  have hcast : ((n ! : ℂ)⁻¹ * ((y : ℂ) ^ n * iteratedDeriv n secAddTanRemainder 0)) =
      (iteratedDeriv n secAddTanRemainder 0 / (n ! : ℂ)) * ((y ^ n : ℝ) : ℂ) := by
    rw [div_eq_mul_inv]
    push_cast
    ring
  rw [hcast, Complex.re_mul_ofReal, mul_comm]

private lemma hasFPowerSeriesOnBall_poleTerm :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ (4 / Real.pi) / (1 - x / (Real.pi / 2)))
      (.ofScalars ℝ fun n ↦ (4 / Real.pi) * (2 / Real.pi) ^ n) 0 1 := by
  have hu_lt : 2 / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_d4])
  have h4pi : (0 : ℝ) ≤ 4 / Real.pi := by positivity
  have h2pi : (0 : ℝ) ≤ 2 / Real.pi := by positivity
  have hrad : (1 : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ (4 / Real.pi) * (2 / Real.pi) ^ n).radius := by
    refine FormalMultilinearSeries.le_radius_of_bound _ (4 / Real.pi) fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm]
    simp only [Real.norm_of_nonneg (mul_nonneg h4pi (pow_nonneg h2pi n)),
      NNReal.coe_one, one_pow, mul_one]
    exact (mul_le_mul_of_nonneg_left (pow_le_one₀ h2pi hu_lt.le) h4pi).trans_eq (mul_one _)
  refine ⟨hrad, zero_lt_one, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one, Real.norm_eq_abs] at hy
  have hnorm_lt : ‖(2 / Real.pi) * y‖ < 1 := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)]
    nlinarith [abs_nonneg y]
  have hgeom := (hasSum_geometric_of_norm_lt_one hnorm_lt).mul_left (4 / Real.pi)
  have hval : (4 / Real.pi) * (1 - (2 / Real.pi) * y)⁻¹ =
      (4 / Real.pi) / (1 - (0 + y) / (Real.pi / 2)) := by
    rw [zero_add, div_eq_mul_inv]
    congr 2
    ring
  rw [← hval]
  refine hgeom.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, mul_pow]
  ring

private lemma hasFPowerSeriesOnBall_eulerZigzag_egf :
    HasFPowerSeriesOnBall (fun x : ℝ ↦ Real.tan x + (Real.cos x)⁻¹)
      (.ofScalars ℝ fun n ↦ (Nat.eulerZigzag n : ℝ) / (n ! : ℝ)) 0 1 := by
  have hsum1 : Summable fun n : ℕ ↦ (Nat.eulerZigzag n : ℝ) * (1 : ℝ) ^ n / (n ! : ℝ) :=
    PaperLib.Real.summable_eulerZigzag_egf (by simpa using one_lt_pi_div_two)
  have hrad : (1 : ℝ≥0∞) ≤
      (FormalMultilinearSeries.ofScalars ℝ fun n ↦ (Nat.eulerZigzag n : ℝ) / (n ! : ℝ)).radius := by
    refine FormalMultilinearSeries.le_radius_of_summable
      (p := FormalMultilinearSeries.ofScalars ℝ fun n ↦ (Nat.eulerZigzag n : ℝ) / (n ! : ℝ))
      (r := 1) ?_
    refine hsum1.congr fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_norm ℝ _ n,
      Real.norm_of_nonneg (by positivity), NNReal.coe_one, mul_div_right_comm]
  refine ⟨hrad, zero_lt_one, fun {y} hy ↦ ?_⟩
  rw [Metric.mem_eball, edist_dist, dist_zero_right, ENNReal.ofReal_lt_one, Real.norm_eq_abs] at hy
  have h := PaperLib.Real.hasSum_eulerZigzag_egf (hy.trans one_lt_pi_div_two)
  rw [zero_add]
  refine h.congr_fun fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  ring

private lemma coeff_eulerZigzagSeries_real_eq (n : ℕ) :
    PowerSeries.coeff n (PaperLib.PowerSeries.eulerZigzagSeries ℝ) =
      (4 / Real.pi) * (2 / Real.pi) ^ n + secAddTanRemCoeff n := by
  have h1 := hasFPowerSeriesOnBall_eulerZigzag_egf
  have h2 := hasFPowerSeriesOnBall_poleTerm.add hasFPowerSeriesOnBall_secAddTanRemainder_re
  have heq : (fun x : ℝ ↦ Real.tan x + (Real.cos x)⁻¹) =ᶠ[𝓝 (0 : ℝ)]
      fun x : ℝ ↦ (4 / Real.pi) / (1 - x / (Real.pi / 2)) + (secAddTanRemainder (x : ℂ)).re := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) Real.pi_div_two_pos] with x hx
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hx
    exact secAddTan_decomposition_real hx
  have hseries := h1.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually
    h2.hasFPowerSeriesAt heq
  have hpt := congrArg (fun p : FormalMultilinearSeries ℝ ℝ ℝ ↦ p n fun _ ↦ (1 : ℝ)) hseries
  simp only [FormalMultilinearSeries.add_apply, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul] at hpt
  simpa [PaperLib.PowerSeries.coeff_eulerZigzagSeries] using hpt

namespace PowerSeries

/-- **Meromorphic singularity decomposition of `eulerZigzagSeries`**: there exists a real formal
power series `h : ℝ⟦X⟧` lying on the open disc of radius `3` (strictly exceeding the dominant pole
radius `π / 2`) such that for all `n : ℕ`,
`coeff n (PaperLib.PowerSeries.eulerZigzagSeries ℝ) = (4 / Real.pi) * (2 / Real.pi) ^ n +`
`coeff n h`. -/
theorem exists_onOpenDisc_three_eulerZigzagSeries_sub :
    ∃ h : ℝ⟦X⟧, h.OnOpenDisc 3 ∧
      ∀ n : ℕ, coeff n (PaperLib.PowerSeries.eulerZigzagSeries ℝ) =
        (4 / Real.pi) * (2 / Real.pi) ^ n + coeff n h := by
  let h : ℝ⟦X⟧ := mk secAddTanRemCoeff
  obtain ⟨M, _, hbound⟩ := norm_secAddTanRemCoeff_bound
  have hgauss : h.HasGaussNorm norm 3 := by
    refine ⟨M, ?_⟩
    rintro _ ⟨n, rfl⟩
    have hpow : (3 : ℝ) ^ n * (3 : ℝ)⁻¹ ^ n = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow]
    calc ‖coeff n h‖ * (3 : ℝ) ^ n
        = |secAddTanRemCoeff n| * (3 : ℝ) ^ n := by rw [coeff_mk, Real.norm_eq_abs]
      _ ≤ (M * (3 : ℝ)⁻¹ ^ n) * (3 : ℝ) ^ n := mul_le_mul_of_nonneg_right (hbound n) (by positivity)
      _ = M * ((3 : ℝ) ^ n * (3 : ℝ)⁻¹ ^ n) := by ring
      _ = M := by rw [hpow, mul_one]
  refine ⟨h, hgauss.onOpenDisc, fun n ↦ ?_⟩
  simpa [h, coeff_mk] using coeff_eulerZigzagSeries_real_eq n

/-- **Super-exponential remainder estimate**: for every real exponent `β : ℝ`,
`coeff n (PaperLib.PowerSeries.eulerZigzagSeries ℝ) - 2 * (2 / Real.pi) ^ (n + 1)`
`= o(n ^ β * (2 / Real.pi) ^ n)` as `n → ∞`. -/
theorem isLittleO_coeff_eulerZigzagSeries_sub (β : ℝ) :
    (fun n : ℕ ↦ coeff n (PaperLib.PowerSeries.eulerZigzagSeries ℝ) -
        2 * (2 / Real.pi) ^ (n + 1)) =o[atTop]
      fun n : ℕ ↦ (n : ℝ) ^ β * (2 / Real.pi) ^ n := by
  obtain ⟨h, hh, hcoeff⟩ := exists_onOpenDisc_three_eulerZigzagSeries_sub
  have hρ : Real.pi / 2 ≠ 0 := Real.pi_div_two_pos.ne'
  have hR : ‖Real.pi / 2‖ < 3 := by
    rw [Real.norm_of_nonneg Real.pi_div_two_pos.le]
    exact pi_div_two_lt_three
  have ho := isLittleO_coeff_rpow_mul_inv_pow hρ hh hR β
  refine ho.congr (fun n ↦ ?_) (fun n ↦ ?_)
  · rw [hcoeff n, show 2 * (2 / Real.pi) ^ (n + 1) = (4 / Real.pi) * (2 / Real.pi) ^ n by
      rw [pow_succ']; ring]
    ring
  · rw [← inv_pow, inv_div]

/-- **Coefficient asymptotics of `PaperLib.PowerSeries.eulerZigzagSeries`**: as `n → ∞`,
`coeff n (PaperLib.PowerSeries.eulerZigzagSeries ℝ) ~ 2 * (2 / Real.pi) ^ (n + 1)`. -/
theorem isEquivalent_coeff_eulerZigzagSeries :
    (fun n : ℕ ↦ coeff n (PaperLib.PowerSeries.eulerZigzagSeries ℝ)) ~[atTop]
      fun n : ℕ ↦ 2 * (2 / Real.pi) ^ (n + 1) := by
  have ho :
      (fun n : ℕ ↦ coeff n (PaperLib.PowerSeries.eulerZigzagSeries ℝ) -
        2 * (2 / Real.pi) ^ (n + 1)) =o[atTop]
      fun n : ℕ ↦ (2 / Real.pi) ^ n := by
    refine (isLittleO_coeff_eulerZigzagSeries_sub 0).congr_right fun n ↦ ?_
    simp [Real.rpow_zero]
  have ho' :
      (fun n : ℕ ↦ coeff n (PaperLib.PowerSeries.eulerZigzagSeries ℝ) -
        2 * (2 / Real.pi) ^ (n + 1)) =o[atTop]
      fun n : ℕ ↦ 2 * (2 / Real.pi) ^ (n + 1) := by
    refine ((isLittleO_const_smul_right (c := (4 / Real.pi : ℝ))
      (by positivity : (4 / Real.pi : ℝ) ≠ 0)).mpr ho).congr_right fun n ↦ ?_
    rw [smul_eq_mul, pow_succ']; ring
  exact ho'.isEquivalent

end PowerSeries

namespace Nat

/-- **Asymptotics of normalized Euler zigzag numbers**: as `n → ∞`,
`(eulerZigzag n : ℝ) / n! ~ 2 * (2 / Real.pi) ^ (n + 1)`. -/
theorem isEquivalent_eulerZigzag_div_factorial :
    (fun n : ℕ ↦ (eulerZigzag n : ℝ) / (n ! : ℝ)) ~[atTop]
      fun n : ℕ ↦ 2 * (2 / Real.pi) ^ (n + 1) :=
  PowerSeries.isEquivalent_coeff_eulerZigzagSeries.congr_left (Eventually.of_forall fun n ↦ by
    simp [PaperLib.PowerSeries.coeff_eulerZigzagSeries])

/-- **Asymptotics of Euler zigzag numbers**: as `n → ∞`,
`(eulerZigzag n : ℝ) ~ 2 * (2 / Real.pi) ^ (n + 1) * n!`. -/
theorem isEquivalent_eulerZigzag :
    (fun n : ℕ ↦ (eulerZigzag n : ℝ)) ~[atTop]
      fun n : ℕ ↦ 2 * (2 / Real.pi) ^ (n + 1) * (n ! : ℝ) := by
  refine (isEquivalent_eulerZigzag_div_factorial.mul
    (IsEquivalent.refl (u := fun n : ℕ ↦ (n ! : ℝ)))).congr_left ?_
  filter_upwards with n
  simp only [Pi.mul_apply]
  exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr n.factorial_ne_zero)

/-- **Consecutive Euler zigzag ratio limit**:
`Tendsto (fun n ↦ E_n / (n * E_{n - 1})) atTop (𝓝 (2 / Real.pi))`. -/
theorem tendsto_eulerZigzag_div_mul_pred :
    Tendsto (fun n : ℕ ↦ (eulerZigzag n : ℝ) / ((n : ℝ) * (eulerZigzag (n - 1) : ℝ)))
      atTop (𝓝 (2 / Real.pi)) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((eulerZigzag n : ℝ) / (n ! : ℝ)) /
      (2 * (2 / Real.pi) ^ (n + 1))) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (Eventually.of_forall fun n ↦ by positivity)).mp
      isEquivalent_eulerZigzag_div_factorial
  have h0 : Tendsto (fun n : ℕ ↦ ((eulerZigzag (n - 1) : ℝ) / ((n - 1 : ℕ) ! : ℝ)) /
      (2 * (2 / Real.pi) ^ n)) atTop (𝓝 1) := by
    have hcomp := h1.comp (tendsto_sub_atTop_nat 1)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp_apply, Nat.sub_add_cancel hn]
  have hdiv := h1.div h0 one_ne_zero
  rw [div_one] at hdiv
  have hmul : Tendsto (fun n : ℕ ↦ (2 / Real.pi) *
      (((eulerZigzag n : ℝ) / (n ! : ℝ) / (2 * (2 / Real.pi) ^ (n + 1))) /
        ((eulerZigzag (n - 1) : ℝ) / ((n - 1 : ℕ) ! : ℝ) / (2 * (2 / Real.pi) ^ n))))
      atTop (𝓝 (2 / Real.pi)) := by
    simpa only [Pi.div_apply, mul_one] using tendsto_const_nhds.mul hdiv
  refine hmul.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hfac : (n ! : ℝ) = (n : ℝ) * ((n - 1 : ℕ) ! : ℝ) := by
    conv_lhs =>
      rw [← Nat.sub_add_cancel hn, Nat.factorial_succ, Nat.cast_mul, Nat.sub_add_cancel hn]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfac_pred_ne : ((n - 1 : ℕ) ! : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hE_ne : (eulerZigzag (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (PaperLib.Nat.eulerZigzag_pos (n - 1)).ne'
  have hpi_ne : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hpow : (2 / Real.pi) ^ (n + 1) = (2 / Real.pi) * (2 / Real.pi) ^ n := by
    rw [pow_succ, mul_comm]
  have hpow_ne : (2 / Real.pi) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  rw [hfac, hpow]
  field_simp

/-- **Reciprocal consecutive Euler zigzag ratio limit**:
`Tendsto (fun n ↦ (n * E_{n - 1}) / E_n) atTop (𝓝 (Real.pi / 2))`. -/
theorem tendsto_mul_eulerZigzag_pred_div :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) * (eulerZigzag (n - 1) : ℝ)) / (eulerZigzag n : ℝ))
      atTop (𝓝 (Real.pi / 2)) := by
  refine ((tendsto_eulerZigzag_div_mul_pred.inv₀ (by positivity)).congr' ?_).trans_eq (by
    rw [inv_div])
  filter_upwards with n
  rw [inv_div]

/-- **Two-step Euler zigzag ratio limit**:
`Tendsto (fun n ↦ (n * (n - 1) * E_{n - 2}) / E_n) atTop (𝓝 ((Real.pi / 2) ^ 2))`. -/
theorem tendsto_mul_eulerZigzag_sub_two_div :
    Tendsto
      (fun n : ℕ ↦ ((n : ℝ) * ((n - 1 : ℕ) : ℝ) * (eulerZigzag (n - 2) : ℝ)) /
        (eulerZigzag n : ℝ))
      atTop (𝓝 ((Real.pi / 2) ^ 2)) := by
  have hshift : Tendsto
      (fun n : ℕ ↦ (((n - 1 : ℕ) : ℝ) * (eulerZigzag (n - 2) : ℝ)) /
        (eulerZigzag (n - 1) : ℝ))
      atTop (𝓝 (Real.pi / 2)) := by
    have hcomp := tendsto_mul_eulerZigzag_pred_div.comp (tendsto_sub_atTop_nat 1)
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    simp only [Function.comp_apply, show n - 1 - 1 = n - 2 by omega]
  refine ((tendsto_mul_eulerZigzag_pred_div.mul hshift).congr' ?_).trans_eq (by rw [sq])
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hE_ne : (eulerZigzag (n - 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (PaperLib.Nat.eulerZigzag_pos (n - 1)).ne'
  have hEn_ne : (eulerZigzag n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (PaperLib.Nat.eulerZigzag_pos n).ne'
  field_simp

/-! ### Sharpness and non-vacuity witnesses -/

/-- Sharpness witness showing the asymptotic formula is not an exact finite-`n` equality:
at `n = 0`, `E_0 / 0! = 1` whereas the leading asymptotic term `2 * (2 / Real.pi) ^ 1 = 4 / Real.pi`
is strictly greater than `1`. -/
theorem eulerZigzag_div_factorial_zero_ne :
    (eulerZigzag 0 : ℝ) / (0 ! : ℝ) ≠ 2 * (2 / Real.pi) ^ (0 + 1) := by
  simp only [eulerZigzag_zero, Nat.cast_one, Nat.factorial_zero, div_one, zero_add, pow_one]
  have hlt : Real.pi < 4 := Real.pi_lt_d4.trans (by norm_num)
  have hgt : 1 < 2 * (2 / Real.pi) := by
    rw [show (2 : ℝ) * (2 / Real.pi) = 4 / Real.pi by ring, lt_div_iff₀ Real.pi_pos]
    simpa using hlt
  exact hgt.ne

-- Non-vacuity witness for the Euler zigzag ratio at `n = 3`:
-- `1 ≤ 3` and `E_3 / (3 * E_2) = 2 / 3 < 1`.
example :
    ∃ n : ℕ, 1 ≤ n ∧
      (eulerZigzag n : ℝ) / ((n : ℝ) * (eulerZigzag (n - 1) : ℝ)) < 1 :=
  ⟨3, by omega, by norm_num [eulerZigzag_three, eulerZigzag_two]⟩

end Nat
