module

public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.PrawitzGaussianSmoothing
import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.SharpCharFun

/-!
# Shevtsova's Berry–Esseen Constant in the Cantelli and Asymptotic Small-$\tau$ Regimes

This module proves Shevtsova's sharp Berry–Esseen constant $C_0 = 0.4748$ under standard Lean
axioms in the two complementary analytic boundary regimes:

1. **Large-Lyapunov (Cantelli) regime** ($\varepsilon \ge 1.14$):
   `abs_cdf_sub_cdf_gaussianReal_le_shevtsova_of_eps_ge`, deduced directly from the standardized
   Cantelli Kolmogorov bound (`541 / 1000`).
2. **Asymptotic small-$\tau$ regime** ($\tau = (\beta_3 + 1)/\sqrt{n} \le 0.30$):
   `abs_cdf_sub_cdf_gaussianReal_le_shevtsova_of_tau_le`, proved by applying the split Gaussian
   Prawitz smoothing inequality at $T = 2\pi / \tau$ and $u_0 = 0.35$, combining closed-form
   Gaussian moment integrals, sharp third-moment characteristic-function modulus bounds
   (`c_* = 0.09917` and cosine-envelope bounds on $[4, 2\pi]$), and a two-branch comparison
   between the fifth-power and Rademacher single-step estimates according to $\lambda = 1/\beta_3$.

## Main results

* `abs_cdf_sub_cdf_gaussianReal_le_shevtsova_of_eps_ge`: Berry–Esseen bound with constant
  `4748 / 10000` whenever `114 / 100 ≤ ε`.
* `abs_cdf_sub_cdf_gaussianReal_le_shevtsova_of_tau_le`: Berry–Esseen bound with constant
  `4748 / 10000` for `n`-fold standardized convolutions whenever `(β₃ + 1) / √n ≤ 3 / 10`.

## References

* V. Yu. Korolev and I. G. Shevtsova, *On the upper bound for the absolute constant in the
  Berry–Esseen inequality*, Theory Probab. Appl. 54(4) (2010), 638–658.
* V. Yu. Korolev and I. G. Shevtsova, *A new moment-type estimate of the closeness of
  characteristic functions and its application to the Berry–Esseen inequality*,
  Theory Probab. Appl. 56(4) (2012), 682–711.
* I. G. Shevtsova, *On the absolute constants in the Berry–Esseen-type inequalities*,
  Dokl. Math. 89(3) (2014), 378–381.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology
open PaperLib.Probability.CentralLimitTheorem.BerryEsseen.CharFunThirdMoment

namespace PaperLib.Probability.CentralLimitTheorem.BerryEsseen

/-! ### Part I: Large-Lyapunov (Cantelli) Regime -/

/-- **Shevtsova's Berry–Esseen bound in the large-Lyapunov (Cantelli) regime**: for any
zero-mean, unit-variance Borel probability measure `ν` on `ℝ` and any `ε ≥ 114 / 100`,
`|cdf ν x - cdf (gaussianReal 0 1) x| ≤ (4748 / 10000) * ε`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_shevtsova_of_eps_ge
    {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν_sq : Integrable (fun y : ℝ ↦ y ^ 2) ν)
    (hν_mean : ∫ y : ℝ, y ∂ν = 0) (hν_var : ∫ y : ℝ, y ^ 2 ∂ν = 1)
    {ε : ℝ} (hε : 114 / 100 ≤ ε) (x : ℝ) :
    |cdf ν x - cdf (gaussianReal 0 1) x| ≤ (4748 / 10000 : ℝ) * ε :=
  (abs_cdf_sub_cdf_gaussianReal_le_of_mean_zero_var_one hν_sq hν_mean hν_var x).trans
    (by linarith)

/-! ### Part II: Elementary Numerical and Exponential Tail Bounds -/

private lemma pi_gt_d4_rat : (31415 / 10000 : ℝ) < Real.pi := by
  simpa [show (3.1415 : ℝ) = 31415 / 10000 by norm_num] using Real.pi_gt_d4

private lemma pi_lt_d4_rat : Real.pi < (31416 / 10000 : ℝ) := by
  simpa [show (3.1416 : ℝ) = 31416 / 10000 by norm_num] using Real.pi_lt_d4

private lemma sqrt_pi_lt_rat : Real.sqrt Real.pi < 1773 / 1000 :=
  (Real.sqrt_lt' (by norm_num)).mpr (by linarith [pi_lt_d4_rat])

private lemma inv_pi_lt_rat : (1 : ℝ) / Real.pi < 31832 / 100000 := by
  rw [div_lt_iff₀ Real.pi_pos]; linarith [pi_gt_d4_rat]

private lemma inv_sqrt_eight_pi_le : (1 : ℝ) / Real.sqrt (8 * Real.pi) ≤ 1995 / 10000 := by
  rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]
  have h1 : (10000 / 1995 : ℝ) ≤ Real.sqrt (8 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith [pi_gt_d4_rat])
  nlinarith

private lemma exp_neg_le_inv_taylor6 {x : ℝ} (hx : 0 ≤ x) :
    Real.exp (-x) ≤
      (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 + x ^ 6 / 720)⁻¹ := by
  rw [Real.exp_neg]
  refine inv_anti₀ (by positivity) ?_
  have h := Real.sum_le_exp_of_nonneg hx 7
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h; linarith

private lemma exp_neg_div_sq_div_le {c τ : ℝ} (hc : 0 < c) (hτ0 : 0 < τ) (hτ : τ ≤ 3 / 10) :
    Real.exp (-(c / τ ^ 2)) / τ ≤
      (3 / c) / (1 + 10 * c + (10 * c) ^ 2 / 2 + (10 * c) ^ 3 / 6 +
        (10 * c) ^ 4 / 24 + (10 * c) ^ 5 / 120 + (10 * c) ^ 6 / 720) := by
  have hsplit : Real.exp (-(c / τ ^ 2)) =
      Real.exp (-(c / (10 * τ ^ 2))) * Real.exp (-(9 * c / (10 * τ ^ 2))) := by
    rw [← Real.exp_add]; congr 1; ring
  have h1 : Real.exp (-(c / (10 * τ ^ 2))) / τ ≤ 3 / c := by
    have ha : c / (10 * τ ^ 2) ≤ Real.exp (c / (10 * τ ^ 2)) := by
      linarith [Real.add_one_le_exp (c / (10 * τ ^ 2))]
    have hinv : Real.exp (-(c / (10 * τ ^ 2))) ≤ 10 * τ ^ 2 / c := by
      rw [Real.exp_neg]
      exact (inv_anti₀ (by positivity) ha).trans_eq (by field_simp [hc.ne', hτ0.ne'])
    calc Real.exp (-(c / (10 * τ ^ 2))) / τ
        ≤ (10 * τ ^ 2 / c) / τ := div_le_div_of_nonneg_right hinv hτ0.le
      _ = 10 * τ / c := by field_simp [hc.ne', hτ0.ne']
      _ ≤ 3 / c := div_le_div_of_nonneg_right (by linarith) hc.le
  have h2 : Real.exp (-(9 * c / (10 * τ ^ 2))) ≤
      (1 + 10 * c + (10 * c) ^ 2 / 2 + (10 * c) ^ 3 / 6 +
        (10 * c) ^ 4 / 24 + (10 * c) ^ 5 / 120 + (10 * c) ^ 6 / 720)⁻¹ := by
    have hge : 10 * c ≤ 9 * c / (10 * τ ^ 2) := by
      rw [le_div_iff₀ (by positivity)]
      have hτ_sq : τ ^ 2 ≤ (3 / 10 : ℝ) ^ 2 := pow_le_pow_left₀ hτ0.le hτ 2
      nlinarith
    exact (Real.exp_le_exp.mpr (neg_le_neg hge)).trans (exp_neg_le_inv_taylor6 (by positivity))
  rw [hsplit, mul_div_right_comm, div_eq_mul_inv]
  exact mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)

/-! ### Part III: Closed-Form Gaussian Moment Integrals -/

private lemma tendsto_pow_mul_exp_neg_mul_sq_atTop {A : ℝ} (hA : 0 < A) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ t ^ k * Real.exp (-(A * t ^ 2))) atTop (𝓝 0) := by
  have hbase : Tendsto (fun t : ℝ ↦ (A * t ^ 2) ^ k * Real.exp (-(A * t ^ 2))) atTop (𝓝 0) :=
    (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).const_mul_atTop hA)
  refine squeeze_zero' ?_ ?_ (by simpa using hbase.const_mul ((A ^ k)⁻¹))
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    exact mul_nonneg (pow_nonneg (by linarith) k) (Real.exp_pos _).le
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hpow : t ^ k ≤ (t ^ 2) ^ k := pow_le_pow_left₀ (by linarith) (by nlinarith) k
    have heq : (A ^ k)⁻¹ * ((A * t ^ 2) ^ k * Real.exp (-(A * t ^ 2))) =
        (t ^ 2) ^ k * Real.exp (-(A * t ^ 2)) := by
      rw [mul_pow, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero k hA.ne'), one_mul]
    rw [heq]; exact mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le

private lemma integrableOn_pow_mul_exp_neg_mul_sq_Ioi {A : ℝ} (hA : 0 < A) (k : ℕ) (x : ℝ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-(A * t ^ 2))) (Set.Ioi x) := by
  set C : ℝ := 1 + ((k.factorial : ℝ) / (A / 2) ^ k)
  have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(A / 2 * t ^ 2))) (Set.Ioi x) :=
    IntegrableOn.congr_fun ((integrable_exp_neg_mul_sq (half_pos hA)).const_mul C).integrableOn
      (fun t _ ↦ by rw [show -(A / 2) * t ^ 2 = -(A / 2 * t ^ 2) by ring]) measurableSet_Ioi
  refine hdom.mono' (by fun_prop) ?_
  filter_upwards with t
  rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _),
    show Real.exp (-(A * t ^ 2)) =
      Real.exp (-(A / 2 * t ^ 2)) * Real.exp (-(A / 2 * t ^ 2)) by
      rw [← Real.exp_add]; congr 1; ring, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
  rcases le_or_gt |t| 1 with ht1 | ht1
  · have h1 : |t| ^ k * Real.exp (-(A / 2 * t ^ 2)) ≤ 1 * 1 :=
      mul_le_mul (pow_le_one₀ (abs_nonneg t) ht1)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])) (Real.exp_pos _).le zero_le_one
    have h2 : 0 ≤ (k.factorial : ℝ) / (A / 2) ^ k := by positivity
    linarith
  · have hpow : |t| ^ k ≤ (t ^ 2) ^ k :=
      pow_le_pow_left₀ (abs_nonneg t) (by nlinarith [sq_abs t]) k
    have hfac := (div_le_iff₀ (by positivity : (0 : ℝ) < k.factorial)).mp
      (Real.pow_div_factorial_le_exp (A / 2 * t ^ 2) (by positivity) k)
    have hmul : (A / 2) ^ k * (t ^ 2) ^ k * Real.exp (-(A / 2 * t ^ 2)) ≤ (k.factorial : ℝ) := by
      rw [← mul_pow, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]; linarith
    have h2 : (t ^ 2) ^ k * Real.exp (-(A / 2 * t ^ 2)) ≤ (k.factorial : ℝ) / (A / 2) ^ k :=
      (le_div_iff₀' (by positivity : (0 : ℝ) < (A / 2) ^ k)).mpr (by simpa [mul_assoc] using hmul)
    have h3 : |t| ^ k * Real.exp (-(A / 2 * t ^ 2)) ≤ (t ^ 2) ^ k * Real.exp (-(A / 2 * t ^ 2)) :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    linarith

private lemma setIntegral_pow_three_mul_exp_neg_Ioi {A x : ℝ} (hA : 0 < A) (hx : 0 ≤ x) :
    ∫ t in Set.Ioi x, t ^ 3 * Real.exp (-(A * t ^ 2)) =
      (A * x ^ 2 + 1) * Real.exp (-(A * x ^ 2)) / (2 * A ^ 2) := by
  let G : ℝ → ℝ := fun t ↦ -((A * t ^ 2 + 1) * Real.exp (-(A * t ^ 2))) / (2 * A ^ 2)
  have hderiv : ∀ t ∈ Set.Ici x, HasDerivAt G (t ^ 3 * Real.exp (-(A * t ^ 2))) t := fun t _ ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ A * s ^ 2) (2 * A * t) t :=
      ((hasDerivAt_pow 2 t).const_mul A).congr_deriv (by ring)
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-(A * s ^ 2)))
        (-2 * A * t * Real.exp (-(A * t ^ 2))) t :=
      ((hq.neg).exp).congr_deriv (by dsimp; ring)
    exact (((hq.add_const (1 : ℝ)).mul he).neg.div_const (2 * A ^ 2)).congr_deriv
      (by field_simp [hA.ne']; ring)
  have htend : Tendsto G atTop (𝓝 0) := by
    have h := ((tendsto_pow_mul_exp_neg_mul_sq_atTop hA 2).const_mul A).add
      (tendsto_pow_mul_exp_neg_mul_sq_atTop hA 0)
    simpa [G, add_mul, mul_assoc] using (h.neg.div_const (2 * A ^ 2))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t ht ↦ mul_nonneg (pow_nonneg (hx.trans ht.le) 3) (Real.exp_pos _).le) htend]
  dsimp [G]; ring

private lemma setIntegral_pow_five_mul_exp_neg_Ioi {A x : ℝ} (hA : 0 < A) (hx : 0 ≤ x) :
    ∫ t in Set.Ioi x, t ^ 5 * Real.exp (-(A * t ^ 2)) =
      ((A * x ^ 2) ^ 2 + 2 * (A * x ^ 2) + 2) * Real.exp (-(A * x ^ 2)) / (2 * A ^ 3) := by
  let G : ℝ → ℝ := fun t ↦
    -(((A * t ^ 2) ^ 2 + 2 * (A * t ^ 2) + 2) * Real.exp (-(A * t ^ 2))) / (2 * A ^ 3)
  have hderiv : ∀ t ∈ Set.Ici x, HasDerivAt G (t ^ 5 * Real.exp (-(A * t ^ 2))) t := fun t _ ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ A * s ^ 2) (2 * A * t) t :=
      ((hasDerivAt_pow 2 t).const_mul A).congr_deriv (by ring)
    have hp : HasDerivAt (fun s : ℝ ↦ (A * s ^ 2) ^ 2 + 2 * (A * s ^ 2) + 2)
        (4 * A ^ 2 * t ^ 3 + 4 * A * t) t :=
      (((hq.pow 2).add (hq.const_mul 2)).add_const (2 : ℝ)).congr_deriv (by ring)
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-(A * s ^ 2)))
        (-2 * A * t * Real.exp (-(A * t ^ 2))) t :=
      ((hq.neg).exp).congr_deriv (by dsimp; ring)
    exact ((hp.mul he).neg.div_const (2 * A ^ 3)).congr_deriv (by field_simp [hA.ne']; ring)
  have htend : Tendsto G atTop (𝓝 0) := by
    have h := (((tendsto_pow_mul_exp_neg_mul_sq_atTop hA 4).const_mul (A ^ 2)).add
      ((tendsto_pow_mul_exp_neg_mul_sq_atTop hA 2).const_mul (2 * A))).add
      ((tendsto_pow_mul_exp_neg_mul_sq_atTop hA 0).const_mul (2 : ℝ))
    have hsum : Tendsto (fun t : ℝ ↦
        ((A * t ^ 2) ^ 2 + 2 * (A * t ^ 2) + 2) * Real.exp (-(A * t ^ 2))) atTop (𝓝 0) := by
      simpa [add_zero] using h.congr fun t ↦ by ring
    simpa [G] using (hsum.neg.div_const (2 * A ^ 3))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t ht ↦ mul_nonneg (pow_nonneg (hx.trans ht.le) 5) (Real.exp_pos _).le) htend]
  dsimp [G]; ring

private lemma setIntegral_pow_seven_mul_exp_neg_Ioi {A x : ℝ} (hA : 0 < A) (hx : 0 ≤ x) :
    ∫ t in Set.Ioi x, t ^ 7 * Real.exp (-(A * t ^ 2)) =
      ((A * x ^ 2) ^ 3 + 3 * (A * x ^ 2) ^ 2 + 6 * (A * x ^ 2) + 6) *
        Real.exp (-(A * x ^ 2)) / (2 * A ^ 4) := by
  let G : ℝ → ℝ := fun t ↦
    -(((A * t ^ 2) ^ 3 + 3 * (A * t ^ 2) ^ 2 + 6 * (A * t ^ 2) + 6) *
      Real.exp (-(A * t ^ 2))) / (2 * A ^ 4)
  have hderiv : ∀ t ∈ Set.Ici x, HasDerivAt G (t ^ 7 * Real.exp (-(A * t ^ 2))) t := fun t _ ↦ by
    have hq : HasDerivAt (fun s : ℝ ↦ A * s ^ 2) (2 * A * t) t :=
      ((hasDerivAt_pow 2 t).const_mul A).congr_deriv (by ring)
    have hp : HasDerivAt
        (fun s : ℝ ↦ (A * s ^ 2) ^ 3 + 3 * (A * s ^ 2) ^ 2 + 6 * (A * s ^ 2) + 6)
        (6 * A ^ 3 * t ^ 5 + 12 * A ^ 2 * t ^ 3 + 12 * A * t) t :=
      ((((hq.pow 3).add ((hq.pow 2).const_mul 3)).add (hq.const_mul 6)).add_const (6 : ℝ)
        ).congr_deriv (by ring)
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-(A * s ^ 2)))
        (-2 * A * t * Real.exp (-(A * t ^ 2))) t :=
      ((hq.neg).exp).congr_deriv (by dsimp; ring)
    exact ((hp.mul he).neg.div_const (2 * A ^ 4)).congr_deriv (by field_simp [hA.ne']; ring)
  have htend : Tendsto G atTop (𝓝 0) := by
    have h := ((((tendsto_pow_mul_exp_neg_mul_sq_atTop hA 6).const_mul (A ^ 3)).add
      ((tendsto_pow_mul_exp_neg_mul_sq_atTop hA 4).const_mul (3 * A ^ 2))).add
      ((tendsto_pow_mul_exp_neg_mul_sq_atTop hA 2).const_mul (6 * A))).add
      ((tendsto_pow_mul_exp_neg_mul_sq_atTop hA 0).const_mul (6 : ℝ))
    have hsum : Tendsto (fun t : ℝ ↦
        ((A * t ^ 2) ^ 3 + 3 * (A * t ^ 2) ^ 2 + 6 * (A * t ^ 2) + 6) *
          Real.exp (-(A * t ^ 2))) atTop (𝓝 0) := by
      simpa [add_zero] using h.congr fun t ↦ by ring
    simpa [G] using (hsum.neg.div_const (2 * A ^ 4))
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv
    (fun t ht ↦ mul_nonneg (pow_nonneg (hx.trans ht.le) 7) (Real.exp_pos _).le) htend]
  dsimp [G]; ring

private lemma setIntegral_exp_neg_mul_sq_Ioi_zero (A : ℝ) :
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(A * t ^ 2)) = Real.sqrt Real.pi / (2 * Real.sqrt A) := by
  have heq : (fun t : ℝ ↦ Real.exp (-(A * t ^ 2))) = fun t ↦ Real.exp (-A * t ^ 2) := by
    ext t; congr 1; ring
  rw [heq, integral_gaussian_Ioi A, Real.sqrt_div Real.pi_pos.le, div_div, mul_comm (Real.sqrt A)]

private lemma setIntegral_even_pow_step_Ioi_zero {A : ℝ} (hA : 0 < A) (m : ℕ) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * m + 2) * Real.exp (-(A * t ^ 2)) =
      ((2 * m + 1 : ℝ) / (2 * A)) *
        ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * m) * Real.exp (-(A * t ^ 2)) := by
  let H : ℝ → ℝ := fun t ↦ -(t ^ (2 * m + 1) * Real.exp (-(A * t ^ 2))) / (2 * A)
  let h' : ℝ → ℝ := fun t ↦
    t ^ (2 * m + 2) * Real.exp (-(A * t ^ 2)) -
      ((2 * m + 1 : ℝ) / (2 * A)) * (t ^ (2 * m) * Real.exp (-(A * t ^ 2)))
  have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivAt H (h' t) t := fun t _ ↦ by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ (2 * m + 1)) ((2 * m + 1 : ℝ) * t ^ (2 * m)) t := by
      simpa [Nat.cast_add, Nat.cast_mul] using hasDerivAt_pow (2 * m + 1) t
    have he : HasDerivAt (fun s : ℝ ↦ Real.exp (-(A * s ^ 2)))
        (-2 * A * t * Real.exp (-(A * t ^ 2))) t :=
      ((((hasDerivAt_pow 2 t).const_mul A).neg).exp).congr_deriv (by dsimp; ring)
    exact ((hp.mul he).neg.div_const (2 * A)).congr_deriv (by
      dsimp only [h']; field_simp [hA.ne']; ring)
  have hint_hi := integrableOn_pow_mul_exp_neg_mul_sq_Ioi hA (2 * m + 2) 0
  have hint_lo := integrableOn_pow_mul_exp_neg_mul_sq_Ioi hA (2 * m) 0
  have hzero : ∫ t in Set.Ioi (0 : ℝ), h' t = 0 := by
    rw [integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (hint_hi.sub (hint_lo.const_mul _))
      (by simpa [H] using (tendsto_pow_mul_exp_neg_mul_sq_atTop hA (2 * m + 1)).neg.div_const _)]
    simp [H, zero_pow (Nat.succ_ne_zero (2 * m))]
  have hsub : ∫ t in Set.Ioi (0 : ℝ), h' t =
      (∫ t in Set.Ioi (0 : ℝ), t ^ (2 * m + 2) * Real.exp (-(A * t ^ 2))) -
        ((2 * m + 1 : ℝ) / (2 * A)) *
          ∫ t in Set.Ioi (0 : ℝ), t ^ (2 * m) * Real.exp (-(A * t ^ 2)) := by
    dsimp only [h']; rw [integral_sub hint_hi (hint_lo.const_mul _), integral_const_mul]
  linarith

private lemma setIntegral_sq_mul_exp_neg_Ioi_zero {A : ℝ} (hA : 0 < A) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-(A * t ^ 2)) =
      Real.sqrt Real.pi / (4 * A * Real.sqrt A) := by
  have h := setIntegral_even_pow_step_Ioi_zero hA 0
  simp only [mul_zero, zero_add, pow_zero, one_mul, Nat.cast_zero] at h
  rw [h, setIntegral_exp_neg_mul_sq_Ioi_zero A]; ring

private lemma setIntegral_pow_four_mul_exp_neg_Ioi_zero {A : ℝ} (hA : 0 < A) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-(A * t ^ 2)) =
      3 * Real.sqrt Real.pi / (8 * A ^ 2 * Real.sqrt A) := by
  have h := setIntegral_even_pow_step_Ioi_zero hA 1
  simp only [mul_one, Nat.cast_one] at h; rw [h, setIntegral_sq_mul_exp_neg_Ioi_zero hA]; ring

private lemma setIntegral_pow_six_mul_exp_neg_Ioi_zero {A : ℝ} (hA : 0 < A) :
    ∫ t in Set.Ioi (0 : ℝ), t ^ 6 * Real.exp (-(A * t ^ 2)) =
      15 * Real.sqrt Real.pi / (16 * A ^ 3 * Real.sqrt A) := by
  have h := setIntegral_even_pow_step_Ioi_zero hA 2
  norm_num at h; rw [h, setIntegral_pow_four_mul_exp_neg_Ioi_zero hA]; ring

private lemma setIntegral_even_pow_mul_exp_neg_Ioi_le {A x : ℝ} (hA : 0 < A) (hx : 0 < x) (k : ℕ) :
    ∫ t in Set.Ioi x, t ^ k * Real.exp (-(A * t ^ 2)) ≤
      (1 / x) * ∫ t in Set.Ioi x, t ^ (k + 1) * Real.exp (-(A * t ^ 2)) := by
  rw [← integral_const_mul]
  refine setIntegral_mono_on (integrableOn_pow_mul_exp_neg_mul_sq_Ioi hA k x)
    ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hA (k + 1) x).const_mul (1 / x))
    measurableSet_Ioi fun t ht ↦ ?_
  have heq : 1 / x * (t ^ (k + 1) * Real.exp (-(A * t ^ 2))) =
      (t / x) * (t ^ k * Real.exp (-(A * t ^ 2))) := by
    rw [show t ^ (k + 1) = t ^ k * t from pow_succ t k]; ring
  rw [heq]
  exact le_mul_of_one_le_left (mul_nonneg (pow_nonneg (hx.trans ht).le k) (Real.exp_pos _).le)
    ((one_le_div hx).mpr ht.le)

/-! ### Part IV: Numerical Moment Constants for the Low-Frequency Integral $I_1$ -/

private lemma exp_neg_A2_t1_sq_le : Real.exp (-((275 / 1000 : ℝ) * (9 / 2 : ℝ) ^ 2)) ≤ 57 / 10000 :=
  (exp_neg_le_inv_taylor6 (by norm_num)).trans (by norm_num)

private lemma sqrt_A1_ge : (5982 / 10000 : ℝ) ≤ Real.sqrt (3579 / 10000) :=
  Real.le_sqrt_of_sq_le (by norm_num)

private lemma sqrt_B_ge : (6992 / 10000 : ℝ) ≤ Real.sqrt (22 / 45) :=
  Real.le_sqrt_of_sq_le (by norm_num)

private lemma moment_even4_sum_bound :
    (∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-((3579 / 10000 : ℝ) * t ^ 2))) +
      (∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-((22 / 45 : ℝ) * t ^ 2))) +
      (∫ t in Set.Ioi (9 / 2 : ℝ), t ^ 4 * Real.exp (-((275 / 1000 : ℝ) * t ^ 2))) ≤ 14 := by
  rw [setIntegral_pow_four_mul_exp_neg_Ioi_zero (by norm_num),
    setIntegral_pow_four_mul_exp_neg_Ioi_zero (by norm_num)]
  have he2 : ∫ t in Set.Ioi (9 / 2 : ℝ), t ^ 4 * Real.exp (-((275 / 1000 : ℝ) * t ^ 2)) ≤
      (1 / (9 / 2)) * ((((275 / 1000 : ℝ) * (9 / 2) ^ 2) ^ 2 +
        2 * ((275 / 1000 : ℝ) * (9 / 2) ^ 2) + 2) * (57 / 10000) /
        (2 * (275 / 1000 : ℝ) ^ 3)) := by
    refine (setIntegral_even_pow_mul_exp_neg_Ioi_le (by norm_num) (by norm_num) 4).trans ?_
    rw [setIntegral_pow_five_mul_exp_neg_Ioi (by norm_num) (by norm_num)]
    gcongr; exact exp_neg_A2_t1_sq_le
  have h2a : 3 * Real.sqrt Real.pi / (8 * (3579 / 10000 : ℝ) ^ 2 * Real.sqrt (3579 / 10000)) ≤
      3 * (1773 / 1000) / (8 * (3579 / 10000) ^ 2 * (5982 / 10000)) :=
    div_le_div₀ (by positivity) (by linarith [sqrt_pi_lt_rat]) (by norm_num)
      (by linarith [sqrt_A1_ge])
  have h2b : 3 * Real.sqrt Real.pi / (8 * (22 / 45 : ℝ) ^ 2 * Real.sqrt (22 / 45)) ≤
      3 * (1773 / 1000) / (8 * (22 / 45) ^ 2 * (6992 / 10000)) :=
    div_le_div₀ (by positivity) (by linarith [sqrt_pi_lt_rat]) (by norm_num)
      (by linarith [sqrt_B_ge])
  norm_num at h2a h2b he2 ⊢; linarith

private lemma moment_C2_bound :
    (1 / Real.pi) *
        ((∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-((3579 / 10000 : ℝ) * t ^ 2))) +
          (∫ t in Set.Ioi (0 : ℝ), t ^ 2 * Real.exp (-((22 / 45 : ℝ) * t ^ 2))) +
          (∫ t in Set.Ioi (9 / 2 : ℝ), t ^ 2 * Real.exp (-((275 / 1000 : ℝ) * t ^ 2)))) +
      (121 / 100000 : ℝ) *
        ((∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-((3579 / 10000 : ℝ) * t ^ 2))) +
          (∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-((22 / 45 : ℝ) * t ^ 2))) +
          (∫ t in Set.Ioi (9 / 2 : ℝ), t ^ 4 * Real.exp (-((275 / 1000 : ℝ) * t ^ 2)))) ≤
      111 / 100 := by
  have hm4 := moment_even4_sum_bound
  rw [setIntegral_sq_mul_exp_neg_Ioi_zero (by norm_num),
    setIntegral_sq_mul_exp_neg_Ioi_zero (by norm_num)]
  have he1 : ∫ t in Set.Ioi (9 / 2 : ℝ), t ^ 2 * Real.exp (-((275 / 1000 : ℝ) * t ^ 2)) ≤
      (1 / (9 / 2)) * (((275 / 1000 : ℝ) * (9 / 2) ^ 2 + 1) * (57 / 10000) /
        (2 * (275 / 1000 : ℝ) ^ 2)) := by
    refine (setIntegral_even_pow_mul_exp_neg_Ioi_le (by norm_num) (by norm_num) 2).trans ?_
    rw [setIntegral_pow_three_mul_exp_neg_Ioi (by norm_num) (by norm_num)]
    gcongr; exact exp_neg_A2_t1_sq_le
  have h1a : Real.sqrt Real.pi / (4 * (3579 / 10000 : ℝ) * Real.sqrt (3579 / 10000)) ≤
      (1773 / 1000) / (4 * (3579 / 10000) * (5982 / 10000)) :=
    div_le_div₀ (by positivity) sqrt_pi_lt_rat.le (by norm_num) (by linarith [sqrt_A1_ge])
  have h1b : Real.sqrt Real.pi / (4 * (22 / 45 : ℝ) * Real.sqrt (22 / 45)) ≤
      (1773 / 1000) / (4 * (22 / 45) * (6992 / 10000)) :=
    div_le_div₀ (by positivity) sqrt_pi_lt_rat.le (by norm_num) (by linarith [sqrt_B_ge])
  have hM1_nn : 0 ≤ Real.sqrt Real.pi / (4 * (3579 / 10000 : ℝ) * Real.sqrt (3579 / 10000)) +
      Real.sqrt Real.pi / (4 * (22 / 45 : ℝ) * Real.sqrt (22 / 45)) +
      ∫ t in Set.Ioi (9 / 2 : ℝ), t ^ 2 * Real.exp (-((275 / 1000 : ℝ) * t ^ 2)) :=
    add_nonneg (add_nonneg (by positivity) (by positivity))
      (setIntegral_nonneg measurableSet_Ioi fun t _ ↦ by positivity)
  have hmul1 := mul_le_mul inv_pi_lt_rat.le (by linarith : _ ≤
    (1773 / 1000 : ℝ) / (4 * (3579 / 10000) * (5982 / 10000)) +
      (1773 / 1000) / (4 * (22 / 45) * (6992 / 10000)) +
      (1 / (9 / 2)) * (((275 / 1000) * (9 / 2) ^ 2 + 1) * (57 / 10000) /
        (2 * (275 / 1000) ^ 2))) hM1_nn (by norm_num)
  norm_num at hmul1 ⊢; linarith

private lemma moment_C3_bound :
    (1 / Real.pi) *
        ((∫ t in Set.Ioi (0 : ℝ), t ^ 3 * Real.exp (-((3579 / 10000 : ℝ) * t ^ 2))) +
          (∫ t in Set.Ioi (0 : ℝ), t ^ 3 * Real.exp (-((22 / 45 : ℝ) * t ^ 2))) +
          (∫ t in Set.Ioi (9 / 2 : ℝ), t ^ 3 * Real.exp (-((275 / 1000 : ℝ) * t ^ 2)))) +
      (121 / 100000 : ℝ) *
        ((∫ t in Set.Ioi (0 : ℝ), t ^ 5 * Real.exp (-((3579 / 10000 : ℝ) * t ^ 2))) +
          (∫ t in Set.Ioi (0 : ℝ), t ^ 5 * Real.exp (-((22 / 45 : ℝ) * t ^ 2))) +
          (∫ t in Set.Ioi (9 / 2 : ℝ), t ^ 5 * Real.exp (-((275 / 1000 : ℝ) * t ^ 2)))) ≤
      204 / 100 := by
  rw [setIntegral_pow_three_mul_exp_neg_Ioi (by norm_num) le_rfl,
    setIntegral_pow_three_mul_exp_neg_Ioi (by norm_num) le_rfl,
    setIntegral_pow_three_mul_exp_neg_Ioi (by norm_num) (by norm_num),
    setIntegral_pow_five_mul_exp_neg_Ioi (by norm_num) le_rfl,
    setIntegral_pow_five_mul_exp_neg_Ioi (by norm_num) le_rfl,
    setIntegral_pow_five_mul_exp_neg_Ioi (by norm_num) (by norm_num)]
  have hexp := exp_neg_A2_t1_sq_le
  have hmul1 : (1 / Real.pi) *
      (((3579 / 10000 : ℝ) * 0 ^ 2 + 1) * Real.exp (-((3579 / 10000 : ℝ) * 0 ^ 2)) /
          (2 * (3579 / 10000 : ℝ) ^ 2) +
        ((22 / 45 : ℝ) * 0 ^ 2 + 1) * Real.exp (-((22 / 45 : ℝ) * 0 ^ 2)) /
          (2 * (22 / 45 : ℝ) ^ 2) +
        ((275 / 1000 : ℝ) * (9 / 2) ^ 2 + 1) * Real.exp (-((275 / 1000 : ℝ) * (9 / 2) ^ 2)) /
          (2 * (275 / 1000 : ℝ) ^ 2)) ≤
      (31832 / 100000 : ℝ) * (625 / 100) := by
    refine mul_le_mul inv_pi_lt_rat.le ?_ (by positivity) (by norm_num)
    norm_num at hexp ⊢; linarith
  norm_num at hmul1 hexp ⊢; linarith

private lemma moment_C4_bound :
    (1 / Real.pi) *
        ((∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-((3579 / 10000 : ℝ) * t ^ 2))) +
          (∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-((22 / 45 : ℝ) * t ^ 2))) +
          (∫ t in Set.Ioi (9 / 2 : ℝ), t ^ 4 * Real.exp (-((275 / 1000 : ℝ) * t ^ 2)))) +
      (121 / 100000 : ℝ) *
        ((∫ t in Set.Ioi (0 : ℝ), t ^ 6 * Real.exp (-((3579 / 10000 : ℝ) * t ^ 2))) +
          (∫ t in Set.Ioi (0 : ℝ), t ^ 6 * Real.exp (-((22 / 45 : ℝ) * t ^ 2))) +
          (∫ t in Set.Ioi (9 / 2 : ℝ), t ^ 6 * Real.exp (-((275 / 1000 : ℝ) * t ^ 2)))) ≤
      462 / 100 := by
  have hM2_nn : 0 ≤
      (∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-((3579 / 10000 : ℝ) * t ^ 2))) +
      (∫ t in Set.Ioi (0 : ℝ), t ^ 4 * Real.exp (-((22 / 45 : ℝ) * t ^ 2))) +
      (∫ t in Set.Ioi (9 / 2 : ℝ), t ^ 4 * Real.exp (-((275 / 1000 : ℝ) * t ^ 2))) :=
    add_nonneg (add_nonneg (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity)
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity))
      (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ by positivity)
  have hmul1 := mul_le_mul inv_pi_lt_rat.le moment_even4_sum_bound hM2_nn (by norm_num)
  rw [setIntegral_pow_six_mul_exp_neg_Ioi_zero (by norm_num),
    setIntegral_pow_six_mul_exp_neg_Ioi_zero (by norm_num)]
  have he3 : ∫ t in Set.Ioi (9 / 2 : ℝ), t ^ 6 * Real.exp (-((275 / 1000 : ℝ) * t ^ 2)) ≤
      (1 / (9 / 2)) * ((((275 / 1000 : ℝ) * (9 / 2) ^ 2) ^ 3 +
        3 * ((275 / 1000 : ℝ) * (9 / 2) ^ 2) ^ 2 + 6 * ((275 / 1000 : ℝ) * (9 / 2) ^ 2) + 6) *
        (57 / 10000) / (2 * (275 / 1000 : ℝ) ^ 4)) := by
    refine (setIntegral_even_pow_mul_exp_neg_Ioi_le (by norm_num) (by norm_num) 6).trans ?_
    rw [setIntegral_pow_seven_mul_exp_neg_Ioi (by norm_num) (by norm_num)]
    gcongr; exact exp_neg_A2_t1_sq_le
  have h3a : 15 * Real.sqrt Real.pi / (16 * (3579 / 10000 : ℝ) ^ 3 * Real.sqrt (3579 / 10000)) ≤
      15 * (1773 / 1000) / (16 * (3579 / 10000) ^ 3 * (5982 / 10000)) :=
    div_le_div₀ (by positivity) (by linarith [sqrt_pi_lt_rat]) (by norm_num)
      (by linarith [sqrt_A1_ge])
  have h3b : 15 * Real.sqrt Real.pi / (16 * (22 / 45 : ℝ) ^ 3 * Real.sqrt (22 / 45)) ≤
      15 * (1773 / 1000) / (16 * (22 / 45) ^ 3 * (6992 / 10000)) :=
    div_le_div₀ (by positivity) (by linarith [sqrt_pi_lt_rat]) (by norm_num)
      (by linarith [sqrt_B_ge])
  norm_num at hmul1 h3a h3b he3 ⊢; linarith

/-! ### Part V: Characteristic-Function Modulus and Split-Integral Estimates -/

private lemma aestronglyMeasurable_norm_prawitzComplexWeight_Ioo {a b : ℝ}
    (hsub : Set.Ioo a b ⊆ Set.Ioo (0 : ℝ) 1) :
    AEStronglyMeasurable (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖)
      (volume.restrict (Set.Ioo a b)) := by
  have h0 := (integrableOn_norm_prawitzComplexWeight_mul_charFun_sub_exp
    (ν := Measure.dirac (0 : ℝ)) (integrable_dirac (by simp)) 1
    (u₀ := 1) ⟨zero_lt_one, le_rfl⟩).aestronglyMeasurable
  have h1 := (h0.mul ((by fun_prop : Measurable fun u : ℝ ↦
    (1 - Real.exp (-(u ^ 2 / 2)))⁻¹).aestronglyMeasurable)).mono_set hsub
  refine h1.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hu_pos : 0 < u := (hsub hu).1
  have hdiff : ‖charFun (Measure.dirac (0 : ℝ)) (1 * u) -
      Complex.exp (-(((1 * u : ℝ) : ℂ) ^ 2 / 2))‖ = 1 - Real.exp (-(u ^ 2 / 2)) := by
    rw [charFun_dirac]
    simp only [one_mul, inner_zero_left, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
    rw [show Complex.exp (-((u : ℂ) ^ 2 / 2)) = ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) by
        push_cast; ring,
      show (1 : ℂ) - ((Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) =
        ((1 - Real.exp (-(u ^ 2 / 2)) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))]
  have hpos : 0 < 1 - Real.exp (-(u ^ 2 / 2)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity)))
  dsimp only [Pi.mul_apply]; rw [hdiff, mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]

private lemma setIntegral_comp_mul_left_Ioo (g : ℝ → ℝ) {T u₀ : ℝ} (hT : 0 < T) (hu₀ : 0 ≤ u₀) :
    ∫ u in Set.Ioo (0 : ℝ) u₀, T * g (T * u) = ∫ t in Set.Ioo 0 (T * u₀), g t := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hu₀,
    ← intervalIntegral.integral_of_le (mul_nonneg hT.le hu₀),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_mul_left g (a := 0) (b := u₀) hT.ne',
    mul_zero, smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hT.ne', one_mul]

private lemma norm_charFun_pow_le_of_sq_le {μ : Measure ℝ}
    {s c : ℝ} (hc : ‖charFun μ s‖ ^ 2 ≤ 1 - c) (m : ℕ) :
    ‖charFun μ s‖ ^ m ≤ Real.exp (-((m : ℝ) * c / 2)) := by
  have hsq : ‖charFun μ s‖ ^ 2 ≤ Real.exp (-c) :=
    hc.trans (by linarith [Real.add_one_le_exp (-c)])
  have h1 : ‖charFun μ s‖ ≤ Real.exp (-(c / 2)) := by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (by rw [← Real.exp_half]; congr 1; ring)
  calc ‖charFun μ s‖ ^ m
      ≤ Real.exp (-(c / 2)) ^ m := pow_le_pow_left₀ (norm_nonneg _) h1 m
    _ = Real.exp (-((m : ℝ) * c / 2)) := by rw [← Real.exp_natCast_mul]; congr 1; ring

private lemma cstar_cubic_ge_on_sub1 {v : ℝ} (hlo : 2199 / 1000 ≤ v) (hhi : v ≤ 4) :
    272 / 100 ≤ v ^ 2 * (1 - 2 * (9917 / 100000 : ℝ) * v) := by
  let a : ℝ := 2199 / 1000
  let b : ℝ := 4
  let cstar : ℝ := 9917 / 100000
  have hga : 0 ≤ a ^ 2 * (1 - 2 * cstar * a) - 272 / 100 := by norm_num [a, cstar]
  have hgb : 0 ≤ b ^ 2 * (1 - 2 * cstar * b) - 272 / 100 := by norm_num [b, cstar]
  have hpos : 0 ≤ (v - a) * (b - v) * (2 * cstar * (v + a + b) - 1) := by
    have h1 : 0 ≤ v - a := by dsimp [a]; linarith
    have h2 : 0 ≤ b - v := by dsimp [b]; linarith
    have h3 : 0 ≤ 2 * cstar * (v + a + b) - 1 := by dsimp [a, b, cstar]; linarith
    exact mul_nonneg (mul_nonneg h1 h2) h3
  have hlin : 0 ≤ ((b - v) * (a ^ 2 * (1 - 2 * cstar * a) - 272 / 100) +
      (v - a) * (b ^ 2 * (1 - 2 * cstar * b) - 272 / 100)) / (b - a) :=
    div_nonneg (add_nonneg (mul_nonneg (by dsimp [b]; linarith) hga)
      (mul_nonneg (by dsimp [a]; linarith) hgb)) (by norm_num [a, b])
  have hid : v ^ 2 * (1 - 2 * cstar * v) - 272 / 100 =
      ((b - v) * (a ^ 2 * (1 - 2 * cstar * a) - 272 / 100) +
        (v - a) * (b ^ 2 * (1 - 2 * cstar * b) - 272 / 100)) / (b - a) +
      (v - a) * (b - v) * (2 * cstar * (v + a + b) - 1) := by
    have hba_ne : b - a ≠ 0 := by norm_num [a, b]
    field_simp [hba_ne]; ring
  exact sub_nonneg.mp (by rw [hid]; exact add_nonneg hlin hpos)

private lemma setIntegral_Ioo_split {f : ℝ → ℝ} {a b c : ℝ} (hab : a < b) (hbc : b < c)
    (hf : IntegrableOn f (Set.Ioo a c)) :
    ∫ u in Set.Ioo a c, f u = (∫ u in Set.Ioo a b, f u) + ∫ u in Set.Ioo b c, f u := by
  have hunion : Set.Ioo a b ∪ Set.Ico b c = Set.Ioo a c := by
    ext u; simp only [Set.mem_union, Set.mem_Ioo, Set.mem_Ico]
    exact ⟨by rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exacts [⟨h1, h2.trans hbc⟩, ⟨hab.trans_le h1, h2⟩],
      fun ⟨h1, h2⟩ ↦ (lt_or_ge u b).imp (fun hlt ↦ ⟨h1, hlt⟩) (fun hge ↦ ⟨hge, h2⟩)⟩
  have h2 : IntegrableOn f (Set.Ico b c) := by
    rw [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ico]
    exact hf.mono_set (Set.Ioo_subset_Ioo_left hab.le)
  rw [← hunion, setIntegral_union (Set.disjoint_left.mpr fun u hu1 hu2 ↦ by linarith [hu1.2, hu2.1])
    measurableSet_Ico (hf.mono_set (Set.Ioo_subset_Ioo_right hbc.le)) h2,
    integral_Ico_eq_integral_Ioo]

private lemma integrableOn_Ioo_of_aesm_bounded {f : ℝ → ℝ} {a b C : ℝ}
    (haesm : AEStronglyMeasurable f (volume.restrict (Set.Ioo a b)))
    (hbd : ∀ u ∈ Set.Ioo a b, ‖f u‖ ≤ C) : IntegrableOn f (Set.Ioo a b) :=
  (integrableOn_const (hs := measure_Ioo_lt_top.ne) (C := C)).mono' haesm
    (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu; exact hbd u hu)

private lemma prawitz_I1_weighted_pow_le {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn45 : 45 ≤ n) (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {τ T : ℝ} (hτ_def : τ = ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ))
    (hT_def : T = 2 * Real.pi / τ) (hτ : τ ≤ 3 / 10) (k : ℕ) :
    ∫ u in Set.Ioo (0 : ℝ) (35 / 100),
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ * (T * u) ^ (k + 1) *
        (‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) ≤
      (1 / Real.pi) *
          ((∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-((3579 / 10000 : ℝ) * t ^ 2))) +
            (∫ t in Set.Ioi (0 : ℝ), t ^ k * Real.exp (-((22 / 45 : ℝ) * t ^ 2))) +
            (∫ t in Set.Ioi (9 / 2 : ℝ), t ^ k * Real.exp (-((275 / 1000 : ℝ) * t ^ 2)))) +
        (121 / 100000 : ℝ) *
          ((∫ t in Set.Ioi (0 : ℝ), t ^ (k + 2) * Real.exp (-((3579 / 10000 : ℝ) * t ^ 2))) +
            (∫ t in Set.Ioi (0 : ℝ), t ^ (k + 2) * Real.exp (-((22 / 45 : ℝ) * t ^ 2))) +
            (∫ t in Set.Ioi (9 / 2 : ℝ),
              t ^ (k + 2) * Real.exp (-((275 / 1000 : ℝ) * t ^ 2)))) := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact div_pos (by linarith) hsqn_pos
  have hT_pos : 0 < T := by rw [hT_def]; exact div_pos (by positivity) hτ_pos
  have hT_ge : 20 * Real.pi / 3 ≤ T := by
    rw [hT_def, div_le_div_iff₀ (by norm_num) hτ_pos]; nlinarith [Real.pi_pos, hτ]
  have hTu0_gt : (9 / 2 : ℝ) < T * (35 / 100) := by
    have : (20 * Real.pi / 3) * (35 / 100 : ℝ) ≤ T * (35 / 100) :=
      mul_le_mul_of_nonneg_right hT_ge (by norm_num)
    linarith [pi_gt_d4_rat]
  have hratio : (44 / 45 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num) hn_pos, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have : (45 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn45
    linarith
  have hcsq : (53 / 100 : ℝ) / T ^ 2 ≤ 121 / 100000 := by
    have hTlo : (20 * (31415 / 10000 : ℝ) / 3) ≤ T := by linarith [pi_gt_d4_rat]
    have hTsq := pow_le_pow_left₀ (by norm_num) hTlo 2
    rw [div_le_iff₀ (sq_pos_of_pos hT_pos)]; nlinarith
  let w : ℝ → ℝ := fun t ↦ (1 / Real.pi) * t ^ k + (121 / 100000 : ℝ) * t ^ (k + 2)
  have hw_nn : ∀ t : ℝ, 0 ≤ t → 0 ≤ w t := fun t ht ↦ by dsimp [w]; positivity
  let g : ℝ → ℝ := fun t ↦
    w t * (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
      Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))
  have hcf_meas : Measurable (fun t : ℝ ↦ ‖charFun μ (t / Real.sqrt (n : ℝ))‖) :=
    continuous_norm.measurable.comp
      (stronglyMeasurable_charFun.measurable.comp (measurable_id.div_const _))
  have hg_meas : Measurable g :=
    (by fun_prop : Measurable w).mul ((hcf_meas.pow_const _).add (by fun_prop))
  have hpt_u : ∀ u ∈ Set.Ioo (0 : ℝ) (35 / 100),
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ * (T * u) ^ (k + 1) *
        (‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) ≤
      T * g (T * u) := fun u hu ↦ by
    have hK := mul_norm_prawitzComplexWeight_le_inv_pi_add_sq ⟨hu.1, hu.2.trans (by norm_num)⟩
    have hnn : 0 ≤ ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
        Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1) := by positivity
    have hwt : ‖PrawitzSmoothing.prawitzComplexWeight u‖ * (T * u) ^ (k + 1) ≤ T * w (T * u) := by
      have h1 : ‖PrawitzSmoothing.prawitzComplexWeight u‖ * (T * u) ^ (k + 1) =
          T * ((u * ‖PrawitzSmoothing.prawitzComplexWeight u‖) * (T * u) ^ k) := by
        rw [pow_succ]; ring
      have h2 : (53 / 100 : ℝ) * u ^ 2 * (T * u) ^ k =
          ((53 / 100 : ℝ) / T ^ 2) * (T * u) ^ (k + 2) := by
        rw [pow_add]; field_simp [hT_pos.ne']
      have h3 := mul_le_mul_of_nonneg_right hK (pow_nonneg (mul_nonneg hT_pos.le hu.1.le) k)
      rw [add_mul, h2] at h3
      have h4 : ((53 / 100 : ℝ) / T ^ 2) * (T * u) ^ (k + 2) ≤
          (121 / 100000 : ℝ) * (T * u) ^ (k + 2) :=
        mul_le_mul_of_nonneg_right hcsq (pow_nonneg (mul_nonneg hT_pos.le hu.1.le) _)
      dsimp only [w]; nlinarith
    exact (mul_le_mul_of_nonneg_right hwt hnn).trans_eq (by dsimp only [g]; ring)
  have hTg_int : IntegrableOn (fun u : ℝ ↦ T * g (T * u)) (Set.Ioo (0 : ℝ) (35 / 100)) := by
    refine integrableOn_Ioo_of_aesm_bounded (C := T * w (T * (35 / 100)) * 2)
      ((hg_meas.comp (measurable_const.mul measurable_id)).const_mul T).aestronglyMeasurable
      fun u hu ↦ ?_
    have hTu_nn : 0 ≤ T * u := mul_nonneg hT_pos.le hu.1.le
    rw [Real.norm_of_nonneg (by dsimp [g]; have := hw_nn (T * u) hTu_nn; positivity)]
    have hw_le : w (T * u) ≤ w (T * (35 / 100)) := by
      dsimp [w]; have hle : T * u ≤ T * (35 / 100) := mul_le_mul_of_nonneg_left hu.2.le hT_pos.le
      gcongr
    have hsum_le : ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
        Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1) ≤ 2 := by
      have ha : ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤ 1 :=
        pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
      have hb : Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1) ≤ 1 :=
        pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
      linarith
    dsimp [g]; have h1 := mul_le_mul hw_le hsum_le (by positivity) (hw_nn _ (by positivity))
    nlinarith
  have hlhs_int : IntegrableOn (fun u : ℝ ↦
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ * (T * u) ^ (k + 1) *
        (‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)))
      (Set.Ioo (0 : ℝ) (35 / 100)) := by
    have haesm : AEStronglyMeasurable (fun u : ℝ ↦
        ‖PrawitzSmoothing.prawitzComplexWeight u‖ * (T * u) ^ (k + 1) *
          (‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
            Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)))
        (volume.restrict (Set.Ioo (0 : ℝ) (35 / 100))) :=
      (((aestronglyMeasurable_norm_prawitzComplexWeight_Ioo
        (Set.Ioo_subset_Ioo_right (by norm_num))).mul (by fun_prop)).mul
        (((hcf_meas.comp (measurable_const.mul measurable_id)).pow_const _).add
          (by fun_prop)).aestronglyMeasurable)
    refine hTg_int.mono' haesm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (norm_nonneg _)
      (pow_nonneg (mul_nonneg hT_pos.le hu.1.le) _)) (by positivity))]
    exact hpt_u u hu
  have hstep1 : ∫ u in Set.Ioo (0 : ℝ) (35 / 100),
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ * (T * u) ^ (k + 1) *
        (‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) ≤
      ∫ t in Set.Ioo 0 (T * (35 / 100)), g t := by
    rw [← setIntegral_comp_mul_left_Ioo g hT_pos (by norm_num)]
    exact setIntegral_mono_on hlhs_int hTg_int measurableSet_Ioo hpt_u
  have hphi_mod : ∀ t : ℝ, 0 ≤ t →
      ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤
        Real.exp (-((((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 - 2 * (9917 / 100000 : ℝ) * τ * t) / 2 *
          t ^ 2)) := fun t ht ↦ by
    have hcs := norm_charFun_sq_le_cstar hint hmean hvar (div_nonneg ht hsqn_pos.le)
    have hrew : 1 - (t / Real.sqrt (n : ℝ)) ^ 2 +
        2 * (9917 / 100000 : ℝ) * (β3 + 1) * (t / Real.sqrt (n : ℝ)) ^ 3 =
        1 - (t ^ 2 / (n : ℝ)) * (1 - 2 * (9917 / 100000 : ℝ) * τ * t) := by
      rw [hτ_def, div_pow, div_pow, Real.sq_sqrt hn_pos.le,
        show Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) by
          rw [pow_succ, Real.sq_sqrt hn_pos.le]]
      dsimp only [β3]; field_simp [hn_pos.ne', hsqn_pos.ne']; ring
    rw [hrew] at hcs
    exact (norm_charFun_pow_le_of_sq_le hcs (n - 1)).trans_eq (by congr 1; ring)
  have hphi_A1 : ∀ t ∈ Set.Ioo (0 : ℝ) (9 / 2),
      ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤
        Real.exp (-((3579 / 10000 : ℝ) * t ^ 2)) := fun t ht ↦ by
    refine (hphi_mod t ht.1.le).trans (Real.exp_le_exp.mpr ?_)
    have hτt : τ * t ≤ 27 / 20 := by nlinarith [ht.1, ht.2, hτ_pos, hτ]
    have hcoef : (3579 / 10000 : ℝ) ≤
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 - 2 * (9917 / 100000 : ℝ) * τ * t) / 2 := by
      nlinarith [hratio, hτt]
    nlinarith [sq_nonneg t]
  have hphi_A2 : ∀ t ∈ Set.Ioo (9 / 2 : ℝ) (T * (35 / 100)),
      ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤
        Real.exp (-((275 / 1000 : ℝ) * t ^ 2)) := fun t ht ↦ by
    refine (hphi_mod t (by linarith [ht.1])).trans (Real.exp_le_exp.mpr ?_)
    have hτt : τ * t ≤ 2 * (31416 / 10000 : ℝ) * (35 / 100) := by
      have h1 : τ * t ≤ τ * (T * (35 / 100)) := mul_le_mul_of_nonneg_left ht.2.le hτ_pos.le
      have h2 : τ * (T * (35 / 100)) = 2 * Real.pi * (35 / 100) := by
        rw [hT_def]; field_simp [hτ_pos.ne']
      linarith [pi_lt_d4_rat]
    have hcoef : (275 / 1000 : ℝ) ≤
        (((n - 1 : ℕ) : ℝ) / (n : ℝ)) * (1 - 2 * (9917 / 100000 : ℝ) * τ * t) / 2 := by
      nlinarith [hratio, hτt]
    nlinarith [sq_nonneg t]
  have hgauss_B : ∀ t : ℝ,
      Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1) ≤
        Real.exp (-((22 / 45 : ℝ) * t ^ 2)) := fun t ↦ by
    rw [← Real.exp_natCast_mul]; refine Real.exp_le_exp.mpr ?_
    rw [div_pow, Real.sq_sqrt hn_pos.le,
      show ((n - 1 : ℕ) : ℝ) * -(t ^ 2 / (n : ℝ) / 2) =
        -((((n - 1 : ℕ) : ℝ) / (n : ℝ)) / 2 * t ^ 2) by ring]
    nlinarith [hratio, sq_nonneg t]
  have hint_w_exp : ∀ {A : ℝ}, 0 < A → ∀ x : ℝ,
      IntegrableOn (fun t : ℝ ↦ w t * Real.exp (-(A * t ^ 2))) (Set.Ioi x) := fun hA x ↦
    IntegrableOn.congr_fun
      (((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hA k x).const_mul (1 / Real.pi)).add
        ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hA (k + 2) x).const_mul (121 / 100000 : ℝ)))
      (fun t _ ↦ by dsimp [w]; ring) measurableSet_Ioi
  have hint_z : IntegrableOn
      (fun t : ℝ ↦ w t * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1))
      (Set.Ioo 0 (T * (35 / 100))) :=
    integrableOn_Ioo_of_aesm_bounded (C := w (T * (35 / 100)))
      ((by fun_prop : Measurable w).mul (hcf_meas.pow_const _)).aestronglyMeasurable fun t ht ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (hw_nn t ht.1.le) (by positivity))]
        have h1 : w t ≤ w (T * (35 / 100)) := by dsimp [w]; have := ht.1.le; have := ht.2.le; gcongr
        have h2 : ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
        nlinarith [hw_nn t ht.1.le]
  have hint_e : IntegrableOn
      (fun t : ℝ ↦ w t * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))
      (Set.Ioo 0 (T * (35 / 100))) :=
    (by fun_prop : Continuous fun t : ℝ ↦
      w t * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)
      ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
  have hsplit_g : ∫ t in Set.Ioo 0 (T * (35 / 100)), g t =
      (∫ t in Set.Ioo 0 (T * (35 / 100)), w t * ‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1)) +
      (∫ t in Set.Ioo 0 (T * (35 / 100)),
        w t * Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) := by
    rw [← integral_add hint_z hint_e]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ by dsimp only [g, w]; ring
  have hIoo_le_Ioi : ∀ {a b A : ℝ} {φ : ℝ → ℝ}, 0 ≤ a → 0 < A →
      IntegrableOn (fun t : ℝ ↦ w t * φ t) (Set.Ioo a b) →
      (∀ t ∈ Set.Ioo a b, φ t ≤ Real.exp (-(A * t ^ 2))) →
      ∫ t in Set.Ioo a b, w t * φ t ≤ ∫ t in Set.Ioi a, w t * Real.exp (-(A * t ^ 2)) := by
    intro a b A φ ha hA hφ hle
    refine (setIntegral_mono_on hφ ((hint_w_exp hA a).mono_set Set.Ioo_subset_Ioi_self)
      measurableSet_Ioo fun t ht ↦ mul_le_mul_of_nonneg_left (hle t ht)
        (hw_nn t (ha.trans ht.1.le))).trans
      (setIntegral_mono_set (hint_w_exp hA a) ?_ (Eventually.of_forall fun _ h ↦ h.1))
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg (hw_nn t (ha.trans (Set.mem_Ioi.mp ht).le)) (Real.exp_pos _).le
  have hB_bd := hIoo_le_Ioi le_rfl (by norm_num : (0 : ℝ) < 22 / 45) hint_e (fun t _ ↦ hgauss_B t)
  have hz_split := setIntegral_Ioo_split (by norm_num : (0 : ℝ) < 9 / 2) hTu0_gt hint_z
  have hA1_bd := hIoo_le_Ioi le_rfl (by norm_num : (0 : ℝ) < 3579 / 10000)
    (hint_z.mono_set (Set.Ioo_subset_Ioo_right hTu0_gt.le)) hphi_A1
  have hA2_bd := hIoo_le_Ioi (by norm_num : (0 : ℝ) ≤ 9 / 2) (by norm_num : (0 : ℝ) < 275 / 1000)
    (hint_z.mono_set (Set.Ioo_subset_Ioo_left (by norm_num))) hphi_A2
  have hexpand : ∀ {A : ℝ}, 0 < A → ∀ x : ℝ,
      ∫ t in Set.Ioi x, w t * Real.exp (-(A * t ^ 2)) =
        (1 / Real.pi) * (∫ t in Set.Ioi x, t ^ k * Real.exp (-(A * t ^ 2))) +
        (121 / 100000 : ℝ) * (∫ t in Set.Ioi x, t ^ (k + 2) * Real.exp (-(A * t ^ 2))) :=
    fun hA x ↦ by
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hA k x).const_mul _)
          ((integrableOn_pow_mul_exp_neg_mul_sq_Ioi hA (k + 2) x).const_mul _)]
      exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [w]; ring
  rw [hexpand (by norm_num) 0] at hA1_bd hB_bd
  rw [hexpand (by norm_num) (9 / 2)] at hA2_bd
  linarith [hstep1, hsplit_g, hz_split, hA1_bd, hA2_bd, hB_bd]

private lemma norm_charFun_pow_le_of_cos_env {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {τ T u c : ℝ} (hτ_def : τ = ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ))
    (hT_def : T = 2 * Real.pi / τ) (hu : 0 < u)
    (hmem : 2 * Real.pi * u ∈ Set.Icc (4 : ℝ) (2 * Real.pi))
    (hc : c ≤ 1 - Real.cos (2 * Real.pi * u)) :
    ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤ Real.exp (-(c / τ ^ 2)) := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ1_pos : 0 < β3 + 1 := by linarith [one_le_integral_abs_cube hint hvar]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact div_pos hβ1_pos hsqn_pos
  have hT_pos : 0 < T := by rw [hT_def]; exact div_pos (by positivity) hτ_pos
  have hn_div_sq : (n : ℝ) / (β3 + 1) ^ 2 = 1 / τ ^ 2 := by
    rw [hτ_def, div_pow, Real.sq_sqrt hn_pos.le]
    dsimp only [β3]; field_simp [hn_pos.ne', hβ1_pos.ne']
  have hv_eq : (β3 + 1) * (T * u / Real.sqrt (n : ℝ)) = 2 * Real.pi * u := by
    rw [hT_def, hτ_def]; dsimp only [β3]; field_simp [hβ1_pos.ne', hsqn_pos.ne']
  have hcs := norm_charFun_sq_le_cosine hint hmean hvar
    (s := T * u / Real.sqrt (n : ℝ)) (by positivity) (by rw [hv_eq]; exact hmem)
  rw [hv_eq] at hcs
  have hsq : ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ 2 ≤ 1 - 2 * c / (β3 + 1) ^ 2 := by
    have := div_le_div_of_nonneg_right (by linarith : 2 * c ≤ 2 * (1 - Real.cos (2 * Real.pi * u)))
      (sq_nonneg (β3 + 1))
    linarith
  rw [norm_pow]
  refine (norm_charFun_pow_le_of_sq_le hsq n).trans_eq ?_
  congr 1; rw [show (n : ℝ) * (2 * c / (β3 + 1) ^ 2) / 2 = c * ((n : ℝ) / (β3 + 1) ^ 2) by ring,
    hn_div_sq]; ring

private lemma prawitz_I2_sub1 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {τ T : ℝ} (hτ_def : τ = ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ))
    (hT_def : T = 2 * Real.pi / τ) (hτ : τ ≤ 3 / 10)
    (hf : IntegrableOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
      ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖)
      (Set.Ioo (35 / 100 : ℝ) (4 / (2 * Real.pi)))) :
    ∫ u in Set.Ioo (35 / 100 : ℝ) (4 / (2 * Real.pi)),
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤ (1 / 10000 : ℝ) * τ := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ1_pos : 0 < β3 + 1 := by linarith [one_le_integral_abs_cube hint hvar]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact div_pos hβ1_pos hsqn_pos
  have hT_pos : 0 < T := by rw [hT_def]; exact div_pos (by positivity) hτ_pos
  have hn_div_sq : (n : ℝ) / (β3 + 1) ^ 2 = 1 / τ ^ 2 := by
    rw [hτ_def, div_pow, Real.sq_sqrt hn_pos.le]; dsimp only [β3]
    field_simp [hn_pos.ne', hβ1_pos.ne']
  have hu1_gt : (35 / 100 : ℝ) < 4 / (2 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]; linarith [pi_lt_d4_rat]
  have hu1_lt1 : 4 / (2 * Real.pi) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [pi_gt_d4_rat]
  have hpt : ∀ u ∈ Set.Ioo (35 / 100 : ℝ) (4 / (2 * Real.pi)),
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤
        (94 / 100 : ℝ) * Real.exp (-((136 / 100 : ℝ) / τ ^ 2)) := fun u hu ↦ by
    have hu_pos : 0 < u := (by norm_num : (0 : ℝ) < 35 / 100).trans hu.1
    have hK : ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ 94 / 100 :=
      ((le_div_iff₀' hu_pos).mpr (mul_norm_prawitzComplexWeight_le_const
        ⟨hu_pos, hu.2.trans hu1_lt1⟩)).trans ((div_le_iff₀ hu_pos).mpr (by linarith [hu.1]))
    set v := 2 * Real.pi * u
    have hv_hi : v ≤ 4 := by
      dsimp [v]; linarith [(lt_div_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hu.2]
    have hcub := cstar_cubic_ge_on_sub1 (by dsimp [v]; nlinarith [pi_gt_d4_rat, hu.1]) hv_hi
    have hs_eq : T * u / Real.sqrt (n : ℝ) = v / (β3 + 1) := by
      rw [hT_def, hτ_def]; dsimp only [β3, v]; field_simp [hβ1_pos.ne', hsqn_pos.ne']
    have hsq_le : ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ 2 ≤
        1 - (272 / 100 : ℝ) / (β3 + 1) ^ 2 := by
      have hcs := norm_charFun_sq_le_cstar hint hmean hvar (by positivity : 0 ≤
        T * u / Real.sqrt (n : ℝ))
      rw [hs_eq] at hcs ⊢
      have hrew : 1 - (v / (β3 + 1)) ^ 2 + 2 * (9917 / 100000 : ℝ) * (β3 + 1) * (v / (β3 + 1)) ^ 3 =
          1 - v ^ 2 * (1 - 2 * (9917 / 100000 : ℝ) * v) / (β3 + 1) ^ 2 := by
        field_simp [hβ1_pos.ne']; ring
      rw [hrew] at hcs
      have := div_le_div_of_nonneg_right hcub (sq_nonneg (β3 + 1))
      linarith
    have hpow : ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤
        Real.exp (-((136 / 100 : ℝ) / τ ^ 2)) := by
      rw [norm_pow]; refine (norm_charFun_pow_le_of_sq_le hsq_le n).trans_eq ?_
      congr 1; rw [show (n : ℝ) * ((272 / 100 : ℝ) / (β3 + 1) ^ 2) / 2 =
        (136 / 100 : ℝ) * ((n : ℝ) / (β3 + 1) ^ 2) by ring, hn_div_sq]; ring
    exact mul_le_mul hK hpow (norm_nonneg _) (by norm_num)
  have hconst := setIntegral_mono_on hf (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    measurableSet_Ioo hpt
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hu1_gt.le] at hconst
  have hlen : 4 / (2 * Real.pi) - 35 / 100 ≤ 29 / 100 := by
    have : 4 / (2 * Real.pi) ≤ 4 / (2 * (31415 / 10000 : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith [pi_gt_d4_rat])
    linarith
  have hexp := exp_neg_div_sq_div_le (by norm_num : (0 : ℝ) < 136 / 100) hτ_pos hτ
  norm_num at hexp
  have hexp' : Real.exp (-((136 / 100 : ℝ) / τ ^ 2)) ≤ (1 / 3000 : ℝ) * τ := by
    rw [div_le_iff₀ hτ_pos] at hexp; linarith
  nlinarith [Real.exp_pos (-((136 / 100 : ℝ) / τ ^ 2))]

private lemma prawitz_I2_sub2 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {τ T : ℝ} (hτ_def : τ = ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ))
    (hT_def : T = 2 * Real.pi / τ) (hτ : τ ≤ 3 / 10)
    (hf : IntegrableOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
      ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖)
      (Set.Ioo (4 / (2 * Real.pi)) (75 / 100 : ℝ))) :
    ∫ u in Set.Ioo (4 / (2 * Real.pi)) (75 / 100 : ℝ),
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤ (1 / 10000 : ℝ) * τ := by
  have hβ1_pos : 0 < (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 := by linarith [one_le_integral_abs_cube hint hvar]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact div_pos hβ1_pos (Real.sqrt_pos.mpr hn_pos)
  have hu1_lo : (636 / 1000 : ℝ) ≤ 4 / (2 * Real.pi) := by
    rw [le_div_iff₀ (by positivity)]; linarith [pi_lt_d4_rat]
  have hu1_lt : 4 / (2 * Real.pi) < 75 / 100 := by
    rw [div_lt_iff₀ (by positivity)]; linarith [pi_gt_d4_rat]
  have hpt : ∀ u ∈ Set.Ioo (4 / (2 * Real.pi)) (75 / 100 : ℝ),
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤
        (44 / 100 : ℝ) * Real.exp (-(1 / τ ^ 2)) := fun u hu ↦ by
    have hu1 : 4 / (2 * Real.pi) < u := hu.1
    have hu2 : u < 75 / 100 := hu.2
    have hK : ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ 44 / 100 := by
      have := norm_prawitzComplexWeight_le_of_ge_half (u := u) ⟨by linarith, by linarith⟩
      linarith
    have hv_mem : 2 * Real.pi * u ∈ Set.Icc (4 : ℝ) (2 * Real.pi) :=
      ⟨by linarith [(div_lt_iff₀' (by positivity : (0 : ℝ) < 2 * Real.pi)).mp hu1],
       by nlinarith [Real.pi_pos]⟩
    have hcos_le : Real.cos (2 * Real.pi * u) ≤ 0 :=
      Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [hv_mem.1, pi_lt_d4_rat])
        (by nlinarith [Real.pi_pos])
    have hpow := norm_charFun_pow_le_of_cos_env hn hint hmean hvar hτ_def hT_def (by linarith)
      hv_mem (c := 1) (by linarith)
    exact mul_le_mul hK hpow (norm_nonneg _) (by norm_num)
  have hconst := setIntegral_mono_on hf (integrableOn_const (hs := measure_Ioo_lt_top.ne))
    measurableSet_Ioo hpt
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioo_of_le hu1_lt.le] at hconst
  have hexp := exp_neg_div_sq_div_le (by norm_num : (0 : ℝ) < 1) hτ_pos hτ
  norm_num at hexp
  have hexp' : Real.exp (-(1 / τ ^ 2)) ≤ (15 / 10000 : ℝ) * τ := by
    rw [div_le_iff₀ hτ_pos] at hexp; rw [one_div]; linarith
  nlinarith [Real.exp_pos (-(1 / τ ^ 2))]

private lemma prawitz_I2_sub3 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {τ T : ℝ} (hτ_def : τ = ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ))
    (hT_def : T = 2 * Real.pi / τ) (hτ : τ ≤ 3 / 10)
    (hf : IntegrableOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
      ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖)
      (Set.Ioo (75 / 100 : ℝ) (85 / 100))) :
    ∫ u in Set.Ioo (75 / 100 : ℝ) (85 / 100),
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤ (34 / 10000 : ℝ) * τ := by
  have hβ1_pos : 0 < (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 := by linarith [one_le_integral_abs_cube hint hvar]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact div_pos hβ1_pos (Real.sqrt_pos.mpr hn_pos)
  have hpt : ∀ u ∈ Set.Ioo (75 / 100 : ℝ) (85 / 100),
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤
        (12 / 10 : ℝ) * (1 - u) * Real.exp (-((41 / 100 : ℝ) / τ ^ 2)) := fun u hu ↦ by
    have hu1 : (75 / 100 : ℝ) < u := hu.1
    have hu2 : u < 85 / 100 := hu.2
    have hK := norm_prawitzComplexWeight_le_of_ge_half (u := u) ⟨by linarith, by linarith⟩
    have hv_mem : 2 * Real.pi * u ∈ Set.Icc (4 : ℝ) (2 * Real.pi) :=
      ⟨by nlinarith [pi_gt_d4_rat], by nlinarith [Real.pi_pos]⟩
    have hcos_le : Real.cos (2 * Real.pi * u) ≤ 59 / 100 := by
      rw [← Real.cos_two_pi_sub]
      have harg_ge : (942 / 1000 : ℝ) ≤ 2 * Real.pi - 2 * Real.pi * u := by
        nlinarith [pi_gt_d4_rat]
      have harg_le : 2 * Real.pi - 2 * Real.pi * u ≤ Real.pi := by nlinarith [Real.pi_pos]
      have hanti := Real.strictAntiOn_cos.antitoneOn
        ⟨by norm_num, by linarith [pi_gt_d4_rat]⟩ ⟨by linarith, harg_le⟩ harg_ge
      have htay := cos_le_one_sub_sq_div_two_add_pow_four_div_24 (942 / 1000 : ℝ)
      norm_num at htay; linarith
    have hpow := norm_charFun_pow_le_of_cos_env hn hint hmean hvar hτ_def hT_def (by linarith)
      hv_mem (c := 41 / 100) (by linarith)
    exact mul_le_mul hK hpow (norm_nonneg _) (by linarith)
  have hmono := setIntegral_mono_on hf
    ((by fun_prop : Continuous fun u : ℝ ↦
      (12 / 10 : ℝ) * (1 - u) * Real.exp (-((41 / 100 : ℝ) / τ ^ 2))
      ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    measurableSet_Ioo hpt
  have heval : ∫ u in Set.Ioo (75 / 100 : ℝ) (85 / 100), (12 / 10 : ℝ) * (1 - u) = 24 / 1000 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have hd : ∀ u ∈ Set.uIcc (75 / 100 : ℝ) (85 / 100),
        HasDerivAt (fun s : ℝ ↦ -(12 / 20 : ℝ) * (1 - s) ^ 2) ((12 / 10 : ℝ) * (1 - u)) u :=
      fun u _ ↦ ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).pow 2).const_mul
        (-(12 / 20 : ℝ))).congr_deriv (by dsimp; ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ ↦ (12 / 10 : ℝ) * (1 - u)).intervalIntegrable _ _)]
    norm_num
  rw [integral_mul_const, heval] at hmono
  have hexp := exp_neg_div_sq_div_le (by norm_num : (0 : ℝ) < 41 / 100) hτ_pos hτ
  norm_num at hexp
  have hexp' : Real.exp (-((41 / 100 : ℝ) / τ ^ 2)) ≤ (14 / 100 : ℝ) * τ := by
    rw [div_le_iff₀ hτ_pos] at hexp; linarith
  nlinarith

private lemma prawitz_I2_sub4 {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {τ T : ℝ} (hτ_def : τ = ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ))
    (hT_def : T = 2 * Real.pi / τ) (hτ : τ ≤ 3 / 10)
    (hf : IntegrableOn (fun u : ℝ ↦ ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
      ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖) (Set.Ioo (85 / 100 : ℝ) 1)) :
    ∫ u in Set.Ioo (85 / 100 : ℝ) 1,
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤ (84 / 10000 : ℝ) * τ := by
  have hβ1_pos : 0 < (∫ x : ℝ, |x| ^ 3 ∂μ) + 1 := by linarith [one_le_integral_abs_cube hint hvar]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact div_pos hβ1_pos (Real.sqrt_pos.mpr hn_pos)
  set C : ℝ := (1823 / 100 : ℝ) / τ ^ 2
  have hC_pos : 0 < C := by positivity
  have hpt : ∀ u ∈ Set.Ioo (85 / 100 : ℝ) 1,
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤
        (102 / 100 : ℝ) * ((1 - u) * Real.exp (-(C * (1 - u) ^ 2))) := fun u hu ↦ by
    have hu1 : (85 / 100 : ℝ) < u := hu.1
    have hu2 : u < 1 := hu.2
    have hK := norm_prawitzComplexWeight_le_of_ge_85 ⟨hu1.le, hu2⟩
    have hv_mem : 2 * Real.pi * u ∈ Set.Icc (4 : ℝ) (2 * Real.pi) :=
      ⟨by nlinarith [pi_gt_d4_rat], by nlinarith [Real.pi_pos]⟩
    set y := 2 * Real.pi * (1 - u)
    have hcos_le : (1823 / 100 : ℝ) * (1 - u) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * u) := by
      rw [show Real.cos (2 * Real.pi * u) = Real.cos y by
        rw [show y = 2 * Real.pi - 2 * Real.pi * u by dsimp [y]; ring, Real.cos_two_pi_sub]]
      have htay := cos_le_one_sub_sq_div_two_add_pow_four_div_24 y
      have hy_sq_le : y ^ 2 ≤ (95 / 100 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by dsimp [y]; nlinarith [Real.pi_pos])
          (by dsimp [y]; nlinarith [pi_lt_d4_rat]) 2
      have h1 : (462 / 1000 : ℝ) * y ^ 2 ≤ y ^ 2 / 2 - y ^ 4 / 24 := by
        have : y ^ 4 = y ^ 2 * y ^ 2 := by ring
        nlinarith [sq_nonneg y]
      have h2 : (1823 / 100 : ℝ) ≤ (462 / 1000 : ℝ) * (4 * Real.pi ^ 2) := by
        nlinarith [pi_gt_d4_rat]
      rw [show y ^ 2 = (4 * Real.pi ^ 2) * (1 - u) ^ 2 by dsimp [y]; ring] at h1
      nlinarith [sq_nonneg (1 - u)]
    have hpow : ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤
        Real.exp (-(C * (1 - u) ^ 2)) :=
      (norm_charFun_pow_le_of_cos_env hn hint hmean hvar hτ_def hT_def (by linarith) hv_mem
        hcos_le).trans_eq (by dsimp only [C]; congr 1; ring)
    exact (mul_le_mul hK hpow (norm_nonneg _) (by linarith)).trans_eq (by ring)
  have hmono := setIntegral_mono_on hf
    ((by fun_prop : Continuous fun u : ℝ ↦
      (102 / 100 : ℝ) * ((1 - u) * Real.exp (-(C * (1 - u) ^ 2)))
      ).continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self)
    measurableSet_Ioo hpt
  have heval : ∫ u in Set.Ioo (85 / 100 : ℝ) 1, (1 - u) * Real.exp (-(C * (1 - u) ^ 2)) =
      (1 - Real.exp (-(C * (1 - 85 / 100 : ℝ) ^ 2))) / (2 * C) := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by norm_num)]
    have hd : ∀ u ∈ Set.uIcc (85 / 100 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ Real.exp (-(C * (1 - s) ^ 2)) / (2 * C))
          ((1 - u) * Real.exp (-(C * (1 - u) ^ 2))) u := fun u _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(C * (1 - s) ^ 2)) (2 * C * (1 - u)) u :=
        (((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).pow 2).const_mul C).neg
          ).congr_deriv (by dsimp; ring)
      exact ((h1.exp).div_const (2 * C)).congr_deriv (by field_simp [hC_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((by fun_prop : Continuous fun u : ℝ ↦
        (1 - u) * Real.exp (-(C * (1 - u) ^ 2))).intervalIntegrable _ _)]
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      neg_zero, Real.exp_zero]; ring
  rw [integral_const_mul, heval] at hmono
  have hle1 : (1 - Real.exp (-(C * (1 - 85 / 100 : ℝ) ^ 2))) / (2 * C) ≤ 1 / (2 * C) :=
    div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(C * (1 - 85 / 100 : ℝ) ^ 2))])
      (by positivity)
  have hC_val : (102 / 100 : ℝ) * (1 / (2 * C)) = (102 / 3646 : ℝ) * τ ^ 2 := by
    dsimp only [C]; field_simp [hτ_pos.ne']; ring
  have hτ_sq : τ ^ 2 ≤ (3 / 10 : ℝ) * τ := by nlinarith
  nlinarith

private lemma prawitz_I2_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} (hn : 1 ≤ n) (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    {τ T : ℝ} (hτ_def : τ = ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ))
    (hT_def : T = 2 * Real.pi / τ) (hτ : τ ≤ 3 / 10) :
    ∫ u in Set.Ioo (35 / 100 : ℝ) 1,
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤ (120 / 10000 : ℝ) * τ := by
  have hu1_gt : (35 / 100 : ℝ) < 4 / (2 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]; linarith [pi_lt_d4_rat]
  have hu1_lt : 4 / (2 * Real.pi) < 75 / 100 := by
    rw [div_lt_iff₀ (by positivity)]; linarith [pi_gt_d4_rat]
  let f : ℝ → ℝ := fun u ↦
    ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖
  have hf_int : IntegrableOn f (Set.Ioo (35 / 100 : ℝ) 1) := by
    refine integrableOn_Ioo_of_aesm_bounded (C := 94 / 100)
      ((aestronglyMeasurable_norm_prawitzComplexWeight_Ioo
        (Set.Ioo_subset_Ioo_left (by norm_num))).mul (continuous_norm.measurable.comp
        ((stronglyMeasurable_charFun.measurable.comp
          ((measurable_const.mul measurable_id).div_const _)).pow_const n)).aestronglyMeasurable)
      fun u hu ↦ ?_
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    have hu_pos : 0 < u := (by norm_num : (0 : ℝ) < 35 / 100).trans hu.1
    have hK : ‖PrawitzSmoothing.prawitzComplexWeight u‖ ≤ 94 / 100 :=
      ((le_div_iff₀' hu_pos).mpr (mul_norm_prawitzComplexWeight_le_const ⟨hu_pos, hu.2⟩)).trans
        ((div_le_iff₀ hu_pos).mpr (by linarith [hu.1]))
    have hcf1 : ‖(charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n‖ ≤ 1 := by
      rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
    nlinarith [norm_nonneg (PrawitzSmoothing.prawitzComplexWeight u),
      norm_nonneg ((charFun μ (T * u / Real.sqrt (n : ℝ))) ^ n)]
  have h1 := setIntegral_Ioo_split hu1_gt (hu1_lt.trans (by norm_num)) hf_int
  have h2 := setIntegral_Ioo_split hu1_lt (by norm_num : (75 / 100 : ℝ) < 1)
    (hf_int.mono_set (Set.Ioo_subset_Ioo_left hu1_gt.le))
  have h3 := setIntegral_Ioo_split (by norm_num : (75 / 100 : ℝ) < 85 / 100)
    (by norm_num : (85 / 100 : ℝ) < 1)
    (hf_int.mono_set (Set.Ioo_subset_Ioo_left (hu1_gt.trans hu1_lt).le))
  have s1 := prawitz_I2_sub1 hn hint hmean hvar hτ_def hT_def hτ
    (hf_int.mono_set (Set.Ioo_subset_Ioo_right (hu1_lt.trans (by norm_num)).le))
  have s2 := prawitz_I2_sub2 hn hint hmean hvar hτ_def hT_def hτ
    (hf_int.mono_set (Set.Ioo_subset_Ioo hu1_gt.le (by norm_num)))
  have s3 := prawitz_I2_sub3 hn hint hmean hvar hτ_def hT_def hτ
    (hf_int.mono_set (Set.Ioo_subset_Ioo (by norm_num) (by norm_num)))
  have s4 := prawitz_I2_sub4 hn hint hmean hvar hτ_def hT_def hτ
    (hf_int.mono_set (Set.Ioo_subset_Ioo_left (by norm_num)))
  dsimp only [f] at h1 h2 h3
  linarith

private lemma prawitz_I3_bound {T : ℝ} (hT : 0 < T) :
    ∫ u in Set.Ioo (0 : ℝ) (35 / 100),
      ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
        Real.exp (-((T * u) ^ 2 / 2)) ≤
      (1995 / 10000 : ℝ) * (2 * Real.pi / T) := by
  have hint_lhs := integrableOn_norm_prawitzComplexWeight_sub_I_div_mul_exp T
    (u₀ := (35 / 100 : ℝ)) ⟨by norm_num, by norm_num⟩
  have hA : 0 < T ^ 2 / 2 := by positivity
  have hint_exp : IntegrableOn (fun u : ℝ ↦ Real.exp (-((T ^ 2 / 2) * u ^ 2))) (Set.Ioi 0) :=
    IntegrableOn.congr_fun (integrable_exp_neg_mul_sq hA).integrableOn
      (fun u _ ↦ by congr 1; ring) measurableSet_Ioi
  have h1 : ∫ u in Set.Ioo (0 : ℝ) (35 / 100),
      ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
        Real.exp (-((T * u) ^ 2 / 2)) ≤
      ∫ u in Set.Ioo (0 : ℝ) (35 / 100), Real.exp (-((T ^ 2 / 2) * u ^ 2)) :=
    setIntegral_mono_on hint_lhs (hint_exp.mono_set Set.Ioo_subset_Ioi_self) measurableSet_Ioo
      fun u hu ↦ by
        have hK := norm_prawitzComplexWeight_sub_I_div_le_one ⟨hu.1, hu.2.trans (by norm_num)⟩
        rw [show (T * u) ^ 2 / 2 = (T ^ 2 / 2) * u ^ 2 by ring]
        nlinarith [Real.exp_pos (-((T ^ 2 / 2) * u ^ 2))]
  have h2 : ∫ u in Set.Ioo (0 : ℝ) (35 / 100), Real.exp (-((T ^ 2 / 2) * u ^ 2)) ≤
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-((T ^ 2 / 2) * u ^ 2)) :=
    setIntegral_mono_set hint_exp (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
      (Eventually.of_forall fun _ h ↦ h.1)
  have h3 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-((T ^ 2 / 2) * u ^ 2)) =
      (1 / Real.sqrt (8 * Real.pi)) * (2 * Real.pi / T) := by
    rw [setIntegral_exp_neg_mul_sq_Ioi_zero (T ^ 2 / 2),
      Real.sqrt_div (sq_nonneg T), Real.sqrt_sq hT.le,
      show Real.sqrt (8 * Real.pi) = 2 * Real.sqrt 2 * Real.sqrt Real.pi by
        rw [show (8 * Real.pi : ℝ) = (4 * 2) * Real.pi by ring,
          Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
          show Real.sqrt 4 = 2 by rw [show (4 : ℝ) =
            2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]]
    have hsp : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    field_simp [hT.ne', hsp, hs2]
    rw [Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt two_pos.le]; ring
  refine (h1.trans h2).trans ?_
  rw [h3]; exact mul_le_mul_of_nonneg_right inv_sqrt_eight_pi_le (by positivity)

private lemma prawitz_I4_bound {τ T : ℝ} (hτ0 : 0 < τ) (hτ : τ ≤ 3 / 10)
    (hT_def : T = 2 * Real.pi / τ) :
    ∫ u in Set.Ioi (35 / 100 : ℝ),
      (1 / (Real.pi * u)) * Real.exp (-((T * u) ^ 2 / 2)) ≤ (1 / 10000 : ℝ) * τ := by
  have hT_pos : 0 < T := by rw [hT_def]; exact div_pos (by positivity) hτ0
  have hrew : ∫ u in Set.Ioi (35 / 100 : ℝ),
      (1 / (Real.pi * u)) * Real.exp (-((T * u) ^ 2 / 2)) =
      (1 / Real.pi) *
        ∫ u in Set.Ioi (35 / 100 : ℝ), (1 / u) * Real.exp (-((T ^ 2 / 2) * u ^ 2)) := by
    rw [← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [show (T * u) ^ 2 / 2 = (T ^ 2 / 2) * u ^ 2 by ring]; ring
  rw [hrew]
  have htail := setIntegral_inv_mul_exp_neg_Ioi_le (A := T ^ 2 / 2) (x := 35 / 100)
    (by positivity) (by norm_num)
  have hTu0 : (219 / 100 : ℝ) / τ ≤ T * (35 / 100) := by
    rw [hT_def, div_le_iff₀ hτ0]
    have : (2 * Real.pi / τ * (35 / 100)) * τ = 2 * Real.pi * (35 / 100) := by field_simp [hτ0.ne']
    rw [this]; linarith [pi_gt_d4_rat]
  have hsq_ge : (239 / 100 : ℝ) / τ ^ 2 ≤ (T ^ 2 / 2) * (35 / 100) ^ 2 := by
    have h1 := pow_le_pow_left₀ (by positivity) hTu0 2; rw [div_pow] at h1
    have h2 : (T * (35 / 100)) ^ 2 / 2 = (T ^ 2 / 2) * (35 / 100 : ℝ) ^ 2 := by ring
    have h3 : (239 / 100 : ℝ) / τ ^ 2 ≤ ((219 / 100 : ℝ) ^ 2 / 2) / τ ^ 2 :=
      div_le_div_of_nonneg_right (by norm_num) (sq_nonneg τ)
    have h4 : ((219 / 100 : ℝ) ^ 2 / 2) / τ ^ 2 = ((219 / 100 : ℝ) ^ 2 / τ ^ 2) / 2 := by ring
    linarith [h2]
  have hden_ge : (100 : ℝ) ≤ Real.pi * (2 * (T ^ 2 / 2) * (35 / 100) ^ 2) := by
    have h1 : (239 / 100 : ℝ) / (3 / 10) ^ 2 ≤ (239 / 100 : ℝ) / τ ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hτ0) (pow_le_pow_left₀ hτ0.le hτ 2)
    nlinarith [pi_gt_d4_rat]
  have hstep : (1 / Real.pi) *
      (Real.exp (-((T ^ 2 / 2) * (35 / 100) ^ 2)) / (2 * (T ^ 2 / 2) * (35 / 100) ^ 2)) ≤
      (1 / 100 : ℝ) * Real.exp (-((239 / 100 : ℝ) / τ ^ 2)) := by
    have hl : (1 / Real.pi) *
        (Real.exp (-((T ^ 2 / 2) * (35 / 100) ^ 2)) / (2 * (T ^ 2 / 2) * (35 / 100) ^ 2)) =
        Real.exp (-((T ^ 2 / 2) * (35 / 100) ^ 2)) /
          (Real.pi * (2 * (T ^ 2 / 2) * (35 / 100) ^ 2)) := by ring
    have hr : (1 / 100 : ℝ) * Real.exp (-((239 / 100 : ℝ) / τ ^ 2)) =
        Real.exp (-((239 / 100 : ℝ) / τ ^ 2)) / 100 := by ring
    rw [hl, hr]
    exact div_le_div₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr (neg_le_neg hsq_ge))
      (by norm_num) hden_ge
  have hexp := exp_neg_div_sq_div_le (by norm_num : (0 : ℝ) < 239 / 100) hτ0 hτ
  norm_num at hexp
  have hexp' : Real.exp (-((239 / 100 : ℝ) / τ ^ 2)) ≤ (1 / 100 : ℝ) * τ := by
    rw [div_le_iff₀ hτ0] at hexp; linarith
  calc (1 / Real.pi) *
        ∫ u in Set.Ioi (35 / 100 : ℝ), (1 / u) * Real.exp (-((T ^ 2 / 2) * u ^ 2))
      ≤ (1 / Real.pi) *
          (Real.exp (-((T ^ 2 / 2) * (35 / 100) ^ 2)) / (2 * (T ^ 2 / 2) * (35 / 100) ^ 2)) :=
        mul_le_mul_of_nonneg_left htail (by positivity)
    _ ≤ (1 / 100 : ℝ) * Real.exp (-((239 / 100 : ℝ) / τ ^ 2)) := hstep
    _ ≤ (1 / 10000 : ℝ) * τ := by linarith

/-! ### Part VI: Asymptotic Small-$\tau$ Regime -/

private lemma integrableOn_prawitz_M {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℕ} {T : ℝ} (hT : 0 < T) (k : ℕ) :
    IntegrableOn (fun u : ℝ ↦
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ * (T * u) ^ (k + 1) *
        (‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)))
      (Set.Ioo (0 : ℝ) (35 / 100)) :=
  integrableOn_Ioo_of_aesm_bounded (C := (3264 / 10000 : ℝ) * T * (T * (35 / 100)) ^ k * 2)
    (((aestronglyMeasurable_norm_prawitzComplexWeight_Ioo
      (Set.Ioo_subset_Ioo_right (by norm_num))).mul (by fun_prop)).mul
      (((continuous_norm.measurable.comp (stronglyMeasurable_charFun.measurable.comp
        ((measurable_const.mul measurable_id).div_const _))).pow_const _).add
          (by fun_prop)).aestronglyMeasurable)
    fun u hu ↦ by
      have hu0 : 0 ≤ u := hu.1.le
      have hTu0 : 0 ≤ T * u := mul_nonneg hT.le hu0
      rw [Real.norm_of_nonneg (by positivity)]
      have hK := mul_norm_prawitzComplexWeight_le_const ⟨hu.1, hu.2.trans (by norm_num)⟩
      have h1 : ‖PrawitzSmoothing.prawitzComplexWeight u‖ * (T * u) ^ (k + 1) ≤
          (3264 / 10000 : ℝ) * T * (T * (35 / 100)) ^ k := by
        rw [pow_succ, show ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ((T * u) ^ k * (T * u)) =
          (u * ‖PrawitzSmoothing.prawitzComplexWeight u‖) * T * (T * u) ^ k by ring]
        exact mul_le_mul (mul_le_mul_of_nonneg_right hK hT.le)
          (pow_le_pow_left₀ hTu0 (mul_le_mul_of_nonneg_left hu.2.le hT.le) k)
          (pow_nonneg hTu0 k) (by positivity)
      have h2 : ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1) ≤ 2 := by
        have ha : ‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) ≤ 1 :=
          pow_le_one₀ (norm_nonneg _) (norm_charFun_le_one _)
        have hb : Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1) ≤ 1 :=
          pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
        linarith
      exact mul_le_mul h1 h2 (by positivity) (by positivity)

private lemma norm_charFun_sub_exp_tele {μ ν : Measure ℝ}
    {n : ℕ} (hn : 1 ≤ n)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n) (t : ℝ) :
    ‖charFun ν t - Complex.exp (-((t : ℂ) ^ 2 / 2))‖ ≤
      ((n : ℝ) / 2) *
        (‖charFun μ (t / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
          Real.exp (-((t / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1)) *
        ‖charFun μ (t / Real.sqrt (n : ℝ)) -
          Complex.exp (-(((t / Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 / 2))‖ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set s : ℝ := t / Real.sqrt (n : ℝ)
  have hwn : Complex.exp (-((s : ℂ) ^ 2 / 2)) ^ n = Complex.exp (-((t : ℂ) ^ 2 / 2)) := by
    rw [← Complex.exp_natCast_mul]; congr 1
    have hsq : (s : ℂ) ^ 2 = (t : ℂ) ^ 2 / (n : ℂ) := by
      dsimp only [s]; push_cast; rw [div_pow]
      have : ((Real.sqrt (n : ℝ) : ℝ) : ℂ) ^ 2 = (n : ℂ) := by
        exact_mod_cast Real.sq_sqrt hn_pos.le
      rw [this]
    have hn_ne : (n : ℂ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    rw [hsq]; field_simp [hn_ne]
  have hnw : ‖Complex.exp (-((s : ℂ) ^ 2 / 2))‖ = Real.exp (-(s ^ 2 / 2)) := by
    rw [show -((s : ℂ) ^ 2 / 2) = ((-(s ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal]
  rw [hcf t, ← hwn, ← hnw]
  exact norm_pow_sub_pow_le_am (charFun μ s) (Complex.exp (-((s : ℂ) ^ 2 / 2))) hn

private lemma prawitz_I1_caseA_bound {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 1 ≤ n) (hn45 : 45 ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hν_int : Integrable (fun y : ℝ ↦ |y|) ν)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    {τ T ε lam : ℝ} (hτ_def : τ = ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ))
    (hT_def : T = 2 * Real.pi / τ) (hε_def : ε = (∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt (n : ℝ))
    (hlam_def : lam = 1 / (∫ x : ℝ, |x| ^ 3 ∂μ))
    (htau : τ ≤ 3 / 10) (hlam_A : lam ≤ 78 / 100) :
    ∫ u in Set.Ioo (0 : ℝ) (35 / 100),
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖charFun ν (T * u) - Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))‖ ≤
      ((1 / 12 : ℝ) * (111 / 100) + (3 / 128 : ℝ) * (11 / 1000) * (462 / 100)) * ε := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hβ3_pos : 0 < β3 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact div_pos (by linarith) hsqn_pos
  have hT_pos : 0 < T := by rw [hT_def]; exact div_pos (by positivity) hτ_pos
  have hε_pos : 0 < ε := by rw [hε_def]; exact div_pos hβ3_pos hsqn_pos
  have hlam_pos : 0 < lam := by rw [hlam_def]; exact one_div_pos.mpr hβ3_pos
  have hcoeff5 : (1 : ℝ) / (β3 ^ 2 * (n : ℝ)) ≤ 11 / 1000 := by
    have h1 : (1 : ℝ) / (β3 ^ 2 * (n : ℝ)) = τ ^ 2 * (lam ^ 2 / (1 + lam)) ^ 2 := by
      rw [hτ_def, hlam_def, div_pow, Real.sq_sqrt hn_pos.le]
      field_simp [hβ3_pos.ne', hn_pos.ne', (show 0 < 1 + 1 / β3 by positivity).ne']
    have hmono : lam ^ 2 / (1 + lam) ≤ (78 / 100 : ℝ) ^ 2 / (1 + 78 / 100) := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [sq_nonneg lam]
    have hmul := mul_le_mul (pow_le_pow_left₀ hτ_pos.le htau 2)
      (pow_le_pow_left₀ (by positivity) hmono 2) (by positivity) (by norm_num)
    rw [h1]; norm_num at hmul; linarith
  let M : ℕ → ℝ → ℝ := fun k u ↦
    ‖PrawitzSmoothing.prawitzComplexWeight u‖ * (T * u) ^ (k + 1) *
      (‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
        Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))
  have hM2_int : IntegrableOn (M 2) (Set.Ioo (0 : ℝ) (35 / 100)) := integrableOn_prawitz_M hT_pos 2
  have hM4_int : IntegrableOn (M 4) (Set.Ioo (0 : ℝ) (35 / 100)) := integrableOn_prawitz_M hT_pos 4
  have hI1_int := integrableOn_norm_prawitzComplexWeight_mul_charFun_sub_exp hν_int T
    (u₀ := (35 / 100 : ℝ)) ⟨by norm_num, by norm_num⟩
  set c2 : ℝ := (1 / 12 : ℝ) * ε
  set c4 : ℝ := (3 / 128 : ℝ) * (1 / (β3 ^ 2 * (n : ℝ))) * ε
  have hmono := setIntegral_mono_on hI1_int ((hM2_int.const_mul c2).add (hM4_int.const_mul c4))
    measurableSet_Ioo fun u hu ↦ by
      have hu0 : 0 ≤ u := hu.1.le
      have hK_nn : 0 ≤ ‖PrawitzSmoothing.prawitzComplexWeight u‖ := norm_nonneg _
      have hstep := norm_charFun_sub_exp_le_add_pow_five hint hmean hvar
        (by positivity : 0 ≤ T * u / Real.sqrt (n : ℝ))
      have hcomb := (mul_le_mul_of_nonneg_left (norm_charFun_sub_exp_tele hn hcf (T * u))
        hK_nn).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by positivity))
          hK_nn)
      refine hcomb.trans_eq ?_
      dsimp only [Pi.add_apply, M, c2, c4]; rw [hε_def]
      have hsqn3 : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [pow_succ, Real.sq_sqrt hn_pos.le]
      have hsqn5 : Real.sqrt (n : ℝ) ^ 5 = (n : ℝ) ^ 2 * Real.sqrt (n : ℝ) := by
        rw [show (5 : ℕ) = 2 * 2 + 1 by rfl, pow_succ, pow_mul, Real.sq_sqrt hn_pos.le]
      simp only [div_pow, hsqn3, hsqn5]
      have hβ3_ne : (∫ x : ℝ, |x| ^ 3 ∂μ) ≠ 0 := hβ3_pos.ne'
      field_simp [hn_pos.ne', hsqn_pos.ne', hβ3_ne]; ring
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hM2_int.const_mul c2) (hM4_int.const_mul c4),
    integral_const_mul, integral_const_mul] at hmono
  have hM2_le : ∫ u in Set.Ioo (0 : ℝ) (35 / 100), M 2 u ≤ 111 / 100 :=
    (prawitz_I1_weighted_pow_le hn45 hint hmean hvar hτ_def hT_def htau 2).trans moment_C2_bound
  have hM4_le : ∫ u in Set.Ioo (0 : ℝ) (35 / 100), M 4 u ≤ 462 / 100 :=
    (prawitz_I1_weighted_pow_le hn45 hint hmean hvar hτ_def hT_def htau 4).trans moment_C4_bound
  have hM4_nn : 0 ≤ ∫ u in Set.Ioo (0 : ℝ) (35 / 100), M 4 u :=
    setIntegral_nonneg measurableSet_Ioo fun u hu ↦
      mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg hT_pos.le hu.1.le) _))
        (by positivity)
  have h2a := mul_le_mul hcoeff5 hM4_le hM4_nn (by norm_num)
  dsimp only [c2, c4] at hmono; nlinarith

private lemma prawitz_I1_caseB_bound {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {n : ℕ} (hn : 1 ≤ n) (hn45 : 45 ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hν_int : Integrable (fun y : ℝ ↦ |y|) ν)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    {τ T ε lam : ℝ} (hτ_def : τ = ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ))
    (hT_def : T = 2 * Real.pi / τ) (hε_def : ε = (∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt (n : ℝ))
    (hlam_def : lam = 1 / (∫ x : ℝ, |x| ^ 3 ∂μ)) (htau : τ ≤ 3 / 10) :
    ∫ u in Set.Ioo (0 : ℝ) (35 / 100),
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ *
        ‖charFun ν (T * u) - Complex.exp (-(((T * u : ℝ) : ℂ) ^ 2 / 2))‖ ≤
      ((1 / 12 : ℝ) * (65 / 200 + 3 * (1 - lam) / (130 / 100)) * (111 / 100) +
        (1 / 24 : ℝ) * (15 / 100) * (204 / 100)) * ε := by
  set β3 := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hβ3_pos : 0 < β3 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hτ_pos : 0 < τ := by rw [hτ_def]; exact div_pos (by linarith) hsqn_pos
  have hT_pos : 0 < T := by rw [hT_def]; exact div_pos (by positivity) hτ_pos
  have hε_pos : 0 < ε := by rw [hε_def]; exact div_pos hβ3_pos hsqn_pos
  have hlam_pos : 0 < lam := by rw [hlam_def]; exact one_div_pos.mpr hβ3_pos
  have hlam_le : lam ≤ 1 := by rw [hlam_def]; exact div_le_one_of_le₀ hβ3 hβ3_pos.le
  have hrad : Real.sqrt ((β3 - 1) * (2 * β3 + 1)) / β3 ≤
      65 / 200 + 3 * (1 - lam) / (130 / 100) := by
    have hsq_eq : ((β3 - 1) * (2 * β3 + 1)) / β3 ^ 2 = (1 - lam) * (2 + lam) := by
      rw [hlam_def]; field_simp [hβ3_pos.ne']
    have h1 : Real.sqrt ((β3 - 1) * (2 * β3 + 1)) / β3 =
        Real.sqrt (((β3 - 1) * (2 * β3 + 1)) / β3 ^ 2) := by
      rw [Real.sqrt_div (by nlinarith), Real.sqrt_sq hβ3_pos.le]
    rw [h1, hsq_eq]
    refine (Real.sqrt_le_sqrt (by nlinarith : (1 - lam) * (2 + lam) ≤ 3 * (1 - lam))).trans ?_
    exact Real.sqrt_le_iff.mpr ⟨by linarith,
      by nlinarith [sq_nonneg (65 / 200 - 3 * (1 - lam) / (130 / 100))]⟩
  have hcoeff4 : (1 : ℝ) / (β3 * Real.sqrt (n : ℝ)) ≤ 15 / 100 := by
    have h1 : (1 : ℝ) / (β3 * Real.sqrt (n : ℝ)) = (lam ^ 2 / (1 + lam)) * τ := by
      rw [hlam_def, hτ_def]; field_simp [hβ3_pos.ne', hsqn_pos.ne']
    have h2 : lam ^ 2 / (1 + lam) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith [sq_nonneg (1 - lam)]
    rw [h1]; nlinarith [mul_le_mul h2 htau hτ_pos.le (by norm_num)]
  let M : ℕ → ℝ → ℝ := fun k u ↦
    ‖PrawitzSmoothing.prawitzComplexWeight u‖ * (T * u) ^ (k + 1) *
      (‖charFun μ (T * u / Real.sqrt (n : ℝ))‖ ^ (n - 1) +
        Real.exp (-((T * u / Real.sqrt (n : ℝ)) ^ 2 / 2)) ^ (n - 1))
  have hM2_int : IntegrableOn (M 2) (Set.Ioo (0 : ℝ) (35 / 100)) := integrableOn_prawitz_M hT_pos 2
  have hM3_int : IntegrableOn (M 3) (Set.Ioo (0 : ℝ) (35 / 100)) := integrableOn_prawitz_M hT_pos 3
  have hI1_int := integrableOn_norm_prawitzComplexWeight_mul_charFun_sub_exp hν_int T
    (u₀ := (35 / 100 : ℝ)) ⟨by norm_num, by norm_num⟩
  set c2 : ℝ := (1 / 12 : ℝ) * (Real.sqrt ((β3 - 1) * (2 * β3 + 1)) / β3) * ε
  set c3 : ℝ := (1 / 24 : ℝ) * (1 / (β3 * Real.sqrt (n : ℝ))) * ε
  have hmono := setIntegral_mono_on hI1_int ((hM2_int.const_mul c2).add (hM3_int.const_mul c3))
    measurableSet_Ioo fun u hu ↦ by
      have hu0 : 0 ≤ u := hu.1.le
      have hK_nn : 0 ≤ ‖PrawitzSmoothing.prawitzComplexWeight u‖ := norm_nonneg _
      have hstep := norm_charFun_sub_exp_le_rademacher hint hmean hvar
        (by positivity : 0 ≤ T * u / Real.sqrt (n : ℝ))
      have hcomb := (mul_le_mul_of_nonneg_left (norm_charFun_sub_exp_tele hn hcf (T * u))
        hK_nn).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep (by positivity))
          hK_nn)
      refine hcomb.trans_eq ?_
      dsimp only [Pi.add_apply, M, c2, c3]; rw [hε_def]
      have hsqn3 : Real.sqrt (n : ℝ) ^ 3 = (n : ℝ) * Real.sqrt (n : ℝ) := by
        rw [pow_succ, Real.sq_sqrt hn_pos.le]
      have hsqn4 : Real.sqrt (n : ℝ) ^ 4 = (n : ℝ) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hn_pos.le]
      simp only [div_pow, hsqn3, hsqn4]
      have hβ3_ne : (∫ x : ℝ, |x| ^ 3 ∂μ) ≠ 0 := hβ3_pos.ne'
      field_simp [hn_pos.ne', hsqn_pos.ne', hβ3_ne]
      dsimp only [β3]; ring_nf; rw [Real.sq_sqrt hn_pos.le]
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hM2_int.const_mul c2) (hM3_int.const_mul c3),
    integral_const_mul, integral_const_mul] at hmono
  have hM2_le : ∫ u in Set.Ioo (0 : ℝ) (35 / 100), M 2 u ≤ 111 / 100 :=
    (prawitz_I1_weighted_pow_le hn45 hint hmean hvar hτ_def hT_def htau 2).trans moment_C2_bound
  have hM3_le : ∫ u in Set.Ioo (0 : ℝ) (35 / 100), M 3 u ≤ 204 / 100 :=
    (prawitz_I1_weighted_pow_le hn45 hint hmean hvar hτ_def hT_def htau 3).trans moment_C3_bound
  have hM_nn : ∀ k, 0 ≤ ∫ u in Set.Ioo (0 : ℝ) (35 / 100), M k u := fun k ↦
    setIntegral_nonneg measurableSet_Ioo fun u hu ↦
      mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg hT_pos.le hu.1.le) _))
        (by positivity)
  have h1a := mul_le_mul hrad hM2_le (hM_nn 2) (by linarith)
  have h2a := mul_le_mul hcoeff4 hM3_le (hM_nn 3) (by norm_num)
  dsimp only [c2, c3] at hmono
  have h1 : (1 / 12 : ℝ) * (Real.sqrt ((β3 - 1) * (2 * β3 + 1)) / β3) * ε *
      (∫ u in Set.Ioo (0 : ℝ) (35 / 100), M 2 u) ≤
      (1 / 12 : ℝ) * (65 / 200 + 3 * (1 - lam) / (130 / 100)) * (111 / 100) * ε := by nlinarith
  have h2 : (1 / 24 : ℝ) * (1 / (β3 * Real.sqrt (n : ℝ))) * ε *
      (∫ u in Set.Ioo (0 : ℝ) (35 / 100), M 3 u) ≤
      (1 / 24 : ℝ) * (15 / 100) * (204 / 100) * ε := by nlinarith
  linarith

/-- **Shevtsova's Berry–Esseen bound in the asymptotic small-`τ` regime**: if `μ` is a zero-mean,
unit-variance Borel probability measure on `ℝ` with finite third absolute moment
`β₃ = ∫ x, |x| ^ 3 ∂μ`, `ν` is a Borel probability measure with finite first absolute moment whose
characteristic function satisfies `charFun ν t = (charFun μ (t / √n)) ^ n` for all `t : ℝ` with
`1 ≤ n`, and `τ = (β₃ + 1) / √n ≤ 3 / 10`, then for every `x : ℝ`,
`|cdf ν x - cdf (gaussianReal 0 1) x| ≤ (4748 / 10000) * β₃ / √n`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_shevtsova_of_tau_le
    {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {n : ℕ} (hn : 1 ≤ n)
    (hint : Integrable (fun x : ℝ ↦ |x| ^ 3) μ)
    (hmean : ∫ x : ℝ, x ∂μ = 0) (hvar : ∫ x : ℝ, x ^ 2 ∂μ = 1)
    (hν_int : Integrable (fun y : ℝ ↦ |y|) ν)
    (hcf : ∀ t : ℝ, charFun ν t = (charFun μ (t / Real.sqrt (n : ℝ))) ^ n)
    (htau : ((∫ x : ℝ, |x| ^ 3 ∂μ) + 1) / Real.sqrt (n : ℝ) ≤ 3 / 10) (x : ℝ) :
    |cdf ν x - cdf (gaussianReal 0 1) x| ≤
      (4748 / 10000 : ℝ) * (∫ x : ℝ, |x| ^ 3 ∂μ) / Real.sqrt (n : ℝ) := by
  set β3 : ℝ := ∫ x : ℝ, |x| ^ 3 ∂μ
  have hβ3 : 1 ≤ β3 := one_le_integral_abs_cube hint hvar
  have hβ3_pos : 0 < β3 := by linarith
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hsqn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  set τ : ℝ := (β3 + 1) / Real.sqrt (n : ℝ)
  have hτ_pos : 0 < τ := div_pos (by linarith) hsqn_pos
  have hn45 : 45 ≤ n := by
    have hsqn_ge : (20 / 3 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      have h2 : 2 / Real.sqrt (n : ℝ) ≤ 3 / 10 :=
        (div_le_div_of_nonneg_right (by linarith) hsqn_pos.le).trans htau
      rw [div_le_iff₀ hsqn_pos] at h2; linarith
    have hn_ge : (400 / 9 : ℝ) ≤ (n : ℝ) := by
      have := pow_le_pow_left₀ (by norm_num) hsqn_ge 2
      rw [Real.sq_sqrt hn_pos.le] at this; linarith
    by_contra hlt; push Not at hlt
    have : (n : ℝ) ≤ 44 := by exact_mod_cast (by omega : n ≤ 44)
    linarith
  set lam : ℝ := 1 / β3
  set ε : ℝ := β3 / Real.sqrt (n : ℝ)
  have hε_pos : 0 < ε := div_pos hβ3_pos hsqn_pos
  have hτ_eq : τ = (1 + lam) * ε := by
    dsimp only [τ, lam, ε]; field_simp [hβ3_pos.ne', hsqn_pos.ne']
  set T : ℝ := 2 * Real.pi / τ
  have hT_pos : 0 < T := div_pos (by positivity) hτ_pos
  have hsplit := abs_cdf_sub_cdf_gaussianReal_le_prawitz_split hν_int hT_pos
    (u₀ := (35 / 100 : ℝ)) ⟨by norm_num, by norm_num⟩ x
  have hI2 : ∫ u in Set.Ioo (35 / 100 : ℝ) 1,
      ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖charFun ν (T * u)‖ ≤ (120 / 10000 : ℝ) * τ := by
    rw [setIntegral_congr_fun measurableSet_Ioo fun u _ ↦ by rw [hcf (T * u)]]
    exact prawitz_I2_bound hn hint hmean hvar (τ := τ) (T := T) rfl rfl htau
  have hI3 : ∫ u in Set.Ioo (0 : ℝ) (35 / 100),
      ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
        Real.exp (-((T * u) ^ 2 / 2)) ≤ (1995 / 10000 : ℝ) * τ := by
    refine (prawitz_I3_bound hT_pos).trans_eq ?_
    dsimp only [T]; field_simp [Real.pi_pos.ne', hτ_pos.ne']
  have hI4 := prawitz_I4_bound hτ_pos htau (T := T) rfl
  have htail_sum :
      (∫ u in Set.Ioo (35 / 100 : ℝ) 1,
        ‖PrawitzSmoothing.prawitzComplexWeight u‖ * ‖charFun ν (T * u)‖) +
      (∫ u in Set.Ioo (0 : ℝ) (35 / 100),
        ‖PrawitzSmoothing.prawitzComplexWeight u - Complex.I / ((Real.pi * u : ℝ) : ℂ)‖ *
          Real.exp (-((T * u) ^ 2 / 2))) +
      (∫ u in Set.Ioi (35 / 100 : ℝ),
        (1 / (Real.pi * u)) * Real.exp (-((T * u) ^ 2 / 2))) ≤
      (2116 / 10000 : ℝ) * (1 + lam) * ε := by
    rw [mul_assoc, ← hτ_eq]; linarith
  rw [show (4748 / 10000 : ℝ) * β3 / Real.sqrt (n : ℝ) = (4748 / 10000 : ℝ) * ε by
    dsimp only [ε]; ring]
  rcases le_or_gt lam (78 / 100 : ℝ) with hlam_A | hlam_B
  · have hI1 := prawitz_I1_caseA_bound hn hn45 hint hmean hvar hν_int hcf
      (τ := τ) (T := T) (ε := ε) (lam := lam) rfl rfl rfl rfl htau hlam_A
    have hmul : ((1 / 12 : ℝ) * (111 / 100) + (3 / 128 : ℝ) * (11 / 1000) * (462 / 100) +
        (2116 / 10000 : ℝ) * (1 + lam)) * ε ≤ (4748 / 10000 : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
    linarith [hsplit, hI1, htail_sum, hmul]
  · have hI1 := prawitz_I1_caseB_bound hn hn45 hint hmean hvar hν_int hcf
      (τ := τ) (T := T) (ε := ε) (lam := lam) rfl rfl rfl rfl htau
    have hmul : ((1 / 12 : ℝ) * (65 / 200 + 3 * (1 - lam) / (130 / 100)) * (111 / 100) +
        (1 / 24 : ℝ) * (15 / 100) * (204 / 100) + (2116 / 10000 : ℝ) * (1 + lam)) * ε ≤
        (4748 / 10000 : ℝ) * ε :=
      mul_le_mul_of_nonneg_right (by linarith) hε_pos.le
    linarith [hsplit, hI1, htail_sum, hmul]

end PaperLib.Probability.CentralLimitTheorem.BerryEsseen
