module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.AfeContour
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.FixedLogExp

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Rational Approximate Functional Equation for Hardy's $Z$-Function

This module proves an explicit, completely elementary-to-evaluate rational approximate functional
equation for Hardy's $Z$-function $Z(t)$ for $t \ge 100$, combining the Mellin–Barnes contour
expansion from `AfeContour` with the rational Mellin moments of `MellinCosh` and the uniform
Stirling–Gamma approximation of `GammaRatioAfe`.

For each $n \ge 1$, the rational cutoff weight is
$$p_n(t) = \frac{t^2}{t^2 + 4\pi^2 n^4}, \qquad
  q_n(t) = \frac{p_n(t)(1 - p_n(t))(8 p_n(t) - 3)}{t},$$
giving the finite approximation
$$\mathrm{ratAfe4}(N, t, \theta) = 2 \sum_{n=1}^{N}
  \frac{p_n(t)\cos(\theta - t\log n) - q_n(t)\sin(\theta - t\log n)}{\sqrt{n}}.$$

## Main results

- `Nat.ExplicitPrimeAbundancy.abs_hardyZ_sub_ratAfe_theta_le`: for $N \ge 1$ and $t \ge 100$,
  $|Z(t) - \mathrm{ratAfe4}(N, t, \vartheta(t))| \le 110 / t^{3/2} + t^2 / (60 N^{7/2})$.
- `Nat.ExplicitPrimeAbundancy.abs_hardyZ_sub_ratAfe_le`: same bound with an arbitrary
  approximation $\theta$ to $\vartheta(t)$, incurring an additional error
  $\frac{21}{10} N |\theta - \vartheta(t)|$.
-/

@[expose] public section

open Complex Real Filter Topology MeasureTheory
open PaperLib.NumberTheory.ApproxFunctionalEq

namespace Nat.ExplicitPrimeAbundancy

/-! ### Rational Approximate Functional Equation Definitions -/

/-- Rational cutoff weight $p_n(t) = t^2 / (t^2 + 4\pi^2 n^4)$ for the fourth-order rational
approximate functional equation. -/
noncomputable def ratAfeP (t : ℝ) (n : ℕ) : ℝ :=
  t ^ 2 / (t ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 4)

/-- Definitional equation for `ratAfeP`. -/
theorem ratAfeP_def (t : ℝ) (n : ℕ) :
    ratAfeP t n = t ^ 2 / (t ^ 2 + 4 * Real.pi ^ 2 * (n : ℝ) ^ 4) := rfl

/-- Complex smoothing weight $p_n(t) + i q_n(t)$ appearing in the rational approximate functional
equation. -/
noncomputable def ratAfeWeight4 (t : ℝ) (n : ℕ) : ℂ :=
  let p := ratAfeP t n
  (p : ℂ) + ((p * (1 - p) * (8 * p - 3) / t : ℝ) : ℂ) * I

/-- Definitional equation for `ratAfeWeight4`. -/
theorem ratAfeWeight4_def (t : ℝ) (n : ℕ) :
    ratAfeWeight4 t n =
      (ratAfeP t n : ℂ) +
        ((ratAfeP t n * (1 - ratAfeP t n) * (8 * ratAfeP t n - 3) / t : ℝ) : ℂ) * I := rfl

/-- Single summand of the fourth-order rational approximate functional equation at height $t$
and phase $\theta$. -/
noncomputable def ratAfeTerm4 (t θ : ℝ) (n : ℕ) : ℝ :=
  let p := ratAfeP t n
  let q := p * (1 - p) * (8 * p - 3) / t
  (p * Real.cos (θ - t * Real.log n) - q * Real.sin (θ - t * Real.log n)) / Real.sqrt n

/-- Definitional equation for `ratAfeTerm4`. -/
theorem ratAfeTerm4_def (t θ : ℝ) (n : ℕ) :
    ratAfeTerm4 t θ n =
      (ratAfeP t n * Real.cos (θ - t * Real.log n) -
        (ratAfeP t n * (1 - ratAfeP t n) * (8 * ratAfeP t n - 3) / t) *
          Real.sin (θ - t * Real.log n)) / Real.sqrt n := rfl

/-- Finite rational approximate functional equation sum of length $N$ at height $t$ and
phase $\theta$. -/
noncomputable def ratAfe4 (N : ℕ) (t θ : ℝ) : ℝ :=
  2 * ∑ n ∈ Finset.Icc 1 N, ratAfeTerm4 t θ n

/-- Definitional equation for `ratAfe4`. -/
theorem ratAfe4_def (N : ℕ) (t θ : ℝ) :
    ratAfe4 N t θ = 2 * ∑ n ∈ Finset.Icc 1 N, ratAfeTerm4 t θ n := rfl

/-- Evaluation of `ratAfeP` at height `t = 0`. -/
@[simp] theorem ratAfeP_zero_left (n : ℕ) : ratAfeP 0 n = 0 := by
  simp [ratAfeP_def]

/-- Evaluation of `ratAfe4` with zero terms. -/
@[simp] theorem ratAfe4_zero (t θ : ℝ) : ratAfe4 0 t θ = 0 := by
  simp [ratAfe4_def]

/-! ### Weight Moment Identities and Error Integral Bounds -/

private lemma ratAfeP_eq_inv_one_add {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    ratAfeP t n = 1 / (1 + (Real.sqrt (t / (2 * Real.pi)) / (n : ℝ)) ^ (-4 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hu_pos : 0 < Real.sqrt (t / (2 * Real.pi)) / (n : ℝ) := by positivity
  have hrpow : (Real.sqrt (t / (2 * Real.pi)) / (n : ℝ)) ^ (-4 : ℝ) =
      4 * Real.pi ^ 2 * (n : ℝ) ^ 4 / t ^ 2 := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hu_pos.le, Real.rpow_natCast,
      div_pow, inv_div]
    have hsq4 : Real.sqrt (t / (2 * Real.pi)) ^ 4 = (t / (2 * Real.pi)) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity)]
    rw [hsq4]
    field_simp [ht.ne', Real.pi_pos.ne']
    ring
  rw [ratAfeP_def, hrpow]
  field_simp [ht.ne']

private lemma norm_ofReal_cpow_one_add_mul_I {u : ℝ} (hu : 0 < u) (v : ℝ) :
    ‖(u : ℂ) ^ (1 + (v : ℂ) * I)‖ = u := by
  rw [Complex.norm_cpow_eq_rpow_re_of_pos hu]
  simp

private lemma continuous_mellinKernel4_line :
    Continuous (fun v : ℝ ↦ mellinKernel4 (1 + (v : ℂ) * I)) := by
  refine continuous_iff_continuousAt.mpr fun v ↦ ?_
  have hne := sin_pi_div_four_ne_zero_of_abs_re_lt_two (w := 1 + (v : ℂ) * I)
    (by simp) (fun h0 ↦ by have := congrArg Complex.re h0; simp at this)
  have hfun : (fun x : ℝ ↦ mellinKernel4 (1 + (x : ℂ) * I)) =
      fun x : ℝ ↦ ((Real.pi / 4 : ℝ) : ℂ) /
        Complex.sin (((Real.pi / 4 : ℝ) : ℂ) * (1 + (x : ℂ) * I)) := by
    funext x; exact mellinKernel4_def _
  rw [hfun]
  exact ContinuousAt.div continuousAt_const
    (Complex.continuous_sin.comp (by fun_prop : Continuous fun x : ℝ ↦
      ((Real.pi / 4 : ℝ) : ℂ) * (1 + (x : ℂ) * I))).continuousAt hne

private lemma integrable_pow_cpow_mellinKernel4 {u : ℝ} (hu : 0 < u) (k : ℕ) :
    Integrable (fun v : ℝ ↦ (1 + (v : ℂ) * I) ^ k * (u : ℂ) ^ (1 + (v : ℂ) * I) *
      mellinKernel4 (1 + (v : ℂ) * I)) volume := by
  have ha : (0 : ℝ) < Real.pi / 4 := by positivity
  have hcont : Continuous (fun v : ℝ ↦ (1 + (v : ℂ) * I) ^ k * (u : ℂ) ^ (1 + (v : ℂ) * I) *
      mellinKernel4 (1 + (v : ℂ) * I)) := by
    have h1 : Continuous (fun v : ℝ ↦ (1 + (v : ℂ) * I) ^ k) := by fun_prop
    have h2 : Continuous (fun v : ℝ ↦ (u : ℂ) ^ (1 + (v : ℂ) * I)) :=
      Continuous.const_cpow (by fun_prop) (Or.inl (Complex.ofReal_ne_zero.mpr hu.ne'))
    exact (h1.mul h2).mul continuous_mellinKernel4_line
  have hdom : Integrable (fun v : ℝ ↦
      ((Real.pi * Real.sqrt 2 / 2) * u * (2 : ℝ) ^ k) *
        (Real.exp (-(Real.pi / 4) * |v|) + |v| ^ k * Real.exp (-(Real.pi / 4) * |v|))) volume := by
    have h0 : Integrable (fun v : ℝ ↦ Real.exp (-(Real.pi / 4) * |v|)) volume :=
      (integrable_abs_pow_mul_exp_neg ha 0).congr (Filter.Eventually.of_forall fun v ↦ by simp)
    exact (h0.add (integrable_abs_pow_mul_exp_neg ha k)).const_mul _
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, norm_ofReal_cpow_one_add_mul_I hu]
  have hw : ‖(1 : ℂ) + (v : ℂ) * I‖ ≤ 1 + |v| :=
    (norm_add_le _ _).trans (by simp [Complex.norm_real, Real.norm_eq_abs])
  have hpow : (1 + |v|) ^ k ≤ (2 : ℝ) ^ k * (1 + |v| ^ k) := by
    by_cases hv1 : |v| ≤ 1
    · calc (1 + |v|) ^ k ≤ (2 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ ≤ (2 : ℝ) ^ k * (1 + |v| ^ k) := by
            have : (0 : ℝ) ≤ |v| ^ k := by positivity
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
    · push Not at hv1
      calc (1 + |v|) ^ k ≤ (2 * |v|) ^ k := pow_le_pow_left₀ (by positivity) (by linarith) k
        _ = (2 : ℝ) ^ k * |v| ^ k := mul_pow 2 |v| k
        _ ≤ (2 : ℝ) ^ k * (1 + |v| ^ k) := by
            nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  have hmk := norm_mellinKernel4_le v
  rw [show -(Real.pi * |v| / 4) = -(Real.pi / 4) * |v| by ring] at hmk
  calc ‖(1 : ℂ) + (v : ℂ) * I‖ ^ k * u * ‖mellinKernel4 (1 + (v : ℂ) * I)‖
      ≤ ((2 : ℝ) ^ k * (1 + |v| ^ k)) * u *
          ((Real.pi * Real.sqrt 2 / 2) * Real.exp (-(Real.pi / 4) * |v|)) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          ((pow_le_pow_left₀ (norm_nonneg _) hw k).trans hpow) hu.le)
          hmk (norm_nonneg _) (by positivity)
    _ = ((Real.pi * Real.sqrt 2 / 2) * u * (2 : ℝ) ^ k) *
          (Real.exp (-(Real.pi / 4) * |v|) + |v| ^ k * Real.exp (-(Real.pi / 4) * |v|)) := by
        ring

private lemma ratAfeWeight4_eq_mellin_integral {t : ℝ} (ht : 0 < t) {n : ℕ} (hn : 1 ≤ n) :
    let u : ℝ := Real.sqrt (t / (2 * Real.pi)) / (n : ℝ)
    ratAfeWeight4 t n =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ v : ℝ, (u : ℂ) ^ (1 + (v : ℂ) * I) *
          (1 + (I / (4 * (t : ℂ))) * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2)) *
          mellinKernel4 (1 + (v : ℂ) * I) := by
  intro u
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hu : 0 < u := by positivity
  have hi0 := integrable_pow_cpow_mellinKernel4 hu 0
  have hi1 := integrable_pow_cpow_mellinKernel4 hu 1
  have hi2 := integrable_pow_cpow_mellinKernel4 hu 2
  have hi0' : Integrable (fun v : ℝ ↦ (u : ℂ) ^ (1 + (v : ℂ) * I) *
      mellinKernel4 (1 + (v : ℂ) * I)) volume :=
    hi0.congr (Filter.Eventually.of_forall fun v ↦ by simp)
  have hi1' : Integrable (fun v : ℝ ↦ (1 + (v : ℂ) * I) * (u : ℂ) ^ (1 + (v : ℂ) * I) *
      mellinKernel4 (1 + (v : ℂ) * I)) volume :=
    hi1.congr (Filter.Eventually.of_forall fun v ↦ by simp)
  set c : ℂ := I / (4 * (t : ℂ))
  have hsub_int : Integrable (fun v : ℝ ↦
      (1 + (v : ℂ) * I) * (u : ℂ) ^ (1 + (v : ℂ) * I) * mellinKernel4 (1 + (v : ℂ) * I) -
      (1 + (v : ℂ) * I) ^ 2 * (u : ℂ) ^ (1 + (v : ℂ) * I) * mellinKernel4 (1 + (v : ℂ) * I))
      volume := hi1'.sub hi2
  have hcmul_int : Integrable (fun v : ℝ ↦
      c * ((1 + (v : ℂ) * I) * (u : ℂ) ^ (1 + (v : ℂ) * I) * mellinKernel4 (1 + (v : ℂ) * I) -
        (1 + (v : ℂ) * I) ^ 2 * (u : ℂ) ^ (1 + (v : ℂ) * I) * mellinKernel4 (1 + (v : ℂ) * I)))
      volume := hsub_int.const_mul c
  have hsplit : (fun v : ℝ ↦ (u : ℂ) ^ (1 + (v : ℂ) * I) *
        (1 + c * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2)) *
        mellinKernel4 (1 + (v : ℂ) * I)) =
      fun v : ℝ ↦ ((u : ℂ) ^ (1 + (v : ℂ) * I) * mellinKernel4 (1 + (v : ℂ) * I)) +
        c * ((1 + (v : ℂ) * I) * (u : ℂ) ^ (1 + (v : ℂ) * I) *
          mellinKernel4 (1 + (v : ℂ) * I) -
          (1 + (v : ℂ) * I) ^ 2 * (u : ℂ) ^ (1 + (v : ℂ) * I) *
            mellinKernel4 (1 + (v : ℂ) * I)) := by
    funext v; ring
  rw [hsplit, integral_add hi0' hcmul_int,
    integral_const_mul, integral_sub hi1' hi2, mul_add, mul_left_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹ c,
    mul_sub]
  rw [mellinSin4_moment0 hu, mellinSin4_moment1 hu, mellinSin4_moment2 hu]
  rw [ratAfeWeight4_def, ratAfeP_eq_inv_one_add ht hn]
  dsimp only [u, c]
  have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht.ne'
  push_cast
  field_simp [ht_ne]
  ring

private lemma weight_err_outer_bound {t : ℝ} (ht : 100 ≤ t) :
    let a : ℝ := Real.pi / 4
    let V : ℝ := Real.sqrt (2 * t)
    (Real.sqrt 2 / 4) * (2 * (4 * (Real.exp (-a * V) / a) +
      2 * (Real.exp (-a * V) * (a * V + 1) / a ^ 2) +
      (1 / 400 : ℝ) * (Real.exp (-a * V) * (a ^ 2 * V ^ 2 + 2 * a * V + 2) / a ^ 3))) ≤
      (136 / 10 : ℝ) / t ^ 2 := by
  intro a V
  have ha_lo : (31415 / 40000 : ℝ) < a := by
    dsimp [a]; linarith [Real.pi_gt_d4]
  have ha_hi : a < 31416 / 40000 := by
    dsimp [a]; linarith [Real.pi_lt_d4]
  have ha_pos : 0 < a := by linarith
  have hV_lo : (14142 / 1000 : ℝ) ≤ V := by
    have hsq : (14142 / 1000 : ℝ) ^ 2 ≤ 2 * t := by nlinarith
    exact (Real.le_sqrt (by positivity) (by positivity)).mpr hsq
  set x : ℝ := a * V
  have hx_ge : 11 ≤ x := by dsimp [x]; nlinarith
  have hx_pos : 0 < x := by linarith
  have hV2 : V ^ 2 = 2 * t := Real.sq_sqrt (by positivity)
  have hx2 : x ^ 2 = 2 * a ^ 2 * t := by dsimp [x]; rw [mul_pow, hV2]; ring
  have hexp := exp_neg_le_div_pow_eight hx_ge
  have hrew : 4 * (Real.exp (-a * V) / a) +
      2 * (Real.exp (-a * V) * (a * V + 1) / a ^ 2) +
      (1 / 400 : ℝ) * (Real.exp (-a * V) * (a ^ 2 * V ^ 2 + 2 * a * V + 2) / a ^ 3) =
      Real.exp (-x) * ((1 / 400 : ℝ) * x ^ 2 + (2 * a + 2 / 400) * x +
        (4 * a ^ 2 + 2 * a + 2 / 400)) / a ^ 3 := by
    have : -a * V = -x := by dsimp [x]; ring
    rw [this]; dsimp [x]; field_simp [ha_pos.ne']; ring
  have hpoly : (1 / 400 : ℝ) * x ^ 2 + (2 * a + 2 / 400) * x + (4 * a ^ 2 + 2 * a + 2 / 400) ≤
      (1 / 4 : ℝ) * x ^ 2 := by
    nlinarith [sq_nonneg a, sq_nonneg x]
  have hs2 : Real.sqrt 2 ≤ 14143 / 10000 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hx6_ge : (31415 / 40000 : ℝ) ^ 6 * 800 * t ^ 2 ≤ x ^ 6 := by
    have hx6 : x ^ 6 = 8 * a ^ 6 * t ^ 3 := by
      calc x ^ 6 = (x ^ 2) ^ 3 := by ring
        _ = (2 * a ^ 2 * t) ^ 3 := by rw [hx2]
        _ = 8 * a ^ 6 * t ^ 3 := by ring
    rw [hx6]
    have ha6 : (31415 / 40000 : ℝ) ^ 6 ≤ a ^ 6 := pow_le_pow_left₀ (by norm_num) ha_lo.le 6
    have ht3 : 100 * t ^ 2 ≤ t ^ 3 := by nlinarith
    have hmul := mul_le_mul ha6 ht3 (by positivity) (by positivity)
    linarith [show (31415 / 40000 : ℝ) ^ 6 * 800 * t ^ 2 =
        8 * ((31415 / 40000 : ℝ) ^ 6 * (100 * t ^ 2)) by ring,
      show 8 * a ^ 6 * t ^ 3 = 8 * (a ^ 6 * t ^ 3) by ring]
  have ha3_ge : (31415 / 40000 : ℝ) ^ 3 ≤ a ^ 3 := pow_le_pow_left₀ (by norm_num) ha_lo.le 3
  rw [hrew]
  calc (Real.sqrt 2 / 4) * (2 * (Real.exp (-x) *
          ((1 / 400 : ℝ) * x ^ 2 + (2 * a + 2 / 400) * x + (4 * a ^ 2 + 2 * a + 2 / 400)) /
          a ^ 3))
      ≤ ((14143 / 10000 : ℝ) / 4) * (2 * (((64 / 7 : ℝ) ^ 4 / x ^ 8) *
          ((1 / 4 : ℝ) * x ^ 2) / a ^ 3)) := by
        refine mul_le_mul (div_le_div_of_nonneg_right hs2 (by norm_num)) ?_
          (by positivity) (by positivity)
        refine mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (mul_le_mul hexp hpoly (by positivity) (by positivity))
            (by positivity)) (by norm_num)
    _ = ((14143 / 10000 : ℝ) / 8 * (64 / 7 : ℝ) ^ 4) / (a ^ 3 * x ^ 6) := by
        field_simp [ha_pos.ne', hx_pos.ne']; ring
    _ ≤ ((14143 / 10000 : ℝ) / 8 * (64 / 7 : ℝ) ^ 4) /
          ((31415 / 40000 : ℝ) ^ 3 * ((31415 / 40000 : ℝ) ^ 6 * 800 * t ^ 2)) := by
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul ha3_ge hx6_ge (by positivity) (by positivity))
    _ ≤ (136 / 10 : ℝ) / t ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [show (0 : ℝ) < t ^ 2 by positivity]

private lemma weight_err_inner_bound {t : ℝ} :
    let a : ℝ := Real.pi / 4
    (Real.sqrt 2 / 4) *
      ((20 / 100 : ℝ) * (2 * 24 / a ^ 5) + (50 / 100 : ℝ) * (2 * 6 / a ^ 4) +
        (280 / 100 : ℝ) * (2 * 2 / a ^ 3) + (360 / 100 : ℝ) * (2 * 1 / a ^ 2) +
        (312 / 100 : ℝ) * (2 * 1 / a)) / t ^ 2 ≤ (322 / 10 : ℝ) / t ^ 2 := by
  intro a
  have ha_lo : (31415 / 40000 : ℝ) ≤ a := by dsimp [a]; linarith [Real.pi_gt_d4]
  have hs2 : Real.sqrt 2 ≤ 14143 / 10000 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have h1 : (2 : ℝ) / a ≤ 2 / (31415 / 40000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) ha_lo
  have h2 : (2 : ℝ) / a ^ 2 ≤ 2 / (31415 / 40000) ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) ha_lo 2)
  have h3 : (4 : ℝ) / a ^ 3 ≤ 4 / (31415 / 40000) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) ha_lo 3)
  have h4 : (12 : ℝ) / a ^ 4 ≤ 12 / (31415 / 40000) ^ 4 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) ha_lo 4)
  have h5 : (48 : ℝ) / a ^ 5 ≤ 48 / (31415 / 40000) ^ 5 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (pow_le_pow_left₀ (by norm_num) ha_lo 5)
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg t)
  have hsum : (20 / 100 : ℝ) * (2 * 24 / a ^ 5) + (50 / 100 : ℝ) * (2 * 6 / a ^ 4) +
      (280 / 100 : ℝ) * (2 * 2 / a ^ 3) + (360 / 100 : ℝ) * (2 * 1 / a ^ 2) +
      (312 / 100 : ℝ) * (2 * 1 / a) ≤ 91 := by
    norm_num at h1 h2 h3 h4 h5
    linarith only [h1, h2, h3, h4, h5]
  nlinarith only [hs2, hsum, Real.sqrt_nonneg 2]

private lemma norm_weight_err_integral_le {t u : ℝ} (ht : 100 ≤ t) (hu : 0 < u) :
    ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ v : ℝ, (u : ℂ) ^ (1 + (v : ℂ) * I) *
        (gammaRatio4 t (1 + (v : ℂ) * I) -
          (1 + (I / (4 * (t : ℂ))) * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2))) *
        mellinKernel4 (1 + (v : ℂ) * I)‖ ≤
      (458 / 10 : ℝ) * u / t ^ 2 := by
  set a : ℝ := Real.pi / 4
  set V : ℝ := Real.sqrt (2 * t)
  have ha : 0 < a := by dsimp [a]; positivity
  have hV : 0 ≤ V := Real.sqrt_nonneg _
  set gIn : ℝ → ℝ := fun v ↦
    ((20 / 100 : ℝ) * |v| ^ 4 + (50 / 100 : ℝ) * |v| ^ 3 + (280 / 100 : ℝ) * |v| ^ 2 +
      (360 / 100 : ℝ) * |v| + 312 / 100) / t ^ 2 * Real.exp (-a * |v|)
  set gOut : ℝ → ℝ := fun v ↦
    Set.indicator {x : ℝ | V < |x|}
      (fun x ↦ (4 + 2 * |x| + (1 / 400 : ℝ) * |x| ^ 2) * Real.exp (-a * |x|)) v
  have hgIn_int : Integrable gIn volume := by
    have h4 := (integrable_abs_pow_mul_exp_neg ha 4).const_mul ((20 / 100 : ℝ) / t ^ 2)
    have h3 := (integrable_abs_pow_mul_exp_neg ha 3).const_mul ((50 / 100 : ℝ) / t ^ 2)
    have h2 := (integrable_abs_pow_mul_exp_neg ha 2).const_mul ((280 / 100 : ℝ) / t ^ 2)
    have h1 := (integrable_abs_pow_mul_exp_neg ha 1).const_mul ((360 / 100 : ℝ) / t ^ 2)
    have h0 := (integrable_abs_pow_mul_exp_neg ha 0).const_mul ((312 / 100 : ℝ) / t ^ 2)
    refine ((((h4.add h3).add h2).add h1).add h0).congr (Filter.Eventually.of_forall fun v ↦ ?_)
    dsimp only [gIn]; simp only [Pi.add_apply, pow_zero, pow_one, one_mul]; ring
  have hmeas_out : MeasurableSet {x : ℝ | V < |x|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have hgOut_base : Integrable
      (fun x : ℝ ↦ (4 + 2 * |x| + (1 / 400 : ℝ) * |x| ^ 2) * Real.exp (-a * |x|)) volume := by
    have h0 := (integrable_abs_pow_mul_exp_neg ha 0).const_mul (4 : ℝ)
    have h1 := (integrable_abs_pow_mul_exp_neg ha 1).const_mul (2 : ℝ)
    have h2 := (integrable_abs_pow_mul_exp_neg ha 2).const_mul (1 / 400 : ℝ)
    refine ((h0.add h1).add h2).congr (Filter.Eventually.of_forall fun v ↦ ?_)
    simp only [Pi.add_apply, pow_zero, pow_one, one_mul]; ring
  have hgOut_int : Integrable gOut volume := hgOut_base.indicator hmeas_out
  have hpt : ∀ v : ℝ,
      ‖(u : ℂ) ^ (1 + (v : ℂ) * I) *
        (gammaRatio4 t (1 + (v : ℂ) * I) -
          (1 + (I / (4 * (t : ℂ))) * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2))) *
        mellinKernel4 (1 + (v : ℂ) * I)‖ ≤
      (u * (Real.pi * Real.sqrt 2 / 2)) * (gIn v + gOut v) := by
    intro v
    rw [norm_mul, norm_mul, norm_ofReal_cpow_one_add_mul_I hu]
    have hmk := norm_mellinKernel4_le v
    rw [show -(Real.pi * |v| / 4) = -a * |v| by dsimp [a]; ring] at hmk
    have hgIn_nn : 0 ≤ gIn v := by dsimp [gIn]; positivity
    have hgOut_nn : 0 ≤ gOut v := Set.indicator_nonneg (fun _ _ ↦ by positivity) v
    have hdiff :
        ‖gammaRatio4 t (1 + (v : ℂ) * I) -
            (1 + (I / (4 * (t : ℂ))) * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2))‖ *
            Real.exp (-a * |v|) ≤ gIn v + gOut v := by
      by_cases hv : |v| ≤ V
      · have hle := norm_gammaRatio4_sub_quad_le ht hv
        have heq_gIn :
            ((20 / 100 : ℝ) * v ^ 4 + (50 / 100 : ℝ) * |v| ^ 3 + (280 / 100 : ℝ) * v ^ 2 +
              (360 / 100 : ℝ) * |v| + 312 / 100) / t ^ 2 * Real.exp (-a * |v|) = gIn v := by
          dsimp [gIn]
          have hv2 : v ^ 2 = |v| ^ 2 := (sq_abs v).symm
          have hv4 : v ^ 4 = |v| ^ 4 := by rw [show v ^ 4 = (v ^ 2) ^ 2 by ring, hv2]; ring
          rw [hv2, hv4]
        calc _ ≤ _ * Real.exp (-a * |v|) :=
              mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
          _ = gIn v := heq_gIn
          _ ≤ gIn v + gOut v := le_add_of_nonneg_right hgOut_nn
      · push Not at hv
        have hg := norm_gammaRatio4_le_global ht v
        set w : ℂ := 1 + (v : ℂ) * I
        have hww : ‖w - w ^ 2‖ ≤ v ^ 2 + 1 / 2 := by
          have h1 : w - w ^ 2 = ((v ^ 2 : ℝ) : ℂ) - (v : ℂ) * I := by
            dsimp [w]; push_cast; ring_nf; rw [Complex.I_sq]; ring
          have hsq : ‖w - w ^ 2‖ ^ 2 = v ^ 4 + v ^ 2 := by
            rw [h1, Complex.sq_norm, Complex.normSq_apply]
            simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
              Complex.ofReal_im, Complex.I_im, mul_one, sub_self, sub_zero, Complex.sub_im,
              Complex.mul_im]
            ring
          nlinarith only [hsq, norm_nonneg (w - w ^ 2), sq_nonneg v]
        have hq : ‖(I / (4 * (t : ℂ))) * (w - w ^ 2)‖ ≤ (v ^ 2 + 1 / 2) / 400 := by
          rw [norm_mul, norm_div, Complex.norm_I, norm_mul, Complex.norm_ofNat, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (by linarith : 0 < t)]
          calc 1 / (4 * t) * ‖w - w ^ 2‖ ≤ 1 / 400 * (v ^ 2 + 1 / 2) := by
                exact mul_le_mul (div_le_div_of_nonneg_left zero_le_one (by norm_num) (by linarith))
                  hww (norm_nonneg _) (by positivity)
            _ = (v ^ 2 + 1 / 2) / 400 := by ring
        have hsub : ‖gammaRatio4 t w - (1 + (I / (4 * (t : ℂ))) * (w - w ^ 2))‖ ≤
            4 + 2 * |v| + (1 / 400 : ℝ) * |v| ^ 2 := by
          have h1 := norm_sub_le (gammaRatio4 t w) (1 + (I / (4 * (t : ℂ))) * (w - w ^ 2))
          have h2 := norm_add_le (1 : ℂ) ((I / (4 * (t : ℂ))) * (w - w ^ 2))
          rw [norm_one] at h2
          rw [sq_abs]
          linarith only [h1, h2, hg, hq]
        have hgOut_eq : gOut v =
            (4 + 2 * |v| + (1 / 400 : ℝ) * |v| ^ 2) * Real.exp (-a * |v|) :=
          Set.indicator_of_mem hv _
        calc _ ≤ (4 + 2 * |v| + (1 / 400 : ℝ) * |v| ^ 2) * Real.exp (-a * |v|) :=
              mul_le_mul_of_nonneg_right hsub (Real.exp_pos _).le
          _ = gOut v := hgOut_eq.symm
          _ ≤ gIn v + gOut v := le_add_of_nonneg_left hgIn_nn
    calc u * ‖gammaRatio4 t (1 + (v : ℂ) * I) -
            (1 + (I / (4 * (t : ℂ))) * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2))‖ *
            ‖mellinKernel4 (1 + (v : ℂ) * I)‖
        ≤ u * ‖gammaRatio4 t (1 + (v : ℂ) * I) -
            (1 + (I / (4 * (t : ℂ))) * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2))‖ *
            ((Real.pi * Real.sqrt 2 / 2) * Real.exp (-a * |v|)) :=
          mul_le_mul_of_nonneg_left hmk (by positivity)
      _ = (u * (Real.pi * Real.sqrt 2 / 2)) *
            (‖gammaRatio4 t (1 + (v : ℂ) * I) -
              (1 + (I / (4 * (t : ℂ))) * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2))‖ *
              Real.exp (-a * |v|)) := by ring
      _ ≤ (u * (Real.pi * Real.sqrt 2 / 2)) * (gIn v + gOut v) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
  have hint_gIn : ∫ v : ℝ, gIn v =
      ((20 / 100 : ℝ) * (2 * 24 / a ^ 5) + (50 / 100 : ℝ) * (2 * 6 / a ^ 4) +
        (280 / 100 : ℝ) * (2 * 2 / a ^ 3) + (360 / 100 : ℝ) * (2 * 1 / a ^ 2) +
        (312 / 100 : ℝ) * (2 * 1 / a)) / t ^ 2 := by
    have h4 := (integrable_abs_pow_mul_exp_neg ha 4).const_mul ((20 / 100 : ℝ) / t ^ 2)
    have h3 := (integrable_abs_pow_mul_exp_neg ha 3).const_mul ((50 / 100 : ℝ) / t ^ 2)
    have h2 := (integrable_abs_pow_mul_exp_neg ha 2).const_mul ((280 / 100 : ℝ) / t ^ 2)
    have h1 := (integrable_abs_pow_mul_exp_neg ha 1).const_mul ((360 / 100 : ℝ) / t ^ 2)
    have h0 := (integrable_abs_pow_mul_exp_neg ha 0).const_mul ((312 / 100 : ℝ) / t ^ 2)
    have h43 : Integrable (fun v : ℝ ↦
        ((20 / 100 : ℝ) / t ^ 2) * (|v| ^ 4 * Real.exp (-a * |v|)) +
        ((50 / 100 : ℝ) / t ^ 2) * (|v| ^ 3 * Real.exp (-a * |v|))) volume := h4.add h3
    have h432 : Integrable (fun v : ℝ ↦
        (((20 / 100 : ℝ) / t ^ 2) * (|v| ^ 4 * Real.exp (-a * |v|)) +
          ((50 / 100 : ℝ) / t ^ 2) * (|v| ^ 3 * Real.exp (-a * |v|))) +
        ((280 / 100 : ℝ) / t ^ 2) * (|v| ^ 2 * Real.exp (-a * |v|))) volume := h43.add h2
    have h4321 : Integrable (fun v : ℝ ↦
        ((((20 / 100 : ℝ) / t ^ 2) * (|v| ^ 4 * Real.exp (-a * |v|)) +
          ((50 / 100 : ℝ) / t ^ 2) * (|v| ^ 3 * Real.exp (-a * |v|))) +
          ((280 / 100 : ℝ) / t ^ 2) * (|v| ^ 2 * Real.exp (-a * |v|))) +
        ((360 / 100 : ℝ) / t ^ 2) * (|v| ^ 1 * Real.exp (-a * |v|))) volume := h432.add h1
    have heq : gIn = fun v : ℝ ↦
        ((((20 / 100 : ℝ) / t ^ 2) * (|v| ^ 4 * Real.exp (-a * |v|)) +
          ((50 / 100 : ℝ) / t ^ 2) * (|v| ^ 3 * Real.exp (-a * |v|))) +
          ((280 / 100 : ℝ) / t ^ 2) * (|v| ^ 2 * Real.exp (-a * |v|)) +
          ((360 / 100 : ℝ) / t ^ 2) * (|v| ^ 1 * Real.exp (-a * |v|))) +
          ((312 / 100 : ℝ) / t ^ 2) * (|v| ^ 0 * Real.exp (-a * |v|)) := by
      funext v; dsimp [gIn]; simp only [pow_zero, pow_one, one_mul]; ring
    rw [heq, integral_add h4321 h0, integral_add h432 h1, integral_add h43 h2, integral_add h4 h3]
    simp only [integral_const_mul, integral_abs_pow_mul_exp_neg ha]
    norm_num [Nat.factorial]
    ring
  have hint_gOut : ∫ v : ℝ, gOut v =
      2 * (4 * (Real.exp (-a * V) / a) +
        2 * (Real.exp (-a * V) * (a * V + 1) / a ^ 2) +
        (1 / 400 : ℝ) * (Real.exp (-a * V) * (a ^ 2 * V ^ 2 + 2 * a * V + 2) / a ^ 3)) := by
    have hset : {x : ℝ | V < |x|} = Set.Ioi V ∪ Set.Iio (-V) := by
      ext x
      change V < |x| ↔ x ∈ Set.Ioi V ∪ Set.Iio (-V)
      simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iio, lt_abs, lt_neg]
    have hdisj : Disjoint (Set.Ioi V) (Set.Iio (-V)) :=
      Set.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Set.mem_Ioi, Set.mem_Iio] at h1 h2; linarith
    set fOut : ℝ → ℝ := fun x ↦ (4 + 2 * |x| + (1 / 400 : ℝ) * |x| ^ 2) * Real.exp (-a * |x|)
    have hIoi : IntegrableOn fOut (Set.Ioi V) volume := hgOut_base.integrableOn
    have hIio : IntegrableOn fOut (Set.Iio (-V)) volume := hgOut_base.integrableOn
    have hsymm : (∫ x in Set.Iio (-V), fOut x) = ∫ x in Set.Ioi V, fOut x := by
      rw [← MeasureTheory.integral_Iic_eq_integral_Iio,
        ← integral_comp_neg_Ioi V fOut]
      refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
      dsimp only [fOut]; rw [abs_neg]
    have hpos_eq : (∫ x in Set.Ioi V, fOut x) =
        4 * (Real.exp (-a * V) / a) +
        2 * (Real.exp (-a * V) * (a * V + 1) / a ^ 2) +
        (1 / 400 : ℝ) * (Real.exp (-a * V) * (a ^ 2 * V ^ 2 + 2 * a * V + 2) / a ^ 3) := by
      have hcongr : (∫ x in Set.Ioi V, fOut x) =
          ∫ x in Set.Ioi V, ((4 : ℝ) * Real.exp (-a * x) +
            (2 : ℝ) * (x * Real.exp (-a * x)) +
            (1 / 400 : ℝ) * (x ^ 2 * Real.exp (-a * x))) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
        have hx0 : 0 ≤ x := hV.trans hx.le
        dsimp only [fOut]; rw [abs_of_nonneg hx0]; ring
      have hi0 : IntegrableOn (fun x : ℝ ↦ (4 : ℝ) * Real.exp (-a * x)) (Set.Ioi V) volume := by
        refine ((integrable_abs_pow_mul_exp_neg ha 0).const_mul 4).integrableOn.congr_fun ?_
          measurableSet_Ioi
        intro x hx; simp [abs_of_nonneg (hV.trans hx.le)]
      have hi1 : IntegrableOn (fun x : ℝ ↦ (2 : ℝ) * (x * Real.exp (-a * x)))
          (Set.Ioi V) volume := by
        refine ((integrable_abs_pow_mul_exp_neg ha 1).const_mul 2).integrableOn.congr_fun ?_
          measurableSet_Ioi
        intro x hx; simp [abs_of_nonneg (hV.trans hx.le)]
      have hi2 : IntegrableOn (fun x : ℝ ↦ (1 / 400 : ℝ) * (x ^ 2 * Real.exp (-a * x)))
          (Set.Ioi V) volume := by
        refine ((integrable_abs_pow_mul_exp_neg ha 2).const_mul (1 / 400)).integrableOn.congr_fun ?_
          measurableSet_Ioi
        intro x hx; simp [abs_of_nonneg (hV.trans hx.le)]
      have hi01 : IntegrableOn (fun x : ℝ ↦
          (4 : ℝ) * Real.exp (-a * x) + (2 : ℝ) * (x * Real.exp (-a * x)))
          (Set.Ioi V) volume := hi0.add hi1
      rw [hcongr, integral_add hi01 hi2, integral_add hi0 hi1,
        integral_const_mul, integral_const_mul, integral_const_mul,
        integral_Ioi_exp_neg_mul ha V, integral_Ioi_mul_exp_neg_mul ha hV,
        integral_Ioi_sq_mul_exp_neg_mul ha V]
    have hsplit_ind : (∫ v : ℝ, gOut v) = ∫ v in {x : ℝ | V < |x|}, fOut v :=
      integral_indicator hmeas_out
    rw [hsplit_ind, hset, setIntegral_union hdisj measurableSet_Iio hIoi hIio, hsymm, hpos_eq]
    ring
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
  have hnorm_int :
      ‖∫ v : ℝ, (u : ℂ) ^ (1 + (v : ℂ) * I) *
        (gammaRatio4 t (1 + (v : ℂ) * I) -
          (1 + (I / (4 * (t : ℂ))) * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2))) *
        mellinKernel4 (1 + (v : ℂ) * I)‖ ≤
      ∫ v : ℝ, (u * (Real.pi * Real.sqrt 2 / 2)) * (gIn v + gOut v) :=
    norm_integral_le_of_norm_le ((hgIn_int.add hgOut_int).const_mul _)
      (Filter.Eventually.of_forall hpt)
  calc (2 * Real.pi)⁻¹ * ‖∫ v : ℝ, _‖
      ≤ (2 * Real.pi)⁻¹ *
          ∫ v : ℝ, (u * (Real.pi * Real.sqrt 2 / 2)) * (gIn v + gOut v) :=
        mul_le_mul_of_nonneg_left hnorm_int (by positivity)
    _ = u * ((Real.sqrt 2 / 4) * ((∫ v : ℝ, gIn v) + (∫ v : ℝ, gOut v))) := by
        rw [integral_const_mul, integral_add hgIn_int hgOut_int]
        field_simp [Real.pi_pos.ne']; ring
    _ ≤ u * ((322 / 10 : ℝ) / t ^ 2 + (136 / 10 : ℝ) / t ^ 2) := by
        rw [hint_gIn, hint_gOut, mul_add]
        refine mul_le_mul_of_nonneg_left ?_ hu.le
        have h1 := weight_err_inner_bound (t := t)
        have h2 := weight_err_outer_bound ht
        dsimp only [a, V] at h1 h2 ⊢
        rw [mul_div_assoc] at h1
        exact _root_.add_le_add h1 h2
    _ = (458 / 10 : ℝ) * u / t ^ 2 := by ring

/-! ### Main Rational Approximate Functional Equation Error Bounds -/

private lemma ratAfeTerm4_eq_re {t θ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    ratAfeTerm4 t θ n =
      (Complex.exp ((θ : ℂ) * I) * (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) *
        ratAfeWeight4 t n).re := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hcpow : (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) =
      (((Real.sqrt (n : ℝ))⁻¹ : ℝ) : ℂ) * Complex.exp ((-(t * Real.log (n : ℝ)) : ℝ) * I) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (by omega)),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hn_pos.le]
    have hexp_eq : (Real.log (n : ℝ) : ℂ) * -((1 / 2 : ℂ) + (t : ℂ) * I) =
        ((-(Real.log (n : ℝ) / 2) : ℝ) : ℂ) + ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * I := by
      push_cast; ring
    rw [hexp_eq, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_neg]
    congr 2
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]; ring_nf
  rw [hcpow, ← mul_assoc, mul_right_comm (Complex.exp _), ← Complex.exp_add]
  have hang : (θ : ℂ) * I + ((-(t * Real.log (n : ℝ)) : ℝ) : ℂ) * I =
      ((θ - t * Real.log (n : ℝ) : ℝ) : ℂ) * I := by push_cast; ring
  rw [hang, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ratAfeWeight4_def,
    ratAfeTerm4_def]
  simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, mul_zero, mul_one, sub_zero, add_zero, Complex.mul_im, Complex.add_im, zero_add]
  ring

private lemma abs_ratAfeTerm4_le {t θ : ℝ} (ht : 100 ≤ t) {n : ℕ} (hn : 1 ≤ n) :
    |ratAfeTerm4 t θ n| ≤
      (21 / 20 : ℝ) * (t ^ 2 / (4 * Real.pi ^ 2)) * (n : ℝ) ^ (-(9 / 2 : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  set p : ℝ := ratAfeP t n
  have hp0 : 0 ≤ p := by dsimp [p]; rw [ratAfeP_def]; positivity
  have hp1 : p ≤ 1 := by
    dsimp [p]; rw [ratAfeP_def, div_le_one (by positivity)]
    linarith [show (0 : ℝ) ≤ 4 * Real.pi ^ 2 * (n : ℝ) ^ 4 by positivity]
  have hp_le : p ≤ t ^ 2 / (4 * Real.pi ^ 2 * (n : ℝ) ^ 4) := by
    dsimp [p]; rw [ratAfeP_def]
    exact div_le_div_of_nonneg_left (sq_nonneg t) (by positivity)
      (by linarith [sq_nonneg t])
  set q : ℝ := p * (1 - p) * (8 * p - 3) / t
  have hq_abs : |q| ≤ p / 20 := by
    dsimp [q]
    rw [abs_div, abs_of_pos (by linarith : 0 < t), abs_mul, abs_mul,
      abs_of_nonneg hp0, abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
    have h8p : |8 * p - 3| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hprod : p * (1 - p) * |8 * p - 3| ≤ p * 5 := by
      calc p * (1 - p) * |8 * p - 3| ≤ p * 1 * 5 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (by linarith) hp0) h8p (abs_nonneg _)
              (by positivity)
        _ = p * 5 := by ring
    calc p * (1 - p) * |8 * p - 3| / t ≤ (p * 5) / 100 :=
          div_le_div₀ (by positivity) hprod (by norm_num) ht
      _ = p / 20 := by ring
  rw [ratAfeTerm4_def, abs_div, abs_of_pos (Real.sqrt_pos.mpr hn_pos)]
  have hnum : |p * Real.cos (θ - t * Real.log (n : ℝ)) -
      q * Real.sin (θ - t * Real.log (n : ℝ))| ≤ (21 / 20 : ℝ) * p := by
    calc |p * Real.cos (θ - t * Real.log (n : ℝ)) - q * Real.sin (θ - t * Real.log (n : ℝ))|
        ≤ |p * Real.cos (θ - t * Real.log (n : ℝ))| +
            |q * Real.sin (θ - t * Real.log (n : ℝ))| := abs_sub _ _
      _ = p * |Real.cos (θ - t * Real.log (n : ℝ))| +
            |q| * |Real.sin (θ - t * Real.log (n : ℝ))| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp0]
      _ ≤ p * 1 + (p / 20) * 1 :=
          _root_.add_le_add
            (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (θ - t * Real.log (n : ℝ))) hp0)
            (_root_.mul_le_mul hq_abs (Real.abs_sin_le_one (θ - t * Real.log (n : ℝ)))
              (abs_nonneg _) (by positivity))
      _ = (21 / 20 : ℝ) * p := by ring
  have hpow_eq : (n : ℝ) ^ (-(9 / 2 : ℝ)) = 1 / ((n : ℝ) ^ 4 * Real.sqrt (n : ℝ)) := by
    rw [show -(9 / 2 : ℝ) = -((4 : ℕ) : ℝ) - (1 / 2 : ℝ) by norm_num, Real.rpow_sub hn_pos,
      Real.rpow_neg hn_pos.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    field_simp [hn_pos.ne', (Real.sqrt_pos.mpr hn_pos).ne']
  calc |p * Real.cos (θ - t * Real.log (n : ℝ)) - q * Real.sin (θ - t * Real.log (n : ℝ))| /
          Real.sqrt (n : ℝ)
      ≤ ((21 / 20 : ℝ) * p) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right hnum (Real.sqrt_nonneg _)
    _ ≤ ((21 / 20 : ℝ) * (t ^ 2 / (4 * Real.pi ^ 2 * (n : ℝ) ^ 4))) / Real.sqrt (n : ℝ) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hp_le (by norm_num))
          (Real.sqrt_nonneg _)
    _ = (21 / 20 : ℝ) * (t ^ 2 / (4 * Real.pi ^ 2)) * (n : ℝ) ^ (-(9 / 2 : ℝ)) := by
        rw [hpow_eq]; ring

/-- **Fourth-order rational approximate functional equation** for Hardy's $Z$-function at exact
phase $\vartheta(t)$: for every $N \ge 1$ and $t \ge 100$,
$|Z(t) - \mathrm{ratAfe4}(N, t, \vartheta(t))| \le 110 / t^{3/2} + t^2 / (60 N^{7/2})$. -/
theorem abs_hardyZ_sub_ratAfe_theta_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 100 ≤ t) :
    |hardyZ t - ratAfe4 N t (riemannSiegelTheta t)| ≤
      110 / t ^ (3 / 2 : ℝ) + t ^ 2 / (60 * (N : ℝ) ^ (7 / 2 : ℝ)) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  set X : ℝ := Real.sqrt (t / (2 * Real.pi))
  have ht_pos : 0 < t := by linarith
  have hX_pos : 0 < X := Real.sqrt_pos.mpr (by positivity)
  set A : ℕ → ℝ := fun n ↦
    if n = 0 then 0 else
      (Complex.exp ((riemannSiegelTheta t : ℂ) * I) * (n : ℂ) ^ (-s) *
        (((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ v : ℝ, ((X / (n : ℝ) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
            gammaRatio4 t (1 + (v : ℂ) * I) * mellinKernel4 (1 + (v : ℂ) * I))).re
  set B : ℕ → ℝ := fun n ↦ if n = 0 then 0 else ratAfeTerm4 t (riemannSiegelTheta t) n
  have hAB_diff : ∀ n : ℕ, |A n - B n| ≤
      (if 1 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) * ((458 / 10 : ℝ) * X / t ^ 2) := by
    intro n
    dsimp only [A, B]
    by_cases hn : n = 0
    · simp [hn]
    · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
      simp only [hn, hn1, ↓reduceIte]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hu_pos : 0 < X / (n : ℝ) := by positivity
      rw [ratAfeTerm4_eq_re hn1, ← Complex.sub_re, ← mul_sub,
        ratAfeWeight4_eq_mellin_integral ht_pos hn1]
      have hfactor :
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              (∫ v : ℝ, ((X / (n : ℝ) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
                gammaRatio4 t (1 + (v : ℂ) * I) * mellinKernel4 (1 + (v : ℂ) * I)) -
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
              (∫ v : ℝ, ((X / (n : ℝ) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
                (1 + (I / (4 * (t : ℂ))) * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2)) *
                mellinKernel4 (1 + (v : ℂ) * I)) =
          ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
            ∫ v : ℝ, ((X / (n : ℝ) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
              (gammaRatio4 t (1 + (v : ℂ) * I) -
                (1 + (I / (4 * (t : ℂ))) * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2))) *
              mellinKernel4 (1 + (v : ℂ) * I) := by
        rw [← mul_sub]
        congr 1
        have hi_g : Integrable (fun v : ℝ ↦ ((X / (n : ℝ) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
            gammaRatio4 t (1 + (v : ℂ) * I) * mellinKernel4 (1 + (v : ℂ) * I)) volume := by
          have hcont : Continuous (fun v : ℝ ↦ ((X / (n : ℝ) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
              gammaRatio4 t (1 + (v : ℂ) * I) * mellinKernel4 (1 + (v : ℂ) * I)) := by
            have h1 := Continuous.const_cpow
              (by fun_prop : Continuous fun v : ℝ ↦ (1 : ℂ) + (v : ℂ) * I)
              (Or.inl (Complex.ofReal_ne_zero.mpr hu_pos.ne'))
            exact (h1.mul (continuous_gammaRatio4_line t)).mul continuous_mellinKernel4_line
          have hdom : Integrable (fun v : ℝ ↦
              ((X / (n : ℝ)) * (Real.pi * Real.sqrt 2)) *
                ((1 + |v|) * Real.exp (-(Real.pi / 4) * |v|))) volume := by
            have h0 := integrable_abs_pow_mul_exp_neg (by positivity : (0 : ℝ) < Real.pi / 4) 0
            have h1 := integrable_abs_pow_mul_exp_neg (by positivity : (0 : ℝ) < Real.pi / 4) 1
            refine ((h0.add h1).const_mul ((X / (n : ℝ)) * (Real.pi * Real.sqrt 2))).congr
              (Filter.Eventually.of_forall fun v ↦ ?_)
            simp only [Pi.add_apply, pow_zero, pow_one, one_mul]; ring
          refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun v ↦ ?_)
          rw [norm_mul, norm_mul, norm_ofReal_cpow_one_add_mul_I hu_pos]
          have hmk := norm_mellinKernel4_le v
          rw [show -(Real.pi * |v| / 4) = -(Real.pi / 4) * |v| by ring] at hmk
          calc (X / (n : ℝ)) * ‖gammaRatio4 t (1 + (v : ℂ) * I)‖ *
                  ‖mellinKernel4 (1 + (v : ℂ) * I)‖
              ≤ (X / (n : ℝ)) * (2 * (1 + |v|)) *
                  ((Real.pi * Real.sqrt 2 / 2) * Real.exp (-(Real.pi / 4) * |v|)) :=
                mul_le_mul (mul_le_mul_of_nonneg_left (norm_gammaRatio4_le_global ht v) hu_pos.le)
                  hmk (norm_nonneg _) (by positivity)
            _ = ((X / (n : ℝ)) * (Real.pi * Real.sqrt 2)) *
                  ((1 + |v|) * Real.exp (-(Real.pi / 4) * |v|)) := by ring
        have hi_q : Integrable (fun v : ℝ ↦ ((X / (n : ℝ) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
            (1 + (I / (4 * (t : ℂ))) * ((1 + (v : ℂ) * I) - (1 + (v : ℂ) * I) ^ 2)) *
            mellinKernel4 (1 + (v : ℂ) * I)) volume := by
          have h0 : Integrable (fun v : ℝ ↦ ((X / (n : ℝ) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
              mellinKernel4 (1 + (v : ℂ) * I)) volume :=
            (integrable_pow_cpow_mellinKernel4 hu_pos 0).congr
              (Filter.Eventually.of_forall fun v ↦ by simp)
          have h1 : Integrable (fun v : ℝ ↦ (1 + (v : ℂ) * I) *
              ((X / (n : ℝ) : ℝ) : ℂ) ^ (1 + (v : ℂ) * I) *
              mellinKernel4 (1 + (v : ℂ) * I)) volume :=
            (integrable_pow_cpow_mellinKernel4 hu_pos 1).congr
              (Filter.Eventually.of_forall fun v ↦ by simp)
          have h2 := integrable_pow_cpow_mellinKernel4 hu_pos 2
          refine (h0.add ((h1.sub h2).const_mul (I / (4 * (t : ℂ))))).congr
            (Filter.Eventually.of_forall fun v ↦ ?_)
          simp only [Pi.add_apply, Pi.sub_apply]; ring
        rw [← integral_sub hi_g hi_q]
        congr 1; funext v; ring
      rw [hfactor]
      calc |(Complex.exp ((riemannSiegelTheta t : ℂ) * I) * (n : ℂ) ^ (-s) * _).re|
          ≤ ‖Complex.exp ((riemannSiegelTheta t : ℂ) * I) * (n : ℂ) ^ (-s) * _‖ :=
            Complex.abs_re_le_norm _
        _ = (n : ℝ) ^ (-(1 / 2 : ℝ)) * ‖((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, _‖ := by
            rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
              Complex.norm_natCast_cpow_of_pos hn1]
            simp [s]
        _ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) * ((458 / 10 : ℝ) * (X / (n : ℝ)) / t ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_weight_err_integral_le ht hu_pos) (by positivity)
        _ = (n : ℝ) ^ (-(3 / 2 : ℝ)) * ((458 / 10 : ℝ) * X / t ^ 2) := by
            rw [show -(3 / 2 : ℝ) = -(1 / 2 : ℝ) - 1 by norm_num, Real.rpow_sub hn_pos,
              Real.rpow_one]
            ring
  have hB_summ : Summable B := by
    refine Summable.of_norm_bounded (g := fun n : ℕ ↦
        (21 / 20 : ℝ) * (t ^ 2 / (4 * Real.pi ^ 2)) * (n : ℝ) ^ (-(9 / 2 : ℝ))) ?_ ?_
    · exact (Real.summable_nat_rpow.mpr (by norm_num : -(9 / 2 : ℝ) < -1)).mul_left _
    · intro n; dsimp only [B]; by_cases hn : n = 0
      · simp only [hn, ↓reduceIte, Real.norm_eq_abs, abs_zero]
        positivity
      · simp only [hn, ↓reduceIte, Real.norm_eq_abs]
        exact abs_ratAfeTerm4_le ht (Nat.pos_of_ne_zero hn)
  have hAB_dom_summ : Summable (fun n : ℕ ↦
      (if 1 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) * ((458 / 10 : ℝ) * X / t ^ 2)) := by
    refine Summable.mul_right _ ?_
    refine (Real.summable_nat_rpow.mpr (by norm_num : -(3 / 2 : ℝ) < -1)).congr_cofinite ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn using by simp [hn]
  have hAB_summ : Summable (fun n ↦ A n - B n) :=
    Summable.of_norm_bounded hAB_dom_summ fun n ↦ by rw [Real.norm_eq_abs]; exact hAB_diff n
  have hA_summ : Summable A := by
    simpa using hAB_summ.add hB_summ
  have htail_summ : Summable (fun n : ℕ ↦ if N < n then B n else 0) :=
    Summable.of_norm_bounded hB_summ.norm fun n ↦ by split_ifs <;> simp
  have hB_split : (∑' n : ℕ, B n) =
      (∑ n ∈ Finset.Icc 1 N, ratAfeTerm4 t (riemannSiegelTheta t) n) +
        ∑' n : ℕ, (if N < n then B n else 0) := by
    have h1 : (∑' n : ℕ, B n) =
        (∑ n ∈ Finset.range (N + 1), B n) + ∑' n : ℕ, (if N < n then B n else 0) := by
      have hite : B = fun n ↦ (if n < N + 1 then B n else 0) + (if N < n then B n else 0) := by
        funext n; by_cases h : n < N + 1
        · simp [h, show ¬ N < n by omega]
        · simp [h, show N < n by omega]
      have hs1 : Summable (fun n : ℕ ↦ if n < N + 1 then B n else 0) :=
        summable_of_ne_finset_zero (s := Finset.range (N + 1)) fun n hn ↦ by
          simp [show ¬ n < N + 1 by simpa using hn]
      conv_lhs => rw [hite]
      rw [hs1.tsum_add htail_summ, tsum_eq_sum (s := Finset.range (N + 1)) (fun n hn ↦ by
        simp [show ¬ n < N + 1 by simpa using hn])]
      congr 1
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp [Finset.mem_range.mp hn]
    rw [h1]
    congr 1
    have hrange : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    simp only [B, ↓reduceIte, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    simp [show n ≠ 0 by omega]
  have hwt_err : |2 * (∑' n : ℕ, A n) - 2 * (∑' n : ℕ, B n)| ≤
      (10992 / 100 : ℝ) / t ^ (3 / 2 : ℝ) := by
    rw [← mul_sub, ← hA_summ.tsum_sub hB_summ, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htsum_bd : |∑' n : ℕ, (A n - B n)| ≤ 3 * ((458 / 10 : ℝ) * X / t ^ 2) := by
      calc |∑' n : ℕ, (A n - B n)|
          ≤ ∑' n : ℕ, |A n - B n| := norm_tsum_le_tsum_norm hAB_summ.norm
        _ ≤ ∑' n : ℕ, (if 1 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0) *
              ((458 / 10 : ℝ) * X / t ^ 2) :=
            Summable.tsum_le_tsum hAB_diff hAB_summ.norm hAB_dom_summ
        _ = (∑' n : ℕ, (if 1 ≤ n then (n : ℝ) ^ (-(3 / 2 : ℝ)) else 0)) *
              ((458 / 10 : ℝ) * X / t ^ 2) := tsum_mul_right
        _ ≤ 3 * ((458 / 10 : ℝ) * X / t ^ 2) :=
            mul_le_mul_of_nonneg_right tsum_nat_rpow_three_halves_le (by positivity)
    have hX_le : X ≤ (2 / 5 : ℝ) * Real.sqrt t := by
      dsimp [X]
      rw [Real.sqrt_div ht_pos.le]
      have h2pi : (5 / 2 : ℝ) ≤ Real.sqrt (2 * Real.pi) :=
        (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith [Real.pi_gt_d4])
      calc Real.sqrt t / Real.sqrt (2 * Real.pi) ≤ Real.sqrt t / (5 / 2) :=
            div_le_div_of_nonneg_left (Real.sqrt_nonneg t) (by norm_num) h2pi
        _ = (2 / 5 : ℝ) * Real.sqrt t := by ring
    have ht32 : Real.sqrt t / t ^ 2 = 1 / t ^ (3 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow, show t ^ (2 : ℕ) = t ^ (2 : ℝ) by norm_cast,
        ← Real.rpow_sub ht_pos, show (1 / 2 : ℝ) - 2 = -(3 / 2 : ℝ) by norm_num,
        Real.rpow_neg ht_pos.le, one_div]
    calc 2 * |∑' n : ℕ, (A n - B n)|
        ≤ 2 * (3 * ((458 / 10 : ℝ) * X / t ^ 2)) :=
          mul_le_mul_of_nonneg_left htsum_bd (by norm_num)
      _ ≤ 2 * (3 * ((458 / 10 : ℝ) * ((2 / 5 : ℝ) * Real.sqrt t) / t ^ 2)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hX_le (by norm_num))
              (sq_nonneg t)) (by norm_num)) (by norm_num)
      _ = (10992 / 100 : ℝ) * (Real.sqrt t / t ^ 2) := by ring
      _ = (10992 / 100 : ℝ) / t ^ (3 / 2 : ℝ) := by rw [ht32]; ring
  have htail_err : |2 * ∑' n : ℕ, (if N < n then B n else 0)| ≤
      t ^ 2 / (60 * (N : ℝ) ^ (7 / 2 : ℝ)) := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have htail_dom : Summable (fun n : ℕ ↦
        (21 / 20 : ℝ) * (t ^ 2 / (4 * Real.pi ^ 2)) *
          (if N < n then (n : ℝ) ^ (-(9 / 2 : ℝ)) else 0)) := by
      refine Summable.mul_left _ ?_
      refine Summable.of_norm_bounded
        (Real.summable_nat_rpow.mpr (by norm_num : -(9 / 2 : ℝ) < -1)).norm fun n ↦ ?_
      split_ifs <;> simp
    have hpt_tail : ∀ n : ℕ, |if N < n then B n else 0| ≤
        (21 / 20 : ℝ) * (t ^ 2 / (4 * Real.pi ^ 2)) *
          (if N < n then (n : ℝ) ^ (-(9 / 2 : ℝ)) else 0) := by
      intro n; split_ifs with h
      · have hn1 : 1 ≤ n := by omega
        dsimp only [B]; simp only [show n ≠ 0 by omega, ↓reduceIte]
        exact abs_ratAfeTerm4_le ht hn1
      · simp
    have htsum_tail := tsum_nat_rpow_tail_le (α := 9 / 2) (by norm_num) hN
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    rw [show (1 : ℝ) - 9 / 2 = -(7 / 2 : ℝ) by norm_num, Real.rpow_neg hNpos.le] at htsum_tail
    calc 2 * |∑' n : ℕ, (if N < n then B n else 0)|
        ≤ 2 * ∑' n : ℕ, |if N < n then B n else 0| :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm htail_summ.norm) (by norm_num)
      _ ≤ 2 * ∑' n : ℕ, (21 / 20 : ℝ) * (t ^ 2 / (4 * Real.pi ^ 2)) *
            (if N < n then (n : ℝ) ^ (-(9 / 2 : ℝ)) else 0) :=
          mul_le_mul_of_nonneg_left
            (Summable.tsum_le_tsum hpt_tail htail_summ.norm htail_dom) (by norm_num)
      _ = 2 * ((21 / 20 : ℝ) * (t ^ 2 / (4 * Real.pi ^ 2)) *
            ∑' n : ℕ, (if N < n then (n : ℝ) ^ (-(9 / 2 : ℝ)) else 0)) := by
          rw [tsum_mul_left]
      _ ≤ 2 * ((21 / 20 : ℝ) * (t ^ 2 / (4 * Real.pi ^ 2)) *
            (((N : ℝ) ^ (7 / 2 : ℝ))⁻¹ / (9 / 2 - 1))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left htsum_tail (by positivity)) (by norm_num)
      _ = (3 / (20 * Real.pi ^ 2)) * (t ^ 2 / (N : ℝ) ^ (7 / 2 : ℝ)) := by ring
      _ ≤ (1 / 60 : ℝ) * (t ^ 2 / (N : ℝ) ^ (7 / 2 : ℝ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          nlinarith [Real.pi_gt_d4]
      _ = t ^ 2 / (60 * (N : ℝ) ^ (7 / 2 : ℝ)) := by ring
  have hpole : |2 * (afeKernel (1 - s)).re| / ‖Complex.Gammaℝ s‖ ≤ 1 / (500 * t ^ 2) := by
    have hpole0 := norm_pole_term_le (by linarith : (1 : ℝ) ≤ t)
    set u : ℝ := Real.pi * t / 4
    have hu_ge : 78 ≤ u := by dsimp [u]; nlinarith [Real.pi_gt_d4]
    have hu_pos : 0 < u := by linarith
    have hexp7 : u ^ 7 / (Nat.factorial 7 : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp u hu_pos.le 7
    have hu6 : (31415 / 40000 : ℝ) ^ 6 * (100 : ℝ) ^ 4 * t ^ 2 ≤ u ^ 6 := by
      have ha_lo : (31415 / 40000 : ℝ) ≤ Real.pi / 4 := by linarith [Real.pi_gt_d4]
      have hu_eq : u = (Real.pi / 4) * t := by dsimp [u]; ring
      rw [hu_eq, mul_pow, mul_assoc]
      have h1 := pow_le_pow_left₀ (by norm_num) ha_lo 6
      have h2 : (100 : ℝ) ^ 4 * t ^ 2 ≤ t ^ 6 := by
        have : (100 : ℝ) ^ 4 ≤ t ^ 4 := pow_le_pow_left₀ (by norm_num) ht 4
        calc (100 : ℝ) ^ 4 * t ^ 2 ≤ t ^ 4 * t ^ 2 :=
              mul_le_mul_of_nonneg_right this (sq_nonneg t)
          _ = t ^ 6 := by ring
      exact mul_le_mul h1 h2 (by positivity) (by positivity)
    calc |2 * (afeKernel (1 - s)).re| / ‖Complex.Gammaℝ s‖
        ≤ 2 * Real.pi * t * Real.exp (-(Real.pi / 4) * t) := hpole0
      _ = 8 * u / Real.exp u := by
          rw [show -(Real.pi / 4) * t = -u by dsimp [u]; ring, Real.exp_neg]
          dsimp [u]
          field_simp [Real.pi_pos.ne']
          ring
      _ ≤ 8 * u / (u ^ 7 / (Nat.factorial 7 : ℝ)) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hexp7
      _ = 40320 / u ^ 6 := by
          norm_num [Nat.factorial]; field_simp [hu_pos.ne']; ring
      _ ≤ 40320 / ((31415 / 40000 : ℝ) ^ 6 * (100 : ℝ) ^ 4 * t ^ 2) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) hu6
      _ ≤ 1 / (500 * t ^ 2) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [show (0 : ℝ) < t ^ 2 by positivity]
  have hpole_32 : 1 / (500 * t ^ 2) ≤ (8 / 100 : ℝ) / t ^ (3 / 2 : ℝ) := by
    have hsqrt : (1 : ℝ) ≤ Real.sqrt t := Real.one_le_sqrt.mpr (by linarith)
    have ht2 : t ^ (2 : ℕ) = t ^ (3 / 2 : ℝ) * Real.sqrt t := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add ht_pos,
        show (3 / 2 : ℝ) + 1 / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    rw [ht2, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [Real.rpow_pos_of_pos ht_pos (3 / 2 : ℝ)]
  have hmain_eq : hardyZ t - ratAfe4 N t (riemannSiegelTheta t) =
      -(2 * (afeKernel (1 - s)).re / ‖Complex.Gammaℝ s‖) +
        (2 * (∑' n : ℕ, A n) - 2 * (∑' n : ℕ, B n)) +
        (2 * ∑' n : ℕ, (if N < n then B n else 0)) := by
    have hz := hardyZ_add_pole_eq_tsum ht_pos
    have hth_eq : RiemannSiegel.theta t = riemannSiegelTheta t := by
      rw [RiemannSiegel.theta_def, riemannSiegelTheta]
      push_cast
      rfl
    rw [hth_eq] at hz
    rw [ratAfe4_def, hB_split]
    linarith only [hz]
  rw [hmain_eq]
  have htri : |-(2 * (afeKernel (1 - s)).re / ‖Complex.Gammaℝ s‖) +
        (2 * (∑' n : ℕ, A n) - 2 * (∑' n : ℕ, B n)) +
        (2 * ∑' n : ℕ, (if N < n then B n else 0))| ≤
      |2 * (afeKernel (1 - s)).re| / ‖Complex.Gammaℝ s‖ +
        |2 * (∑' n : ℕ, A n) - 2 * (∑' n : ℕ, B n)| +
        |2 * ∑' n : ℕ, (if N < n then B n else 0)| := by
    have h1 := abs_add_le
      (-(2 * (afeKernel (1 - s)).re / ‖Complex.Gammaℝ s‖) +
        (2 * (∑' n : ℕ, A n) - 2 * (∑' n : ℕ, B n)))
      (2 * ∑' n : ℕ, (if N < n then B n else 0))
    have h2 := abs_add_le
      (-(2 * (afeKernel (1 - s)).re / ‖Complex.Gammaℝ s‖))
      (2 * (∑' n : ℕ, A n) - 2 * (∑' n : ℕ, B n))
    rw [abs_neg, abs_div, abs_of_pos (norm_pos_iff.mpr (Complex.Gammaℝ_ne_zero_of_re_pos
      (by simp [s])))] at h2
    linarith only [h1, h2]
  calc |-(2 * (afeKernel (1 - s)).re / ‖Complex.Gammaℝ s‖) +
          (2 * (∑' n : ℕ, A n) - 2 * (∑' n : ℕ, B n)) +
          (2 * ∑' n : ℕ, (if N < n then B n else 0))|
      ≤ |2 * (afeKernel (1 - s)).re| / ‖Complex.Gammaℝ s‖ +
          |2 * (∑' n : ℕ, A n) - 2 * (∑' n : ℕ, B n)| +
          |2 * ∑' n : ℕ, (if N < n then B n else 0)| := htri
    _ ≤ (8 / 100 : ℝ) / t ^ (3 / 2 : ℝ) + (10992 / 100 : ℝ) / t ^ (3 / 2 : ℝ) +
          t ^ 2 / (60 * (N : ℝ) ^ (7 / 2 : ℝ)) := by
        linarith only [hpole, hpole_32, hwt_err, htail_err]
    _ = 110 / t ^ (3 / 2 : ℝ) + t ^ 2 / (60 * (N : ℝ) ^ (7 / 2 : ℝ)) := by ring

/-- **Fourth-order rational approximate functional equation** for Hardy's $Z$-function with an
arbitrary phase approximation $\theta$: for every $N \ge 1$, $t \ge 100$, and
$\theta \in \mathbb{R}$,
$|Z(t) - \mathrm{ratAfe4}(N, t, \theta)| \le 110 / t^{3/2} + t^2 / (60 N^{7/2})
  + \frac{21}{10} N |\theta - \vartheta(t)|$. -/
theorem abs_hardyZ_sub_ratAfe_le {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 100 ≤ t) (θ : ℝ) :
    |hardyZ t - ratAfe4 N t θ| ≤
      110 / t ^ (3 / 2 : ℝ) + t ^ 2 / (60 * (N : ℝ) ^ (7 / 2 : ℝ)) +
        (21 / 10 : ℝ) * (N : ℝ) * |θ - riemannSiegelTheta t| := by
  have h1 := abs_hardyZ_sub_ratAfe_theta_le hN ht
  have hθ_diff : |ratAfe4 N t (riemannSiegelTheta t) - ratAfe4 N t θ| ≤
      (21 / 10 : ℝ) * (N : ℝ) * |θ - riemannSiegelTheta t| := by
    rw [ratAfe4_def, ratAfe4_def, ← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        |ratAfeTerm4 t (riemannSiegelTheta t) n - ratAfeTerm4 t θ n| ≤
          (21 / 20 : ℝ) * |θ - riemannSiegelTheta t| := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      rw [ratAfeTerm4_eq_re hn1, ratAfeTerm4_eq_re hn1, ← Complex.sub_re, ← sub_mul, ← sub_mul]
      set p : ℝ := ratAfeP t n
      have hp0 : 0 ≤ p := by dsimp [p]; rw [ratAfeP_def]; positivity
      have hp1 : p ≤ 1 := by
        dsimp [p]; rw [ratAfeP_def, div_le_one (by positivity)]
        linarith [show (0 : ℝ) ≤ 4 * Real.pi ^ 2 * (n : ℝ) ^ 4 by positivity]
      have hW_norm : ‖ratAfeWeight4 t n‖ ≤ 21 / 20 := by
        rw [ratAfeWeight4_def]
        have hq : |p * (1 - p) * (8 * p - 3) / t| ≤ 1 / 20 := by
          rw [abs_div, abs_of_pos (by linarith : 0 < t), abs_mul, abs_mul, abs_of_nonneg hp0,
            abs_of_nonneg (by linarith : 0 ≤ 1 - p)]
          have h8 : |8 * p - 3| ≤ 5 := abs_le.mpr ⟨by linarith, by linarith⟩
          have hprod : p * (1 - p) * |8 * p - 3| ≤ 5 := by
            calc p * (1 - p) * |8 * p - 3| ≤ 1 * 1 * 5 :=
                  mul_le_mul (mul_le_mul hp1 (by linarith) (by linarith) zero_le_one)
                    h8 (abs_nonneg _) (by norm_num)
              _ = 5 := by ring
          calc p * (1 - p) * |8 * p - 3| / t ≤ 5 / 100 :=
                div_le_div₀ (by norm_num) hprod (by norm_num) ht
            _ = 1 / 20 := by ring
        calc ‖(p : ℂ) + ((p * (1 - p) * (8 * p - 3) / t : ℝ) : ℂ) * I‖
            ≤ ‖(p : ℂ)‖ + ‖((p * (1 - p) * (8 * p - 3) / t : ℝ) : ℂ) * I‖ := norm_add_le _ _
          _ = p + |p * (1 - p) * (8 * p - 3) / t| := by
              rw [Complex.norm_real, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
                Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp0]
          _ ≤ 1 + 1 / 20 := by linarith only [hp1, hq]
          _ = 21 / 20 := by norm_num
      have hexp_diff : ‖Complex.exp ((riemannSiegelTheta t : ℂ) * I) -
            Complex.exp ((θ : ℂ) * I)‖ ≤ |θ - riemannSiegelTheta t| := by
        set d : ℝ := riemannSiegelTheta t - θ
        have hfac : Complex.exp ((riemannSiegelTheta t : ℂ) * I) - Complex.exp ((θ : ℂ) * I) =
            Complex.exp ((θ : ℂ) * I) * (Complex.exp ((d : ℂ) * I) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]
          congr 2; dsimp [d]; push_cast; ring
        rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
        have hsq : ‖Complex.exp ((d : ℂ) * I) - 1‖ ^ 2 ≤ d ^ 2 := by
          rw [Complex.sq_norm, Complex.normSq_apply, Complex.exp_mul_I]
          simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
            Complex.one_re, Complex.one_im, Complex.sub_im, Complex.add_im, Complex.mul_im,
            ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.ofReal_re, Complex.ofReal_im,
            mul_zero, mul_one, sub_zero, add_zero]
          have hcos : Real.cos d = 1 - 2 * Real.sin (d / 2) ^ 2 := by
            have := Real.cos_two_mul' (d / 2)
            rw [show 2 * (d / 2) = d by ring] at this
            linarith [Real.sin_sq_add_cos_sq (d / 2)]
          have hsin : Real.sin (d / 2) ^ 2 ≤ (d / 2) ^ 2 := by
            rw [← sq_abs (Real.sin (d / 2)), ← sq_abs (d / 2)]
            exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
          nlinarith [Real.sin_sq_add_cos_sq d, hcos, hsin]
        have hle : ‖Complex.exp ((d : ℂ) * I) - 1‖ ≤ |d| := by
          rw [← sq_abs d] at hsq
          nlinarith [norm_nonneg (Complex.exp ((d : ℂ) * I) - 1), abs_nonneg d]
        simpa [d, abs_sub_comm] using hle
      have hn_le1 : ‖(n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ ≤ 1 := by
        rw [Complex.norm_natCast_cpow_of_pos hn1]
        have hre : (-((1 / 2 : ℂ) + (t : ℂ) * I)).re = -(1 / 2 : ℝ) := by simp
        rw [hre, Real.rpow_neg hn_pos.le]
        exact inv_le_one_of_one_le₀ (Real.one_le_rpow (by exact_mod_cast hn1) (by norm_num))
      calc |((Complex.exp ((riemannSiegelTheta t : ℂ) * I) - Complex.exp ((θ : ℂ) * I)) *
              (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) * ratAfeWeight4 t n).re|
          ≤ ‖(Complex.exp ((riemannSiegelTheta t : ℂ) * I) - Complex.exp ((θ : ℂ) * I)) *
              (n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I)) * ratAfeWeight4 t n‖ :=
            Complex.abs_re_le_norm _
        _ = ‖Complex.exp ((riemannSiegelTheta t : ℂ) * I) - Complex.exp ((θ : ℂ) * I)‖ *
              ‖(n : ℂ) ^ (-((1 / 2 : ℂ) + (t : ℂ) * I))‖ * ‖ratAfeWeight4 t n‖ := by
            rw [norm_mul, norm_mul]
        _ ≤ |θ - riemannSiegelTheta t| * 1 * (21 / 20) :=
            mul_le_mul (mul_le_mul hexp_diff hn_le1 (norm_nonneg _) (abs_nonneg _))
              hW_norm (norm_nonneg _) (by positivity)
        _ = (21 / 20 : ℝ) * |θ - riemannSiegelTheta t| := by ring
    calc 2 * |∑ n ∈ Finset.Icc 1 N, (ratAfeTerm4 t (riemannSiegelTheta t) n - ratAfeTerm4 t θ n)|
        ≤ 2 * ∑ n ∈ Finset.Icc 1 N, |ratAfeTerm4 t (riemannSiegelTheta t) n - ratAfeTerm4 t θ n| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by norm_num)
      _ ≤ 2 * ∑ _n ∈ Finset.Icc 1 N, ((21 / 20 : ℝ) * |θ - riemannSiegelTheta t|) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by norm_num)
      _ = (21 / 10 : ℝ) * (N : ℝ) * |θ - riemannSiegelTheta t| := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hsplit : hardyZ t - ratAfe4 N t θ =
      (hardyZ t - ratAfe4 N t (riemannSiegelTheta t)) +
        (ratAfe4 N t (riemannSiegelTheta t) - ratAfe4 N t θ) := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith only [h1, hθ_diff])

end Nat.ExplicitPrimeAbundancy
