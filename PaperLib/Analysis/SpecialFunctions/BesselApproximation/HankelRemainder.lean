module

public import PaperLib.Analysis.SpecialFunctions.BesselApproximation.HankelAmplitudeBound

import PaperLib.Analysis.SpecialFunctions.BesselApproximation.SiegelBound
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sonin–Pólya Energy, Unrestricted Hankel Remainder Bounds, and Half-Integer Sharpness

This module establishes the unrestricted quantitative Weber–Watson–Hankel remainder theorem for
`Real.besselJ` on the full half-line `ν > -1 / 2`, `x > 0`, together with the trigonometric
extension to all integer orders and exactness/sharpness witnesses at half-integers:

1. **Real-order Sonin–Pólya energy (`Real.soninPolyaEnergy`)**:
   `E_SP(ν, x) = (1 - (ν^2 - 1 / 4) / x^2) * (x^(1 / 2) * J_ν(x))^2 + (u'(x))^2` where
   `u(t) = t^(1 / 2) * J_ν(t)`, monotonicity on `(0, ∞)` for `ν ≥ 1 / 2`, asymptotic limit
   `E_SP(ν, x) → 2 / π` as `x → ∞` for `ν > -1 / 2`, uniform bound `E_SP(ν, x) ≤ 2 / π`, and
   the pointwise turning-point inequality
   `(1 - (ν^2 - 1 / 4) / x^2) * x * J_ν(x)^2 ≤ 2 / π` for `√(ν^2 - 1 / 4) < x`.
2. **Sub-turning-point uniform bound**:
   `|J_ν(x)| ≤ √(2 / π)` for `1 / 2 ≤ ν` and `0 < x ≤ ν + 1 / 2`.
3. **Zero-term Hankel envelope**:
   `|J_ν(x)| ≤ √(2 / (π x)) * (|a_0(ν)| + |a_1(ν)| * x⁻¹)` for `-1 / 2 < ν` and `0 < x`.
4. **Unrestricted `K`-term remainder bound**:
   `|E_K(ν, x)| ≤ √(2 / (π x)) * (|a_K(ν)| * x^{-K} + |a_{K+1}(ν)| * x^{-(K+1)})`
   for every `K : ℕ`, `-1 / 2 < ν`, and `0 < x`.
5. **Trigonometric `2M`-term bound on `(-1 / 2, ∞) ∪ ℤ`**:
   `|J_ν(x) - hankelCosApprox ν M x|` is at most
   `√(2 / (π x)) * (|a_{2M}(ν)| x^{-2M} + |a_{2M+1}(ν)| x^{-(2M+1)})`
   for `-1 / 2 < ν` or `ν ∈ ℤ` and `0 < x`.
6. **Half-integer exactness and negative half-integer sharpness**:
   `J_{m + 1/2}(x) = hankelCosApprox (m + 1/2) M x` for `m < 2 M` and `0 < x`, and a strict
   violation of the `M = 1` bound at `(ν, x) = (-9 / 2, 1 / 10)`.

## Main declarations

* `Real.soninPolyaEnergy`, `Real.soninPolyaEnergy_def`,
  `Real.monotoneOn_soninPolyaEnergy`, `Real.tendsto_soninPolyaEnergy_atTop`,
  `Real.soninPolyaEnergy_le_two_div_pi`, `Real.one_sub_div_sq_mul_besselJ_sq_le`.
* `Real.abs_besselJ_le_sqrt_two_div_pi`, `Real.abs_besselJ_le_zero_term_hankel`,
  `Real.abs_hankelRemainder_le`, `Real.abs_besselJ_sub_hankelCosApprox_bound`.
* `Real.besselJ_natCast_add_half_eq_hankelCosApprox`,
  `Real.lt_abs_besselJ_sub_hankelCosApprox_neg_nine_halves`.

## References

* Paul G. Beckman, Michael O’Neil, *A Nonuniform Fast Hankel Transform*, arXiv:2411.09583 (2026)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Nat Topology Real

namespace Real

/-! ### 1. Real-order Sonin–Pólya energy -/

/-- Sonin–Pólya energy functional
`E_SP(ν, x) = (1 - (ν² - 1 / 4) / x²) (x^{1 / 2} J_ν(x))² + ((x^{1 / 2} J_ν(x))')²`. -/
def soninPolyaEnergy (ν x : ℝ) : ℝ :=
  (1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (x ^ (1 / 2 : ℝ) * besselJ ν x) ^ 2 +
    (deriv (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * besselJ ν t) x) ^ 2

/-- Unfolding formula for `Real.soninPolyaEnergy`. -/
theorem soninPolyaEnergy_def (ν x : ℝ) :
    soninPolyaEnergy ν x =
      (1 - (ν ^ 2 - 1 / 4) / x ^ 2) * (x ^ (1 / 2 : ℝ) * besselJ ν x) ^ 2 +
        (deriv (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * besselJ ν t) x) ^ 2 := by rfl

private lemma hasDerivAt_deriv_besselJ_of_pos (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ deriv (besselJ ν) t) (deriv (deriv (besselJ ν)) y) y := by
  have hev : deriv (besselJ ν) =ᶠ[𝓝 y] fun t ↦ (besselJ (ν - 1) t - besselJ (ν + 1) t) / 2 := by
    filter_upwards [eventually_gt_nhds hy] with t ht using deriv_besselJ_eq_sub_div ν ht
  have hd : HasDerivAt (fun t ↦ (besselJ (ν - 1) t - besselJ (ν + 1) t) / 2)
      (((besselJ ((ν - 1) - 1) y - besselJ ((ν - 1) + 1) y) / 2 -
        (besselJ ((ν + 1) - 1) y - besselJ ((ν + 1) + 1) y) / 2) / 2) y :=
    ((hasDerivAt_besselJ_div (ν - 1) hy).sub (hasDerivAt_besselJ_div (ν + 1) hy)).div_const 2
  have hd' := hd.congr_of_eventuallyEq hev
  simpa only [hd'.deriv] using hd'

private lemma hasDerivAt_rpow_half_mul_besselJ_local (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * besselJ ν t)
      (1 / (2 * √y) * besselJ ν y + √y * deriv (besselJ ν) y) y := by
  have hev : (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * besselJ ν t) =ᶠ[𝓝 y]
      fun t : ℝ ↦ √t * besselJ ν t := by
    filter_upwards [eventually_gt_nhds hy] with t ht
    rw [← sqrt_eq_rpow]
  have hd : HasDerivAt (fun t : ℝ ↦ √t * besselJ ν t)
      (1 / (2 * √y) * besselJ ν y + √y * deriv (besselJ ν) y) y :=
    (hasDerivAt_sqrt hy.ne').mul (hasDerivAt_besselJ ν hy).differentiableAt.hasDerivAt
  exact hd.congr_of_eventuallyEq hev

private lemma hasDerivAt_deriv_rpow_half_mul_besselJ_local (ν : ℝ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (deriv (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * besselJ ν t))
      (-(1 - (ν ^ 2 - 1 / 4) / y ^ 2) * (y ^ (1 / 2 : ℝ) * besselJ ν y)) y := by
  have hs : √y ≠ 0 := (sqrt_pos.mpr hy).ne'
  have hev : deriv (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * besselJ ν t) =ᶠ[𝓝 y]
      fun t : ℝ ↦ 1 / (2 * √t) * besselJ ν t + √t * deriv (besselJ ν) t := by
    filter_upwards [eventually_gt_nhds hy] with t ht
    exact (hasDerivAt_rpow_half_mul_besselJ_local ν ht).deriv
  have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 / (2 * √t)) (-(1 / (4 * y * √y))) y := by
    refine ((((hasDerivAt_sqrt hy.ne').const_mul 2).inv
      (mul_ne_zero two_ne_zero hs)).congr_of_eventuallyEq
      (Eventually.of_forall fun t ↦ one_div (2 * √t))).congr_deriv ?_
    field_simp [hy.ne', hs]
    rw [sq_sqrt hy.le]
    ring
  have hd_rhs : HasDerivAt (fun t : ℝ ↦ 1 / (2 * √t) * besselJ ν t + √t * deriv (besselJ ν) t)
      (-(1 - (ν ^ 2 - 1 / 4) / y ^ 2) * (y ^ (1 / 2 : ℝ) * besselJ ν y)) y := by
    refine ((hd_inv.mul (hasDerivAt_besselJ ν hy).differentiableAt.hasDerivAt).add
      ((hasDerivAt_sqrt hy.ne').mul (hasDerivAt_deriv_besselJ_of_pos ν hy))).congr_deriv ?_
    have hode := sq_mul_deriv_deriv_besselJ_add ν hy
    rw [← sqrt_eq_rpow]
    field_simp [hy.ne', hs]
    rw [sq_sqrt hy.le]
    linear_combination 8 * y * hode
  exact hd_rhs.congr_of_eventuallyEq hev

private lemma hasDerivAt_soninPolyaEnergy (ν : ℝ) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (soninPolyaEnergy ν)
      (2 * (ν ^ 2 - 1 / 4) / x ^ 3 * (x ^ (1 / 2 : ℝ) * besselJ ν x) ^ 2) x := by
  let u : ℝ → ℝ := fun t ↦ t ^ (1 / 2 : ℝ) * besselJ ν t
  have hu : HasDerivAt u (deriv u x) x :=
    (hasDerivAt_rpow_half_mul_besselJ_local ν hx).differentiableAt.hasDerivAt
  have hu2 : HasDerivAt (fun t ↦ (u t) ^ 2) (2 * u x * deriv u x) x :=
    ((hasDerivAt_pow 2 (u x)).comp x hu).congr_deriv (by ring)
  have hdu : HasDerivAt (deriv u) (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * u x) x :=
    hasDerivAt_deriv_rpow_half_mul_besselJ_local ν hx
  have hdu2 : HasDerivAt (fun t ↦ (deriv u t) ^ 2)
      (2 * deriv u x * (-(1 - (ν ^ 2 - 1 / 4) / x ^ 2) * u x)) x :=
    ((hasDerivAt_pow 2 (deriv u x)).comp x hdu).congr_deriv (by ring)
  have hp : HasDerivAt (fun t : ℝ ↦ 1 - (ν ^ 2 - 1 / 4) / t ^ 2)
      (2 * (ν ^ 2 - 1 / 4) / x ^ 3) x := by
    have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    have hdiv : HasDerivAt (fun t : ℝ ↦ (ν ^ 2 - 1 / 4) / t ^ 2)
        (-(ν ^ 2 - 1 / 4) * (2 * x) / (x ^ 2) ^ 2) x := by
      have hinv := (hsq.inv (pow_ne_zero 2 hx.ne')).const_mul (ν ^ 2 - 1 / 4)
      refine (hinv.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
        simp [div_eq_mul_inv])).congr_deriv ?_
      ring
    refine ((hasDerivAt_const x 1).sub hdiv).congr_deriv ?_
    field_simp [hx.ne']
    ring
  refine ((hp.mul hu2).add hdu2).congr_deriv ?_
  dsimp only [u]
  ring

/-- Monotonicity of `Real.soninPolyaEnergy ν` on `(0, ∞)` for `ν ≥ 1 / 2`. -/
theorem monotoneOn_soninPolyaEnergy {ν : ℝ} (hν : 1 / 2 ≤ ν) :
    MonotoneOn (soninPolyaEnergy ν) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi (0 : ℝ))
    (fun x hx ↦ (hasDerivAt_soninPolyaEnergy ν hx).continuousAt.continuousWithinAt)
    (fun x hx ↦ (hasDerivAt_soninPolyaEnergy ν
      (by rwa [interior_Ioi] at hx)).differentiableAt.differentiableWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  rw [(hasDerivAt_soninPolyaEnergy ν hx).deriv]
  have hν2 : 0 ≤ ν ^ 2 - 1 / 4 := by nlinarith
  exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hν2) (pow_nonneg hx.le 3)) (sq_nonneg _)

private lemma sqrt_mul_sqrt_two_div_pi_mul_x {x : ℝ} (hx : 0 < x) :
    x ^ (1 / 2 : ℝ) * sqrt (2 / (π * x)) = sqrt (2 / π) := by
  rw [← sqrt_eq_rpow, ← sqrt_mul hx.le]; congr 1; field_simp [hx.ne']

private lemma re_sq_add_I_mul_re_sq (w : ℂ) : w.re ^ 2 + (Complex.I * w).re ^ 2 = ‖w‖ ^ 2 := by
  have hsq : ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hsq, Complex.mul_re, Complex.I_re, Complex.I_im]; ring

/-- Asymptotic limit of `Real.soninPolyaEnergy ν` as `x → ∞`: `E_SP(ν, x) → 2 / π` for
all `-1 / 2 < ν`. -/
theorem tendsto_soninPolyaEnergy_atTop {ν : ℝ} (hν : -1 / 2 < ν) :
    Tendsto (soninPolyaEnergy ν) atTop (𝓝 (2 / π)) := by
  let c : ℝ := sqrt (2 / π)
  let u : ℝ → ℝ := fun y ↦ y ^ (1 / 2 : ℝ) * besselJ ν y
  let A : ℝ → ℂ := Complex.hankelAmplitude ν
  let z : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (hankelPhase ν y : ℂ))
  have hc_sq : c ^ 2 = 2 / π := sq_sqrt (by positivity)
  have hz_norm : ∀ y : ℝ, ‖z y‖ = 1 := fun y ↦ by
    dsimp only [z]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hz_deriv : ∀ y : ℝ, HasDerivAt z (Complex.I * z y) y := fun y ↦ by
    have h1 : HasDerivAt (hankelPhase ν) 1 y := by
      rw [show hankelPhase ν = fun t ↦ t - ν * π / 2 - π / 4 from funext (hankelPhase_def ν)]
      simpa only [sub_zero] using ((hasDerivAt_id' y).sub_const (ν * π / 2)).sub_const (π / 4)
    have hχ : HasDerivAt (fun t : ℝ ↦ (hankelPhase ν t : ℂ) * Complex.I) Complex.I y := by
      simpa using h1.ofReal_comp.mul_const Complex.I
    refine (hχ.cexp.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by
      dsimp only [z]; rw [mul_comm])).congr_deriv (by dsimp only [z]; simp [mul_comm])
  have hA_diff : ∀ {y : ℝ}, 0 < y → HasDerivAt A (deriv A y) y := fun {y} hy ↦
    ((Complex.contDiffOn_hankelAmplitude hν).differentiableOn (by simp)).differentiableAt
      (isOpen_Ioi.mem_nhds hy) |>.hasDerivAt
  have hu_eq : ∀ {y : ℝ}, 0 < y → u y = c * (z y * A y).re := fun {y} hy ↦ by
    dsimp only [u, c, z, A]
    rw [besselJ_eq_sqrt_mul_re_hankelAmplitude hν hy, ← mul_assoc,
      sqrt_mul_sqrt_two_div_pi_mul_x hy]
  have hdu_eq : ∀ {y : ℝ}, 0 < y →
      deriv u y = c * (Complex.I * (z y * A y) + z y * deriv A y).re := fun {y} hy ↦ by
    have hmul : HasDerivAt (fun t : ℝ ↦ c * (z t * A t).re)
        (c * (Complex.I * (z y * A y) + z y * deriv A y).re) y :=
      ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt y
        ((hz_deriv y).mul (hA_diff hy))).const_mul c).congr_deriv (by simp [mul_assoc])
    have hev : u =ᶠ[𝓝 y] fun t : ℝ ↦ c * (z t * A t).re := by
      filter_upwards [eventually_gt_nhds hy] with t ht using hu_eq ht
    rw [hev.deriv_eq, hmul.deriv]
  obtain ⟨C₁, hC₁, hA_bd⟩ := Complex.exists_hankelAmplitude_sub_sum_le hν 1
  obtain ⟨C₂, hC₂, hdA_bd⟩ := Complex.exists_iteratedDeriv_hankelAmplitude_sub_sum_le hν 1 1
  have hA_one : ∀ y : ℝ, 1 ≤ y → ‖A y - 1‖ ≤ C₁ * y ^ (-1 : ℝ) := fun y hy ↦ by
    simpa [A, Finset.range_one] using hA_bd y hy
  have hdA_one : ∀ y : ℝ, 1 ≤ y → ‖deriv A y‖ ≤ C₂ * y ^ (-2 : ℝ) := fun y hy ↦ by
    have h := hdA_bd y hy
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, neg_zero, zpow_zero,
      pow_zero, hankelCoeff_zero, Complex.ofReal_one, mul_one, iteratedDeriv_one,
      Nat.cast_one] at h
    have hd : deriv (fun t : ℝ ↦ A t - 1) y = deriv A y := by simp
    simpa [A, hd, show -((1 : ℝ) + 1) = -2 by norm_num] using h
  have hsqueeze : ∀ {f b : ℝ → ℝ}, Tendsto b atTop (𝓝 0) → (∀ᶠ y in atTop, |f y| ≤ b y) →
      Tendsto f atTop (𝓝 0) := fun hb hbd ↦
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hb.neg) hb
      (hbd.mono fun _ hy ↦ (abs_le.mp hy).1) (hbd.mono fun _ hy ↦ (abs_le.mp hy).2)
  have hA_lim : Tendsto A atTop (𝓝 1) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).const_mul C₁)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, hA_one⟩)
  have hdA_lim : Tendsto (fun y : ℝ ↦ ‖deriv A y‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul C₂)
      (Eventually.of_forall fun _ ↦ norm_nonneg _) (eventually_atTop.mpr ⟨1, hdA_one⟩)
  have hA_norm_sq : Tendsto (fun y : ℝ ↦ c ^ 2 * ‖A y‖ ^ 2) atTop (𝓝 (2 / π)) := by
    rw [← hc_sq]
    simpa only [norm_one, one_pow, mul_one] using ((hA_lim.norm.pow 2).const_mul (c ^ 2))
  have hA_bdd : ∀ y : ℝ, 1 ≤ y → ‖A y‖ ≤ 1 + C₁ := fun y hy ↦ by
    have hsub : ‖A y - 1‖ ≤ C₁ := (hA_one y hy).trans
      (mul_le_of_le_one_right hC₁ (by rw [rpow_neg_one]; exact inv_le_one_of_one_le₀ hy))
    calc ‖A y‖ = ‖1 + (A y - 1)‖ := by ring_nf
      _ ≤ ‖(1 : ℂ)‖ + ‖A y - 1‖ := norm_add_le _ _
      _ ≤ 1 + C₁ := by simpa using hsub
  have hz_dA : ∀ y : ℝ, |(z y * deriv A y).re| ≤ ‖deriv A y‖ := fun y ↦
    (Complex.abs_re_le_norm _).trans_eq <| by rw [norm_mul, hz_norm, one_mul]
  have h_err1 : Tendsto (fun y : ℝ ↦ -((ν ^ 2 - 1 / 4) / y ^ 2) * (u y) ^ 2) atTop (𝓝 0) := by
    let b : ℝ → ℝ := fun y ↦ |ν ^ 2 - 1 / 4| * (c ^ 2 * (1 + C₁) ^ 2) * y ^ (-2 : ℝ)
    have hb : Tendsto b atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).const_mul
          (|ν ^ 2 - 1 / 4| * (c ^ 2 * (1 + C₁) ^ 2))
    refine hsqueeze (b := b) hb (eventually_atTop.mpr ⟨1, fun y hy ↦ ?_⟩)
    have hy0 : 0 < y := zero_lt_one.trans_le hy
    have hu_bd : |u y| ≤ c * (1 + C₁) := by
      rw [hu_eq hy0, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans <| by
        rw [norm_mul, hz_norm, one_mul]; exact hA_bdd y hy) (sqrt_nonneg _)
    have hu2 : (u y) ^ 2 ≤ c ^ 2 * (1 + C₁) ^ 2 := by nlinarith [sq_abs (u y), abs_nonneg (u y)]
    rw [abs_mul, abs_neg, abs_div, abs_of_pos (sq_pos_of_pos hy0),
      abs_of_nonneg (sq_nonneg (u y))]
    calc |ν ^ 2 - 1 / 4| / y ^ 2 * (u y) ^ 2
        ≤ |ν ^ 2 - 1 / 4| / y ^ 2 * (c ^ 2 * (1 + C₁) ^ 2) := by gcongr
      _ = b y := by
          dsimp only [b]; rw [rpow_neg hy0.le, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
            rpow_natCast]; ring
  have h_err2 : Tendsto (fun y : ℝ ↦
      2 * c ^ 2 * (Complex.I * (z y * A y)).re * (z y * deriv A y).re) atTop (𝓝 0) := by
    refine hsqueeze (b := fun y ↦ 2 * c ^ 2 * (1 + C₁) * ‖deriv A y‖)
      (by simpa only [mul_zero] using hdA_lim.const_mul (2 * c ^ 2 * (1 + C₁)))
      (eventually_atTop.mpr ⟨1, fun y hy ↦ ?_⟩)
    have h1 : |(Complex.I * (z y * A y)).re| ≤ 1 + C₁ :=
      (Complex.abs_re_le_norm _).trans <| by
        rw [norm_mul, Complex.norm_I, one_mul, norm_mul, hz_norm, one_mul]; exact hA_bdd y hy
    have h2 := hz_dA y
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg c)]
    gcongr
  have h_err3 : Tendsto (fun y : ℝ ↦ c ^ 2 * ((z y * deriv A y).re) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using (hdA_lim.pow 2).const_mul (c ^ 2))
      (Eventually.of_forall fun _ ↦ by positivity) (Eventually.of_forall fun y ↦ ?_)
    have h2 := hz_dA y
    have hsq : ((z y * deriv A y).re) ^ 2 ≤ ‖deriv A y‖ ^ 2 := by
      nlinarith [sq_abs ((z y * deriv A y).re), abs_nonneg ((z y * deriv A y).re),
        norm_nonneg (deriv A y)]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
  have hsum : Tendsto (fun y : ℝ ↦ c ^ 2 * ‖A y‖ ^ 2 +
      (-((ν ^ 2 - 1 / 4) / y ^ 2) * (u y) ^ 2 +
        (2 * c ^ 2 * (Complex.I * (z y * A y)).re * (z y * deriv A y).re +
          c ^ 2 * ((z y * deriv A y).re) ^ 2))) atTop (𝓝 (2 / π)) := by
    simpa only [add_zero] using hA_norm_sq.add (h_err1.add (h_err2.add h_err3))
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hnorm_id : ((z y * A y).re) ^ 2 + ((Complex.I * (z y * A y)).re) ^ 2 = ‖A y‖ ^ 2 := by
    rw [re_sq_add_I_mul_re_sq, norm_mul, hz_norm, one_mul]
  rw [soninPolyaEnergy_def]
  change _ = (1 - (ν ^ 2 - 1 / 4) / y ^ 2) * (u y) ^ 2 + (deriv u y) ^ 2
  rw [hdu_eq hy, Complex.add_re]
  have hu_sq : (u y) ^ 2 = c ^ 2 * ((z y * A y).re) ^ 2 := by rw [hu_eq hy]; ring
  linear_combination -c ^ 2 * hnorm_id - hu_sq

/-- Uniform upper bound `soninPolyaEnergy ν x ≤ 2 / π` for `ν ≥ 1 / 2` and `x > 0`. -/
theorem soninPolyaEnergy_le_two_div_pi {ν x : ℝ} (hν : 1 / 2 ≤ ν) (hx : 0 < x) :
    soninPolyaEnergy ν x ≤ 2 / π :=
  ge_of_tendsto (tendsto_soninPolyaEnergy_atTop (by linarith : (-1 : ℝ) / 2 < ν))
    ((eventually_ge_atTop x).mono fun _ hy ↦ monotoneOn_soninPolyaEnergy hν hx (hx.trans_le hy) hy)

/-- Pointwise turning-point energy inequality
`(1 - (ν^2 - 1 / 4) / x^2) * x * J_ν(x)^2 ≤ 2 / π` for `ν ≥ 1 / 2` and
`√(ν^2 - 1 / 4) < x`. -/
theorem one_sub_div_sq_mul_besselJ_sq_le {ν x : ℝ} (hν : 1 / 2 ≤ ν)
    (hx : sqrt (ν ^ 2 - 1 / 4) < x) :
    (1 - (ν ^ 2 - 1 / 4) / x ^ 2) * x * besselJ ν x ^ 2 ≤ 2 / π := by
  have hx0 : 0 < x := (sqrt_nonneg _).trans_lt hx
  have hsp := soninPolyaEnergy_le_two_div_pi hν hx0
  rw [soninPolyaEnergy_def, show (x ^ (1 / 2 : ℝ) * besselJ ν x) ^ 2 = x * besselJ ν x ^ 2 by
    rw [mul_pow, ← sqrt_eq_rpow, sq_sqrt hx0.le]] at hsp
  linarith [sq_nonneg (deriv (fun t : ℝ ↦ t ^ (1 / 2 : ℝ) * besselJ ν t) x)]

/-! ### 2. Sub-turning-point uniform bound -/

/-- **Sub-turning-point uniform bound**: `|J_ν(x)| ≤ √(2 / π)` for every `1 / 2 ≤ ν` and
`0 < x ≤ ν + 1 / 2`. -/
theorem abs_besselJ_le_sqrt_two_div_pi {ν x : ℝ} (hν : 1 / 2 ≤ ν) (hx0 : 0 < x)
    (hx1 : x ≤ ν + 1 / 2) : |besselJ ν x| ≤ sqrt (2 / π) := by
  have hν_pos : 0 < ν := by linarith
  have hturn : ν + 1 / 2 ≤ sqrt (ν * (ν + 2)) := le_sqrt_of_sq_le (by nlinarith)
  have hJ_pos : 0 < besselJ ν x := besselJ_pos_of_le_sqrt_mul_add_two hν_pos hx0 (hx1.trans hturn)
  have hJ_mono : besselJ ν x ≤ besselJ ν (ν + 1 / 2) :=
    (strictMonoOn_besselJ_Icc_sqrt hν_pos).monotoneOn
      ⟨hx0.le, hx1.trans hturn⟩ ⟨by linarith, hturn⟩ hx1
  have hE := one_sub_div_sq_mul_besselJ_sq_le (x := ν + 1 / 2) hν
    ((sqrt_lt' (by linarith)).mpr (by nlinarith))
  have hfac : (1 - (ν ^ 2 - 1 / 4) / (ν + 1 / 2) ^ 2) * (ν + 1 / 2) = 1 := by
    field_simp [show ν + 1 / 2 ≠ 0 by linarith]; ring
  rw [hfac, one_mul] at hE
  rw [abs_of_pos hJ_pos]
  exact le_sqrt_of_sq_le ((pow_le_pow_left₀ hJ_pos.le hJ_mono 2).trans hE)

/-! ### 3. Zero-term Hankel envelope -/

/-- **Zero-term Hankel envelope**: for all `-1 / 2 < ν` and `0 < x`,
`|J_ν(x)| ≤ √(2 / (π x)) * (|a_0(ν)| + |a_1(ν)| * x⁻¹)`. -/
theorem abs_besselJ_le_zero_term_hankel {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    |besselJ ν x| ≤ sqrt (2 / (π * x)) * (|hankelCoeff ν 0| + |hankelCoeff ν 1| * x⁻¹) := by
  rw [hankelCoeff_zero, abs_one, hankelCoeff_one]
  by_cases hν_le : ν ≤ 1 / 2
  · have h0 := abs_hankelRemainder_le_of_le 0 hν (by simpa using hν_le) hx
    rw [hankelRemainder_zero, hankelCoeff_zero, abs_one, pow_zero, inv_one, mul_one, mul_one] at h0
    have hnonneg : 0 ≤ |(4 * ν ^ 2 - 1) / 8| * x⁻¹ := by positivity
    exact h0.trans (le_mul_of_one_le_right (sqrt_nonneg _) (by linarith))
  · push Not at hν_le
    have hν' : 1 / 2 ≤ ν := hν_le.le
    have ha_nn : 0 ≤ ν ^ 2 - 1 / 4 := by nlinarith
    rw [show (4 * ν ^ 2 - 1) / 8 = (ν ^ 2 - 1 / 4) / 2 by ring,
      abs_of_nonneg (div_nonneg ha_nn (by norm_num))]
    by_cases hx_le : x ≤ ν + 1 / 2
    · have hJ := abs_besselJ_le_sqrt_two_div_pi hν' hx hx_le
      have hsqrt_id : sqrt (2 / π) = sqrt (2 / (π * x)) * sqrt x := by
        rw [← sqrt_mul (by positivity : 0 ≤ 2 / (π * x))]; congr 1; field_simp [hx.ne']
      have hsqrt_le : sqrt x ≤ sqrt (ν + 1 / 2) := sqrt_le_sqrt hx_le
      have hturn_le : sqrt (ν + 1 / 2) ≤ 1 + (ν - 1 / 2) / 2 :=
        sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
      have hfrac : (ν - 1 / 2) / 2 ≤ (ν ^ 2 - 1 / 4) / 2 * x⁻¹ := by
        rw [show (ν ^ 2 - 1 / 4) / 2 * x⁻¹ = (ν - 1 / 2) / 2 * ((ν + 1 / 2) / x) by ring]
        exact le_mul_of_one_le_right (by linarith) ((one_le_div hx).mpr hx_le)
      calc |besselJ ν x| ≤ sqrt (2 / π) := hJ
        _ = sqrt (2 / (π * x)) * sqrt x := hsqrt_id
        _ ≤ sqrt (2 / (π * x)) * (1 + (ν ^ 2 - 1 / 4) / 2 * x⁻¹) :=
            mul_le_mul_of_nonneg_left (by linarith) (sqrt_nonneg _)
    · push Not at hx_le
      have hE := one_sub_div_sq_mul_besselJ_sq_le hν'
        ((sqrt_lt' (by linarith) |>.mpr (by nlinarith)).trans hx_le)
      set a : ℝ := ν ^ 2 - 1 / 4
      have ha_le : a ≤ x ^ 2 - x := by dsimp only [a]; nlinarith
      have hpoly : 0 ≤ 4 * x ^ 3 + a * x ^ 2 - 4 * x ^ 2 - 4 * a * x - a ^ 2 := by
        rw [show 4 * x ^ 3 + a * x ^ 2 - 4 * x ^ 2 - 4 * a * x - a ^ 2 =
          x ^ 2 * (x - 1) + (x ^ 2 - x - a) * (a + 3 * x) by ring]
        exact add_nonneg (mul_nonneg (sq_nonneg _) (by linarith))
          (mul_nonneg (by linarith) (by linarith))
      have hc_pos : 0 < 1 - a / x ^ 2 := by
        rw [sub_pos, div_lt_one (sq_pos_of_pos hx)]; nlinarith
      have hfac_ge : 1 ≤ (1 - a / x ^ 2) * (1 + a / 2 * x⁻¹) ^ 2 := by
        have hdiff : (1 - a / x ^ 2) * (1 + a / 2 * x⁻¹) ^ 2 - 1 =
            a * (4 * x ^ 3 + a * x ^ 2 - 4 * x ^ 2 - 4 * a * x - a ^ 2) / (4 * x ^ 4) := by
          field_simp [hx.ne']; ring
        linarith [show 0 ≤ (1 - a / x ^ 2) * (1 + a / 2 * x⁻¹) ^ 2 - 1 by
          rw [hdiff]; exact div_nonneg (mul_nonneg ha_nn hpoly) (by positivity)]
      have h1 : x * besselJ ν x ^ 2 ≤ (2 / π) / (1 - a / x ^ 2) :=
        (le_div_iff₀ hc_pos).mpr (by linarith [hE])
      have h2 : (1 - a / x ^ 2)⁻¹ ≤ (1 + a / 2 * x⁻¹) ^ 2 := by
        rw [inv_eq_one_div, div_le_iff₀ hc_pos]; linarith
      have hsq_le : besselJ ν x ^ 2 ≤ (2 / (π * x)) * (1 + a / 2 * x⁻¹) ^ 2 := by
        have h4 : x * besselJ ν x ^ 2 ≤ (2 / π) * (1 + a / 2 * x⁻¹) ^ 2 :=
          h1.trans (by rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left h2 (by positivity))
        calc besselJ ν x ^ 2 = (x * besselJ ν x ^ 2) / x := by field_simp [hx.ne']
          _ ≤ ((2 / π) * (1 + a / 2 * x⁻¹) ^ 2) / x := div_le_div_of_nonneg_right h4 hx.le
          _ = (2 / (π * x)) * (1 + a / 2 * x⁻¹) ^ 2 := by ring
      have hsqrt_le := sqrt_le_sqrt hsq_le
      rwa [sqrt_sq_eq_abs, sqrt_mul (by positivity), sqrt_sq (by positivity)] at hsqrt_le

/-! ### 4. Unrestricted quantitative Weber–Watson–Hankel `K`-term remainder bound -/

private lemma hankelCoeff_pos_of_sub_half_lt {ν : ℝ} {k : ℕ} (hk : (k : ℝ) - 1 / 2 < ν) :
    0 < hankelCoeff ν k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [hankelCoeff_succ]
    have hprev := ih (by push_cast at hk; linarith)
    have hfac : 0 < 4 * ν ^ 2 - (2 * (k : ℝ) + 1) ^ 2 := by
      rw [show 4 * ν ^ 2 - (2 * (k : ℝ) + 1) ^ 2 =
        (2 * ν - (2 * (k : ℝ) + 1)) * (2 * ν + (2 * (k : ℝ) + 1)) by ring]
      push_cast at hk
      exact mul_pos (by linarith) (by linarith [k.cast_nonneg (α := ℝ)])
    positivity

private lemma abs_hankelRemainder_le_of_le_succ (K : ℕ) {ν x : ℝ} (hν_lo : -1 / 2 < ν)
    (hν_hi : ν ≤ (K : ℝ) + 3 / 2) (hx : 0 < x) :
    |hankelRemainder ν K x| ≤ sqrt (2 / (π * x)) *
      (|hankelCoeff ν K| * (x ^ K)⁻¹ + |hankelCoeff ν (K + 1)| * (x ^ (K + 1))⁻¹) := by
  have hle := abs_hankelRemainder_le_of_le (K + 1) hν_lo (by push_cast; linarith) hx
  let term : ℂ := Complex.I ^ K * (hankelCoeff ν K : ℂ) * ((x ^ K : ℝ)⁻¹ : ℂ)
  have hdiff : hankelRemainder ν K x = hankelRemainder ν (K + 1) x +
      sqrt (2 / (π * x)) * (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * term).re := by
    rw [hankelRemainder_def, hankelRemainder_def, Complex.hankelPartialSum_succ]
    dsimp only [term]; rw [mul_add, Complex.add_re]; ring
  have hterm_norm : |(Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * term).re| ≤
      |hankelCoeff ν K| * (x ^ K)⁻¹ := by
    refine (Complex.abs_re_le_norm _).trans_eq ?_
    rw [norm_mul, show Complex.I * (hankelPhase ν x : ℂ) = (hankelPhase ν x : ℂ) * Complex.I by
      ring, Complex.norm_exp_ofReal_mul_I, one_mul]
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hx K))]
  rw [hdiff]
  calc |hankelRemainder ν (K + 1) x +
          sqrt (2 / (π * x)) * (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * term).re|
      ≤ |hankelRemainder ν (K + 1) x| +
          |sqrt (2 / (π * x)) * (Complex.exp (Complex.I * (hankelPhase ν x : ℂ)) * term).re| :=
        abs_add_le _ _
    _ ≤ sqrt (2 / (π * x)) * |hankelCoeff ν (K + 1)| * (x ^ (K + 1))⁻¹ +
          sqrt (2 / (π * x)) * (|hankelCoeff ν K| * (x ^ K)⁻¹) := by
        gcongr; rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
        exact mul_le_mul_of_nonneg_left hterm_norm (sqrt_nonneg _)
    _ = sqrt (2 / (π * x)) *
          (|hankelCoeff ν K| * (x ^ K)⁻¹ + |hankelCoeff ν (K + 1)| * (x ^ (K + 1))⁻¹) := by ring

private lemma hankelCoeff_ratio_regime2 (K r : ℕ) (δ : ℝ) :
    hankelCoeff ((K : ℝ) + 3 / 2 + δ) (r + 1) =
      hankelCoeff ((K : ℝ) + 3 / 2 + δ) r *
        (((K : ℝ) - (r : ℝ) + 1 + δ) * ((K : ℝ) + (r : ℝ) + 2 + δ) /
          (2 * ((r : ℝ) + 1))) := by
  rw [hankelCoeff_succ]; field_simp [show (r : ℝ) + 1 ≠ 0 by positivity]; ring

private lemma abs_hankelRemainder_regime2_large (K : ℕ) (hK : 1 ≤ K) {δ x : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hx_lo : (43 / 20 : ℝ) * sqrt δ ≤ x) :
    |hankelRemainder ((K : ℝ) + 3 / 2 + δ) K x| ≤ sqrt (2 / (π * x)) *
      (|hankelCoeff ((K : ℝ) + 3 / 2 + δ) K| * (x ^ K)⁻¹ +
        |hankelCoeff ((K : ℝ) + 3 / 2 + δ) (K + 1)| * (x ^ (K + 1))⁻¹) := by
  set ν : ℝ := (K : ℝ) + 3 / 2 + δ
  have hx : 0 < x := lt_of_lt_of_le (mul_pos (by norm_num) (sqrt_pos.mpr hδ0)) hx_lo
  have hν_lo : -1 / 2 < ν := by dsimp only [ν]; linarith [K.cast_nonneg (α := ℝ)]
  have hν_hi : ν ≤ ((K + 2 : ℕ) : ℝ) + 1 / 2 := by dsimp only [ν]; push_cast; linarith
  have haK : 0 < hankelCoeff ν K := hankelCoeff_pos_of_sub_half_lt (by dsimp only [ν]; linarith)
  have haK1 : 0 < hankelCoeff ν (K + 1) :=
    hankelCoeff_pos_of_sub_half_lt (by dsimp only [ν]; push_cast; linarith)
  have haK2 : 0 < hankelCoeff ν (K + 2) :=
    hankelCoeff_pos_of_sub_half_lt (by dsimp only [ν]; push_cast; linarith)
  let U : ℝ := hankelCoeff ν K * (x ^ K)⁻¹
  let V : ℝ := hankelCoeff ν (K + 1) * (x ^ (K + 1))⁻¹
  let W : ℝ := hankelCoeff ν (K + 2) * (x ^ (K + 2))⁻¹
  have hU_pos : 0 < U := by positivity
  have hV_pos : 0 < V := by positivity
  have hW_pos : 0 < W := by positivity
  have hrem_norm : ‖Complex.hankelAmplitude ν x - Complex.hankelPartialSum ν (K + 2) x‖ ≤ W := by
    simpa only [abs_of_pos haK2] using
      Complex.norm_hankelAmplitude_sub_hankelPartialSum_le (K + 2) hν_lo hν_hi hx
  have hdiff_norm :
      ‖Complex.hankelPartialSum ν (K + 2) x - Complex.hankelPartialSum ν K x‖ =
        sqrt (U ^ 2 + V ^ 2) := by
    rw [Complex.hankelPartialSum_succ, Complex.hankelPartialSum_succ]
    have hfac : Complex.hankelPartialSum ν K x +
          Complex.I ^ K * (hankelCoeff ν K : ℂ) * ((x ^ K : ℝ)⁻¹ : ℂ) +
          Complex.I ^ (K + 1) * (hankelCoeff ν (K + 1) : ℂ) * ((x ^ (K + 1) : ℝ)⁻¹ : ℂ) -
          Complex.hankelPartialSum ν K x =
        Complex.I ^ K * ((U : ℂ) + Complex.I * (V : ℂ)) := by
      dsimp only [U, V]; rw [pow_succ]; push_cast; ring
    rw [hfac, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    have hsq : ‖(U : ℂ) + Complex.I * (V : ℂ)‖ ^ 2 = U ^ 2 + V ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, zero_mul,
        Complex.I_im, Complex.ofReal_im, mul_zero, sub_self, add_zero, Complex.add_im,
        Complex.mul_im, one_mul, zero_add]; ring
    rw [← hsq, sqrt_sq (norm_nonneg _)]
  have hA_bd : ‖Complex.hankelAmplitude ν x - Complex.hankelPartialSum ν K x‖ ≤
      sqrt (U ^ 2 + V ^ 2) + W := by
    rw [show Complex.hankelAmplitude ν x - Complex.hankelPartialSum ν K x =
      (Complex.hankelPartialSum ν (K + 2) x - Complex.hankelPartialSum ν K x) +
        (Complex.hankelAmplitude ν x - Complex.hankelPartialSum ν (K + 2) x) by ring]
    exact (norm_add_le _ _).trans (by rw [hdiff_norm]; gcongr)
  let v : ℝ := V / U; let w : ℝ := W / U; let lam : ℝ := δ / x
  have hv_pos : 0 < v := div_pos hV_pos hU_pos
  have hw_pos : 0 < w := div_pos hW_pos hU_pos
  have hlam_pos : 0 < lam := div_pos hδ0 hx
  have hv_le : v ≤ 5 / 4 * (1 + δ) / x := by
    have hK_real : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have hrat := hankelCoeff_ratio_regime2 K K δ
    change hankelCoeff ν (K + 1) = hankelCoeff ν K *
      (((K : ℝ) - (K : ℝ) + 1 + δ) * ((K : ℝ) + (K : ℝ) + 2 + δ) / (2 * ((K : ℝ) + 1))) at hrat
    have hv_eq : v = hankelCoeff ν (K + 1) / hankelCoeff ν K / x := by
      dsimp only [v, V, U]; rw [pow_succ]; field_simp [haK.ne', pow_ne_zero K hx.ne', hx.ne']
    rw [hv_eq, hrat, mul_div_cancel_left₀ _ haK.ne']
    exact div_le_div_of_nonneg_right ((div_le_iff₀ (by linarith)).mpr (by nlinarith)) hx.le
  have hw_le : w ≤ lam * v := by
    have hrat := hankelCoeff_ratio_regime2 K (K + 1) δ
    change hankelCoeff ν (K + 2) = hankelCoeff ν (K + 1) *
      (((K : ℝ) - ((K + 1 : ℕ) : ℝ) + 1 + δ) * ((K : ℝ) + ((K + 1 : ℕ) : ℝ) + 2 + δ) /
        (2 * (((K + 1 : ℕ) : ℝ) + 1))) at hrat
    have hfac_le : ((K : ℝ) - ((K + 1 : ℕ) : ℝ) + 1 + δ) *
        ((K : ℝ) + ((K + 1 : ℕ) : ℝ) + 2 + δ) / (2 * (((K + 1 : ℕ) : ℝ) + 1)) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]; push_cast; nlinarith [K.cast_nonneg (α := ℝ)]
    have hwv_eq : w / v = hankelCoeff ν (K + 2) / hankelCoeff ν (K + 1) / x := by
      dsimp only [w, v, W, V]; rw [pow_succ x (K + 1)]
      field_simp [haK1.ne', haK.ne', pow_ne_zero (K + 1) hx.ne', hx.ne']
    exact (div_le_iff₀ hv_pos).mp (by
      rw [hwv_eq, hrat, mul_div_cancel_left₀ _ haK1.ne']
      exact div_le_div_of_nonneg_right hfac_le hx.le)
  have hlam_le : lam ≤ 20 / 43 := by
    have hsqrt_le : δ ≤ sqrt δ :=
      (mul_self_sqrt hδ0.le).symm.trans_le (mul_le_of_le_one_right (sqrt_nonneg _)
        (sqrt_le_one.mpr hδ1))
    exact (div_le_iff₀ hx).mpr (by linarith)
  have hlam_v_le : lam * v ≤ 1000 / 1849 := by
    have hx_sq : (1849 / 400 : ℝ) * δ ≤ x ^ 2 := by
      have h1 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (43 / 20) * sqrt δ) hx_lo 2
      rw [mul_pow, sq_sqrt hδ0.le] at h1; linarith
    have h54 : lam * v ≤ (5 / 4 * δ * (1 + δ)) / x ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hv_le hlam_pos.le
      dsimp only [lam] at hmul ⊢
      exact hmul.trans_eq (by ring)
    calc lam * v ≤ (5 / 4 * δ * (1 + δ)) / x ^ 2 := h54
      _ ≤ (5 / 4 * δ * 2) / ((1849 / 400 : ℝ) * δ) :=
          div_le_div₀ (by positivity) (by nlinarith) (by positivity) hx_sq
      _ = 1000 / 1849 := by field_simp [hδ0.ne']; norm_num
  have hw_lt : w < 1 + v := by
    have : lam * v < v := by nlinarith
    linarith
  have hquad_pos : 0 ≤ 2 * v - 2 * (1 + v) * w + w ^ 2 := by
    have hmono : 2 * v - 2 * (1 + v) * (lam * v) + (lam * v) ^ 2 ≤
        2 * v - 2 * (1 + v) * w + w ^ 2 := by
      have h_rhs : 0 ≤ (lam * v - w) * (2 * (1 + v) - (lam * v + w)) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith [show (2 * v - 2 * (1 + v) * w + w ^ 2) -
        (2 * v - 2 * (1 + v) * (lam * v) + (lam * v) ^ 2) =
        (lam * v - w) * (2 * (1 + v) - (lam * v + w)) by ring]
    have hge : 0 ≤ v * (2 - 2 * lam - (2 - lam) * (lam * v)) :=
      mul_nonneg hv_pos.le (by nlinarith)
    linarith [show 2 * v - 2 * (1 + v) * (lam * v) + (lam * v) ^ 2 =
      v * (2 - 2 * lam - (2 - lam) * (lam * v)) by ring]
  have hunit : sqrt (1 + v ^ 2) + w ≤ 1 + v := by
    linarith [sqrt_le_iff.mpr ⟨by linarith, (by linarith : 1 + v ^ 2 ≤ (1 + v - w) ^ 2)⟩]
  have hUVW : sqrt (U ^ 2 + V ^ 2) + W ≤ U + V := by
    have hmul := mul_le_mul_of_nonneg_left hunit hU_pos.le
    have h_lhs : U * (sqrt (1 + v ^ 2) + w) = sqrt (U ^ 2 + V ^ 2) + W := by
      rw [mul_add, ← sqrt_sq hU_pos.le, ← sqrt_mul (sq_nonneg U), sqrt_sq hU_pos.le]
      dsimp only [v, w]; congr 1
      · congr 1; field_simp [hU_pos.ne']
      · field_simp [hU_pos.ne']
    have h_rhs : U * (1 + v) = U + V := by dsimp only [v]; field_simp [hU_pos.ne']
    linarith
  calc |hankelRemainder ν K x|
      ≤ sqrt (2 / (π * x)) * ‖Complex.hankelAmplitude ν x - Complex.hankelPartialSum ν K x‖ :=
        abs_hankelRemainder_le_sqrt_mul_norm_sub hν_lo K hx
    _ ≤ sqrt (2 / (π * x)) * (U + V) := mul_le_mul_of_nonneg_left (hA_bd.trans hUVW) (sqrt_nonneg _)
    _ = sqrt (2 / (π * x)) *
          (|hankelCoeff ν K| * (x ^ K)⁻¹ + |hankelCoeff ν (K + 1)| * (x ^ (K + 1))⁻¹) := by
        dsimp only [U, V]; rw [abs_of_pos haK, abs_of_pos haK1]


private lemma gamma_five_halves_add_ge {δ : ℝ} (hδ : 0 ≤ δ) :
    2 * Real.exp (-1) ≤ Gamma (5 / 2 + δ) := by
  have hs_pos : 0 < 5 / 2 + δ := by linarith
  rw [Gamma_eq_integral hs_pos]
  have hint_g := GammaIntegral_convergent hs_pos
  have hint_lin : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u) (Ioi 1) :=
    ((GammaIntegral_convergent (by norm_num : (0 : ℝ) < 2)).mono_set
      (Ioi_subset_Ioi zero_le_one)).congr_fun
      (fun u _ ↦ by dsimp only; rw [show (2 : ℝ) - 1 = 1 by norm_num, rpow_one]) measurableSet_Ioi
  have heval : ∫ u in Ioi (1 : ℝ), Real.exp (-u) * u = 2 * Real.exp (-1) := by
    let g : ℝ → ℝ := fun u ↦ -(u + 1) * Real.exp (-u)
    have hderiv : ∀ u ∈ Ici (1 : ℝ), HasDerivAt g (Real.exp (-u) * u) u := fun u _ ↦
      ((((hasDerivAt_id' u).add_const 1).neg).mul (hasDerivAt_id' u).neg.exp).congr_deriv
        (by simp only [Pi.neg_apply]; ring)
    have hpos : ∀ u ∈ Ioi (1 : ℝ), 0 ≤ Real.exp (-u) * u := fun u hu ↦
      mul_nonneg (Real.exp_pos _).le (zero_le_one.trans (mem_Ioi.mp hu).le)
    have htend : Tendsto g atTop (𝓝 0) := by
      have hsum : Tendsto (fun u : ℝ ↦ -(u ^ 1 * Real.exp (-u) + u ^ 0 * Real.exp (-u)))
          atTop (𝓝 0) := by
        simpa only [add_zero, neg_zero] using
          ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).add
            (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 0)).neg
      exact hsum.congr fun u ↦ by dsimp only [g]; rw [pow_zero, pow_one]; ring
    rw [integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hpos htend]; dsimp only [g]; ring
  have hmono_on : ∫ u in Ioi (1 : ℝ), Real.exp (-u) * u ≤
      ∫ u in Ioi (1 : ℝ), Real.exp (-u) * u ^ (5 / 2 + δ - 1) :=
    setIntegral_mono_on hint_lin (hint_g.mono_set (Ioi_subset_Ioi zero_le_one))
      measurableSet_Ioi fun u hu ↦ mul_le_mul_of_nonneg_left (by
        simpa only [rpow_one] using Real.rpow_le_rpow_of_exponent_le
          (mem_Ioi.mp hu).le (by linarith : (1 : ℝ) ≤ 5 / 2 + δ - 1)) (Real.exp_pos _).le
  have hmono_set : ∫ u in Ioi (1 : ℝ), Real.exp (-u) * u ^ (5 / 2 + δ - 1) ≤
      ∫ u in Ioi (0 : ℝ), Real.exp (-u) * u ^ (5 / 2 + δ - 1) :=
    setIntegral_mono_set hint_g (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact mul_nonneg (Real.exp_pos _).le (rpow_nonneg (mem_Ioi.mp hu).le _))
      (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
  linarith

private lemma gamma_nat_add_five_halves_add_ge (K : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    2 * Real.exp (-1) * (∏ j ∈ Finset.range K, ((j : ℝ) + 5 / 2 + δ)) ≤
      Gamma ((K : ℝ) + 5 / 2 + δ) := by
  induction K with
  | zero => simpa using gamma_five_halves_add_ge hδ
  | succ K ih =>
    rw [Finset.prod_range_succ, Nat.cast_add, Nat.cast_one,
      show (K : ℝ) + 1 + 5 / 2 + δ = ((K : ℝ) + 5 / 2 + δ) + 1 by ring,
      Gamma_add_one (by positivity)]
    calc 2 * Real.exp (-1) *
          ((∏ j ∈ Finset.range K, ((j : ℝ) + 5 / 2 + δ)) * ((K : ℝ) + 5 / 2 + δ))
        = (2 * Real.exp (-1) * ∏ j ∈ Finset.range K, ((j : ℝ) + 5 / 2 + δ)) *
            ((K : ℝ) + 5 / 2 + δ) := by ring
      _ ≤ ((K : ℝ) + 5 / 2 + δ) * Gamma ((K : ℝ) + 5 / 2 + δ) := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left ih (by positivity)

private lemma hankelCoeff_ge_prod (K : ℕ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (∏ j ∈ Finset.range K, ((j : ℝ) + 2 + δ)) ≤ hankelCoeff ((K : ℝ) + 3 / 2 + δ) K := by
  have hmain : ∀ m ≤ K,
      (∏ r ∈ Finset.range m, ((K : ℝ) - (r : ℝ) + 1 + δ)) ≤
        hankelCoeff ((K : ℝ) + 3 / 2 + δ) m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      have hm_le : m ≤ K := Nat.le_of_succ_le hm
      have ha_pos : 0 ≤ hankelCoeff ((K : ℝ) + 3 / 2 + δ) m :=
        (hankelCoeff_pos_of_sub_half_lt
          (by linarith [show (m : ℝ) ≤ (K : ℝ) by exact_mod_cast hm_le])).le
      rw [Finset.prod_range_succ, hankelCoeff_ratio_regime2 K m δ]
      have hmK : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hm
      have hfac1 : 0 ≤ (K : ℝ) - (m : ℝ) + 1 + δ := by linarith
      have hfac2 : 1 ≤ ((K : ℝ) + (m : ℝ) + 2 + δ) / (2 * ((m : ℝ) + 1)) :=
        (one_le_div (by positivity)).mpr (by linarith)
      calc (∏ r ∈ Finset.range m, ((K : ℝ) - (r : ℝ) + 1 + δ)) * ((K : ℝ) - (m : ℝ) + 1 + δ)
          ≤ hankelCoeff ((K : ℝ) + 3 / 2 + δ) m * ((K : ℝ) - (m : ℝ) + 1 + δ) :=
            mul_le_mul_of_nonneg_right (ih hm_le) hfac1
        _ ≤ hankelCoeff ((K : ℝ) + 3 / 2 + δ) m * ((K : ℝ) - (m : ℝ) + 1 + δ) *
              (((K : ℝ) + (m : ℝ) + 2 + δ) / (2 * ((m : ℝ) + 1))) :=
            le_mul_of_one_le_right (mul_nonneg ha_pos hfac1) hfac2
        _ = hankelCoeff ((K : ℝ) + 3 / 2 + δ) m *
              (((K : ℝ) - (m : ℝ) + 1 + δ) * ((K : ℝ) + (m : ℝ) + 2 + δ) /
                (2 * ((m : ℝ) + 1))) := by ring
  have hprod : ∏ j ∈ Finset.range K, ((j : ℝ) + 2 + δ) =
      ∏ r ∈ Finset.range K, ((K : ℝ) - (r : ℝ) + 1 + δ) := by
    rw [← Finset.prod_range_reflect (fun j ↦ ((j : ℝ) + 2 + δ)) K]
    refine Finset.prod_congr rfl fun r hr ↦ ?_
    have hr_lt : r < K := Finset.mem_range.mp hr
    rw [Nat.cast_sub (by omega : r ≤ K - 1), Nat.cast_sub (by omega : 1 ≤ K)]
    push_cast; ring
  rw [hprod]; exact hmain K le_rfl

private lemma hankelPartialSum_regime2_small_one_le {δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hx0 : 0 < x) (hx_hi : x < (43 / 20 : ℝ) * sqrt δ) :
    ‖Complex.hankelPartialSum ((1 : ℕ) + 3 / 2 + δ) 1 x‖ ≤
      (43 / 60 : ℝ) * hankelCoeff ((1 : ℕ) + 3 / 2 + δ) 1 * (x ^ 1)⁻¹ := by
  set ν : ℝ := (1 : ℕ) + 3 / 2 + δ
  have hs : sqrt δ ≤ 1 := sqrt_le_one.mpr hδ1
  have h3s : 3 * sqrt δ ≤ 2 + δ := by nlinarith [sq_sqrt hδ0.le, sqrt_nonneg δ]
  have hx_bound : x / (2 + δ) ≤ 43 / 60 := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have ha1 : hankelCoeff ν 1 = (2 + δ) * (3 + δ) / 2 := by
    dsimp only [ν]; rw [hankelCoeff_one]; push_cast; ring
  rw [Complex.hankelPartialSum_one, norm_one, pow_one, ha1]
  have hfac : x / ((2 + δ) * (3 + δ) / 2) ≤ x / (2 + δ) :=
    (div_le_div_iff₀ (by positivity) (by positivity)).mpr
      (mul_le_mul_of_nonneg_left (by nlinarith) hx0.le)
  have h1 : x ≤ (43 / 60 : ℝ) * ((2 + δ) * (3 + δ) / 2) :=
    (div_le_iff₀ (by positivity)).mp (hfac.trans hx_bound)
  calc (1 : ℝ) = x * x⁻¹ := (mul_inv_cancel₀ hx0.ne').symm
    _ ≤ (43 / 60 : ℝ) * ((2 + δ) * (3 + δ) / 2) * x⁻¹ :=
        mul_le_mul_of_nonneg_right h1 (inv_nonneg.mpr hx0.le)

private lemma hankelCoeff_div_succ_regime2_le (K r : ℕ) {δ c : ℝ} (hc : 0 < c)
    (h : c ≤ ((K : ℝ) - (r : ℝ) + 1 + δ) * ((K : ℝ) + (r : ℝ) + 2 + δ) /
      (2 * ((r : ℝ) + 1))) (ha : 0 < hankelCoeff ((K : ℝ) + 3 / 2 + δ) r) :
    hankelCoeff ((K : ℝ) + 3 / 2 + δ) r / hankelCoeff ((K : ℝ) + 3 / 2 + δ) (r + 1) ≤ c⁻¹ := by
  have hr := hankelCoeff_ratio_regime2 K r δ
  have ha1 : 0 < hankelCoeff ((K : ℝ) + 3 / 2 + δ) (r + 1) := by
    rw [hr]; exact mul_pos ha (lt_of_lt_of_le hc h)
  rw [inv_eq_one_div, div_le_div_iff₀ ha1 hc, one_mul, hr]
  exact mul_le_mul_of_nonneg_left h ha.le

private lemma hankelPartialSum_regime2_small_ge_two_le {K : ℕ} (hK : 2 ≤ K) {δ x : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hx0 : 0 < x) (hx_hi : x < (43 / 20 : ℝ) * sqrt δ) :
    ‖Complex.hankelPartialSum ((K : ℝ) + 3 / 2 + δ) K x‖ ≤
      (172 / 111 : ℝ) * hankelCoeff ((K : ℝ) + 3 / 2 + δ) K * (x ^ K)⁻¹ := by
  set ν : ℝ := (K : ℝ) + 3 / 2 + δ
  have ha_pos : ∀ j ≤ K, 0 < hankelCoeff ν j := fun j hj ↦
    hankelCoeff_pos_of_sub_half_lt (by
      have hjK : (j : ℝ) ≤ (K : ℝ) := by exact_mod_cast hj
      dsimp only [ν]; linarith)
  have hsum_norm : ‖Complex.hankelPartialSum ν K x‖ ≤
      ∑ j ∈ Finset.range K, hankelCoeff ν j * (x ^ j)⁻¹ := by
    rw [Complex.hankelPartialSum_def]
    refine (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun j hj ↦ ?_)
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul,
      Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (ha_pos j (Finset.mem_range.mp hj).le),
      abs_of_pos (inv_pos.mpr (pow_pos hx0 j))]
  have haK_pos : 0 < hankelCoeff ν K := ha_pos K le_rfl
  have hrat_one : hankelCoeff ν (K - 1) / hankelCoeff ν K ≤ (2 + δ)⁻¹ := by
    have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
    have h := hankelCoeff_div_succ_regime2_le K (K - 1) (c := 2 + δ) (by positivity) (by
      rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one, le_div_iff₀ (by linarith)]
      nlinarith) (ha_pos (K - 1) (by omega))
    simpa only [ν, show K - 1 + 1 = K by omega] using h
  have hrat_m : ∀ m : ℕ, 2 ≤ m → m ≤ K →
      hankelCoeff ν (K - m) / hankelCoeff ν K ≤
        1 / ((2 + δ) * (3 + δ)) * (1 / 4 : ℝ) ^ (m - 2) := by
    intro m hm2
    induction m, hm2 using Nat.le_induction with
    | base =>
      intro _
      have hstep : hankelCoeff ν (K - 2) / hankelCoeff ν (K - 1) ≤ (3 + δ)⁻¹ := by
        have hK_real : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
        have h := hankelCoeff_div_succ_regime2_le K (K - 2) (c := 3 + δ) (by positivity) (by
          rw [Nat.cast_sub (by omega : 2 ≤ K), Nat.cast_two, le_div_iff₀ (by linarith)]
          nlinarith) (ha_pos (K - 2) (by omega))
        simpa only [ν, show K - 2 + 1 = K - 1 by omega] using h
      have hprod : hankelCoeff ν (K - 2) / hankelCoeff ν K =
          (hankelCoeff ν (K - 2) / hankelCoeff ν (K - 1)) *
            (hankelCoeff ν (K - 1) / hankelCoeff ν K) := by
        field_simp [(ha_pos (K - 1) (by omega)).ne', haK_pos.ne']
      rw [hprod, Nat.sub_self, pow_zero, mul_one]
      calc (hankelCoeff ν (K - 2) / hankelCoeff ν (K - 1)) *
            (hankelCoeff ν (K - 1) / hankelCoeff ν K)
          ≤ (3 + δ)⁻¹ * (2 + δ)⁻¹ :=
            mul_le_mul hstep hrat_one
              (div_nonneg (ha_pos _ (by omega)).le haK_pos.le) (by positivity)
        _ = 1 / ((2 + δ) * (3 + δ)) := by field_simp
    | succ m hm2 ih =>
      intro hmK
      have hih := ih (Nat.le_of_succ_le hmK)
      have hstep : hankelCoeff ν (K - (m + 1)) / hankelCoeff ν (K - m) ≤ (4 : ℝ)⁻¹ := by
        have hm_real : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        have hmK_real : (m : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hmK
        have h := hankelCoeff_div_succ_regime2_le K (K - (m + 1)) (c := 4) (by norm_num) (by
          rw [Nat.cast_sub hmK, Nat.cast_add, Nat.cast_one, le_div_iff₀ (by linarith)]
          nlinarith) (ha_pos (K - (m + 1)) (by omega))
        simpa only [ν, show K - (m + 1) + 1 = K - m by omega] using h
      have hprod : hankelCoeff ν (K - (m + 1)) / hankelCoeff ν K =
          (hankelCoeff ν (K - (m + 1)) / hankelCoeff ν (K - m)) *
            (hankelCoeff ν (K - m) / hankelCoeff ν K) := by
        field_simp [(ha_pos (K - m) (by omega)).ne', haK_pos.ne']
      rw [hprod, show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ]
      calc (hankelCoeff ν (K - (m + 1)) / hankelCoeff ν (K - m)) *
            (hankelCoeff ν (K - m) / hankelCoeff ν K)
          ≤ (4 : ℝ)⁻¹ * (1 / ((2 + δ) * (3 + δ)) * (1 / 4 : ℝ) ^ (m - 2)) :=
            mul_le_mul hstep hih
              (div_nonneg (ha_pos _ (by omega)).le haK_pos.le) (by positivity)
        _ = 1 / ((2 + δ) * (3 + δ)) * ((1 / 4 : ℝ) ^ (m - 2) * (1 / 4 : ℝ)) := by ring
  have hs : sqrt δ ≤ 1 := sqrt_le_one.mpr hδ1
  have hx_lt_43 : x < 43 / 20 := by nlinarith
  have hx_over_2 : x / (2 + δ) ≤ 43 / 60 := by
    have h3s : 3 * sqrt δ ≤ 2 + δ := by nlinarith [sq_sqrt hδ0.le, sqrt_nonneg δ]
    exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  have hsum_split : (∑ j ∈ Finset.range K, hankelCoeff ν j * (x ^ j)⁻¹) /
      (hankelCoeff ν K * (x ^ K)⁻¹) ≤ 172 / 111 := by
    have hK_eq : K = (K - 1) + 1 := by omega
    rw [hK_eq, Finset.sum_range_succ, ← hK_eq, add_div, Finset.sum_div]
    have hlast : hankelCoeff ν (K - 1) * (x ^ (K - 1))⁻¹ / (hankelCoeff ν K * (x ^ K)⁻¹) ≤
        43 / 60 := by
      have hpow : (x ^ (K - 1))⁻¹ / (x ^ K)⁻¹ = x := by
        nth_rw 2 [hK_eq]; rw [pow_succ]; field_simp [hx0.ne', pow_ne_zero (K - 1) hx0.ne']
      rw [show hankelCoeff ν (K - 1) * (x ^ (K - 1))⁻¹ / (hankelCoeff ν K * (x ^ K)⁻¹) =
        (hankelCoeff ν (K - 1) / hankelCoeff ν K) * ((x ^ (K - 1))⁻¹ / (x ^ K)⁻¹) by ring, hpow]
      calc (hankelCoeff ν (K - 1) / hankelCoeff ν K) * x
          ≤ (2 + δ)⁻¹ * x := mul_le_mul_of_nonneg_right hrat_one hx0.le
        _ = x / (2 + δ) := by ring
        _ ≤ 43 / 60 := hx_over_2
    have hhead : ∑ j ∈ Finset.range (K - 1),
        hankelCoeff ν j * (x ^ j)⁻¹ / (hankelCoeff ν K * (x ^ K)⁻¹) ≤ 1849 / 2220 := by
      rw [← Finset.sum_range_reflect (fun j ↦
        hankelCoeff ν j * (x ^ j)⁻¹ / (hankelCoeff ν K * (x ^ K)⁻¹)) (K - 1)]
      have hterm : ∀ t ∈ Finset.range (K - 1),
          hankelCoeff ν (K - 1 - 1 - t) * (x ^ (K - 1 - 1 - t))⁻¹ /
              (hankelCoeff ν K * (x ^ K)⁻¹) ≤
            (x ^ 2 / ((2 + δ) * (3 + δ))) * (x / 4) ^ t := fun t ht ↦ by
        have ht_lt : t < K - 1 := Finset.mem_range.mp ht
        have hK_sub : K = (K - (t + 2)) + (t + 2) := by omega
        have hpow : (x ^ (K - (t + 2)))⁻¹ / (x ^ K)⁻¹ = x ^ (t + 2) := by
          nth_rw 2 [hK_sub]; rw [pow_add]; field_simp [hx0.ne', pow_ne_zero (K - (t + 2)) hx0.ne']
        rw [show K - 1 - 1 - t = K - (t + 2) by omega,
          show hankelCoeff ν (K - (t + 2)) * (x ^ (K - (t + 2)))⁻¹ /
              (hankelCoeff ν K * (x ^ K)⁻¹) =
            (hankelCoeff ν (K - (t + 2)) / hankelCoeff ν K) *
              ((x ^ (K - (t + 2)))⁻¹ / (x ^ K)⁻¹) by ring, hpow]
        have hr := hrat_m (t + 2) (by omega) (by omega)
        rw [show t + 2 - 2 = t by omega] at hr
        calc (hankelCoeff ν (K - (t + 2)) / hankelCoeff ν K) * x ^ (t + 2)
            ≤ (1 / ((2 + δ) * (3 + δ)) * (1 / 4 : ℝ) ^ t) * x ^ (t + 2) :=
              mul_le_mul_of_nonneg_right hr (pow_nonneg hx0.le _)
          _ = (x ^ 2 / ((2 + δ) * (3 + δ))) * (x / 4) ^ t := by
              simp only [pow_add, div_pow, one_pow]; ring
      have hgeom : ∑ t ∈ Finset.range (K - 1), (x / 4) ^ t ≤ 4 / (4 - x) := by
        rw [geom_sum_eq (by linarith : x / 4 ≠ 1)]
        have h1 : ((x / 4) ^ (K - 1) - 1) / (x / 4 - 1) =
            (1 - (x / 4) ^ (K - 1)) / (1 - x / 4) := by
          rw [← neg_div_neg_eq (1 - (x / 4) ^ (K - 1)) (1 - x / 4)]; congr 1 <;> ring
        rw [h1]
        calc (1 - (x / 4) ^ (K - 1)) / (1 - x / 4)
            ≤ 1 / (1 - x / 4) := div_le_div_of_nonneg_right
                (by linarith [pow_nonneg (by linarith : 0 ≤ x / 4) (K - 1)]) (by linarith)
          _ = 4 / (4 - x) := by field_simp [show (4 : ℝ) - x ≠ 0 by linarith]
      have hx2_le : x ^ 2 ≤ (1849 / 400 : ℝ) * δ := by
        have h1 := pow_le_pow_left₀ hx0.le hx_hi.le 2
        rw [mul_pow, sq_sqrt hδ0.le] at h1; linarith
      calc ∑ t ∈ Finset.range (K - 1),
              hankelCoeff ν (K - 1 - 1 - t) * (x ^ (K - 1 - 1 - t))⁻¹ /
                (hankelCoeff ν K * (x ^ K)⁻¹)
          ≤ (x ^ 2 / ((2 + δ) * (3 + δ))) * ∑ t ∈ Finset.range (K - 1), (x / 4) ^ t := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
        _ ≤ (x ^ 2 / ((2 + δ) * (3 + δ))) * (4 / (4 - x)) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ (((1849 / 400 : ℝ) * δ) / (12 * δ)) * (4 / (37 / 20 : ℝ)) :=
            mul_le_mul (div_le_div₀ (by positivity) hx2_le (by positivity) (by nlinarith))
              (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith))
              (div_nonneg (by norm_num) (by linarith)) (by positivity)
        _ = 1849 / 2220 := by field_simp [hδ0.ne']; norm_num
    linarith
  have hden_pos : 0 < hankelCoeff ν K * (x ^ K)⁻¹ := by positivity
  exact hsum_norm.trans (((div_le_iff₀ hden_pos).mp hsum_split).trans_eq (by ring))

private lemma besselJ_regime2_small_le (K : ℕ) (hK : 1 ≤ K) {δ x : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hx0 : 0 < x) (hx_hi : x < (43 / 20 : ℝ) * sqrt δ) :
    |besselJ ((K : ℝ) + 3 / 2 + δ) x| ≤
      (if K = 1 then (55 / 100 : ℝ) else 15 / 100) *
        sqrt (2 / (π * x)) * hankelCoeff ((K : ℝ) + 3 / 2 + δ) K * (x ^ K)⁻¹ := by
  set ν : ℝ := (K : ℝ) + 3 / 2 + δ
  have hν_lo : -1 / 2 < ν := by dsimp only [ν]; linarith [K.cast_nonneg (α := ℝ)]
  have hJ := abs_besselJ_le_div_Gamma hν_lo hx0
  have haK_pos : 0 < hankelCoeff ν K :=
    hankelCoeff_pos_of_sub_half_lt (by dsimp only [ν]; linarith)
  rw [show ν + 1 = (K : ℝ) + 5 / 2 + δ by dsimp only [ν]; ring] at hJ
  have hx_lt_43 : x < 43 / 20 := by nlinarith [sqrt_le_one.mpr hδ1]
  have hx_div_2_rpow : (x / 2) ^ ν = x ^ ν / (2 : ℝ) ^ ν := div_rpow hx0.le (by norm_num) _
  have hpow_2_split : (2 : ℝ) ^ ν = (2 : ℝ) ^ (K + 1) * sqrt 2 * (2 : ℝ) ^ δ := by
    dsimp only [ν]
    rw [show (K : ℝ) + 3 / 2 + δ = (((K + 1 : ℕ) : ℝ) + (1 / 2 : ℝ)) + δ by push_cast; ring,
      rpow_add (by norm_num), rpow_add (by norm_num), rpow_natCast, ← sqrt_eq_rpow]
  have hsqrt_id : sqrt (2 / (π * x)) = sqrt 2 / sqrt π * x ^ (-(1 / 2 : ℝ)) := by
    rw [show 2 / (π * x) = (2 / π) * x⁻¹ by ring, sqrt_mul (by positivity),
      sqrt_div (by norm_num), rpow_neg hx0.le, ← sqrt_eq_rpow, sqrt_inv]
  have h_e_lt : Real.exp 1 < 3 := Real.exp_one_lt_three
  have h_pi_lt : sqrt π < 2 := (sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have h_rpow_ratio : ∀ n : ℕ,
      (x ^ ((n : ℝ) + δ)) / (2 : ℝ) ^ δ ≤ (43 / 40 : ℝ) * ((43 / 20 : ℝ) * sqrt δ) ^ n := by
    intro n
    have h4 : (43 / 20 : ℝ) ^ δ / (2 : ℝ) ^ δ = (43 / 40 : ℝ) ^ δ := by
      rw [← div_rpow (by norm_num) (by norm_num)]; norm_num
    have h5 : (43 / 40 : ℝ) ^ δ ≤ 43 / 40 := by
      simpa only [rpow_one] using
        rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 43 / 40) hδ1
    calc x ^ ((n : ℝ) + δ) / (2 : ℝ) ^ δ
        = x ^ n * (x ^ δ / (2 : ℝ) ^ δ) := by rw [rpow_add hx0, rpow_natCast]; ring
      _ ≤ ((43 / 20 : ℝ) * sqrt δ) ^ n * ((43 / 20 : ℝ) ^ δ / (2 : ℝ) ^ δ) :=
          mul_le_mul (pow_le_pow_left₀ hx0.le hx_hi.le n)
            (div_le_div_of_nonneg_right (rpow_le_rpow hx0.le hx_lt_43.le hδ0.le) (by positivity))
            (by positivity) (by positivity)
      _ ≤ ((43 / 20 : ℝ) * sqrt δ) ^ n * (43 / 40 : ℝ) := by rw [h4]; gcongr
      _ = (43 / 40 : ℝ) * ((43 / 20 : ℝ) * sqrt δ) ^ n := by ring
  have h_num_eq : x ^ ν / (sqrt 2 / sqrt π * x ^ (-(1 / 2 : ℝ)) * (x ^ K)⁻¹) =
      sqrt (π / 2) * x ^ ((2 * K + 2 : ℕ) + δ) := by
    have hpow : x ^ ν = x ^ ((2 * K + 2 : ℕ) + δ) * x ^ (-(1 / 2 : ℝ)) * (x ^ K)⁻¹ := by
      rw [← rpow_natCast x K, ← rpow_neg hx0.le, ← rpow_add hx0, ← rpow_add hx0]
      congr 1; dsimp only [ν]; push_cast; ring
    rw [hpow, sqrt_div Real.pi_pos.le]
    field_simp [(rpow_pos_of_pos hx0 _).ne', inv_ne_zero (pow_ne_zero K hx0.ne'),
      (sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr Real.pi_pos).ne']
  have f1 : δ / (5 / 2 + δ) ≤ 2 / 7 := by rw [div_le_iff₀ (by positivity)]; linarith
  have f2 : δ / (2 + δ) ≤ 1 / 3 := by rw [div_le_iff₀ (by positivity)]; linarith
  have f3 : 1 / (3 + δ) ≤ 1 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  rcases eq_or_lt_of_le hK with rfl | hK2
  · simp only [↓reduceIte]
    have ha1 : hankelCoeff ν 1 = (2 + δ) * (3 + δ) / 2 := by
      dsimp only [ν]; rw [hankelCoeff_one]; push_cast; ring
    have hG1 : 2 * Real.exp (-1) * (5 / 2 + δ) ≤ Gamma ((1 : ℕ) + 5 / 2 + δ) := by
      simpa using gamma_nat_add_five_halves_add_ge 1 hδ0.le
    have hx_pow : x ^ ((4 : ℕ) + δ) / (2 : ℝ) ^ δ ≤
        (43 / 40 : ℝ) * (43 / 20 : ℝ) ^ 4 * δ ^ 2 := by
      have h := h_rpow_ratio 4
      rw [mul_pow, show (sqrt δ) ^ 4 = δ ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, sq_sqrt hδ0.le]] at h
      simpa only [Nat.cast_ofNat, mul_assoc] using h
    have hδ_fac : δ ^ 2 / ((5 / 2 + δ) * (2 + δ) * (3 + δ)) ≤ 2 / 63 := by
      calc δ ^ 2 / ((5 / 2 + δ) * (2 + δ) * (3 + δ))
          = (δ / (5 / 2 + δ)) * (δ / (2 + δ)) * (1 / (3 + δ)) := by field_simp
        _ ≤ (2 / 7 : ℝ) * (1 / 3) * (1 / 3) := by gcongr
        _ = 2 / 63 := by norm_num
    have hden_pos : 0 < sqrt (2 / (π * x)) * hankelCoeff ν 1 * (x ^ 1)⁻¹ := by positivity
    rw [mul_assoc (55 / 100 : ℝ), mul_assoc (55 / 100 : ℝ), ← div_le_iff₀ hden_pos]
    calc |besselJ ν x| / (sqrt (2 / (π * x)) * hankelCoeff ν 1 * (x ^ 1)⁻¹)
        ≤ ((x / 2) ^ ν / Gamma ((1 : ℕ) + 5 / 2 + δ)) /
            (sqrt (2 / (π * x)) * hankelCoeff ν 1 * (x ^ 1)⁻¹) :=
          div_le_div_of_nonneg_right hJ hden_pos.le
      _ = (sqrt (π / 2) * x ^ ((4 : ℕ) + δ)) /
            (((2 : ℝ) ^ (1 + 1) * sqrt 2 * (2 : ℝ) ^ δ) *
              Gamma ((1 : ℕ) + 5 / 2 + δ) * hankelCoeff ν 1) := by
          rw [hx_div_2_rpow, hpow_2_split, hsqrt_id, ← h_num_eq]; ring
      _ ≤ (sqrt (π / 2) * x ^ ((4 : ℕ) + δ)) /
            (((2 : ℝ) ^ (1 + 1) * sqrt 2 * (2 : ℝ) ^ δ) *
              (2 * Real.exp (-1) * (5 / 2 + δ)) * ((2 + δ) * (3 + δ) / 2)) := by
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_; rw [ha1]; gcongr
      _ = (Real.exp 1 * sqrt π) / 8 * (x ^ ((4 : ℕ) + δ) / (2 : ℝ) ^ δ) /
            ((5 / 2 + δ) * (2 + δ) * (3 + δ)) := by
          rw [Real.exp_neg, sqrt_div Real.pi_pos.le]
          field_simp [Real.exp_ne_zero 1, (sqrt_pos.mpr two_pos).ne']
          rw [sq_sqrt (by norm_num)]; norm_num
      _ ≤ (3 * 2) / 8 * ((43 / 40 : ℝ) * (43 / 20 : ℝ) ^ 4 * δ ^ 2) /
            ((5 / 2 + δ) * (2 + δ) * (3 + δ)) := by gcongr
      _ = 6 / 8 * ((43 / 40 : ℝ) * (43 / 20 : ℝ) ^ 4) *
            (δ ^ 2 / ((5 / 2 + δ) * (2 + δ) * (3 + δ))) := by ring
      _ ≤ 6 / 8 * ((43 / 40 : ℝ) * (43 / 20 : ℝ) ^ 4) * (2 / 63) := by gcongr
      _ ≤ 55 / 100 := by norm_num
  · have hne1 : K ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, K = m + 2 := ⟨K - 2, by omega⟩
    have hG_split : 2 * Real.exp (-1) * ((5 / 2 + δ) * (7 / 2 + δ) *
        ∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 5 / 2 + δ)) ≤ Gamma ((m + 2 : ℕ) + 5 / 2 + δ) := by
      have hG := gamma_nat_add_five_halves_add_ge (m + 2) hδ0.le
      rw [Finset.prod_range_succ', Finset.prod_range_succ'] at hG
      refine le_trans (le_of_eq ?_) hG; push_cast; ring_nf
    have ha_split : (2 + δ) * (3 + δ) * ∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 2 + δ) ≤
        hankelCoeff ν (m + 2) := by
      have ha := hankelCoeff_ge_prod (m + 2) hδ0.le
      rw [Finset.prod_range_succ', Finset.prod_range_succ'] at ha
      refine le_trans (le_of_eq ?_) ha; push_cast; ring_nf
    have hprod_step : x ^ (2 * m) ≤ 2 ^ m *
        ((∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 5 / 2 + δ)) *
          (∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 2 + δ))) := by
      have h_lhs : x ^ (2 * m) = ∏ _ ∈ Finset.range m, x ^ 2 := by simp [pow_mul]
      have h_rhs : 2 ^ m * ((∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 5 / 2 + δ)) *
            (∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 2 + δ))) =
          ∏ j ∈ Finset.range m, 2 * ((j : ℝ) + 2 + 5 / 2 + δ) * ((j : ℝ) + 2 + 2 + δ) := by
        simp [Finset.prod_mul_distrib, mul_assoc]
      rw [h_lhs, h_rhs]
      refine Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg x) fun j _ ↦ ?_
      have hx_sq : x ^ 2 ≤ (43 / 20 : ℝ) ^ 2 := pow_le_pow_left₀ hx0.le hx_lt_43.le 2
      exact hx_sq.trans (by nlinarith [j.cast_nonneg (α := ℝ)])
    have hx_split : x ^ ((2 * (m + 2) + 2 : ℕ) + δ) = x ^ (2 * m) * x ^ ((6 : ℕ) + δ) := by
      rw [← rpow_natCast x (2 * m), ← rpow_add hx0]; congr 1; push_cast; ring
    have hx_pow6 : x ^ ((6 : ℕ) + δ) / (2 : ℝ) ^ δ ≤
        (43 / 40 : ℝ) * (43 / 20 : ℝ) ^ 6 * δ ^ 3 := by
      have h := h_rpow_ratio 6
      rw [mul_pow, show (sqrt δ) ^ 6 = δ ^ 3 by
        rw [show (6 : ℕ) = 2 * 3 by norm_num, pow_mul, sq_sqrt hδ0.le]] at h
      simpa only [Nat.cast_ofNat, mul_assoc] using h
    have hδ_fac : δ ^ 3 / ((5 / 2 + δ) * (7 / 2 + δ) * (2 + δ) * (3 + δ)) ≤ 4 / 567 := by
      have f4 : δ / (7 / 2 + δ) ≤ 2 / 9 := by rw [div_le_iff₀ (by positivity)]; linarith
      calc δ ^ 3 / ((5 / 2 + δ) * (7 / 2 + δ) * (2 + δ) * (3 + δ))
          = (δ / (5 / 2 + δ)) * (δ / (7 / 2 + δ)) * (δ / (2 + δ)) * (1 / (3 + δ)) := by
            field_simp
        _ ≤ (2 / 7 : ℝ) * (2 / 9) * (1 / 3) * (1 / 3) := by gcongr
        _ = 4 / 567 := by norm_num
    have hden_pos : 0 < sqrt (2 / (π * x)) * hankelCoeff ν (m + 2) * (x ^ (m + 2))⁻¹ := by
      positivity
    rw [mul_assoc (15 / 100 : ℝ), mul_assoc (15 / 100 : ℝ), ← div_le_iff₀ hden_pos]
    calc |besselJ ν x| / (sqrt (2 / (π * x)) * hankelCoeff ν (m + 2) * (x ^ (m + 2))⁻¹)
        ≤ ((x / 2) ^ ν / Gamma (((m + 2 : ℕ) : ℝ) + 5 / 2 + δ)) /
            (sqrt (2 / (π * x)) * hankelCoeff ν (m + 2) * (x ^ (m + 2))⁻¹) :=
          div_le_div_of_nonneg_right hJ hden_pos.le
      _ = (sqrt (π / 2) * x ^ ((2 * (m + 2) + 2 : ℕ) + δ)) /
            (((2 : ℝ) ^ (m + 2 + 1) * sqrt 2 * (2 : ℝ) ^ δ) *
              Gamma (((m + 2 : ℕ) : ℝ) + 5 / 2 + δ) * hankelCoeff ν (m + 2)) := by
          rw [hx_div_2_rpow, hpow_2_split, hsqrt_id, ← h_num_eq]; ring
      _ ≤ (sqrt (π / 2) * (x ^ (2 * m) * x ^ ((6 : ℕ) + δ))) /
            (((2 : ℝ) ^ (m + 2 + 1) * sqrt 2 * (2 : ℝ) ^ δ) *
              (2 * Real.exp (-1) * ((5 / 2 + δ) * (7 / 2 + δ) *
                ∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 5 / 2 + δ))) *
              ((2 + δ) * (3 + δ) * ∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 2 + δ))) := by
          rw [hx_split]
          refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
          have h2 : 0 ≤ 2 * Real.exp (-1) * ((5 / 2 + δ) * (7 / 2 + δ) *
              ∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 5 / 2 + δ)) :=
            mul_nonneg (by positivity)
              (mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ by positivity))
          have h3 : 0 ≤ (2 + δ) * (3 + δ) *
              ∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 2 + δ) :=
            mul_nonneg (by positivity) (Finset.prod_nonneg fun j _ ↦ by positivity)
          have hG' : 2 * Real.exp (-1) * ((5 / 2 + δ) * (7 / 2 + δ) *
              ∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 5 / 2 + δ)) ≤
              Gamma (((m + 2 : ℕ) : ℝ) + 5 / 2 + δ) := by simpa using hG_split
          gcongr
      _ = ((Real.exp 1 * sqrt π) / 32 * (x ^ ((6 : ℕ) + δ) / (2 : ℝ) ^ δ) /
              ((5 / 2 + δ) * (7 / 2 + δ) * (2 + δ) * (3 + δ))) *
            (x ^ (2 * m) / (2 ^ m * ((∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 5 / 2 + δ)) *
              (∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 2 + δ))))) := by
          have hP1 : (∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 5 / 2 + δ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
          have hP2 : (∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 2 + δ)) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
          rw [Real.exp_neg, sqrt_div Real.pi_pos.le,
            show (2 : ℝ) ^ (m + 2 + 1) = 8 * (2 : ℝ) ^ m by
              rw [show m + 2 + 1 = m + 3 by omega, pow_add]; ring]
          field_simp [Real.exp_ne_zero 1, (sqrt_pos.mpr two_pos).ne', hP1, hP2]
          rw [sq_sqrt (by norm_num)]; norm_num
      _ ≤ ((3 * 2) / 32 * ((43 / 40 : ℝ) * (43 / 20 : ℝ) ^ 6 * δ ^ 3) /
              ((5 / 2 + δ) * (7 / 2 + δ) * (2 + δ) * (3 + δ))) * 1 := by
          have hP_pos : 0 < 2 ^ m * ((∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 5 / 2 + δ)) *
              (∏ j ∈ Finset.range m, ((j : ℝ) + 2 + 2 + δ))) :=
            mul_pos (by positivity)
              (mul_pos (Finset.prod_pos fun j _ ↦ by positivity)
                (Finset.prod_pos fun j _ ↦ by positivity))
          have hrat_prod := (div_le_one hP_pos).mpr hprod_step
          gcongr
      _ = 6 / 32 * ((43 / 40 : ℝ) * (43 / 20 : ℝ) ^ 6) *
            (δ ^ 3 / ((5 / 2 + δ) * (7 / 2 + δ) * (2 + δ) * (3 + δ))) := by ring
      _ ≤ 6 / 32 * ((43 / 40 : ℝ) * (43 / 20 : ℝ) ^ 6) * (4 / 567) := by gcongr
      _ ≤ 15 / 100 := by norm_num

private lemma abs_hankelRemainder_regime2_small (K : ℕ) (hK : 1 ≤ K) {δ x : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hx0 : 0 < x) (hx_hi : x < (43 / 20 : ℝ) * sqrt δ) :
    |hankelRemainder ((K : ℝ) + 3 / 2 + δ) K x| ≤ sqrt (2 / (π * x)) *
      (|hankelCoeff ((K : ℝ) + 3 / 2 + δ) K| * (x ^ K)⁻¹ +
        |hankelCoeff ((K : ℝ) + 3 / 2 + δ) (K + 1)| * (x ^ (K + 1))⁻¹) := by
  set ν : ℝ := (K : ℝ) + 3 / 2 + δ
  have haK_pos : 0 < hankelCoeff ν K :=
    hankelCoeff_pos_of_sub_half_lt (by dsimp only [ν]; linarith)
  have haK1_pos : 0 < hankelCoeff ν (K + 1) :=
    hankelCoeff_pos_of_sub_half_lt (by dsimp only [ν]; push_cast; linarith)
  have htri : |hankelRemainder ν K x| ≤
      |besselJ ν x| + sqrt (2 / (π * x)) * ‖Complex.hankelPartialSum ν K x‖ := by
    rw [hankelRemainder_def]
    refine (abs_sub _ _).trans ?_; gcongr
    rw [abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    refine mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans_eq ?_) (sqrt_nonneg _)
    rw [norm_mul, show Complex.I * (hankelPhase ν x : ℂ) = (hankelPhase ν x : ℂ) * Complex.I by
      ring, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hrhs_ge : sqrt (2 / (π * x)) * (83 / 43 : ℝ) * hankelCoeff ν K * (x ^ K)⁻¹ ≤
      sqrt (2 / (π * x)) *
        (|hankelCoeff ν K| * (x ^ K)⁻¹ + |hankelCoeff ν (K + 1)| * (x ^ (K + 1))⁻¹) := by
    have ha_ratio : (1 + δ) * hankelCoeff ν K ≤ hankelCoeff ν (K + 1) := by
      have hr := hankelCoeff_ratio_regime2 K K δ
      change hankelCoeff ν (K + 1) = hankelCoeff ν K *
        (((K : ℝ) - (K : ℝ) + 1 + δ) * ((K : ℝ) + (K : ℝ) + 2 + δ) / (2 * ((K : ℝ) + 1))) at hr
      rw [hr]
      have hfac : 1 ≤ ((K : ℝ) + (K : ℝ) + 2 + δ) / (2 * ((K : ℝ) + 1)) :=
        (one_le_div (by positivity)).mpr (by linarith)
      calc (1 + δ) * hankelCoeff ν K = hankelCoeff ν K * (1 + δ) * 1 := by ring
        _ ≤ hankelCoeff ν K * (1 + δ) * (((K : ℝ) + (K : ℝ) + 2 + δ) / (2 * ((K : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left hfac (by positivity)
        _ = _ := by ring
    have h1_amgm : (83 / 43 : ℝ) ≤ 1 + (1 + δ) / x := by
      have h_sq : 2 * sqrt δ ≤ 1 + δ := by nlinarith [sq_nonneg (sqrt δ - 1), sq_sqrt hδ0.le]
      have : (40 / 43 : ℝ) < (1 + δ) / x := (lt_div_iff₀ hx0).mpr (by nlinarith)
      linarith
    rw [abs_of_pos haK_pos, abs_of_pos haK1_pos]
    calc sqrt (2 / (π * x)) * (83 / 43 : ℝ) * hankelCoeff ν K * (x ^ K)⁻¹
        = sqrt (2 / (π * x)) * ((83 / 43 : ℝ) * hankelCoeff ν K * (x ^ K)⁻¹) := by ring
      _ ≤ sqrt (2 / (π * x)) * ((1 + (1 + δ) / x) * hankelCoeff ν K * (x ^ K)⁻¹) := by gcongr
      _ = sqrt (2 / (π * x)) *
            (hankelCoeff ν K * (x ^ K)⁻¹ + ((1 + δ) * hankelCoeff ν K) * (x ^ (K + 1))⁻¹) := by
          rw [pow_succ]; field_simp [hx0.ne', pow_ne_zero K hx0.ne']
      _ ≤ sqrt (2 / (π * x)) *
            (hankelCoeff ν K * (x ^ K)⁻¹ + hankelCoeff ν (K + 1) * (x ^ (K + 1))⁻¹) := by gcongr
  have hJ := besselJ_regime2_small_le K hK hδ0 hδ1 hx0 hx_hi
  dsimp only [ν] at htri
  rcases eq_or_lt_of_le hK with rfl | hK2
  · simp only [↓reduceIte] at hJ
    have hS := mul_le_mul_of_nonneg_left (hankelPartialSum_regime2_small_one_le hδ0 hδ1 hx0 hx_hi)
      (sqrt_nonneg (2 / (π * x)))
    have h83 : (55 / 100 + 43 / 60 : ℝ) * sqrt (2 / (π * x)) * hankelCoeff ν 1 * (x ^ 1)⁻¹ ≤
        sqrt (2 / (π * x)) * (83 / 43 : ℝ) * hankelCoeff ν 1 * (x ^ 1)⁻¹ := by
      have hnum : (55 / 100 + 43 / 60 : ℝ) ≤ 83 / 43 := by norm_num
      nlinarith [mul_nonneg (mul_nonneg (sqrt_nonneg (2 / (π * x))) haK_pos.le)
        (inv_nonneg.mpr (pow_nonneg hx0.le 1))]
    exact (htri.trans (by dsimp only [ν] at h83 ⊢; linarith)).trans (h83.trans hrhs_ge)
  · have hne1 : K ≠ 1 := by omega
    simp only [hne1, ↓reduceIte] at hJ
    have hS := mul_le_mul_of_nonneg_left
      (hankelPartialSum_regime2_small_ge_two_le hK2 hδ0 hδ1 hx0 hx_hi)
      (sqrt_nonneg (2 / (π * x)))
    have h83 : (15 / 100 + 172 / 111 : ℝ) * sqrt (2 / (π * x)) * hankelCoeff ν K * (x ^ K)⁻¹ ≤
        sqrt (2 / (π * x)) * (83 / 43 : ℝ) * hankelCoeff ν K * (x ^ K)⁻¹ := by
      have hnum : (15 / 100 + 172 / 111 : ℝ) ≤ 83 / 43 := by norm_num
      nlinarith [mul_nonneg (mul_nonneg (sqrt_nonneg (2 / (π * x))) haK_pos.le)
        (inv_nonneg.mpr (pow_nonneg hx0.le K))]
    exact (htri.trans (by dsimp only [ν] at h83 ⊢; linarith)).trans (h83.trans hrhs_ge)

private lemma abs_hankelRemainder_regime2 (K : ℕ) (hK : 1 ≤ K) {ν x : ℝ}
    (hν_lo : (K : ℝ) + 3 / 2 < ν) (hν_hi : ν ≤ (K : ℝ) + 5 / 2) (hx : 0 < x) :
    |hankelRemainder ν K x| ≤ sqrt (2 / (π * x)) *
      (|hankelCoeff ν K| * (x ^ K)⁻¹ + |hankelCoeff ν (K + 1)| * (x ^ (K + 1))⁻¹) := by
  set δ : ℝ := ν - ((K : ℝ) + 3 / 2)
  have hδ0 : 0 < δ := sub_pos.mpr hν_lo
  have hδ1 : δ ≤ 1 := by dsimp only [δ]; linarith
  rw [show ν = (K : ℝ) + 3 / 2 + δ by dsimp only [δ]; ring]
  by_cases hx_lo : (43 / 20 : ℝ) * sqrt δ ≤ x
  · exact abs_hankelRemainder_regime2_large K hK hδ0 hδ1 hx_lo
  · exact abs_hankelRemainder_regime2_small K hK hδ0 hδ1 hx (not_le.mp hx_lo)

/-- **Unrestricted quantitative Weber–Watson–Hankel `K`-term remainder bound**: for every
`K : ℕ`, `-1 / 2 < ν`, and `0 < x`,
`|E_K(ν, x)| ≤ √(2 / (π x)) * (|a_K(ν)| x^{-K} + |a_{K+1}(ν)| x^{-(K+1)})`. -/
theorem abs_hankelRemainder_le (K : ℕ) {ν x : ℝ} (hν : -1 / 2 < ν) (hx : 0 < x) :
    |hankelRemainder ν K x| ≤ sqrt (2 / (π * x)) *
      (|hankelCoeff ν K| * (x ^ K)⁻¹ + |hankelCoeff ν (K + 1)| * (x ^ (K + 1))⁻¹) := by
  induction K generalizing ν with
  | zero =>
    simpa only [hankelRemainder_zero, zero_add, pow_zero, inv_one, mul_one, pow_one] using
      abs_besselJ_le_zero_term_hankel hν hx
  | succ K ih =>
    have hbase : ∀ {μ : ℝ}, -1 / 2 < μ → μ ≤ ((K + 1 : ℕ) : ℝ) + 5 / 2 →
        |hankelRemainder μ (K + 1) x| ≤ sqrt (2 / (π * x)) *
          (|hankelCoeff μ (K + 1)| * (x ^ (K + 1))⁻¹ +
            |hankelCoeff μ (K + 2)| * (x ^ (K + 2))⁻¹) := by
      intro μ hμ_lo hμ_hi
      by_cases hμ1 : μ ≤ ((K + 1 : ℕ) : ℝ) + 3 / 2
      · exact abs_hankelRemainder_le_of_le_succ (K + 1) hμ_lo hμ1 hx
      · exact abs_hankelRemainder_regime2 (K + 1) (Nat.succ_pos K) (not_le.mp hμ1) hμ_hi hx
    by_cases hν_hi : ν ≤ ((K + 1 : ℕ) : ℝ) + 5 / 2
    · exact hbase hν hν_hi
    · push Not at hν_hi
      let q : ℕ := Nat.ceil ((ν - (((K + 1 : ℕ) : ℝ) + 5 / 2)) / 2)
      let ν₀ : ℝ := ν - 2 * (q : ℝ)
      have hq_ge : (ν - (((K + 1 : ℕ) : ℝ) + 5 / 2)) / 2 ≤ (q : ℝ) := Nat.le_ceil _
      have hq_lt : (q : ℝ) - 1 < (ν - (((K + 1 : ℕ) : ℝ) + 5 / 2)) / 2 := by
        have hlt := Nat.ceil_lt_add_one
          (show 0 ≤ (ν - (((K + 1 : ℕ) : ℝ) + 5 / 2)) / 2 by linarith)
        linarith
      have hν₀_lo : ((K + 1 : ℕ) : ℝ) + 1 / 2 < ν₀ := by dsimp only [ν₀]; linarith
      have hν₀_hi : ν₀ ≤ ((K + 1 : ℕ) : ℝ) + 5 / 2 := by dsimp only [ν₀]; linarith
      have hstep : ∀ n : ℕ, |hankelRemainder (ν₀ + 2 * (n : ℝ)) (K + 1) x| ≤
          sqrt (2 / (π * x)) *
            (|hankelCoeff (ν₀ + 2 * (n : ℝ)) (K + 1)| * (x ^ (K + 1))⁻¹ +
              |hankelCoeff (ν₀ + 2 * (n : ℝ)) (K + 2)| * (x ^ (K + 2))⁻¹) := by
        intro n
        induction n with
        | zero =>
          simpa only [Nat.cast_zero, mul_zero, add_zero] using
            hbase (by linarith [K.cast_nonneg (α := ℝ)]) hν₀_hi
        | succ n ihn =>
          set μ : ℝ := ν₀ + 2 * ((n + 1 : ℕ) : ℝ)
          have hμ_sub2 : μ - 2 = ν₀ + 2 * (n : ℝ) := by dsimp only [μ]; push_cast; ring
          have hμ_gt : ((K + 1 : ℕ) : ℝ) + 3 / 2 < μ - 1 := by
            dsimp only [μ]; push_cast at hν₀_lo ⊢; linarith [n.cast_nonneg (α := ℝ)]
          have hμ_sub2_gt : ((K + 1 : ℕ) : ℝ) + 1 / 2 < μ - 2 := by linarith
          have hμ_gt0 : ((K + 1 : ℕ) : ℝ) + 5 / 2 < μ := by linarith
          have hih1 := ih (ν := μ - 1) (by push_cast at hμ_gt; linarith [K.cast_nonneg (α := ℝ)])
          have hih2 : |hankelRemainder (μ - 2) (K + 1) x| ≤ sqrt (2 / (π * x)) *
              (|hankelCoeff (μ - 2) (K + 1)| * (x ^ (K + 1))⁻¹ +
                |hankelCoeff (μ - 2) (K + 2)| * (x ^ (K + 2))⁻¹) := by rwa [hμ_sub2]
          have hpos_m1_K : 0 < hankelCoeff (μ - 1) K :=
            hankelCoeff_pos_of_sub_half_lt (by push_cast at hμ_gt; linarith)
          have hpos_m1_K1 : 0 < hankelCoeff (μ - 1) (K + 1) :=
            hankelCoeff_pos_of_sub_half_lt (by push_cast at hμ_gt ⊢; linarith)
          have hpos_m2_K1 : 0 < hankelCoeff (μ - 2) (K + 1) :=
            hankelCoeff_pos_of_sub_half_lt (by push_cast at hμ_sub2_gt ⊢; linarith)
          have hpos_m2_K2 : 0 < hankelCoeff (μ - 2) (K + 2) :=
            hankelCoeff_pos_of_sub_half_lt (by push_cast at hμ_sub2_gt ⊢; linarith)
          have hpos_m_K1 : 0 < hankelCoeff μ (K + 1) :=
            hankelCoeff_pos_of_sub_half_lt (by push_cast at hμ_gt0 ⊢; linarith)
          have hpos_m_K2 : 0 < hankelCoeff μ (K + 2) :=
            hankelCoeff_pos_of_sub_half_lt (by push_cast at hμ_gt0 ⊢; linarith)
          have hrec_eq : ∀ j : ℕ,
              2 * (μ - 1) * hankelCoeff (μ - 1) j + hankelCoeff (μ - 2) (j + 1) =
                hankelCoeff μ (j + 1) := fun j ↦ by
            have h := hankelCoeff_succ_add_one_sub_sub_one (μ - 1) j
            rw [show μ - 1 + 1 = μ by ring, show μ - 1 - 1 = μ - 2 by ring] at h; linarith
          have hμ1_nn : 0 ≤ 2 * (μ - 1) / x := by
            have : 0 < μ - 1 := by push_cast at hμ_gt; linarith [K.cast_nonneg (α := ℝ)]
            positivity
          rw [hankelRemainder_succ_rec μ K hx]
          calc |2 * (μ - 1) / x * hankelRemainder (μ - 1) K x - hankelRemainder (μ - 2) (K + 1) x|
              ≤ (2 * (μ - 1) / x) * |hankelRemainder (μ - 1) K x| +
                  |hankelRemainder (μ - 2) (K + 1) x| := by
                refine (abs_sub _ _).trans_eq ?_; rw [abs_mul, abs_of_nonneg hμ1_nn]
            _ ≤ (2 * (μ - 1) / x) * (sqrt (2 / (π * x)) *
                    (|hankelCoeff (μ - 1) K| * (x ^ K)⁻¹ +
                      |hankelCoeff (μ - 1) (K + 1)| * (x ^ (K + 1))⁻¹)) +
                  sqrt (2 / (π * x)) * (|hankelCoeff (μ - 2) (K + 1)| * (x ^ (K + 1))⁻¹ +
                    |hankelCoeff (μ - 2) (K + 2)| * (x ^ (K + 2))⁻¹) := by gcongr
            _ = sqrt (2 / (π * x)) *
                  (|hankelCoeff μ (K + 1)| * (x ^ (K + 1))⁻¹ +
                    |hankelCoeff μ (K + 2)| * (x ^ (K + 2))⁻¹) := by
                rw [abs_of_pos hpos_m1_K, abs_of_pos hpos_m1_K1,
                  abs_of_pos hpos_m2_K1, abs_of_pos hpos_m2_K2,
                  abs_of_pos hpos_m_K1, abs_of_pos hpos_m_K2,
                  ← hrec_eq K, ← hrec_eq (K + 1),
                  show K + 2 = (K + 1) + 1 by rfl, pow_succ x (K + 1), pow_succ x K]
                field_simp [hx.ne', pow_ne_zero K hx.ne']; ring
      simpa only [show ν₀ + 2 * (q : ℝ) = ν by dsimp only [ν₀]; ring] using hstep q

/-! ### 5. Trigonometric `2M`-term bound on `(-1 / 2, ∞) ∪ ℤ` -/

/-- **Trigonometric `2M`-term Hankel remainder bound**: for every `M : ℕ`, `0 < x`, and
`-1 / 2 < ν` or `ν ∈ ℤ`, `|J_ν(x) - hankelCosApprox ν M x|` is at most
`√(2 / (π x)) * (|a_{2M}(ν)| x^{-2M} + |a_{2M+1}(ν)| x^{-(2M+1)})`. -/
theorem abs_besselJ_sub_hankelCosApprox_bound (M : ℕ) {ν x : ℝ}
    (hν : -1 / 2 < ν ∨ ∃ k : ℤ, ν = (k : ℝ)) (hx : 0 < x) :
    |besselJ ν x - hankelCosApprox ν M x| ≤
      sqrt (2 / (π * x)) *
        (|hankelCoeff ν (2 * M)| * (x ^ (2 * M))⁻¹ +
          |hankelCoeff ν (2 * M + 1)| * (x ^ (2 * M + 1))⁻¹) := by
  rcases hν with hν_gt | ⟨k, rfl⟩
  · rw [← hankelRemainder_two_mul ν M x]
    exact abs_hankelRemainder_le (2 * M) hν_gt hx
  · by_cases hk : 0 ≤ k
    · have hν_gt : (-1 : ℝ) / 2 < (k : ℝ) := by
        have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      rw [← hankelRemainder_two_mul (k : ℝ) M x]
      exact abs_hankelRemainder_le (2 * M) hν_gt hx
    · push Not at hk
      let n : ℕ := k.natAbs
      have hk_eq : k = -(n : ℤ) := by dsimp only [n]; omega
      have hkr_eq : (k : ℝ) = -(n : ℝ) := by rw [hk_eq, Int.cast_neg, Int.cast_natCast]
      have hJ_neg : besselJ (k : ℝ) x = (-1 : ℝ) ^ n * besselJ (n : ℝ) x := by
        rw [hk_eq]
        simpa only [Int.cast_neg, Int.cast_natCast, zpow_natCast] using
          besselJ_neg_int (n : ℤ) x
      have hphase : hankelPhase (-(n : ℝ)) x = hankelPhase (n : ℝ) x + (n : ℝ) * π := by
        rw [hankelPhase_def, hankelPhase_def]; ring
      have hcos_neg : hankelCosApprox (k : ℝ) M x =
          (-1 : ℝ) ^ n * hankelCosApprox (n : ℝ) M x := by
        rw [hkr_eq, hankelCosApprox_def, hankelCosApprox_def, hphase,
          cos_add_nat_mul_pi, sin_add_nat_mul_pi,
          hankelEvenPoly_neg_order, hankelOddPoly_neg_order]
        ring
      have hdiff : besselJ (k : ℝ) x - hankelCosApprox (k : ℝ) M x =
          (-1 : ℝ) ^ n * (besselJ (n : ℝ) x - hankelCosApprox (n : ℝ) M x) := by
        rw [hJ_neg, hcos_neg]; ring
      have hpos := abs_hankelRemainder_le (2 * M)
        (by linarith [n.cast_nonneg (α := ℝ)] : (-1 : ℝ) / 2 < (n : ℝ)) hx
      rw [hankelRemainder_two_mul] at hpos
      rw [hdiff, abs_mul, abs_neg_one_pow, one_mul, hkr_eq, hankelCoeff_neg, hankelCoeff_neg]
      exact hpos

/-! ### 6. Half-integer exactness and negative half-integer sharpness -/

/-- **Half-integer exactness**: for `m < 2 * M` and `0 < x`, `J_{m + 1/2}(x)` equals the
`M`-term trigonometric Hankel approximation `hankelCosApprox (m + 1 / 2) M x`. -/
theorem besselJ_natCast_add_half_eq_hankelCosApprox {m M : ℕ} (hm : m < 2 * M)
    {x : ℝ} (hx : 0 < x) :
    besselJ ((m : ℝ) + 1 / 2) x = hankelCosApprox ((m : ℝ) + 1 / 2) M x := by
  have h := abs_besselJ_sub_hankelCosApprox_bound M
    (Or.inl (by linarith [m.cast_nonneg (α := ℝ)] : (-1 : ℝ) / 2 < (m : ℝ) + 1 / 2)) hx
  rw [hankelCoeff_nat_add_half_eq_zero hm, hankelCoeff_nat_add_half_eq_zero (by omega)] at h
  simp only [abs_zero, zero_mul, add_zero, mul_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- **Negative half-integer sharpness**: the `M = 1` trigonometric remainder bound fails strictly
at `(ν, x) = (-9 / 2, 1 / 10)`. -/
theorem lt_abs_besselJ_sub_hankelCosApprox_neg_nine_halves :
    sqrt (2 / (π * (1 / 10))) *
        (|hankelCoeff (-9 / 2) 2| * ((1 / 10 : ℝ) ^ 2)⁻¹ +
          |hankelCoeff (-9 / 2) 3| * ((1 / 10 : ℝ) ^ 3)⁻¹) <
      |besselJ (-9 / 2) (1 / 10) - hankelCosApprox (-9 / 2) 1 (1 / 10)| := by
  set x : ℝ := 1 / 10
  set c : ℝ := sqrt (2 / (π * x))
  have hc_pos : 0 < c := sqrt_pos.mpr (by dsimp only [x]; positivity)
  have h_half : besselJ (1 / 2) x = c * sin x := besselJ_one_half (by dsimp only [x]; norm_num)
  have h_neg_half : besselJ (-1 / 2) x = c * cos x :=
    besselJ_neg_one_half (by dsimp only [x]; norm_num)
  have hrec : ∀ μ : ℝ, besselJ (μ - 1) x = 20 * μ * besselJ μ x - besselJ (μ + 1) x := fun μ ↦ by
    have h := two_mul_self_mul_besselJ μ x; dsimp only [x] at h ⊢; linarith
  have h_m32 : besselJ (-3 / 2) x = c * (-10 * cos x - sin x) := by
    have h := hrec (-1 / 2); norm_num [h_neg_half, h_half] at h; linarith
  have h_m52 : besselJ (-5 / 2) x = c * (299 * cos x + 30 * sin x) := by
    have h := hrec (-3 / 2); norm_num [h_m32, h_neg_half] at h; linarith
  have h_m72 : besselJ (-7 / 2) x = c * (-14940 * cos x - 1499 * sin x) := by
    have h := hrec (-5 / 2); norm_num [h_m52, h_m32] at h; linarith
  have h_m92 : besselJ (-9 / 2) x = c * (1045501 * cos x + 104900 * sin x) := by
    have h := hrec (-7 / 2); norm_num [h_m72, h_m52] at h; linarith
  have ha1 : hankelCoeff (-9 / 2) 1 = 10 := by rw [hankelCoeff_one]; norm_num
  have ha2 : hankelCoeff (-9 / 2) 2 = 45 := by rw [hankelCoeff_succ, ha1]; norm_num
  have ha3 : hankelCoeff (-9 / 2) 3 = 105 := by rw [hankelCoeff_succ, ha2]; norm_num
  have hphase : hankelPhase (-9 / 2) x = x + (2 : ℕ) * π := by
    rw [hankelPhase_def]; push_cast; ring
  have heven : hankelEvenPoly (-9 / 2) 1 x = 1 := by
    rw [hankelEvenPoly_succ, hankelEvenPoly_zero]; dsimp only [x]; norm_num
  have hodd : hankelOddPoly (-9 / 2) 1 x = 100 := by
    rw [hankelOddPoly_succ, hankelOddPoly_zero, ha1]; dsimp only [x]; norm_num
  have happrox : hankelCosApprox (-9 / 2) 1 x = c * (cos x - 100 * sin x) := by
    rw [hankelCosApprox_def, hphase, cos_add_nat_mul_pi, sin_add_nat_mul_pi, heven, hodd]
    simp only [pow_two, neg_one_mul, neg_neg, one_mul]; ring
  have hdiff : besselJ (-9 / 2) x - hankelCosApprox (-9 / 2) 1 x =
      c * (1045500 * cos x + 105000 * sin x) := by rw [h_m92, happrox]; ring
  have hcos_gt : (1 / 2 : ℝ) < cos x := by
    rw [← cos_pi_div_three]
    refine strictAntiOn_cos ⟨by dsimp only [x]; norm_num, ?_⟩ ⟨by positivity, ?_⟩ ?_ <;>
      · try dsimp only [x]
        linarith [Real.pi_gt_three]
  have hsin_pos : 0 < sin x :=
    sin_pos_of_pos_of_lt_pi (by dsimp only [x]; norm_num)
      (by dsimp only [x]; linarith [Real.pi_gt_three])
  have hrhs_eq : sqrt (2 / (π * (1 / 10))) *
      (|hankelCoeff (-9 / 2) 2| * ((1 / 10 : ℝ) ^ 2)⁻¹ +
        |hankelCoeff (-9 / 2) 3| * ((1 / 10 : ℝ) ^ 3)⁻¹) = c * 109500 := by
    rw [ha2, ha3]; dsimp only [c, x]; norm_num
  have hgt : 109500 < 1045500 * cos x + 105000 * sin x := by nlinarith
  rw [hrhs_eq]
  change c * 109500 < |besselJ (-9 / 2) x - hankelCosApprox (-9 / 2) 1 x|
  rw [hdiff]
  exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hgt hc_pos) (le_abs_self _)

end Real

end
