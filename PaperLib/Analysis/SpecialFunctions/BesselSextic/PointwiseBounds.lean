module

public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import PaperLib.Analysis.SpecialFunctions.BesselNeumann.SoninLimit
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sharp Sonin–Pólya and Liouville–Green Pointwise Bounds for Bessel Functions

This module establishes sharp Sonin–Pólya energy inequalities and second-order Liouville–Green WKB
pointwise bounds for integer-order Bessel functions of the first kind `Real.besselJ` under standard
Lean axioms:

1. **Liouville normal form** (`Real.hasDerivAt_sqrt_mul_besselJ_natCast`,
   `Real.deriv_sqrt_mul_besselJ_natCast`, `Real.hasDerivAt_deriv_sqrt_mul_besselJ_natCast`):
   for `u(r) = √r J_n(r)` on `(0, ∞)`, `u''(r) = -(1 - (n^2 - 1/4) / r^2) u(r)`.
2. **Sonin–Pólya energy bounds** (`Real.besselJ_zero_sq_le_two_div_pi_mul`,
   `Real.besselJ_zero_sq_ge_at_besselJ_one_zero`,
   `Real.soninEnergy_besselJ_natCast_le_two_div_pi`,
   `Real.two_div_pi_le_soninRatio_besselJ_natCast`): order-`0` upper and critical-point lower
   bounds, and for `n ≥ 1` both monotonic Sonin–Pólya energy comparisons with asymptotic limit
   `2 / π`.
3. **Second-order Liouville–Green WKB energy and pointwise bounds**
   (`Real.besselWkbScale`, `Real.besselWkbWeight`, `Real.besselWkbAuxDeriv`,
   `Real.besselWkbEnergy`, `Real.besselWkbEnergy_le_two_div_pi`,
   `Real.besselJ_natCast_sq_le_two_div_pi_mul_sqrt`,
   `Real.besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub`,
   `Real.besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub_all`): monotonic Liouville–Green energy
   yielding `J_n(r)^2 ≤ 2 / (π √(r^2 - n^2 + 1/4))` for `n ≥ 1` and `r^2 > n^2 - 1/4`.

## Main declarations

* `Real.hasDerivAt_sqrt_mul_besselJ_natCast`, `Real.deriv_sqrt_mul_besselJ_natCast`,
  `Real.hasDerivAt_deriv_sqrt_mul_besselJ_natCast`.
* `Real.besselJ_zero_sq_le_two_div_pi_mul`, `Real.besselJ_zero_sq_ge_at_besselJ_one_zero`,
  `Real.soninEnergy_besselJ_natCast_le_two_div_pi`, `Real.two_div_pi_le_soninRatio_besselJ_natCast`.
* `Real.besselWkbScale`, `Real.besselWkbWeight`, `Real.besselWkbAuxDeriv`, `Real.besselWkbEnergy`,
  `Real.hasDerivAt_besselWkbScale_mul`, `Real.hasDerivAt_besselWkbAuxDeriv`,
  `Real.hasDerivAt_besselWkbWeight`, `Real.besselWkbEnergy_le_two_div_pi`.
* `Real.besselJ_natCast_sq_le_two_div_pi_mul_sqrt`,
  `Real.besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub`,
  `Real.besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub_all`.

## References

* Felipe Gonçalves, João Paulo Ferreira, *On a Sharp Fourier Extension Inequality on the Circle
  with Lacunary Spectrum*, arXiv:2510.20934 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set
open scoped Topology Real

namespace Real

/-! ### Liouville normal form of Bessel's differential equation -/

/-- Derivative of the Liouville-scaled Bessel function `y ↦ √y * J_n(y)` for `r > 0`. -/
theorem hasDerivAt_sqrt_mul_besselJ_natCast (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ √y * besselJ (n : ℝ) y)
      (1 / (2 * √r) * besselJ (n : ℝ) r + √r * deriv (besselJ (n : ℝ)) r) r :=
  (hasDerivAt_sqrt hr.ne').fun_mul (analyticAt_besselJ_natCast n r).differentiableAt.hasDerivAt

/-- Explicit formula for `deriv (fun y ↦ √y * J_n(y)) r` at `r > 0`. -/
theorem deriv_sqrt_mul_besselJ_natCast (n : ℕ) {r : ℝ} (hr : 0 < r) :
    deriv (fun y : ℝ ↦ √y * besselJ (n : ℝ) y) r =
      1 / (2 * √r) * besselJ (n : ℝ) r + √r * deriv (besselJ (n : ℝ)) r :=
  (hasDerivAt_sqrt_mul_besselJ_natCast n hr).deriv

/-- Second derivative of `y ↦ √y * J_n(y)` in Liouville normal form for `r > 0`:
`u''(r) = -(1 - (n^2 - 1/4) / r^2) * (√r * J_n(r))`. -/
theorem hasDerivAt_deriv_sqrt_mul_besselJ_natCast (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y) * besselJ (n : ℝ) y + √y * deriv (besselJ (n : ℝ)) y)
      (-(1 - ((n : ℝ) ^ 2 - 1 / 4) / r ^ 2) * (√r * besselJ (n : ℝ) r)) r := by
  have hs : √r ≠ 0 := (sqrt_pos.mpr hr).ne'
  have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y)) (-(1 / (4 * r * √r))) r :=
    ((((hasDerivAt_sqrt hr.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
      ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ one_div (2 * √y))).congr_deriv
      (by field_simp [hr.ne', hs]; rw [sq_sqrt hr.le]; ring)
  refine ((hd_inv.fun_mul (analyticAt_besselJ_natCast n r).differentiableAt.hasDerivAt).fun_add
    ((hasDerivAt_sqrt hr.ne').fun_mul
      (analyticAt_besselJ_natCast n r).deriv.differentiableAt.hasDerivAt)).congr_deriv ?_
  have ho := sq_mul_deriv_deriv_besselJ_int_add (n : ℤ) r; rw [Int.cast_natCast] at ho
  field_simp [hr.ne', hs]; rw [sq_sqrt hr.le]; linear_combination 8 * r * ho

private lemma hasDerivAt_one_sub_div_sq (a : ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ 1 - a / y ^ 2) (2 * a / r ^ 3) r :=
  ((((by simpa using hasDerivAt_pow 2 r : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * r) r).inv
    (by positivity)).const_mul a).const_sub 1).congr_deriv (by field_simp [hr.ne'])

private lemma hasDerivAt_one_add_inv_four_sq {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun y : ℝ ↦ 1 + 1 / (4 * y ^ 2)) (-(1 / (2 * r ^ 3))) r := by
  have hp : HasDerivAt (fun t : ℝ ↦ 4 * t ^ 2) (8 * r) r :=
    ((hasDerivAt_pow 2 r).const_mul 4).congr_deriv (by ring)
  refine (((hp.inv (by positivity)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ one_div _)).const_add 1).congr_deriv ?_
  field_simp [hr.ne']; ring

private lemma tendsto_mul_zero_of_bdd {f g : ℝ → ℝ} {M : ℝ}
    (hf : ∀ᶠ x in atTop, |f x| ≤ M) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun x ↦ f x * g x) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x ↦ M * ‖g x‖) ?_ (by simpa using hg.norm.const_mul M)
  filter_upwards [hf] with x hx; rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-! ### Sonin–Pólya energy bounds -/

/-- Sharp Sonin–Pólya upper bound for order `0`: `J_0(r)^2 ≤ 2 / (π r)` for all `r > 0`. -/
theorem besselJ_zero_sq_le_two_div_pi_mul {r : ℝ} (hr : 0 < r) :
    besselJ 0 r ^ 2 ≤ 2 / (π * r) := by
  let u : ℝ → ℝ := fun y ↦ √y * besselJ 0 y
  let u' : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * besselJ 0 y + √y * deriv (besselJ 0) y
  let q : ℝ → ℝ := fun y ↦ 1 + 1 / (4 * y ^ 2)
  let E : ℝ → ℝ := fun y ↦ u y ^ 2 + u' y ^ 2 / q y
  have hE_d : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt E (u' y ^ 2 / (2 * y ^ 3 * q y ^ 2)) y :=
    fun y (hy : 0 < y) ↦ by
      have hu : HasDerivAt u (u' y) y := by
        simpa [u, u'] using hasDerivAt_sqrt_mul_besselJ_natCast 0 hy
      have hu' : HasDerivAt u' (-q y * u y) y := by
        have h := hasDerivAt_deriv_sqrt_mul_besselJ_natCast 0 hy; rw [Nat.cast_zero] at h
        exact h.congr_deriv (by dsimp only [q, u]; field_simp [hy.ne']; ring)
      have hqy : 0 < q y := by dsimp only [q]; positivity
      refine ((hu.pow 2).fun_add ((hu'.pow 2).fun_div (hasDerivAt_one_add_inv_four_sq hy)
        hqy.ne')).congr_deriv ?_
      dsimp only [Pi.pow_apply]; field_simp [hy.ne', hqy.ne']; dsimp only [q]
      field_simp [hy.ne']; ring
  have hE_mono : MonotoneOn E (Ioi 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun y hy ↦ (hE_d y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hE_d y (interior_subset hy)).hasDerivWithinAt)
    fun y hy ↦ by have : 0 < y := interior_subset hy; dsimp only [q]; positivity
  have hE_tend : Tendsto E atTop (𝓝 (2 / π)) :=
    (tendsto_soninRatio_besselJ_natCast_atTop 0).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      have hdu : deriv (fun z : ℝ ↦ √z * besselJ ((0 : ℕ) : ℝ) z) y = u' y := by
        simpa [u'] using deriv_sqrt_mul_besselJ_natCast 0 hy
      rw [hdu, Nat.cast_zero]; dsimp only [E, u, q]; congr 2; field_simp [hy.ne']; ring)
  have hEr : E r ≤ 2 / π := le_of_tendsto_of_tendsto tendsto_const_nhds hE_tend
    (by filter_upwards [eventually_ge_atTop r] with y hy; exact hE_mono hr (hr.trans_le hy) hy)
  have hu_le : r * besselJ 0 r ^ 2 ≤ 2 / π := by
    have h1 : u r ^ 2 ≤ E r :=
      le_add_of_nonneg_right (div_nonneg (sq_nonneg _) (by dsimp [q]; positivity))
    have h2 : u r ^ 2 = r * besselJ 0 r ^ 2 := by dsimp only [u]; rw [mul_pow, sq_sqrt hr.le]
    linarith
  rw [le_div_iff₀ (mul_pos pi_pos hr)]
  have hmul := mul_le_mul_of_nonneg_left hu_le pi_pos.le
  rw [mul_div_cancel₀ _ pi_ne_zero] at hmul; linarith

/-- Sharp Sonin–Pólya lower bound at zeros of `J_1` (critical points of `J_0`): for `r > 0`
with `J_1(r) = 0`, `(2 / π) / (r * (1 + 1 / (2 r^2))) ≤ J_0(r)^2`. -/
theorem besselJ_zero_sq_ge_at_besselJ_one_zero {r : ℝ} (hr : 0 < r) (hJ1 : besselJ 1 r = 0) :
    (2 / π) / (r * (1 + 1 / (2 * r ^ 2))) ≤ besselJ 0 r ^ 2 := by
  let u : ℝ → ℝ := fun y ↦ √y * besselJ 0 y
  let u' : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * besselJ 0 y + √y * deriv (besselJ 0) y
  let q : ℝ → ℝ := fun y ↦ 1 + 1 / (4 * y ^ 2)
  let E : ℝ → ℝ := fun y ↦ q y * u y ^ 2 + u' y ^ 2
  have hE_d : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt E (-(1 / (2 * y ^ 3)) * u y ^ 2) y :=
    fun y (hy : 0 < y) ↦ by
      have hu : HasDerivAt u (u' y) y := by
        simpa [u, u'] using hasDerivAt_sqrt_mul_besselJ_natCast 0 hy
      have hu' : HasDerivAt u' (-q y * u y) y := by
        have h := hasDerivAt_deriv_sqrt_mul_besselJ_natCast 0 hy; rw [Nat.cast_zero] at h
        exact h.congr_deriv (by dsimp only [q, u]; field_simp [hy.ne']; ring)
      exact (((hasDerivAt_one_add_inv_four_sq hy).fun_mul (hu.pow 2)).fun_add
        (hu'.pow 2)).congr_deriv (by dsimp only [q, Pi.pow_apply]; ring)
  have hE_anti : AntitoneOn E (Ioi 0) := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ioi 0)
    (fun y hy ↦ (hE_d y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hE_d y (interior_subset hy)).hasDerivWithinAt)
    fun y hy ↦ by
      have : 0 < y := interior_subset hy
      have : 0 ≤ 1 / (2 * y ^ 3) * u y ^ 2 := by positivity
      linarith
  have hdiff : Tendsto (fun y : ℝ ↦ u y ^ 2 * (1 / (4 * y ^ 2))) atTop (𝓝 0) := by
    refine tendsto_mul_zero_of_bdd (M := 2 / π) ?_ (tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop (by norm_num)))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    rw [abs_of_nonneg (sq_nonneg _)]; dsimp only [u]; rw [mul_pow, sq_sqrt hy.le]
    exact (mul_le_mul_of_nonneg_left (besselJ_zero_sq_le_two_div_pi_mul hy) hy.le).trans_eq
      (by field_simp [pi_ne_zero, hy.ne'])
  have hadd : Tendsto (fun y : ℝ ↦ ((√y * besselJ ((0 : ℕ) : ℝ) y) ^ 2 +
      deriv (fun z ↦ √z * besselJ ((0 : ℕ) : ℝ) z) y ^ 2) +
      u y ^ 2 * (1 / (4 * y ^ 2))) atTop (𝓝 (2 / π)) := by
    simpa using (tendsto_sonin_besselJ_natCast_atTop 0).add hdiff
  have hE_tend : Tendsto E atTop (𝓝 (2 / π)) := hadd.congr' (by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
    have hdu : deriv (fun z ↦ √z * besselJ ((0 : ℕ) : ℝ) z) y = u' y := by
      simpa [u'] using deriv_sqrt_mul_besselJ_natCast 0 hy
    rw [hdu, Nat.cast_zero]; dsimp only [E, q, u]; ring)
  have hEr : 2 / π ≤ E r := le_of_tendsto_of_tendsto hE_tend tendsto_const_nhds
    (by filter_upwards [eventually_ge_atTop r] with y hy; exact hE_anti hr (hr.trans_le hy) hy)
  have hEr_eq : E r = r * (1 + 1 / (2 * r ^ 2)) * besselJ 0 r ^ 2 := by
    have hd0 : deriv (besselJ 0) r = 0 := by
      rw [deriv_besselJ_zero_eq_neg_besselJ_one, hJ1, neg_zero]
    dsimp only [E, q, u, u']
    rw [hd0, mul_zero, add_zero, mul_pow, mul_pow, div_pow, one_pow, mul_pow, sq_sqrt hr.le]
    field_simp [hr.ne']; ring
  rw [hEr_eq] at hEr; exact (div_le_iff₀' (by positivity)).mpr hEr

/-- Monotonic Sonin–Pólya upper energy inequality for `1 ≤ n` and `0 < r`:
`(1 - (n^2 - 1/4) / r^2) * (√r J_n(r))^2 + ((√· J_n)'(r))^2 ≤ 2 / π`. -/
theorem soninEnergy_besselJ_natCast_le_two_div_pi {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    (1 - ((n : ℝ) ^ 2 - 1 / 4) / r ^ 2) * (√r * besselJ (n : ℝ) r) ^ 2 +
      deriv (fun y : ℝ ↦ √y * besselJ (n : ℝ) y) r ^ 2 ≤ 2 / π := by
  set a : ℝ := (n : ℝ) ^ 2 - 1 / 4
  have ha_pos : 0 < a := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [a]; nlinarith
  let u : ℝ → ℝ := fun y ↦ √y * besselJ (n : ℝ) y
  let u' : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * besselJ (n : ℝ) y + √y * deriv (besselJ (n : ℝ)) y
  let q : ℝ → ℝ := fun y ↦ 1 - a / y ^ 2
  let E : ℝ → ℝ := fun y ↦ q y * u y ^ 2 + u' y ^ 2
  have hE_d : ∀ y ∈ Ioi (0 : ℝ), HasDerivAt E ((2 * a / y ^ 3) * u y ^ 2) y :=
    fun y (hy : 0 < y) ↦
      (((hasDerivAt_one_sub_div_sq a hy).fun_mul
        ((hasDerivAt_sqrt_mul_besselJ_natCast n hy).pow 2)).fun_add
        ((hasDerivAt_deriv_sqrt_mul_besselJ_natCast n hy).pow 2)).congr_deriv
        (by dsimp only [q, u, u', Pi.pow_apply]; ring)
  have hE_mono : MonotoneOn E (Ioi 0) := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi 0)
    (fun y hy ↦ (hE_d y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hE_d y (interior_subset hy)).hasDerivWithinAt)
    fun y hy ↦ by have : 0 < y := interior_subset hy; positivity
  have hbase : Tendsto (fun y : ℝ ↦ u y ^ 2 + u' y ^ 2) atTop (𝓝 (2 / π)) :=
    (tendsto_sonin_besselJ_natCast_atTop n).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [deriv_sqrt_mul_besselJ_natCast n hy])
  have hrem : Tendsto (fun y : ℝ ↦ u y ^ 2 * (-(a / y ^ 2))) atTop (𝓝 0) := by
    refine tendsto_mul_zero_of_bdd (M := 2 / π + 1) ?_
      (by simpa using ((tendsto_const_nhds (x := a)).div_atTop
        (tendsto_pow_atTop two_ne_zero)).neg)
    filter_upwards [hbase.eventually (Iio_mem_nhds (by linarith : 2 / π < 2 / π + 1))] with y hy
    rw [abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg (u' y)]
  have hE_tend : Tendsto E atTop (𝓝 (2 / π)) := (by simpa using hbase.add hrem :
    Tendsto (fun y ↦ (u y ^ 2 + u' y ^ 2) + u y ^ 2 * (-(a / y ^ 2))) atTop (𝓝 (2 / π))).congr'
    (Eventually.of_forall fun y ↦ by dsimp only [E, q]; ring)
  have hEr : E r ≤ 2 / π := le_of_tendsto_of_tendsto tendsto_const_nhds hE_tend
    (by filter_upwards [eventually_ge_atTop r] with y hy; exact hE_mono hr (hr.trans_le hy) hy)
  rwa [deriv_sqrt_mul_besselJ_natCast n hr]

/-- Monotonic Sonin–Pólya lower ratio inequality above the turning point (`1 ≤ n`,
`n^2 - 1/4 < r^2`): `2 / π ≤ (√r J_n(r))^2 + ((√· J_n)'(r))^2 / (1 - (n^2 - 1/4) / r^2)`. -/
theorem two_div_pi_le_soninRatio_besselJ_natCast {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : (n : ℝ) ^ 2 - 1 / 4 < r ^ 2) :
    2 / π ≤ (√r * besselJ (n : ℝ) r) ^ 2 +
      deriv (fun y : ℝ ↦ √y * besselJ (n : ℝ) y) r ^ 2 /
        (1 - ((n : ℝ) ^ 2 - 1 / 4) / r ^ 2) := by
  set a : ℝ := (n : ℝ) ^ 2 - 1 / 4
  have ha_pos : 0 < a := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [a]; nlinarith
  let u : ℝ → ℝ := fun y ↦ √y * besselJ (n : ℝ) y
  let u' : ℝ → ℝ := fun y ↦ 1 / (2 * √y) * besselJ (n : ℝ) y + √y * deriv (besselJ (n : ℝ)) y
  let q : ℝ → ℝ := fun y ↦ 1 - a / y ^ 2
  let E : ℝ → ℝ := fun y ↦ u y ^ 2 + u' y ^ 2 / q y
  have hE_d : ∀ y ∈ Ioi (√a), HasDerivAt E (-(2 * a * u' y ^ 2 / (y ^ 3 * q y ^ 2))) y :=
    fun y (hy : √a < y) ↦ by
      have hy0 : 0 < y := (sqrt_pos.mpr ha_pos).trans hy
      have hsq : a < y ^ 2 := by
        have h := sq_lt_sq' (by linarith [sqrt_nonneg a]) hy; rwa [sq_sqrt ha_pos.le] at h
      have hqy : 0 < q y := by dsimp only [q]; rw [sub_pos, div_lt_one (by positivity)]; exact hsq
      have hu : HasDerivAt u (u' y) y := hasDerivAt_sqrt_mul_besselJ_natCast n hy0
      have hu' : HasDerivAt u' (-q y * u y) y := hasDerivAt_deriv_sqrt_mul_besselJ_natCast n hy0
      refine ((hu.pow 2).fun_add ((hu'.pow 2).fun_div
        (hasDerivAt_one_sub_div_sq a hy0) hqy.ne')).congr_deriv ?_
      dsimp only [Pi.pow_apply]; field_simp [hy0.ne', hqy.ne']; dsimp only [q]
      field_simp [hy0.ne']; ring
  have hE_anti : AntitoneOn E (Ioi (√a)) := antitoneOn_of_hasDerivWithinAt_nonpos
    (convex_Ioi (√a)) (fun y hy ↦ (hE_d y hy).continuousAt.continuousWithinAt)
    (fun y hy ↦ (hE_d y (interior_subset hy)).hasDerivWithinAt) fun y hy ↦ by
      have hy' : √a < y := interior_subset hy
      have hy0 : 0 < y := (sqrt_pos.mpr ha_pos).trans hy'
      have : 0 ≤ 2 * a * u' y ^ 2 / (y ^ 3 * q y ^ 2) := by positivity
      linarith
  have hE_tend : Tendsto E atTop (𝓝 (2 / π)) :=
    (tendsto_soninRatio_besselJ_natCast_atTop n).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [deriv_sqrt_mul_besselJ_natCast n hy])
  have hr_gt : √a < r := by rw [← sqrt_sq hr0.le]; exact sqrt_lt_sqrt ha_pos.le hr
  have hEr : 2 / π ≤ E r := le_of_tendsto_of_tendsto hE_tend tendsto_const_nhds
    (by filter_upwards [eventually_ge_atTop r] with y hy
        exact hE_anti hr_gt (hr_gt.trans_le hy) hy)
  rwa [deriv_sqrt_mul_besselJ_natCast n hr0]

/-! ### Second-order Liouville–Green WKB energy and pointwise upper bounds -/

/-- Fourth-root Liouville–Green amplitude scale `(1 - (n^2 - 1/4) / z^2)^{1/4}`. -/
def besselWkbScale (n : ℕ) (z : ℝ) : ℝ :=
  √(√(1 - ((n : ℝ) ^ 2 - 1 / 4) / z ^ 2))

/-- Unfolding formula for `Real.besselWkbScale`. -/
@[simp] theorem besselWkbScale_def (n : ℕ) (z : ℝ) :
    besselWkbScale n z = √(√(1 - ((n : ℝ) ^ 2 - 1 / 4) / z ^ 2)) := by rfl

/-- Second-order Liouville–Green potential weight
`1 + (n^2 - 1/4) (6 z^2 - n^2 + 1/4) / (4 (z^2 - n^2 + 1/4)^3)`. -/
def besselWkbWeight (n : ℕ) (z : ℝ) : ℝ :=
  1 + ((n : ℝ) ^ 2 - 1 / 4) * (6 * z ^ 2 - ((n : ℝ) ^ 2 - 1 / 4)) /
    (4 * (z ^ 2 - ((n : ℝ) ^ 2 - 1 / 4)) ^ 3)

/-- Unfolding formula for `Real.besselWkbWeight`. -/
@[simp] theorem besselWkbWeight_def (n : ℕ) (z : ℝ) :
    besselWkbWeight n z =
      1 + ((n : ℝ) ^ 2 - 1 / 4) * (6 * z ^ 2 - ((n : ℝ) ^ 2 - 1 / 4)) /
        (4 * (z ^ 2 - ((n : ℝ) ^ 2 - 1 / 4)) ^ 3) := by rfl

/-- Liouville–Green auxiliary derivative variable `t(z)⁻¹ (A(z) u(z) + u'(z))` satisfying
`(t u)' = t^2 w` and `w' = -t^2 P (t u)`. -/
def besselWkbAuxDeriv (n : ℕ) (z : ℝ) : ℝ :=
  (besselWkbScale n z)⁻¹ *
    ((((n : ℝ) ^ 2 - 1 / 4) / (2 * z * (z ^ 2 - ((n : ℝ) ^ 2 - 1 / 4)))) *
      (√z * besselJ (n : ℝ) z) +
      (1 / (2 * √z) * besselJ (n : ℝ) z + √z * deriv (besselJ (n : ℝ)) z))

/-- Unfolding formula for `Real.besselWkbAuxDeriv`. -/
@[simp] theorem besselWkbAuxDeriv_def (n : ℕ) (z : ℝ) :
    besselWkbAuxDeriv n z =
      (besselWkbScale n z)⁻¹ *
        ((((n : ℝ) ^ 2 - 1 / 4) / (2 * z * (z ^ 2 - ((n : ℝ) ^ 2 - 1 / 4)))) *
          (√z * besselJ (n : ℝ) z) +
          (1 / (2 * √z) * besselJ (n : ℝ) z + √z * deriv (besselJ (n : ℝ)) z)) := by rfl

/-- Second-order Liouville–Green WKB Lyapunov energy `(t(z) √z J_n(z))^2 + w(z)^2 / P(z)`. -/
def besselWkbEnergy (n : ℕ) (z : ℝ) : ℝ :=
  (besselWkbScale n z * (√z * besselJ (n : ℝ) z)) ^ 2 +
    besselWkbAuxDeriv n z ^ 2 / besselWkbWeight n z

/-- Unfolding formula for `Real.besselWkbEnergy`. -/
@[simp] theorem besselWkbEnergy_def (n : ℕ) (z : ℝ) :
    besselWkbEnergy n z =
      (besselWkbScale n z * (√z * besselJ (n : ℝ) z)) ^ 2 +
        besselWkbAuxDeriv n z ^ 2 / besselWkbWeight n z := by rfl

private lemma hasDerivAt_besselWkbScale {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : √((n : ℝ) ^ 2 - 1 / 4) < y) :
    let a : ℝ := (n : ℝ) ^ 2 - 1 / 4
    HasDerivAt (besselWkbScale n) ((a / (2 * y * (y ^ 2 - a))) * besselWkbScale n y) y := by
  intro a
  have ha_pos : 0 < a := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [a]; nlinarith
  have hy0 : 0 < y := (sqrt_pos.mpr ha_pos).trans hy
  have hsq : a < y ^ 2 := by
    have h := sq_lt_sq' (by linarith [sqrt_nonneg a]) hy; rwa [sq_sqrt ha_pos.le] at h
  have hya : 0 < y ^ 2 - a := sub_pos.mpr hsq
  set q : ℝ → ℝ := fun z ↦ 1 - a / z ^ 2
  have hqy : 0 < q y := by dsimp only [q]; rw [sub_pos, div_lt_one (by positivity)]; exact hsq
  have hsqy : 0 < √(q y) := sqrt_pos.mpr hqy
  have hty : 0 < besselWkbScale n y := sqrt_pos.mpr hsqy
  have ht_sq : besselWkbScale n y ^ 2 = √(q y) := sq_sqrt hsqy.le
  have ht4 : besselWkbScale n y ^ 4 = (y ^ 2 - a) / y ^ 2 := by
    rw [show besselWkbScale n y ^ 4 = (besselWkbScale n y ^ 2) ^ 2 by ring, ht_sq, sq_sqrt hqy.le]
    dsimp [q]; field_simp [hy0.ne']
  have hs_d : HasDerivAt (fun z : ℝ ↦ √(q z)) (a / (y ^ 3 * √(q y))) y :=
    ((hasDerivAt_sqrt hqy.ne').comp y (hasDerivAt_one_sub_div_sq a hy0)).congr_deriv
      (by field_simp [hy0.ne', hsqy.ne'])
  refine ((hasDerivAt_sqrt hsqy.ne').comp y hs_d).congr_deriv ?_
  change 1 / (2 * besselWkbScale n y) * (a / (y ^ 3 * √(q y))) =
    a / (2 * y * (y ^ 2 - a)) * besselWkbScale n y
  rw [← ht_sq]; field_simp [hy0.ne', hya.ne', hty.ne']
  rw [show besselWkbScale n y ^ 4 * y ^ 2 = y ^ 2 - a by
    rw [ht4, div_mul_cancel₀ _ (pow_ne_zero 2 hy0.ne')]]

/-- First Liouville–Green ODE: `(t(z) √z J_n(z))' = t(z)^2 w(z)` above `√(n^2 - 1/4)`. -/
theorem hasDerivAt_besselWkbScale_mul {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : √((n : ℝ) ^ 2 - 1 / 4) < y) :
    HasDerivAt (fun z : ℝ ↦ besselWkbScale n z * (√z * besselJ (n : ℝ) z))
      (besselWkbScale n y ^ 2 * besselWkbAuxDeriv n y) y := by
  have ha_pos : 0 < (n : ℝ) ^ 2 - 1 / 4 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hy0 : 0 < y := (sqrt_pos.mpr ha_pos).trans hy
  have hsq : (n : ℝ) ^ 2 - 1 / 4 < y ^ 2 := by
    have h := sq_lt_sq' (by linarith [sqrt_nonneg ((n : ℝ) ^ 2 - 1 / 4)]) hy
    rwa [sq_sqrt ha_pos.le] at h
  have hty : 0 < besselWkbScale n y := sqrt_pos.mpr (sqrt_pos.mpr (by
    rw [sub_pos, div_lt_one (by positivity)]; exact hsq))
  exact ((hasDerivAt_besselWkbScale hn hy).fun_mul
    (hasDerivAt_sqrt_mul_besselJ_natCast n hy0)).congr_deriv
    (by rw [besselWkbAuxDeriv_def]; field_simp [hty.ne'])

/-- Second Liouville–Green ODE: `w'(z) = -t(z)^2 P(z) (t(z) √z J_n(z))` above `√(n^2 - 1/4)`. -/
theorem hasDerivAt_besselWkbAuxDeriv {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : √((n : ℝ) ^ 2 - 1 / 4) < y) :
    HasDerivAt (besselWkbAuxDeriv n)
      (-(besselWkbScale n y ^ 2 * besselWkbWeight n y *
        (besselWkbScale n y * (√y * besselJ (n : ℝ) y)))) y := by
  set a : ℝ := (n : ℝ) ^ 2 - 1 / 4
  have ha_pos : 0 < a := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [a]; nlinarith
  have hy0 : 0 < y := (sqrt_pos.mpr ha_pos).trans hy
  have hsq : a < y ^ 2 := by
    have h := sq_lt_sq' (by linarith [sqrt_nonneg a]) hy; rwa [sq_sqrt ha_pos.le] at h
  have hya : 0 < y ^ 2 - a := sub_pos.mpr hsq
  have hqy : 0 < 1 - a / y ^ 2 := by rw [sub_pos, div_lt_one (by positivity)]; exact hsq
  have hty : 0 < besselWkbScale n y := sqrt_pos.mpr (sqrt_pos.mpr hqy)
  have ht4 : besselWkbScale n y ^ 4 = (y ^ 2 - a) / y ^ 2 := by
    rw [show besselWkbScale n y ^ 4 = (besselWkbScale n y ^ 2) ^ 2 by ring, besselWkbScale_def,
      sq_sqrt (sqrt_nonneg _), sq_sqrt hqy.le]; field_simp [hy0.ne']
  let A : ℝ → ℝ := fun z ↦ a / (2 * z * (z ^ 2 - a))
  have hA_d : HasDerivAt A (-(a * (3 * y ^ 2 - a) / (2 * y ^ 2 * (y ^ 2 - a) ^ 2))) y := by
    have hd : HasDerivAt (fun z : ℝ ↦ 2 * z * (z ^ 2 - a)) (6 * y ^ 2 - 2 * a) y :=
      (((hasDerivAt_id' y).const_mul 2).fun_mul
        ((hasDerivAt_pow 2 y).sub_const a)).congr_deriv (by ring)
    exact ((hasDerivAt_const y a).fun_div hd (by positivity)).congr_deriv
      (by field_simp [hy0.ne', hya.ne']; ring)
  have hti : HasDerivAt (fun z : ℝ ↦ (besselWkbScale n z)⁻¹) (-(A y / besselWkbScale n y)) y :=
    ((hasDerivAt_besselWkbScale hn hy).inv hty.ne').congr_deriv
      (by dsimp only [A, a]; field_simp [hty.ne'])
  have hu_d := hasDerivAt_sqrt_mul_besselJ_natCast n hy0
  have hu'_d : HasDerivAt
      (fun z : ℝ ↦ 1 / (2 * √z) * besselJ (n : ℝ) z + √z * deriv (besselJ (n : ℝ)) z)
      (-((y ^ 2 - a) / y ^ 2) * (√y * besselJ (n : ℝ) y)) y :=
    (hasDerivAt_deriv_sqrt_mul_besselJ_natCast n hy0).congr_deriv
      (by dsimp only [a]; field_simp [hy0.ne'])
  refine ((hti.fun_mul ((hA_d.fun_mul hu_d).fun_add hu'_d)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hpow : besselWkbScale n y ^ 2 * besselWkbWeight n y *
      (besselWkbScale n y * (√y * besselJ (n : ℝ) y)) =
      (y ^ 2 - a) / y ^ 2 * besselWkbWeight n y * (√y * besselJ (n : ℝ) y) /
        besselWkbScale n y := by
    rw [show besselWkbScale n y ^ 2 * besselWkbWeight n y *
        (besselWkbScale n y * (√y * besselJ (n : ℝ) y)) =
      besselWkbScale n y ^ 4 * besselWkbWeight n y * (√y * besselJ (n : ℝ) y) /
        besselWkbScale n y by field_simp [hty.ne'], ht4]
  have hP_eq : besselWkbWeight n y = 1 + a * (6 * y ^ 2 - a) / (4 * (y ^ 2 - a) ^ 3) := by
    rw [besselWkbWeight_def]
  rw [hpow, hP_eq]; dsimp only [A]; field_simp [hty.ne', hy0.ne', hya.ne']; ring

/-- Derivative of the Liouville–Green potential weight `Real.besselWkbWeight`. -/
theorem hasDerivAt_besselWkbWeight {n : ℕ} {y : ℝ} (hya : 0 < y ^ 2 - ((n : ℝ) ^ 2 - 1 / 4)) :
    let a : ℝ := (n : ℝ) ^ 2 - 1 / 4
    HasDerivAt (besselWkbWeight n)
      (-(2 * y * a * (12 * y ^ 2 + 3 * a) / (4 * (y ^ 2 - a) ^ 4))) y := by
  intro a
  have hya' : 0 < y ^ 2 - a := hya
  have hnum : HasDerivAt (fun z : ℝ ↦ a * (6 * z ^ 2 - a)) (12 * a * y) y :=
    ((((hasDerivAt_pow 2 y).const_mul 6).sub_const a).const_mul a).congr_deriv (by ring)
  have hden : HasDerivAt (fun z : ℝ ↦ 4 * (z ^ 2 - a) ^ 3) (24 * y * (y ^ 2 - a) ^ 2) y :=
    ((((hasDerivAt_pow 2 y).sub_const a).pow 3).const_mul 4).congr_deriv (by ring)
  exact (((hnum.fun_div hden (by positivity)).const_add 1).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by field_simp [hya'.ne']; ring)

private lemma wkbEnergy_hasDerivAt {n : ℕ} (hn : 1 ≤ n) {y : ℝ}
    (hy : √((n : ℝ) ^ 2 - 1 / 4) < y) :
    let a : ℝ := (n : ℝ) ^ 2 - 1 / 4
    HasDerivAt (besselWkbEnergy n)
      (besselWkbAuxDeriv n y ^ 2 *
        (2 * y * a * (12 * y ^ 2 + 3 * a) / (4 * (y ^ 2 - a) ^ 4)) /
          besselWkbWeight n y ^ 2) y := by
  intro a
  have ha_pos : 0 < a := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [a]; nlinarith
  have hya : 0 < y ^ 2 - ((n : ℝ) ^ 2 - 1 / 4) := sub_pos.mpr (by
    have h := sq_lt_sq' (by linarith [sqrt_nonneg a]) hy; rwa [sq_sqrt ha_pos.le] at h)
  have hya' : 0 < y ^ 2 - a := hya
  have hPy : 0 < besselWkbWeight n y := by
    have hP_eq : besselWkbWeight n y = 1 + a * (6 * y ^ 2 - a) / (4 * (y ^ 2 - a) ^ 3) := by
      rw [besselWkbWeight_def]
    rw [hP_eq]
    exact add_pos zero_lt_one (div_pos (mul_pos ha_pos (by linarith)) (by positivity))
  let v : ℝ → ℝ := fun z ↦ besselWkbScale n z * (√z * besselJ (n : ℝ) z)
  let w : ℝ → ℝ := besselWkbAuxDeriv n
  let P : ℝ → ℝ := besselWkbWeight n
  have hv_d : HasDerivAt v (besselWkbScale n y ^ 2 * w y) y := hasDerivAt_besselWkbScale_mul hn hy
  have hw_d : HasDerivAt w (-(besselWkbScale n y ^ 2 * P y * v y)) y :=
    hasDerivAt_besselWkbAuxDeriv hn hy
  have hP_d : HasDerivAt P (-(2 * y * a * (12 * y ^ 2 + 3 * a) / (4 * (y ^ 2 - a) ^ 4))) y :=
    hasDerivAt_besselWkbWeight hya
  have hPy' : P y ≠ 0 := hPy.ne'
  refine (((hv_d.pow 2).fun_add ((hw_d.pow 2).fun_div hP_d hPy')).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  dsimp only [Pi.pow_apply]; field_simp [hPy', hya'.ne']; ring

private lemma wkbEnergy_tendsto {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (besselWkbEnergy n) atTop (𝓝 (2 / π)) := by
  set a : ℝ := (n : ℝ) ^ 2 - 1 / 4
  have ha_pos : 0 < a := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [a]; nlinarith
  let u : ℝ → ℝ := fun z ↦ √z * besselJ (n : ℝ) z
  let u' : ℝ → ℝ := fun z ↦ 1 / (2 * √z) * besselJ (n : ℝ) z + √z * deriv (besselJ (n : ℝ)) z
  let A : ℝ → ℝ := fun z ↦ a / (2 * z * (z ^ 2 - a))
  set q : ℝ → ℝ := fun y ↦ 1 - a / y ^ 2
  have hq_lim : Tendsto q atTop (𝓝 1) := by
    simpa [q] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))
  have hsq_lim : Tendsto (fun y : ℝ ↦ √(q y)) atTop (𝓝 1) := by
    simpa [Function.comp_def] using (continuous_sqrt.tendsto 1).comp hq_lim
  have hA_lim : Tendsto A atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_id.const_mul_atTop zero_lt_two).atTop_mul_atTop₀
      ((tendsto_pow_atTop two_ne_zero).atTop_add tendsto_const_nhds))
  have hP_lim : Tendsto (besselWkbWeight n) atTop (𝓝 1) := by
    have hfrac : Tendsto (fun y : ℝ ↦ a * (6 * y ^ 2 - a) / (4 * (y ^ 2 - a) ^ 3)) atTop (𝓝 0) := by
      have hev : (fun y : ℝ ↦ a * (6 * y ^ 2 - a) / (4 * (y ^ 2 - a) ^ 3)) =ᶠ[atTop]
          fun y : ℝ ↦ (a * (6 - a / y ^ 2)) / ((1 - a / y ^ 2) ^ 3 * (4 * y ^ 4)) := by
        filter_upwards [eventually_gt_atTop (√a)] with y hy
        have hy0 : 0 < y := (sqrt_pos.mpr ha_pos).trans hy
        have hya : 0 < y ^ 2 - a := sub_pos.mpr (by
          have h := sq_lt_sq' (by linarith [sqrt_nonneg a]) hy; rwa [sq_sqrt ha_pos.le] at h)
        field_simp [hy0.ne', hya.ne']
      rw [tendsto_congr' hev]
      have hnum : Tendsto (fun y : ℝ ↦ a * (6 - a / y ^ 2)) atTop (𝓝 (a * 6)) := by
        simpa using ((tendsto_const_nhds (x := (6 : ℝ))).sub
          (tendsto_const_nhds.div_atTop (tendsto_pow_atTop two_ne_zero))).const_mul a
      exact hnum.div_atTop ((by simpa [q] using hq_lim.pow 3 :
        Tendsto (fun y : ℝ ↦ (1 - a / y ^ 2) ^ 3) atTop (𝓝 1)).pos_mul_atTop zero_lt_one
        ((tendsto_pow_atTop (by norm_num : 4 ≠ 0)).const_mul_atTop (by norm_num)))
    have h10 : Tendsto (fun y : ℝ ↦ 1 + a * (6 * y ^ 2 - a) / (4 * (y ^ 2 - a) ^ 3))
        atTop (𝓝 1) := by simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hfrac
    exact h10.congr' (Eventually.of_forall fun y ↦ (besselWkbWeight_def n y).symm)
  have hbase : Tendsto (fun y : ℝ ↦ u y ^ 2 + u' y ^ 2) atTop (𝓝 (2 / π)) :=
    (tendsto_sonin_besselJ_natCast_atTop n).congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
      rw [deriv_sqrt_mul_besselJ_natCast n hy])
  set M : ℝ := 2 / π + 1
  have hbdd : ∀ᶠ y in atTop, |u y ^ 2| ≤ M ∧ |u' y ^ 2| ≤ M ∧ |u y * u' y| ≤ M := by
    filter_upwards [hbase.eventually (Iio_mem_nhds (by linarith : 2 / π < M))] with y hy
    have h3 : |u y * u' y| ≤ M := by
      have := sq_nonneg (|u y| - |u' y|); rw [abs_mul]
      nlinarith [sq_abs (u y), sq_abs (u' y)]
    exact ⟨by rw [abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg (u' y)],
      by rw [abs_of_nonneg (sq_nonneg _)]; linarith [sq_nonneg (u y)], h3⟩
  have hinv_lim : Tendsto (fun y : ℝ ↦ (√(q y) * besselWkbWeight n y)⁻¹) atTop (𝓝 1) := by
    have h11 : Tendsto (fun y : ℝ ↦ √(q y) * besselWkbWeight n y) atTop (𝓝 1) := by
      simpa using hsq_lim.mul hP_lim
    simpa using h11.inv₀ one_ne_zero
  have hd1 := tendsto_mul_zero_of_bdd (hbdd.mono fun _ h ↦ h.1) (by simpa using hsq_lim.sub_const 1)
  have hd2 := tendsto_mul_zero_of_bdd (hbdd.mono fun _ h ↦ h.2.1)
    (by simpa using hinv_lim.sub_const 1)
  have hd3 := tendsto_mul_zero_of_bdd (hbdd.mono fun _ h ↦ h.2.2)
    (by simpa using (hinv_lim.mul hA_lim).const_mul 2)
  have hd4 := tendsto_mul_zero_of_bdd (hbdd.mono fun _ h ↦ h.1)
    (by simpa using hinv_lim.mul (hA_lim.pow 2))
  have hsum : Tendsto (fun y : ℝ ↦ (((u y ^ 2 + u' y ^ 2) + u y ^ 2 * (√(q y) - 1)) +
      u' y ^ 2 * ((√(q y) * besselWkbWeight n y)⁻¹ - 1)) +
      (u y * u' y) * (2 * ((√(q y) * besselWkbWeight n y)⁻¹ * A y)) +
      u y ^ 2 * ((√(q y) * besselWkbWeight n y)⁻¹ * A y ^ 2)) atTop (𝓝 (2 / π)) := by
    simpa using (((hbase.add hd1).add hd2).add hd3).add hd4
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (√a)] with y _
  have ht2 : besselWkbScale n y ^ 2 = √(q y) := sq_sqrt (sqrt_nonneg _)
  rw [besselWkbEnergy_def, besselWkbAuxDeriv_def]
  calc (((u y ^ 2 + u' y ^ 2) + u y ^ 2 * (√(q y) - 1)) +
        u' y ^ 2 * ((√(q y) * besselWkbWeight n y)⁻¹ - 1)) +
        (u y * u' y) * (2 * ((√(q y) * besselWkbWeight n y)⁻¹ * A y)) +
        u y ^ 2 * ((√(q y) * besselWkbWeight n y)⁻¹ * A y ^ 2)
      = √(q y) * u y ^ 2 + (√(q y))⁻¹ * (A y * u y + u' y) ^ 2 * (besselWkbWeight n y)⁻¹ := by
          rw [mul_inv]; ring
    _ = (besselWkbScale n y * u y) ^ 2 +
          ((besselWkbScale n y)⁻¹ * (A y * u y + u' y)) ^ 2 / besselWkbWeight n y := by
          rw [mul_pow (besselWkbScale n y) (u y), mul_pow (besselWkbScale n y)⁻¹, inv_pow, ht2,
            div_eq_mul_inv]

/-- **Sharp Liouville–Green WKB energy bound**: for `1 ≤ n`, `0 < r`, and `n^2 - 1/4 < r^2`,
`besselWkbEnergy n r ≤ 2 / π`. -/
theorem besselWkbEnergy_le_two_div_pi {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : (n : ℝ) ^ 2 - 1 / 4 < r ^ 2) :
    besselWkbEnergy n r ≤ 2 / π := by
  set a : ℝ := (n : ℝ) ^ 2 - 1 / 4
  have ha_pos : 0 < a := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [a]; nlinarith
  have hE_mono : MonotoneOn (besselWkbEnergy n) (Ioi (√a)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (√a))
      (fun y hy ↦ (wkbEnergy_hasDerivAt hn hy).continuousAt.continuousWithinAt)
      (fun y hy ↦ (wkbEnergy_hasDerivAt hn (interior_subset hy)).hasDerivWithinAt)
      fun y hy ↦ by
        have hy' : √a < y := interior_subset hy
        have hy0 : 0 < y := (sqrt_pos.mpr ha_pos).trans hy'
        have hya : 0 < y ^ 2 - a := sub_pos.mpr (by
          have h := sq_lt_sq' (by linarith [sqrt_nonneg a]) hy'; rwa [sq_sqrt ha_pos.le] at h)
        positivity
  have hr_gt : √a < r := by rw [← sqrt_sq hr0.le]; exact sqrt_lt_sqrt ha_pos.le hr
  exact le_of_tendsto_of_tendsto tendsto_const_nhds (wkbEnergy_tendsto hn)
    (by filter_upwards [eventually_ge_atTop r] with y hy
        exact hE_mono hr_gt (hr_gt.trans_le hy) hy)

/-- **Sharp WKB / Liouville–Green Sonin–Pólya bound** for `n ≥ 1`: whenever `r > 0` and
`n^2 - 1/4 < r^2`, `J_n(r)^2 ≤ 2 / (π √(r^2 - n^2 + 1/4))`. -/
theorem besselJ_natCast_sq_le_two_div_pi_mul_sqrt {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr0 : 0 < r)
    (hr : (n : ℝ) ^ 2 - 1 / 4 < r ^ 2) :
    besselJ (n : ℝ) r ^ 2 ≤ 2 / (π * √(r ^ 2 - (n : ℝ) ^ 2 + 1 / 4)) := by
  have ha_pos : 0 < (n : ℝ) ^ 2 - 1 / 4 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    nlinarith
  have hra : 0 < r ^ 2 - (n : ℝ) ^ 2 + 1 / 4 := by linarith
  have hya : 0 < r ^ 2 - ((n : ℝ) ^ 2 - 1 / 4) := sub_pos.mpr hr
  have hPr : 0 < besselWkbWeight n r := by
    rw [besselWkbWeight_def]
    exact add_pos zero_lt_one (div_pos (mul_pos ha_pos (by linarith)) (by positivity))
  have hv_le : (besselWkbScale n r * (√r * besselJ (n : ℝ) r)) ^ 2 ≤ 2 / π :=
    (le_add_of_nonneg_right (div_nonneg (sq_nonneg _) hPr.le)).trans
      (besselWkbEnergy_le_two_div_pi hn hr0 hr)
  have hv_eq : (besselWkbScale n r * (√r * besselJ (n : ℝ) r)) ^ 2 =
      √(r ^ 2 - (n : ℝ) ^ 2 + 1 / 4) * besselJ (n : ℝ) r ^ 2 := by
    rw [besselWkbScale_def, mul_pow, sq_sqrt (sqrt_nonneg _),
      show 1 - ((n : ℝ) ^ 2 - 1 / 4) / r ^ 2 = (r ^ 2 - (n : ℝ) ^ 2 + 1 / 4) / r ^ 2 by
        field_simp [hr0.ne']; ring,
      sqrt_div hra.le, sqrt_sq hr0.le, mul_pow, sq_sqrt hr0.le]
    field_simp [hr0.ne']
  rw [hv_eq] at hv_le; rw [le_div_iff₀ (mul_pos pi_pos (sqrt_pos.mpr hra))]
  have hmul := mul_le_mul_of_nonneg_left hv_le pi_pos.le
  rw [mul_div_cancel₀ _ pi_ne_zero] at hmul; linarith

/-- Corollary of the WKB bound above the turning point: for `1 ≤ n` and `(n : ℝ) < r`,
`J_n(r)^2 ≤ 2 / (π √(r^2 - n^2))`. -/
theorem besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub {n : ℕ} (hn : 1 ≤ n) {r : ℝ}
    (hr : (n : ℝ) < r) :
    besselJ (n : ℝ) r ^ 2 ≤ 2 / (π * √(r ^ 2 - (n : ℝ) ^ 2)) := by
  have hr0 : 0 < r := (Nat.cast_nonneg n).trans_lt hr
  have hsq : (n : ℝ) ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [Nat.cast_nonneg (α := ℝ) n]) hr
  exact (besselJ_natCast_sq_le_two_div_pi_mul_sqrt hn hr0 (by linarith)).trans
    (div_le_div_of_nonneg_left zero_le_two (mul_pos pi_pos (sqrt_pos.mpr (sub_pos.mpr hsq)))
      (mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by linarith)) pi_pos.le))

/-- Unified WKB upper bound valid for all natural orders `m : ℕ` (`m = 0` included):
whenever `0 < r` and `(m : ℝ) < r`, `J_m(r)^2 ≤ 2 / (π √(r^2 - m^2))`. -/
theorem besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub_all (m : ℕ) {r : ℝ} (hr0 : 0 < r)
    (hr : (m : ℝ) < r) : besselJ (m : ℝ) r ^ 2 ≤ 2 / (π * √(r ^ 2 - (m : ℝ) ^ 2)) := by
  cases m with
  | zero =>
    rw [Nat.cast_zero, zero_pow two_ne_zero, sub_zero, sqrt_sq hr0.le]
    exact besselJ_zero_sq_le_two_div_pi_mul hr0
  | succ k => exact besselJ_natCast_sq_le_two_div_pi_mul_sqrt_sub (Nat.succ_le_succ k.zero_le) hr

end Real

end
