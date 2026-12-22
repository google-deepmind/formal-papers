module

public import PaperLib.Analysis.BanachLocalTheory.Khintchine
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Shifted Small-Ball Estimates and Greedy Sign Choice for Rademacher Sums

This module develops self-contained Fourier-analytic small-ball lower bounds and greedy
sign-selection lemmas for finite scalar Rademacher sums `∑ i, (ε i : ℝ) * c i` averaged uniformly
over the sign hypercube `ι → ℤˣ`.

## Main declarations

- `TauCeti.fourierMinorantWeight`: the compactly supported nonnegative spline weight
  `K̂(t) = w_4(t) - (1 / 2) w_2(t)` supported on `[-4, 4]`, whose cosine Fourier transform
  `∫_{-4}^4 K̂(t) cos(t y) dt = sinc(y)^4 - (1 / 2) sinc(y)^2` minorizes the indicator of
  `[-√2, √2]`.
- `TauCeti.expect_cos_rademacher_add`: exact trigonometric characteristic-function identity
  `𝔼_ε cos(ξ * (∑ i, ε_i c_i + μ)) = cos(ξ * μ) * ∏ i, cos(ξ * c_i)`.
- `TauCeti.exists_units_abs_sum_le_max`: greedy sign choice achieving `|∑ i, ε_i c_i| ≤ M`
  whenever `0 ≤ c i ≤ M` for all `i`.
- `TauCeti.rademacher_small_ball_greedy_step`: greedy coordinate-peeling inequality enlarging the
  small-ball radius from `R` to `R + ∑ i ∈ B, c i` at cost `2^(-|B|)`.
- `TauCeti.rademacher_shifted_small_ball_lower_bound`: uniform shifted small-ball bound
  `ℙ(|∑ i, ε_i c_i + μ| ≤ R) ≥ (1 / 100) * R` for `R ∈ (0, 2]`, `|μ| ≤ 1 / 5`,
  `1 / 2 ≤ ∑ i, c i ^ 2 ≤ 1`, and `∀ i, |c i| ≤ R / 6`.
- `TauCeti.rademacher_near_diagonal_small_ball`: high-dimensional (`n ≥ 64`) small-ball bound for
  near-diagonal perturbed Rademacher sums `X_{i,j} = ∑_{m ≠ i, j} ε_m √((1 - t) a_m^2 + t / n)`.
-/

public section

noncomputable section

open Finset MeasureTheory Real
open scoped BigOperators

namespace TauCeti

/-! ### Elementary trigonometric, exponential, and polynomial-cosine helpers -/

private lemma one_sub_sq_div_two_le_cos_real (x : ℝ) : 1 - x ^ 2 / 2 ≤ cos x := by
  suffices h : ∀ t : ℝ, 0 ≤ t → 1 - t ^ 2 / 2 ≤ cos t by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · simpa [cos_neg, neg_sq] using h (-x) (neg_nonneg.2 hx)
  intro t ht
  let φ : ℝ → ℝ := fun u ↦ cos u - (1 - u ^ 2 / 2)
  have hφd : ∀ u : ℝ, HasDerivAt φ (u - sin u) u := fun u ↦ by
    have h1 := hasDerivAt_cos u
    have h2 := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_pow 2 u).div_const 2)
    convert h1.sub h2 using 1
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  have hmono : MonotoneOn φ (Set.Icc 0 t) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
    · exact (by fun_prop : Continuous φ).continuousOn
    · exact fun u _ ↦ (hφd u).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := (interior_subset hu).1
      rw [(hφd u).deriv]
      linarith [sin_le hu0]
  have hle := hmono ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  simp only [φ, cos_zero, zero_pow two_ne_zero, zero_div, sub_zero, sub_self] at hle
  linarith

private lemma cos_le_exp_neg_sq_div_two {x : ℝ} (hx : |x| ≤ π / 2) :
    cos x ≤ exp (-(x ^ 2 / 2)) := by
  suffices h : ∀ t : ℝ, 0 ≤ t → t ≤ π / 2 → cos t ≤ exp (-(t ^ 2 / 2)) by
    rcases le_total 0 x with hx0 | hx0
    · exact h x hx0 (by rwa [abs_of_nonneg hx0] at hx)
    · simpa [cos_neg, neg_sq] using h (-x) (neg_nonneg.2 hx0) (by rwa [abs_of_nonpos hx0] at hx)
  intro t ht0 htpi
  have hcos_nn : 0 ≤ cos t := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], htpi⟩
  rcases eq_or_lt_of_le hcos_nn with hzero | _
  · rw [← hzero]; positivity
  let g : ℝ → ℝ := fun s ↦ exp (s ^ 2 / 2) * cos s
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (exp (s ^ 2 / 2) * (s * cos s - sin s)) s := fun s ↦ by
    have h1d : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) s s := by
      convert (hasDerivAt_pow 2 s).div_const 2 using 1
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    convert (h1d.exp).mul (hasDerivAt_cos s) using 1; ring
  have hsin_ge : ∀ s ∈ Set.Icc (0 : ℝ) t, s * cos s ≤ sin s := fun s hs ↦ by
    let φ : ℝ → ℝ := fun u ↦ sin u - u * cos u
    have hφd : ∀ u : ℝ, HasDerivAt φ (u * sin u) u := fun u ↦ by
      refine ((hasDerivAt_sin u).sub ((hasDerivAt_id' u).mul (hasDerivAt_cos u))).congr_deriv ?_
      ring
    have hmono : MonotoneOn φ (Set.Icc 0 s) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s) ?_ ?_ ?_
      · exact (by fun_prop : Continuous φ).continuousOn
      · exact fun u _ ↦ (hφd u).differentiableAt.differentiableWithinAt
      · intro u hu
        have hu' := interior_subset hu
        rw [(hφd u).deriv]
        exact mul_nonneg hu'.1 (sin_nonneg_of_mem_Icc
          ⟨hu'.1, hu'.2.trans (hs.2.trans (htpi.trans (by linarith [pi_pos])))⟩)
    have := hmono ⟨le_rfl, hs.1⟩ ⟨hs.1, le_rfl⟩ hs.1
    simp only [φ, sin_zero, zero_mul, sub_self] at this
    linarith
  have hg_anti : AntitoneOn g (Set.Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t) ?_ ?_ ?_
    · exact (by fun_prop : Continuous g).continuousOn
    · exact fun s _ ↦ (hg_deriv s).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hg_deriv s).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (sub_nonpos.2 (hsin_ge s hs'))
  have hle : g t ≤ g 0 := hg_anti ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
  simp only [g, zero_pow two_ne_zero, zero_div, exp_zero, cos_zero, mul_one] at hle
  calc cos t = exp (-(t ^ 2 / 2)) * (exp (t ^ 2 / 2) * cos t) := by
        rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    _ ≤ exp (-(t ^ 2 / 2)) * 1 := mul_le_mul_of_nonneg_left hle (exp_pos _).le
    _ = exp (-(t ^ 2 / 2)) := mul_one _

private lemma exp_neg_sq_le_cos {x : ℝ} (hx : |x| ≤ 1) :
    exp (-(x ^ 2)) ≤ cos x := by
  have h1 : 1 - x ^ 2 / 2 ≤ cos x := one_sub_sq_div_two_le_cos_real x
  set u := x ^ 2
  have hu0 : 0 ≤ u := sq_nonneg x
  have hu1 : u ≤ 1 := by
    have := sq_le_sq.2 (by simpa using hx : |x| ≤ |(1 : ℝ)|); simpa [u] using this
  have h2 : exp (-u) ≤ 1 - u / 2 := by
    let ψ : ℝ → ℝ := fun t ↦ 1 - t / 2 - exp (-t)
    have hψd : ∀ t : ℝ, HasDerivAt ψ (exp (-t) - 1 / 2) t := fun t ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 1 - s / 2) (-(1 / 2 : ℝ)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id' t).div_const 2)).congr_deriv (by ring)
      have hexp : HasDerivAt (fun s : ℝ ↦ exp (-s)) (-exp (-t)) t :=
        (((hasDerivAt_id' t).neg).exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
      exact (hlin.sub hexp).congr_deriv (by ring)
    have hlog2_pos : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hlog2_le1 : Real.log 2 ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [exp_one_gt_d9]
    have hψ_nonneg : 0 ≤ ψ u := by
      by_cases hle : u ≤ Real.log 2
      · have hmono : MonotoneOn ψ (Set.Icc 0 (Real.log 2)) := by
          refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.log 2)) ?_ ?_ ?_
          · exact (by fun_prop : Continuous ψ).continuousOn
          · exact fun t _ ↦ (hψd t).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [(hψd t).deriv]
            have ht2 : t ≤ Real.log 2 := (interior_subset ht).2
            have hex : (1 / 2 : ℝ) ≤ exp (-t) := by
              rw [exp_neg, one_div, inv_le_inv₀ (by norm_num) (exp_pos t)]
              calc exp t ≤ exp (Real.log 2) := exp_le_exp.2 ht2
                _ = 2 := exp_log (by norm_num)
            linarith
        have := hmono ⟨le_rfl, hlog2_pos⟩ ⟨hu0, hle⟩ hu0
        simpa [ψ] using this
      · have hge : Real.log 2 ≤ u := (not_le.1 hle).le
        have hanti : AntitoneOn ψ (Set.Icc (Real.log 2) 1) := by
          refine antitoneOn_of_deriv_nonpos (convex_Icc (Real.log 2) 1) ?_ ?_ ?_
          · exact (by fun_prop : Continuous ψ).continuousOn
          · exact fun t _ ↦ (hψd t).differentiableAt.differentiableWithinAt
          · intro t ht
            rw [(hψd t).deriv]
            have ht2 : Real.log 2 ≤ t := (interior_subset ht).1
            have hex : exp (-t) ≤ 1 / 2 := by
              rw [exp_neg, one_div, inv_le_inv₀ (exp_pos t) (by norm_num)]
              calc (2 : ℝ) = exp (Real.log 2) := (exp_log (by norm_num)).symm
                _ ≤ exp t := exp_le_exp.2 ht2
            linarith
        have h1val : 0 ≤ ψ 1 := by
          dsimp [ψ]
          have heinv : exp (-1 : ℝ) ≤ 1 / 2 := by
            rw [exp_neg, one_div, inv_le_inv₀ (exp_pos 1) (by norm_num)]
            linarith [exp_one_gt_d9]
          linarith
        exact h1val.trans (hanti ⟨hge, hu1⟩ ⟨hlog2_le1, le_rfl⟩ hu1)
    linarith [show ψ u = 1 - u / 2 - exp (-u) from rfl]
  exact h2.trans h1

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact mul_le_mul (hfg a (mem_insert_self a s))
      (ih (fun i hi ↦ hf i (mem_insert_of_mem hi)) (fun i hi ↦ hfg i (mem_insert_of_mem hi)))
      (prod_nonneg fun i hi ↦ hf i (mem_insert_of_mem hi))
      ((hf a (mem_insert_self a s)).trans (hfg a (mem_insert_self a s)))

private lemma integral_poly3_mul_cos (c0 c1 c2 c3 a b y : ℝ) (hy : y ≠ 0) :
    ∫ t in a..b, (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) * cos (t * y) =
      (((c0 + c1 * b + c2 * b ^ 2 + c3 * b ^ 3) / y - (2 * c2 + 6 * c3 * b) / y ^ 3) *
          sin (b * y) +
        ((c1 + 2 * c2 * b + 3 * c3 * b ^ 2) / y ^ 2 - (6 * c3) / y ^ 4) * cos (b * y)) -
      (((c0 + c1 * a + c2 * a ^ 2 + c3 * a ^ 3) / y - (2 * c2 + 6 * c3 * a) / y ^ 3) *
          sin (a * y) +
        ((c1 + 2 * c2 * a + 3 * c3 * a ^ 2) / y ^ 2 - (6 * c3) / y ^ 4) * cos (a * y)) := by
  let F : ℝ → ℝ := fun t ↦
    ((c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) / y - (2 * c2 + 6 * c3 * t) / y ^ 3) * sin (t * y) +
    ((c1 + 2 * c2 * t + 3 * c3 * t ^ 2) / y ^ 2 - (6 * c3) / y ^ 4) * cos (t * y)
  have hderiv : ∀ t ∈ Set.uIcc a b,
      HasDerivAt F ((c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) * cos (t * y)) t := fun t _ ↦ by
    have hp : HasDerivAt (fun u : ℝ ↦ c0 + c1 * u + c2 * u ^ 2 + c3 * u ^ 3)
        (c1 + 2 * c2 * t + 3 * c3 * t ^ 2) t := by
      have h := (((hasDerivAt_const t c0).add ((hasDerivAt_id' t).const_mul c1)).add
        ((hasDerivAt_pow 2 t).const_mul c2)).add ((hasDerivAt_pow 3 t).const_mul c3)
      refine h.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hp1 : HasDerivAt (fun u : ℝ ↦ c1 + 2 * c2 * u + 3 * c3 * u ^ 2)
        (2 * c2 + 6 * c3 * t) t := by
      have h := ((hasDerivAt_const t c1).add ((hasDerivAt_id' t).const_mul (2 * c2))).add
        ((hasDerivAt_pow 2 t).const_mul (3 * c3))
      refine h.congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hp2 : HasDerivAt (fun u : ℝ ↦ 2 * c2 + 6 * c3 * u) (6 * c3) t := by
      have h := (hasDerivAt_const t (2 * c2)).add ((hasDerivAt_id' t).const_mul (6 * c3))
      refine h.congr_deriv ?_; ring
    have hty : HasDerivAt (fun u : ℝ ↦ u * y) y t :=
      ((hasDerivAt_id' t).mul_const y).congr_deriv (by ring)
    have hd1 := ((hp.div_const y).sub (hp2.div_const (y ^ 3))).mul hty.sin
    have hd2 := ((hp1.div_const (y ^ 2)).sub (hasDerivAt_const t ((6 * c3) / y ^ 4))).mul hty.cos
    refine (hd1.add hd2).congr_deriv ?_
    simp only [Pi.sub_apply]
    field_simp [hy]; ring
  have hint : IntervalIntegrable
      (fun t ↦ (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) * cos (t * y)) volume a b :=
    (by fun_prop : Continuous fun t : ℝ ↦
      (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) * cos (t * y)).intervalIntegrable a b
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint

private lemma integral_exp_neg_sq_div_four_le {b : ℝ} (hb : 5 ≤ b) :
    ∫ ξ in (5 : ℝ)..b, exp (-(ξ ^ 2 / 4)) ≤ (2 / 5 : ℝ) * exp (-(25 / 4 : ℝ)) := by
  have hint1 : IntervalIntegrable (fun ξ : ℝ ↦ exp (-(ξ ^ 2 / 4))) volume 5 b :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ exp (-(ξ ^ 2 / 4))).intervalIntegrable 5 b
  have hint2 : IntervalIntegrable (fun ξ : ℝ ↦ (ξ / 5) * exp (-(ξ ^ 2 / 4))) volume 5 b :=
    (by fun_prop : Continuous fun ξ : ℝ ↦ (ξ / 5) * exp (-(ξ ^ 2 / 4))).intervalIntegrable 5 b
  have h1 : ∫ ξ in (5 : ℝ)..b, exp (-(ξ ^ 2 / 4)) ≤
      ∫ ξ in (5 : ℝ)..b, (ξ / 5) * exp (-(ξ ^ 2 / 4)) := by
    refine intervalIntegral.integral_mono_on hb hint1 hint2 fun ξ hξ ↦ ?_
    have hge : 1 ≤ ξ / 5 := by linarith [hξ.1]
    nlinarith [exp_pos (-(ξ ^ 2 / 4))]
  let G : ℝ → ℝ := fun ξ ↦ -(2 / 5 : ℝ) * exp (-(ξ ^ 2 / 4))
  have hG : ∀ ξ ∈ Set.uIcc (5 : ℝ) b, HasDerivAt G ((ξ / 5) * exp (-(ξ ^ 2 / 4))) ξ := fun ξ _ ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ -(u ^ 2 / 4)) (-(ξ / 2)) ξ := by
      refine (((hasDerivAt_pow 2 ξ).div_const 4).neg).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    refine ((hd.exp).const_mul (-(2 / 5 : ℝ))).congr_deriv ?_; ring
  have heval : ∫ ξ in (5 : ℝ)..b, (ξ / 5) * exp (-(ξ ^ 2 / 4)) = G b - G 5 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG hint2
  have hGb : G b ≤ 0 := by
    dsimp [G]; exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (exp_pos _).le
  have hG5 : -G 5 = (2 / 5 : ℝ) * exp (-(25 / 4 : ℝ)) := by dsimp [G]; norm_num
  linarith

/-! ### Section 1: Nonnegative compactly supported Fourier minorant (`lem:rs-fourier-minorant`) -/

private def bSpline2Weight (t : ℝ) : ℝ :=
  if |t| ≤ 2 then (2 - |t|) / 4 else 0

private def bSpline4Weight (t : ℝ) : ℝ :=
  if |t| ≤ 2 then (32 - 12 * |t| ^ 2 + 3 * |t| ^ 3) / 96
  else if |t| ≤ 4 then (4 - |t|) ^ 3 / 96
  else 0

/-- The compactly supported nonnegative spline weight `K̂(t) = w_4(t) - (1 / 2) w_2(t)` on
`[-4, 4]`, whose cosine Fourier transform equals `sinc(y)^4 - (1 / 2) sinc(y)^2` and minorizes the
indicator of `[-√2, √2]`. -/
def fourierMinorantWeight (t : ℝ) : ℝ :=
  if |t| ≤ 2 then (8 + 3 * |t| * (|t| - 2) ^ 2) / 96
  else if |t| ≤ 4 then (4 - |t|) ^ 3 / 96
  else 0

/-- Defining piecewise formula for `fourierMinorantWeight`. -/
theorem fourierMinorantWeight_def (t : ℝ) :
    fourierMinorantWeight t =
      if |t| ≤ 2 then (8 + 3 * |t| * (|t| - 2) ^ 2) / 96
      else if |t| ≤ 4 then (4 - |t|) ^ 3 / 96
      else 0 := by
  rfl

private lemma fourierMinorantWeight_eq_sub (t : ℝ) :
    fourierMinorantWeight t = bSpline4Weight t - (1 / 2 : ℝ) * bSpline2Weight t := by
  simp only [fourierMinorantWeight, bSpline4Weight, bSpline2Weight]
  split_ifs <;> ring

/-- `fourierMinorantWeight` is an even function on `ℝ`. -/
@[simp]
theorem fourierMinorantWeight_neg (t : ℝ) :
    fourierMinorantWeight (-t) = fourierMinorantWeight t := by
  simp [fourierMinorantWeight_def, abs_neg]

/-- `fourierMinorantWeight` is nonnegative everywhere on `ℝ`. -/
theorem fourierMinorantWeight_nonneg (t : ℝ) : 0 ≤ fourierMinorantWeight t := by
  rw [fourierMinorantWeight_def]
  split_ifs with h1 h2
  · positivity
  · have : 0 ≤ 4 - |t| := sub_nonneg.2 h2; positivity
  · exact le_rfl

/-- `fourierMinorantWeight` is bounded above by `1 / 3` everywhere on `ℝ`. -/
theorem fourierMinorantWeight_le (t : ℝ) : fourierMinorantWeight t ≤ 1 / 3 := by
  rw [fourierMinorantWeight_def]
  split_ifs with h1 h2
  · have h0 : 0 ≤ |t| := abs_nonneg t
    have hpoly : 8 + 3 * |t| * (|t| - 2) ^ 2 ≤ 32 := by
      have hid : 32 - (8 + 3 * |t| * (|t| - 2) ^ 2) =
          3 * (2 - |t|) * ((|t| - 1) ^ 2 + 3) + 12 * |t| := by ring
      have h1' : 0 ≤ 3 * (2 - |t|) * ((|t| - 1) ^ 2 + 3) := by
        have : 0 ≤ 2 - |t| := sub_nonneg.2 h1; positivity
      linarith
    linarith
  · have hgt : 2 < |t| := not_le.1 h1
    have h0 : 0 ≤ 4 - |t| := sub_nonneg.2 h2
    have hle2 : 4 - |t| ≤ 2 := by linarith
    have hcube : (4 - |t|) ^ 3 ≤ 8 := by
      have : (4 - |t|) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ h0 hle2 3
      linarith [show (2 : ℝ) ^ 3 = 8 by norm_num]
    linarith
  · norm_num

/-- On `[-2, 2]`, `fourierMinorantWeight` is bounded below by `1 / 12`. -/
theorem one_div_twelve_le_fourierMinorantWeight {t : ℝ} (ht : |t| ≤ 2) :
    (1 / 12 : ℝ) ≤ fourierMinorantWeight t := by
  rw [fourierMinorantWeight_def, ite_eq_left ht]
  have h0 : 0 ≤ 3 * |t| * (|t| - 2) ^ 2 := by positivity
  linarith

private lemma continuous_bSpline2Weight : Continuous bSpline2Weight := by
  have h1 : Continuous (fun u : ℝ ↦ if u ≤ 2 then (2 - u) / 4 else 0) :=
    Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
      (fun u hu ↦ by simp [hu])
  exact h1.comp continuous_abs

private lemma continuous_bSpline4Weight : Continuous bSpline4Weight := by
  have h1 : Continuous (fun u : ℝ ↦
      if u ≤ 2 then (32 - 12 * u ^ 2 + 3 * u ^ 3) / 96
      else if u ≤ 4 then (4 - u) ^ 3 / 96
      else 0) := by
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun u hu ↦ ?_)
    · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
        (fun u hu ↦ by simp [hu])
    · simp [hu]; norm_num
  exact h1.comp continuous_abs

private lemma continuous_fourierMinorantWeight : Continuous fourierMinorantWeight := by
  have h1 : Continuous (fun u : ℝ ↦
      if u ≤ 2 then (8 + 3 * u * (u - 2) ^ 2) / 96
      else if u ≤ 4 then (4 - u) ^ 3 / 96
      else 0) := by
    refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const (fun u hu ↦ ?_)
    · refine Continuous.if_le (by fun_prop) continuous_const continuous_id continuous_const
        (fun u hu ↦ by simp [hu])
    · simp [hu]; norm_num
  exact h1.comp continuous_abs

private lemma integral_bSpline2_mul_cos (y : ℝ) :
    ∫ t in (-2 : ℝ)..2, bSpline2Weight t * cos (t * y) =
      if y = 0 then 1 else (sin y / y) ^ 2 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ bSpline2Weight t * cos (t * y)) volume a b :=
    fun a b ↦ (continuous_bSpline2Weight.mul (by fun_prop)).intervalIntegrable a b
  have hneg : ∫ t in (-2 : ℝ)..0, bSpline2Weight t * cos (t * y) =
      ∫ t in (0 : ℝ)..2, bSpline2Weight t * cos (t * y) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t ↦ bSpline2Weight t * cos (t * y)) (a := (-2 : ℝ)) (b := 0)
    have harg : ∀ t : ℝ, bSpline2Weight (-t) * cos (-t * y) = bSpline2Weight t * cos (t * y) := by
      intro t; simp [bSpline2Weight, abs_neg, neg_mul, cos_neg]
    have hlhs : ∫ t in (-2 : ℝ)..0, bSpline2Weight (-t) * cos (-t * y) =
        ∫ t in (-2 : ℝ)..0, bSpline2Weight t * cos (t * y) :=
      intervalIntegral.integral_congr fun t _ ↦ harg t
    rw [← hlhs]; simpa only [neg_zero, neg_neg] using hcomp
  have hcongr : ∫ t in (0 : ℝ)..2, bSpline2Weight t * cos (t * y) =
      ∫ t in (0 : ℝ)..2, ((2 - t) / 4) * cos (t * y) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht
    simp [bSpline2Weight, abs_of_nonneg ht.1, ht.2]
  have hsplit : ∫ t in (-2 : ℝ)..2, bSpline2Weight t * cos (t * y) =
      2 * ∫ t in (0 : ℝ)..2, ((2 - t) / 4) * cos (t * y) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-2) 0) (hint 0 2), hneg, hcongr]
    ring
  rw [hsplit]
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, cos_zero, mul_one, ↓reduceIte]
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun u : ℝ ↦ (2 * u - u ^ 2 / 2) / 4) ((2 - t) / 4) t := fun t _ ↦ by
      refine ((((hasDerivAt_id' t).const_mul 2).sub
        ((hasDerivAt_pow 2 t).div_const 2)).div_const 4).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    have hi : IntervalIntegrable (fun t : ℝ ↦ (2 - t) / 4) volume 0 2 :=
      (by fun_prop : Continuous fun t : ℝ ↦ (2 - t) / 4).intervalIntegrable 0 2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hi]
    norm_num
  · simp only [hy, ↓reduceIte]
    have hpoly : ∫ t in (0 : ℝ)..2, ((2 - t) / 4) * cos (t * y) =
        ∫ t in (0 : ℝ)..2, ((1 / 2 : ℝ) + (-(1 / 4 : ℝ)) * t + 0 * t ^ 2 + 0 * t ^ 3) *
          cos (t * y) := intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hpoly, integral_poly3_mul_cos _ _ _ _ 0 2 y hy]
    have hcos2 : cos (2 * y) = 1 - 2 * sin y ^ 2 := by rw [cos_two_mul', cos_sq']; ring
    simp only [mul_zero, zero_mul, sin_zero, cos_zero]
    rw [hcos2]; field_simp [hy]; ring

private lemma integral_bSpline4_mul_cos (y : ℝ) :
    ∫ t in (-4 : ℝ)..4, bSpline4Weight t * cos (t * y) =
      if y = 0 then 1 else (sin y / y) ^ 4 := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ bSpline4Weight t * cos (t * y)) volume a b :=
    fun a b ↦ (continuous_bSpline4Weight.mul (by fun_prop)).intervalIntegrable a b
  have hneg : ∫ t in (-4 : ℝ)..0, bSpline4Weight t * cos (t * y) =
      ∫ t in (0 : ℝ)..4, bSpline4Weight t * cos (t * y) := by
    have hcomp := intervalIntegral.integral_comp_neg
      (f := fun t ↦ bSpline4Weight t * cos (t * y)) (a := (-4 : ℝ)) (b := 0)
    have harg : ∀ t : ℝ, bSpline4Weight (-t) * cos (-t * y) = bSpline4Weight t * cos (t * y) := by
      intro t; simp [bSpline4Weight, abs_neg, neg_mul, cos_neg]
    have hlhs : ∫ t in (-4 : ℝ)..0, bSpline4Weight (-t) * cos (-t * y) =
        ∫ t in (-4 : ℝ)..0, bSpline4Weight t * cos (t * y) :=
      intervalIntegral.integral_congr fun t _ ↦ harg t
    rw [← hlhs]; simpa only [neg_zero, neg_neg] using hcomp
  have hsplit : ∫ t in (-4 : ℝ)..4, bSpline4Weight t * cos (t * y) =
      2 * ((∫ t in (0 : ℝ)..2, ((32 - 12 * t ^ 2 + 3 * t ^ 3) / 96) * cos (t * y)) +
        ∫ t in (2 : ℝ)..4, ((4 - t) ^ 3 / 96) * cos (t * y)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-4) 0) (hint 0 4), hneg,
      ← two_mul, ← intervalIntegral.integral_add_adjacent_intervals (hint 0 2) (hint 2 4)]
    congr 1; congr 1
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 2)] at ht
      simp [bSpline4Weight, abs_of_nonneg ht.1, ht.2]
    · refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] at ht
      have ht0 : 0 ≤ t := by linarith [ht.1]
      simp only [bSpline4Weight, abs_of_nonneg ht0, ht.2, ↓reduceIte]
      split_ifs with hle2
      · have : t = 2 := le_antisymm hle2 ht.1
        subst this; ring
      · rfl
  rw [hsplit]
  by_cases hy : y = 0
  · subst hy
    simp only [mul_zero, cos_zero, mul_one, ↓reduceIte]
    have hd1 : ∀ t ∈ Set.uIcc (0 : ℝ) 2,
        HasDerivAt (fun u : ℝ ↦ (32 * u - 4 * u ^ 3 + 3 / 4 * u ^ 4) / 96)
          ((32 - 12 * t ^ 2 + 3 * t ^ 3) / 96) t := fun t _ ↦ by
      refine (((((hasDerivAt_id' t).const_mul 32).sub
        ((hasDerivAt_pow 3 t).const_mul 4)).add
        ((hasDerivAt_pow 4 t).const_mul (3 / 4 : ℝ))).div_const 96).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring
    have hd2 : ∀ t ∈ Set.uIcc (2 : ℝ) 4,
        HasDerivAt (fun u : ℝ ↦ -((4 - u) ^ 4) / 384) ((4 - t) ^ 3 / 96) t := fun t _ ↦ by
      have hsub : HasDerivAt (fun u : ℝ ↦ 4 - u) (-1) t :=
        ((hasDerivAt_const t (4 : ℝ)).sub (hasDerivAt_id' t)).congr_deriv (by ring)
      refine (((hsub.pow 4).neg).div_const 384).congr_deriv ?_
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one]; ring
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ (32 - 12 * t ^ 2 + 3 * t ^ 3) / 96) volume 0 2 :=
      (by fun_prop : Continuous fun t : ℝ ↦
        (32 - 12 * t ^ 2 + 3 * t ^ 3) / 96).intervalIntegrable 0 2
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ (4 - t) ^ 3 / 96) volume 2 4 :=
      (by fun_prop : Continuous fun t : ℝ ↦ (4 - t) ^ 3 / 96).intervalIntegrable 2 4
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd1 hi1,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd2 hi2]
    norm_num
  · simp only [hy, ↓reduceIte]
    have hp1 : ∫ t in (0 : ℝ)..2, ((32 - 12 * t ^ 2 + 3 * t ^ 3) / 96) * cos (t * y) =
        ∫ t in (0 : ℝ)..2, ((1 / 3 : ℝ) + 0 * t + (-(1 / 8 : ℝ)) * t ^ 2 + (1 / 32 : ℝ) * t ^ 3) *
          cos (t * y) := intervalIntegral.integral_congr fun t _ ↦ by ring
    have hp2 : ∫ t in (2 : ℝ)..4, ((4 - t) ^ 3 / 96) * cos (t * y) =
        ∫ t in (2 : ℝ)..4, ((2 / 3 : ℝ) + (-(1 / 2 : ℝ)) * t + (1 / 8 : ℝ) * t ^ 2 +
          (-(1 / 96 : ℝ)) * t ^ 3) * cos (t * y) :=
      intervalIntegral.integral_congr fun t _ ↦ by ring
    rw [hp1, hp2, integral_poly3_mul_cos _ _ _ _ 0 2 y hy,
      integral_poly3_mul_cos _ _ _ _ 2 4 y hy]
    have hcos2 : cos (2 * y) = 1 - 2 * sin y ^ 2 := by rw [cos_two_mul', cos_sq']; ring
    have hcos4 : cos (4 * y) = 1 - 8 * sin y ^ 2 + 8 * sin y ^ 4 := by
      have : 4 * y = 2 * (2 * y) := by ring
      rw [this, cos_two_mul, hcos2]; ring
    simp only [mul_zero, zero_mul, sin_zero, cos_zero]
    rw [hcos2, hcos4]; field_simp [hy]; ring

/-- Pointwise Fourier minorant inequality: the cosine integral of `fourierMinorantWeight` is at
most the indicator of `[-√2, √2]`. -/
theorem fourierMinorant_le_indicator (y : ℝ) :
    ∫ t in (-4 : ℝ)..4, fourierMinorantWeight t * cos (t * y) ≤
      if |y| ≤ √2 then (1 : ℝ) else 0 := by
  have hsplit : ∫ t in (-4 : ℝ)..4, fourierMinorantWeight t * cos (t * y) =
      (∫ t in (-4 : ℝ)..4, bSpline4Weight t * cos (t * y)) -
        (1 / 2 : ℝ) * ∫ t in (-2 : ℝ)..2, bSpline2Weight t * cos (t * y) := by
    have hint4 : IntervalIntegrable (fun t ↦ bSpline4Weight t * cos (t * y)) volume (-4) 4 :=
      (continuous_bSpline4Weight.mul (by fun_prop)).intervalIntegrable _ _
    have hint2 : IntervalIntegrable
        (fun t ↦ (1 / 2 : ℝ) * (bSpline2Weight t * cos (t * y))) volume (-4) 4 :=
      (continuous_const.mul (continuous_bSpline2Weight.mul (by fun_prop))).intervalIntegrable _ _
    have hsub : ∫ t in (-4 : ℝ)..4, fourierMinorantWeight t * cos (t * y) =
        (∫ t in (-4 : ℝ)..4, bSpline4Weight t * cos (t * y)) -
          (1 / 2 : ℝ) * ∫ t in (-4 : ℝ)..4, bSpline2Weight t * cos (t * y) := by
      have hpt : (fun t ↦ fourierMinorantWeight t * cos (t * y)) =
          fun t ↦ bSpline4Weight t * cos (t * y) -
            (1 / 2 : ℝ) * (bSpline2Weight t * cos (t * y)) := by
        ext t; rw [fourierMinorantWeight_eq_sub]; ring
      rw [hpt, intervalIntegral.integral_sub hint4 hint2, intervalIntegral.integral_const_mul]
    rw [hsub]
    congr 2
    have hi : ∀ a b : ℝ, IntervalIntegrable (fun t ↦ bSpline2Weight t * cos (t * y)) volume a b :=
      fun a b ↦ (continuous_bSpline2Weight.mul (by fun_prop)).intervalIntegrable a b
    have hleft : ∫ t in (-4 : ℝ)..(-2), bSpline2Weight t * cos (t * y) = 0 := by
      rw [← intervalIntegral.integral_zero (a := (-4 : ℝ)) (b := -2) (μ := volume)]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (-4 : ℝ) ≤ -2)] at ht
      have ht_neg : t < 0 := by linarith [ht.2]
      by_cases h2 : t = -2
      · subst h2; simp [bSpline2Weight]
      · have hlt : t < -2 := lt_of_le_of_ne ht.2 h2
        have hgt : ¬ |t| ≤ 2 := by rw [abs_of_neg ht_neg]; linarith
        simp [bSpline2Weight, hgt]
    have hright : ∫ t in (2 : ℝ)..4, bSpline2Weight t * cos (t * y) = 0 := by
      rw [← intervalIntegral.integral_zero (a := (2 : ℝ)) (b := 4) (μ := volume)]
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le (by norm_num : (2 : ℝ) ≤ 4)] at ht
      have ht_pos : 0 < t := by linarith [ht.1]
      by_cases h2 : t = 2
      · subst h2; simp [bSpline2Weight]
      · have hgt' : 2 < t := lt_of_le_of_ne ht.1 (Ne.symm h2)
        have hgt : ¬ |t| ≤ 2 := by rw [abs_of_pos ht_pos]; linarith
        simp [bSpline2Weight, hgt]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hi (-4) (-2)) (hi (-2) 4), hleft,
      zero_add, ← intervalIntegral.integral_add_adjacent_intervals (hi (-2) 2) (hi 2 4), hright,
      add_zero]
  rw [hsplit, integral_bSpline4_mul_cos, integral_bSpline2_mul_cos]
  by_cases hy : y = 0
  · subst hy
    simp [sqrt_nonneg]
  · simp only [hy, ↓reduceIte]
    have hsinc_le : (sin y / y) ^ 2 ≤ 1 := by
      have habs : |sin y| ≤ |y| := abs_sin_le_abs
      have hdiv : |sin y / y| ≤ 1 := by
        rw [abs_div, div_le_one (abs_pos.2 hy)]; exact habs
      have := sq_le_sq.2 (by simpa using hdiv : |sin y / y| ≤ |(1 : ℝ)|)
      simpa using this
    split_ifs with hle
    · have hnn : 0 ≤ (sin y / y) ^ 2 := sq_nonneg _
      have h4 : (sin y / y) ^ 4 ≤ 1 := by nlinarith
      linarith
    · have hgt : √2 < |y| := not_le.1 hle
      have hy2 : 2 < y ^ 2 := by
        nlinarith [hgt, sqrt_nonneg 2, sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sq_abs y]
      have hsin1 : sin y ^ 2 ≤ 1 := sin_sq_le_one y
      have hle_half : (sin y / y) ^ 2 ≤ 1 / 2 := by
        rw [div_pow, div_le_div_iff₀ (sq_pos_of_ne_zero hy) (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hnn : 0 ≤ (sin y / y) ^ 2 := sq_nonneg _
      have : (sin y / y) ^ 4 = (sin y / y) ^ 2 * (sin y / y) ^ 2 := by ring
      nlinarith

/-! ### Section 2: Characteristic function and greedy sign choice (`lem:rs-greedy-sign`) -/

/-- Exact trigonometric characteristic-function identity for a shifted scalar Rademacher sum:
`𝔼_ε cos(ξ * (∑ i, ε_i c_i + μ)) = cos(ξ * μ) * ∏ i, cos(ξ * c_i)`. -/
theorem expect_cos_rademacher_add {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) (μ ξ : ℝ) :
    (𝔼 ε : ι → ℤˣ, cos (ξ * (∑ i, (ε i : ℝ) * c i + μ))) =
      cos (ξ * μ) * ∏ i, cos (ξ * c i) := by
  have hfin : ∀ (n : ℕ) (b : Fin n → ℝ) (m : ℝ),
      (𝔼 ε : Fin n → ℤˣ, cos (ξ * (∑ i, (ε i : ℝ) * b i + m))) =
        cos (ξ * m) * ∏ i, cos (ξ * b i) := by
    intro n
    induction n with
    | zero => intro b m; simp
    | succ n ih =>
      intro b m
      rw [expect_fin_cons]
      have hstep (ε : Fin n → ℤˣ) :
          (cos (ξ * (∑ i, (Fin.cons (α := fun _ ↦ ℤˣ) 1 ε i : ℝ) * b i + m)) +
            cos (ξ * (∑ i, (Fin.cons (α := fun _ ↦ ℤˣ) (-1) ε i : ℝ) * b i + m))) / 2 =
            cos (ξ * b 0) * cos (ξ * (∑ i, (ε i : ℝ) * b i.succ + m)) := by
        set S := ∑ i : Fin n, (ε i : ℝ) * b i.succ + m
        have h1 : ∑ i : Fin (n + 1), (Fin.cons (α := fun _ ↦ ℤˣ) 1 ε i : ℝ) * b i + m =
            S + b 0 := by
          rw [Fin.sum_univ_succ]; simp [S]; ring
        have h2 : ∑ i : Fin (n + 1), (Fin.cons (α := fun _ ↦ ℤˣ) (-1) ε i : ℝ) * b i + m =
            S - b 0 := by
          rw [Fin.sum_univ_succ]; simp [S]; ring
        rw [h1, h2, mul_add, mul_sub, cos_add, cos_sub]; ring
      rw [expect_congr rfl fun ε _ ↦ hstep ε, ← mul_expect, ih (fun i ↦ b i.succ) m,
        Fin.prod_univ_succ]
      ring
  let e := Fintype.equivFin ι
  have h := hfin (Fintype.card ι) (c ∘ e.symm) μ
  have hlhs : (𝔼 ε : Fin (Fintype.card ι) → ℤˣ,
      cos (ξ * (∑ i, (ε i : ℝ) * (c ∘ e.symm) i + μ))) =
      𝔼 ε : ι → ℤˣ, cos (ξ * (∑ i, (ε i : ℝ) * c i + μ)) := by
    refine Fintype.expect_equiv (e.symm.arrowCongr (Equiv.refl ℤˣ)) _ _ fun δ ↦ ?_
    congr 2; congr 1
    rw [← e.symm.sum_comp]; simp [Function.comp]
  have hprod : ∏ i, cos (ξ * (c ∘ e.symm) i) = ∏ i, cos (ξ * c i) :=
    e.symm.prod_comp (fun x ↦ cos (ξ * c x))
  rwa [hlhs, hprod] at h

/-- **Greedy sign choice.** Given a finite family `c : ι → ℝ` with `0 ≤ c i ≤ M` for all `i`,
there exists a sign assignment `ε : ι → ℤˣ` with `|∑ i, (ε i : ℝ) * c i| ≤ M`. -/
theorem exists_units_abs_sum_le_max {ι : Type*} [Fintype ι] (c : ι → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hc0 : ∀ i, 0 ≤ c i) (hcM : ∀ i, c i ≤ M) :
    ∃ ε : ι → ℤˣ, |∑ i, (ε i : ℝ) * c i| ≤ M := by
  have hfin : ∀ (n : ℕ) (b : Fin n → ℝ), (∀ i, 0 ≤ b i) → (∀ i, b i ≤ M) →
      ∃ ε : Fin n → ℤˣ, |∑ i, (ε i : ℝ) * b i| ≤ M := by
    intro n
    induction n with
    | zero => intro _ _ _; exact ⟨fun i ↦ i.elim0, by simpa⟩
    | succ n ih =>
      intro b hb0 hbM
      obtain ⟨ε', hε'⟩ := ih (fun i ↦ b i.succ) (fun i ↦ hb0 i.succ) (fun i ↦ hbM i.succ)
      set S := ∑ i : Fin n, (ε' i : ℝ) * b i.succ
      by_cases hS : 0 ≤ S
      · refine ⟨Fin.cons (-1) ε', ?_⟩
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Units.val_neg, Units.val_one,
          Int.cast_neg, Int.cast_one, neg_one_mul, Fin.cons_succ]
        rw [abs_le] at hε' ⊢
        have := hb0 0; have := hbM 0
        constructor <;> linarith
      · refine ⟨Fin.cons 1 ε', ?_⟩
        rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Units.val_one, Int.cast_one, one_mul,
          Fin.cons_succ]
        rw [abs_le] at hε' ⊢
        have := hb0 0; have := hbM 0
        constructor <;> linarith
  let e := Fintype.equivFin ι
  obtain ⟨ε, hε⟩ := hfin (Fintype.card ι) (c ∘ e.symm) (fun i ↦ hc0 _) (fun i ↦ hcM _)
  refine ⟨fun i ↦ ε (e i), ?_⟩
  have hsum : ∑ i, (ε (e i) : ℝ) * c i = ∑ j, (ε j : ℝ) * (c ∘ e.symm) j := by
    rw [← e.sum_comp]; simp [Function.comp]
  rwa [hsum]

private lemma exists_units_greedy_step_fin :
    ∀ (k : ℕ) (b : Fin k → ℝ) (z R : ℝ),
      (∀ i, 0 ≤ b i) → (∀ i, b i ≤ R) → |z| ≤ R + ∑ i, b i →
      ∃ ε : Fin k → ℤˣ, |z + ∑ i, (ε i : ℝ) * b i| ≤ R
  | 0, _, z, R, _, _, hz => ⟨fun i ↦ i.elim0, by simpa using hz⟩
  | k + 1, b, z, R, hb0, hbR, hz => by
    have hsum : ∑ i : Fin (k + 1), b i = b 0 + ∑ i : Fin k, b i.succ := Fin.sum_univ_succ b
    by_cases hz0 : 0 ≤ z
    · have hz' : |z - b 0| ≤ R + ∑ i : Fin k, b i.succ := by
        have hnn : 0 ≤ ∑ i : Fin k, b i.succ := sum_nonneg fun i _ ↦ hb0 i.succ
        rw [abs_of_nonneg hz0, hsum] at hz
        rw [abs_le]; constructor <;> linarith [hb0 0, hbR 0]
      obtain ⟨ε', hε'⟩ := exists_units_greedy_step_fin k (fun i ↦ b i.succ) (z - b 0) R
        (fun i ↦ hb0 i.succ) (fun i ↦ hbR i.succ) hz'
      refine ⟨Fin.cons (-1) ε', ?_⟩
      have heq : z + ∑ i : Fin (k + 1), (Fin.cons (α := fun _ ↦ ℤˣ) (-1) ε' i : ℝ) * b i =
          (z - b 0) + ∑ i : Fin k, (ε' i : ℝ) * b i.succ := by
        rw [Fin.sum_univ_succ]; simp; ring
      rwa [heq]
    · have hz' : |z + b 0| ≤ R + ∑ i : Fin k, b i.succ := by
        have hnn : 0 ≤ ∑ i : Fin k, b i.succ := sum_nonneg fun i _ ↦ hb0 i.succ
        rw [abs_of_neg (not_le.1 hz0), hsum] at hz
        rw [abs_le]; constructor <;> linarith [hb0 0, hbR 0]
      obtain ⟨ε', hε'⟩ := exists_units_greedy_step_fin k (fun i ↦ b i.succ) (z + b 0) R
        (fun i ↦ hb0 i.succ) (fun i ↦ hbR i.succ) hz'
      refine ⟨Fin.cons 1 ε', ?_⟩
      have heq : z + ∑ i : Fin (k + 1), (Fin.cons (α := fun _ ↦ ℤˣ) 1 ε' i : ℝ) * b i =
          (z + b 0) + ∑ i : Fin k, (ε' i : ℝ) * b i.succ := by
        rw [Fin.sum_univ_succ]; simp; ring
      rwa [heq]

/-- **Greedy coordinate-peeling inequality.** Separating a subset `B` of coordinates satisfying
`0 ≤ c i ≤ R` enlarges the small-ball radius from `R` to `R + ∑ i ∈ B, c i` at probability cost
`(2 : ℝ) ^ (- (B.card : ℤ))`. -/
theorem rademacher_small_ball_greedy_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Finset ι) (c : ι → ℝ) {R : ℝ} (hc0 : ∀ i ∈ B, 0 ≤ c i) (hcR : ∀ i ∈ B, c i ≤ R) :
    ((2 : ℝ) ^ (B.card))⁻¹ *
        (𝔼 ε : {i // i ∉ B} → ℤˣ,
          if |∑ i : {i // i ∉ B}, (ε i : ℝ) * c i.val| ≤ R + ∑ i ∈ B, c i then (1 : ℝ) else 0) ≤
      𝔼 ε : ι → ℤˣ, if |∑ i, (ε i : ℝ) * c i| ≤ R then (1 : ℝ) else 0 := by
  let e : (ι → ℤˣ) ≃ (({i // i ∈ B} → ℤˣ) × ({i // i ∉ B} → ℤˣ)) :=
    { toFun := fun ε ↦ (fun i ↦ ε i.val, fun i ↦ ε i.val)
      invFun := fun p i ↦ if hi : i ∈ B then p.1 ⟨i, hi⟩ else p.2 ⟨i, hi⟩
      left_inv := fun ε ↦ by ext i; by_cases hi : i ∈ B <;> simp [hi]
      right_inv := fun p ↦ by
        ext ⟨i, hi⟩
        · simp [hi]
        · simp [hi] }
  rw [← Fintype.expect_equiv e.symm _ _ fun _ ↦ rfl, ← univ_product_univ, expect_product,
    expect_comm, mul_expect]
  refine expect_le_expect fun ε₂ _ ↦ ?_
  set z := ∑ i : {i // i ∉ B}, (ε₂ i : ℝ) * c i.val
  have hsplit (ε₁ : {i // i ∈ B} → ℤˣ) :
      ∑ i : ι, (e.symm (ε₁, ε₂) i : ℝ) * c i = z + ∑ i : {i // i ∈ B}, (ε₁ i : ℝ) * c i.val := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ B)]
    have h1 : ∑ i ∈ univ.filter (· ∈ B), (e.symm (ε₁, ε₂) i : ℝ) * c i =
        ∑ i : {i // i ∈ B}, (ε₁ i : ℝ) * c i.val := by
      refine sum_bij (fun i hi ↦ ⟨i, (mem_filter.1 hi).2⟩) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
      · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ _; exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩
      · intro i hi; simp [e, (mem_filter.1 hi).2]
    have h2 : ∑ i ∈ univ.filter (· ∉ B), (e.symm (ε₁, ε₂) i : ℝ) * c i = z := by
      refine sum_bij (fun i hi ↦ ⟨i, (mem_filter.1 hi).2⟩) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
      · intro i₁ _ i₂ _ h; exact congrArg Subtype.val h
      · intro ⟨i, hi⟩ _; exact ⟨i, mem_filter.2 ⟨mem_univ _, hi⟩, rfl⟩
      · intro i hi; simp [e, (mem_filter.1 hi).2]
    rw [h1, h2, add_comm]
  simp_rw [hsplit]
  split_ifs with hz
  · rw [mul_one]
    let eqB : {i // i ∈ B} ≃ Fin B.card := Fintype.equivFinOfCardEq (by simp)
    have hsumB : ∑ i ∈ B, c i = ∑ j : Fin B.card, c (eqB.symm j).val := by
      rw [← sum_coe_sort B c, ← eqB.symm.sum_comp]
    rw [hsumB] at hz
    obtain ⟨ε₀, hε₀⟩ := exists_units_greedy_step_fin B.card (fun j ↦ c (eqB.symm j).val) z R
      (fun j ↦ hc0 _ (eqB.symm j).property) (fun j ↦ hcR _ (eqB.symm j).property) hz
    let ε₁ : {i // i ∈ B} → ℤˣ := fun i ↦ ε₀ (eqB i)
    have hε₁ : |z + ∑ i : {i // i ∈ B}, (ε₁ i : ℝ) * c i.val| ≤ R := by
      have : ∑ i : {i // i ∈ B}, (ε₁ i : ℝ) * c i.val =
          ∑ j : Fin B.card, (ε₀ j : ℝ) * c (eqB.symm j).val := by
        rw [← eqB.sum_comp]; simp [ε₁]
      rwa [this]
    rw [Fintype.expect_eq_sum_div_card]
    have hcard : (Fintype.card ({i // i ∈ B} → ℤˣ) : ℝ) = (2 : ℝ) ^ B.card := by
      have h2 : Fintype.card ℤˣ = 2 := by
        rw [Fintype.card, univ_units_int, card_pair (by decide)]
      rw [Fintype.card_fun, Fintype.card_coe, h2]
      norm_cast
    rw [hcard, div_eq_inv_mul]
    have hsingle := single_le_sum
      (f := fun ε : {i // i ∈ B} → ℤˣ ↦
        if |z + ∑ i : {i // i ∈ B}, (ε i : ℝ) * c i.val| ≤ R then (1 : ℝ) else 0)
      (fun ε _ ↦ by split_ifs <;> norm_num) (mem_univ ε₁)
    have hge1 : (1 : ℝ) ≤ ∑ ε : {i // i ∈ B} → ℤˣ,
        if |z + ∑ i : {i // i ∈ B}, (ε i : ℝ) * c i.val| ≤ R then (1 : ℝ) else 0 := by
      rw [ite_eq_left hε₁] at hsingle; exact hsingle
    simpa [mul_one] using
      mul_le_mul_of_nonneg_left hge1 (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ B.card)⁻¹)
  · rw [mul_zero]
    exact expect_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-! ### Section 3: Uniform shifted small-ball bound (`thm:rs-shifted-small-ball`) -/

/-- **Uniform shifted small-ball inequality for Rademacher sums.**
Let `c : ι → ℝ` be a finite family of weights with `1 / 2 ≤ ∑ i, c i ^ 2 ≤ 1`, let `R ∈ (0, 2]`
satisfy `|c i| ≤ R / 6` for every `i`, and let `μ ∈ ℝ` satisfy `|μ| ≤ 1 / 5`. Then
`ℙ(|∑ i, ε_i c_i + μ| ≤ R) ≥ (1 / 100) * R`. -/
theorem rademacher_shifted_small_ball_lower_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ι → ℝ) {R μ : ℝ} (hR0 : 0 < R) (hR2 : R ≤ 2) (hμ : |μ| ≤ 1 / 5)
    (hvar_lo : 1 / 2 ≤ ∑ i, c i ^ 2) (hvar_hi : ∑ i, c i ^ 2 ≤ 1)
    (hc : ∀ i, |c i| ≤ R / 6) :
    (1 / 100 : ℝ) * R ≤
      𝔼 ε : ι → ℤˣ, if |∑ i, (ε i : ℝ) * c i + μ| ≤ R then (1 : ℝ) else 0 := by
  set w := R / 2
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := by dsimp [w]; linarith
  have h1le4w : (1 : ℝ) ≤ 4 / w := by rw [le_div_iff₀ hw0]; linarith
  -- Step 1: Pointwise minorant for each sign vector ε
  have hminor (ε : ι → ℤˣ) :
      w * ∫ ξ in (-(4 / w))..(4 / w),
          fourierMinorantWeight (w * ξ) * cos (ξ * (∑ i, (ε i : ℝ) * c i + μ)) ≤
        if |∑ i, (ε i : ℝ) * c i + μ| ≤ R then (1 : ℝ) else 0 := by
    set x := ∑ i, (ε i : ℝ) * c i + μ
    have hchg : w * ∫ ξ in (-(4 / w))..(4 / w),
          fourierMinorantWeight (w * ξ) * cos (ξ * x) =
        ∫ t in (-4 : ℝ)..4, fourierMinorantWeight t * cos (t * (x / w)) := by
      have hsub := intervalIntegral.integral_comp_mul_left
        (f := fun t ↦ fourierMinorantWeight t * cos (t * (x / w)))
        (a := -(4 / w)) (b := 4 / w) hw0.ne'
      have harg : ∀ ξ : ℝ, (w * ξ) * (x / w) = ξ * x := fun ξ ↦ by field_simp [hw0.ne']
      simp_rw [harg] at hsub
      have h4 : w * (4 / w) = 4 := mul_div_cancel₀ 4 hw0.ne'
      have hm4 : w * -(4 / w) = -4 := by rw [mul_neg, h4]
      rw [h4, hm4] at hsub
      rw [hsub, smul_eq_mul, mul_inv_cancel_left₀ hw0.ne']
    rw [hchg]
    calc ∫ t in (-4 : ℝ)..4, fourierMinorantWeight t * cos (t * (x / w))
        ≤ if |x / w| ≤ √2 then (1 : ℝ) else 0 := fourierMinorant_le_indicator (x / w)
      _ ≤ if |x| ≤ R then (1 : ℝ) else 0 := by
          split_ifs with h1 h2
          · exact le_rfl
          · exfalso; apply h2
            rw [abs_div, abs_of_pos hw0, div_le_iff₀ hw0] at h1
            have hsq2 : √2 ≤ 2 := by
              rw [sqrt_le_left (by norm_num)]; norm_num
            have : √2 * w ≤ 2 * w := mul_le_mul_of_nonneg_right hsq2 hw0.le
            linarith [show 2 * w = R by dsimp [w]; ring]
          · norm_num
          · exact le_rfl
  -- Step 2: Average the minorant over ε and swap finite expectation with integral
  have havg : w * ∫ ξ in (-(4 / w))..(4 / w),
        fourierMinorantWeight (w * ξ) * (cos (ξ * μ) * ∏ i, cos (ξ * c i)) ≤
      𝔼 ε : ι → ℤˣ, if |∑ i, (ε i : ℝ) * c i + μ| ≤ R then (1 : ℝ) else 0 := by
    have hcomm : 𝔼 ε : ι → ℤˣ,
        (w * ∫ ξ in (-(4 / w))..(4 / w),
          fourierMinorantWeight (w * ξ) * cos (ξ * (∑ i, (ε i : ℝ) * c i + μ))) =
        w * ∫ ξ in (-(4 / w))..(4 / w),
          fourierMinorantWeight (w * ξ) * (cos (ξ * μ) * ∏ i, cos (ξ * c i)) := by
      rw [← mul_expect, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
        ← intervalIntegral.integral_finsetSum]
      · rw [← intervalIntegral.integral_const_mul]
        congr 1; refine intervalIntegral.integral_congr fun ξ _ ↦ ?_
        rw [← expect_cos_rademacher_add, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
          ← mul_sum]
        ring
      · intro ε _
        exact ((continuous_fourierMinorantWeight.comp (continuous_const.mul continuous_id)).mul
          (by fun_prop)).intervalIntegrable _ _
    rw [← hcomm]
    exact expect_le_expect fun ε _ ↦ hminor ε
  -- Step 3: Evenness reduces [-4/w, 4/w] to 2 * ∫_0^{4/w}
  set Φ : ℝ → ℝ := fun ξ ↦ fourierMinorantWeight (w * ξ) * (cos (ξ * μ) * ∏ i, cos (ξ * c i))
  have hΦ_cont : Continuous Φ :=
    (continuous_fourierMinorantWeight.comp (continuous_const.mul continuous_id)).mul
      ((by fun_prop : Continuous fun ξ : ℝ ↦ cos (ξ * μ)).mul
        (by fun_prop : Continuous fun ξ : ℝ ↦ ∏ i, cos (ξ * c i)))
  have hΦ_even : ∀ ξ : ℝ, Φ (-ξ) = Φ ξ := fun ξ ↦ by
    simp only [Φ, mul_neg, fourierMinorantWeight_neg, neg_mul, cos_neg]
  have hsymm : ∫ ξ in (-(4 / w))..(4 / w), Φ ξ = 2 * ∫ ξ in (0 : ℝ)..(4 / w), Φ ξ := by
    have hneg : ∫ ξ in (-(4 / w))..0, Φ ξ = ∫ ξ in (0 : ℝ)..(4 / w), Φ ξ := by
      have := intervalIntegral.integral_comp_neg (f := Φ) (a := -(4 / w)) (b := 0)
      simpa [hΦ_even] using this
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hΦ_cont.intervalIntegrable _ _) (hΦ_cont.intervalIntegrable _ _), hneg]; ring
  -- Step 4: Pointwise bounds on [0, 4/w]
  have harg_pi : ∀ ξ ∈ Set.Icc (0 : ℝ) (4 / w), ∀ i, |ξ * c i| ≤ π / 2 := by
    intro ξ hξ i
    rw [abs_mul, abs_of_nonneg hξ.1]
    have h1 : ξ * |c i| ≤ (4 / w) * (R / 6) :=
      mul_le_mul hξ.2 (hc i) (abs_nonneg _) (by positivity)
    have h2 : (4 / w) * (R / 6) = 4 / 3 := by dsimp [w]; field_simp [hR0.ne']; ring
    linarith [pi_gt_three]
  have hprod_nn : ∀ ξ ∈ Set.Icc (0 : ℝ) (4 / w), 0 ≤ ∏ i, cos (ξ * c i) := fun ξ hξ ↦
    prod_nonneg fun i _ ↦ cos_nonneg_of_mem_Icc
      ⟨by linarith [(abs_le.1 (harg_pi ξ hξ i)).1], (abs_le.1 (harg_pi ξ hξ i)).2⟩
  -- Main region [0, 1]: integrand ≥ 1 / (24 * e)
  have hmain : (1 / (24 * exp 1) : ℝ) ≤ ∫ ξ in (0 : ℝ)..1, Φ ξ := by
    have hle : ∫ _ in (0 : ℝ)..1, (1 / (24 * exp 1) : ℝ) ≤ ∫ ξ in (0 : ℝ)..1, Φ ξ := by
      refine intervalIntegral.integral_mono_on (by norm_num)
        (continuous_const.intervalIntegrable 0 1)
        (hΦ_cont.intervalIntegrable _ _) fun ξ hξ ↦ ?_
      have hwξ : |w * ξ| ≤ 2 := by
        rw [abs_of_nonneg (mul_nonneg hw0.le hξ.1)]
        nlinarith [hξ.2]
      have hK : (1 / 12 : ℝ) ≤ fourierMinorantWeight (w * ξ) :=
        one_div_twelve_le_fourierMinorantWeight hwξ
      have hcosμ : (1 / 2 : ℝ) ≤ cos (ξ * μ) := by
        have h1 : |ξ * μ| ≤ 1 / 5 := by
          rw [abs_mul, abs_of_nonneg hξ.1]
          calc ξ * |μ| ≤ 1 * (1 / 5) := mul_le_mul hξ.2 hμ (abs_nonneg _) zero_le_one
            _ = 1 / 5 := one_mul _
        have h2 := one_sub_sq_div_two_le_cos_real (ξ * μ)
        have hsq : (ξ * μ) ^ 2 ≤ (1 / 5 : ℝ) ^ 2 :=
          sq_le_sq.2 (by simpa [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 5)] using h1)
        linarith
      have hprod : exp (-1 : ℝ) ≤ ∏ i, cos (ξ * c i) := by
        calc exp (-1 : ℝ) ≤ exp (-(ξ ^ 2 * ∑ i, c i ^ 2)) := by
              apply exp_le_exp.2
              have hξ2 : ξ ^ 2 ≤ 1 := by nlinarith [hξ.1, hξ.2]
              have hnn : 0 ≤ ∑ i, c i ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _
              nlinarith
          _ = ∏ i, exp (-((ξ * c i) ^ 2)) := by
              rw [← exp_sum]
              congr 1
              rw [mul_sum, ← sum_neg_distrib]
              refine sum_congr rfl fun i _ ↦ by ring
          _ ≤ ∏ i, cos (ξ * c i) := by
              refine prod_le_prod_of_nonneg univ (fun i _ ↦ (exp_pos _).le) fun i _ ↦ ?_
              refine exp_neg_sq_le_cos ?_
              rw [abs_mul, abs_of_nonneg hξ.1]
              have hci := hc i
              nlinarith [hξ.1, hξ.2, abs_nonneg (c i)]
      calc (1 / (24 * exp 1) : ℝ) = (1 / 12) * ((1 / 2) * exp (-1)) := by
            rw [exp_neg]; field_simp [(exp_pos 1).ne']; ring
        _ ≤ fourierMinorantWeight (w * ξ) * (cos (ξ * μ) * ∏ i, cos (ξ * c i)) :=
            mul_le_mul hK (mul_le_mul hcosμ hprod (exp_pos _).le (by linarith))
              (by positivity) (fourierMinorantWeight_nonneg _)
    simpa using hle
  -- Middle region [1, min 5 (4/w)]: integrand ≥ 0
  set T := min (5 : ℝ) (4 / w)
  have h1T : 1 ≤ T := le_min (by norm_num) h1le4w
  have hT4w : T ≤ 4 / w := min_le_right _ _
  have hmid : 0 ≤ ∫ ξ in (1 : ℝ)..T, Φ ξ := by
    have hzero : ∫ _ in (1 : ℝ)..T, (0 : ℝ) ≤ ∫ ξ in (1 : ℝ)..T, Φ ξ := by
      refine intervalIntegral.integral_mono_on h1T (continuous_const.intervalIntegrable 1 T)
        (hΦ_cont.intervalIntegrable _ _) fun ξ hξ ↦ ?_
      have hξ5 : ξ ≤ 5 := hξ.2.trans (min_le_left _ _)
      have hcosμ : 0 ≤ cos (ξ * μ) := by
        have habs : |ξ * μ| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg (by linarith [hξ.1])]
          calc ξ * |μ| ≤ 5 * (1 / 5) := mul_le_mul hξ5 hμ (abs_nonneg _) (by norm_num)
            _ = 1 := by norm_num
        exact cos_nonneg_of_mem_Icc
          ⟨by linarith [(abs_le.1 habs).1, pi_gt_three],
            by linarith [(abs_le.1 habs).2, pi_gt_three]⟩
      exact mul_nonneg (fourierMinorantWeight_nonneg _)
        (mul_nonneg hcosμ (hprod_nn ξ ⟨by linarith [hξ.1], hξ.2.trans hT4w⟩))
    simpa using hzero
  -- Tail region [T, 4/w]: integral ≥ -(2 / 15) * exp (-25 / 4)
  have htail : -((2 / 15 : ℝ) * exp (-(25 / 4 : ℝ))) ≤ ∫ ξ in T..(4 / w), Φ ξ := by
    by_cases hcase : 4 / w ≤ 5
    · have hTeq : T = 4 / w := min_eq_right hcase
      rw [hTeq, intervalIntegral.integral_same]
      have : 0 ≤ (2 / 15 : ℝ) * exp (-(25 / 4 : ℝ)) := by positivity
      linarith
    · have h5lt : 5 ≤ 4 / w := (not_le.1 hcase).le
      have hTeq : T = 5 := min_eq_left h5lt
      rw [hTeq]
      have hpt : ∫ ξ in (5 : ℝ)..(4 / w), (-(1 / 3 : ℝ) * exp (-(ξ ^ 2 / 4))) ≤
          ∫ ξ in (5 : ℝ)..(4 / w), Φ ξ := by
        have hint_lo : IntervalIntegrable
            (fun ξ : ℝ ↦ -(1 / 3 : ℝ) * exp (-(ξ ^ 2 / 4))) volume 5 (4 / w) :=
          (by fun_prop : Continuous fun ξ : ℝ ↦
            -(1 / 3 : ℝ) * exp (-(ξ ^ 2 / 4))).intervalIntegrable 5 (4 / w)
        refine intervalIntegral.integral_mono_on h5lt hint_lo
          (hΦ_cont.intervalIntegrable _ _) fun ξ hξ ↦ ?_
        have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) (4 / w) := ⟨by linarith [hξ.1], hξ.2⟩
        have hprod_le : ∏ i, cos (ξ * c i) ≤ exp (-(ξ ^ 2 / 4)) := by
          calc ∏ i, cos (ξ * c i)
              ≤ ∏ i, exp (-((ξ * c i) ^ 2 / 2)) :=
                prod_le_prod_of_nonneg univ (fun i _ ↦ cos_nonneg_of_mem_Icc
                  ⟨by linarith [(abs_le.1 (harg_pi ξ hξ_mem i)).1],
                    (abs_le.1 (harg_pi ξ hξ_mem i)).2⟩)
                  fun i _ ↦ cos_le_exp_neg_sq_div_two (harg_pi ξ hξ_mem i)
            _ = exp (-(ξ ^ 2 * (∑ i, c i ^ 2) / 2)) := by
                rw [← exp_sum]
                congr 1
                rw [mul_sum, sum_div, ← sum_neg_distrib]
                refine sum_congr rfl fun i _ ↦ by ring
            _ ≤ exp (-(ξ ^ 2 / 4)) := by
                apply exp_le_exp.2; nlinarith [sq_nonneg ξ]
        have hK_le : fourierMinorantWeight (w * ξ) ≤ 1 / 3 := fourierMinorantWeight_le _
        have hK_nn : 0 ≤ fourierMinorantWeight (w * ξ) := fourierMinorantWeight_nonneg _
        have hcos_ge : -1 ≤ cos (ξ * μ) := neg_one_le_cos _
        have hp_nn : 0 ≤ ∏ i, cos (ξ * c i) := hprod_nn ξ hξ_mem
        have h1 : -(1 : ℝ) * (∏ i, cos (ξ * c i)) ≤ cos (ξ * μ) * ∏ i, cos (ξ * c i) :=
          mul_le_mul_of_nonneg_right hcos_ge hp_nn
        have h2 : -(1 / 3 : ℝ) * (∏ i, cos (ξ * c i)) ≤
            fourierMinorantWeight (w * ξ) * (cos (ξ * μ) * ∏ i, cos (ξ * c i)) := by
          nlinarith
        nlinarith
      rw [intervalIntegral.integral_const_mul] at hpt
      have hint_exp := integral_exp_neg_sq_div_four_le h5lt
      linarith
  -- Step 5: Combine the three pieces and evaluate the numerical constant
  have htotal : (1 / (24 * exp 1) - (2 / 15 : ℝ) * exp (-(25 / 4 : ℝ))) ≤
      ∫ ξ in (0 : ℝ)..(4 / w), Φ ξ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hΦ_cont.intervalIntegrable 0 T) (hΦ_cont.intervalIntegrable T (4 / w)),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hΦ_cont.intervalIntegrable 0 1) (hΦ_cont.intervalIntegrable 1 T)]
    linarith
  have hconst : (1 / 100 : ℝ) ≤ 1 / (24 * exp 1) - (2 / 15 : ℝ) * exp (-(25 / 4 : ℝ)) := by
    have he_lt : exp 1 < 3 := by linarith [exp_one_lt_d9]
    have he_gt : (2 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]
    have hterm1 : (1 / 72 : ℝ) ≤ 1 / (24 * exp 1) := by
      rw [one_div_le_one_div (by positivity) (by positivity)]
      linarith
    have hterm2 : exp (-(25 / 4 : ℝ)) ≤ 1 / 64 := by
      have h6 : exp (-(25 / 4 : ℝ)) ≤ exp (-6 : ℝ) := exp_le_exp.2 (by norm_num)
      have he6 : (64 : ℝ) ≤ exp (6 : ℝ) := by
        have hpow : exp (6 : ℝ) = exp 1 ^ 6 := by
          rw [← exp_natCast_mul]; norm_num
        rw [hpow]
        have : (2 : ℝ) ^ 6 ≤ exp 1 ^ 6 := pow_le_pow_left₀ (by norm_num) he_gt.le 6
        linarith [show (2 : ℝ) ^ 6 = 64 by norm_num]
      calc exp (-(25 / 4 : ℝ)) ≤ exp (-6 : ℝ) := h6
        _ = (exp 6)⁻¹ := exp_neg 6
        _ ≤ 1 / 64 := by rw [one_div]; exact inv_anti₀ (by norm_num) he6
    linarith
  calc (1 / 100 : ℝ) * R
      = R * (1 / 100) := mul_comm _ _
    _ ≤ R * (∫ ξ in (0 : ℝ)..(4 / w), Φ ξ) :=
        mul_le_mul_of_nonneg_left (hconst.trans htotal) hR0.le
    _ = w * ∫ ξ in (-(4 / w))..(4 / w), Φ ξ := by
        rw [hsymm]; dsimp [w]; ring
    _ ≤ 𝔼 ε : ι → ℤˣ, if |∑ i, (ε i : ℝ) * c i + μ| ≤ R then (1 : ℝ) else 0 := havg

private lemma rademacher_small_ball_split {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : Finset ι) (c : ι → ℝ) {R Rnew : ℝ} (hR0 : 0 < R) (hR2 : R ≤ 2) (hRle : R ≤ Rnew)
    (hvarH : ∑ m ∈ H, c m ^ 2 ≤ 5 / 256)
    (hvarL_lo : 1 / 2 ≤ ∑ m ∈ univ \ H, c m ^ 2)
    (hvarL_hi : ∑ m ∈ univ \ H, c m ^ 2 ≤ 1)
    (hcL : ∀ m ∈ univ \ H, |c m| ≤ R / 6) :
    (1 / 200 : ℝ) * R ≤
      𝔼 ε : ι → ℤˣ, if |∑ m, (ε m : ℝ) * c m| ≤ Rnew then (1 : ℝ) else 0 := by
  let eHL : (ι → ℤˣ) ≃ (({m : ι // m ∈ H} → ℤˣ) × ({m : ι // m ∉ H} → ℤˣ)) :=
    { toFun := fun ε ↦ (fun m ↦ ε m.val, fun m ↦ ε m.val)
      invFun := fun q m ↦ if hm : m ∈ H then q.1 ⟨m, hm⟩ else q.2 ⟨m, hm⟩
      left_inv := fun ε ↦ by ext m; by_cases hm : m ∈ H <;> simp [hm]
      right_inv := fun q ↦ by ext ⟨m, hm⟩ <;> simp [hm] }
  have hsum_H (f : ι → ℝ) :
      ∑ m : {m : ι // m ∈ H}, f m.val = ∑ m ∈ H, f m :=
    sum_bij (fun m _ ↦ m.val) (fun m _ ↦ m.property) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun m hm ↦ ⟨⟨m, hm⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hsum_L (f : ι → ℝ) :
      ∑ m : {m : ι // m ∉ H}, f m.val = ∑ m ∈ univ \ H, f m :=
    sum_bij (fun m _ ↦ m.val) (fun m _ ↦ mem_sdiff.2 ⟨mem_univ _, m.property⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun m hm ↦ ⟨⟨m, (mem_sdiff.1 hm).2⟩, mem_univ _, rfl⟩) (fun _ _ ↦ rfl)
  have hsplit (εH : {m : ι // m ∈ H} → ℤˣ) (εL : {m : ι // m ∉ H} → ℤˣ) :
      ∑ m : ι, (eHL.symm (εH, εL) m : ℝ) * c m =
        (∑ m : {m : ι // m ∉ H}, (εL m : ℝ) * c m.val) +
          ∑ m : {m : ι // m ∈ H}, (εH m : ℝ) * c m.val := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ H)]
    have h1 : ∑ m ∈ univ.filter (· ∈ H), (eHL.symm (εH, εL) m : ℝ) * c m =
        ∑ m : {m : ι // m ∈ H}, (εH m : ℝ) * c m.val :=
      sum_bij (fun m hm ↦ ⟨m, (mem_filter.1 hm).2⟩) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨m, hm⟩ _ ↦ ⟨m, mem_filter.2 ⟨mem_univ _, hm⟩, rfl⟩)
        (fun m hm ↦ by simp [eHL, (mem_filter.1 hm).2])
    have h2 : ∑ m ∈ univ.filter (· ∉ H), (eHL.symm (εH, εL) m : ℝ) * c m =
        ∑ m : {m : ι // m ∉ H}, (εL m : ℝ) * c m.val :=
      sum_bij (fun m hm ↦ ⟨m, (mem_filter.1 hm).2⟩) (fun _ _ ↦ mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun ⟨m, hm⟩ _ ↦ ⟨m, mem_filter.2 ⟨mem_univ _, hm⟩, rfl⟩)
        (fun m hm ↦ by simp [eHL, (mem_filter.1 hm).2])
    rw [h1, h2, add_comm]
  set XH : ({m : ι // m ∈ H} → ℤˣ) → ℝ := fun ε ↦ ∑ m, (ε m : ℝ) * c m.val
  have hmarkovH : (1 / 2 : ℝ) ≤ 𝔼 εH, if |XH εH| ≤ 1 / 5 then (1 : ℝ) else 0 := by
    have hsqH : (𝔼 εH, XH εH ^ 2) = ∑ m ∈ H, c m ^ 2 := by
      have h := expect_norm_sum_units_smul_sq ℝ (fun m : {m : ι // m ∈ H} ↦ c m.val)
      have h1 : (𝔼 εH, XH εH ^ 2) = ∑ m : {m : ι // m ∈ H}, c m.val ^ 2 := by
        simpa [XH, Real.norm_eq_abs, sq_abs, Units.smul_def, zsmul_eq_mul] using h
      exact h1.trans (hsum_H fun m ↦ c m ^ 2)
    have hptH (εH : {m : ι // m ∈ H} → ℤˣ) :
        1 - 25 * XH εH ^ 2 ≤ if |XH εH| ≤ 1 / 5 then (1 : ℝ) else 0 := by
      split_ifs with h
      · have hnn : 0 ≤ 25 * XH εH ^ 2 := by positivity
        linarith
      · have hgt : 1 / 5 < |XH εH| := not_le.1 h
        have hsq : 1 / 25 < XH εH ^ 2 := by nlinarith [sq_abs (XH εH)]
        linarith
    have hle := expect_le_expect fun εH (_ : εH ∈ univ) ↦ hptH εH
    rw [expect_sub_distrib, expect_const univ_nonempty, ← mul_expect, hsqH] at hle
    linarith
  have hvarL_lo' : 1 / 2 ≤ ∑ m : {m : ι // m ∉ H}, c m.val ^ 2 := by
    rwa [hsum_L fun m ↦ c m ^ 2]
  have hvarL_hi' : ∑ m : {m : ι // m ∉ H}, c m.val ^ 2 ≤ 1 := by
    rwa [hsum_L fun m ↦ c m ^ 2]
  have hcL' (m : {m : ι // m ∉ H}) : |c m.val| ≤ R / 6 :=
    hcL m.val (mem_sdiff.2 ⟨mem_univ _, m.property⟩)
  rw [← Fintype.expect_equiv eHL.symm _ _ fun _ ↦ rfl, ← univ_product_univ, expect_product]
  simp_rw [hsplit]
  have hstep (εH : {m : ι // m ∈ H} → ℤˣ) :
      ((1 / 100 : ℝ) * R) * (if |XH εH| ≤ 1 / 5 then (1 : ℝ) else 0) ≤
        𝔼 εL : {m : ι // m ∉ H} → ℤˣ,
          if |∑ m : {m : ι // m ∉ H}, (εL m : ℝ) * c m.val + XH εH| ≤ Rnew
          then (1 : ℝ) else 0 := by
    split_ifs with hμ
    · rw [mul_one]
      have hsb := rademacher_shifted_small_ball_lower_bound
        (fun m : {m : ι // m ∉ H} ↦ c m.val) hR0 hR2 hμ hvarL_lo' hvarL_hi' hcL'
      exact hsb.trans (expect_le_expect fun εL _ ↦ by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (h1.trans hRle) h2
        · norm_num
        · exact le_rfl)
    · rw [mul_zero]
      exact expect_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  calc (1 / 200 : ℝ) * R = ((1 / 100 : ℝ) * R) * (1 / 2) := by ring
    _ ≤ ((1 / 100 : ℝ) * R) * (𝔼 εH, if |XH εH| ≤ 1 / 5 then (1 : ℝ) else 0) :=
        mul_le_mul_of_nonneg_left hmarkovH (by positivity)
    _ = 𝔼 εH, ((1 / 100 : ℝ) * R) * (if |XH εH| ≤ 1 / 5 then (1 : ℝ) else 0) := by
        rw [mul_expect]
    _ ≤ _ := expect_le_expect fun εH _ ↦ hstep εH

/-- **Near-diagonal small-ball bound for perturbed Rademacher sums.**
For `n ≥ 64`, unit `a : Fin n → ℝ`, `t ∈ (255 / 256, 1)`, and distinct `i ≠ j` with
`w k = (1 - t) * a k ^ 2 + t / n` and `c k = √(w k)`, let
`R_* = if c i ≤ 3 / √n then c i + c j / 2 else (c i + c j) / 2`. Then
`ℙ(|∑_{m ≠ i, j} ε_m c_m| ≤ R_*) ≥ 2^(-6) * (1 / 200) * (if c i ≤ 3 / √n then 1 / √n else c i / 2)`.
-/
theorem rademacher_near_diagonal_small_ball {n : ℕ} (hn64 : 64 ≤ n) (a : Fin n → ℝ)
    (ha : ∑ k, a k ^ 2 = 1) {t : ℝ} (ht0 : 255 / 256 < t) (ht1 : t < 1)
    {i j : Fin n} (hij : i ≠ j) :
    let w : Fin n → ℝ := fun k ↦ (1 - t) * a k ^ 2 + t / n
    let c : Fin n → ℝ := fun k ↦ √(w k)
    let Rstar : ℝ := if c i ≤ 3 / √(n : ℝ) then c i + c j / 2 else (c i + c j) / 2
    ((2 : ℝ) ^ (6 : ℕ))⁻¹ * ((1 / 200 : ℝ) *
        (if c i ≤ 3 / √(n : ℝ) then (1 : ℝ) / √(n : ℝ) else c i / 2)) ≤
      𝔼 ε : {m : Fin n // m ≠ i ∧ m ≠ j} → ℤˣ,
        if |∑ m : {m : Fin n // m ≠ i ∧
          m ≠ j}, (ε m : ℝ) * c m.val| ≤ Rstar then (1 : ℝ) else 0 := by
  intro w c Rstar
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn64' : (64 : ℝ) ≤ n := by exact_mod_cast hn64
  have hw_lo (k : Fin n) : 255 / (256 * (n : ℝ)) ≤ w k := by
    dsimp [w]
    have h1 : 0 ≤ (1 - t) * a k ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h2 : 255 / (256 * (n : ℝ)) ≤ t / n := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    linarith
  have hw_pos (k : Fin n) : 0 < w k := lt_of_lt_of_le (by positivity) (hw_lo k)
  have hw_sum : ∑ k : Fin n, w k = 1 := by
    simp only [w, sum_add_distrib, ← mul_sum, ha, mul_one, sum_const, card_fin, nsmul_eq_mul]
    field_simp [hn_pos.ne']; ring
  have hu1 : c i ≤ 1 := by
    have hwi1 : w i ≤ 1 := by
      have := single_le_sum (f := w) (fun k _ ↦ (hw_pos k).le) (mem_univ i); linarith
    exact (sqrt_le_sqrt hwi1).trans (by rw [sqrt_one])
  set Rem := {m : Fin n // m ≠ i ∧ m ≠ j}
  let L : Finset Rem := univ.filter fun m ↦ w m.val ≤ 5 / (4 * (n : ℝ))
  let H : Finset Rem := univ.filter fun m ↦ ¬ w m.val ≤ 5 / (4 * (n : ℝ))
  have hsum_H_a : ∑ m ∈ H, a m.val ^ 2 ≤ 1 := by
    calc ∑ m ∈ H, a m.val ^ 2 = ∑ k ∈ H.image Subtype.val, a k ^ 2 :=
          (sum_image (f := fun k ↦ a k ^ 2) fun _ _ _ _ h ↦ Subtype.ext h).symm
      _ ≤ ∑ k : Fin n, a k ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ sq_nonneg _
      _ = 1 := ha
  have hH_card : (H.card : ℝ) < (n : ℝ) / 64 := by
    have hm_lb : ∀ m ∈ H, 64 / (n : ℝ) < a m.val ^ 2 := by
      intro m hm
      have hgt : 5 / (4 * (n : ℝ)) < w m.val := not_le.1 (mem_filter.1 hm).2
      have h1 : t / (n : ℝ) ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right ht1.le hn_pos.le
      have hsub : 5 / (4 * (n : ℝ)) - 1 / n = 1 / (4 * n) := by field_simp [hn_pos.ne']; ring
      have h2 : 1 / (4 * (n : ℝ)) < (1 - t) * a m.val ^ 2 := by dsimp [w] at hgt; linarith
      have h3 : (1 - t) * a m.val ^ 2 ≤ (1 / 256) * a m.val ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      have hmul : 256 * (1 / (4 * (n : ℝ))) = 64 / n := by field_simp [hn_pos.ne']; ring
      linarith
    by_cases hH0 : H = ∅
    · rw [hH0, card_empty, Nat.cast_zero]; positivity
    · have hlt : ∑ _m ∈ H, (64 / (n : ℝ)) < ∑ m ∈ H, a m.val ^ 2 :=
        sum_lt_sum_of_nonempty (ne_empty_iff_nonempty.1 hH0) hm_lb
      rw [sum_const, nsmul_eq_mul] at hlt
      have hlt2 := mul_lt_mul_of_pos_right (hlt.trans_le hsum_H_a) hn_pos
      rw [mul_assoc, div_mul_cancel₀ _ hn_pos.ne', one_mul] at hlt2
      linarith
  have hL_card : 6 ≤ L.card := by
    have htot : L.card + H.card = Fintype.card Rem := by
      simpa [L, H] using card_filter_add_card_filter_not (s := (univ : Finset Rem))
        (fun m ↦ w m.val ≤ 5 / (4 * (n : ℝ)))
    have hcard_rem : Fintype.card Rem = n - 2 := by
      let eRem : Rem ≃ {x // x ∈ (univ.erase i).erase j} :=
        { toFun := fun m ↦ ⟨m.val, mem_erase.2 ⟨m.property.2, mem_erase.2 ⟨m.property.1,
          mem_univ m.val⟩⟩⟩
          invFun := fun x ↦ ⟨x.val, (mem_erase.1 (mem_erase.1 x.property).2).1,
            (mem_erase.1 x.property).1⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr eRem, Fintype.card_coe,
        card_erase_of_mem (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩),
        card_erase_of_mem (mem_univ i), card_fin]
      omega
    have hH_nat : 64 * H.card < n := by
      have : (64 : ℝ) * (H.card : ℝ) < n := by linarith
      exact_mod_cast this
    omega
  obtain ⟨B0, hB0_sub, hB0_card⟩ := exists_subset_card_eq hL_card
  have hcm_L_ub (m : Rem) (hm : m ∈ L) : c m.val ≤ √(5 / (4 * (n : ℝ))) :=
    sqrt_le_sqrt (mem_filter.1 hm).2
  have hcm_L_lb (m : Rem) : √(255 / (256 * (n : ℝ))) ≤ c m.val := sqrt_le_sqrt (hw_lo m.val)
  have hRstar_ge : (3 / 2 : ℝ) * √(255 / (256 * (n : ℝ))) ≤ Rstar := by
    dsimp [Rstar]
    split_ifs with hu3
    · have hcu := sqrt_le_sqrt (hw_lo i); have hcv := sqrt_le_sqrt (hw_lo j); linarith
    · have hgt : 3 * (1 / √(n : ℝ)) < c i := by
        have := not_le.1 hu3; rwa [show 3 / √(n : ℝ) = 3 * (1 / √(n : ℝ)) by ring] at this
      have h1 : √(255 / (256 * (n : ℝ))) ≤ 1 / √(n : ℝ) := by
        rw [sqrt_div (by norm_num), sqrt_mul (by norm_num),
          show √(256 : ℝ) = 16 by rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num,
          div_le_div_iff₀ (by positivity) (sqrt_pos.2 hn_pos)]
        have : √255 ≤ 16 := by rw [sqrt_le_left (by norm_num)]; norm_num
        nlinarith [sqrt_pos.2 hn_pos]
      have hcv : 0 ≤ c j := sqrt_nonneg _
      linarith
  have hcm_le_Rstar (m : Rem) (hm : m ∈ B0) : c m.val ≤ Rstar := by
    have hsq : 5 / (4 * (n : ℝ)) ≤ (9 / 4) * (255 / (256 * (n : ℝ))) := by
      rw [show (9 / 4 : ℝ) * (255 / (256 * (n : ℝ))) = (2295 / 1024) / n by ring,
        show 5 / (4 * (n : ℝ)) = (5 / 4) / n by ring]
      exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
    have h2 : √(5 / (4 * (n : ℝ))) ≤ (3 / 2 : ℝ) * √(255 / (256 * (n : ℝ))) := by
      calc √(5 / (4 * (n : ℝ))) ≤ √((9 / 4) * (255 / (256 * (n : ℝ)))) := sqrt_le_sqrt hsq
        _ = (3 / 2) * √(255 / (256 * (n : ℝ))) := by
            rw [sqrt_mul (by norm_num), show √(9 / 4 : ℝ) = 3 / 2 by
              rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]
    exact (hcm_L_ub m (hB0_sub hm)).trans (h2.trans hRstar_ge)
  have hgreedy := rademacher_small_ball_greedy_step B0 (fun m : Rem ↦ c m.val) (R := Rstar)
    (fun m _ ↦ sqrt_nonneg _) hcm_le_Rstar
  set Rnew := Rstar + ∑ m ∈ B0, c m.val
  set R := min Rnew 2
  have hRnew_ge : (15 / 2 : ℝ) * √(255 / (256 * (n : ℝ))) ≤ Rnew := by
    have hsumB : (6 : ℝ) * √(255 / (256 * (n : ℝ))) ≤ ∑ m ∈ B0, c m.val := by
      calc (6 : ℝ) * √(255 / (256 * (n : ℝ)))
          = ∑ _m ∈ B0, √(255 / (256 * (n : ℝ))) := by
              rw [sum_const, hB0_card, nsmul_eq_mul]; norm_num
        _ ≤ ∑ m ∈ B0, c m.val := sum_le_sum fun m _ ↦ hcm_L_lb m
    dsimp [Rnew]; linarith
  have hR0 : 0 < R := lt_min (lt_of_lt_of_le (by positivity) hRnew_ge) (by norm_num)
  set NotB0 := {m : Rem // m ∉ B0}
  let H' : Finset NotB0 := univ.filter fun m ↦ m.val ∈ H
  have hvarH : ∑ m ∈ H', c m.val.val ^ 2 ≤ 5 / 256 := by
    have h1 : ∑ m ∈ H', c m.val.val ^ 2 ≤ ∑ m ∈ H, w m.val := by
      have heq : ∑ m ∈ H', c m.val.val ^ 2 = ∑ m ∈ H', w m.val.val :=
        sum_congr rfl fun m _ ↦ sq_sqrt (hw_pos _).le
      rw [heq]
      calc ∑ m ∈ H', w m.val.val = ∑ m ∈ H'.image Subtype.val, w m.val :=
            (sum_image (f := fun m : Rem ↦ w m.val) fun _ _ _ _ h ↦ Subtype.ext h).symm
        _ ≤ ∑ m ∈ H, w m.val := sum_le_sum_of_subset_of_nonneg
            (fun x hx ↦ by rcases mem_image.1 hx with ⟨y, hy, rfl⟩; exact (mem_filter.1 hy).2)
            fun _ _ _ ↦ (hw_pos _).le
    have h2 : ∑ m ∈ H, w m.val = (1 - t) * ∑ m ∈ H, a m.val ^ 2 + (H.card : ℝ) * (t / n) := by
      simp only [w, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have ht1' : (1 - t) * ∑ m ∈ H, a m.val ^ 2 ≤ 1 / 256 := by
      have : 0 ≤ ∑ m ∈ H, a m.val ^ 2 := sum_nonneg fun _ _ ↦ sq_nonneg _; nlinarith
    have ht2' : (H.card : ℝ) * (t / n) ≤ 1 / 64 := by
      calc (H.card : ℝ) * (t / n) ≤ ((n : ℝ) / 64) * (1 / n) :=
            mul_le_mul hH_card.le (div_le_div_of_nonneg_right ht1.le hn_pos.le)
              (by positivity) (by positivity)
        _ = 1 / 64 := by field_simp [hn_pos.ne']
    linarith
  have hsum_L'_eq : ∑ m ∈ univ \ H', c m.val.val ^ 2 = ∑ m ∈ univ \ H', w m.val.val :=
    sum_congr rfl fun m _ ↦ sq_sqrt (hw_pos _).le
  have hvarL_hi : ∑ m ∈ univ \ H', c m.val.val ^ 2 ≤ 1 := by
    rw [hsum_L'_eq, ← hw_sum]
    calc ∑ m ∈ univ \ H', w m.val.val
        = ∑ k ∈ (univ \ H').image (fun x : NotB0 ↦ x.val.val), w k :=
          (sum_image (f := w) fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)).symm
      _ ≤ ∑ k : Fin n, w k :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ ↦ (hw_pos _).le
  have hvarL_lo : 1 / 2 ≤ ∑ m ∈ univ \ H', c m.val.val ^ 2 := by
    have hrem_sum : ∑ m : Rem, w m.val = 1 - w i - w j := by
      have h2 := add_sum_erase univ w (mem_univ i)
      have h3 := add_sum_erase (univ.erase i) w (mem_erase.2 ⟨Ne.symm hij, mem_univ j⟩)
      have hbij : ∑ m ∈ (univ.erase i).erase j, w m = ∑ m : Rem, w m.val :=
        sum_bij (fun m hm ↦ ⟨m, (mem_erase.1 (mem_erase.1 hm).2).1, (mem_erase.1 hm).1⟩)
          (fun _ _ ↦ mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨m, hm1, hm2⟩ _ ↦ ⟨m, mem_erase.2 ⟨hm2, mem_erase.2 ⟨hm1, mem_univ m⟩⟩, rfl⟩)
          (fun _ _ ↦ rfl)
      linarith
    have hsplit1 : ∑ m : Rem, w m.val = (∑ m ∈ B0, w m.val) + ∑ m : NotB0, w m.val.val := by
      rw [← sum_filter_add_sum_filter_not univ (· ∈ B0)]
      congr 1
      · simp
      · exact sum_bij (fun m hm ↦ ⟨m, (mem_filter.1 hm).2⟩) (fun _ _ ↦ mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun ⟨m, hm⟩ _ ↦ ⟨m, mem_filter.2 ⟨mem_univ _, hm⟩, rfl⟩) (fun _ _ ↦ rfl)
    have hsplit2 : ∑ m : NotB0, w m.val.val =
        (∑ m ∈ H', c m.val.val ^ 2) + ∑ m ∈ univ \ H', c m.val.val ^ 2 := by
      rw [← sum_sdiff (subset_univ H'), add_comm]
      congr 1 <;> exact sum_congr rfl fun m _ ↦ (sq_sqrt (hw_pos _).le).symm
    have hwij : w i + w j ≤ 1 / 256 + 2 / 64 := by
      have haij : a i ^ 2 + a j ^ 2 ≤ 1 := by
        have := sum_le_sum_of_subset_of_nonneg (subset_univ ({i, j} : Finset (Fin n)))
          fun k _ _ ↦ sq_nonneg (a k)
        rw [sum_pair hij, ha] at this; exact this
      have htn : t / (n : ℝ) ≤ 1 / 64 :=
        (div_le_div_of_nonneg_right ht1.le hn_pos.le).trans
          (div_le_div_of_nonneg_left zero_le_one (by norm_num) hn64')
      dsimp [w]; nlinarith [sq_nonneg (a i), sq_nonneg (a j)]
    have hB0_sum : ∑ m ∈ B0, w m.val ≤ 30 / 256 := by
      calc ∑ m ∈ B0, w m.val ≤ ∑ _m ∈ B0, (5 / (4 * (n : ℝ))) :=
            sum_le_sum fun m hm ↦ (mem_filter.1 (hB0_sub hm)).2
        _ = 6 * (5 / (4 * (n : ℝ))) := by rw [sum_const, hB0_card, nsmul_eq_mul]; norm_num
        _ ≤ 6 * (5 / (4 * 64)) := by gcongr
        _ = 30 / 256 := by norm_num
    linarith
  have hcL_le (m : NotB0) (hm : m ∈ univ \ H') : |c m.val.val| ≤ R / 6 := by
    have hmL : m.val ∈ L := by
      rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
      by_contra hnot
      exact (mem_sdiff.1 hm).2 (mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, hnot⟩⟩)
    rw [abs_of_nonneg (sqrt_nonneg _),
      show R / 6 = min (Rnew / 6) (2 / 6) by
        dsimp [R]; exact (min_div_div_right (by norm_num : (0 : ℝ) ≤ 6) Rnew 2).symm]
    have h1 := hcm_L_ub m.val hmL
    refine le_min ?_ ?_
    · have hsq : 5 / (4 * (n : ℝ)) ≤ (5 / 4) ^ 2 * (255 / (256 * (n : ℝ))) := by
        rw [show (5 / 4 : ℝ) ^ 2 * (255 / (256 * (n : ℝ))) = (6375 / 4096) / n by ring,
          show 5 / (4 * (n : ℝ)) = (5 / 4) / n by ring]
        exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le
      have h2 : √(5 / (4 * (n : ℝ))) ≤ (5 / 4 : ℝ) * √(255 / (256 * (n : ℝ))) := by
        calc √(5 / (4 * (n : ℝ))) ≤ √((5 / 4) ^ 2 * (255 / (256 * (n : ℝ)))) := sqrt_le_sqrt hsq
          _ = (5 / 4) * √(255 / (256 * (n : ℝ))) := by
              rw [sqrt_mul (by norm_num), sqrt_sq (by norm_num)]
      linarith
    · have hsq : 5 / (4 * (n : ℝ)) ≤ 1 / 9 := by
        calc 5 / (4 * (n : ℝ)) ≤ 5 / (4 * 64) :=
              div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
          _ ≤ 1 / 9 := by norm_num
      exact h1.trans <| calc √(5 / (4 * (n : ℝ))) ≤ √(1 / 9) := sqrt_le_sqrt hsq
        _ = 2 / 6 := by rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num
  have hsmall := rademacher_small_ball_split H' (fun m : NotB0 ↦ c m.val.val) hR0 (min_le_right _ _)
    (min_le_left _ _) hvarH hvarL_lo hvarL_hi hcL_le
  have hR_lb : (if c i ≤ 3 / √(n : ℝ) then (1 : ℝ) / √(n : ℝ) else c i / 2) ≤ R := by
    split_ifs with hu3
    · refine le_min ?_ ?_
      · have h1 : (1 / 2 : ℝ) * (1 / √(n : ℝ)) ≤ √(255 / (256 * (n : ℝ))) := by
          calc (1 / 2 : ℝ) * (1 / √(n : ℝ)) = √((1 / 4 : ℝ) / n) := by
                rw [sqrt_div (by norm_num), show √(1 / 4 : ℝ) = 1 / 2 by
                  rw [sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]; norm_num]; ring
            _ ≤ √(255 / (256 * (n : ℝ))) := sqrt_le_sqrt (by
                rw [show 255 / (256 * (n : ℝ)) = (255 / 256) / n by ring]
                exact div_le_div_of_nonneg_right (by norm_num) hn_pos.le)
        have hnn : (0 : ℝ) ≤ (1 : ℝ) / √(n : ℝ) := by positivity
        linarith
      · have h8 : (8 : ℝ) ≤ √(n : ℝ) := by rw [le_sqrt (by norm_num) hn_pos.le]; linarith
        rw [div_le_iff₀ (sqrt_pos.2 hn_pos)]; linarith
    · refine le_min ?_ (by linarith)
      have hB0_nn : 0 ≤ ∑ m ∈ B0, c m.val := sum_nonneg fun _ _ ↦ sqrt_nonneg _
      have hRs : Rstar = (c i + c j) / 2 := ite_eq_right hu3
      have hcj : 0 ≤ c j := sqrt_nonneg _
      dsimp [Rnew]; rw [hRs]; linarith
  rw [hB0_card] at hgreedy
  exact (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left hR_lb (by norm_num)).trans hsmall) (by positivity)).trans hgreedy

end TauCeti

end
