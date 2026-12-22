module

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.MeasureTheory.Integral.Gamma

/-!
# Laplace Asymptotics of the Diagonal Upper Incomplete Gamma Function and Ramanujan's `Q`-Function

This module develops the shifted Laplace integral representations and three-term large-argument
asymptotic expansion (Abramowitz & Stegun 6.5.35; NIST DLMF 8.11.12) of the diagonal upper
incomplete Gamma function `Real.upperIncompleteGamma (x + 1) x`, together with Ramanujan's
`Q`-function `Real.ramanujanQ n = ∑ k ∈ Finset.Icc 1 n, n! / (n ^ k * (n - k)!)`, its exact
incomplete-Gamma representation, and its three-term asymptotic expansion as `n → ∞`.

## Main declarations

* `Real.integrableOn_one_add_rpow_mul_exp_neg_Ioi`,
  `Real.integrableOn_exp_neg_mul_sub_log_Ioi`,
  `Real.exp_mul_rpow_upperIncompleteGamma_add_one`,
  `Real.exp_mul_rpow_upperIncompleteGamma_eq_laplace_integral`,
  `Real.exp_one_mul_upperIncompleteGamma_two_one`:
  shifted Laplace integral identities on `(0, ∞)` and exact evaluation at `x = 1`.
* `Real.exists_abs_exp_mul_rpow_upperIncompleteGamma_sub_le`,
  `Real.isBigO_exp_mul_rpow_upperIncompleteGamma_sub`,
  `Real.isBigO_exp_mul_rpow_upperIncompleteGamma_sub_two_term`,
  `Real.tendsto_exp_mul_rpow_upperIncompleteGamma_div_sqrt`,
  `Real.isEquivalent_upperIncompleteGamma_add_one`,
  `Real.isBigO_nat_exp_mul_upperIncompleteGamma_sub`,
  `Real.isEquivalent_upperIncompleteGamma_nat_succ`:
  quantitative and asymptotic three-term Laplace expansions as `x → ∞` and `n → ∞`.
* `Real.ramanujanQ`, `Real.ramanujanQ_def`, `Real.ramanujanQ_zero`, `Real.ramanujanQ_one`,
  `Real.ramanujanQ_two`, `Real.ramanujanQ_nonneg`, `Real.ramanujanQ_pos`:
  Ramanujan's `Q`-function, special values, and strict positivity for `1 ≤ n`.
* `Real.ramanujanQ_eq_div_pow_upperIncompleteGamma`,
  `Real.ramanujanQ_eq_upperIncompleteGamma`:
  exact connection between `Real.ramanujanQ` and `Real.upperIncompleteGamma (n + 1) n`.
* `Real.isBigO_ramanujanQ_sub`, `Real.isBigO_ramanujanQ_sub_two_term`,
  `Real.tendsto_ramanujanQ_div_sqrt`, `Real.ramanujanQ_const_coeff_unique`,
  `Real.ramanujanQ_inv_sqrt_coeff_unique`:
  three-term and two-term asymptotics, leading limit, and uniqueness of the `-1 / 3` and
  `√(2 * π) / 24` asymptotic coefficients.

## References

* Rudolf Frühwirth, Roman Malina, Winfried Mitaroff, *A new discrete distribution arising from a
  generalised random game and its asymptotic properties*, arXiv:2102.03030 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Asymptotics Filter MeasureTheory Set
open scoped Nat Real Topology

namespace Real

/-! ### Shifted Laplace integral representations on the diagonal -/

private lemma one_add_rpow_mul_exp_neg_eq {x u : ℝ} (hu : 0 < u) :
    (1 + u) ^ x * Real.exp (-(x * u)) = Real.exp (-(x * (u - Real.log (1 + u)))) := by
  have hu1 : 0 < 1 + u := by linarith
  rw [rpow_def_of_pos hu1, ← exp_add]
  congr 1
  ring

/-- For every `0 < x`, `u ↦ (1 + u) ^ x * exp (-(x * u))` is integrable on `(0, ∞)`. -/
theorem integrableOn_one_add_rpow_mul_exp_neg_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ (1 + u) ^ x * Real.exp (-(x * u))) (Set.Ioi (0 : ℝ)) := by
  simpa only [pow_zero, mul_one] using integrableOn_one_add_rpow_mul_pow_exp_neg 0 x hx

/-- For every `0 < x`, `u ↦ exp (-(x * (u - log (1 + u))))` is integrable on `(0, ∞)`. -/
theorem integrableOn_exp_neg_mul_sub_log_Ioi {x : ℝ} (hx : 0 < x) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * (u - Real.log (1 + u))))) (Set.Ioi (0 : ℝ)) :=
  (integrableOn_one_add_rpow_mul_exp_neg_Ioi hx).congr_fun
    (fun _ hu ↦ one_add_rpow_mul_exp_neg_eq hu) measurableSet_Ioi

/-- Shifted Laplace integral identity for the diagonal upper incomplete Gamma function (`0 < x`):
`exp x * x ^ (-x) * upperIncompleteGamma (x + 1) x =`
`x * ∫ u in Set.Ioi 0, (1 + u) ^ x * exp (-(x * u))`. -/
theorem exp_mul_rpow_upperIncompleteGamma_add_one {x : ℝ} (hx : 0 < x) :
    Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x =
      x * ∫ u in Set.Ioi (0 : ℝ), (1 + u) ^ x * Real.exp (-(x * u)) := by
  have hint := integral_Ioi_one_add_rpow_mul_pow_exp_neg 0 x hx
  rw [Finset.sum_range_one] at hint
  simp only [pow_zero, mul_one, Nat.choose_self, Nat.cast_one, Nat.sub_self, one_mul,
    Nat.cast_zero, add_zero, scaledUpperGamma_def] at hint
  rw [hint]
  have hrpow : x * (Real.exp x * (x ^ (-(x + 1)) * Real.upperIncompleteGamma (x + 1) x)) =
      Real.exp x * (x ^ (1 : ℝ) * x ^ (-(x + 1))) * Real.upperIncompleteGamma (x + 1) x := by
    rw [rpow_one]
    ring
  rw [hrpow, ← rpow_add hx, show (1 : ℝ) + -(x + 1) = -x by ring]

/-- Logarithmic-phase Laplace integral identity for the diagonal upper incomplete Gamma function
(`0 < x`):
`exp x * x ^ (-x) * upperIncompleteGamma (x + 1) x =`
`x * ∫ u in Set.Ioi 0, exp (-(x * (u - log (1 + u))))`. -/
theorem exp_mul_rpow_upperIncompleteGamma_eq_laplace_integral {x : ℝ} (hx : 0 < x) :
    Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x =
      x * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(x * (u - Real.log (1 + u)))) := by
  rw [exp_mul_rpow_upperIncompleteGamma_add_one hx]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioi fun _ hu ↦ one_add_rpow_mul_exp_neg_eq hu

/-- Concrete base-case evaluation at `x = 1`:
`exp 1 * 1 ^ (-1) * upperIncompleteGamma 2 1 = 2`. -/
theorem exp_one_mul_upperIncompleteGamma_two_one :
    Real.exp 1 * (1 : ℝ) ^ (-1 : ℝ) * Real.upperIncompleteGamma 2 1 = 2 := by
  have hrec := upperIncompleteGamma_add_one_of_pos_right 1 zero_lt_one
  rw [show (1 : ℝ) + 1 = 2 by norm_num, upperIncompleteGamma_one_left zero_le_one] at hrec
  rw [hrec, one_rpow, mul_one]
  have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  linear_combination 2 * hexp

/-! ### Phase bounds, Taylor enclosures, and Gaussian half-moments -/

private def diagPhase (u : ℝ) : ℝ := u - Real.log (1 + u)

private def diagRem (u : ℝ) : ℝ := u ^ 2 / 2 - u + Real.log (1 + u)

private def diagPoly (x u : ℝ) : ℝ :=
  1 + x * u ^ 3 / 3 - x * u ^ 4 / 4 + x ^ 2 * u ^ 6 / 18

private lemma nonneg_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ} {a : ℝ}
    (hderiv : ∀ u ≥ a, HasDerivAt f (f' u) u) (ha : 0 ≤ f a) (hf' : ∀ u ≥ a, 0 ≤ f' u)
    {u : ℝ} (hu : a ≤ u) : 0 ≤ f u := by
  have hmono : MonotoneOn f (Ici a) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici a)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have hta : a ≤ t := interior_subset ht
    rw [(hderiv t hta).deriv]
    exact hf' t hta
  exact ha.trans (hmono (le_rfl : a ∈ Ici a) hu hu)

private lemma nonneg_of_hasDerivAt_nonneg_Icc {f f' : ℝ → ℝ}
    (hderiv : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivAt f (f' u) u) (h0 : 0 ≤ f 0)
    (hf' : ∀ u ∈ Icc (0 : ℝ) 1, 0 ≤ f' u) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 ≤ f u := by
  have hmono : MonotoneOn f (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht' : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
    rw [(hderiv t ht').deriv]
    exact hf' t ht'
  exact h0.trans (hmono (left_mem_Icc.2 zero_le_one) hu hu.1)

private lemma hasDerivAt_log_one_add {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) ((1 + u)⁻¹) u := by
  have hu1 : (1 + u) ≠ 0 := by linarith
  simpa using ((hasDerivAt_id u).const_add 1).log hu1

private lemma quarter_sq_le_diagPhase {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u ^ 2 / 4 ≤ diagPhase u := by
  suffices 0 ≤ diagPhase u - u ^ 2 / 4 by linarith
  refine nonneg_of_hasDerivAt_nonneg_Icc (f := fun t ↦ diagPhase t - t ^ 2 / 4)
    (f' := fun t ↦ 1 - (1 + t)⁻¹ - t / 2) ?_ ?_ ?_ ⟨hu0, hu1⟩
  · intro t ht
    dsimp [diagPhase]
    have h1 := (hasDerivAt_id t).sub (hasDerivAt_log_one_add ht.1)
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 4) (t / 2) t := by
      convert (hasDerivAt_pow 2 t).div_const 4 using 1
      ring
    exact h1.sub h2
  · simp [diagPhase]
  · intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    have hrew : 1 - (1 + t)⁻¹ - t / 2 = t * (1 - t) / (2 * (1 + t)) := by
      field_simp [ht1.ne']
      ring
    rw [hrew]
    exact div_nonneg (mul_nonneg ht.1 (sub_nonneg.2 ht.2)) (by positivity)

private lemma quarter_mul_le_diagPhase {u : ℝ} (hu : 1 ≤ u) :
    u / 4 ≤ diagPhase u := by
  suffices 0 ≤ diagPhase u - u / 4 by linarith
  refine nonneg_of_hasDerivAt_nonneg_Ici (a := 1) (f := fun t ↦ diagPhase t - t / 4)
    (f' := fun t ↦ 1 - (1 + t)⁻¹ - 1 / 4) ?_ ?_ ?_ hu
  · intro t ht
    dsimp [diagPhase]
    have h1 := (hasDerivAt_id t).sub (hasDerivAt_log_one_add (by linarith))
    have h2 : HasDerivAt (fun s : ℝ ↦ s / 4) (1 / 4) t := by
      simpa using (hasDerivAt_id t).div_const 4
    exact h1.sub h2
  · have h1 := quarter_sq_le_diagPhase zero_le_one le_rfl
    linarith
  · intro t ht
    have hinv : (1 + t)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two (by linarith)
    linarith

private lemma hasDerivAt_diagRem {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt diagRem (u ^ 2 / (1 + u)) u := by
  have hu1 : 0 < 1 + u := by linarith
  have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
    convert (hasDerivAt_pow 2 u).div_const 2 using 1
    ring
  refine ((h1.sub (hasDerivAt_id u)).add (hasDerivAt_log_one_add hu)).congr_deriv ?_
  field_simp [hu1.ne']
  ring

private lemma diagRem_nonneg {u : ℝ} (hu : 0 ≤ u) : 0 ≤ diagRem u :=
  nonneg_of_hasDerivAt_nonneg_Ici (a := 0) (fun _ ht ↦ hasDerivAt_diagRem ht)
    (by simp [diagRem]) (fun t ht ↦ by positivity) hu

private lemma diagRem_le_cube_div_three {u : ℝ} (hu : 0 ≤ u) :
    diagRem u ≤ u ^ 3 / 3 := by
  suffices 0 ≤ u ^ 3 / 3 - diagRem u by linarith
  refine nonneg_of_hasDerivAt_nonneg_Ici (a := 0)
    (f := fun t ↦ t ^ 3 / 3 - diagRem t)
    (f' := fun t ↦ t ^ 2 - t ^ 2 / (1 + t)) ?_ (by simp [diagRem]) ?_ hu
  · intro t ht
    have hc : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
      convert (hasDerivAt_pow 3 t).div_const 3 using 1
      ring
    exact hc.sub (hasDerivAt_diagRem ht)
  · intro t ht
    have ht1 : 0 < 1 + t := by linarith
    have hrew : t ^ 2 - t ^ 2 / (1 + t) = t ^ 3 / (1 + t) := by
      field_simp [ht1.ne']
      ring
    rw [hrew]
    positivity

private lemma diagRem_sub_cubic_quartic_bounds {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ diagRem u - (u ^ 3 / 3 - u ^ 4 / 4) ∧
      diagRem u - (u ^ 3 / 3 - u ^ 4 / 4) ≤ u ^ 5 / 5 := by
  have hr2_deriv : ∀ t ≥ 0,
      HasDerivAt (fun s ↦ diagRem s - (s ^ 3 / 3 - s ^ 4 / 4)) (t ^ 4 / (1 + t)) t :=
    fun t ht ↦ by
      have ht1 : 0 < 1 + t := by linarith
      have hc : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3 - s ^ 4 / 4) (t ^ 2 - t ^ 3) t := by
        have h3 : HasDerivAt (fun s : ℝ ↦ s ^ 3 / 3) (t ^ 2) t := by
          convert (hasDerivAt_pow 3 t).div_const 3 using 1; ring
        have h4 : HasDerivAt (fun s : ℝ ↦ s ^ 4 / 4) (t ^ 3) t := by
          convert (hasDerivAt_pow 4 t).div_const 4 using 1; ring
        exact h3.sub h4
      refine ((hasDerivAt_diagRem ht).sub hc).congr_deriv ?_
      field_simp [ht1.ne']
      ring
  refine ⟨nonneg_of_hasDerivAt_nonneg_Ici hr2_deriv (by simp [diagRem])
    (fun t ht ↦ by positivity) hu, ?_⟩
  suffices 0 ≤ u ^ 5 / 5 - (diagRem u - (u ^ 3 / 3 - u ^ 4 / 4)) by linarith
  refine nonneg_of_hasDerivAt_nonneg_Ici (a := 0)
    (f := fun t ↦ t ^ 5 / 5 - (diagRem t - (t ^ 3 / 3 - t ^ 4 / 4)))
    (f' := fun t ↦ t ^ 4 - t ^ 4 / (1 + t))
    ?_ (by simp [diagRem]) ?_ hu
  · intro t ht
    have h5 : HasDerivAt (fun s : ℝ ↦ s ^ 5 / 5) (t ^ 4) t := by
      convert (hasDerivAt_pow 5 t).div_const 5 using 1; ring
    exact h5.sub (hr2_deriv t ht)
  · intro t ht
    have ht1 : 0 < 1 + t := by linarith
    have hrew : t ^ 4 - t ^ 4 / (1 + t) = t ^ 5 / (1 + t) := by
      field_simp [ht1.ne']
      ring
    rw [hrew]
    positivity

private lemma exp_sub_quadratic_le_cube {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |Real.exp w - (1 + w + w ^ 2 / 2)| ≤ w ^ 3 := by
  have h := Real.exp_bound (x := w) (by rw [abs_of_nonneg hw0]; exact hw1) (n := 3) (by decide)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, abs_of_nonneg hw0] at h
  norm_num [Nat.factorial] at h
  have hsum : (1 : ℝ) + w + w ^ 2 / 2 = 0 + 1 + w + w ^ 2 / 2 := by ring
  rw [hsum]
  have hw3 : 0 ≤ w ^ 3 := by positivity
  linarith

private lemma abs_exp_mul_diagRem_sub_diagPoly_le {x u : ℝ} (hx : 1 ≤ x) (hu0 : 0 ≤ u)
    (huδ : u ≤ x ^ (-2 / 5 : ℝ)) :
    |Real.exp (x * diagRem u) - diagPoly x u| ≤
      x * u ^ 5 + x ^ 2 * u ^ 7 + x ^ 3 * u ^ 9 := by
  have hx_pos : 0 < x := by linarith
  let w : ℝ := x * diagRem u
  let a : ℝ := x * u ^ 3 / 3
  have hw0 : 0 ≤ w := mul_nonneg hx_pos.le (diagRem_nonneg hu0)
  have hwa : w ≤ a := by
    dsimp [w, a]
    have h := mul_le_mul_of_nonneg_left (diagRem_le_cube_div_three hu0) hx_pos.le
    linarith
  have ha_le_one : a ≤ 1 := by
    have hu3 : u ^ 3 ≤ x ^ (-6 / 5 : ℝ) := by
      calc
        u ^ 3 = u ^ (3 : ℝ) := (rpow_natCast u 3).symm
        _ ≤ (x ^ (-2 / 5 : ℝ)) ^ (3 : ℝ) := rpow_le_rpow hu0 huδ (by positivity)
        _ = x ^ (-6 / 5 : ℝ) := by rw [← rpow_mul hx_pos.le]; norm_num
    have hxu3 : x * u ^ 3 ≤ x ^ (-1 / 5 : ℝ) := by
      calc
        x * u ^ 3 ≤ x ^ (1 : ℝ) * x ^ (-6 / 5 : ℝ) := by
          rw [rpow_one]
          exact mul_le_mul_of_nonneg_left hu3 hx_pos.le
        _ = x ^ (-1 / 5 : ℝ) := by rw [← rpow_add hx_pos]; norm_num
    have hx_le1 : x ^ (-1 / 5 : ℝ) ≤ 1 := rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
    dsimp [a]
    linarith
  have hw1 : w ≤ 1 := hwa.trans ha_le_one
  have hp1 : |Real.exp w - (1 + w + w ^ 2 / 2)| ≤ x ^ 3 * u ^ 9 := by
    calc
      |Real.exp w - (1 + w + w ^ 2 / 2)| ≤ w ^ 3 := exp_sub_quadratic_le_cube hw0 hw1
      _ ≤ a ^ 3 := pow_le_pow_left₀ hw0 hwa 3
      _ = x ^ 3 * u ^ 9 / 27 := by dsimp [a]; ring
      _ ≤ x ^ 3 * u ^ 9 := by
        have : 0 ≤ x ^ 3 * u ^ 9 := by positivity
        linarith
  have ⟨hr2_lo, hr2_hi⟩ := diagRem_sub_cubic_quartic_bounds hu0
  have hp2 : |w - (x * u ^ 3 / 3 - x * u ^ 4 / 4)| ≤ x * u ^ 5 := by
    have hrew : w - (x * u ^ 3 / 3 - x * u ^ 4 / 4) =
        x * (diagRem u - (u ^ 3 / 3 - u ^ 4 / 4)) := by dsimp [w]; ring
    rw [hrew, abs_of_nonneg (mul_nonneg hx_pos.le hr2_lo)]
    have hmul := mul_le_mul_of_nonneg_left hr2_hi hx_pos.le
    have : 0 ≤ x * u ^ 5 := by positivity
    linarith
  have hp3 : |w ^ 2 / 2 - x ^ 2 * u ^ 6 / 18| ≤ x ^ 2 * u ^ 7 := by
    have hdiff_abs : |a - w| ≤ x * u ^ 4 / 4 := by
      rw [abs_of_nonneg (sub_nonneg.2 hwa)]
      have hsub : a - w = x * (u ^ 4 / 4 - (diagRem u - (u ^ 3 / 3 - u ^ 4 / 4))) := by
        dsimp [a, w]; ring
      rw [hsub]
      have hle : u ^ 4 / 4 - (diagRem u - (u ^ 3 / 3 - u ^ 4 / 4)) ≤ u ^ 4 / 4 := by linarith
      have hmul := mul_le_mul_of_nonneg_left hle hx_pos.le
      linarith
    have hsum_le : w + a ≤ 2 * a := by linarith
    have hrew : w ^ 2 / 2 - x ^ 2 * u ^ 6 / 18 = -(1 / 2 * (a - w) * (w + a)) := by
      dsimp [a]; ring
    rw [hrew, abs_neg, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      abs_of_nonneg (by positivity : 0 ≤ w + a)]
    calc
      1 / 2 * |a - w| * (w + a)
          ≤ 1 / 2 * (x * u ^ 4 / 4) * (2 * a) := by gcongr
      _ = x ^ 2 * u ^ 7 / 12 := by dsimp [a]; ring
      _ ≤ x ^ 2 * u ^ 7 := by
        have : 0 ≤ x ^ 2 * u ^ 7 := by positivity
        linarith
  have hsplit : Real.exp w - diagPoly x u =
      (Real.exp w - (1 + w + w ^ 2 / 2)) +
        (w - (x * u ^ 3 / 3 - x * u ^ 4 / 4)) +
        (w ^ 2 / 2 - x ^ 2 * u ^ 6 / 18) := by
    dsimp [diagPoly]; ring
  rw [hsplit]
  calc
    |(Real.exp w - (1 + w + w ^ 2 / 2)) +
        (w - (x * u ^ 3 / 3 - x * u ^ 4 / 4)) +
        (w ^ 2 / 2 - x ^ 2 * u ^ 6 / 18)|
        ≤ |Real.exp w - (1 + w + w ^ 2 / 2) + (w - (x * u ^ 3 / 3 - x * u ^ 4 / 4))| +
            |w ^ 2 / 2 - x ^ 2 * u ^ 6 / 18| := abs_add_le _ _
    _ ≤ |Real.exp w - (1 + w + w ^ 2 / 2)| + |w - (x * u ^ 3 / 3 - x * u ^ 4 / 4)| +
          |w ^ 2 / 2 - x ^ 2 * u ^ 6 / 18| := by gcongr; exact abs_add_le _ _
    _ ≤ x * u ^ 5 + x ^ 2 * u ^ 7 + x ^ 3 * u ^ 9 := by linarith

/-! ### Half-line Gaussian moments -/

private lemma integrableOn_pow_mul_exp_neg_half_sq (k : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun u : ℝ ↦ u ^ k * Real.exp (-c * u ^ 2)) (Set.Ioi (0 : ℝ)) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  refine (integrableOn_rpow_mul_exp_neg_mul_sq hc hk).congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  dsimp only
  rw [rpow_natCast]

private lemma integral_pow_mul_exp_neg_half_sq (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-(x / 2) * u ^ 2) =
      (x / 2) ^ (-((k : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2) := by
  have hk : (-1 : ℝ) < (k : ℝ) := by linarith [show (0 : ℝ) ≤ (k : ℝ) from Nat.cast_nonneg k]
  have hcongr : ∫ u in Set.Ioi (0 : ℝ), u ^ k * Real.exp (-(x / 2) * u ^ 2) =
      ∫ u in Set.Ioi (0 : ℝ), u ^ (k : ℝ) * Real.exp (-(x / 2) * u ^ (2 : ℝ)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [rpow_natCast, rpow_two]
  rw [hcongr]
  exact _root_.integral_rpow_mul_exp_neg_mul_rpow two_pos hk (half_pos hx)

private lemma half_x_rpow_neg_half {x : ℝ} (hx : 0 < x) :
    (x / 2) ^ (-1 / 2 : ℝ) = √2 / √x := by
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  rw [div_pow, sq_sqrt two_pos.le, sq_sqrt hx.le, sq, ← rpow_add (half_pos hx),
    show (-1 / 2 : ℝ) + (-1 / 2 : ℝ) = -1 by norm_num, rpow_neg_one]
  field_simp [hx.ne']

private lemma integral_diagPoly_mul_gaussian {x : ℝ} (hx : 0 < x) :
    x * ∫ u in Set.Ioi (0 : ℝ), diagPoly x u * Real.exp (-(x / 2) * u ^ 2) =
      √(Real.pi * x / 2) + 2 / 3 + √(2 * Real.pi) / (24 * √x) := by
  have hc : 0 < x / 2 := half_pos hx
  have hi0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(x / 2) * u ^ 2)) (Ioi 0) :=
    (integrable_exp_neg_mul_sq hc).integrableOn
  have hi3 := (integrableOn_pow_mul_exp_neg_half_sq 3 hc).const_mul (x / 3)
  have hi4 := (integrableOn_pow_mul_exp_neg_half_sq 4 hc).const_mul (x / 4)
  have hi6 := (integrableOn_pow_mul_exp_neg_half_sq 6 hc).const_mul (x ^ 2 / 18)
  have hi03 : IntegrableOn
      (fun u : ℝ ↦ Real.exp (-(x / 2) * u ^ 2) + x / 3 * (u ^ 3 * Real.exp (-(x / 2) * u ^ 2)))
      (Ioi 0) := hi0.add hi3
  have hi034 : IntegrableOn
      (fun u : ℝ ↦
        (Real.exp (-(x / 2) * u ^ 2) + x / 3 * (u ^ 3 * Real.exp (-(x / 2) * u ^ 2))) -
          x / 4 * (u ^ 4 * Real.exp (-(x / 2) * u ^ 2))) (Ioi 0) := hi03.sub hi4
  have hrew : ∫ u in Ioi (0 : ℝ), diagPoly x u * Real.exp (-(x / 2) * u ^ 2) =
      ∫ u in Ioi (0 : ℝ),
        ((Real.exp (-(x / 2) * u ^ 2) + x / 3 * (u ^ 3 * Real.exp (-(x / 2) * u ^ 2))) -
          x / 4 * (u ^ 4 * Real.exp (-(x / 2) * u ^ 2)) +
          x ^ 2 / 18 * (u ^ 6 * Real.exp (-(x / 2) * u ^ 2))) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by dsimp [diagPoly]; ring
  rw [hrew, integral_add hi034 hi6, integral_sub hi03 hi4, integral_add hi0 hi3,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hm0 : x * ∫ u in Ioi (0 : ℝ), Real.exp (-(x / 2) * u ^ 2) = √(Real.pi * x / 2) := by
    rw [integral_gaussian_Ioi (x / 2)]
    refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
    rw [mul_pow, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity)]
    field_simp [hx.ne']
  have hm3 : ∫ u in Ioi (0 : ℝ), u ^ 3 * Real.exp (-(x / 2) * u ^ 2) = 2 / x ^ 2 := by
    rw [integral_pow_mul_exp_neg_half_sq 3 hx]
    norm_num
    field_simp [hx.ne']
  have hG52 : Real.Gamma (5 / 2) = 3 / 4 * √Real.pi := by
    rw [show (5 / 2 : ℝ) = 3 / 2 + 1 by norm_num, Gamma_add_one (by norm_num),
      show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), Gamma_one_half_eq]
    ring
  have hG72 : Real.Gamma (7 / 2) = 15 / 8 * √Real.pi := by
    rw [show (7 / 2 : ℝ) = 5 / 2 + 1 by norm_num, Gamma_add_one (by norm_num), hG52]
    ring
  have hm4 : ∫ u in Ioi (0 : ℝ), u ^ 4 * Real.exp (-(x / 2) * u ^ 2) =
      3 * √(2 * Real.pi) / (2 * x ^ 2 * √x) := by
    rw [integral_pow_mul_exp_neg_half_sq 4 hx]
    push_cast
    have hexp4 : (-((4 : ℝ) + 1) / 2) = (-2 : ℝ) + (-1 / 2 : ℝ) := by norm_num
    have hg4 : (((4 : ℝ) + 1) / 2) = 5 / 2 := by norm_num
    rw [hexp4, hg4, hG52, rpow_add hc, half_x_rpow_neg_half hx, rpow_neg hc.le, rpow_two,
      Real.sqrt_mul zero_le_two]
    field_simp [hx.ne', (Real.sqrt_pos.2 hx).ne']
    ring
  have hm6 : ∫ u in Ioi (0 : ℝ), u ^ 6 * Real.exp (-(x / 2) * u ^ 2) =
      15 * √(2 * Real.pi) / (2 * x ^ 3 * √x) := by
    rw [integral_pow_mul_exp_neg_half_sq 6 hx]
    push_cast
    have hexp6 : (-((6 : ℝ) + 1) / 2) = (-3 : ℝ) + (-1 / 2 : ℝ) := by norm_num
    have hg6 : (((6 : ℝ) + 1) / 2) = 7 / 2 := by norm_num
    rw [hexp6, hg6, hG72, rpow_add hc, half_x_rpow_neg_half hx, rpow_neg hc.le,
      show (3 : ℝ) = (3 : ℕ) by norm_num, rpow_natCast, Real.sqrt_mul zero_le_two]
    field_simp [hx.ne', (Real.sqrt_pos.2 hx).ne']
    ring
  rw [hm3, hm4, hm6]
  have hlin : x * ((∫ u in Ioi (0 : ℝ), Real.exp (-(x / 2) * u ^ 2)) +
      x / 3 * (2 / x ^ 2) - x / 4 * (3 * √(2 * Real.pi) / (2 * x ^ 2 * √x)) +
      x ^ 2 / 18 * (15 * √(2 * Real.pi) / (2 * x ^ 3 * √x))) =
      x * (∫ u in Ioi (0 : ℝ), Real.exp (-(x / 2) * u ^ 2)) +
        (2 / 3 + √(2 * Real.pi) / (24 * √x)) := by
    field_simp [hx.ne', (Real.sqrt_pos.2 hx).ne']
    ring
  rw [hlin, hm0]
  ring

private lemma integral_error_moments_mul_gaussian {x : ℝ} (hx : 0 < x) :
    x * ∫ u in Set.Ioi (0 : ℝ),
        (x * u ^ 5 + x ^ 2 * u ^ 7 + x ^ 3 * u ^ 9) * Real.exp (-(x / 2) * u ^ 2) =
      440 / x := by
  have hc : 0 < x / 2 := half_pos hx
  have hi5 := (integrableOn_pow_mul_exp_neg_half_sq 5 hc).const_mul x
  have hi7 := (integrableOn_pow_mul_exp_neg_half_sq 7 hc).const_mul (x ^ 2)
  have hi9 := (integrableOn_pow_mul_exp_neg_half_sq 9 hc).const_mul (x ^ 3)
  have hi57 : IntegrableOn
      (fun u : ℝ ↦
        x * (u ^ 5 * Real.exp (-(x / 2) * u ^ 2)) +
          x ^ 2 * (u ^ 7 * Real.exp (-(x / 2) * u ^ 2))) (Ioi 0) := hi5.add hi7
  have hrew : ∫ u in Ioi (0 : ℝ),
        (x * u ^ 5 + x ^ 2 * u ^ 7 + x ^ 3 * u ^ 9) * Real.exp (-(x / 2) * u ^ 2) =
      ∫ u in Ioi (0 : ℝ),
        (x * (u ^ 5 * Real.exp (-(x / 2) * u ^ 2)) +
          x ^ 2 * (u ^ 7 * Real.exp (-(x / 2) * u ^ 2)) +
          x ^ 3 * (u ^ 9 * Real.exp (-(x / 2) * u ^ 2))) :=
    setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
  rw [hrew, integral_add hi57 hi9, integral_add hi5 hi7,
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_pow_mul_exp_neg_half_sq 5 hx,
    integral_pow_mul_exp_neg_half_sq 7 hx,
    integral_pow_mul_exp_neg_half_sq 9 hx]
  push_cast
  have hG3 : Real.Gamma (((5 : ℝ) + 1) / 2) = 2 := by
    rw [show (((5 : ℝ) + 1) / 2) = (2 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hG4 : Real.Gamma (((7 : ℝ) + 1) / 2) = 6 := by
    rw [show (((7 : ℝ) + 1) / 2) = (3 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  have hG5 : Real.Gamma (((9 : ℝ) + 1) / 2) = 24 := by
    rw [show (((9 : ℝ) + 1) / 2) = (4 : ℕ) + 1 by norm_num, Gamma_nat_eq_factorial]
    norm_num [Nat.factorial]
  rw [hG3, hG4, hG5,
    show (-((5 : ℝ) + 1) / 2) = -((3 : ℕ) : ℝ) by norm_num,
    show (-((7 : ℝ) + 1) / 2) = -((4 : ℕ) : ℝ) by norm_num,
    show (-((9 : ℝ) + 1) / 2) = -((5 : ℕ) : ℝ) by norm_num,
    rpow_neg hc.le, rpow_neg hc.le, rpow_neg hc.le,
    rpow_natCast, rpow_natCast, rpow_natCast]
  field_simp [hx.ne']
  ring

/-! ### Tail bounds and three-term Laplace asymptotic expansion -/

private def gaussianTailMoment : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), (1 + u ^ 3 + u ^ 4 + u ^ 6) * Real.exp (-(1 / 4) * u ^ 2)

private lemma cube_mul_exp_neg_fifth_root_le {x : ℝ} (hx : 0 < x) :
    x ^ 3 * Real.exp (-(x ^ (1 / 5 : ℝ) / 4)) ≤
      ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ)) / x := by
  let y : ℝ := x ^ (1 / 5 : ℝ) / 4
  have hy_pos : 0 < y := by positivity
  have hx_eq : x = (4 * y) ^ 5 := by
    dsimp [y]
    have hmul : 4 * (x ^ (1 / 5 : ℝ) / 4) = x ^ (1 / 5 : ℝ) := by ring
    rw [hmul, ← rpow_natCast (x ^ (1 / 5 : ℝ)) 5, ← rpow_mul hx.le]
    norm_num
  have hpow_exp : y ^ 20 * Real.exp (-y) ≤ (Nat.factorial 20 : ℝ) := by
    have hle := Real.pow_div_factorial_le_exp y hy_pos.le 20
    have hfac : (0 : ℝ) < (Nat.factorial 20 : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos 20)
    rw [div_le_iff₀ hfac] at hle
    calc
      y ^ 20 * Real.exp (-y) = y ^ 20 / Real.exp y := by rw [exp_neg, div_eq_mul_inv]
      _ ≤ (Nat.factorial 20 : ℝ) := (div_le_iff₀ (exp_pos y)).2 (by linarith)
  rw [le_div_iff₀ hx]
  calc
    x ^ 3 * Real.exp (-(x ^ (1 / 5 : ℝ) / 4)) * x
        = x ^ 4 * Real.exp (-y) := by dsimp [y]; ring
    _ = (4 : ℝ) ^ 20 * (y ^ 20 * Real.exp (-y)) := by rw [hx_eq]; ring
    _ ≤ (4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ) :=
      mul_le_mul_of_nonneg_left hpow_exp (by positivity)

private lemma laplace_tail_le {x : ℝ} (hx : 1 ≤ x) :
    |x * ∫ u in Set.Ioi (x ^ (-2 / 5 : ℝ)), Real.exp (-(x * diagPhase u))| ≤
      ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ) + 16) / x := by
  have hx_pos : 0 < x := by linarith
  let δ : ℝ := x ^ (-2 / 5 : ℝ)
  have hδ_pos : 0 < δ := rpow_pos_of_pos hx_pos _
  have hδ_le1 : δ ≤ 1 := rpow_le_one_of_one_le_of_nonpos hx (by norm_num)
  have hint_all : IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * diagPhase u))) (Ioi 0) :=
    integrableOn_exp_neg_mul_sub_log_Ioi hx_pos
  have hint_δ : IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * diagPhase u))) (Ioi δ) :=
    hint_all.mono_set (Ioi_subset_Ioi hδ_pos.le)
  have hnonneg : 0 ≤ x * ∫ u in Ioi δ, Real.exp (-(x * diagPhase u)) :=
    mul_nonneg hx_pos.le (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ exp_nonneg _)
  rw [abs_of_nonneg hnonneg, ← Ioc_union_Ioi_eq_Ioi hδ_le1,
    setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_δ.mono_set Ioc_subset_Ioi_self) (hint_δ.mono_set (Ioi_subset_Ioi hδ_le1)),
    mul_add]
  -- Bound on `Ioc δ 1`
  have hmid : x * ∫ u in Ioc δ 1, Real.exp (-(x * diagPhase u)) ≤
      ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ)) / x := by
    have hconst : ∫ u in Ioc δ 1, Real.exp (-(x * diagPhase u)) ≤
        ∫ _ in Ioc δ 1, Real.exp (-(x ^ (1 / 5 : ℝ) / 4)) := by
      refine setIntegral_mono_on (hint_δ.mono_set Ioc_subset_Ioi_self)
        (integrableOn_const (by simp)) measurableSet_Ioc fun u hu ↦ ?_
      refine exp_le_exp.2 (neg_le_neg ?_)
      have hφ : u ^ 2 / 4 ≤ diagPhase u := quarter_sq_le_diagPhase (hδ_pos.le.trans hu.1.le) hu.2
      have hδ2 : δ ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith [hu.1]) hu.1.le
      have hxδ2 : x * δ ^ 2 = x ^ (1 / 5 : ℝ) := by
        dsimp [δ]
        rw [← rpow_natCast (x ^ (-2 / 5 : ℝ)) 2, ← rpow_mul hx_pos.le]
        nth_rw 1 [← rpow_one x]
        rw [← rpow_add hx_pos]
        norm_num
      calc
        x ^ (1 / 5 : ℝ) / 4 = x * (δ ^ 2 / 4) := by rw [← hxδ2]; ring
        _ ≤ x * (u ^ 2 / 4) := mul_le_mul_of_nonneg_left (by linarith) hx_pos.le
        _ ≤ x * diagPhase u := mul_le_mul_of_nonneg_left hφ hx_pos.le
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hδ_le1] at hconst
    have h1 : 1 - δ ≤ 1 := by linarith
    have hexp_le : x * ∫ u in Ioc δ 1, Real.exp (-(x * diagPhase u)) ≤
        x ^ 3 * Real.exp (-(x ^ (1 / 5 : ℝ) / 4)) := by
      have hx_le_x3 : x ≤ x ^ 3 := by
        calc
          x = x ^ 1 := (pow_one x).symm
          _ ≤ x ^ 3 := pow_le_pow_right₀ hx (by decide)
      calc
        x * ∫ u in Ioc δ 1, Real.exp (-(x * diagPhase u))
            ≤ x * ((1 - δ) * Real.exp (-(x ^ (1 / 5 : ℝ) / 4))) :=
              mul_le_mul_of_nonneg_left hconst hx_pos.le
        _ ≤ x * (1 * Real.exp (-(x ^ (1 / 5 : ℝ) / 4))) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h1 (exp_nonneg _)) hx_pos.le
        _ ≤ x ^ 3 * Real.exp (-(x ^ (1 / 5 : ℝ) / 4)) := by
              rw [one_mul]
              exact mul_le_mul_of_nonneg_right hx_le_x3 (exp_nonneg _)
    exact hexp_le.trans (cube_mul_exp_neg_fifth_root_le hx_pos)
  -- Bound on `Ioi 1`
  have hfar : x * ∫ u in Ioi 1, Real.exp (-(x * diagPhase u)) ≤ 16 / x := by
    have hint_lin : IntegrableOn (fun u : ℝ ↦ Real.exp (-((x / 4) * u))) (Ioi 1) := by
      simpa using integrableOn_rpow_mul_exp_neg_mul_Ioi (s := 1) (c := x / 4) (by positivity)
        zero_lt_one
    have hle_lin : ∫ u in Ioi 1, Real.exp (-(x * diagPhase u)) ≤
        ∫ u in Ioi 1, Real.exp (-((x / 4) * u)) := by
      refine setIntegral_mono_on (hint_δ.mono_set (Ioi_subset_Ioi hδ_le1)) hint_lin
        measurableSet_Ioi fun u (hu : 1 < u) ↦ ?_
      refine exp_le_exp.2 (neg_le_neg ?_)
      have hφ := quarter_mul_le_diagPhase hu.le
      calc
        (x / 4) * u = x * (u / 4) := by ring
        _ ≤ x * diagPhase u := mul_le_mul_of_nonneg_left hφ hx_pos.le
    have heval : ∫ u in Ioi 1, Real.exp (-((x / 4) * u)) = 4 / x * Real.exp (-(x / 4)) := by
      have h := integral_Ioi_one_rpow_mul_exp_neg_mul 1 (c := x / 4) (by positivity)
      simp only [sub_self, rpow_zero, one_mul, scaledUpperGamma_def, rpow_neg_one,
        upperIncompleteGamma_one_left (by positivity : 0 ≤ x / 4)] at h
      rw [h]
      field_simp [hx_pos.ne']
    have hexp_inv : Real.exp (-(x / 4)) ≤ 4 / x := by
      rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity), inv_div]
      linarith [add_one_le_exp (x / 4)]
    calc
      x * ∫ u in Ioi 1, Real.exp (-(x * diagPhase u))
          ≤ x * (4 / x * Real.exp (-(x / 4))) := by
            rw [← heval]; exact mul_le_mul_of_nonneg_left hle_lin hx_pos.le
      _ = 4 * Real.exp (-(x / 4)) := by field_simp [hx_pos.ne']
      _ ≤ 4 * (4 / x) := mul_le_mul_of_nonneg_left hexp_inv (by norm_num)
      _ = 16 / x := by ring
  linarith [show ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ)) / x + 16 / x =
    ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ) + 16) / x by ring]

private lemma gaussian_poly_tail_le {x : ℝ} (hx : 1 ≤ x) :
    |x * ∫ u in Set.Ioi (x ^ (-2 / 5 : ℝ)), diagPoly x u * Real.exp (-(x / 2) * u ^ 2)| ≤
      (gaussianTailMoment * ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ))) / x := by
  have hx_pos : 0 < x := by linarith
  let δ : ℝ := x ^ (-2 / 5 : ℝ)
  have hδ_pos : 0 < δ := rpow_pos_of_pos hx_pos _
  have hc4 : (0 : ℝ) < 1 / 4 := by norm_num
  have hintM : IntegrableOn
      (fun u : ℝ ↦ (1 + u ^ 3 + u ^ 4 + u ^ 6) * Real.exp (-(1 / 4) * u ^ 2)) (Ioi 0) := by
    have h0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(1 / 4) * u ^ 2)) (Ioi 0) :=
      (integrable_exp_neg_mul_sq hc4).integrableOn
    have h3 := integrableOn_pow_mul_exp_neg_half_sq 3 hc4
    have h4 := integrableOn_pow_mul_exp_neg_half_sq 4 hc4
    have h6 := integrableOn_pow_mul_exp_neg_half_sq 6 hc4
    exact IntegrableOn.congr_fun (((h0.add h3).add h4).add h6)
      (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi
  have hM_nonneg : 0 ≤ gaussianTailMoment :=
    setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity
  have hdom : ∀ u ∈ Ioi δ,
      ‖diagPoly x u * Real.exp (-(x / 2) * u ^ 2)‖ ≤
        x ^ 2 * Real.exp (-(x ^ (1 / 5 : ℝ) / 4)) *
          ((1 + u ^ 3 + u ^ 4 + u ^ 6) * Real.exp (-(1 / 4) * u ^ 2)) := by
    intro u (hu : δ < u)
    have hu_pos : 0 < u := hδ_pos.trans hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exp_nonneg _)]
    have hpoly : |diagPoly x u| ≤ x ^ 2 * (1 + u ^ 3 + u ^ 4 + u ^ 6) := by
      dsimp [diagPoly]
      have h1 : |1 + x * u ^ 3 / 3 - x * u ^ 4 / 4 + x ^ 2 * u ^ 6 / 18| ≤
          1 + x * u ^ 3 / 3 + x * u ^ 4 / 4 + x ^ 2 * u ^ 6 / 18 := by
        calc
          |1 + x * u ^ 3 / 3 - x * u ^ 4 / 4 + x ^ 2 * u ^ 6 / 18|
              ≤ |1 + x * u ^ 3 / 3 - x * u ^ 4 / 4| + |x ^ 2 * u ^ 6 / 18| := abs_add_le _ _
          _ ≤ |1 + x * u ^ 3 / 3| + |x * u ^ 4 / 4| + |x ^ 2 * u ^ 6 / 18| := by
                gcongr; exact abs_sub _ _
          _ = 1 + x * u ^ 3 / 3 + x * u ^ 4 / 4 + x ^ 2 * u ^ 6 / 18 := by
                rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity),
                  abs_of_nonneg (by positivity)]
      have hx2 : x ≤ x ^ 2 := by nlinarith
      have h2 : 1 ≤ x ^ 2 := by nlinarith
      have h3 : x * u ^ 3 / 3 ≤ x ^ 2 * u ^ 3 := by
        calc
          x * u ^ 3 / 3 ≤ x * u ^ 3 := by linarith [mul_nonneg hx_pos.le (pow_nonneg hu_pos.le 3)]
          _ ≤ x ^ 2 * u ^ 3 := mul_le_mul_of_nonneg_right hx2 (pow_nonneg hu_pos.le 3)
      have h4 : x * u ^ 4 / 4 ≤ x ^ 2 * u ^ 4 := by
        calc
          x * u ^ 4 / 4 ≤ x * u ^ 4 := by linarith [mul_nonneg hx_pos.le (pow_nonneg hu_pos.le 4)]
          _ ≤ x ^ 2 * u ^ 4 := mul_le_mul_of_nonneg_right hx2 (pow_nonneg hu_pos.le 4)
      have h6 : x ^ 2 * u ^ 6 / 18 ≤ x ^ 2 * u ^ 6 := by
        linarith [mul_nonneg (sq_nonneg x) (pow_nonneg hu_pos.le 6)]
      linarith
    have hexp_split : Real.exp (-(x / 2) * u ^ 2) ≤
        Real.exp (-(x ^ (1 / 5 : ℝ) / 4)) * Real.exp (-(1 / 4) * u ^ 2) := by
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have hδ2 : δ ^ 2 ≤ u ^ 2 := sq_le_sq' (by linarith) hu.le
      have hxδ2 : x * δ ^ 2 = x ^ (1 / 5 : ℝ) := by
        dsimp [δ]
        rw [← rpow_natCast (x ^ (-2 / 5 : ℝ)) 2, ← rpow_mul hx_pos.le]
        nth_rw 1 [← rpow_one x]
        rw [← rpow_add hx_pos]
        norm_num
      have hpart1 : x ^ (1 / 5 : ℝ) / 4 ≤ (x / 4) * u ^ 2 := by
        calc
          x ^ (1 / 5 : ℝ) / 4 = (x / 4) * δ ^ 2 := by rw [← hxδ2]; ring
          _ ≤ (x / 4) * u ^ 2 := mul_le_mul_of_nonneg_left hδ2 (by positivity)
      have hpart2 : (1 / 4) * u ^ 2 ≤ (x / 4) * u ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg u)
      linarith
    calc
      |diagPoly x u| * Real.exp (-(x / 2) * u ^ 2)
          ≤ (x ^ 2 * (1 + u ^ 3 + u ^ 4 + u ^ 6)) *
              (Real.exp (-(x ^ (1 / 5 : ℝ) / 4)) * Real.exp (-(1 / 4) * u ^ 2)) :=
            mul_le_mul hpoly hexp_split (exp_nonneg _) (by positivity)
      _ = x ^ 2 * Real.exp (-(x ^ (1 / 5 : ℝ) / 4)) *
            ((1 + u ^ 3 + u ^ 4 + u ^ 6) * Real.exp (-(1 / 4) * u ^ 2)) := by ring
  have hint_rhs : IntegrableOn
      (fun u : ℝ ↦ x ^ 2 * Real.exp (-(x ^ (1 / 5 : ℝ) / 4)) *
        ((1 + u ^ 3 + u ^ 4 + u ^ 6) * Real.exp (-(1 / 4) * u ^ 2))) (Ioi δ) :=
    (hintM.mono_set (Ioi_subset_Ioi hδ_pos.le)).const_mul _
  have hnorm_int : ‖∫ u in Ioi δ, diagPoly x u * Real.exp (-(x / 2) * u ^ 2)‖ ≤
      ∫ u in Ioi δ, x ^ 2 * Real.exp (-(x ^ (1 / 5 : ℝ) / 4)) *
        ((1 + u ^ 3 + u ^ 4 + u ^ 6) * Real.exp (-(1 / 4) * u ^ 2)) :=
    norm_integral_le_of_norm_le hint_rhs
      (ae_restrict_of_forall_mem measurableSet_Ioi hdom)
  rw [integral_const_mul] at hnorm_int
  have hsub_M : ∫ u in Ioi δ, (1 + u ^ 3 + u ^ 4 + u ^ 6) * Real.exp (-(1 / 4) * u ^ 2) ≤
      gaussianTailMoment :=
    setIntegral_mono_set hintM
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity)
      (Eventually.of_forall (Ioi_subset_Ioi hδ_pos.le))
  rw [abs_mul, abs_of_pos hx_pos, ← Real.norm_eq_abs]
  calc
    x * ‖∫ u in Ioi δ, diagPoly x u * Real.exp (-(x / 2) * u ^ 2)‖
        ≤ x * (x ^ 2 * Real.exp (-(x ^ (1 / 5 : ℝ) / 4)) * gaussianTailMoment) := by
          refine mul_le_mul_of_nonneg_left (hnorm_int.trans ?_) hx_pos.le
          exact mul_le_mul_of_nonneg_left hsub_M (by positivity)
    _ = gaussianTailMoment * (x ^ 3 * Real.exp (-(x ^ (1 / 5 : ℝ) / 4))) := by ring
    _ ≤ gaussianTailMoment * (((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ)) / x) :=
          mul_le_mul_of_nonneg_left (cube_mul_exp_neg_fifth_root_le hx_pos) hM_nonneg
    _ = (gaussianTailMoment * ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ))) / x := by ring

/-- Quantitative three-term Laplace asymptotic bound on `[1, ∞)`: there exists `C > 0` such that
for all `x ≥ 1`,
`|exp x * x ^ (-x) * upperIncompleteGamma (x + 1) x -`
`(√(π * x / 2) + 2 / 3 + √(2 * π) / (24 * √x))| ≤ C / x`. -/
theorem exists_abs_exp_mul_rpow_upperIncompleteGamma_sub_le :
    ∃ C > 0, ∀ x : ℝ, 1 ≤ x →
      |Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x -
          (√(Real.pi * x / 2) + 2 / 3 + √(2 * Real.pi) / (24 * √x))| ≤ C / x := by
  have hM_nonneg : 0 ≤ gaussianTailMoment :=
    setIntegral_nonneg measurableSet_Ioi fun _ (hu : 0 < _) ↦ by positivity
  have hfac20 : (0 : ℝ) < (Nat.factorial 20 : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos 20)
  let C : ℝ := 440 + ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ) + 16) +
    gaussianTailMoment * ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ))
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  let δ : ℝ := x ^ (-2 / 5 : ℝ)
  have hδ_pos : 0 < δ := rpow_pos_of_pos hx_pos _
  rw [exp_mul_rpow_upperIncompleteGamma_eq_laplace_integral hx_pos,
    ← integral_diagPoly_mul_gaussian hx_pos]
  have hint_lap : IntegrableOn (fun u : ℝ ↦ Real.exp (-(x * diagPhase u))) (Ioi 0) :=
    integrableOn_exp_neg_mul_sub_log_Ioi hx_pos
  have hc : 0 < x / 2 := half_pos hx_pos
  have hint_poly :
      IntegrableOn (fun u : ℝ ↦ diagPoly x u * Real.exp (-(x / 2) * u ^ 2)) (Ioi 0) := by
    have hi0 : IntegrableOn (fun u : ℝ ↦ Real.exp (-(x / 2) * u ^ 2)) (Ioi 0) :=
      (integrable_exp_neg_mul_sq hc).integrableOn
    have hi3 := (integrableOn_pow_mul_exp_neg_half_sq 3 hc).const_mul (x / 3)
    have hi4 := (integrableOn_pow_mul_exp_neg_half_sq 4 hc).const_mul (x / 4)
    have hi6 := (integrableOn_pow_mul_exp_neg_half_sq 6 hc).const_mul (x ^ 2 / 18)
    exact IntegrableOn.congr_fun (((hi0.add hi3).sub hi4).add hi6)
      (fun _ _ ↦ by dsimp [diagPoly]; ring) measurableSet_Ioi
  have hsplit_lap : ∫ u in Ioi (0 : ℝ), Real.exp (-(x * diagPhase u)) =
      (∫ u in Ioc 0 δ, Real.exp (-(x * diagPhase u))) +
        ∫ u in Ioi δ, Real.exp (-(x * diagPhase u)) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_lap.mono_set Ioc_subset_Ioi_self) (hint_lap.mono_set (Ioi_subset_Ioi hδ_pos.le)),
      Ioc_union_Ioi_eq_Ioi hδ_pos.le]
  have hsplit_poly : ∫ u in Ioi (0 : ℝ), diagPoly x u * Real.exp (-(x / 2) * u ^ 2) =
      (∫ u in Ioc 0 δ, diagPoly x u * Real.exp (-(x / 2) * u ^ 2)) +
        ∫ u in Ioi δ, diagPoly x u * Real.exp (-(x / 2) * u ^ 2) := by
    rw [← setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_poly.mono_set Ioc_subset_Ioi_self) (hint_poly.mono_set (Ioi_subset_Ioi hδ_pos.le)),
      Ioc_union_Ioi_eq_Ioi hδ_pos.le]
  have hnear_sub : (∫ u in Ioc 0 δ, Real.exp (-(x * diagPhase u))) -
        (∫ u in Ioc 0 δ, diagPoly x u * Real.exp (-(x / 2) * u ^ 2)) =
      ∫ u in Ioc 0 δ, (Real.exp (x * diagRem u) - diagPoly x u) * Real.exp (-(x / 2) * u ^ 2) := by
    rw [← integral_sub (hint_lap.mono_set Ioc_subset_Ioi_self)
      (hint_poly.mono_set Ioc_subset_Ioi_self)]
    refine setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ ?_
    have hexp_eq : Real.exp (-(x * diagPhase u)) =
        Real.exp (x * diagRem u) * Real.exp (-(x / 2) * u ^ 2) := by
      rw [← exp_add]
      congr 1
      dsimp [diagPhase, diagRem]
      ring
    rw [hexp_eq]
    ring
  have hint_err : IntegrableOn
      (fun u : ℝ ↦ (x * u ^ 5 + x ^ 2 * u ^ 7 + x ^ 3 * u ^ 9) * Real.exp (-(x / 2) * u ^ 2))
      (Ioi 0) := by
    have hi5 := (integrableOn_pow_mul_exp_neg_half_sq 5 hc).const_mul x
    have hi7 := (integrableOn_pow_mul_exp_neg_half_sq 7 hc).const_mul (x ^ 2)
    have hi9 := (integrableOn_pow_mul_exp_neg_half_sq 9 hc).const_mul (x ^ 3)
    exact IntegrableOn.congr_fun ((hi5.add hi7).add hi9)
      (fun _ _ ↦ by dsimp; ring) measurableSet_Ioi
  have hnear_bound : |x * ∫ u in Ioc 0 δ,
        (Real.exp (x * diagRem u) - diagPoly x u) * Real.exp (-(x / 2) * u ^ 2)| ≤ 440 / x := by
    have hnorm := norm_integral_le_of_norm_le (hint_err.mono_set Ioc_subset_Ioi_self)
      (f := fun u ↦ (Real.exp (x * diagRem u) - diagPoly x u) * Real.exp (-(x / 2) * u ^ 2))
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (exp_nonneg _)]
        exact mul_le_mul_of_nonneg_right
          (abs_exp_mul_diagRem_sub_diagPoly_le hx hu.1.le hu.2) (exp_nonneg _))
    have hsub : Ioc (0 : ℝ) δ ⊆ Ioi (0 : ℝ) := Ioc_subset_Ioi_self
    have hmono := setIntegral_mono_set hint_err
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity)
      (Eventually.of_forall hsub)
    rw [abs_mul, abs_of_pos hx_pos, ← Real.norm_eq_abs]
    calc
      x * ‖∫ u in Ioc 0 δ,
          (Real.exp (x * diagRem u) - diagPoly x u) * Real.exp (-(x / 2) * u ^ 2)‖
          ≤ x * ∫ u in Ioi 0,
              (x * u ^ 5 + x ^ 2 * u ^ 7 + x ^ 3 * u ^ 9) * Real.exp (-(x / 2) * u ^ 2) :=
            mul_le_mul_of_nonneg_left (hnorm.trans hmono) hx_pos.le
      _ = 440 / x := integral_error_moments_mul_gaussian hx_pos
  have hdecomp :
      x * (∫ u in Ioi (0 : ℝ), Real.exp (-(x * diagPhase u))) -
          x * (∫ u in Ioi (0 : ℝ), diagPoly x u * Real.exp (-(x / 2) * u ^ 2)) =
        (x * ∫ u in Ioc 0 δ,
            (Real.exp (x * diagRem u) - diagPoly x u) * Real.exp (-(x / 2) * u ^ 2)) +
          (x * ∫ u in Ioi δ, Real.exp (-(x * diagPhase u))) -
          (x * ∫ u in Ioi δ, diagPoly x u * Real.exp (-(x / 2) * u ^ 2)) := by
    rw [hsplit_lap, hsplit_poly, ← hnear_sub]
    ring
  change |x * (∫ u in Ioi (0 : ℝ), Real.exp (-(x * diagPhase u))) -
      x * (∫ u in Ioi (0 : ℝ), diagPoly x u * Real.exp (-(x / 2) * u ^ 2))| ≤ C / x
  rw [hdecomp]
  have htail1 : |x * ∫ u in Ioi δ, Real.exp (-(x * diagPhase u))| ≤
      ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ) + 16) / x := laplace_tail_le hx
  have htail2 : |x * ∫ u in Ioi δ, diagPoly x u * Real.exp (-(x / 2) * u ^ 2)| ≤
      (gaussianTailMoment * ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ))) / x :=
    gaussian_poly_tail_le hx
  have htri :
      |(x * ∫ u in Ioc 0 δ,
            (Real.exp (x * diagRem u) - diagPoly x u) * Real.exp (-(x / 2) * u ^ 2)) +
          (x * ∫ u in Ioi δ, Real.exp (-(x * diagPhase u))) -
          (x * ∫ u in Ioi δ, diagPoly x u * Real.exp (-(x / 2) * u ^ 2))| ≤
        |x * ∫ u in Ioc 0 δ,
            (Real.exp (x * diagRem u) - diagPoly x u) * Real.exp (-(x / 2) * u ^ 2)| +
          |x * ∫ u in Ioi δ, Real.exp (-(x * diagPhase u))| +
          |x * ∫ u in Ioi δ, diagPoly x u * Real.exp (-(x / 2) * u ^ 2)| := by
    refine (abs_sub _ _).trans ?_
    gcongr
    exact abs_add_le _ _
  have hC_eq : 440 / x + ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ) + 16) / x +
      (gaussianTailMoment * ((4 : ℝ) ^ 20 * (Nat.factorial 20 : ℝ))) / x = C / x := by
    dsimp [C]; ring
  linarith

/-- Three-term Laplace asymptotic expansion of the diagonal upper incomplete Gamma function
(Abramowitz & Stegun 6.5.35; NIST DLMF 8.11.12):
`exp x * x ^ (-x) * upperIncompleteGamma (x + 1) x -`
`(√(π * x / 2) + 2 / 3 + √(2 * π) / (24 * √x)) = O(1 / x)` as `x → ∞`. -/
theorem isBigO_exp_mul_rpow_upperIncompleteGamma_sub :
    (fun x : ℝ ↦
      Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x -
        (√(Real.pi * x / 2) + 2 / 3 + √(2 * Real.pi) / (24 * √x))) =O[Filter.atTop]
      (fun x : ℝ ↦ 1 / x) := by
  obtain ⟨C, _, hC⟩ := exists_abs_exp_mul_rpow_upperIncompleteGamma_sub_le
  refine IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 / x),
    ← div_eq_mul_one_div]
  exact hC x hx

/-- Two-term Laplace asymptotic expansion of the diagonal upper incomplete Gamma function:
`exp x * x ^ (-x) * upperIncompleteGamma (x + 1) x - (√(π * x / 2) + 2 / 3) = O(1 / √x)`
as `x → ∞`. -/
theorem isBigO_exp_mul_rpow_upperIncompleteGamma_sub_two_term :
    (fun x : ℝ ↦
      Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x -
        (√(Real.pi * x / 2) + 2 / 3)) =O[Filter.atTop]
      (fun x : ℝ ↦ 1 / √x) := by
  have h1 : (fun x : ℝ ↦ 1 / x) =O[Filter.atTop] (fun x : ℝ ↦ 1 / √x) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith)) ?_
    calc
      √x ≤ √x * √x := le_mul_of_one_le_left (Real.sqrt_nonneg x) ((Real.one_le_sqrt).2 hx)
      _ = x := Real.mul_self_sqrt (by linarith)
  have h2 : (fun x : ℝ ↦ √(2 * Real.pi) / (24 * √x)) =O[Filter.atTop] (fun x : ℝ ↦ 1 / √x) := by
    refine IsBigO.of_bound (√(2 * Real.pi) / 24) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  refine ((isBigO_exp_mul_rpow_upperIncompleteGamma_sub.trans h1).add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards with x
  ring

/-- Leading limit `exp x * x ^ (-x) * upperIncompleteGamma (x + 1) x / √x → √(π / 2)` as
`x → ∞`. -/
theorem tendsto_exp_mul_rpow_upperIncompleteGamma_div_sqrt :
    Filter.Tendsto
      (fun x : ℝ ↦ Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x / √x)
      Filter.atTop (nhds √(Real.pi / 2)) := by
  obtain ⟨C, _, hC⟩ := exists_abs_exp_mul_rpow_upperIncompleteGamma_sub_le
  have hzero : Tendsto (fun x : ℝ ↦ (2 / 3) / √x + √(2 * Real.pi) / (24 * x) + C / (x * √x))
      atTop (𝓝 0) := by
    have hsqrt : Tendsto Real.sqrt atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr fun x ↦ (sqrt_eq_rpow x).symm
    have ht1 : Tendsto (fun x : ℝ ↦ (2 / 3) / √x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hsqrt
    have ht2 : Tendsto (fun x : ℝ ↦ √(2 * Real.pi) / (24 * x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
    have ht3 : Tendsto (fun x : ℝ ↦ C / (x * √x)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_id.atTop_mul_atTop₀ hsqrt)
    simpa using (ht1.add ht2).add ht3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  have hsx_pos : 0 < √x := Real.sqrt_pos.2 hx_pos
  have hlead : √(Real.pi * x / 2) / √x = √(Real.pi / 2) := by
    rw [show Real.pi * x / 2 = (Real.pi / 2) * x by ring,
      Real.sqrt_mul (by positivity), mul_div_cancel_right₀ _ hsx_pos.ne']
  have hthird : √(2 * Real.pi) / (24 * √x) / √x = √(2 * Real.pi) / (24 * x) := by
    rw [div_div, mul_assoc, Real.mul_self_sqrt hx_pos.le]
  have hrew : Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x / √x - √(Real.pi / 2) =
      (Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x -
          (√(Real.pi * x / 2) + 2 / 3 + √(2 * Real.pi) / (24 * √x))) / √x +
        (2 / 3) / √x + √(2 * Real.pi) / (24 * x) := by
    rw [← hlead, ← hthird]
    ring
  rw [Real.norm_eq_abs, hrew]
  have h1 : |(Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x -
      (√(Real.pi * x / 2) + 2 / 3 + √(2 * Real.pi) / (24 * √x))) / √x| ≤ C / (x * √x) := by
    rw [abs_div, abs_of_pos hsx_pos, div_le_div_iff₀ hsx_pos (by positivity)]
    have hCx : |Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x -
        (√(Real.pi * x / 2) + 2 / 3 + √(2 * Real.pi) / (24 * √x))| * x ≤ C :=
      (le_div_iff₀ hx_pos).1 (hC x hx)
    nlinarith
  calc
    |(Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x -
          (√(Real.pi * x / 2) + 2 / 3 + √(2 * Real.pi) / (24 * √x))) / √x +
        (2 / 3) / √x + √(2 * Real.pi) / (24 * x)|
        ≤ |(Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x -
              (√(Real.pi * x / 2) + 2 / 3 + √(2 * Real.pi) / (24 * √x))) / √x +
            (2 / 3) / √x| + |√(2 * Real.pi) / (24 * x)| := abs_add_le _ _
    _ ≤ |(Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x -
            (√(Real.pi * x / 2) + 2 / 3 + √(2 * Real.pi) / (24 * √x))) / √x| +
          |(2 / 3) / √x| + |√(2 * Real.pi) / (24 * x)| := by gcongr; exact abs_add_le _ _
    _ = |(Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x -
            (√(Real.pi * x / 2) + 2 / 3 + √(2 * Real.pi) / (24 * √x))) / √x| +
          (2 / 3) / √x + √(2 * Real.pi) / (24 * x) := by
        have hb1 : |(2 / 3 : ℝ) / √x| = (2 / 3) / √x := abs_of_nonneg (by positivity)
        have hb2 : |√(2 * Real.pi) / (24 * x)| = √(2 * Real.pi) / (24 * x) :=
          abs_of_nonneg (by positivity)
        rw [hb1, hb2]
    _ ≤ (2 / 3) / √x + √(2 * Real.pi) / (24 * x) + C / (x * √x) := by linarith

/-- Leading asymptotic equivalence for real `x → ∞`:
`upperIncompleteGamma (x + 1) x ~[atTop] exp (-x) * x ^ x * √(π * x / 2)`. -/
theorem isEquivalent_upperIncompleteGamma_add_one :
    (fun x : ℝ ↦ Real.upperIncompleteGamma (x + 1) x) ~[Filter.atTop]
      (fun x : ℝ ↦ Real.exp (-x) * x ^ x * √(Real.pi * x / 2)) := by
  have hscaled :
      (fun x : ℝ ↦ Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x) ~[Filter.atTop]
        (fun x : ℝ ↦ √(Real.pi * x / 2)) := by
    rw [isEquivalent_iff_tendsto_one]
    · have hdiv := tendsto_exp_mul_rpow_upperIncompleteGamma_div_sqrt.div_const √(Real.pi / 2)
      rw [div_self (by positivity : √(Real.pi / 2) ≠ 0)] at hdiv
      refine hdiv.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      dsimp only [Pi.div_apply]
      rw [div_div, ← Real.sqrt_mul hx_pos.le, show x * (Real.pi / 2) = Real.pi * x / 2 by ring]
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx_pos : 0 < x := by linarith
      positivity
  have hmul := (IsEquivalent.refl (l := Filter.atTop)
    (u := fun x : ℝ ↦ Real.exp (-x) * x ^ x)).mul hscaled
  refine hmul.congr_left ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx_pos : 0 < x := by linarith
  dsimp
  have hexp : Real.exp (-x) * Real.exp x = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have hrpow : x ^ x * x ^ (-x) = 1 := by rw [← rpow_add hx_pos, add_neg_cancel, rpow_zero]
  calc
    Real.exp (-x) * x ^ x * (Real.exp x * x ^ (-x) * Real.upperIncompleteGamma (x + 1) x)
        = (Real.exp (-x) * Real.exp x) * (x ^ x * x ^ (-x)) *
            Real.upperIncompleteGamma (x + 1) x := by ring
    _ = Real.upperIncompleteGamma (x + 1) x := by rw [hexp, hrpow, one_mul, one_mul]

/-- Natural-argument specialization of the three-term Laplace asymptotic expansion:
`exp n * n ^ (-n) * upperIncompleteGamma (n + 1) n -`
`(√(π * n / 2) + 2 / 3 + √(2 * π) / (24 * √n)) = O(1 / n)` as `n → ∞`. -/
theorem isBigO_nat_exp_mul_upperIncompleteGamma_sub :
    (fun n : ℕ ↦
      Real.exp (n : ℝ) * (n : ℝ) ^ (-(n : ℝ)) *
          Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) (n : ℝ) -
        (√(Real.pi * (n : ℝ) / 2) + 2 / 3 + √(2 * Real.pi) / (24 * √(n : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  refine (isBigO_exp_mul_rpow_upperIncompleteGamma_sub.comp_tendsto
    tendsto_natCast_atTop_atTop).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]

/-- Natural-argument asymptotic equivalence as `n → ∞`:
`upperIncompleteGamma (n + 1) n ~[atTop] exp (-n) * n ^ n * √(π * n / 2)`. -/
theorem isEquivalent_upperIncompleteGamma_nat_succ :
    (fun n : ℕ ↦ Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) (n : ℝ)) ~[Filter.atTop]
      (fun n : ℕ ↦ Real.exp (-(n : ℝ)) * (n : ℝ) ^ (n : ℝ) * √(Real.pi * (n : ℝ) / 2)) := by
  have hcomp :
      (fun n : ℕ ↦ Real.upperIncompleteGamma ((n : ℝ) + 1) (n : ℝ)) ~[Filter.atTop]
        (fun n : ℕ ↦ Real.exp (-(n : ℝ)) * (n : ℝ) ^ (n : ℝ) * √(Real.pi * (n : ℝ) / 2)) :=
    IsLittleO.comp_tendsto isEquivalent_upperIncompleteGamma_add_one tendsto_natCast_atTop_atTop
  refine hcomp.congr_left ?_
  filter_upwards with n
  rw [Nat.cast_add, Nat.cast_one]

/-! ### Ramanujan's `Q`-function and its incomplete-Gamma representation -/

/-- Ramanujan's `Q`-function `Q(n) = ∑ k ∈ Finset.Icc 1 n, n! / (n ^ k * (n - k)!)`
(with `Q(0) = 0` by the empty sum). -/
def ramanujanQ (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, (n.factorial : ℝ) / ((n : ℝ) ^ k * ((n - k).factorial : ℝ))

/-- Unfolding lemma for `Real.ramanujanQ`. -/
theorem ramanujanQ_def (n : ℕ) :
    ramanujanQ n =
      ∑ k ∈ Finset.Icc 1 n, (n.factorial : ℝ) / ((n : ℝ) ^ k * ((n - k).factorial : ℝ)) := by
  rfl

/-- Exact evaluation `ramanujanQ 0 = 0`. -/
@[simp, grind =]
theorem ramanujanQ_zero : ramanujanQ 0 = 0 := by
  simp [ramanujanQ_def]

/-- Exact evaluation `ramanujanQ 1 = 1`. -/
@[simp, grind =]
theorem ramanujanQ_one : ramanujanQ 1 = 1 := by
  simp [ramanujanQ_def]

/-- Exact evaluation `ramanujanQ 2 = 3 / 2`. -/
theorem ramanujanQ_two : ramanujanQ 2 = 3 / 2 := by
  rw [ramanujanQ_def, show Finset.Icc 1 2 = {1, 2} by decide]
  norm_num [Nat.factorial]

/-- `ramanujanQ n` is nonnegative for every `n : ℕ`. -/
theorem ramanujanQ_nonneg (n : ℕ) : 0 ≤ ramanujanQ n := by
  rw [ramanujanQ_def]
  exact Finset.sum_nonneg fun k _ ↦ by positivity

/-- For every `1 ≤ n`, `0 < ramanujanQ n`. -/
theorem ramanujanQ_pos {n : ℕ} (hn : 1 ≤ n) : 0 < ramanujanQ n := by
  rw [ramanujanQ_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  refine Finset.sum_pos (fun k _ ↦ ?_) ⟨1, Finset.mem_Icc.2 ⟨le_rfl, hn⟩⟩
  exact div_pos (Nat.cast_pos.2 n.factorial_pos)
    (mul_pos (pow_pos hn_pos k) (Nat.cast_pos.2 (n - k).factorial_pos))

/-- Exact representation of `ramanujanQ n` (`1 ≤ n`) in terms of `n ^ n` and
`Real.upperIncompleteGamma`:
`ramanujanQ n = exp n / n ^ n * upperIncompleteGamma (n + 1) n - 1`. -/
theorem ramanujanQ_eq_div_pow_upperIncompleteGamma {n : ℕ} (hn : 1 ≤ n) :
    ramanujanQ n =
      Real.exp (n : ℝ) / (n : ℝ) ^ n *
        Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) (n : ℝ) - 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hfac_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.factorial_ne_zero
  have hpow_ne : (n : ℝ) ^ n ≠ 0 := pow_ne_zero n hn_pos.ne'
  rw [upperIncompleteGamma_nat_add_one n (Nat.cast_nonneg n)]
  have hexp : Real.exp (n : ℝ) / (n : ℝ) ^ n *
      ((n.factorial : ℝ) * Real.exp (-(n : ℝ)) *
        ∑ j ∈ Finset.range (n + 1), (n : ℝ) ^ j / (j.factorial : ℝ)) =
      (n.factorial : ℝ) / (n : ℝ) ^ n *
        ∑ j ∈ Finset.range (n + 1), (n : ℝ) ^ j / (j.factorial : ℝ) := by
    have he : Real.exp (n : ℝ) * Real.exp (-(n : ℝ)) = 1 := by
      rw [← exp_add, add_neg_cancel, exp_zero]
    calc
      Real.exp (n : ℝ) / (n : ℝ) ^ n *
          ((n.factorial : ℝ) * Real.exp (-(n : ℝ)) *
            ∑ j ∈ Finset.range (n + 1), (n : ℝ) ^ j / (j.factorial : ℝ))
          = (Real.exp (n : ℝ) * Real.exp (-(n : ℝ))) *
              ((n.factorial : ℝ) / (n : ℝ) ^ n *
                ∑ j ∈ Finset.range (n + 1), (n : ℝ) ^ j / (j.factorial : ℝ)) := by ring
      _ = (n.factorial : ℝ) / (n : ℝ) ^ n *
            ∑ j ∈ Finset.range (n + 1), (n : ℝ) ^ j / (j.factorial : ℝ) := by rw [he, one_mul]
  rw [hexp, Finset.sum_range_succ, mul_add]
  have htop : (n.factorial : ℝ) / (n : ℝ) ^ n * ((n : ℝ) ^ n / (n.factorial : ℝ)) = 1 := by
    field_simp [hfac_ne, hpow_ne]
  rw [htop, add_sub_cancel_right, Finset.mul_sum, ramanujanQ_def]
  refine Finset.sum_bij (fun k _ ↦ n - k) ?_ ?_ ?_ ?_
  · intro k hk
    rw [Finset.mem_Icc] at hk
    rw [Finset.mem_range]
    omega
  · intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_Icc] at hk₁ hk₂
    omega
  · intro j hj
    rw [Finset.mem_range] at hj
    refine ⟨n - j, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
  · intro k hk
    rw [Finset.mem_Icc] at hk
    have hnk_ne : (n : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) hn_pos.ne'
    have hpow_split : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hk.2]
    rw [hpow_split]
    have hsub_fac_ne : ((n - k).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.2 (n - k).factorial_ne_zero
    have hnk_pow_ne : (n : ℝ) ^ k ≠ 0 := pow_ne_zero k hn_pos.ne'
    field_simp [hnk_ne, hnk_pow_ne, hsub_fac_ne]

/-- Exact representation of `ramanujanQ n` (`1 ≤ n`) in terms of `n ^ (-n)` and
`Real.upperIncompleteGamma`:
`ramanujanQ n = exp n * n ^ (-n) * upperIncompleteGamma (n + 1) n - 1`. -/
theorem ramanujanQ_eq_upperIncompleteGamma {n : ℕ} (hn : 1 ≤ n) :
    ramanujanQ n =
      Real.exp (n : ℝ) * (n : ℝ) ^ (-(n : ℝ)) *
        Real.upperIncompleteGamma ((n + 1 : ℕ) : ℝ) (n : ℝ) - 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  rw [ramanujanQ_eq_div_pow_upperIncompleteGamma hn, rpow_neg hn_pos.le, rpow_natCast,
    div_eq_mul_inv]

/-! ### Three-term asymptotic expansion of Ramanujan's `Q`-function -/

/-- Three-term asymptotic expansion of Ramanujan's `Q`-function as `n → ∞`:
`ramanujanQ n - (√(π * n / 2) - 1 / 3 + √(2 * π) / (24 * √n)) = O(1 / n)`. -/
theorem isBigO_ramanujanQ_sub :
    (fun n : ℕ ↦
      ramanujanQ n -
        (√(Real.pi * (n : ℝ) / 2) - 1 / 3 + √(2 * Real.pi) / (24 * √(n : ℝ)))) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ)) := by
  refine isBigO_nat_exp_mul_upperIncompleteGamma_sub.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [ramanujanQ_eq_upperIncompleteGamma hn]
  ring

/-- Two-term asymptotic expansion of Ramanujan's `Q`-function as `n → ∞`:
`ramanujanQ n - (√(π * n / 2) - 1 / 3) = O(1 / √n)`. -/
theorem isBigO_ramanujanQ_sub_two_term :
    (fun n : ℕ ↦ ramanujanQ n - (√(Real.pi * (n : ℝ) / 2) - 1 / 3)) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / √(n : ℝ)) := by
  have h1 : (fun n : ℕ ↦ 1 / (n : ℝ)) =O[Filter.atTop] (fun n : ℕ ↦ 1 / √(n : ℝ)) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.2 hn
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    refine one_div_le_one_div_of_le (Real.sqrt_pos.2 (by linarith)) ?_
    calc
      √(n : ℝ) ≤ √(n : ℝ) * √(n : ℝ) :=
        le_mul_of_one_le_left (Real.sqrt_nonneg _) ((Real.one_le_sqrt).2 hn1)
      _ = (n : ℝ) := Real.mul_self_sqrt (by linarith)
  have h2 : (fun n : ℕ ↦ √(2 * Real.pi) / (24 * √(n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / √(n : ℝ)) := by
    refine IsBigO.of_bound (√(2 * Real.pi) / 24) ?_
    filter_upwards [eventually_ge_atTop 1] with n _
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  refine ((isBigO_ramanujanQ_sub.trans h1).add h2).congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  ring

private lemma tendsto_sqrt_natCast_atTop :
    Tendsto (fun n : ℕ ↦ √(n : ℝ)) atTop atTop :=
  ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
    fun x ↦ (sqrt_eq_rpow x).symm).comp tendsto_natCast_atTop_atTop

/-- Leading limit of Ramanujan's `Q`-function:
`ramanujanQ n / √n → √(π / 2)` as `n → ∞`. -/
theorem tendsto_ramanujanQ_div_sqrt :
    Filter.Tendsto (fun n : ℕ ↦ ramanujanQ n / √(n : ℝ)) Filter.atTop (nhds √(Real.pi / 2)) := by
  obtain ⟨C, hC⟩ := isBigO_ramanujanQ_sub_two_term.bound
  have hzero : Tendsto (fun n : ℕ ↦ |C| / (n : ℝ) + 1 / (3 * √(n : ℝ))) atTop (𝓝 0) := by
    have ht1 : Tendsto (fun n : ℕ ↦ |C| / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have ht2 : Tendsto (fun n : ℕ ↦ 1 / (3 * √(n : ℝ))) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_sqrt_natCast_atTop.const_mul_atTop (by norm_num))
    simpa using ht1.add ht2
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hzero
  filter_upwards [eventually_ge_atTop 1, hC] with n hn hCn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
  have hlead : √(Real.pi * (n : ℝ) / 2) / √(n : ℝ) = √(Real.pi / 2) := by
    rw [show Real.pi * (n : ℝ) / 2 = (Real.pi / 2) * (n : ℝ) by ring,
      Real.sqrt_mul (by positivity), mul_div_cancel_right₀ _ hsn_pos.ne']
  have hrew : ramanujanQ n / √(n : ℝ) - √(Real.pi / 2) =
      (ramanujanQ n - (√(Real.pi * (n : ℝ) / 2) - 1 / 3)) / √(n : ℝ) -
        1 / (3 * √(n : ℝ)) := by
    rw [← hlead]
    field_simp [hsn_pos.ne']
    ring
  rw [Real.norm_eq_abs, hrew]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (one_div_pos.2 hsn_pos)] at hCn
  have hdiv_le : |(ramanujanQ n - (√(Real.pi * (n : ℝ) / 2) - 1 / 3)) / √(n : ℝ)| ≤
      |C| / (n : ℝ) := by
    rw [abs_div, abs_of_pos hsn_pos, div_le_div_iff₀ hsn_pos hn_pos]
    have hleC : C ≤ |C| := le_abs_self C
    have h1 := hCn.trans (mul_le_mul_of_nonneg_right hleC (by positivity))
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have h2 := mul_le_mul_of_nonneg_right h1 hn_pos.le
    have hrhs : |C| * (1 / √(n : ℝ)) * (n : ℝ) = |C| * √(n : ℝ) := by
      nth_rw 2 [← hsq]
      field_simp [hsn_pos.ne']
    rwa [hrhs] at h2
  have hb1 : |(1 : ℝ) / (3 * √(n : ℝ))| = 1 / (3 * √(n : ℝ)) := abs_of_nonneg (by positivity)
  calc
    |(ramanujanQ n - (√(Real.pi * (n : ℝ) / 2) - 1 / 3)) / √(n : ℝ) - 1 / (3 * √(n : ℝ))|
        ≤ |(ramanujanQ n - (√(Real.pi * (n : ℝ) / 2) - 1 / 3)) / √(n : ℝ)| +
            |1 / (3 * √(n : ℝ))| := abs_sub _ _
    _ = |(ramanujanQ n - (√(Real.pi * (n : ℝ) / 2) - 1 / 3)) / √(n : ℝ)| +
          1 / (3 * √(n : ℝ)) := by rw [hb1]
    _ ≤ |C| / (n : ℝ) + 1 / (3 * √(n : ℝ)) := by linarith

/-- Uniqueness of the `-1 / 3` constant term in Ramanujan's `Q`-function expansion: if
`ramanujanQ n - (√(π * n / 2) + c) = O(1 / √n)`, then `c = -1 / 3`. -/
theorem ramanujanQ_const_coeff_unique {c : ℝ}
    (hc : (fun n : ℕ ↦ ramanujanQ n - (√(Real.pi * (n : ℝ) / 2) + c)) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / √(n : ℝ))) :
    c = -1 / 3 := by
  have hdiff : (fun _ : ℕ ↦ c + 1 / 3) =O[Filter.atTop] (fun n : ℕ ↦ 1 / √(n : ℝ)) := by
    refine (isBigO_ramanujanQ_sub_two_term.sub hc).congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    ring
  have ht0 : Tendsto (fun _ : ℕ ↦ c + 1 / 3) atTop (𝓝 0) :=
    hdiff.trans_tendsto (tendsto_const_nhds.div_atTop tendsto_sqrt_natCast_atTop)
  have hconst : Tendsto (fun _ : ℕ ↦ c + 1 / 3) atTop (𝓝 (c + 1 / 3)) := tendsto_const_nhds
  linarith [tendsto_nhds_unique ht0 hconst]

/-- Uniqueness of the `√(2 * π) / 24` inverse-square-root coefficient in Ramanujan's `Q`-function
expansion: if `ramanujanQ n - (√(π * n / 2) - 1 / 3 + c / √n) = O(1 / n)`, then
`c = √(2 * π) / 24`. -/
theorem ramanujanQ_inv_sqrt_coeff_unique {c : ℝ}
    (hc : (fun n : ℕ ↦
      ramanujanQ n - (√(Real.pi * (n : ℝ) / 2) - 1 / 3 + c / √(n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ ↦ 1 / (n : ℝ))) :
    c = √(2 * Real.pi) / 24 := by
  have hdiff :
      (fun n : ℕ ↦ (c - √(2 * Real.pi) / 24) / √(n : ℝ)) =O[Filter.atTop]
        (fun n : ℕ ↦ 1 / (n : ℝ)) := by
    refine (isBigO_ramanujanQ_sub.sub hc).congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    ring
  obtain ⟨B, hB⟩ := hdiff.bound
  have ht0 : Tendsto (fun _ : ℕ ↦ |c - √(2 * Real.pi) / 24|) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
      (tendsto_const_nhds (x := |B|).div_atTop tendsto_sqrt_natCast_atTop)
    filter_upwards [eventually_ge_atTop 1, hB] with n hn hBn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hsn_pos : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn_pos
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hsn_pos,
      abs_of_pos (one_div_pos.2 hn_pos)] at hBn
    rw [le_div_iff₀ hsn_pos]
    have h1 := mul_le_mul_of_nonneg_right
      (hBn.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)))
      (mul_pos hsn_pos hsn_pos).le
    have hsq : √(n : ℝ) * √(n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn_pos.le
    have hlhs : |c - √(2 * Real.pi) / 24| / √(n : ℝ) * (√(n : ℝ) * √(n : ℝ)) =
        |c - √(2 * Real.pi) / 24| * √(n : ℝ) := by field_simp [hsn_pos.ne']
    have hrhs : |B| * (1 / (n : ℝ)) * (√(n : ℝ) * √(n : ℝ)) = |B| := by
      rw [hsq]; field_simp [hn_pos.ne']
    rwa [hlhs, hrhs] at h1
  have hconst : Tendsto (fun _ : ℕ ↦ |c - √(2 * Real.pi) / 24|) atTop
      (𝓝 |c - √(2 * Real.pi) / 24|) := tendsto_const_nhds
  have habs0 : |c - √(2 * Real.pi) / 24| = 0 := tendsto_nhds_unique hconst ht0
  linarith [abs_eq_zero.1 habs0]

end Real
