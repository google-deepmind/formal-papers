module

public import PaperLib.Analysis.SpecialFunctions.BesselNeumann.DerivativeZeros
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

import PaperLib.Analysis.SpecialFunctions.BesselInterlacing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# Olver Phase Function, Convex Sum Bound, and Order-0 Derivative Zero Bound

This module defines the continuous-order and integer-order Olver turning-point phase functions
`Real.realBesselPhase` and `Real.besselPhase`, computes the exact phase integral
`∫ u in 0..x, realBesselPhase u x = π * x^2 / 8`, deduces the convex trapezoidal sum bound
`π / 8 * x^2 - x / 2 ≤ ∑_{n=1}^{⌊x⌋} besselPhase n x`, and proves the order-0 derivative-zero
upper bound `Real.besselJDerivNatZero 0 k < (k + 9 / 5) * π`.

## Main declarations

* `Real.realBesselPhase`, `Real.realBesselPhase_def`, `Real.besselPhase`, `Real.besselPhase_def`,
  `Real.besselPhase_eq_realBesselPhase`, `Real.besselPhase_of_le`, `Real.besselPhase_of_ge`,
  `Real.besselPhase_nonneg`, `Real.continuous_besselPhase`, `Real.monotone_besselPhase`,
  `Real.hasDerivAt_besselPhase`.
* `Real.besselPhase_integral`, `Real.sum_besselPhase_ge`.
* `Real.besselJDerivNatZero_zero_lt`.

## References

* Xiang He, Renjin Jiang, Fanghua Lin, Zuoqin Wang, *New Qualitative and Quantitative Estimates
  for Neumann Eigenvalues toward Pólya's Conjecture*, arXiv:2610.19455 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Set MeasureTheory
open scoped Topology Real

namespace Real

/-! ### Olver phase function, exact integral, and convex trapezoidal sum bound -/

/-- Continuous-order Olver turning-point phase function
`θ(u, x) = √(x^2 - u^2) - u * arccos(u / x)` for `0 ≤ u ≤ x`, and `0` otherwise. -/
def realBesselPhase (u x : ℝ) : ℝ :=
  if 0 ≤ u ∧ u ≤ x then √(x ^ 2 - u ^ 2) - u * arccos (u / x) else 0

/-- Unfolding formula for `Real.realBesselPhase`. -/
lemma realBesselPhase_def (u x : ℝ) :
    realBesselPhase u x =
      if 0 ≤ u ∧ u ≤ x then √(x ^ 2 - u ^ 2) - u * arccos (u / x) else 0 := rfl

/-- Olver turning-point phase function
`θ_n(x) = √(x^2 - n^2) - n * arccos(n / x)` for `x ≥ n`, and `0` for `x ≤ n`. -/
def besselPhase (n : ℕ) (x : ℝ) : ℝ :=
  if (n : ℝ) ≤ x then √(x ^ 2 - (n : ℝ) ^ 2) - (n : ℝ) * arccos ((n : ℝ) / x) else 0

/-- Unfolding formula for `Real.besselPhase`. -/
lemma besselPhase_def (n : ℕ) (x : ℝ) :
    besselPhase n x =
      if (n : ℝ) ≤ x then √(x ^ 2 - (n : ℝ) ^ 2) - (n : ℝ) * arccos ((n : ℝ) / x) else 0 := rfl

/-- Compatibility of `Real.besselPhase` with `Real.realBesselPhase` at natural orders `n : ℕ`. -/
@[grind =]
theorem besselPhase_eq_realBesselPhase (n : ℕ) (x : ℝ) :
    besselPhase n x = realBesselPhase (n : ℝ) x := by
  simp [besselPhase, realBesselPhase, Nat.cast_nonneg]

/-- Vanishing of `Real.besselPhase n x` in the turning-point shadow `x ≤ n`. -/
@[simp, grind =]
theorem besselPhase_of_le {n : ℕ} {x : ℝ} (hx : x ≤ (n : ℝ)) : besselPhase n x = 0 := by
  rw [besselPhase]
  split_ifs with h
  · have hxeq : x = (n : ℝ) := le_antisymm hx h
    subst hxeq
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [sub_self, sqrt_zero, div_self hn0, arccos_one, mul_zero, sub_zero]
  · rfl

/-- Explicit formula for `Real.besselPhase n x` on the oscillatory region `n ≤ x`. -/
theorem besselPhase_of_ge {n : ℕ} {x : ℝ} (hx : (n : ℝ) ≤ x) :
    besselPhase n x = √(x ^ 2 - (n : ℝ) ^ 2) - (n : ℝ) * arccos ((n : ℝ) / x) := by
  simp only [besselPhase, hx, ↓reduceIte]

/-- Derivative of `Real.besselPhase n` on `(n, ∞)` for `n ≥ 1`:
`(d/dx) besselPhase n x = √(x^2 - n^2) / x`. -/
theorem hasDerivAt_besselPhase {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : (n : ℝ) < x) :
    HasDerivAt (besselPhase n) (√(x ^ 2 - (n : ℝ) ^ 2) / x) x := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hx_pos : 0 < x := hn_pos.trans hx
  have hs_pos : 0 < x ^ 2 - (n : ℝ) ^ 2 := by nlinarith
  have hp_pos : 0 < √(x ^ 2 - (n : ℝ) ^ 2) := sqrt_pos.mpr hs_pos
  have hev : besselPhase n =ᶠ[𝓝 x]
      fun y : ℝ ↦ √(y ^ 2 - (n : ℝ) ^ 2) - (n : ℝ) * arccos ((n : ℝ) / y) := by
    filter_upwards [eventually_gt_nhds hx] with y hy using besselPhase_of_ge hy.le
  have hsq : HasDerivAt (fun y : ℝ ↦ y ^ 2 - (n : ℝ) ^ 2) (2 * x) x := by
    simpa using (hasDerivAt_pow 2 x).sub_const ((n : ℝ) ^ 2)
  have hrt : HasDerivAt (fun y : ℝ ↦ √(y ^ 2 - (n : ℝ) ^ 2))
      (x / √(x ^ 2 - (n : ℝ) ^ 2)) x := by
    refine ((hasDerivAt_sqrt hs_pos.ne').comp x hsq).congr_deriv ?_
    field_simp [hp_pos.ne']
  have hdiv : HasDerivAt (fun y : ℝ ↦ (n : ℝ) / y) (-((n : ℝ) / x ^ 2)) x := by
    refine (((hasDerivAt_id' x).inv hx_pos.ne').const_mul (n : ℝ)).congr_of_eventuallyEq
      (Eventually.of_forall fun y ↦ (div_eq_mul_inv (n : ℝ) y).symm) |>.congr_deriv ?_
    ring
  have h1m : 1 - ((n : ℝ) / x) ^ 2 = (x ^ 2 - (n : ℝ) ^ 2) / x ^ 2 := by
    field_simp [hx_pos.ne']
  have hrt1 : √(1 - ((n : ℝ) / x) ^ 2) = √(x ^ 2 - (n : ℝ) ^ 2) / x := by
    rw [h1m, sqrt_div hs_pos.le, sqrt_sq hx_pos.le]
  have hnx_lt : (n : ℝ) / x < 1 := (div_lt_one hx_pos).mpr hx
  have hnx_gt : -1 < (n : ℝ) / x := by linarith [div_pos hn_pos hx_pos]
  have harc : HasDerivAt (fun y : ℝ ↦ (n : ℝ) * arccos ((n : ℝ) / y))
      ((n : ℝ) ^ 2 / (x * √(x ^ 2 - (n : ℝ) ^ 2))) x := by
    have hcomp := (hasDerivAt_arccos hnx_gt.ne' hnx_lt.ne).comp x hdiv
    refine (hcomp.const_mul (n : ℝ)).congr_deriv ?_
    rw [hrt1]
    field_simp [hx_pos.ne', hp_pos.ne']
  refine ((hrt.fun_sub harc).congr_of_eventuallyEq hev).congr_deriv ?_
  field_simp [hx_pos.ne', hp_pos.ne']
  exact (sq_sqrt hs_pos.le).symm

/-- Continuity of `Real.besselPhase n` on `ℝ` for every `n : ℕ`. -/
@[fun_prop]
theorem continuous_besselPhase (n : ℕ) : Continuous (besselPhase n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · have heq : besselPhase 0 = fun x : ℝ ↦ max x 0 := funext fun x ↦ by
      by_cases hx : (0 : ℝ) ≤ x
      · rw [besselPhase_of_ge (by simpa using hx), max_eq_left hx]
        simp [sqrt_sq hx]
      · have hx' : x ≤ 0 := (not_le.mp hx).le
        rw [besselPhase_of_le (by simpa using hx'), max_eq_right hx']
    rw [heq]
    exact continuous_id.max continuous_const
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    have h1 : ContinuousOn (besselPhase n) (Iic (n : ℝ)) :=
      continuousOn_const.congr fun x hx ↦ besselPhase_of_le hx
    have h2 : ContinuousOn (besselPhase n) (Ici (n : ℝ)) := by
      refine ContinuousOn.congr ?_ fun x hx ↦ besselPhase_of_ge hx
      refine ContinuousOn.sub (continuous_sqrt.comp (by fun_prop)).continuousOn ?_
      refine continuousOn_const.mul (continuous_arccos.comp_continuousOn ?_)
      exact continuousOn_const.div continuousOn_id fun x hx ↦ (hn_pos.trans_le hx).ne'
    have hunion : Iic (n : ℝ) ∪ Ici (n : ℝ) = univ := Iic_union_Ici
    rw [← continuousOn_univ, ← hunion]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici

/-- Monotonicity of `Real.besselPhase n` on `ℝ` for every `n : ℕ`. -/
theorem monotone_besselPhase (n : ℕ) : Monotone (besselPhase n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · intro x y hxy
    by_cases hx : (0 : ℝ) ≤ x
    · have hy : (0 : ℝ) ≤ y := hx.trans hxy
      rw [besselPhase_of_ge (by simpa using hx), besselPhase_of_ge (by simpa using hy)]
      simpa [sqrt_sq hx, sqrt_sq hy] using hxy
    · rw [besselPhase_of_le (by simpa using (not_le.mp hx).le)]
      by_cases hy : (0 : ℝ) ≤ y
      · rw [besselPhase_of_ge (by simpa using hy)]; simpa [sqrt_sq hy] using hy
      · rw [besselPhase_of_le (by simpa using (not_le.mp hy).le)]
  · have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn
    have hmono_ge : MonotoneOn (besselPhase n) (Ici (n : ℝ)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici (n : ℝ))
        (continuous_besselPhase n).continuousOn
        (fun x hx ↦ (hasDerivAt_besselPhase hn1 (by rwa [interior_Ici] at hx)).hasDerivWithinAt)
        fun x hx ↦ ?_
      rw [interior_Ici] at hx
      have hx0 : 0 < x := (Nat.cast_pos.mpr hn1).trans hx
      exact div_nonneg (sqrt_nonneg _) hx0.le
    intro x y hxy
    by_cases hx : (n : ℝ) ≤ x
    · exact hmono_ge hx (hx.trans hxy) hxy
    · rw [besselPhase_of_le (not_le.mp hx).le]
      by_cases hy : (n : ℝ) ≤ y
      · calc (0 : ℝ) = besselPhase n (n : ℝ) := (besselPhase_of_le le_rfl).symm
          _ ≤ besselPhase n y := hmono_ge le_rfl hy hy
      · rw [besselPhase_of_le (not_le.mp hy).le]

/-- Nonnegativity `0 ≤ Real.besselPhase n x` for all `n : ℕ` and `x : ℝ`. -/
theorem besselPhase_nonneg (n : ℕ) (x : ℝ) : 0 ≤ besselPhase n x := by
  by_cases hx : (n : ℝ) ≤ x
  · calc (0 : ℝ) = besselPhase n (n : ℝ) := (besselPhase_of_le le_rfl).symm
      _ ≤ besselPhase n x := monotone_besselPhase n hx
  · rw [besselPhase_of_le (not_le.mp hx).le]

/-- Exact integral of the continuous Olver phase function over `u ∈ [0, x]`:
for every `x ≥ 0`, `∫ u in 0..x, realBesselPhase u x = π * x ^ 2 / 8`. -/
theorem besselPhase_integral {x : ℝ} (hx : 0 ≤ x) :
    ∫ u in (0 : ℝ)..x, realBesselPhase u x = π * x ^ 2 / 8 := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · simp
  let G : ℝ → ℝ := fun u ↦
    (3 / 4) * u * √(x ^ 2 - u ^ 2) - (u ^ 2 / 2) * arccos (u / x) +
      (x ^ 2 / 4) * arcsin (u / x)
  have hG_cont : ContinuousOn G (Icc 0 x) := by
    refine ContinuousOn.add (ContinuousOn.sub ?_ ?_) ?_
    · exact (continuousOn_const.mul continuousOn_id).mul
        (continuous_sqrt.comp
          ((continuous_const (y := x ^ 2)).sub (continuous_pow 2))).continuousOn
    · exact ((continuousOn_id.pow 2).div_const 2).mul
        (continuous_arccos.comp (continuous_id.div_const x)).continuousOn
    · exact continuousOn_const.mul
        (continuous_arcsin.comp (continuous_id.div_const x)).continuousOn
  have hcont_f : ContinuousOn (fun u : ℝ ↦ realBesselPhase u x) (Icc 0 x) := by
    refine ContinuousOn.congr
      ((continuous_sqrt.comp
        ((continuous_const (y := x ^ 2)).sub (continuous_pow 2))).continuousOn.sub
        (continuousOn_id.mul (continuous_arccos.comp (continuous_id.div_const x)).continuousOn))
      fun u hu ↦ by simp [realBesselPhase, hu.1, hu.2]
  have hG_deriv : ∀ u ∈ Ioo (0 : ℝ) x, HasDerivAt G (realBesselPhase u x) u := fun u hu ↦ by
    have hs_pos : 0 < x ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hp_pos : 0 < √(x ^ 2 - u ^ 2) := sqrt_pos.mpr hs_pos
    have hux_lt : u / x < 1 := (div_lt_one hx_pos).mpr hu.2
    have hux_gt : -1 < u / x := by linarith [div_pos hu.1 hx_pos]
    have h1m : √(1 - (u / x) ^ 2) = √(x ^ 2 - u ^ 2) / x := by
      rw [show 1 - (u / x) ^ 2 = (x ^ 2 - u ^ 2) / x ^ 2 by field_simp [hx_pos.ne'],
        sqrt_div hs_pos.le, sqrt_sq hx_pos.le]
    have hdiv : HasDerivAt (fun t : ℝ ↦ t / x) (1 / x) u := by
      simpa using (hasDerivAt_id' u).div_const x
    have hrt : HasDerivAt (fun t : ℝ ↦ √(x ^ 2 - t ^ 2)) (-(u / √(x ^ 2 - u ^ 2))) u := by
      have hsq : HasDerivAt (fun t : ℝ ↦ x ^ 2 - t ^ 2) (-(2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_sub (x ^ 2)
      refine ((hasDerivAt_sqrt hs_pos.ne').comp u hsq).congr_deriv ?_
      field_simp [hp_pos.ne']
    have h1 : HasDerivAt (fun t : ℝ ↦ (3 / 4) * t * √(x ^ 2 - t ^ 2))
        ((3 / 4) * √(x ^ 2 - u ^ 2) - (3 / 4) * u ^ 2 / √(x ^ 2 - u ^ 2)) u := by
      refine (((hasDerivAt_id' u).const_mul (3 / 4)).fun_mul hrt).congr_deriv ?_; ring
    have harc : HasDerivAt (fun t : ℝ ↦ arccos (t / x)) (-(1 / √(x ^ 2 - u ^ 2))) u := by
      refine ((hasDerivAt_arccos hux_gt.ne' hux_lt.ne).comp u hdiv).congr_deriv ?_
      rw [h1m]; field_simp [hx_pos.ne', hp_pos.ne']
    have h2 : HasDerivAt (fun t : ℝ ↦ (t ^ 2 / 2) * arccos (t / x))
        (u * arccos (u / x) - u ^ 2 / (2 * √(x ^ 2 - u ^ 2))) u := by
      have hsq2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) u u := by
        refine ((hasDerivAt_pow 2 u).div_const 2).congr_deriv ?_; ring
      refine (hsq2.fun_mul harc).congr_deriv ?_; ring
    have h3 : HasDerivAt (fun t : ℝ ↦ (x ^ 2 / 4) * arcsin (t / x))
        (x ^ 2 / (4 * √(x ^ 2 - u ^ 2))) u := by
      have hsin := (hasDerivAt_arcsin hux_gt.ne' hux_lt.ne).comp u hdiv
      refine (hsin.const_mul (x ^ 2 / 4)).congr_deriv ?_
      rw [h1m]; field_simp [hx_pos.ne', hp_pos.ne']
    refine ((h1.fun_sub h2).fun_add h3).congr_deriv ?_
    rw [show realBesselPhase u x = √(x ^ 2 - u ^ 2) - u * arccos (u / x) by
      simp [realBesselPhase, hu.1.le, hu.2.le]]
    have hsq_rt : √(x ^ 2 - u ^ 2) ^ 2 = x ^ 2 - u ^ 2 := sq_sqrt hs_pos.le
    field_simp [hp_pos.ne']
    linear_combination -2 * hsq_rt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx_pos.le hG_cont hG_deriv
    (hcont_f.intervalIntegrable_of_Icc hx_pos.le)]
  dsimp only [G]
  rw [sub_self, sqrt_zero, div_self hx_pos.ne', arccos_one, arcsin_one, zero_div, arcsin_zero]
  ring

/-- Convex trapezoidal lower bound for the Olver phase sum:
for every `x > 0`, `(π / 8) * x^2 - x / 2 ≤ ∑_{n=1}^{⌊x⌋} besselPhase n x`. -/
theorem sum_besselPhase_ge {x : ℝ} (hx : 0 < x) :
    π / 8 * x ^ 2 - x / 2 ≤ ∑ n ∈ Finset.Icc 1 (Nat.floor x), besselPhase n x := by
  let g : ℝ → ℝ := fun u ↦ if u ≤ x then √(x ^ 2 - u ^ 2) - u * arccos (u / x) else 0
  have hg_cont : Continuous g := by
    have h1 : ContinuousOn g (Iic x) := by
      refine ContinuousOn.congr
        ((continuous_sqrt.comp
          ((continuous_const (y := x ^ 2)).sub (continuous_pow 2))).continuousOn.sub
          (continuousOn_id.mul (continuous_arccos.comp (continuous_id.div_const x)).continuousOn))
        fun u (hu : u ≤ x) ↦ by simp [g, hu]
    have h2 : ContinuousOn g (Ici x) := by
      refine (continuousOn_const (c := (0 : ℝ))).congr fun u (hu : x ≤ u) ↦ ?_
      dsimp only [g]; split_ifs with h
      · have heq : u = x := le_antisymm h hu
        subst heq; rw [sub_self, sqrt_zero, div_self hx.ne', arccos_one, mul_zero, sub_zero]
      · rfl
    rw [← continuousOn_univ, ← Iic_union_Ici (a := x)]
    exact h1.union_of_isClosed h2 isClosed_Iic isClosed_Ici
  have hg_deriv_lt : ∀ u ∈ Ioo (0 : ℝ) x, HasDerivAt g (-arccos (u / x)) u := fun u hu ↦ by
    have hs_pos : 0 < x ^ 2 - u ^ 2 := by nlinarith [hu.1, hu.2]
    have hp_pos : 0 < √(x ^ 2 - u ^ 2) := sqrt_pos.mpr hs_pos
    have hev : g =ᶠ[𝓝 u] fun t : ℝ ↦ √(x ^ 2 - t ^ 2) - t * arccos (t / x) := by
      filter_upwards [eventually_lt_nhds hu.2] with t ht using by simp [g, ht.le]
    have hrt : HasDerivAt (fun t : ℝ ↦ √(x ^ 2 - t ^ 2)) (-(u / √(x ^ 2 - u ^ 2))) u := by
      have hsq : HasDerivAt (fun t : ℝ ↦ x ^ 2 - t ^ 2) (-(2 * u)) u := by
        simpa using (hasDerivAt_pow 2 u).const_sub (x ^ 2)
      refine ((hasDerivAt_sqrt hs_pos.ne').comp u hsq).congr_deriv ?_
      field_simp [hp_pos.ne']
    have hux_lt : u / x < 1 := (div_lt_one hx).mpr hu.2
    have hux_gt : -1 < u / x := by linarith [div_pos hu.1 hx]
    have h1m : √(1 - (u / x) ^ 2) = √(x ^ 2 - u ^ 2) / x := by
      rw [show 1 - (u / x) ^ 2 = (x ^ 2 - u ^ 2) / x ^ 2 by field_simp [hx.ne'],
        sqrt_div hs_pos.le, sqrt_sq hx.le]
    have harc : HasDerivAt (fun t : ℝ ↦ arccos (t / x)) (-(1 / √(x ^ 2 - u ^ 2))) u := by
      have hdiv : HasDerivAt (fun t : ℝ ↦ t / x) (1 / x) u := by
        simpa using (hasDerivAt_id' u).div_const x
      refine ((hasDerivAt_arccos hux_gt.ne' hux_lt.ne).comp u hdiv).congr_deriv ?_
      rw [h1m]; field_simp [hx.ne', hp_pos.ne']
    have hprod : HasDerivAt (fun t : ℝ ↦ t * arccos (t / x))
        (arccos (u / x) - u / √(x ^ 2 - u ^ 2)) u := by
      refine ((hasDerivAt_id' u).fun_mul harc).congr_deriv ?_; ring
    exact ((hrt.fun_sub hprod).congr_of_eventuallyEq hev).congr_deriv (by ring)
  have hg_deriv_gt : ∀ u ∈ Ioi x, HasDerivAt g 0 u := fun u (hu : x < u) ↦ by
    have hev : g =ᶠ[𝓝 u] fun _ ↦ (0 : ℝ) := by
      filter_upwards [eventually_gt_nhds hu] with t ht using by simp [g, not_le.mpr ht]
    exact (hasDerivAt_const u (0 : ℝ)).congr_of_eventuallyEq hev
  have hg_deriv_x : HasDerivAt g 0 x := by
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have hgx : g x = 0 := by simp [g, div_self hx.ne']
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * g (x + t)) (𝓝[≠] 0) (𝓝 0) := by
      refine squeeze_zero_norm' (a := fun t : ℝ ↦ arccos ((x + t) / x)) ?_ ?_
      · filter_upwards [nhdsWithin_le_nhds (Ioo_mem_nhds (neg_lt_zero.mpr hx) zero_lt_one),
          self_mem_nhdsWithin] with t ht (htne : t ≠ 0)
        rcases lt_or_gt_of_ne htne with ht_neg | ht_pos
        · have hxt_pos : 0 < x + t := by linarith [ht.1]
          have hxt_lt : x + t < x := by linarith
          obtain ⟨c, hc, hce⟩ := exists_deriv_eq_slope g hxt_lt hg_cont.continuousOn
            (fun u hu ↦ (hg_deriv_lt u ⟨hxt_pos.trans hu.1, hu.2⟩).differentiableAt
              |>.differentiableWithinAt)
          have hdc : deriv g c = -arccos (c / x) :=
            (hg_deriv_lt c ⟨hxt_pos.trans hc.1, hc.2⟩).deriv
          rw [hgx, zero_sub, show x - (x + t) = -t by ring, neg_div_neg_eq, hdc] at hce
          have hval : t⁻¹ * g (x + t) = -arccos (c / x) := by
            rw [← div_eq_inv_mul]; linarith
          rw [hval, norm_eq_abs, abs_neg, abs_of_nonneg (arccos_nonneg _)]
          exact arccos_le_arccos (by rw [div_le_div_iff_of_pos_right hx]; linarith [hc.1])
        · have hzero : g (x + t) = 0 := by simp [g, not_le.mpr (by linarith : x < x + t)]
          rw [hzero, mul_zero, norm_zero]
          exact arccos_nonneg _
      · have hc : ContinuousAt (fun t : ℝ ↦ arccos ((x + t) / x)) 0 :=
          continuous_arccos.continuousAt.comp (by fun_prop)
        have h0 : arccos ((x + 0) / x) = 0 := by rw [add_zero, div_self hx.ne', arccos_one]
        have h1 : Tendsto (fun t : ℝ ↦ arccos ((x + t) / x))
            (𝓝[≠] 0) (𝓝 (arccos ((x + 0) / x))) :=
          hc.tendsto.mono_left nhdsWithin_le_nhds
        rwa [h0] at h1
    simpa [hgx, smul_eq_mul] using hlim
  let g' : ℝ → ℝ := fun u ↦ if u ≤ x then -arccos (u / x) else 0
  have hg_hasDeriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivAt g (g' u) u := fun u hu ↦ by
    rcases lt_trichotomy u x with hlt | rfl | hgt
    · simpa [g', hlt.le] using hg_deriv_lt u ⟨hu, hlt⟩
    · simpa [g', div_self hx.ne'] using hg_deriv_x
    · simpa [g', not_le.mpr hgt] using hg_deriv_gt u hgt
  have hg'_mono : MonotoneOn g' (Ioi (0 : ℝ)) := by
    intro a ha b hb hab
    dsimp only [g']
    split_ifs with hax hbx hbx
    · exact neg_le_neg (arccos_le_arccos ((div_le_div_iff_of_pos_right hx).mpr hab))
    · linarith [arccos_nonneg (a / x)]
    · linarith
    · exact le_rfl
  have htrap : ∀ m : ℕ, ∫ u in (m : ℝ)..((m : ℝ) + 1), g u ≤
      (g (m : ℝ) + g ((m : ℝ) + 1)) / 2 := fun m ↦ by
    have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
    let sec : ℝ → ℝ := fun u ↦
      ((m : ℝ) + 1 - u) * g (m : ℝ) + (u - (m : ℝ)) * g ((m : ℝ) + 1)
    have hsec_cont : Continuous sec := by fun_prop
    have hsec : ∀ u ∈ Icc (m : ℝ) ((m : ℝ) + 1), g u ≤ sec u := fun u hu ↦ by
      dsimp only [sec]
      rcases eq_or_lt_of_le hu.1 with rfl | h1
      · ring_nf; exact le_rfl
      · rcases eq_or_lt_of_le hu.2 with rfl | h2
        · ring_nf; exact le_rfl
        · obtain ⟨c₁, hc₁, hce₁⟩ := exists_deriv_eq_slope g h1 hg_cont.continuousOn
            (fun t ht ↦ (hg_hasDeriv t (lt_of_le_of_lt (Nat.cast_nonneg m) ht.1)).differentiableAt
              |>.differentiableWithinAt)
          obtain ⟨c₂, hc₂, hce₂⟩ := exists_deriv_eq_slope g h2 hg_cont.continuousOn
            (fun t ht ↦ (hg_hasDeriv t (lt_of_le_of_lt (Nat.cast_nonneg m)
              (h1.trans ht.1))).differentiableAt.differentiableWithinAt)
          have hc₁_pos : 0 < c₁ := lt_of_le_of_lt (Nat.cast_nonneg m) hc₁.1
          have hc₂_pos : 0 < c₂ := hc₁_pos.trans (hc₁.2.trans hc₂.1)
          have hdg : deriv g c₁ ≤ deriv g c₂ := by
            rw [(hg_hasDeriv c₁ hc₁_pos).deriv, (hg_hasDeriv c₂ hc₂_pos).deriv]
            exact hg'_mono hc₁_pos hc₂_pos (hc₁.2.trans hc₂.1).le
          rw [hce₁, hce₂, div_le_div_iff₀ (sub_pos.mpr h1) (sub_pos.mpr h2)] at hdg
          nlinarith
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hle
      (hg_cont.intervalIntegrable _ _) (hsec_cont.intervalIntegrable _ _) hsec
    have hlin : ∫ u in (m : ℝ)..((m : ℝ) + 1), sec u =
        (g (m : ℝ) + g ((m : ℝ) + 1)) / 2 := by
      let L : ℝ → ℝ := fun u ↦
        -(((m : ℝ) + 1 - u) ^ 2 / 2) * g (m : ℝ) + ((u - (m : ℝ)) ^ 2 / 2) * g ((m : ℝ) + 1)
      have hL : ∀ u ∈ uIcc (m : ℝ) ((m : ℝ) + 1), HasDerivAt L (sec u) u := fun u _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ -(((m : ℝ) + 1 - t) ^ 2 / 2) * g (m : ℝ))
            (((m : ℝ) + 1 - u) * g (m : ℝ)) u := by
          have ht : HasDerivAt (fun t : ℝ ↦ (m : ℝ) + 1 - t) (-1) u := by
            simpa using (hasDerivAt_id' u).const_sub ((m : ℝ) + 1)
          refine ((((ht.pow 2).div_const 2).neg).mul_const (g (m : ℝ))).congr_deriv ?_; ring
        have h2 : HasDerivAt (fun t : ℝ ↦ ((t - (m : ℝ)) ^ 2 / 2) * g ((m : ℝ) + 1))
            ((u - (m : ℝ)) * g ((m : ℝ) + 1)) u := by
          have ht : HasDerivAt (fun t : ℝ ↦ t - (m : ℝ)) 1 u := by
            simpa using (hasDerivAt_id' u).sub_const (m : ℝ)
          refine (((ht.pow 2).div_const 2).mul_const (g ((m : ℝ) + 1))).congr_deriv ?_; ring
        exact h1.fun_add h2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hL (hsec_cont.intervalIntegrable _ _)]
      dsimp only [L]; ring
    exact hmono.trans_eq hlin
  have hint_exact : ∫ u in (0 : ℝ)..x, g u = π / 8 * x ^ 2 := by
    have hcongr : ∫ u in (0 : ℝ)..x, g u = ∫ u in (0 : ℝ)..x, realBesselPhase u x := by
      refine intervalIntegral.integral_congr fun u hu ↦ ?_
      rw [uIcc_of_le hx.le] at hu
      simp [g, realBesselPhase, hu.1, hu.2]
    rw [hcongr, besselPhase_integral hx.le]; ring
  set N : ℕ := Nat.floor x
  have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hzero_tail : ∫ u in x..((N : ℝ) + 1), g u = 0 := by
    have heq : ∫ u in x..((N : ℝ) + 1), g u = ∫ _ in x..((N : ℝ) + 1), (0 : ℝ) := by
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards with u hu
      rw [uIoc_of_le hx_lt.le] at hu
      simp [g, not_le.mpr hu.1]
    rw [heq, intervalIntegral.integral_zero]
  have hint_full : ∫ u in (0 : ℝ)..((N : ℝ) + 1), g u = π / 8 * x ^ 2 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hg_cont.intervalIntegrable 0 x)
      (hg_cont.intervalIntegrable x ((N : ℝ) + 1)), hint_exact, hzero_tail, add_zero]
  have hsum_int : ∫ u in (0 : ℝ)..((N : ℝ) + 1), g u =
      ∑ m ∈ Finset.range (N + 1), ∫ u in (m : ℝ)..((m : ℝ) + 1), g u := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (a := fun k : ℕ ↦ (k : ℝ)) (f := g) (n := N + 1)
      (fun k _ ↦ hg_cont.intervalIntegrable _ _)
    simpa [Nat.cast_add, Nat.cast_one] using h.symm
  have hsum_trap : ∑ m ∈ Finset.range (N + 1), (g (m : ℝ) + g ((m : ℝ) + 1)) / 2 =
      g 0 / 2 + (∑ n ∈ Finset.Icc 1 N, g (n : ℝ)) + g ((N : ℝ) + 1) / 2 := by
    clear hx_lt hzero_tail hint_full hsum_int htrap hg'_mono hg_hasDeriv hg_deriv_x
      hg_deriv_gt hg_deriv_lt hg_cont hint_exact
    induction N with
    | zero => simp; ring
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
        Finset.sum_insert (by simp)]
      push_cast; ring
  have hg0 : g 0 = x := by simp [g, hx.le, sqrt_sq hx.le]
  have hgN1 : g ((N : ℝ) + 1) = 0 := by simp [g, not_le.mpr hx_lt]
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, g (n : ℝ) = ∑ n ∈ Finset.Icc 1 N, besselPhase n x := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnx : (n : ℝ) ≤ x :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hn).2) (Nat.floor_le hx.le)
    rw [besselPhase_of_ge hnx]
    simp [g, hnx]
  have hle_sum : π / 8 * x ^ 2 ≤
      ∑ m ∈ Finset.range (N + 1), (g (m : ℝ) + g ((m : ℝ) + 1)) / 2 := by
    rw [← hint_full, hsum_int]
    exact Finset.sum_le_sum fun m _ ↦ htrap m
  rw [hsum_trap, hg0, hgN1, hsum_eq] at hle_sum
  linarith

/-! ### Order-0 derivative zero upper bound -/

private lemma besselJ_zero_five_halves_neg : besselJ 0 (5 / 2) < 0 := by
  have hred : besselJ 0 (5 / 2) = besselJReduced 0 ((5 / 2 : ℝ) ^ 2) := by
    have h := besselJ_natCast_eq_pow_mul_besselJReduced 0 (5 / 2)
    simpa using h
  rw [hred]
  let w : ℝ := (5 / 4 : ℝ) ^ 2
  let t : ℕ → ℝ := fun k ↦ (-w) ^ k / ((k.factorial : ℝ) ^ 2)
  have hsum : HasSum t (besselJReduced 0 ((5 / 2 : ℝ) ^ 2)) := by
    have h := Complex.hasSum_regularizedHGFun_zero_singleton_ofReal_re (1 : ℝ) (-w)
    have heq : (Complex.regularizedHGFun 0 {((1 : ℝ) : ℂ)} ((-w : ℝ) : ℂ)).re =
        besselJReduced 0 ((5 / 2 : ℝ) ^ 2) := by
      rw [besselJReduced_def]; congr 2
      · simp
      · dsimp only [w]; push_cast; ring
    rw [heq] at h
    refine h.congr_fun fun k ↦ ?_
    dsimp only [t]
    rw [show (1 : ℝ) + (k : ℝ) = (k : ℝ) + 1 by ring, Gamma_nat_eq_factorial, sq]
  have hsplit : ∑' k : ℕ, t k = (∑ k ∈ Finset.range 5, t k) + ∑' k : ℕ, t (k + 5) :=
    (hsum.summable.sum_add_tsum_nat_add 5).symm
  have hsum5 : ∑ k ∈ Finset.range 5, t k < 0 := by
    have h0 : (0 : ℕ).factorial = 1 := rfl
    have h1 : (1 : ℕ).factorial = 1 := rfl
    have h2 : (2 : ℕ).factorial = 2 := rfl
    have h3 : (3 : ℕ).factorial = 6 := rfl
    have h4 : (4 : ℕ).factorial = 24 := rfl
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero]
    dsimp only [t, w]
    rw [h0, h1, h2, h3, h4]
    norm_num
  have htail_nonpos : ∑' k : ℕ, t (k + 5) ≤ 0 := by
    let u : ℕ → ℝ := fun k ↦ t (k + 5)
    have hs5 : Summable u := (summable_nat_add_iff 5).mpr hsum.summable
    have hse : Summable (fun k : ℕ ↦ u (2 * k)) :=
      hs5.comp_injective (mul_right_injective₀ two_ne_zero)
    have hso : Summable (fun k : ℕ ↦ u (2 * k + 1)) :=
      hs5.comp_injective fun _ _ h ↦ by omega
    change ∑' k : ℕ, u k ≤ 0
    rw [← tsum_even_add_odd hse hso, ← hse.tsum_add hso]
    refine tsum_nonpos fun k ↦ ?_
    have hpair : u (2 * k) + u (2 * k + 1) =
        -(w ^ (2 * k + 5) / (((2 * k + 5).factorial : ℝ) ^ 2)) *
          (1 - w / ((2 * (k : ℝ) + 6) ^ 2)) := by
      dsimp only [u, t]
      have hodd : (-w) ^ (2 * k + 5) = -(w ^ (2 * k + 5)) := by
        rw [show (-w) = (-1 : ℝ) * w by ring, mul_pow,
          show (-1 : ℝ) ^ (2 * k + 5) = -1 by
            rw [pow_add, pow_mul]; norm_num]
        ring
      have heven : (-w) ^ (2 * k + 1 + 5) = w ^ (2 * k + 5) * w := by
        rw [show 2 * k + 1 + 5 = (2 * k + 5) + 1 by omega, pow_succ, hodd]; ring
      have hfac : (((2 * k + 1 + 5).factorial : ℝ)) =
          (2 * (k : ℝ) + 6) * (((2 * k + 5).factorial : ℝ)) := by
        rw [show 2 * k + 1 + 5 = (2 * k + 5) + 1 by omega, Nat.factorial_succ]
        push_cast; ring
      have hfne : (((2 * k + 5).factorial : ℝ)) ≠ 0 := by positivity
      have h6ne : (2 * (k : ℝ) + 6) ≠ 0 := by positivity
      rw [hodd, heven, hfac]
      field_simp [hfne, h6ne]
      ring
    rw [hpair]
    have h1 : 0 ≤ w ^ (2 * k + 5) / (((2 * k + 5).factorial : ℝ) ^ 2) := by
      dsimp only [w]; positivity
    have h2 : 0 ≤ 1 - w / ((2 * (k : ℝ) + 6) ^ 2) := by
      rw [sub_nonneg, div_le_one (by positivity)]
      dsimp only [w]
      nlinarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  rw [← hsum.tsum_eq, hsplit]
  linarith

private lemma besselJNatZero_zero_one_lt_five_halves : besselJNatZero 0 1 < 5 / 2 := by
  have hJ0 : besselJ ((0 : ℕ) : ℝ) 0 = 1 := by
    rw [besselJ_natCast_eq_pow_mul_besselJReduced]; simp
  have hJ5 : besselJ ((0 : ℕ) : ℝ) (5 / 2) < 0 := by
    simpa using besselJ_zero_five_halves_neg
  obtain ⟨c, hc, hzc⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 5 / 2)
    (continuous_besselJ_natCast 0).continuousOn ⟨hJ5.le, by linarith⟩
  have hc_pos : 0 < c := lt_of_le_of_ne hc.1 fun h ↦ by subst h; linarith
  have hc_lt : c < 5 / 2 := lt_of_le_of_ne hc.2 fun h ↦ by subst h; linarith
  have hle : besselJNatZero 0 1 ≤ c := by
    rw [besselJNatZero_succ, besselJNatZero_zero]
    exact csInf_le ⟨0, fun _ hy ↦ hy.1.le⟩ ⟨hc_pos, hzc⟩
  exact hle.trans_lt hc_lt

private lemma besselJNatZero_zero_succ_lt_add_pi {m : ℕ} (hm : 1 ≤ m) :
    besselJNatZero 0 (m + 1) < besselJNatZero 0 m + π := by
  set a : ℝ := besselJNatZero 0 m
  set b : ℝ := besselJNatZero 0 (m + 1)
  have ha : 0 < a := besselJNatZero_pos 0 hm
  have hab : a < b := strictMono_besselJNatZero 0 (Nat.lt_succ_self m)
  have hza : besselJ 0 a = 0 := by simpa using besselJ_besselJNatZero 0 hm
  have hne : ∀ r ∈ Ioo a b, besselJ 0 r ≠ 0 := fun r hr h0 ↦ by
    have hle : b ≤ r := by
      dsimp only [b]; rw [besselJNatZero_succ]
      exact csInf_le ⟨a, fun _ hy ↦ hy.1.le⟩ ⟨hr.1, by simpa using h0⟩
    linarith [hr.2]
  by_contra! hge
  have hmid_ne : besselJ 0 (a + π / 2) ≠ 0 :=
    hne _ ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  let σ : ℝ := if 0 < besselJ 0 (a + π / 2) then 1 else -1
  have hσ_ne : σ ≠ 0 := by dsimp only [σ]; split_ifs <;> norm_num
  have hmid_pos : 0 < σ * besselJ 0 (a + π / 2) := by
    dsimp only [σ]; split_ifs with h
    · simpa using h
    · linarith [lt_of_le_of_ne (not_lt.mp h) hmid_ne]
  have hσ_pos : ∀ r ∈ Ioo a (a + π), 0 < σ * besselJ 0 r := fun r hr ↦ by
    by_contra! hr_le
    have hcont : ContinuousOn (fun y : ℝ ↦ σ * besselJ 0 y) (Ioo a (a + π)) :=
      (continuous_const.mul (by simpa using continuous_besselJ_natCast 0)).continuousOn
    obtain ⟨c, hc, hc0⟩ := isPreconnected_Ioo.intermediate_value hr
      ⟨by linarith [pi_pos], by linarith [pi_pos]⟩ hcont ⟨hr_le, hmid_pos.le⟩
    exact hne c ⟨hc.1, hc.2.trans_le hge⟩ ((mul_eq_zero.mp hc0).resolve_left hσ_ne)
  have hσ_nn : ∀ r ∈ Icc a (a + π), 0 ≤ σ * besselJ 0 r := fun r hr ↦ by
    rcases eq_or_lt_of_le hr.1 with rfl | h1
    · simp [hza]
    · rcases eq_or_lt_of_le hr.2 with rfl | h2
      · have hcont : Continuous fun y : ℝ ↦ σ * besselJ 0 y :=
          continuous_const.mul (by simpa using continuous_besselJ_natCast 0)
        have htend : Tendsto (fun y : ℝ ↦ σ * besselJ 0 y) (𝓝[<] (a + π))
            (𝓝 (σ * besselJ 0 (a + π))) :=
          (hcont.continuousAt (x := a + π)).tendsto.mono_left nhdsWithin_le_nhds
        refine ge_of_tendsto htend ?_
        filter_upwards [Ioo_mem_nhdsLT (by linarith [pi_pos] : a < a + π)] with y hy
        exact (hσ_pos y hy).le
      · exact (hσ_pos r ⟨h1, h2⟩).le
  let W : ℝ → ℝ := fun y ↦ σ *
    ((1 / (2 * √y) * besselJ 0 y + √y * deriv (besselJ 0) y) * sin (y - a) -
      (√y * besselJ 0 y) * cos (y - a))
  let W' : ℝ → ℝ := fun y ↦ -(1 / (4 * y ^ 2)) * √y * (σ * besselJ 0 y) * sin (y - a)
  have hW_deriv : ∀ r ∈ Icc a (a + π), HasDerivAt W (W' r) r := fun r hr ↦ by
    have hr0 : 0 < r := ha.trans_le hr.1
    have hs : √r ≠ 0 := (sqrt_pos.mpr hr0).ne'
    have hJ0_d : HasDerivAt (besselJ 0) (deriv (besselJ 0) r) r := by
      have h := (analyticAt_besselJ_natCast 0 r).differentiableAt.hasDerivAt
      rwa [Nat.cast_zero] at h
    have hdJ0_d : HasDerivAt (deriv (besselJ 0)) (deriv (deriv (besselJ 0)) r) r := by
      have h := (analyticAt_besselJ_natCast 0 r).deriv.differentiableAt.hasDerivAt
      rwa [Nat.cast_zero] at h
    have hu : HasDerivAt (fun y : ℝ ↦ √y * besselJ 0 y)
        (1 / (2 * √r) * besselJ 0 r + √r * deriv (besselJ 0) r) r :=
      (hasDerivAt_sqrt hr0.ne').fun_mul hJ0_d
    have hd_inv : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y)) (-(1 / (4 * r * √r))) r := by
      refine ((((hasDerivAt_sqrt hr0.ne').const_mul 2).inv (mul_ne_zero two_ne_zero hs)
        ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ one_div (2 * √y))).congr_deriv ?_
      field_simp [hr0.ne', hs]; rw [sq_sqrt hr0.le]; ring
    have hu' : HasDerivAt (fun y : ℝ ↦ 1 / (2 * √y) * besselJ 0 y + √y * deriv (besselJ 0) y)
        (-(1 + 1 / (4 * r ^ 2)) * (√r * besselJ 0 r)) r := by
      refine ((hd_inv.fun_mul hJ0_d).fun_add ((hasDerivAt_sqrt hr0.ne').fun_mul hdJ0_d)
        ).congr_deriv ?_
      have ho := sq_mul_deriv_deriv_besselJ_int_add 0 r
      simp only [Int.cast_zero, zero_pow two_ne_zero, sub_zero] at ho
      field_simp [hr0.ne', hs]; rw [sq_sqrt hr0.le]; linear_combination 8 * r * ho
    have hsin : HasDerivAt (fun y : ℝ ↦ sin (y - a)) (cos (r - a)) r := by
      simpa using ((hasDerivAt_id' r).sub_const a).sin
    have hcos : HasDerivAt (fun y : ℝ ↦ cos (y - a)) (-sin (r - a)) r := by
      simpa using ((hasDerivAt_id' r).sub_const a).cos
    refine (((hu'.fun_mul hsin).fun_sub (hu.fun_mul hcos)).const_mul σ).congr_deriv ?_
    dsimp only [W']; ring
  have hW_anti : StrictAntiOn W (Icc a (a + π)) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc a (a + π))
      (fun r hr ↦ (hW_deriv r hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
    rw [interior_Icc] at hr
    rw [(hW_deriv r (Ioo_subset_Icc_self hr)).deriv]
    dsimp only [W']
    have hr0 : 0 < r := ha.trans hr.1
    have hsin : 0 < sin (r - a) := sin_pos_of_pos_of_lt_pi (by linarith [hr.1]) (by linarith [hr.2])
    have hJpos : 0 < σ * besselJ 0 r := hσ_pos r hr
    have hpos : 0 < 1 / (4 * r ^ 2) * √r * (σ * besselJ 0 r) * sin (r - a) := by positivity
    linarith
  have hW_lt : W (a + π) < W a :=
    hW_anti (left_mem_Icc.mpr (by linarith [pi_pos]))
      (right_mem_Icc.mpr (by linarith [pi_pos])) (by linarith [pi_pos])
  have hWa : W a = 0 := by simp [W, hza]
  have hWb : 0 ≤ W (a + π) := by
    have heq : W (a + π) = √(a + π) * (σ * besselJ 0 (a + π)) := by
      dsimp only [W]; rw [add_sub_cancel_left, sin_pi, cos_pi]; ring
    rw [heq]
    exact mul_nonneg (sqrt_nonneg _) (hσ_nn _ (right_mem_Icc.mpr (by linarith [pi_pos])))
  linarith

/-- **Order-0 derivative zero upper bound**: for every `k : ℕ`,
`Real.besselJDerivNatZero 0 k < (k + 9 / 5) * π`. -/
theorem besselJDerivNatZero_zero_lt (k : ℕ) :
    besselJDerivNatZero 0 k < ((k : ℝ) + 9 / 5) * π := by
  have hj0 : ∀ m : ℕ, besselJNatZero 0 (m + 1) < 5 / 2 + (m : ℝ) * π := fun m ↦ by
    induction m with
    | zero => simpa using besselJNatZero_zero_one_lt_five_halves
    | succ m ih =>
      have hstep := besselJNatZero_zero_succ_lt_add_pi (m := m + 1) (by omega)
      push_cast; linarith
  have h1 : besselJDerivNatZero 0 k = besselJNatZero 1 (k + 1) :=
    besselJDerivNatZero_zero_eq_besselJNatZero k
  have h2 : besselJNatZero 1 (k + 1) < besselJNatZero 0 (k + 2) :=
    (besselJNatZero_lt_succ_order_lt_succ 0 (Nat.succ_pos k)).2
  have h3 : besselJNatZero 0 (k + 2) < 5 / 2 + ((k + 1 : ℕ) : ℝ) * π := hj0 (k + 1)
  have hpi : (5 / 2 : ℝ) < (4 / 5 : ℝ) * π := by linarith [pi_gt_d2]
  push_cast at h3
  linarith

end Real

end
