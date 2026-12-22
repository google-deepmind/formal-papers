/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
public import PaperLib.NumberTheory.LFunctions.RiemannSiegel
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.LSeries.HardyZ
public import Mathlib.NumberTheory.ZetaValues

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.PSeriesComplex
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.NumberTheory.Bernoulli.Values
import TauCeti.NumberTheory.ZetaValues

/-!
# Arbitrary-Order Euler–Maclaurin Formula for `riemannZeta` and Hardy's `Z`-Function

This module establishes the arbitrary-order Euler–Maclaurin expansion of `riemannZeta s` for
`0 < s.re` (`s ≠ 1`) with an explicit remainder bound, derives explicit Cauchy derivative bounds on
the horizontal line `Im s = 671`, and proves phase-approximation sign criteria for Mathlib's
Hardy `Z`-function `hardyZ t` using `RiemannSiegel.theta`.

## Main declarations

* `Complex.ascPochhammer` — rising factorial `∏ j ∈ range m, (s + j)`.
* `Complex.zetaEMMain` — Euler–Maclaurin main approximation of order `2 r` with cutoff `N`.
* `Complex.norm_riemannZeta_sub_zetaEMMain_le` — explicit remainder bound for `0 < s.re`, `s ≠ 1`.
* `Complex.norm_deriv_riemannZeta_671_left_le`, `Complex.norm_deriv_riemannZeta_671_right_le` —
  explicit bounds on `‖deriv riemannZeta (σ + 671 i)‖` on `[1/2, 1]` and `[1, 2]`.
* `Complex.continuousOn_hardyZ_Ioi`, `Complex.hardyZ_eq_zero_iff` — continuity and zero
  characterization of `hardyZ` on `(0, ∞)`.
* `Complex.stirlingTheta`, `Complex.hardyZ_pos_of_approx`, `Complex.hardyZ_neg_of_approx` —
  sign certification from any approximate phase `θ` within `π / 2 - 5 / t` of Stirling's leading
  term and any complex approximation to `riemannZeta (1/2 + i t)`.
-/

public section

open scoped Real BigOperators Topology Interval
open Complex Filter Set MeasureTheory

namespace Complex

/-! ### Rising Factorial and Periodic Bernoulli Bound -/

/-- Rising factorial `∏ j ∈ range m, (s + j)`. -/
def ascPochhammer (s : ℂ) (m : ℕ) : ℂ :=
  ∏ j ∈ Finset.range m, (s + (j : ℂ))

/-- The `0`-th rising factorial equals `1`. -/
@[simp] theorem ascPochhammer_zero (s : ℂ) : ascPochhammer s 0 = 1 := by
  simp [ascPochhammer]

/-- Recurrence `ascPochhammer s (m + 1) = ascPochhammer s m * (s + m)`. -/
@[simp] theorem ascPochhammer_succ (s : ℂ) (m : ℕ) :
    ascPochhammer s (m + 1) = ascPochhammer s m * (s + (m : ℂ)) := by
  simp [ascPochhammer, Finset.prod_range_succ]

/-- The norm of `ascPochhammer s m` is the product of `‖s + j‖` for `0 ≤ j < m`. -/
theorem norm_ascPochhammer (s : ℂ) (m : ℕ) :
    ‖ascPochhammer s m‖ = ∏ j ∈ Finset.range m, ‖s + (j : ℂ)‖ := by
  simp [ascPochhammer]

/-- On `[0, 1]`, every even-index Bernoulli polynomial satisfies `|B_{2k}(x)| ≤ |B_{2k}|`. -/
theorem abs_bernoulliFun_even_le {k : ℕ} (_hk : k ≠ 0) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |bernoulliFun (2 * k) x| ≤ |(bernoulli (2 * k) : ℝ)| :=
  TauCeti.abs_bernoulliFun_even_le k hx

/-! ### Euler–Maclaurin Main Approximation and Remainder Integrals -/

/-- Order-`2 r` Euler–Maclaurin main approximation to `riemannZeta s` with cutoff `N`. -/
noncomputable def zetaEMMain (r N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
    (N : ℂ) ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
    ∑ k ∈ Finset.Icc 1 r,
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        ascPochhammer s (2 * k - 1) * (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))

/-- Explicit equation lemma for `zetaEMMain`. -/
theorem zetaEMMain_eq (r N : ℕ) (s : ℂ) :
    zetaEMMain r N s =
      (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
        (N : ℂ) ^ (1 - s) / (s - 1) + (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
        ∑ k ∈ Finset.Icc 1 r,
          ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
            ascPochhammer s (2 * k - 1) * (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ))) := by rfl

private noncomputable def emCell (k n : ℕ) (s : ℂ) : ℂ :=
  ∫ u in (0 : ℝ)..1, (bernoulliFun k u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + (k : ℂ)))

private lemma hasDerivAt_shift_cpow {n : ℕ} (hn : 1 ≤ n) (w : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun t : ℝ ↦ (((n : ℝ) + t : ℝ) : ℂ) ^ w)
      (w * (((n : ℝ) + u : ℝ) : ℂ) ^ (w - 1)) u := by
  have hpos : (0 : ℝ) < (n : ℝ) + u := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hslit : (((n : ℝ) + u : ℝ) : ℂ) ∈ slitPlane :=
    Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hpos]))
  have h1 : HasDerivAt (fun z : ℂ ↦ ((n : ℝ) : ℂ) + z) 1 (u : ℂ) :=
    (hasDerivAt_id (u : ℂ)).const_add ((n : ℝ) : ℂ)
  have h2 : HasDerivAt (fun z : ℂ ↦ (((n : ℝ) : ℂ) + z) ^ w)
      (w * (((n : ℝ) : ℂ) + (u : ℂ)) ^ (w - 1) * 1) (u : ℂ) :=
    h1.cpow_const (by simpa [ofReal_add] using hslit)
  have h3 := h2.comp_ofReal
  simpa [Function.comp_def, ofReal_add] using h3

private lemma continuousOn_shift_cpow {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    ContinuousOn (fun t : ℝ ↦ (((n : ℝ) + t : ℝ) : ℂ) ^ w) (uIcc (0 : ℝ) 1) := by
  intro u hu
  rw [uIcc_of_le zero_le_one] at hu
  exact (hasDerivAt_shift_cpow hn w hu.1).continuousAt.continuousWithinAt

private lemma emCell_zero {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 1) :
    emCell 0 n s =
      ((((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s)) := by
  have h1s : (1 : ℂ) - s ≠ 0 := sub_ne_zero.mpr hs.symm
  have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ ↦ (((n : ℝ) + t : ℝ) : ℂ) ^ (1 - s) / (1 - s))
        ((bernoulliFun 0 u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + ((0 : ℕ) : ℂ)))) u := by
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have h := (hasDerivAt_shift_cpow hn (1 - s) hu.1).div_const (1 - s)
    convert h using 1
    simp only [bernoulliFun_zero, ofReal_one, one_mul, Nat.cast_zero, add_zero]
    rw [mul_div_cancel_left₀ _ h1s]
    congr 1; ring
  have hcont : ContinuousOn
      (fun u : ℝ ↦ (bernoulliFun 0 u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + ((0 : ℕ) : ℂ))))
      (uIcc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun 0)).continuousOn.mul
      (continuousOn_shift_cpow hn _)
  rw [emCell, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
  have hcast : (((n : ℝ) + (1 : ℝ) : ℝ) : ℂ) = ((n + 1 : ℕ) : ℂ) := by push_cast; rfl
  have hcast0 : (((n : ℝ) + (0 : ℝ) : ℝ) : ℂ) = (n : ℂ) := by simp
  rw [hcast, hcast0, sub_div]

private lemma emCell_step_zero {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 1) :
    (1 / 2 : ℂ) * ((n : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (-s)) =
      (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) - s * emCell 1 n s := by
  let u : ℝ → ℂ := fun t ↦ (((n : ℝ) + t : ℝ) : ℂ) ^ (-s)
  let u' : ℝ → ℂ := fun t ↦ (-s) * (((n : ℝ) + t : ℝ) : ℂ) ^ (-(s + 1))
  let v : ℝ → ℂ := fun t ↦ (bernoulliFun 1 t : ℂ)
  let v' : ℝ → ℂ := fun t ↦ (bernoulliFun 0 t : ℂ)
  have hu_cont : ContinuousOn u (uIcc (0 : ℝ) 1) := continuousOn_shift_cpow hn (-s)
  have hv_cont : ContinuousOn v (uIcc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun 1)).continuousOn
  have hu_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' t) t := by
    intro t ht
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one, mem_Ioo] at ht
    have h := hasDerivAt_shift_cpow hn (-s) ht.1.le
    convert h using 1
    dsimp [u']; congr 2; ring
  have hv_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' t) t := by
    intro t _
    have h := (hasDerivAt_bernoulliFun 1 t).ofReal_comp
    simpa [v, v'] using h
  have hu'_int : IntervalIntegrable u' volume 0 1 :=
    (continuousOn_const.mul (continuousOn_shift_cpow hn (-(s + 1)))).intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume 0 1 :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun 0)).continuousOn.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hLHS : ∫ t in (0 : ℝ)..1, u t * v' t = emCell 0 n s := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [u, v', mul_comm]
  have hRHS_int : ∫ t in (0 : ℝ)..1, u' t * v t = (-s) * emCell 1 n s := by
    rw [emCell, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [u', v]; push_cast; ring
  rw [hLHS, emCell_zero hn hs, hRHS_int] at hibp
  have hv1 : v 1 = (1 / 2 : ℂ) := by simp [v, bernoulliFun_one]; norm_num
  have hv0 : v 0 = -(1 / 2 : ℂ) := by simp [v, bernoulliFun_one]
  have hu1 : u 1 = ((n + 1 : ℕ) : ℂ) ^ (-s) := by
    simp only [u]; congr 1; push_cast; rfl
  have hu0 : u 0 = (n : ℂ) ^ (-s) := by simp [u]
  rw [hv1, hv0, hu1, hu0] at hibp
  linear_combination -hibp

private lemma emCell_step {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) (s : ℂ) :
    emCell k n s =
      ((bernoulli (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ)) *
        (((n + 1 : ℕ) : ℂ) ^ (-(s + (k : ℂ))) - (n : ℂ) ^ (-(s + (k : ℂ)))) +
      ((s + (k : ℂ)) / ((k + 1 : ℕ) : ℂ)) * emCell (k + 1) n s := by
  let u : ℝ → ℂ := fun t ↦ (((n : ℝ) + t : ℝ) : ℂ) ^ (-(s + (k : ℂ)))
  let u' : ℝ → ℂ := fun t ↦ (-(s + (k : ℂ))) * (((n : ℝ) + t : ℝ) : ℂ) ^ (-(s + ((k + 1 : ℕ) : ℂ)))
  let v : ℝ → ℂ := fun t ↦ ((bernoulliFun (k + 1) t / ((k + 1 : ℕ) : ℝ) : ℝ) : ℂ)
  let v' : ℝ → ℂ := fun t ↦ (bernoulliFun k t : ℂ)
  have hu_cont : ContinuousOn u (uIcc (0 : ℝ) 1) := continuousOn_shift_cpow hn _
  have hv_cont : ContinuousOn v (uIcc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp
      ((continuous_bernoulliFun (k + 1)).div_const _)).continuousOn
  have hu_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt u (u' t) t := by
    intro t ht
    simp only [min_eq_left zero_le_one, max_eq_right zero_le_one, mem_Ioo] at ht
    have h := hasDerivAt_shift_cpow hn (-(s + (k : ℂ))) ht.1.le
    convert h using 1
    dsimp [u']; congr 2; push_cast; ring
  have hv_deriv : ∀ t ∈ Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1), HasDerivAt v (v' t) t := by
    intro t _
    have h := (antideriv_bernoulliFun k t).ofReal_comp
    simpa [v, v'] using h
  have hu'_int : IntervalIntegrable u' volume 0 1 :=
    (continuousOn_const.mul (continuousOn_shift_cpow hn _)).intervalIntegrable
  have hv'_int : IntervalIntegrable v' volume 0 1 :=
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun k)).continuousOn.intervalIntegrable
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    hu_cont hv_cont hu_deriv hv_deriv hu'_int hv'_int
  have hLHS : ∫ t in (0 : ℝ)..1, u t * v' t = emCell k n s := by
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp [u, v', mul_comm]
  have hRHS_int : ∫ t in (0 : ℝ)..1, u' t * v t =
      (-(s + (k : ℂ)) / ((k + 1 : ℕ) : ℂ)) * emCell (k + 1) n s := by
    rw [emCell, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    dsimp [u', v]; push_cast; ring
  have hk1 : k + 1 ≠ 1 := by omega
  have hv1 : v 1 = (bernoulli (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) := by
    simp [v, bernoulliFun_endpoints_eq_of_ne_one hk1, bernoulliFun_eval_zero]
  have hv0 : v 0 = (bernoulli (k + 1) : ℂ) / ((k + 1 : ℕ) : ℂ) := by
    simp [v, bernoulliFun_eval_zero]
  have hu1 : u 1 = ((n + 1 : ℕ) : ℂ) ^ (-(s + (k : ℂ))) := by
    simp only [u]; congr 1; push_cast; rfl
  have hu0 : u 0 = (n : ℂ) ^ (-(s + (k : ℂ))) := by simp [u]
  rw [hLHS, hRHS_int, hv1, hv0, hu1, hu0] at hibp
  linear_combination hibp

private lemma emCell_expand {n : ℕ} (hn : 1 ≤ n) {s : ℂ} (hs : s ≠ 1) (m : ℕ) (hm : 1 ≤ m) :
    (1 / 2 : ℂ) * ((n : ℂ) ^ (-s) + ((n + 1 : ℕ) : ℂ) ^ (-s)) =
      (((n + 1 : ℕ) : ℂ) ^ (1 - s) - (n : ℂ) ^ (1 - s)) / (1 - s) -
      (∑ j ∈ Finset.Ico 1 m,
        ((bernoulli (j + 1) : ℂ) / ((j + 1).factorial : ℂ)) * ascPochhammer s j *
          (((n + 1 : ℕ) : ℂ) ^ (-(s + (j : ℂ))) - (n : ℂ) ^ (-(s + (j : ℂ))))) -
      (ascPochhammer s m / (m.factorial : ℂ)) * emCell m n s := by
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.Ico_self, Finset.sum_empty, sub_zero, ascPochhammer_succ,
      ascPochhammer_zero, one_mul, Nat.factorial_one, Nat.cast_one, div_one, Nat.cast_zero,
      add_zero]
    exact emCell_step_zero hn hs
  | succ m hm ih =>
    rw [ih, emCell_step hm hn s, Finset.sum_Ico_succ_top hm]
    have hfac : ((m + 1).factorial : ℂ) = (m.factorial : ℂ) * ((m + 1 : ℕ) : ℂ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [ascPochhammer_succ, hfac]
    have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hfn : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp
    ring

private lemma emCell_sum_even_eq (r : ℕ) (s : ℂ) (a : ℕ → ℂ) :
    (∑ j ∈ Finset.Ico 1 (2 * r),
        ((bernoulli (j + 1) : ℂ) / ((j + 1).factorial : ℂ)) * ascPochhammer s j * a j) =
      ∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          ascPochhammer s (2 * k - 1) * a (2 * k - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr
    · simp
    · have hIco' : Finset.Ico 1 (2 * (r + 1)) =
          insert (2 * r + 1) (insert (2 * r) (Finset.Ico 1 (2 * r))) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hIcc' : Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hodd : bernoulli (2 * r + 1) = 0 :=
        bernoulli_eq_zero_of_odd ⟨r, rfl⟩ (by omega)
      rw [hIco', Finset.sum_insert (by simp), Finset.sum_insert (by simp),
        hodd, Rat.cast_zero, zero_div, zero_mul, zero_mul, zero_add, ih,
        hIcc', Finset.sum_insert (by simp),
        show 2 * (r + 1) - 1 = 2 * r + 1 by omega, show 2 * (r + 1) = 2 * r + 1 + 1 by omega]

private lemma norm_emCell_even_le {r n : ℕ} (hn : 1 ≤ n) {s : ℂ}
    (hs : 1 - (2 * r : ℝ) < s.re) :
    ‖emCell (2 * r) n s‖ ≤
      |(bernoulli (2 * r) : ℝ)| / (s.re + (2 * r : ℝ) - 1) *
        ((n : ℝ) ^ (-(s.re + (2 * r : ℝ) - 1)) -
          ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (2 * r : ℝ) - 1))) := by
  have hα_pos : 0 < s.re + (2 * r : ℝ) - 1 := by linarith
  have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hint_bd : ∀ u ∈ Ioc (0 : ℝ) 1,
      ‖(bernoulliFun (2 * r) u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + ((2 * r : ℕ) : ℂ)))‖ ≤
        |(bernoulli (2 * r) : ℝ)| * ((n : ℝ) + u) ^ (-(s.re + (2 * r : ℝ))) := by
    intro u hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos (by linarith [hu.1])]
    have hre : (-(s + ((2 * r : ℕ) : ℂ))).re = -(s.re + (2 * r : ℝ)) := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right
      (TauCeti.abs_bernoulliFun_even_le r ⟨hu.1.le, hu.2⟩)
      (Real.rpow_nonneg (by linarith [hu.1]) _)
  have hcont_rhs : ContinuousOn (fun u : ℝ ↦ |(bernoulli (2 * r) : ℝ)| *
      ((n : ℝ) + u) ^ (-(s.re + (2 * r : ℝ)))) (uIcc (0 : ℝ) 1) := by
    refine continuousOn_const.mul ?_
    refine ((continuous_const.add continuous_id).continuousOn).rpow_const fun u hu ↦ Or.inl ?_
    rw [uIcc_of_le zero_le_one] at hu
    simp only [Pi.add_apply, id_eq]
    linarith [hu.1]
  have hnorm_le : ‖emCell (2 * r) n s‖ ≤
      ∫ u in (0 : ℝ)..1, |(bernoulli (2 * r) : ℝ)| * ((n : ℝ) + u) ^ (-(s.re + (2 * r : ℝ))) := by
    rw [emCell]
    exact intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall hint_bd) hcont_rhs.intervalIntegrable
  have heval : ∫ u in (0 : ℝ)..1, ((n : ℝ) + u) ^ (-(s.re + (2 * r : ℝ))) =
      ((n : ℝ) ^ (-(s.re + (2 * r : ℝ) - 1)) -
        ((n + 1 : ℕ) : ℝ) ^ (-(s.re + (2 * r : ℝ) - 1))) / (s.re + (2 * r : ℝ) - 1) := by
    set α : ℝ := s.re + (2 * r : ℝ) - 1
    have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ ↦ -(((n : ℝ) + t) ^ (-α) / α))
          (((n : ℝ) + u) ^ (-(s.re + (2 * r : ℝ)))) u := by
      intro u hu
      rw [uIcc_of_le zero_le_one] at hu
      have hpos : 0 < (n : ℝ) + u := by linarith [hu.1]
      have h1 : HasDerivAt (fun t : ℝ ↦ ((n : ℝ) + t) ^ (-α))
          ((-α) * ((n : ℝ) + u) ^ (-α - 1)) u := by
        simpa using ((hasDerivAt_id u).const_add (n : ℝ)).rpow_const (Or.inl hpos.ne') (p := -α)
      have h2 := (h1.div_const α).neg
      convert h2 using 1
      have hαne : α ≠ 0 := hα_pos.ne'
      rw [show -α - 1 = -(s.re + (2 * r : ℝ)) by dsimp [α]; ring]
      field_simp
    have hcont : ContinuousOn (fun u : ℝ ↦ ((n : ℝ) + u) ^ (-(s.re + (2 * r : ℝ))))
        (uIcc (0 : ℝ) 1) := by
      refine ((continuous_const.add continuous_id).continuousOn).rpow_const fun u hu ↦ Or.inl ?_
      rw [uIcc_of_le zero_le_one] at hu
      simp only [Pi.add_apply, id_eq]
      linarith [hu.1]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have hcast : (n : ℝ) + (1 : ℝ) = ((n + 1 : ℕ) : ℝ) := by push_cast; rfl
    rw [hcast, add_zero]; ring
  rw [intervalIntegral.integral_const_mul, heval] at hnorm_le
  exact hnorm_le.trans_eq (by ring)

private lemma hasSum_telesc_rpow_neg {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    HasSum (fun m : ℕ ↦ ((N + m : ℕ) : ℝ) ^ (-α) - ((N + m + 1 : ℕ) : ℝ) ^ (-α))
      ((N : ℝ) ^ (-α)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ M : ℕ, ∑ m ∈ Finset.range M,
        (((N + m : ℕ) : ℝ) ^ (-α) - ((N + m + 1 : ℕ) : ℝ) ^ (-α)) =
        (N : ℝ) ^ (-α) - ((N + M : ℕ) : ℝ) ^ (-α) := by
      intro M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih, ← Nat.add_assoc]
        ring
    simp_rw [hsum]
    have hadd : Tendsto (fun M : ℕ ↦ N + M) atTop atTop := by
      simpa [add_comm] using tendsto_add_atTop_nat N
    have hlim : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα).comp (tendsto_natCast_atTop_atTop.comp hadd)
    simpa using tendsto_const_nhds.sub hlim
  · intro m
    rw [sub_nonneg]
    have hle : ((N + m : ℕ) : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + m by omega)
    exact Real.rpow_le_rpow_of_nonpos hpos hle (by linarith)

private lemma summable_emCell_even {r N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1 - (2 * r : ℝ) < s.re) :
    Summable (fun m : ℕ ↦ emCell (2 * r) (N + m) s) := by
  set α : ℝ := s.re + (2 * r : ℝ) - 1
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hdom : Summable (fun m : ℕ ↦
      |(bernoulli (2 * r) : ℝ)| / α *
        (((N + m : ℕ) : ℝ) ^ (-α) - ((N + m + 1 : ℕ) : ℝ) ^ (-α))) :=
    (hasSum_telesc_rpow_neg hN hα_pos).summable.mul_left _
  exact Summable.of_norm_bounded hdom fun m ↦ norm_emCell_even_le (by omega) hs

private lemma norm_tsum_emCell_even_le {r N : ℕ} (hN : 1 ≤ N) {s : ℂ}
    (hs : 1 - (2 * r : ℝ) < s.re) :
    ‖∑' m : ℕ, emCell (2 * r) (N + m) s‖ ≤
      |(bernoulli (2 * r) : ℝ)| /
        ((s.re + (2 * r : ℝ) - 1) * (N : ℝ) ^ (s.re + (2 * r : ℝ) - 1)) := by
  set α : ℝ := s.re + (2 * r : ℝ) - 1
  have hα_pos : 0 < α := by dsimp [α]; linarith
  have hdom := (hasSum_telesc_rpow_neg hN hα_pos).mul_left (|(bernoulli (2 * r) : ℝ)| / α)
  have hnorm_sum : Summable (fun m : ℕ ↦ ‖emCell (2 * r) (N + m) s‖) :=
    (summable_emCell_even hN hs).norm
  calc ‖∑' m : ℕ, emCell (2 * r) (N + m) s‖
      ≤ ∑' m : ℕ, ‖emCell (2 * r) (N + m) s‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' m : ℕ, (|(bernoulli (2 * r) : ℝ)| / α *
          (((N + m : ℕ) : ℝ) ^ (-α) - ((N + m + 1 : ℕ) : ℝ) ^ (-α))) :=
        Summable.tsum_le_tsum (fun m ↦ norm_emCell_even_le (by omega) hs) hnorm_sum
          hdom.summable
    _ = |(bernoulli (2 * r) : ℝ)| / α * (N : ℝ) ^ (-α) := hdom.tsum_eq
    _ = |(bernoulli (2 * r) : ℝ)| / (α * (N : ℝ) ^ α) := by
        rw [Real.rpow_neg (by positivity), div_mul_eq_div_div, div_eq_mul_inv, div_eq_mul_inv]

private lemma differentiable_emCell {k n : ℕ} (hn : 1 ≤ n) :
    Differentiable ℂ (fun s : ℂ ↦ emCell k n s) := by
  intro s₀
  let F : ℂ → ℝ → ℂ := fun s u ↦ (bernoulliFun k u : ℂ) * (((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + (k : ℂ)))
  let F' : ℂ → ℝ → ℂ := fun s u ↦
    -(bernoulliFun k u : ℂ) * Complex.log (((n : ℝ) + u : ℝ) : ℂ) *
      (((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + (k : ℂ)))
  have hpos_u : ∀ u ∈ Icc (0 : ℝ) 1, (0 : ℝ) < (n : ℝ) + u := fun u hu ↦ by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [hu.1]
  have hcont_F : ∀ s : ℂ, ContinuousOn (F s) (uIcc (0 : ℝ) 1) := fun s ↦
    (Complex.continuous_ofReal.comp (continuous_bernoulliFun k)).continuousOn.mul
      (continuousOn_shift_cpow hn _)
  have hcont_F' : ContinuousOn (F' s₀) (uIcc (0 : ℝ) 1) := by
    refine ((ContinuousOn.neg
      (Complex.continuous_ofReal.comp (continuous_bernoulliFun k)).continuousOn).mul ?_).mul
      (continuousOn_shift_cpow hn _)
    intro u hu
    rw [uIcc_of_le zero_le_one] at hu
    have hslit : (((n : ℝ) + u : ℝ) : ℂ) ∈ slitPlane :=
      Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hpos_u u hu]))
    have hlog_c : ContinuousAt Complex.log (((n : ℝ) + u : ℝ) : ℂ) :=
      (Complex.hasDerivAt_log hslit).continuousAt
    exact (hlog_c.comp (f := fun t : ℝ ↦ (((n : ℝ) + t : ℝ) : ℂ)) (by fun_prop)).continuousWithinAt
  have hsub : uIoc (0 : ℝ) 1 ⊆ uIcc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one, uIcc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hB_bdd : ∃ B : ℝ, ∀ u ∈ Icc (0 : ℝ) 1, |bernoulliFun k u| ≤ B := by
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_bernoulliFun k).continuousOn
    exact ⟨B, fun u hu ↦ by simpa [Real.norm_eq_abs] using hB u hu⟩
  obtain ⟨B, hB⟩ := hB_bdd
  let C : ℝ := max B 0 * Real.log ((n : ℝ) + 1) * max (((n : ℝ) + 1) ^ (|s₀.re| + 1 + k)) 1
  have hdiff := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (s := Metric.closedBall s₀ 1)
    (F := F) (F' := F') (bound := fun _ ↦ C)
    (Metric.closedBall_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s ↦ ((hcont_F s).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (hcont_F s₀).intervalIntegrable
    ((hcont_F'.mono hsub).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall fun u hu s hs ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      have hu' : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hpos : 0 < (n : ℝ) + u := hpos_u u hu'
      have h1 : (1 : ℝ) ≤ (n : ℝ) + u := by
        have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith [hu.1]
      have hle_n1 : (n : ℝ) + u ≤ (n : ℝ) + 1 := by linarith [hu.2]
      have hsre : |s.re| ≤ |s₀.re| + 1 := by
        have hs' : ‖s - s₀‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hs
        have h1' : |s.re - s₀.re| ≤ 1 := (Complex.abs_re_le_norm (s - s₀)).trans hs'
        have h2' := abs_add_le (s.re - s₀.re) s₀.re
        have h3' : s.re - s₀.re + s₀.re = s.re := by ring
        rw [h3'] at h2'
        linarith
      have hlog_eq : ‖Complex.log (((n : ℝ) + u : ℝ) : ℂ)‖ = Real.log ((n : ℝ) + u) := by
        rw [← Complex.ofReal_log hpos.le, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Real.log_nonneg h1)]
      have hpow_le : ‖(((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + (k : ℂ)))‖ ≤
          max (((n : ℝ) + 1) ^ (|s₀.re| + 1 + k)) 1 := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos]
        have hre : (-(s + (k : ℂ))).re ≤ |s₀.re| + 1 + k := by
          simp only [neg_re, add_re, natCast_re]
          have := neg_abs_le s.re
          linarith
        calc ((n : ℝ) + u) ^ (-(s + (k : ℂ))).re
            ≤ ((n : ℝ) + u) ^ (|s₀.re| + 1 + k) := Real.rpow_le_rpow_of_exponent_le h1 hre
          _ ≤ ((n : ℝ) + 1) ^ (|s₀.re| + 1 + k) :=
              Real.rpow_le_rpow hpos.le hle_n1 (by positivity)
          _ ≤ max _ 1 := le_max_left _ _
      have hlog_le : Real.log ((n : ℝ) + u) ≤ Real.log ((n : ℝ) + 1) :=
        Real.log_le_log hpos hle_n1
      dsimp [F']
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hlog_eq]
      exact mul_le_mul (mul_le_mul ((hB u hu').trans (le_max_left _ _)) hlog_le
        (Real.log_nonneg h1) (le_max_right _ _)) hpow_le (norm_nonneg _)
        (mul_nonneg (le_max_right _ _) (Real.log_nonneg (by linarith))))
    intervalIntegrable_const
    (Eventually.of_forall fun u hu s _ ↦ by
      rw [uIoc_of_le zero_le_one] at hu
      have hpos : (0 : ℝ) < (n : ℝ) + u := hpos_u u ⟨hu.1.le, hu.2⟩
      have hne : (((n : ℝ) + u : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
      have h1 : HasDerivAt (fun w : ℂ ↦ (((n : ℝ) + u : ℝ) : ℂ) ^ (-(w + (k : ℂ))))
          ((((n : ℝ) + u : ℝ) : ℂ) ^ (-(s + (k : ℂ))) *
            Complex.log (((n : ℝ) + u : ℝ) : ℂ) * (-1)) s := by
        have hlin : HasDerivAt (fun w : ℂ ↦ -(w + (k : ℂ))) (-1) s :=
          ((hasDerivAt_id s).add_const (k : ℂ)).neg
        exact hlin.const_cpow (Or.inl hne)
      have h2 := h1.const_mul (bernoulliFun k u : ℂ)
      convert h2 using 1
      dsimp [F']; ring)
  exact hdiff.2.differentiableAt

private lemma riemannZeta_eq_em_of_one_lt_re {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s =
      zetaEMMain r N s -
        (ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
          ∑' m : ℕ, emCell (2 * r) (N + m) s := by
  have hs_ne1 : s ≠ 1 := fun h ↦ by rw [h, one_re] at hs; linarith
  have hzeta_has : HasSum (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
    have hsum : Summable (fun n : ℕ ↦ 1 / ((n : ℂ) + 1) ^ s) := by
      have h := (summable_nat_add_iff 1).mpr (Complex.summable_one_div_nat_cpow.mpr hs)
      simpa [Nat.cast_add] using h
    exact hsum.hasSum
  have hLHS_telesc : ∀ M : ℕ,
      (∑ m ∈ Finset.range M,
          (1 / 2 : ℂ) * (((N + m : ℕ) : ℂ) ^ (-s) + ((N + m + 1 : ℕ) : ℂ) ^ (-s))) =
      (∑ m ∈ Finset.range M, ((N + m : ℕ) : ℂ) ^ (-s)) -
        (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (1 / 2 : ℂ) * ((N + M : ℕ) : ℂ) ^ (-s) := by
    intro M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
      have hcast : ((N + (M + 1) : ℕ) : ℂ) = ((N + M + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast]; ring
  have htelesc_pow : ∀ (w : ℂ) (M : ℕ),
      ∑ m ∈ Finset.range M,
          (((N + m + 1 : ℕ) : ℂ) ^ w - ((N + m : ℕ) : ℂ) ^ w) =
        ((N + M : ℕ) : ℂ) ^ w - (N : ℂ) ^ w := by
    intro w M
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((N + (M + 1) : ℕ) : ℂ) = ((N + M + 1 : ℕ) : ℂ) := by push_cast; ring
      rw [hcast]; ring
  have hpart : ∀ M : ℕ,
      (∑ n ∈ Finset.Ico 1 (N + M), (n : ℂ) ^ (-s)) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
        (1 / 2 : ℂ) * ((N + M : ℕ) : ℂ) ^ (-s) =
      (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
        (((N + M : ℕ) : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) -
      (∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) * ascPochhammer s (2 * k - 1) *
          (((N + M : ℕ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ))) -
            (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ))))) -
      (ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
        ∑ m ∈ Finset.range M, emCell (2 * r) (N + m) s := by
    intro M
    have hsplit : ∑ n ∈ Finset.Ico 1 (N + M), (n : ℂ) ^ (-s) =
        (∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) +
          ∑ m ∈ Finset.range M, ((N + m : ℕ) : ℂ) ^ (-s) := by
      rw [← Finset.sum_Ico_consecutive (f := fun n : ℕ ↦ (n : ℂ) ^ (-s)) hN (Nat.le_add_right N M)]
      congr 1
      exact (Finset.sum_Ico_eq_sum_range (fun n : ℕ ↦ (n : ℂ) ^ (-s)) N (N + M)).trans (by simp)
    have hcell_sum :
        (∑ m ∈ Finset.range M,
            (1 / 2 : ℂ) * (((N + m : ℕ) : ℂ) ^ (-s) + ((N + m + 1 : ℕ) : ℂ) ^ (-s))) =
        (∑ m ∈ Finset.range M,
            ((((N + m + 1 : ℕ) : ℂ) ^ (1 - s) - ((N + m : ℕ) : ℂ) ^ (1 - s)) / (1 - s))) -
        (∑ j ∈ Finset.Ico 1 (2 * r),
            ((bernoulli (j + 1) : ℂ) / ((j + 1).factorial : ℂ)) * ascPochhammer s j *
              (∑ m ∈ Finset.range M,
                (((N + m + 1 : ℕ) : ℂ) ^ (-(s + (j : ℂ))) -
                  ((N + m : ℕ) : ℂ) ^ (-(s + (j : ℂ)))))) -
        (ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
          ∑ m ∈ Finset.range M, emCell (2 * r) (N + m) s := by
      have hpt : ∀ m : ℕ,
          (1 / 2 : ℂ) * (((N + m : ℕ) : ℂ) ^ (-s) + ((N + m + 1 : ℕ) : ℂ) ^ (-s)) =
          ((((N + m + 1 : ℕ) : ℂ) ^ (1 - s) - ((N + m : ℕ) : ℂ) ^ (1 - s)) / (1 - s)) -
          (∑ j ∈ Finset.Ico 1 (2 * r),
            ((bernoulli (j + 1) : ℂ) / ((j + 1).factorial : ℂ)) * ascPochhammer s j *
              (((N + m + 1 : ℕ) : ℂ) ^ (-(s + (j : ℂ))) -
                ((N + m : ℕ) : ℂ) ^ (-(s + (j : ℂ))))) -
          (ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) * emCell (2 * r) (N + m) s :=
        fun m ↦ emCell_expand (by omega) hs_ne1 (2 * r) (by omega)
      simp_rw [hpt]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    have hpole_tel :
        (∑ m ∈ Finset.range M,
            (((N + m + 1 : ℕ) : ℂ) ^ (1 - s) - ((N + m : ℕ) : ℂ) ^ (1 - s)) / (1 - s)) =
          (((N + M : ℕ) : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) := by
      rw [← Finset.sum_div, htelesc_pow]
    simp_rw [htelesc_pow] at hcell_sum
    rw [hpole_tel, emCell_sum_even_eq] at hcell_sum
    rw [hsplit]
    linear_combination hcell_sum - hLHS_telesc M
  have hlim_pow : ∀ w : ℂ, w.re < 0 →
      Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℂ) ^ w) atTop (𝓝 0) := by
    intro w hw
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : ∀ M : ℕ, ‖((N + M : ℕ) : ℂ) ^ w‖ = ((N + M : ℕ) : ℝ) ^ w.re := fun M ↦ by
      have hpos : (0 : ℝ) < ((N + M : ℕ) : ℝ) := by exact_mod_cast (show 0 < N + M by omega)
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpos w
    simp_rw [hnorm]
    have hadd : Tendsto (fun M : ℕ ↦ N + M) atTop atTop := by
      simpa [add_comm] using tendsto_add_atTop_nat N
    have h1 : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hadd
    have h2 := (tendsto_rpow_neg_atTop (show 0 < -w.re by linarith)).comp h1
    simpa [Function.comp_def, neg_neg] using h2
  have hlim_zeta : Tendsto (fun M : ℕ ↦ ∑ n ∈ Finset.Ico 1 (N + M), (n : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    have h1 := hzeta_has.tendsto_sum_nat.comp (tendsto_add_atTop_nat (N - 1))
    refine h1.congr fun M ↦ ?_
    dsimp only [Function.comp_apply]
    have hNM : M + (N - 1) = N + M - 1 := by omega
    rw [hNM, Finset.sum_Ico_eq_sum_range]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [show ((1 + m : ℕ) : ℂ) = (m : ℂ) + 1 by push_cast; ring, one_div, cpow_neg]
  have hlim_LHS : Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.Ico 1 (N + M), (n : ℂ) ^ (-s)) - (1 / 2 : ℂ) * (N : ℂ) ^ (-s) +
        (1 / 2 : ℂ) * ((N + M : ℕ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s - (1 / 2 : ℂ) * (N : ℂ) ^ (-s))) := by
    simpa using (hlim_zeta.sub tendsto_const_nhds).add
      ((hlim_pow (-s) (by simp; linarith)).const_mul (1 / 2 : ℂ))
  have hlim_pole : Tendsto (fun M : ℕ ↦
      (((N + M : ℕ) : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s))
      atTop (𝓝 ((N : ℂ) ^ (1 - s) / (s - 1))) := by
    have h := ((hlim_pow (1 - s) (by simp; linarith)).sub
      (tendsto_const_nhds (x := (N : ℂ) ^ (1 - s)))).div_const (1 - s)
    convert h using 2
    rw [zero_sub, neg_div, ← div_neg, neg_sub]
  have hlim_bern : Tendsto (fun M : ℕ ↦
      ∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) * ascPochhammer s (2 * k - 1) *
          (((N + M : ℕ) : ℂ) ^ (-(s + (2 * k - 1 : ℕ))) -
            (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))))
      atTop (𝓝 (-(∑ k ∈ Finset.Icc 1 r,
        ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) * ascPochhammer s (2 * k - 1) *
          (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))))) := by
    rw [← Finset.sum_neg_distrib]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hre : (-(s + (2 * k - 1 : ℕ))).re < 0 := by
      simp only [neg_re, add_re, natCast_re]
      have : (0 : ℝ) ≤ ((2 * k - 1 : ℕ) : ℝ) := by positivity
      linarith
    have h := ((hlim_pow _ hre).sub
      (tendsto_const_nhds (x := (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))))).const_mul
      (((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) * ascPochhammer s (2 * k - 1))
    simpa using h
  have hlim_rem : Tendsto (fun M : ℕ ↦
      (ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
        ∑ m ∈ Finset.range M, emCell (2 * r) (N + m) s)
      atTop (𝓝 ((ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
        ∑' m : ℕ, emCell (2 * r) (N + m) s)) :=
    ((summable_emCell_even hN (by linarith)).hasSum.tendsto_sum_nat).const_mul _
  have hlim_RHS :=
    ((tendsto_const_nhds (x := ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)).add hlim_pole).sub
      hlim_bern).sub hlim_rem
  have heq := tendsto_nhds_unique (hlim_LHS.congr hpart) hlim_RHS
  rw [zetaEMMain]
  linear_combination heq

private lemma differentiableOn_tsum_emCell_even {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N) :
    DifferentiableOn ℂ (fun s : ℂ ↦ ∑' m : ℕ, emCell (2 * r) (N + m) s) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  let U : Set ℂ := {s : ℂ | 0 < s.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hα_pos : (0 : ℝ) < (2 * r : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hu_sum : Summable (fun m : ℕ ↦ |(bernoulli (2 * r) : ℝ)| / ((2 * r : ℝ) - 1) *
      (((N + m : ℕ) : ℝ) ^ (-((2 * r : ℝ) - 1)) -
        ((N + m + 1 : ℕ) : ℝ) ^ (-((2 * r : ℝ) - 1)))) :=
    (hasSum_telesc_rpow_neg hN hα_pos).summable.mul_left _
  have hdiffU : DifferentiableOn ℂ (fun s : ℂ ↦ ∑' m : ℕ, emCell (2 * r) (N + m) s) U := by
    refine differentiableOn_tsum_of_summable_norm hu_sum
      (fun m ↦ (differentiable_emCell (k := 2 * r) (n := N + m) (by omega)).differentiableOn)
      hU_open fun m s hs ↦ ?_
    have hsre : 0 < s.re := hs
    have hnorm_le : ‖emCell (2 * r) (N + m) s‖ ≤
        ∫ u in (0 : ℝ)..1,
          |(bernoulli (2 * r) : ℝ)| * (((N + m : ℕ) : ℝ) + u) ^ (-(2 * r : ℝ)) := by
      rw [emCell]
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
        (Eventually.of_forall fun u hu ↦ ?_) ?_
      · have h1 : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) + u := by
          have : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + m by omega)
          linarith [hu.1]
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
        have hre : (-(s + ((2 * r : ℕ) : ℂ))).re ≤ -(2 * r : ℝ) := by simp; linarith
        exact mul_le_mul (TauCeti.abs_bernoulliFun_even_le r ⟨hu.1.le, hu.2⟩)
          (Real.rpow_le_rpow_of_exponent_le h1 hre) (by positivity) (abs_nonneg _)
      · refine (continuousOn_const.mul
          (((continuous_const.add continuous_id).continuousOn).rpow_const fun u hu ↦ Or.inl ?_))
          |>.intervalIntegrable
        rw [uIcc_of_le zero_le_one] at hu
        simp only [Pi.add_apply, id_eq]
        have : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + m by omega)
        linarith [hu.1]
    have heval : ∫ u in (0 : ℝ)..1, (((N + m : ℕ) : ℝ) + u) ^ (-(2 * r : ℝ)) =
        (((N + m : ℕ) : ℝ) ^ (-((2 * r : ℝ) - 1)) -
          ((N + m + 1 : ℕ) : ℝ) ^ (-((2 * r : ℝ) - 1))) / ((2 * r : ℝ) - 1) := by
      set α : ℝ := (2 * r : ℝ) - 1
      have hderiv : ∀ u ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun t : ℝ ↦ -((((N + m : ℕ) : ℝ) + t) ^ (-α) / α))
            ((((N + m : ℕ) : ℝ) + u) ^ (-(2 * r : ℝ))) u := by
        intro u hu
        rw [uIcc_of_le zero_le_one] at hu
        have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by
          have : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + m by omega)
          linarith [hu.1]
        have h1 : HasDerivAt (fun t : ℝ ↦ (((N + m : ℕ) : ℝ) + t) ^ (-α))
            ((-α) * (((N + m : ℕ) : ℝ) + u) ^ (-α - 1)) u := by
          simpa using ((hasDerivAt_id u).const_add ((N + m : ℕ) : ℝ)).rpow_const
            (Or.inl hpos.ne') (p := -α)
        convert (h1.div_const α).neg using 1
        have hαne : α ≠ 0 := hα_pos.ne'
        rw [show -α - 1 = -(2 * r : ℝ) by dsimp [α]; ring]
        field_simp
      have hcont : ContinuousOn (fun u : ℝ ↦ (((N + m : ℕ) : ℝ) + u) ^ (-(2 * r : ℝ)))
          (uIcc (0 : ℝ) 1) := by
        refine ((continuous_const.add continuous_id).continuousOn).rpow_const fun u hu ↦ Or.inl ?_
        rw [uIcc_of_le zero_le_one] at hu
        simp only [Pi.add_apply, id_eq]
        have : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + m by omega)
        linarith [hu.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      have hcast : ((N + m : ℕ) : ℝ) + (1 : ℝ) = ((N + m + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast, add_zero]; ring
    rw [intervalIntegral.integral_const_mul, heval] at hnorm_le
    exact hnorm_le.trans_eq (by ring)
  exact hdiffU s₀ hs₀

private lemma isPreconnected_re_pos_diff_one : IsPreconnected ({s : ℂ | 0 < s.re} \ {1}) := by
  let A : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im}
  let B : Set ℂ := {s : ℂ | 1 < s.re}
  let C : Set ℂ := {s : ℂ | 0 < s.re ∧ s.im < 0}
  let D : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}
  have hA : IsPreconnected A := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    simp only [A, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_im, mul_im] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hy.1, hy.2]
    · exact ⟨by nlinarith, by nlinarith⟩
  have hB : IsPreconnected B := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    simp only [B, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using hy
    · nlinarith
  have hC : IsPreconnected C := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    simp only [C, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero, add_im, mul_im] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hy.1, hy.2]
    · exact ⟨by nlinarith, by nlinarith⟩
  have hD : IsPreconnected D := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab ↦ ?_
    simp only [D, mem_ofPred_eq, add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul,
      sub_zero] at hx hy ⊢
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simp [hy.1, hy.2]
    · exact ⟨by nlinarith, by nlinarith⟩
  have hAB : IsPreconnected (A ∪ B) :=
    hA.union ((2 : ℂ) + I) (by simp [A]) (by simp [B]) hB
  have hABC : IsPreconnected ((A ∪ B) ∪ C) :=
    hAB.union ((2 : ℂ) - I) (Or.inr (by simp [B])) (by simp [C]) hC
  have hABCD : IsPreconnected (((A ∪ B) ∪ C) ∪ D) :=
    hABC.union ((1 / 2 : ℂ) + I) (Or.inl (Or.inl (by simp [A]))) (by simp [D]; norm_num) hD
  have heq : (((A ∪ B) ∪ C) ∪ D) = {s : ℂ | 0 < s.re} \ {1} := by
    ext s
    simp only [A, B, C, D, mem_union, mem_ofPred_eq, Set.mem_sdiff, mem_singleton_iff]
    constructor
    · rintro (((⟨hr, hi⟩ | hr) | ⟨hr, hi⟩) | ⟨hr, hlt⟩)
      · exact ⟨hr, fun h ↦ by rw [h, one_im] at hi; linarith⟩
      · exact ⟨by linarith, fun h ↦ by rw [h, one_re] at hr; linarith⟩
      · exact ⟨hr, fun h ↦ by rw [h, one_im] at hi; linarith⟩
      · exact ⟨hr, fun h ↦ by rw [h, one_re] at hlt; linarith⟩
    · rintro ⟨hr, hne⟩
      rcases lt_trichotomy s.im 0 with hi | hi | hi
      · exact Or.inl (Or.inr ⟨hr, hi⟩)
      · rcases lt_trichotomy s.re 1 with hlt | heq1 | hgt
        · exact Or.inr ⟨hr, hlt⟩
        · exact absurd (Complex.ext (by simp [heq1]) (by simp [hi])) hne
        · exact Or.inl (Or.inl (Or.inr hgt))
      · exact Or.inl (Or.inl (Or.inl ⟨hr, hi⟩))
  rwa [← heq]

private lemma differentiable_ascPochhammer (m : ℕ) :
    Differentiable ℂ (fun s : ℂ ↦ ascPochhammer s m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hfun : (fun s : ℂ ↦ ascPochhammer s (m + 1)) =
        fun s : ℂ ↦ ascPochhammer s m * (s + (m : ℂ)) :=
      funext fun s ↦ ascPochhammer_succ s m
    rw [hfun]
    exact ih.fun_mul (differentiable_id.add_const _)

private lemma differentiableOn_zetaEMMain {r N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (zetaEMMain r N) ({s : ℂ | 0 < s.re} \ {1}) := by
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  let U : Set ℂ := {s : ℂ | 0 < s.re} \ {1}
  have h1 : DifferentiableOn ℂ (fun s : ℂ ↦ ∑ n ∈ Finset.Ico 1 N, (n : ℂ) ^ (-s)) U := by
    refine DifferentiableOn.fun_sum fun n hn ↦ ?_
    have hn0 : (n : ℂ) ≠ 0 := by
      rw [Finset.mem_Ico] at hn
      exact_mod_cast (show n ≠ 0 by omega)
    exact (differentiable_id.neg.const_cpow (Or.inl hn0)).differentiableOn
  have h2 : DifferentiableOn ℂ (fun s : ℂ ↦ (N : ℂ) ^ (1 - s) / (s - 1)) U := by
    refine ((differentiable_const (1 : ℂ) |>.sub differentiable_id).const_cpow
      (Or.inl hN0)).differentiableOn.div (differentiable_id.sub_const 1).differentiableOn
      fun s hs ↦ sub_ne_zero.mpr hs.2
  have h3 : DifferentiableOn ℂ (fun s : ℂ ↦ (1 / 2 : ℂ) * (N : ℂ) ^ (-s)) U :=
    ((differentiable_id.neg.const_cpow (Or.inl hN0)).const_mul _).differentiableOn
  have h4 : DifferentiableOn ℂ (fun s : ℂ ↦ ∑ k ∈ Finset.Icc 1 r,
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        ascPochhammer s (2 * k - 1) * (N : ℂ) ^ (-(s + (2 * k - 1 : ℕ)))) U := by
    refine DifferentiableOn.fun_sum fun k _ ↦ ?_
    exact (((differentiable_ascPochhammer _).const_mul _).mul
      ((differentiable_id.add_const _).neg.const_cpow (Or.inl hN0))).differentiableOn
  exact ((h1.add h2).add h3).add h4

private lemma riemannZeta_eq_em {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      zetaEMMain r N s -
        (ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
          ∑' m : ℕ, emCell (2 * r) (N + m) s := by
  let U : Set ℂ := {s : ℂ | 0 < s.re} \ {1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  let g : ℂ → ℂ := fun z ↦ zetaEMMain r N z -
    (ascPochhammer z (2 * r) / ((2 * r).factorial : ℂ)) *
      ∑' m : ℕ, emCell (2 * r) (N + m) z
  have hζ_an : AnalyticOnNhd ℂ riemannZeta U :=
    DifferentiableOn.analyticOnNhd
      (fun z hz ↦ (differentiableAt_riemannZeta hz.2).differentiableWithinAt) hU_open
  have hg_diff : DifferentiableOn ℂ g U :=
    (differentiableOn_zetaEMMain hN).sub
      (((differentiable_ascPochhammer (2 * r)).div_const _).differentiableOn.mul
        ((differentiableOn_tsum_emCell_even hr hN).mono sdiff_subset))
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU_open
  have h2U : (2 : ℂ) ∈ U := ⟨by simp, by norm_num⟩
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] g := by
    have hopen : IsOpen {z : ℂ | 1 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (1 : ℝ) < (2 : ℂ).re)] with z hz
    exact riemannZeta_eq_em_of_one_lt_re hr hN hz
  exact hζ_an.eqOn_of_preconnected_of_eventuallyEq hg_an isPreconnected_re_pos_diff_one h2U hev
    ⟨hs, hs1⟩

/-- Explicit order-`2 r` Euler–Maclaurin error bound for `riemannZeta s` (`0 < s.re`, `s ≠ 1`). -/
theorem norm_riemannZeta_sub_zetaEMMain_le {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) :
    ‖riemannZeta s - zetaEMMain r N s‖ ≤
      |(bernoulli (2 * r) : ℝ)| / ((2 * r).factorial : ℝ) * ‖ascPochhammer s (2 * r)‖ /
        ((s.re + (2 * r : ℝ) - 1) * (N : ℝ) ^ (s.re + (2 * r : ℝ) - 1)) := by
  have heq := riemannZeta_eq_em hr hN hs hs1
  have hsub : riemannZeta s - zetaEMMain r N s =
      -(ascPochhammer s (2 * r) / ((2 * r).factorial : ℂ)) *
        ∑' m : ℕ, emCell (2 * r) (N + m) s := by
    linear_combination heq
  rw [hsub, norm_mul, norm_neg, norm_div, Complex.norm_natCast]
  have hr_ge : 1 - (2 * r : ℝ) < s.re := by
    have : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hrem := norm_tsum_emCell_even_le hN hr_ge
  have h1 := mul_le_mul_of_nonneg_left hrem
    (div_nonneg (norm_nonneg (ascPochhammer s (2 * r))) (Nat.cast_nonneg ((2 * r).factorial)))
  exact h1.trans_eq (by ring)

/-! ### Explicit Even Bernoulli Numbers and Cauchy Derivative Bounds on `Im s = 671` -/

/-- Explicit evaluation of the fourth Bernoulli number `B_4 = -1 / 30`. -/
theorem bernoulli_four_eq : bernoulli 4 = -1 / 30 := by
  rw [bernoulli_four]; norm_num

/-- Explicit evaluation of the sixth Bernoulli number `B_6 = 1 / 42`. -/
theorem bernoulli_six_eq : bernoulli 6 = 1 / 42 := by
  rw [bernoulli_six]; norm_num

/-- Explicit evaluation of the eighth Bernoulli number `B_8 = -1 / 30`. -/
theorem bernoulli_eight_eq : bernoulli 8 = -1 / 30 := by
  rw [TauCeti.bernoulli_eight]; norm_num

/-- Explicit evaluation of the tenth Bernoulli number `B_10 = 5 / 66`. -/
theorem bernoulli_ten_eq : bernoulli 10 = 5 / 66 :=
  TauCeti.bernoulli_ten

private lemma sum_rpow_neg_le_integral {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∑ n ∈ Finset.Ico 1 N, (n : ℝ) ^ (-α) ≤
      1 + ((N : ℝ) ^ (1 - α) - 1) / (1 - α) := by
  rcases eq_or_lt_of_le hN with rfl | hgt
  · simp
  · have hstep : ∀ n : ℕ, 2 ≤ n →
        (n : ℝ) ^ (-α) ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-α) := by
      intro n hn
      have hpos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
      have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
      have hdiff : (n : ℝ) - ((n - 1 : ℕ) : ℝ) = 1 := by
        have h1 : (n - 1 : ℕ) + 1 = n := by omega
        have h2 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast h1
        linarith
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-α)) (uIcc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := by
        refine ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_
        rw [uIcc_of_le hle] at hx; linarith [hx.1]
      calc (n : ℝ) ^ (-α) = ∫ _x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), (n : ℝ) ^ (-α) := by
            simp [hdiff]
        _ ≤ ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-α) := by
            refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
              hcont.intervalIntegrable fun x hx ↦ ?_
            exact Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) hx.2 (by linarith)
    have hint_all : ∑ n ∈ Finset.Ico 2 N, ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-α) =
        ∫ x in (1 : ℝ)..(N - 1 : ℕ), x ^ (-α) := by
      have hsum_range : ∀ M : ℕ, 1 ≤ M →
          ∑ n ∈ Finset.Ico 2 (M + 1), ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-α) =
            ∫ x in (1 : ℝ)..(M : ℝ), x ^ (-α) := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ M hM ih =>
          rw [Finset.sum_Ico_succ_top (by omega), ih, Nat.add_sub_cancel]
          have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-α)) (Icc (1 : ℝ) ((M + 1 : ℕ) : ℝ)) :=
            ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])
          have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
          have hMM : (M : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ M
          exact intervalIntegral.integral_add_adjacent_intervals
            (hcont.mono (by rw [uIcc_of_le hM1]; exact Icc_subset_Icc_right hMM)).intervalIntegrable
            (hcont.mono (by rw [uIcc_of_le hMM]; exact Icc_subset_Icc_left hM1)).intervalIntegrable
      have hNm1 : N = (N - 1) + 1 := by omega
      have hsub := hsum_range (N - 1) (by omega)
      rwa [← hNm1] at hsub
    have hIco_eq : Finset.Ico 1 N = insert 1 (Finset.Ico 2 N) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have heval : ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-α) = ((N : ℝ) ^ (1 - α) - 1) / (1 - α) := by
      have h1N : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hderiv : ∀ x ∈ uIcc (1 : ℝ) (N : ℝ),
          HasDerivAt (fun t : ℝ ↦ t ^ (1 - α) / (1 - α)) (x ^ (-α)) x := by
        intro x hx
        rw [uIcc_of_le h1N] at hx
        have hpos : 0 < x := by linarith [hx.1]
        have h1 := ((hasDerivAt_id' x).rpow_const (Or.inl hpos.ne') (p := 1 - α)).div_const (1 - α)
        convert h1 using 1
        have hne : (1 : ℝ) - α ≠ 0 := by linarith
        rw [show (1 : ℝ) - α - 1 = -α by ring]
        field_simp
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-α)) (uIcc (1 : ℝ) (N : ℝ)) := by
        refine ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl ?_
        rw [uIcc_of_le h1N] at hx; linarith [hx.1]
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
      simp [sub_div]
    have hmono_int : ∫ x in (1 : ℝ)..((N - 1 : ℕ) : ℝ), x ^ (-α) ≤
        ∫ x in (1 : ℝ)..(N : ℝ), x ^ (-α) := by
      have h1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N - 1 by omega)
      have h2 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-α)) (Icc (1 : ℝ) (N : ℝ)) :=
        ContinuousOn.rpow_const continuousOn_id fun x hx ↦ Or.inl (by linarith [hx.1])
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((hcont.mono (by rw [uIcc_of_le h1]; exact Icc_subset_Icc_right h2)).intervalIntegrable
          (μ := MeasureTheory.volume))
        ((hcont.mono (by rw [uIcc_of_le h2]; exact Icc_subset_Icc_left h1)).intervalIntegrable
          (μ := MeasureTheory.volume))
      have hnn : 0 ≤ ∫ x in ((N - 1 : ℕ) : ℝ)..(N : ℝ), x ^ (-α) :=
        intervalIntegral.integral_nonneg h2 fun x hx ↦ Real.rpow_nonneg (by linarith [hx.1]) _
      linarith
    rw [hIco_eq, Finset.sum_insert (by simp)]
    have hsum_le : ∑ n ∈ Finset.Ico 2 N, (n : ℝ) ^ (-α) ≤
        ∑ n ∈ Finset.Ico 2 N, ∫ x in ((n - 1 : ℕ) : ℝ)..(n : ℝ), x ^ (-α) :=
      Finset.sum_le_sum fun n hn ↦ hstep n (Finset.mem_Ico.mp hn).1
    simp only [Nat.cast_one, Real.one_rpow]
    linarith

private lemma norm_riemannZeta_le_of_zetaEM5 {w : ℂ} {σ₀ : ℝ}
    (hσ0 : 1 / 4 ≤ σ₀) (hσ1 : σ₀ < 1) (hre : σ₀ ≤ w.re) (him : 670 ≤ w.im) (hnorm : ‖w‖ ≤ 674) :
    ‖riemannZeta w‖ ≤ 1 + ((160 : ℝ) ^ (1 - σ₀) - 1) / (1 - σ₀) + 5 / 2 := by
  have hw_re : 0 < w.re := by linarith
  have hw_ne1 : w ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp at this; linarith
  have hrem := norm_riemannZeta_sub_zetaEMMain_le (r := 5) (N := 160) (by omega) (by omega)
    hw_re hw_ne1
  have htri : ‖riemannZeta w‖ ≤ ‖zetaEMMain 5 160 w‖ + ‖riemannZeta w - zetaEMMain 5 160 w‖ := by
    have := norm_add_le (zetaEMMain 5 160 w) (riemannZeta w - zetaEMMain 5 160 w)
    simpa using this
  have hfin : ‖∑ n ∈ Finset.Ico (1 : ℕ) 160, (n : ℂ) ^ (-w)‖ ≤
      1 + ((160 : ℝ) ^ (1 - σ₀) - 1) / (1 - σ₀) := by
    calc ‖∑ n ∈ Finset.Ico (1 : ℕ) 160, (n : ℂ) ^ (-w)‖
        ≤ ∑ n ∈ Finset.Ico (1 : ℕ) 160, ‖(n : ℂ) ^ (-w)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Ico (1 : ℕ) 160, (n : ℝ) ^ (-σ₀) := by
          refine Finset.sum_le_sum fun n hn ↦ ?_
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Ico.mp hn).1
          rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), neg_re]
          exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
      _ ≤ 1 + ((160 : ℝ) ^ (1 - σ₀) - 1) / (1 - σ₀) :=
          sum_rpow_neg_le_integral (by omega) (by linarith) hσ1
  have h160_neg : (160 : ℝ) ^ (-w.re) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  have h160_1 : (160 : ℝ) ^ (1 - w.re) ≤ 160 := by
    calc (160 : ℝ) ^ (1 - w.re) ≤ (160 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 160 := Real.rpow_one 160
  have hpole : ‖((160 : ℕ) : ℂ) ^ (1 - w) / (w - 1)‖ ≤ 1 / 4 := by
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    have hre1 : (1 - w).re = 1 - w.re := by simp
    have hden : (670 : ℝ) ≤ ‖w - 1‖ := by
      have := Complex.abs_im_le_norm (w - 1)
      have him1 : (w - 1).im = w.im := by simp
      rw [him1, abs_of_pos (by linarith)] at this
      linarith
    rw [hre1, Nat.cast_ofNat]
    calc (160 : ℝ) ^ (1 - w.re) / ‖w - 1‖ ≤ 160 / 670 :=
          div_le_div₀ (by positivity) h160_1 (by norm_num) hden
      _ ≤ 1 / 4 := by norm_num
  have hhalf : ‖(1 / 2 : ℂ) * ((160 : ℕ) : ℂ) ^ (-w)‖ ≤ 1 / 2 := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      neg_re, Nat.cast_ofNat]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]; linarith
  have hpoch : ∀ m : ℕ, m ≤ 10 → ‖ascPochhammer w m‖ ≤ (684 : ℝ) ^ m := by
    intro m hm
    rw [norm_ascPochhammer]
    calc ∏ j ∈ Finset.range m, ‖w + (j : ℂ)‖
        ≤ ∏ _j ∈ Finset.range m, (684 : ℝ) := by
          refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          have hj_le : (j : ℝ) ≤ 10 := by exact_mod_cast (show j ≤ 10 by omega)
          calc ‖w + (j : ℂ)‖ ≤ ‖w‖ + ‖(j : ℂ)‖ := norm_add_le _ _
            _ = ‖w‖ + (j : ℝ) := by simp
            _ ≤ 684 := by linarith
      _ = (684 : ℝ) ^ m := by simp
  have hpow_neg : ∀ d : ℕ, ‖((160 : ℕ) : ℂ) ^ (-(w + (d : ℕ)))‖ ≤ (160 : ℝ) ^ (-(d : ℝ)) := by
    intro d
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Nat.cast_ofNat]
    have hre_le : (-(w + (d : ℕ))).re ≤ -(d : ℝ) := by simp; linarith
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hre_le
  have hB2 : |(bernoulli 2 : ℝ)| = 1 / 6 := by rw [bernoulli_two]; norm_num
  have hB4 : |(bernoulli 4 : ℝ)| = 1 / 30 := by rw [bernoulli_four]; norm_num
  have hB6 : |(bernoulli 6 : ℝ)| = 1 / 42 := by rw [bernoulli_six]; norm_num
  have hB8 : |(bernoulli 8 : ℝ)| = 1 / 30 := by rw [TauCeti.bernoulli_eight]; norm_num
  have hB10 : |(bernoulli 10 : ℝ)| = 5 / 66 := by rw [TauCeti.bernoulli_ten]; norm_num
  have hbern_term : ∀ k ∈ Finset.Icc (1 : ℕ) 5,
      ‖((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
          ascPochhammer w (2 * k - 1) * ((160 : ℕ) : ℂ) ^ (-(w + (2 * k - 1 : ℕ)))‖ ≤
        |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) *
          ((684 : ℝ) ^ (2 * k - 1) / (160 : ℝ) ^ (2 * k - 1)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [norm_mul, norm_mul, norm_div, Complex.norm_ratCast, Complex.norm_natCast]
    have hp1 := hpoch (2 * k - 1) (by omega)
    have hp2 := hpow_neg (2 * k - 1)
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast] at hp2
    have hmul := mul_le_mul hp1 hp2 (norm_nonneg _) (by positivity)
    calc |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) *
          ‖ascPochhammer w (2 * k - 1)‖ * ‖((160 : ℕ) : ℂ) ^ (-(w + (2 * k - 1 : ℕ)))‖
        = |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) *
            (‖ascPochhammer w (2 * k - 1)‖ * ‖((160 : ℕ) : ℂ) ^ (-(w + (2 * k - 1 : ℕ)))‖) := by
          ring
      _ ≤ |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) *
            ((684 : ℝ) ^ (2 * k - 1) * ((160 : ℝ) ^ (2 * k - 1))⁻¹) :=
          mul_le_mul_of_nonneg_left hmul (by positivity)
      _ = _ := by ring
  have hbern : ‖∑ k ∈ Finset.Icc (1 : ℕ) 5,
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        ascPochhammer w (2 * k - 1) * ((160 : ℕ) : ℂ) ^ (-(w + (2 * k - 1 : ℕ)))‖ ≤ 3 / 4 := by
    calc ‖∑ k ∈ Finset.Icc (1 : ℕ) 5, _‖
        ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 5,
            ‖((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
              ascPochhammer w (2 * k - 1) * ((160 : ℕ) : ℂ) ^ (-(w + (2 * k - 1 : ℕ)))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc (1 : ℕ) 5,
            |(bernoulli (2 * k) : ℝ)| / ((2 * k).factorial : ℝ) *
              ((684 : ℝ) ^ (2 * k - 1) / (160 : ℝ) ^ (2 * k - 1)) :=
          Finset.sum_le_sum hbern_term
      _ ≤ 3 / 4 := by
          have hset : Finset.Icc (1 : ℕ) 5 = {1, 2, 3, 4, 5} := by decide
          rw [hset]
          simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton,
            OfNat.one_ne_ofNat, Nat.reduceEqDiff, or_self,
            not_false_eq_true, Finset.sum_singleton]
          norm_num [hB2, hB4, hB6, hB8, hB10, Nat.factorial]
  have hrem_le : ‖riemannZeta w - zetaEMMain 5 160 w‖ ≤ 1 := by
    have hden : (9 : ℝ) * (160 : ℝ) ^ (9 : ℕ) ≤
        (w.re + (2 * (5 : ℕ) : ℝ) - 1) * ((160 : ℕ) : ℝ) ^ (w.re + (2 * (5 : ℕ) : ℝ) - 1) := by
      have h1 : (9 : ℝ) ≤ w.re + (2 * (5 : ℕ) : ℝ) - 1 := by push_cast; linarith
      have h2 : (160 : ℝ) ^ (9 : ℕ) ≤ (160 : ℝ) ^ (w.re + (2 * (5 : ℕ) : ℝ) - 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; linarith)
      exact mul_le_mul h1 h2 (by positivity) (by linarith)
    calc ‖riemannZeta w - zetaEMMain 5 160 w‖
        ≤ |(bernoulli (2 * 5) : ℝ)| / ((2 * 5).factorial : ℝ) * ‖ascPochhammer w (2 * 5)‖ /
            ((w.re + (2 * (5 : ℕ) : ℝ) - 1) * ((160 : ℕ) : ℝ) ^ (w.re + (2 * (5 : ℕ) : ℝ) - 1)) :=
          hrem
      _ ≤ |(bernoulli 10 : ℝ)| / ((10 : ℕ).factorial : ℝ) * (684 : ℝ) ^ 10 /
            ((9 : ℝ) * (160 : ℝ) ^ (9 : ℕ)) :=
          div_le_div₀ (by positivity)
            (mul_le_mul_of_nonneg_left (hpoch 10 le_rfl) (by positivity))
            (by positivity) hden
      _ ≤ 1 := by norm_num [hB10, Nat.factorial]
  have hmain : ‖zetaEMMain 5 160 w‖ ≤
      (1 + ((160 : ℝ) ^ (1 - σ₀) - 1) / (1 - σ₀)) + 1 / 4 + 1 / 2 + 3 / 4 := by
    rw [zetaEMMain]
    set S1 : ℂ := ∑ n ∈ Finset.Ico (1 : ℕ) 160, (n : ℂ) ^ (-w)
    set S2 : ℂ := ((160 : ℕ) : ℂ) ^ (1 - w) / (w - 1)
    set S3 : ℂ := (1 / 2 : ℂ) * ((160 : ℕ) : ℂ) ^ (-w)
    set S4 : ℂ := ∑ k ∈ Finset.Icc (1 : ℕ) 5,
      ((bernoulli (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) *
        ascPochhammer w (2 * k - 1) * ((160 : ℕ) : ℂ) ^ (-(w + (2 * k - 1 : ℕ)))
    have h123 : ‖S1 + S2 + S3‖ ≤ ‖S1‖ + ‖S2‖ + ‖S3‖ := by
      linarith [norm_add_le (S1 + S2) S3, norm_add_le S1 S2]
    have h1234 : ‖S1 + S2 + S3 + S4‖ ≤ ‖S1 + S2 + S3‖ + ‖S4‖ := norm_add_le _ _
    linarith
  linarith

private lemma diffContOnCl_riemannZeta_ball_671 (σ : ℝ) :
    DiffContOnCl ℂ riemannZeta (Metric.ball ((σ : ℂ) + (671 : ℂ) * I) (1 / 4)) := by
  set c : ℂ := (σ : ℂ) + (671 : ℂ) * I
  have hdiff_cl : DifferentiableOn ℂ riemannZeta (Metric.closedBall c (1 / 4)) := by
    intro z hz
    refine (differentiableAt_riemannZeta ?_).differentiableWithinAt
    intro h1
    have him := Complex.abs_im_le_norm (z - c)
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hzim : (z - c).im = z.im - 671 := by simp [c]
    rw [hzim, h1, one_im] at him
    rw [h1] at hz
    linarith [(abs_le.mp (him.trans hz)).1]
  exact ⟨hdiff_cl.mono Metric.ball_subset_closedBall,
    hdiff_cl.continuousOn.mono Metric.closure_ball_subset_closedBall⟩

/-- Explicit derivative bound `‖deriv riemannZeta (σ + 671 i)‖ ≤ 260` on `[1/2, 1]`. -/
theorem norm_deriv_riemannZeta_671_left_le {σ : ℝ} (hσ : σ ∈ Icc (1 / 2 : ℝ) 1) :
    ‖deriv riemannZeta ((σ : ℂ) + (671 : ℂ) * I)‖ ≤ 260 := by
  set c : ℂ := (σ : ℂ) + (671 : ℂ) * I
  have h160 : (160 : ℝ) ^ (3 / 4 : ℝ) ≤ 45 := by
    have hpow : ((160 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) ≤ (45 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  have hbd : ∀ z ∈ Metric.sphere c (1 / 4), ‖riemannZeta z‖ ≤ 65 := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hre_d := (abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hz.le)).1
    have him_d := (abs_le.mp ((Complex.abs_im_le_norm (z - c)).trans hz.le)).1
    have hre : (1 / 4 : ℝ) ≤ z.re := by simp [c] at hre_d; linarith [hσ.1]
    have him : (670 : ℝ) ≤ z.im := by simp [c] at him_d; linarith
    have hnorm : ‖z‖ ≤ 674 := by
      calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 1 / 4 + (|c.re| + |c.im|) := add_le_add hz.le (Complex.norm_le_abs_re_add_abs_im c)
        _ = 1 / 4 + (|σ| + |671|) := by simp [c]
        _ ≤ 674 := by
            rw [abs_of_pos (by linarith [hσ.1]), abs_of_pos (by norm_num : (0 : ℝ) < 671)]
            linarith [hσ.2]
    have h := norm_riemannZeta_le_of_zetaEM5 (σ₀ := 1 / 4) le_rfl (by norm_num) hre him hnorm
    have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [h34] at h
    linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
    (diffContOnCl_riemannZeta_ball_671 σ) hbd
  linarith

/-- Explicit derivative bound `‖deriv riemannZeta (σ + 671 i)‖ ≤ 64` on `[1, 2]`. -/
theorem norm_deriv_riemannZeta_671_right_le {σ : ℝ} (hσ : σ ∈ Icc (1 : ℝ) 2) :
    ‖deriv riemannZeta ((σ : ℂ) + (671 : ℂ) * I)‖ ≤ 64 := by
  set c : ℂ := (σ : ℂ) + (671 : ℂ) * I
  have h160 : (160 : ℝ) ^ (1 / 4 : ℝ) ≤ 4 := by
    have hpow : ((160 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (4 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num) (by norm_num) hpow
  have hbd : ∀ z ∈ Metric.sphere c (1 / 4), ‖riemannZeta z‖ ≤ 16 := by
    intro z hz
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    have hre_d := (abs_le.mp ((Complex.abs_re_le_norm (z - c)).trans hz.le)).1
    have him_d := (abs_le.mp ((Complex.abs_im_le_norm (z - c)).trans hz.le)).1
    have hre : (3 / 4 : ℝ) ≤ z.re := by simp [c] at hre_d; linarith [hσ.1]
    have him : (670 : ℝ) ≤ z.im := by simp [c] at him_d; linarith
    have hnorm : ‖z‖ ≤ 674 := by
      calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 1 / 4 + (|c.re| + |c.im|) := add_le_add hz.le (Complex.norm_le_abs_re_add_abs_im c)
        _ = 1 / 4 + (|σ| + |671|) := by simp [c]
        _ ≤ 674 := by
            rw [abs_of_pos (by linarith [hσ.1]), abs_of_pos (by norm_num : (0 : ℝ) < 671)]
            linarith [hσ.2]
    have h := norm_riemannZeta_le_of_zetaEM5 (σ₀ := 3 / 4) (by norm_num) (by norm_num) hre him hnorm
    have h14 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
    rw [h14] at h
    linarith
  have hcauchy := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by norm_num : (0 : ℝ) < 1 / 4)
    (diffContOnCl_riemannZeta_ball_671 σ) hbd
  linarith

/-! ### Riemann–Siegel Phase and Hardy's `Z`-Function -/

/-- Hardy's `Z`-function is continuous on `(0, ∞)`. -/
theorem continuousOn_hardyZ_Ioi : ContinuousOn hardyZ (Ioi (0 : ℝ)) :=
  _root_.continuous_hardyZ.continuousOn

/-- On `(0, ∞)`, `hardyZ t = 0` iff `zetaEntireCompletion (1/2 + i t) = 0`. -/
theorem hardyZ_eq_zero_iff {t : ℝ} (_ht : 0 < t) :
    hardyZ t = 0 ↔ TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + (t : ℂ) * I) = 0 := by
  rw [TauCeti.LFunctions.zetaEntireCompletion_eq_zero_iff, _root_.hardyZ_eq_zero_iff]
  simp

/-- Exact projection identity: for any real phase `θ` and `t > 0`,
`Re(exp(i θ) ζ(1/2 + i t)) = cos(θ - θ(t)) * hardyZ t`. -/
theorem re_exp_mul_riemannZeta_eq_cos_mul_hardyZ {t : ℝ} (_ht : 0 < t) (θ : ℝ) :
    (Complex.exp (I * (θ : ℂ)) * riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)).re =
      Real.cos (θ - RiemannSiegel.theta t) * hardyZ t := by
  have hprod : Complex.exp (I * (θ : ℂ)) * riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) =
      Complex.exp (I * ((θ - RiemannSiegel.theta t : ℝ) : ℂ)) * (hardyZ t : ℂ) := by
    rw [← RiemannSiegel.exp_I_theta_mul_riemannZeta t, ← mul_assoc, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hprod, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
  congr 1
  rw [mul_comm I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    add_re, Complex.ofReal_re, mul_re, Complex.ofReal_re, Complex.ofReal_im, I_re, I_im]
  ring

/-- Leading Stirling phase approximation `(t / 2) * log (t / (2 π e)) - π / 8`. -/
noncomputable def stirlingTheta (t : ℝ) : ℝ :=
  (t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8

/-- Equation lemma for `stirlingTheta`. -/
theorem stirlingTheta_eq (t : ℝ) :
    stirlingTheta t = (t / 2) * Real.log (t / (2 * Real.pi * Real.exp 1)) - Real.pi / 8 := by rfl

private lemma cos_phase_pos_and_re_diff_le {t θ : ℝ} (z : ℂ) (ht : 9 ≤ t)
    (hθ : |θ - stirlingTheta t| < Real.pi / 2 - 5 / t) :
    0 < Real.cos (θ - RiemannSiegel.theta t) ∧
      |(Complex.exp (I * (θ : ℂ)) * riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)).re -
        (Complex.exp (I * (θ : ℂ)) * z).re| ≤
        ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) - z‖ := by
  have hphase : |θ - RiemannSiegel.theta t| < Real.pi / 2 := by
    have hst : |RiemannSiegel.theta t - stirlingTheta t| ≤ 5 / t :=
      RiemannSiegel.abs_theta_sub_asymp_le (by linarith)
    have htri : |θ - RiemannSiegel.theta t| ≤
        |θ - stirlingTheta t| + |RiemannSiegel.theta t - stirlingTheta t| := by
      have h := abs_sub_le θ (stirlingTheta t) (RiemannSiegel.theta t)
      rwa [abs_sub_comm (stirlingTheta t) (RiemannSiegel.theta t)] at h
    linarith
  refine ⟨Real.cos_pos_of_mem_Ioo (abs_lt.mp hphase), ?_⟩
  have h1 : (Complex.exp (I * (θ : ℂ)) * riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)).re -
      (Complex.exp (I * (θ : ℂ)) * z).re =
      (Complex.exp (I * (θ : ℂ)) * (riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) - z)).re := by
    rw [mul_sub, sub_re]
  rw [h1]
  calc |(Complex.exp (I * (θ : ℂ)) * (riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) - z)).re|
      ≤ ‖Complex.exp (I * (θ : ℂ)) * (riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) - z)‖ :=
        Complex.abs_re_le_norm _
    _ = ‖Complex.exp (I * (θ : ℂ))‖ * ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) - z‖ :=
        norm_mul _ _
    _ = ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) - z‖ := by
        rw [mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Sign certification for `hardyZ t > 0` from any approximate phase `θ` within `π / 2 - 5 / t` of
`stirlingTheta t` and any complex approximation `z` to `riemannZeta (1/2 + i t)`. -/
theorem hardyZ_pos_of_approx {t θ : ℝ} {z : ℂ} (ht : 9 ≤ t)
    (hθ : |θ - stirlingTheta t| < Real.pi / 2 - 5 / t)
    (hz : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) - z‖ <
      (Complex.exp (I * (θ : ℂ)) * z).re) :
    0 < hardyZ t := by
  obtain ⟨hcos_pos, hdiff⟩ := cos_phase_pos_and_re_diff_le z ht hθ
  have hre_pos : 0 < (Complex.exp (I * (θ : ℂ)) * riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)).re := by
    linarith [(abs_le.mp hdiff).1]
  rw [re_exp_mul_riemannZeta_eq_cos_mul_hardyZ (by linarith) θ] at hre_pos
  exact pos_of_mul_pos_right hre_pos hcos_pos.le

/-- Sign certification for `hardyZ t < 0` from any approximate phase `θ` within `π / 2 - 5 / t` of
`stirlingTheta t` and any complex approximation `z` to `riemannZeta (1/2 + i t)`. -/
theorem hardyZ_neg_of_approx {t θ : ℝ} {z : ℂ} (ht : 9 ≤ t)
    (hθ : |θ - stirlingTheta t| < Real.pi / 2 - 5 / t)
    (hz : ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) - z‖ <
      -(Complex.exp (I * (θ : ℂ)) * z).re) :
    hardyZ t < 0 := by
  obtain ⟨hcos_pos, hdiff⟩ := cos_phase_pos_and_re_diff_le z ht hθ
  have hre_neg : (Complex.exp (I * (θ : ℂ)) * riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I)).re < 0 := by
    linarith [(abs_le.mp hdiff).2]
  rw [re_exp_mul_riemannZeta_eq_cos_mul_hardyZ (by linarith) θ] at hre_neg
  nlinarith

end Complex

