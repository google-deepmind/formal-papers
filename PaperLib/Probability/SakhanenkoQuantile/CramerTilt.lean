/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.SakhanenkoQuantile.Defs
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Moments.MGFAnalytic

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import PaperLib.Probability.Concentration.KmtCramerTilt
import PaperLib.Probability.Concentration.KmtQuantileCoupling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# Exponential Tilting, Cumulant Bounds, and Cramér Tail Approximations for Sakhanenko Sums

This module develops exponential tilting, cumulant Taylor bounds, a tilted Berry–Esseen estimate,
and Cramér moderate-deviation relative tail approximations for independent non-i.i.d. sums in the
Sakhanenko moment class `ProbabilityTheory.IsSakhanenkoSum μ 1` (and single-variable summands
satisfying `ProbabilityTheory.HasSakhanenkoCond ν 1`).

## Main declarations

* `ProbabilityTheory.HasSakhanenkoCond.Ioo_subset_interior_integrableExpSet`,
  `ProbabilityTheory.HasSakhanenkoCond.mgf_le_two_of_abs_le_half`: analytic domain of the MGF and
  uniform `[1, 2]` MGF bounds on `|h| ≤ 1 / 2` when `lam = 1`.
* `ProbabilityTheory.HasSakhanenkoCond.abs_deriv_cgf_le`,
  `ProbabilityTheory.HasSakhanenkoCond.abs_iteratedDeriv_three_cgf_le`,
  `ProbabilityTheory.HasSakhanenkoCond.abs_iteratedDeriv_four_cgf_le`,
  `ProbabilityTheory.HasSakhanenkoCond.integral_abs_sub_deriv_cgf_cube_tilted_le`,
  `ProbabilityTheory.HasSakhanenkoCond.abs_iteratedDeriv_two_cgf_sub_le`,
  `ProbabilityTheory.HasSakhanenkoCond.iteratedDeriv_two_cgf_bounds`: single-variable cumulant
  bounds proportional to `∫ x, x ^ 2 ∂ν`.
* `ProbabilityTheory.cgf_finsetSumLaw`, `ProbabilityTheory.tilted_finsetSumLaw`,
  `ProbabilityTheory.iteratedDeriv_cgf_finsetSumLaw`: additivity of the CGF and its derivatives
  and factorization of the tilted law for `finsetSumLaw μ`.
* `ProbabilityTheory.cramer_invert_mean_finsetSumLaw`: solves
  `deriv (cgf id (finsetSumLaw μ)) h = u` for `|u| ≤ (1 / 100) * Bsq`.
* `ProbabilityTheory.tilted_finsetSumLaw_berry_esseen_le`,
  `ProbabilityTheory.finsetSumLaw_berry_esseen_le`: non-i.i.d. tilted and untilted Berry–Esseen
  bounds for `finsetSumLaw μ`.
* `ProbabilityTheory.sakhanenko_cramer_tail_approx_le`,
  `ProbabilityTheory.sakhanenko_cramer_rel_tail_bounds`: Laplace-tilted tail approximation and
  two-sided relative Cramér moderate-deviation bounds for `finsetSumLaw μ` with universal constants.

## References

* Ion Grama, Michael Nussbaum, *A functional Hungarian construction for sums of independent
  random variables*, arXiv:2412.15043 (2002) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### Elementary Calculus and MVT Helpers -/

section Helpers

private lemma abs_sub_le_of_abs_deriv_le {f : ℝ → ℝ} {a C : ℝ} (ha : 0 < a)
    (hdiff : ∀ x ∈ Icc (-a) a, DifferentiableAt ℝ f x)
    (hderiv : ∀ x ∈ Icc (-a) a, |deriv f x| ≤ C) {h : ℝ} (hh : |h| ≤ a) :
    |f h - f 0| ≤ C * |h| := by
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (f := f) (s := Icc (-a) a) (C := C)
    (fun x hx ↦ hdiff x hx)
    (fun x hx ↦ by simpa [Real.norm_eq_abs] using hderiv x hx)
    (convex_Icc (-a) a) ⟨by linarith, ha.le⟩ (abs_le.mp hh)
  simpa [Real.norm_eq_abs, sub_zero] using hmvt

private lemma nonneg_pow_bound_of_deriv_le {g : ℝ → ℝ} {t C : ℝ} (ht : 0 ≤ t) (k : ℕ)
    (hg0 : g 0 = 0) (hgdiff : ∀ x ∈ Icc 0 t, DifferentiableAt ℝ g x)
    (hgderiv : ∀ x ∈ Icc 0 t, deriv g x ≤ C * x ^ k) :
    g t ≤ C / ((k + 1 : ℕ) : ℝ) * t ^ (k + 1) := by
  let φ (x : ℝ) : ℝ := g x - C / ((k + 1 : ℕ) : ℝ) * x ^ (k + 1)
  have hφ_mono : AntitoneOn φ (Icc 0 t) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      (fun x hx ↦ ((hgdiff x hx).sub (by fun_prop)).continuousAt.continuousWithinAt)
      (fun x hx ↦ ((hgdiff x (interior_subset hx)).sub (by fun_prop)).differentiableWithinAt)
      fun x hx ↦ ?_
    have hx' : x ∈ Icc 0 t := interior_subset hx
    have h2' : HasDerivAt (fun y : ℝ ↦ C / ((k + 1 : ℕ) : ℝ) * y ^ (k + 1)) (C * x ^ k) x := by
      have hkpos : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      convert (hasDerivAt_pow (k + 1) x).const_mul (C / ((k + 1 : ℕ) : ℝ)) using 1
      simp only [Nat.add_sub_cancel]; field_simp [hkpos]
    have hd := (hgdiff x hx').hasDerivAt.fun_sub h2'
    change deriv φ x ≤ 0
    rw [hd.deriv]; linarith [hgderiv x hx']
  have hle := hφ_mono (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  dsimp only [φ] at hle
  rw [hg0, zero_pow (Nat.succ_ne_zero k), mul_zero, sub_zero] at hle
  linarith

private lemma abs_le_pow_of_abs_deriv_le {f : ℝ → ℝ} {a C : ℝ} (ha : 0 < a) (k : ℕ)
    (hf0 : f 0 = 0) (hdiff : ∀ x ∈ Icc (-a) a, DifferentiableAt ℝ f x)
    (hderiv : ∀ x ∈ Icc (-a) a, |deriv f x| ≤ C * |x| ^ k) {h : ℝ} (hh : |h| ≤ a) :
    |f h| ≤ C / ((k + 1 : ℕ) : ℝ) * |h| ^ (k + 1) := by
  wlog hh0 : 0 ≤ h generalizing f h
  · have hg := this (f := fun y ↦ f (-y)) (by simp [hf0])
      (fun x hx ↦ (hdiff (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩).comp x (by fun_prop))
      (fun x hx ↦ by
        have hx' : -x ∈ Icc (-a) a := ⟨by linarith [hx.2], by linarith [hx.1]⟩
        have hd := ((hdiff (-x) hx').hasDerivAt.comp x (hasDerivAt_neg x)).deriv
        change deriv (fun y ↦ f (-y)) x = deriv f (-x) * (-1) at hd
        rw [hd, mul_neg_one, abs_neg]
        simpa only [abs_neg] using hderiv (-x) hx')
      (by rwa [abs_neg]) (by linarith)
    simpa [abs_neg] using hg
  have hha : h ≤ a := (abs_le.mp hh).2
  rw [abs_of_nonneg hh0]
  have hup := nonneg_pow_bound_of_deriv_le hh0 k hf0
    (fun x hx ↦ hdiff x ⟨by linarith [hx.1], hx.2.trans hha⟩)
    (fun x hx ↦ (le_abs_self _).trans <|
      (hderiv x ⟨by linarith [hx.1], hx.2.trans hha⟩).trans_eq (by rw [abs_of_nonneg hx.1]))
  have hlo := nonneg_pow_bound_of_deriv_le (g := fun y ↦ -f y) hh0 k (by simp [hf0])
    (fun x hx ↦ (hdiff x ⟨by linarith [hx.1], hx.2.trans hha⟩).neg)
    (fun x hx ↦ by
      have hd := (hdiff x ⟨by linarith [hx.1], hx.2.trans hha⟩).hasDerivAt.neg.deriv
      change deriv (fun y ↦ -f y) x = -deriv f x at hd
      rw [hd]
      exact (neg_le_abs _).trans <|
        (hderiv x ⟨by linarith [hx.1], hx.2.trans hha⟩).trans_eq (by rw [abs_of_nonneg hx.1]))
  exact abs_le.mpr ⟨by linarith, hup⟩

private lemma abs_sub_cube_le (a b : ℝ) : |a - b| ^ 3 ≤ 4 * (|a| ^ 3 + |b| ^ 3) := by
  have h1 : |a - b| ^ 3 ≤ (|a| + |b|) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) (abs_sub a b) 3
  have h2 : 0 ≤ 3 * (|a| + |b|) * (|a| - |b|) ^ 2 := by positivity
  linarith

end Helpers

/-! ### Single-Variable Sakhanenko Cumulants -/

namespace HasSakhanenkoCond

/-- For `HasSakhanenkoCond ν lam`, the open interval `(-lam, lam)` is contained in the interior
of `integrableExpSet id ν`. -/
theorem Ioo_subset_interior_integrableExpSet {ν : Measure ℝ} {lam : ℝ}
    (h : HasSakhanenkoCond ν lam) :
    Ioo (-lam) lam ⊆ interior (integrableExpSet id ν) :=
  interior_maximal (fun _ ht ↦ h.mem_integrableExpSet_of_abs_le (abs_le.mpr ⟨ht.1.le, ht.2.le⟩))
    isOpen_Ioo

/-- Every `t` with `|t| < lam` belongs to `interior (integrableExpSet id ν)`. -/
lemma mem_interior_integrableExpSet_of_abs_lt {ν : Measure ℝ} {lam t : ℝ}
    (h : HasSakhanenkoCond ν lam) (ht : |t| < lam) :
    t ∈ interior (integrableExpSet id ν) :=
  h.Ioo_subset_interior_integrableExpSet (abs_lt.mp ht)

section Normalized

private lemma mem_interior_of_half {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) : t ∈ interior (integrableExpSet id ν) :=
  h.mem_interior_integrableExpSet_of_abs_lt (lt_of_le_of_lt ht (by norm_num))

/-- Under `HasSakhanenkoCond ν 1`, the variance `∫ x, x ^ 2 ∂ν` is at most `1`. -/
lemma integral_sq_le_one {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1) :
    ∫ x, x ^ 2 ∂ν ≤ 1 := by
  have hsqrt := h.mul_sqrt_integral_sq_le_one
  rw [one_mul] at hsqrt
  have hsq : Real.sqrt (∫ x, x ^ 2 ∂ν) ^ 2 = ∫ x, x ^ 2 ∂ν := Real.sq_sqrt h.integral_sq_pos.le
  nlinarith [Real.sqrt_nonneg (∫ x, x ^ 2 ∂ν)]

/-- Under `HasSakhanenkoCond ν 1`, `1 ≤ mgf id ν h ≤ 2` for all `|h| ≤ 1 / 2`. -/
theorem mgf_le_two_of_abs_le_half {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    1 ≤ mgf id ν t ∧ mgf id ν t ≤ 2 := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  have ht1 : |t| ≤ 1 := ht.trans (by norm_num)
  constructor
  · have hlin : Integrable (fun x : ℝ ↦ 1 + t * x) ν :=
      (integrable_const (1 : ℝ)).add (h.integrable_id.const_mul t)
    have hmono := integral_mono hlin (h.integrable_exp_mul ht1)
      (fun x ↦ by linarith [Real.add_one_le_exp (t * x)])
    have hval : ∫ x, (1 + t * x) ∂ν = 1 := by
      rw [integral_add (integrable_const (1 : ℝ)) (h.integrable_id.const_mul t), integral_const,
        probReal_univ, one_smul, integral_const_mul, h.integral_id, mul_zero, add_zero]
    simpa only [mgf, id_eq, hval] using hmono
  · have hmgf_le : mgf id ν t ≤ Real.exp (t ^ 2 * ∫ x, x ^ 2 ∂ν) := by
      simpa only [mgf, id_eq] using h.mgf_le_exp ht1
    have ht_sq : t ^ 2 ≤ 1 / 4 := by
      have : |t| ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) ht 2
      rw [sq_abs] at this; linarith
    have harg : t ^ 2 * ∫ x, x ^ 2 ∂ν ≤ 1 / 4 := by
      calc t ^ 2 * ∫ x, x ^ 2 ∂ν ≤ (1 / 4 : ℝ) * ∫ x, x ^ 2 ∂ν :=
            mul_le_mul_of_nonneg_right ht_sq h.integral_sq_pos.le
        _ ≤ (1 / 4 : ℝ) * 1 := mul_le_mul_of_nonneg_left h.integral_sq_le_one (by norm_num)
        _ = 1 / 4 := mul_one _
    have hexp_q : Real.exp (1 / 4 : ℝ) ≤ 2 := by
      have hneg : (3 / 4 : ℝ) ≤ Real.exp (-(1 / 4 : ℝ)) := by
        linarith [Real.add_one_le_exp (-(1 / 4 : ℝ))]
      rw [Real.exp_neg] at hneg
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 3 / 4) hneg
      rw [inv_inv] at hinv; linarith
    exact hmgf_le.trans ((Real.exp_le_exp.mpr harg).trans hexp_q)

/-- Tilted third absolute moment bound proportional to `∫ x, x ^ 2 ∂ν`. -/
lemma integral_abs_cube_mul_exp_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ∫ x, |x| ^ 3 * Real.exp (t * x) ∂ν ≤ ∫ x, x ^ 2 ∂ν := by
  have hmono : ∫ x, |x| ^ 3 * Real.exp (t * x) ∂ν ≤ ∫ x, |x| ^ 3 * Real.exp (1 * |x|) ∂ν :=
    integral_mono (integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet
      (h.mem_interior_of_half ht) 3) h.integrable_abs_cube_exp fun x ↦
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        calc t * x ≤ |t * x| := le_abs_self _
          _ = |t| * |x| := abs_mul t x
          _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right (ht.trans (by norm_num)) (abs_nonneg x)))
        (pow_nonneg (abs_nonneg x) 3)
  have hm := h.moment_le; rw [one_mul] at hm
  exact hmono.trans hm

/-- Tilted fourth moment bound proportional to `∫ x, x ^ 2 ∂ν`. -/
lemma integral_abs_pow_four_mul_exp_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ∫ x, |x| ^ 4 * Real.exp (t * x) ∂ν ≤ 2 * ∫ x, x ^ 2 ∂ν := by
  have hpt : ∀ x : ℝ, |x| ^ 4 * Real.exp (t * x) ≤ 2 * (|x| ^ 3 * Real.exp (1 * |x|)) := fun x ↦ by
    have hx_le : |x| ≤ 2 * Real.exp ((1 / 2 : ℝ) * |x|) := by
      linarith [Real.add_one_le_exp ((1 / 2 : ℝ) * |x|)]
    have hexp_le : Real.exp (t * x) ≤ Real.exp ((1 / 2 : ℝ) * |x|) := Real.exp_le_exp.mpr (by
      calc t * x ≤ |t * x| := le_abs_self _
        _ = |t| * |x| := abs_mul t x
        _ ≤ (1 / 2 : ℝ) * |x| := mul_le_mul_of_nonneg_right ht (abs_nonneg x))
    calc |x| ^ 4 * Real.exp (t * x) = |x| ^ 3 * (|x| * Real.exp (t * x)) := by ring
      _ ≤ |x| ^ 3 * ((2 * Real.exp ((1 / 2 : ℝ) * |x|)) * Real.exp ((1 / 2 : ℝ) * |x|)) := by
          gcongr
      _ = 2 * (|x| ^ 3 * Real.exp (1 * |x|)) := by
          rw [mul_assoc, ← Real.exp_add, show (1 / 2 : ℝ) * |x| + (1 / 2 : ℝ) * |x| = 1 * |x| by
            ring]
          ring
  have hmono : ∫ x, |x| ^ 4 * Real.exp (t * x) ∂ν ≤ 2 * ∫ x, |x| ^ 3 * Real.exp (1 * |x|) ∂ν := by
    rw [← integral_const_mul]
    exact integral_mono (integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet
      (h.mem_interior_of_half ht) 4) (h.integrable_abs_cube_exp.const_mul 2) hpt
  have hm := h.moment_le; rw [one_mul] at hm
  linarith

/-- Tilted second moment bound proportional to `∫ x, x ^ 2 ∂ν`. -/
lemma integral_sq_mul_exp_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ∫ x, x ^ 2 * Real.exp (t * x) ∂ν ≤ 3 * ∫ x, x ^ 2 ∂ν := by
  have hexp_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
    have hneg : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    rw [Real.exp_neg] at hneg
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hneg
    rw [inv_inv] at hinv; linarith
  have hpt : ∀ x : ℝ,
      x ^ 2 * Real.exp (t * x) ≤ 2 * x ^ 2 + |x| ^ 3 * Real.exp (1 * |x|) := fun x ↦ by
    rcases le_or_gt |x| 1 with hx | hx
    · have hexp_le : Real.exp (t * x) ≤ 2 := by
        have h1 : t * x ≤ 1 / 2 := by
          calc t * x ≤ |t * x| := le_abs_self _
            _ = |t| * |x| := abs_mul t x
            _ ≤ (1 / 2 : ℝ) * 1 := mul_le_mul ht hx (abs_nonneg x) (by norm_num)
            _ = 1 / 2 := mul_one _
        exact (Real.exp_le_exp.mpr h1).trans hexp_half
      have hnn : 0 ≤ |x| ^ 3 * Real.exp (1 * |x|) := by positivity
      nlinarith [sq_nonneg x]
    · have hx23 : x ^ 2 ≤ |x| ^ 3 := by rw [← sq_abs]; nlinarith [sq_nonneg (|x|)]
      have hexp_le : Real.exp (t * x) ≤ Real.exp (1 * |x|) := Real.exp_le_exp.mpr (by
        calc t * x ≤ |t * x| := le_abs_self _
          _ = |t| * |x| := abs_mul t x
          _ ≤ 1 * |x| := mul_le_mul_of_nonneg_right (ht.trans (by norm_num)) (abs_nonneg x))
      have h1 : x ^ 2 * Real.exp (t * x) ≤ |x| ^ 3 * Real.exp (1 * |x|) :=
        mul_le_mul hx23 hexp_le (Real.exp_pos _).le (pow_nonneg (abs_nonneg x) 3)
      nlinarith [sq_nonneg x]
  have hmono : ∫ x, x ^ 2 * Real.exp (t * x) ∂ν ≤
      2 * (∫ x, x ^ 2 ∂ν) + ∫ x, |x| ^ 3 * Real.exp (1 * |x|) ∂ν := by
    calc ∫ x, x ^ 2 * Real.exp (t * x) ∂ν
        ≤ ∫ x, (2 * x ^ 2 + |x| ^ 3 * Real.exp (1 * |x|)) ∂ν :=
          integral_mono (integrable_pow_mul_exp_of_mem_interior_integrableExpSet
            (h.mem_interior_of_half ht) 2)
            ((h.integrable_sq.const_mul 2).add h.integrable_abs_cube_exp) hpt
      _ = 2 * (∫ x, x ^ 2 ∂ν) + ∫ x, |x| ^ 3 * Real.exp (1 * |x|) ∂ν := by
          rw [integral_add (h.integrable_sq.const_mul 2) h.integrable_abs_cube_exp,
            integral_const_mul]
  have hm := h.moment_le; rw [one_mul] at hm
  linarith

/-- First-derivative MGF bound proportional to `|h| * ∫ x, x ^ 2 ∂ν` on `|h| ≤ 1 / 2`. -/
lemma abs_deriv_mgf_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |deriv (mgf id ν) t| ≤ 3 * |t| * ∫ x, x ^ 2 ∂ν := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  have hd0 : deriv (mgf id ν) 0 = 0 := by
    rw [deriv_mgf_zero (h.mem_interior_of_half (by norm_num))]
    simpa [id_eq] using h.integral_id
  have hdiff : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2), DifferentiableAt ℝ (deriv (mgf id ν)) s :=
    fun s hs ↦ by
      rw [← iteratedDeriv_one]
      exact differentiableAt_iteratedDeriv_mgf (h.mem_interior_of_half (abs_le.mpr hs)) 1
  have hderiv_le : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |deriv (deriv (mgf id ν)) s| ≤ 3 * ∫ x, x ^ 2 ∂ν := fun s hs ↦ by
    have hd := hasDerivAt_iteratedDeriv_mgf (h.mem_interior_of_half (abs_le.mpr hs)) 1
    rw [iteratedDeriv_one] at hd
    rw [hd.deriv]
    simp only [id_eq, show (1 + 1 : ℕ) = 2 from rfl]
    rw [abs_of_nonneg (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)]
    exact h.integral_sq_mul_exp_le (abs_le.mpr hs)
  have hmvt := abs_sub_le_of_abs_deriv_le (by norm_num : (0 : ℝ) < 1 / 2) hdiff hderiv_le ht
  rw [hd0, sub_zero] at hmvt
  linarith

/-- First-derivative CGF bound proportional to `|h| * ∫ x, x ^ 2 ∂ν` on `|h| ≤ 1 / 2`. -/
theorem abs_deriv_cgf_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |deriv (cgf id ν) t| ≤ 3 * |t| * ∫ x, x ^ 2 ∂ν := by
  have hmem := h.mem_interior_of_half ht
  have hm := h.mgf_le_two_of_abs_le_half ht
  have hpos : 0 < mgf id ν t := by linarith [hm.1]
  rw [deriv_cgf hmem, ← deriv_mgf hmem, abs_div, abs_of_pos hpos]
  exact (div_le_self (abs_nonneg _) hm.1).trans (h.abs_deriv_mgf_le ht)

private noncomputable def mgfRatio (ν : Measure ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv k (mgf id ν) t / mgf id ν t

private lemma hasDerivAt_mgfRatio {ν : Measure ℝ} [IsProbabilityMeasure ν] {k : ℕ} {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id ν)) :
    HasDerivAt (mgfRatio ν k)
      (mgfRatio ν (k + 1) t - mgfRatio ν k t * mgfRatio ν 1 t) t := by
  have hM_ne : mgf id ν t ≠ 0 :=
    (mgf_pos' (IsProbabilityMeasure.ne_zero ν) (interior_subset ht)).ne'
  have hnum : HasDerivAt (iteratedDeriv k (mgf id ν)) (iteratedDeriv (k + 1) (mgf id ν) t) t := by
    rw [iteratedDeriv_succ]; exact (differentiableAt_iteratedDeriv_mgf ht k).hasDerivAt
  have hden : HasDerivAt (mgf id ν) (iteratedDeriv 1 (mgf id ν) t) t := by
    rw [iteratedDeriv_one]; exact (differentiableAt_mgf ht).hasDerivAt
  refine (hnum.div hden hM_ne).congr_deriv ?_
  dsimp only [mgfRatio]; field_simp [hM_ne]

private lemma iteratedDeriv_three_cgf_eq {ν : Measure ℝ} [IsProbabilityMeasure ν] {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id ν)) :
    iteratedDeriv 3 (cgf id ν) t =
      mgfRatio ν 3 t - 3 * mgfRatio ν 2 t * mgfRatio ν 1 t + 2 * mgfRatio ν 1 t ^ 3 := by
  have hev : iteratedDeriv 2 (cgf id ν) =ᶠ[𝓝 t]
      fun u ↦ mgfRatio ν 2 u - mgfRatio ν 1 u ^ 2 := by
    filter_upwards [isOpen_interior.eventually_mem ht] with u hu
    rw [iteratedDeriv_two_cgf hu, deriv_cgf hu]
    simp only [mgfRatio, iteratedDeriv_mgf hu 2, iteratedDeriv_mgf hu 1, pow_one, id_eq]
  have hd := (hasDerivAt_mgfRatio (ν := ν) (k := 2) ht).fun_sub
    (by simpa only [pow_one] using (hasDerivAt_mgfRatio (ν := ν) (k := 1) ht).fun_pow 2)
  nth_rw 1 [show (3 : ℕ) = 2 + 1 from rfl]
  rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]; ring

private lemma iteratedDeriv_four_cgf_eq {ν : Measure ℝ} [IsProbabilityMeasure ν] {t : ℝ}
    (ht : t ∈ interior (integrableExpSet id ν)) :
    iteratedDeriv 4 (cgf id ν) t =
      mgfRatio ν 4 t - 4 * mgfRatio ν 3 t * mgfRatio ν 1 t - 3 * mgfRatio ν 2 t ^ 2 +
        12 * mgfRatio ν 2 t * mgfRatio ν 1 t ^ 2 - 6 * mgfRatio ν 1 t ^ 4 := by
  have hev : iteratedDeriv 3 (cgf id ν) =ᶠ[𝓝 t] fun u ↦
      mgfRatio ν 3 u - 3 * mgfRatio ν 2 u * mgfRatio ν 1 u + 2 * mgfRatio ν 1 u ^ 3 := by
    filter_upwards [isOpen_interior.eventually_mem ht] with u hu
    exact iteratedDeriv_three_cgf_eq hu
  have h1 := hasDerivAt_mgfRatio (ν := ν) (k := 1) ht
  have h2 := hasDerivAt_mgfRatio (ν := ν) (k := 2) ht
  have h3 := hasDerivAt_mgfRatio (ν := ν) (k := 3) ht
  have hd := (h3.fun_sub ((h2.const_mul 3).fun_mul h1)).fun_add
    (by simpa using (h1.fun_pow 3).const_mul 2)
  nth_rw 1 [show (4 : ℕ) = 3 + 1 from rfl]
  rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]; ring

private lemma abs_mgfRatio_one_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |mgfRatio ν 1 t| ≤ (3 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν ∧ |mgfRatio ν 1 t| ≤ 3 / 2 := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  have hmem := h.mem_interior_of_half ht
  have heq : mgfRatio ν 1 t = deriv (cgf id ν) t := by
    rw [mgfRatio, iteratedDeriv_one, deriv_cgf hmem, deriv_mgf hmem]
  have h1 : |mgfRatio ν 1 t| ≤ (3 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν := by
    rw [heq]
    calc |deriv (cgf id ν) t| ≤ 3 * |t| * ∫ x, x ^ 2 ∂ν := h.abs_deriv_cgf_le ht
      _ ≤ 3 * (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht (by norm_num)) h.integral_sq_pos.le
      _ = (3 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν := by ring
  exact ⟨h1, h1.trans (by linarith [h.integral_sq_le_one])⟩

private lemma abs_mgfRatio_two_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |mgfRatio ν 2 t| ≤ 3 * ∫ x, x ^ 2 ∂ν ∧ |mgfRatio ν 2 t| ≤ 3 := by
  have hmem := h.mem_interior_of_half ht
  have hm := h.mgf_le_two_of_abs_le_half ht
  have hnn : 0 ≤ mgfRatio ν 2 t := by
    rw [mgfRatio, iteratedDeriv_mgf hmem 2]
    exact div_nonneg (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)
      (by linarith [hm.1])
  have h1 : |mgfRatio ν 2 t| ≤ 3 * ∫ x, x ^ 2 ∂ν := by
    rw [abs_of_nonneg hnn, mgfRatio, iteratedDeriv_mgf hmem 2]
    exact (div_le_self (integral_nonneg fun x ↦ mul_nonneg (sq_nonneg x) (Real.exp_pos _).le)
      hm.1).trans (h.integral_sq_mul_exp_le ht)
  exact ⟨h1, h1.trans (by linarith [h.integral_sq_le_one])⟩

private lemma abs_mgfRatio_three_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |mgfRatio ν 3 t| ≤ ∫ x, x ^ 2 ∂ν := by
  have hmem := h.mem_interior_of_half ht
  have hm := h.mgf_le_two_of_abs_le_half ht
  have habs_int : |∫ x, x ^ 3 * Real.exp (t * x) ∂ν| ≤ ∫ x, |x| ^ 3 * Real.exp (t * x) ∂ν := by
    refine (abs_integral_le_integral_abs (f := fun x ↦ x ^ 3 * Real.exp (t * x))).trans_eq ?_
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only; rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)]
  rw [mgfRatio, iteratedDeriv_mgf hmem 3, abs_div,
    abs_of_pos (show 0 < mgf id ν t by linarith [hm.1])]
  simp only [id_eq]
  exact (div_le_self (abs_nonneg _) hm.1).trans
    (habs_int.trans (h.integral_abs_cube_mul_exp_le ht))

private lemma abs_mgfRatio_four_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |mgfRatio ν 4 t| ≤ 2 * ∫ x, x ^ 2 ∂ν := by
  have hmem := h.mem_interior_of_half ht
  have hm := h.mgf_le_two_of_abs_le_half ht
  have heq : (fun x : ℝ ↦ x ^ 4 * Real.exp (t * x)) = fun x ↦ |x| ^ 4 * Real.exp (t * x) := by
    ext x; rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  have hnn_int : 0 ≤ ∫ x, |x| ^ 4 * Real.exp (t * x) ∂ν :=
    integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (abs_nonneg x) 4) (Real.exp_pos _).le
  rw [mgfRatio, iteratedDeriv_mgf hmem 4]
  simp only [id_eq, heq]
  rw [abs_of_nonneg (div_nonneg hnn_int (by linarith [hm.1]))]
  exact (div_le_self hnn_int hm.1).trans (h.integral_abs_pow_four_mul_exp_le ht)

/-- Third-derivative CGF bound proportional to `∫ x, x ^ 2 ∂ν` on `|h| ≤ 1 / 2`. -/
theorem abs_iteratedDeriv_three_cgf_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |iteratedDeriv 3 (cgf id ν) t| ≤ 25 * ∫ x, x ^ 2 ∂ν := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  rw [iteratedDeriv_three_cgf_eq (h.mem_interior_of_half ht)]
  obtain ⟨hr1_σ, hr1⟩ := abs_mgfRatio_one_le h ht
  obtain ⟨hr2_σ, _⟩ := abs_mgfRatio_two_le h ht
  have hr3_σ := abs_mgfRatio_three_le h ht
  set r1 := |mgfRatio ν 1 t|; set r2 := |mgfRatio ν 2 t|; set r3 := |mgfRatio ν 3 t|
  have htri : |mgfRatio ν 3 t - 3 * mgfRatio ν 2 t * mgfRatio ν 1 t + 2 * mgfRatio ν 1 t ^ 3| ≤
      r3 + 3 * r2 * r1 + 2 * r1 ^ 3 := by
    have ht1 := abs_add_le (mgfRatio ν 3 t - 3 * mgfRatio ν 2 t * mgfRatio ν 1 t)
      (2 * mgfRatio ν 1 t ^ 3)
    have ht2 := abs_sub (mgfRatio ν 3 t) (3 * mgfRatio ν 2 t * mgfRatio ν 1 t)
    simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at ht1 ht2
    change _ ≤ _ at ht1 ht2; linarith
  have hterm2 : 3 * r2 * r1 ≤ (27 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hr2_σ (by norm_num)) hr1 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hterm3 : 2 * r1 ^ 3 ≤ (27 / 4 : ℝ) * ∫ x, x ^ 2 ∂ν := by
    rw [show r1 ^ 3 = r1 * r1 ^ 2 by ring]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hr1_σ (pow_le_pow_left₀ (abs_nonneg _) hr1 2)
      (by positivity) (by positivity)) (by norm_num)).trans_eq (by ring)
  linarith [h.integral_sq_pos]

/-- Fourth-derivative CGF bound proportional to `∫ x, x ^ 2 ∂ν` on `|h| ≤ 1 / 2`. -/
theorem abs_iteratedDeriv_four_cgf_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |iteratedDeriv 4 (cgf id ν) t| ≤ 200 * ∫ x, x ^ 2 ∂ν := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  rw [iteratedDeriv_four_cgf_eq (h.mem_interior_of_half ht)]
  obtain ⟨hr1_σ, hr1⟩ := abs_mgfRatio_one_le h ht
  obtain ⟨hr2_σ, hr2⟩ := abs_mgfRatio_two_le h ht
  have hr3_σ := abs_mgfRatio_three_le h ht
  have hr4_σ := abs_mgfRatio_four_le h ht
  set r1 := |mgfRatio ν 1 t|; set r2 := |mgfRatio ν 2 t|
  set r3 := |mgfRatio ν 3 t|; set r4 := |mgfRatio ν 4 t|
  have htri : |mgfRatio ν 4 t - 4 * mgfRatio ν 3 t * mgfRatio ν 1 t - 3 * mgfRatio ν 2 t ^ 2 +
      12 * mgfRatio ν 2 t * mgfRatio ν 1 t ^ 2 - 6 * mgfRatio ν 1 t ^ 4| ≤
      r4 + 4 * r3 * r1 + 3 * r2 ^ 2 + 12 * r2 * r1 ^ 2 + 6 * r1 ^ 4 := by
    have ht1 := abs_sub (mgfRatio ν 4 t - 4 * mgfRatio ν 3 t * mgfRatio ν 1 t -
      3 * mgfRatio ν 2 t ^ 2 + 12 * mgfRatio ν 2 t * mgfRatio ν 1 t ^ 2) (6 * mgfRatio ν 1 t ^ 4)
    have ht2 := abs_add_le (mgfRatio ν 4 t - 4 * mgfRatio ν 3 t * mgfRatio ν 1 t -
      3 * mgfRatio ν 2 t ^ 2) (12 * mgfRatio ν 2 t * mgfRatio ν 1 t ^ 2)
    have ht3 := abs_sub (mgfRatio ν 4 t - 4 * mgfRatio ν 3 t * mgfRatio ν 1 t)
      (3 * mgfRatio ν 2 t ^ 2)
    have ht4 := abs_sub (mgfRatio ν 4 t) (4 * mgfRatio ν 3 t * mgfRatio ν 1 t)
    simp only [abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos (by norm_num : (0 : ℝ) < 12),
      abs_of_pos (by norm_num : (0 : ℝ) < 6)] at ht1 ht2 ht3 ht4
    change _ ≤ _ at ht1 ht2 ht3 ht4
    linarith
  have h1 : 4 * r3 * r1 ≤ 6 * ∫ x, x ^ 2 ∂ν :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hr3_σ (by norm_num)) hr1 (abs_nonneg _)
      (by positivity)).trans_eq (by ring)
  have h2 : 3 * r2 ^ 2 ≤ 27 * ∫ x, x ^ 2 ∂ν := by
    rw [sq]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul hr2_σ hr2 (abs_nonneg _) (by positivity))
      (by norm_num)).trans_eq (by ring)
  have h3 : 12 * r2 * r1 ^ 2 ≤ 81 * ∫ x, x ^ 2 ∂ν :=
    (mul_le_mul (mul_le_mul_of_nonneg_left hr2_σ (by norm_num))
      (pow_le_pow_left₀ (abs_nonneg _) hr1 2) (by positivity) (by positivity)).trans_eq (by ring)
  have h4 : 6 * r1 ^ 4 ≤ 31 * ∫ x, x ^ 2 ∂ν := by
    rw [show r1 ^ 4 = r1 * r1 ^ 3 by ring]
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul hr1_σ (pow_le_pow_left₀ (abs_nonneg _) hr1 3)
      (by positivity) (by positivity)) (by norm_num : (0 : ℝ) ≤ 6)
    linarith [h.integral_sq_pos]
  linarith [h.integral_sq_pos]

/-- Tilted third central moment bound proportional to `∫ x, x ^ 2 ∂ν` on `|h| ≤ 1 / 2`. -/
theorem integral_abs_sub_deriv_cgf_cube_tilted_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    ∫ x, |x - deriv (cgf id ν) t| ^ 3 ∂(ν.tilted (t * ·)) ≤ 20 * ∫ x, x ^ 2 ∂ν := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  have hint_exp : Integrable (fun x : ℝ ↦ Real.exp (t * x)) ν := h.integrable_exp_mul (by linarith)
  set νt : Measure ℝ := ν.tilted (t * ·)
  have _ : IsProbabilityMeasure νt := isProbabilityMeasure_tilted hint_exp
  set μt : ℝ := deriv (cgf id ν) t
  have hint3_tilted : Integrable (fun x : ℝ ↦ |x| ^ 3) νt := by
    rw [integrable_tilted_iff hint_exp]
    have heq : (fun x : ℝ ↦ Real.exp (t * x) • |x| ^ 3) =
        fun x ↦ |x| ^ 3 * Real.exp (t * x) := by ext x; simp [smul_eq_mul, mul_comm]
    rw [heq]
    exact integrable_pow_abs_mul_exp_of_mem_interior_integrableExpSet (h.mem_interior_of_half ht) 3
  have hint_rhs : Integrable (fun x : ℝ ↦ 4 * (|x| ^ 3 + |μt| ^ 3)) νt :=
    (hint3_tilted.add (integrable_const _)).const_mul 4
  have hint_c3 : Integrable (fun x : ℝ ↦ |x - μt| ^ 3) νt :=
    hint_rhs.mono' ((continuous_id.sub continuous_const).abs.pow 3).aestronglyMeasurable
      (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact abs_sub_cube_le x μt)
  have hmono : ∫ x, |x - μt| ^ 3 ∂νt ≤ 4 * (∫ x, |x| ^ 3 ∂νt) + 4 * |μt| ^ 3 := by
    calc ∫ x, |x - μt| ^ 3 ∂νt ≤ ∫ x, 4 * (|x| ^ 3 + |μt| ^ 3) ∂νt :=
          integral_mono hint_c3 hint_rhs (fun x ↦ abs_sub_cube_le x μt)
      _ = 4 * (∫ x, |x| ^ 3 ∂νt) + 4 * |μt| ^ 3 := by
          rw [integral_const_mul, integral_add hint3_tilted (integrable_const _),
            integral_const, probReal_univ, one_smul]; ring
  have hm := h.mgf_le_two_of_abs_le_half ht
  have hcube_tilted : ∫ x, |x| ^ 3 ∂νt ≤ ∫ x, x ^ 2 ∂ν := by
    rw [integral_tilted]
    have heq : (fun x : ℝ ↦ (Real.exp (t * x) / ∫ y, Real.exp (t * y) ∂ν) • |x| ^ 3) =
        fun x ↦ (mgf id ν t)⁻¹ * (|x| ^ 3 * Real.exp (t * x)) := by
      ext x; simp only [mgf, id_eq, smul_eq_mul]; ring
    rw [heq, integral_const_mul]
    calc (mgf id ν t)⁻¹ * ∫ x, |x| ^ 3 * Real.exp (t * x) ∂ν
        ≤ 1 * ∫ x, |x| ^ 3 * Real.exp (t * x) ∂ν := mul_le_mul_of_nonneg_right
          (inv_le_one_of_one_le₀ hm.1)
          (integral_nonneg fun x ↦ mul_nonneg (pow_nonneg (abs_nonneg x) 3) (Real.exp_pos _).le)
      _ = ∫ x, |x| ^ 3 * Real.exp (t * x) ∂ν := one_mul _
      _ ≤ ∫ x, x ^ 2 ∂ν := h.integral_abs_cube_mul_exp_le ht
  have hμt_le : |μt| ≤ (3 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν := by
    calc |μt| ≤ 3 * |t| * ∫ x, x ^ 2 ∂ν := h.abs_deriv_cgf_le ht
      _ ≤ 3 * (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left ht (by norm_num)) h.integral_sq_pos.le
      _ = (3 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν := by ring
  have hμt_le_32 : |μt| ≤ 3 / 2 := by linarith [hμt_le, h.integral_sq_le_one]
  have hμt_cube : 4 * |μt| ^ 3 ≤ (27 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν := by
    rw [show |μt| ^ 3 = |μt| * |μt| ^ 2 by ring]
    calc 4 * (|μt| * |μt| ^ 2)
        ≤ 4 * (((3 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν) * (3 / 2 : ℝ) ^ 2) := by gcongr
      _ = (27 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν := by ring
  linarith [h.integral_sq_pos]

/-- Second-derivative CGF deviation bound `|Λ''(h) - σ²| ≤ 25 * |h| * σ²` on `|h| ≤ 1 / 2`. -/
theorem abs_iteratedDeriv_two_cgf_sub_le {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 2) :
    |iteratedDeriv 2 (cgf id ν) t - ∫ x, x ^ 2 ∂ν| ≤ 25 * |t| * ∫ x, x ^ 2 ∂ν := by
  have _ : IsProbabilityMeasure ν := h.isProbabilityMeasure
  have hmem0 := h.mem_interior_of_half (t := 0) (by norm_num)
  have h2_0 : iteratedDeriv 2 (cgf id ν) 0 = ∫ x, x ^ 2 ∂ν := by
    rw [iteratedDeriv_two_cgf hmem0, deriv_cgf_zero hmem0]
    simp [mgf, h.integral_id, probReal_univ]
  have hdiff : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      DifferentiableAt ℝ (iteratedDeriv 2 (cgf id ν)) s := fun s hs ↦ by
    have hs_mem := h.mem_interior_of_half (abs_le.mpr hs)
    have h2 : iteratedDeriv 2 (cgf id ν) = deriv (deriv (cgf id ν)) := by
      ext y; rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact (analyticAt_cgf hs_mem).deriv.deriv.differentiableAt
  have hderiv_le : ∀ s ∈ Icc (-(1 / 2 : ℝ)) (1 / 2),
      |deriv (iteratedDeriv 2 (cgf id ν)) s| ≤ 25 * ∫ x, x ^ 2 ∂ν := fun s hs ↦ by
    rw [← iteratedDeriv_succ]
    exact h.abs_iteratedDeriv_three_cgf_le (abs_le.mpr hs)
  have hmvt := abs_sub_le_of_abs_deriv_le (by norm_num : (0 : ℝ) < 1 / 2) hdiff hderiv_le ht
  rw [h2_0] at hmvt; linarith

/-- On `|h| ≤ 1 / 50`, the second derivative of the single-variable CGF satisfies
`(1 / 2) * σ² ≤ Λ''(h) ≤ (3 / 2) * σ²`. -/
theorem iteratedDeriv_two_cgf_bounds {ν : Measure ℝ} (h : HasSakhanenkoCond ν 1)
    {t : ℝ} (ht : |t| ≤ 1 / 50) :
    (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν ≤ iteratedDeriv 2 (cgf id ν) t ∧
      iteratedDeriv 2 (cgf id ν) t ≤ (3 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν := by
  have hsub := h.abs_iteratedDeriv_two_cgf_sub_le (ht.trans (by norm_num))
  have hnn : 0 ≤ ∫ x, x ^ 2 ∂ν := h.integral_sq_pos.le
  have hbound : 25 * |t| * ∫ x, x ^ 2 ∂ν ≤ (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν := by
    calc 25 * |t| * ∫ x, x ^ 2 ∂ν ≤ 25 * (1 / 50 : ℝ) * ∫ x, x ^ 2 ∂ν := by gcongr
      _ = (1 / 2 : ℝ) * ∫ x, x ^ 2 ∂ν := by ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hsub.trans hbound)
  exact ⟨by linarith, by linarith⟩

end Normalized

end HasSakhanenkoCond

/-! ### Non-i.i.d. Sum Cumulants and Tilted Berry–Esseen -/

section SumCumulants

/-- For `IsSakhanenkoSum μ lam` and `|h| ≤ lam`, `h` lies in
`integrableExpSet id (finsetSumLaw μ)`. -/
lemma mem_integrableExpSet_finsetSumLaw {n : ℕ} {μ : Fin n → Measure ℝ} {lam h : ℝ}
    (hs : IsSakhanenkoSum μ lam) (hh : |h| ≤ lam) :
    h ∈ integrableExpSet id (finsetSumLaw μ) := by
  simpa [integrableExpSet] using hs.integrable_exp_mul_finsetSumLaw hh

/-- For `IsSakhanenkoSum μ lam`, `(-lam, lam)` lies in
`interior (integrableExpSet id (finsetSumLaw μ))`. -/
theorem Ioo_subset_interior_integrableExpSet_finsetSumLaw {n : ℕ} {μ : Fin n → Measure ℝ}
    {lam : ℝ} (hs : IsSakhanenkoSum μ lam) :
    Ioo (-lam) lam ⊆ interior (integrableExpSet id (finsetSumLaw μ)) :=
  interior_maximal (fun _ ht ↦ mem_integrableExpSet_finsetSumLaw hs
    (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)) isOpen_Ioo

/-- Every `h` with `|h| < lam` lies in `interior (integrableExpSet id (finsetSumLaw μ))`. -/
lemma mem_interior_integrableExpSet_finsetSumLaw {n : ℕ} {μ : Fin n → Measure ℝ} {lam h : ℝ}
    (hs : IsSakhanenkoSum μ lam) (hh : |h| < lam) :
    h ∈ interior (integrableExpSet id (finsetSumLaw μ)) :=
  Ioo_subset_interior_integrableExpSet_finsetSumLaw hs (abs_lt.mp hh)

/-- Additivity of the cumulant-generating function for finite independent Sakhanenko sums. -/
theorem cgf_finsetSumLaw {n : ℕ} {μ : Fin n → Measure ℝ} {lam h : ℝ}
    (hs : IsSakhanenkoSum μ lam) (hh : |h| ≤ lam) :
    cgf id (finsetSumLaw μ) h = ∑ i : Fin n, cgf id (μ i) h := by
  have _ : ∀ i, IsProbabilityMeasure (μ i) := hs.isProbabilityMeasure_coord
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.isProbabilityMeasure_sum
  have hsum_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  set P : Measure (Fin n → ℝ) := Measure.pi μ
  have hind : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ Real.exp (h * x i)) P :=
    (iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).comp
      (fun _ y ↦ Real.exp (h * y)) (fun _ ↦ by fun_prop)
  have hmp (i : Fin n) : MeasurePreserving (fun x : Fin n → ℝ ↦ x i) P (μ i) :=
    measurePreserving_eval μ i
  have hint_i (i : Fin n) : Integrable (fun x : Fin n → ℝ ↦ Real.exp (h * x i)) P :=
    (hmp i).integrable_comp_of_integrable ((hs.cond i).integrable_exp_mul hh)
  have hmgf_eq : mgf id (finsetSumLaw μ) h = ∏ i : Fin n, mgf id (μ i) h := by
    rw [mgf, finsetSumLaw_def, integral_map hsum_meas.aemeasurable (by fun_prop)]
    simp only [id_eq]
    have hprod_eq : (fun x : Fin n → ℝ ↦ Real.exp (h * ∑ i : Fin n, x i)) =
        fun x ↦ ∏ i : Fin n, Real.exp (h * x i) := by
      ext x; rw [Finset.mul_sum, Real.exp_sum]
    rw [hprod_eq, hind.integral_fun_prod_eq_prod_integral fun i ↦ (hint_i i).aestronglyMeasurable]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hm := integral_map (μ := P) (φ := fun x : Fin n → ℝ ↦ x i)
      (measurable_pi_apply i).aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (h * y)).aestronglyMeasurable
    rw [(hmp i).map_eq] at hm
    simpa only [mgf, id_eq] using hm.symm
  have hmgf_ne : ∀ i ∈ (Finset.univ : Finset (Fin n)), mgf id (μ i) h ≠ 0 := fun i _ ↦
    (mgf_pos' (IsProbabilityMeasure.ne_zero (μ i)) ((hs.cond i).integrable_exp_mul hh)).ne'
  rw [cgf, hmgf_eq, Real.log_prod hmgf_ne]
  rfl

/-- Exponentially tilting a finite independent Sakhanenko sum law produces the sum law of the
exponentially tilted marginal laws. -/
theorem tilted_finsetSumLaw {n : ℕ} {μ : Fin n → Measure ℝ} {lam h : ℝ}
    (hs : IsSakhanenkoSum μ lam) (hh : |h| ≤ lam) :
    (finsetSumLaw μ).tilted (h * ·) = finsetSumLaw (fun i ↦ (μ i).tilted (h * ·)) := by
  have _ : ∀ i, IsProbabilityMeasure (μ i) := hs.isProbabilityMeasure_coord
  have hint_i (i : Fin n) : Integrable (fun y : ℝ ↦ Real.exp (h * y)) (μ i) :=
    (hs.cond i).integrable_exp_mul hh
  have _ (i : Fin n) : IsProbabilityMeasure ((μ i).tilted (h * ·)) :=
    isProbabilityMeasure_tilted (hint_i i)
  have hmgf_pos (i : Fin n) : 0 < ∫ y, Real.exp (h * y) ∂(μ i) :=
    mgf_pos (X := id) (μ := μ i) (t := h) (hint_i i)
  set P : Measure (Fin n → ℝ) := Measure.pi μ
  have hind_eval : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i) P :=
    iIndepFun_pi (μ := μ) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id
  have hmp_eval (i : Fin n) : MeasurePreserving (fun x : Fin n → ℝ ↦ x i) P (μ i) :=
    measurePreserving_eval μ i
  have hprod_exp (x : Fin n → ℝ) :
      Real.exp (h * ∑ i : Fin n, x i) = ∏ i : Fin n, Real.exp (h * x i) := by
    rw [Finset.mul_sum, Real.exp_sum]
  have hZ : ∫ x, Real.exp (h * ∑ i : Fin n, x i) ∂P =
      ∏ i : Fin n, ∫ y, Real.exp (h * y) ∂(μ i) := by
    simp_rw [hprod_exp]
    have hind_e := hind_eval.comp (fun _ ↦ fun y : ℝ ↦ Real.exp (h * y)) (fun _ ↦ by fun_prop)
    have hint_P (i : Fin n) : Integrable (fun x : Fin n → ℝ ↦ Real.exp (h * x i)) P :=
      (hmp_eval i).integrable_comp_of_integrable (hint_i i)
    have hpi := hind_e.integral_fun_prod_eq_prod_integral fun i ↦ (hint_P i).aestronglyMeasurable
    simp only [Function.comp_apply] at hpi
    rw [hpi]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hm := integral_map (μ := P) (φ := fun x : Fin n → ℝ ↦ x i)
      (measurable_pi_apply i).aemeasurable
      (by fun_prop : Continuous fun y : ℝ ↦ Real.exp (h * y)).aestronglyMeasurable
    rw [(hmp_eval i).map_eq] at hm; exact hm.symm
  have htilted_pi : P.tilted (fun x : Fin n → ℝ ↦ h * ∑ i : Fin n, x i) =
      Measure.pi fun i ↦ (μ i).tilted (h * ·) := by
    symm
    refine Measure.pi_eq fun s hs_m ↦ ?_
    have hs_pi : MeasurableSet (Set.univ.pi s) := MeasurableSet.univ_pi hs_m
    rw [tilted_apply' _ _ hs_pi, hZ]
    let g (i : Fin n) (y : ℝ) : ℝ≥0∞ :=
      (s i).indicator (fun z ↦ ENNReal.ofReal (Real.exp (h * z) / ∫ w, Real.exp (h * w) ∂(μ i))) y
    have hind_ind : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ g i (x i)) P :=
      hind_eval.comp g fun i ↦ (by fun_prop : Measurable _).indicator (hs_m i)
    have hfn_eq (x : Fin n → ℝ) :
        (Set.univ.pi s).indicator (fun x : Fin n → ℝ ↦ ENNReal.ofReal
          (Real.exp (h * ∑ i : Fin n, x i) / ∏ i : Fin n, ∫ y, Real.exp (h * y) ∂(μ i))) x =
          ∏ i : Fin n, g i (x i) := by
      by_cases hx : x ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hx, hprod_exp, ← Finset.prod_div_distrib,
          ENNReal.ofReal_prod_of_nonneg fun i _ ↦ div_nonneg (Real.exp_pos _).le (hmgf_pos i).le]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        dsimp only [g]; rw [Set.indicator_of_mem (hx i (Set.mem_univ i))]
      · rw [Set.indicator_of_notMem hx]
        simp only [Set.mem_univ_pi, not_forall] at hx
        rcases hx with ⟨i₀, hi₀⟩
        exact (Finset.prod_eq_zero (Finset.mem_univ i₀)
          (Set.indicator_of_notMem hi₀ _)).symm
    rw [← lintegral_indicator hs_pi]
    simp_rw [hfn_eq]
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hind_ind
      (fun i ↦ ((by fun_prop : Measurable _).indicator (hs_m i)).comp (measurable_pi_apply i))]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hcomp := (hmp_eval i).lintegral_comp
      ((by fun_prop : Measurable _).indicator (hs_m i) : Measurable (g i))
    rw [tilted_apply' _ _ (hs_m i), ← lintegral_indicator (hs_m i)]
    simpa only [Function.comp_apply] using hcomp
  have hsum_meas : Measurable (fun x : Fin n → ℝ ↦ ∑ i : Fin n, x i) :=
    Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i
  rw [finsetSumLaw_def, finsetSumLaw_def, ← htilted_pi]
  refine Measure.ext fun s hs_s ↦ ?_
  rw [tilted_apply' _ _ hs_s, Measure.map_apply hsum_meas hs_s,
    tilted_apply' _ _ (hsum_meas hs_s), setLIntegral_map hs_s (by fun_prop) hsum_meas]
  have hZ_sum := integral_map (μ := P) hsum_meas.aemeasurable
    (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (h * x)).aestronglyMeasurable
  exact lintegral_congr fun x ↦ by rw [hZ_sum]

/-- Iterated derivatives of `cgf id (finsetSumLaw μ)` equal the sum of the marginal derivatives
on `(-lam, lam)`. -/
theorem iteratedDeriv_cgf_finsetSumLaw {n : ℕ} {μ : Fin n → Measure ℝ} {lam h : ℝ}
    (hs : IsSakhanenkoSum μ lam) (hh : |h| < lam) (k : ℕ) :
    iteratedDeriv k (cgf id (finsetSumLaw μ)) h =
      ∑ i : Fin n, iteratedDeriv k (cgf id (μ i)) h := by
  have hev : cgf id (finsetSumLaw μ) =ᶠ[𝓝 h] fun t ↦ ∑ i : Fin n, cgf id (μ i) t := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hh)] with t ht
    exact cgf_finsetSumLaw hs (abs_le.mpr ⟨ht.1.le, ht.2.le⟩)
  rw [hev.iteratedDeriv_eq k]
  exact iteratedDeriv_fun_sum fun i _ ↦
    (analyticAt_cgf ((hs.cond i).mem_interior_integrableExpSet_of_abs_lt hh)).contDiffAt

/-- First derivative of `cgf id (finsetSumLaw μ)` equals the sum of the marginal derivatives on
`(-lam, lam)`. -/
theorem deriv_cgf_finsetSumLaw {n : ℕ} {μ : Fin n → Measure ℝ} {lam h : ℝ}
    (hs : IsSakhanenkoSum μ lam) (hh : |h| < lam) :
    deriv (cgf id (finsetSumLaw μ)) h = ∑ i : Fin n, deriv (cgf id (μ i)) h := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_cgf_finsetSumLaw hs hh 1

section NormalizedSum

private lemma mem_interior_sum_of_half {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {t : ℝ} (ht : |t| ≤ 1 / 2) :
    t ∈ interior (integrableExpSet id (finsetSumLaw μ)) :=
  mem_interior_integrableExpSet_finsetSumLaw hs (lt_of_le_of_lt ht (by norm_num))

/-- Deviation of the second derivative of the sum CGF from `Bsq` on `|h| ≤ 1 / 2`. -/
theorem abs_iteratedDeriv_two_cgf_finsetSumLaw_sub_le {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h : ℝ} (hh : |h| ≤ 1 / 2) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    |iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h - Bsq| ≤ 25 * Bsq * |h| := by
  intro Bsq
  rw [iteratedDeriv_cgf_finsetSumLaw hs (lt_of_le_of_lt hh (by norm_num)) 2]
  have hBsq_eq : Bsq = ∑ i : Fin n, ∫ x, x ^ 2 ∂(μ i) := hs.integral_sq_finsetSumLaw
  rw [hBsq_eq, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin n, (iteratedDeriv 2 (cgf id (μ i)) h - ∫ x, x ^ 2 ∂(μ i))|
      ≤ ∑ i : Fin n, |iteratedDeriv 2 (cgf id (μ i)) h - ∫ x, x ^ 2 ∂(μ i)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, 25 * |h| * ∫ x, x ^ 2 ∂(μ i) :=
        Finset.sum_le_sum fun i _ ↦ (hs.cond i).abs_iteratedDeriv_two_cgf_sub_le hh
    _ = 25 * (∑ i : Fin n, ∫ x, x ^ 2 ∂(μ i)) * |h| := by rw [← Finset.mul_sum]; ring

/-- On `|h| ≤ 1 / 50`, the second derivative of the sum CGF lies in `[(1 / 2) * Bsq, 2 * Bsq]`. -/
theorem iteratedDeriv_two_cgf_finsetSumLaw_bounds {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h : ℝ} (hh : |h| ≤ 1 / 50) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    (1 / 2 : ℝ) * Bsq ≤ iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h ∧
      iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h ≤ 2 * Bsq := by
  intro Bsq
  have hsub := abs_iteratedDeriv_two_cgf_finsetSumLaw_sub_le hs (hh.trans (by norm_num))
  dsimp only at hsub
  have hnn : 0 ≤ Bsq := hs.integral_sq_finsetSumLaw_pos.le
  have hbound : 25 * Bsq * |h| ≤ (1 / 2 : ℝ) * Bsq := by
    calc 25 * Bsq * |h| ≤ 25 * Bsq * (1 / 50 : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * Bsq := by ring
  obtain ⟨hlo, hhi⟩ := abs_le.mp (hsub.trans hbound)
  exact ⟨by linarith, by linarith⟩

/-- Third derivative of the sum CGF is bounded by `25 * Bsq` on `|h| ≤ 1 / 2`. -/
theorem abs_iteratedDeriv_three_cgf_finsetSumLaw_le {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h : ℝ} (hh : |h| ≤ 1 / 2) :
    |iteratedDeriv 3 (cgf id (finsetSumLaw μ)) h| ≤ 25 * ∫ x, x ^ 2 ∂finsetSumLaw μ := by
  rw [iteratedDeriv_cgf_finsetSumLaw hs (lt_of_le_of_lt hh (by norm_num)) 3,
    hs.integral_sq_finsetSumLaw]
  calc |∑ i : Fin n, iteratedDeriv 3 (cgf id (μ i)) h|
      ≤ ∑ i : Fin n, |iteratedDeriv 3 (cgf id (μ i)) h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, 25 * ∫ x, x ^ 2 ∂(μ i) :=
        Finset.sum_le_sum fun i _ ↦ (hs.cond i).abs_iteratedDeriv_three_cgf_le hh
    _ = 25 * ∑ i : Fin n, ∫ x, x ^ 2 ∂(μ i) := (Finset.mul_sum _ _ _).symm

/-- Fourth derivative of the sum CGF is bounded by `200 * Bsq` on `|h| ≤ 1 / 2`. -/
theorem abs_iteratedDeriv_four_cgf_finsetSumLaw_le {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h : ℝ} (hh : |h| ≤ 1 / 2) :
    |iteratedDeriv 4 (cgf id (finsetSumLaw μ)) h| ≤ 200 * ∫ x, x ^ 2 ∂finsetSumLaw μ := by
  rw [iteratedDeriv_cgf_finsetSumLaw hs (lt_of_le_of_lt hh (by norm_num)) 4,
    hs.integral_sq_finsetSumLaw]
  calc |∑ i : Fin n, iteratedDeriv 4 (cgf id (μ i)) h|
      ≤ ∑ i : Fin n, |iteratedDeriv 4 (cgf id (μ i)) h| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, 200 * ∫ x, x ^ 2 ∂(μ i) :=
        Finset.sum_le_sum fun i _ ↦ (hs.cond i).abs_iteratedDeriv_four_cgf_le hh
    _ = 200 * ∑ i : Fin n, ∫ x, x ^ 2 ∂(μ i) := (Finset.mul_sum _ _ _).symm

/-- First-derivative deviation `|Λ'(h) - Bsq * h| ≤ (25 / 2) * Bsq * h ^ 2` on `|h| ≤ 1 / 2`. -/
theorem abs_deriv_cgf_finsetSumLaw_sub_le {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h : ℝ} (hh : |h| ≤ 1 / 2) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    |deriv (cgf id (finsetSumLaw μ)) h - Bsq * h| ≤ (25 / 2 : ℝ) * Bsq * h ^ 2 := by
  intro Bsq
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.isProbabilityMeasure_sum
  have hd0 : deriv (cgf id (finsetSumLaw μ)) 0 = 0 := by
    simp [deriv_cgf_zero (mem_interior_sum_of_half hs (by norm_num)), hs.integral_id_finsetSumLaw]
  have hbd := abs_le_pow_of_abs_deriv_le (f := fun t ↦ deriv (cgf id (finsetSumLaw μ)) t - Bsq * t)
    (by norm_num : (0 : ℝ) < 1 / 2) 1 (by simp [hd0])
    (fun t ht ↦
      ((analyticAt_cgf (mem_interior_sum_of_half hs (abs_le.mpr ht))).deriv.differentiableAt).sub
        (by fun_prop))
    (fun t ht ↦ by
      have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ht
      have hda := ((analyticAt_cgf (mem_interior_sum_of_half hs ht_abs)).deriv.differentiableAt
        |>.hasDerivAt).fun_sub ((hasDerivAt_id' t).const_mul Bsq)
      rw [hda.deriv, show deriv (deriv (cgf id (finsetSumLaw μ))) t =
          iteratedDeriv 2 (cgf id (finsetSumLaw μ)) t by rw [iteratedDeriv_succ, iteratedDeriv_one],
        pow_one]
      exact (by simpa only [mul_one] using abs_iteratedDeriv_two_cgf_finsetSumLaw_sub_le hs ht_abs))
    hh
  refine hbd.trans_eq ?_
  dsimp only [Bsq]; rw [sq_abs]; push_cast; ring

/-- Sum CGF Taylor bound `|Λ(h) - Bsq * h ^ 2 / 2| ≤ (25 / 6) * Bsq * |h| ^ 3` on `|h| ≤ 1 / 2`. -/
theorem abs_cgf_finsetSumLaw_sub_le {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h : ℝ} (hh : |h| ≤ 1 / 2) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    |cgf id (finsetSumLaw μ) h - Bsq * h ^ 2 / 2| ≤ (25 / 6 : ℝ) * Bsq * |h| ^ 3 := by
  intro Bsq
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.isProbabilityMeasure_sum
  have hcgf0 : cgf id (finsetSumLaw μ) 0 = 0 := by simp [cgf, mgf]
  have hbd := abs_le_pow_of_abs_deriv_le
    (f := fun t ↦ cgf id (finsetSumLaw μ) t - Bsq * t ^ 2 / 2) (C := (25 / 2 : ℝ) * Bsq)
    (by norm_num : (0 : ℝ) < 1 / 2) 2 (by simp [hcgf0])
    (fun t ht ↦
      (analyticAt_cgf (mem_interior_sum_of_half hs (abs_le.mpr ht))).differentiableAt.sub
        (by fun_prop))
    (fun t ht ↦ by
      have ht_abs : |t| ≤ 1 / 2 := abs_le.mpr ht
      have hsq : HasDerivAt (fun y : ℝ ↦ Bsq * y ^ 2 / 2) (Bsq * t) t := by
        convert ((hasDerivAt_pow 2 t).const_mul Bsq).div_const 2 using 1; ring
      have hda := (analyticAt_cgf (mem_interior_sum_of_half hs ht_abs)).differentiableAt.hasDerivAt
        |>.fun_sub hsq
      rw [hda.deriv, sq_abs]
      exact abs_deriv_cgf_finsetSumLaw_sub_le hs ht_abs)
    hh
  refine hbd.trans_eq ?_
  push_cast; ring

private lemma hasDerivAt_deriv_cgf_finsetSumLaw {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {t : ℝ} (ht : |t| ≤ 1 / 50) :
    HasDerivAt (deriv (cgf id (finsetSumLaw μ)))
      (iteratedDeriv 2 (cgf id (finsetSumLaw μ)) t) t := by
  have hda := (analyticAt_cgf (mem_interior_sum_of_half hs (ht.trans (by norm_num)))).deriv
    |>.differentiableAt.hasDerivAt
  rwa [show deriv (deriv (cgf id (finsetSumLaw μ))) t =
      iteratedDeriv 2 (cgf id (finsetSumLaw μ)) t by rw [iteratedDeriv_succ, iteratedDeriv_one]]
    at hda

/-- Inverts `deriv (cgf id (finsetSumLaw μ)) h = u` for `|u| ≤ (1 / 100) * Bsq`. -/
theorem cramer_invert_mean_finsetSumLaw {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {u : ℝ}
    (hu : |u| ≤ (1 / 100 : ℝ) * ∫ x, x ^ 2 ∂finsetSumLaw μ) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    ∃ h : ℝ, |h| ≤ 1 / 50 ∧ deriv (cgf id (finsetSumLaw μ)) h = u ∧
      (1 / 2 : ℝ) * |u| / Bsq ≤ |h| ∧ |h| ≤ 2 * |u| / Bsq ∧ (0 ≤ u → 0 ≤ h) := by
  intro Bsq
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.isProbabilityMeasure_sum
  have hBsq_pos : 0 < Bsq := hs.integral_sq_finsetSumLaw_pos
  have hμ0 : deriv (cgf id (finsetSumLaw μ)) 0 = 0 := by
    simp [deriv_cgf_zero (mem_interior_sum_of_half hs (by norm_num)), hs.integral_id_finsetSumLaw]
  have hslope_pos : ∀ {h : ℝ}, 0 ≤ h → h ≤ 1 / 50 →
      (1 / 2 : ℝ) * Bsq * h ≤ deriv (cgf id (finsetSumLaw μ)) h ∧
        deriv (cgf id (finsetSumLaw μ)) h ≤ 2 * Bsq * h := fun {h} hh0 hh1 ↦ by
    rcases eq_or_lt_of_le hh0 with rfl | hh_pos
    · simp [hμ0]
    · have hdiff : ∀ t ∈ Icc (0 : ℝ) h, HasDerivAt (deriv (cgf id (finsetSumLaw μ)))
          (iteratedDeriv 2 (cgf id (finsetSumLaw μ)) t) t := fun t ht ↦
        hasDerivAt_deriv_cgf_finsetSumLaw hs (abs_le.mpr ⟨by linarith [ht.1], ht.2.trans hh1⟩)
      obtain ⟨c, hc, hmc⟩ := exists_deriv_eq_slope (deriv (cgf id (finsetSumLaw μ))) hh_pos
        (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdiff t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      rw [(hdiff c ⟨hc.1.le, hc.2.le⟩).deriv, hμ0, sub_zero, sub_zero, eq_div_iff hh_pos.ne'] at hmc
      obtain ⟨hv1, hv2⟩ := iteratedDeriv_two_cgf_finsetSumLaw_bounds hs
        (abs_le.mpr ⟨by linarith [hc.1], hc.2.le.trans hh1⟩)
      exact ⟨by nlinarith, by nlinarith⟩
  have hslope_neg : ∀ {h : ℝ}, -(1 / 50 : ℝ) ≤ h → h ≤ 0 →
      (1 / 2 : ℝ) * Bsq * (-h) ≤ -deriv (cgf id (finsetSumLaw μ)) h ∧
        -deriv (cgf id (finsetSumLaw μ)) h ≤ 2 * Bsq * (-h) := fun {h} hh1 hh0 ↦ by
    rcases eq_or_lt_of_le hh0 with rfl | hh_neg
    · simp [hμ0]
    · have hdiff : ∀ t ∈ Icc h (0 : ℝ), HasDerivAt (deriv (cgf id (finsetSumLaw μ)))
          (iteratedDeriv 2 (cgf id (finsetSumLaw μ)) t) t := fun t ht ↦
        hasDerivAt_deriv_cgf_finsetSumLaw hs (abs_le.mpr ⟨hh1.trans ht.1, by linarith [ht.2]⟩)
      obtain ⟨c, hc, hmc⟩ := exists_deriv_eq_slope (deriv (cgf id (finsetSumLaw μ))) hh_neg
        (fun t ht ↦ (hdiff t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hdiff t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt)
      rw [(hdiff c ⟨hc.1.le, hc.2.le⟩).deriv, hμ0, zero_sub, zero_sub] at hmc
      rw [eq_div_iff (by linarith : -h ≠ 0)] at hmc
      obtain ⟨hv1, hv2⟩ := iteratedDeriv_two_cgf_finsetSumLaw_bounds hs
        (abs_le.mpr ⟨hh1.trans hc.1.le, by linarith [hc.2]⟩)
      exact ⟨by nlinarith, by nlinarith⟩
  have hcont : ContinuousOn (deriv (cgf id (finsetSumLaw μ))) (Icc (-(1 / 50 : ℝ)) (1 / 50)) :=
    fun t ht ↦
      (hasDerivAt_deriv_cgf_finsetSumLaw hs (abs_le.mpr ht)).continuousAt.continuousWithinAt
  rcases le_total 0 u with hu0 | hu0
  · have hu_mem : u ∈ Icc (deriv (cgf id (finsetSumLaw μ)) 0)
        (deriv (cgf id (finsetSumLaw μ)) (1 / 50)) := by
      rw [hμ0]
      have hhi := (hslope_pos (by norm_num) le_rfl).1
      have hu_le : u ≤ (1 / 100 : ℝ) * Bsq := by rwa [abs_of_nonneg hu0] at hu
      exact ⟨hu0, by linarith⟩
    obtain ⟨h, hhIcc, hμh⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 50)
      (hcont.mono (Icc_subset_Icc (by norm_num) le_rfl)) hu_mem
    obtain ⟨hb1, hb2⟩ := hslope_pos hhIcc.1 hhIcc.2; rw [hμh] at hb1 hb2
    refine ⟨h, abs_le.mpr ⟨by linarith [hhIcc.1], hhIcc.2⟩, hμh, ?_, ?_, fun _ ↦ hhIcc.1⟩
    · rw [abs_of_nonneg hu0, abs_of_nonneg hhIcc.1, div_le_iff₀ hBsq_pos]; linarith
    · rw [abs_of_nonneg hu0, abs_of_nonneg hhIcc.1, le_div_iff₀ hBsq_pos]; linarith
  · have hu_mem : u ∈ Icc (deriv (cgf id (finsetSumLaw μ)) (-(1 / 50)))
        (deriv (cgf id (finsetSumLaw μ)) 0) := by
      rw [hμ0]
      have hlo := (hslope_neg le_rfl (by norm_num)).1
      have hu_ge : -(1 / 100 : ℝ) * Bsq ≤ u := by linarith [(abs_le.mp hu).1]
      exact ⟨by linarith, hu0⟩
    obtain ⟨h, hhIcc, hμh⟩ := intermediate_value_Icc (by norm_num : -(1 / 50 : ℝ) ≤ 0)
      (hcont.mono (Icc_subset_Icc le_rfl (by norm_num))) hu_mem
    obtain ⟨hb1, hb2⟩ := hslope_neg hhIcc.1 hhIcc.2; rw [hμh] at hb1 hb2
    refine ⟨h, abs_le.mpr ⟨hhIcc.1, by linarith [hhIcc.2]⟩, hμh, ?_, ?_, fun hu_ge ↦ ?_⟩
    · rw [abs_of_nonpos hu0, abs_of_nonpos hhIcc.2, div_le_iff₀ hBsq_pos]; linarith
    · rw [abs_of_nonpos hu0, abs_of_nonpos hhIcc.2, le_div_iff₀ hBsq_pos]; linarith
    · rw [le_antisymm hu0 hu_ge] at hb2; nlinarith [hhIcc.2]

end NormalizedSum

end SumCumulants

/-! ### Tilted Berry–Esseen Inequality and Cramér Tail Bounds -/

section TiltedBerryEsseen

/-- Uniform Berry–Esseen rate for the exponentially tilted finite Sakhanenko sum law
`(finsetSumLaw μ).tilted (h * ·)` across all `|h| ≤ 1 / 50`. -/
theorem tilted_finsetSumLaw_berry_esseen_le {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h : ℝ} (hh : |h| ≤ 1 / 50) (y : ℝ) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    let μh : ℝ := deriv (cgf id (finsetSumLaw μ)) h
    let vh : ℝ := iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h
    |((finsetSumLaw μ).tilted (h * ·)).real (Iic (μh + y * Real.sqrt vh)) -
        cdf (gaussianReal 0 1) y| ≤
      27 * (2 : ℝ) ^ (3 / 2 : ℝ) * 20 / Real.sqrt Bsq := by
  intro Bsq μh vh
  have _ : ∀ i, IsProbabilityMeasure (μ i) := hs.isProbabilityMeasure_coord
  have hh_half : |h| ≤ 1 / 2 := hh.trans (by norm_num)
  have hh_lt : |h| < 1 := lt_of_le_of_lt hh (by norm_num)
  have hmem_i (i : Fin n) : h ∈ interior (integrableExpSet id (μ i)) :=
    (hs.cond i).mem_interior_integrableExpSet_of_abs_lt hh_lt
  let νh (i : Fin n) : Measure ℝ := (μ i).tilted (h * ·)
  have _ (i : Fin n) : IsProbabilityMeasure (νh i) :=
    isProbabilityMeasure_tilted (interior_subset (hmem_i i))
  let μh_i (i : Fin n) : ℝ := deriv (cgf id (μ i)) h
  let vh_i (i : Fin n) : ℝ := iteratedDeriv 2 (cgf id (μ i)) h
  let P : Measure (Fin n → ℝ) := Measure.pi νh
  have _ : IsProbabilityMeasure P := inferInstance
  let X : ℕ → (Fin n → ℝ) → ℝ := fun j x ↦
    if hj : j < n then x ⟨j, hj⟩ - μh_i ⟨j, hj⟩ else 0
  have hX_meas : ∀ (j : ℕ) (hj : j < n), AEMeasurable (X j) P := fun j hj ↦ by
    rw [show X j = fun x : Fin n → ℝ ↦ x ⟨j, hj⟩ - μh_i ⟨j, hj⟩ by ext x; simp [X, hj]]
    exact ((measurable_pi_apply (⟨j, hj⟩ : Fin n)).sub measurable_const).aemeasurable
  have hmp (i : Fin n) : MeasurePreserving (fun x : Fin n → ℝ ↦ x i) P (νh i) :=
    measurePreserving_eval νh i
  have hmp_int (j : ℕ) (hj : j < n) {g : ℝ → ℝ} (hg : Continuous g) :
      ∫ x, g (x ⟨j, hj⟩) ∂P = ∫ z, g z ∂(νh ⟨j, hj⟩) := by
    have hm := integral_map (μ := P) (measurable_pi_apply (⟨j, hj⟩ : Fin n)).aemeasurable
      hg.aestronglyMeasurable
    rw [(hmp ⟨j, hj⟩).map_eq] at hm; exact hm.symm
  have hX_indep : iIndepFun ((Finset.range n).restrict X) P := by
    have hbase : iIndepFun (fun (i : Fin n) (x : Fin n → ℝ) ↦ x i - μh_i i) P :=
      (iIndepFun_pi (μ := νh) (X := fun _ ↦ id) fun _ ↦ aemeasurable_id).comp
        (fun i z ↦ z - μh_i i) (fun _ ↦ by fun_prop)
    let f : Finset.range n → Fin n := fun j ↦ ⟨j.val, Finset.mem_range.mp j.property⟩
    have hreidx := hbase.precomp (fun _ _ hab ↦ Subtype.ext (congrArg Fin.val hab) :
      Function.Injective f)
    rwa [show (Finset.range n).restrict X = fun j x ↦ x (f j) - μh_i (f j) by
      ext j x; simp [Finset.restrict, X, f, Finset.mem_range.mp j.property]]
  have hX_mean : ∀ (j : ℕ) (hj : j < n), ∫ x, X j x ∂P = 0 := fun j hj ↦ by
    simp_rw [show ∀ x, X j x = (fun z : ℝ ↦ z - μh_i ⟨j, hj⟩) (x ⟨j, hj⟩) from fun x ↦ by
      simp [X, hj]]
    rw [hmp_int j hj (g := fun z : ℝ ↦ z - μh_i ⟨j, hj⟩) (by fun_prop)]
    have hid_int : Integrable (fun z : ℝ ↦ z) (νh ⟨j, hj⟩) :=
      (memLp_tilted_mul (hmem_i ⟨j, hj⟩) 1).integrable le_rfl
    rw [integral_sub hid_int (integrable_const _), integral_const, probReal_univ, one_smul]
    have hm1 := integral_tilted_mul_self (hmem_i ⟨j, hj⟩)
    simp only [id_eq] at hm1; dsimp only [μh_i, νh]; linarith
  have hX_sq : ∀ (j : ℕ) (hj : j < n), ∫ x, X j x ^ 2 ∂P = vh_i ⟨j, hj⟩ := fun j hj ↦ by
    simp_rw [show ∀ x, X j x ^ 2 = (fun z : ℝ ↦ (z - μh_i ⟨j, hj⟩) ^ 2) (x ⟨j, hj⟩) from
      fun x ↦ by simp [X, hj]]
    rw [hmp_int j hj (g := fun z : ℝ ↦ (z - μh_i ⟨j, hj⟩) ^ 2) (by fun_prop)]
    have hvar_eq := variance_tilted_mul (hmem_i ⟨j, hj⟩)
    rw [variance_eq_integral (by fun_prop)] at hvar_eq
    have hm1 := integral_tilted_mul_self (hmem_i ⟨j, hj⟩)
    simp only [id_eq] at hm1 hvar_eq
    simpa only [μh_i, vh_i, νh, hm1] using hvar_eq
  have hX_int3 : ∀ (j : ℕ) (hj : j < n), Integrable (fun x ↦ |X j x| ^ 3) P := fun j hj ↦ by
    have hmem3 : MemLp (fun z : ℝ ↦ z - μh_i ⟨j, hj⟩) 3 (νh ⟨j, hj⟩) :=
      (memLp_tilted_mul (hmem_i ⟨j, hj⟩) 3).sub (memLp_const _)
    have hnorm := (hmem3.comp_measurePreserving (hmp ⟨j, hj⟩)).integrable_norm_rpow
      (by norm_num) (by norm_num)
    rwa [show (fun x : Fin n → ℝ ↦ |X j x| ^ (3 : ℕ)) =
        fun x ↦ ‖((fun z : ℝ ↦ z - μh_i ⟨j, hj⟩) ∘ fun x : Fin n → ℝ ↦ x ⟨j, hj⟩) x‖ ^
          (3 : ℝ≥0∞).toReal by
      ext x; simp only [Function.comp_apply, Real.norm_eq_abs, ENNReal.toReal_ofNat, X, hj,
        dite_true]; exact (Real.rpow_natCast _ 3).symm]
  have hX_abs3 : ∀ (j : ℕ) (hj : j < n), ∫ x, |X j x| ^ 3 ∂P ≤ 20 * ∫ z, z ^ 2 ∂(μ ⟨j, hj⟩) :=
    fun j hj ↦ by
      simp_rw [show ∀ x, |X j x| ^ 3 = (fun z : ℝ ↦ |z - μh_i ⟨j, hj⟩| ^ 3) (x ⟨j, hj⟩) from
        fun x ↦ by simp [X, hj]]
      rw [hmp_int j hj (g := fun z : ℝ ↦ |z - μh_i ⟨j, hj⟩| ^ 3) (by fun_prop)]
      exact (hs.cond ⟨j, hj⟩).integral_abs_sub_deriv_cgf_cube_tilted_le hh_half
  have hB_eq : ∑ j ∈ Finset.range n, ∫ x, X j x ^ 2 ∂P = vh := by
    have h1 : ∑ j ∈ Finset.range n, ∫ x, X j x ^ 2 ∂P =
        ∑ j ∈ Finset.range n, if hj : j < n then vh_i ⟨j, hj⟩ else 0 :=
      Finset.sum_congr rfl fun j hj ↦ by
        have hj' := Finset.mem_range.mp hj; simp [hj', hX_sq j hj']
    have h2 : ∑ i : Fin n, (if hj : (i : ℕ) < n then vh_i ⟨i, hj⟩ else 0) =
        ∑ i : Fin n, vh_i i := Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    rw [h1, ← Fin.sum_univ_eq_sum_range (fun j ↦ if hj : j < n then vh_i ⟨j, hj⟩ else 0), h2]
    exact (iteratedDeriv_cgf_finsetSumLaw hs hh_lt 2).symm
  have hBsq_pos : 0 < Bsq := hs.integral_sq_finsetSumLaw_pos
  have hvh_bounds := iteratedDeriv_two_cgf_finsetSumLaw_bounds hs hh
  dsimp only at hvh_bounds
  have hvh_pos : 0 < vh := by linarith [hvh_bounds.1]
  have hbe := abs_measureReal_sum_le_sub_cdf_gaussianReal_le
    hX_meas hX_indep hX_int3 hX_mean (by rw [hB_eq]; exact hvh_pos) y
  have hμh_eq : μh = ∑ i : Fin n, μh_i i := deriv_cgf_finsetSumLaw hs hh_lt
  have hsum_eq (x : Fin n → ℝ) :
      ∑ j ∈ Finset.range n, X j x = (∑ i : Fin n, x i) - μh := by
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ X j x)]
    have hterm : ∑ i : Fin n, X (i : ℕ) x = ∑ i : Fin n, (x i - μh_i i) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [X, i.isLt]
    rw [hterm, Finset.sum_sub_distrib, ← hμh_eq]
  have hmeas_eq : ((finsetSumLaw μ).tilted (h * ·)).real (Iic (μh + y * Real.sqrt vh)) =
      P.real {x : Fin n → ℝ |
        (Real.sqrt (∑ j ∈ Finset.range n, ∫ x', X j x' ^ 2 ∂P))⁻¹ *
          ∑ j ∈ Finset.range n, X j x ≤ y} := by
    rw [tilted_finsetSumLaw hs (hh.trans (by norm_num)), finsetSumLaw_def, Measure.real,
      Measure.real, Measure.map_apply (Finset.measurable_sum _ fun i _ ↦ measurable_pi_apply i)
        measurableSet_Iic]
    congr 2; ext x
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, hB_eq, hsum_eq]
    rw [inv_mul_le_iff₀ (Real.sqrt_pos.mpr hvh_pos)]
    constructor <;> intro hle <;> linarith
  rw [← hmeas_eq] at hbe
  refine hbe.trans ?_
  have hsum3_le : ∑ j ∈ Finset.range n, ∫ x, |X j x| ^ 3 ∂P ≤ 20 * Bsq := by
    have h2 : ∑ i : Fin n, (if hj : (i : ℕ) < n then 20 * ∫ z, z ^ 2 ∂(μ ⟨i, hj⟩) else 0) =
        ∑ i : Fin n, 20 * ∫ z, z ^ 2 ∂(μ i) :=
      Finset.sum_congr rfl fun i _ ↦ by simp [i.isLt]
    calc ∑ j ∈ Finset.range n, ∫ x, |X j x| ^ 3 ∂P
        ≤ ∑ j ∈ Finset.range n, if hj : j < n then 20 * ∫ z, z ^ 2 ∂(μ ⟨j, hj⟩) else 0 :=
          Finset.sum_le_sum fun j hj ↦ by
            have hj' := Finset.mem_range.mp hj; simpa [hj'] using hX_abs3 j hj'
      _ = ∑ i : Fin n, 20 * ∫ z, z ^ 2 ∂(μ i) := by
          rw [← Fin.sum_univ_eq_sum_range, h2]
      _ = 20 * Bsq := by dsimp only [Bsq]; rw [← Finset.mul_sum, hs.integral_sq_finsetSumLaw]
  have hpow_le : vh ^ (-(3 / 2 : ℝ)) ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * Bsq ^ (-(3 / 2 : ℝ)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hvh_bounds.1 (by norm_num)).trans_eq ?_
    rw [Real.mul_rpow (by norm_num) hBsq_pos.le, one_div, Real.inv_rpow (by norm_num),
      ← Real.rpow_neg (by norm_num), neg_neg]
  have hBsq_simp : Bsq ^ (-(3 / 2 : ℝ)) * Bsq = (Real.sqrt Bsq)⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hBsq_pos.le, ← Real.rpow_add_one hBsq_pos.ne']
    norm_num
  rw [hB_eq]
  calc 27 * vh ^ (-(3 / 2 : ℝ)) * ∑ j ∈ Finset.range n, ∫ x, |X j x| ^ 3 ∂P
      ≤ 27 * ((2 : ℝ) ^ (3 / 2 : ℝ) * Bsq ^ (-(3 / 2 : ℝ))) * (20 * Bsq) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (by norm_num)) hsum3_le
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) 3)
          (by positivity)
    _ = 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * 20 * (Bsq ^ (-(3 / 2 : ℝ)) * Bsq) := by ring
    _ = 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * 20 / Real.sqrt Bsq := by rw [hBsq_simp, ← div_eq_mul_inv]

/-- Berry–Esseen CDF bound for `finsetSumLaw μ` at tilt `h = 0`. -/
theorem finsetSumLaw_berry_esseen_le {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) (x : ℝ) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    |cdf (finsetSumLaw μ) x - cdf (gaussianReal 0 1) (x / Real.sqrt Bsq)| ≤
      27 * (2 : ℝ) ^ (3 / 2 : ℝ) * 20 / Real.sqrt Bsq := by
  intro Bsq
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.isProbabilityMeasure_sum
  have hsB_pos : 0 < Real.sqrt Bsq := Real.sqrt_pos.mpr hs.integral_sq_finsetSumLaw_pos
  have h0_mem := mem_interior_integrableExpSet_finsetSumLaw hs (by norm_num : |(0 : ℝ)| < 1)
  have hμ0 : deriv (cgf id (finsetSumLaw μ)) 0 = 0 := by
    simp [deriv_cgf_zero h0_mem, hs.integral_id_finsetSumLaw]
  have hv0 : iteratedDeriv 2 (cgf id (finsetSumLaw μ)) 0 = Bsq := by
    rw [iteratedDeriv_two_cgf h0_mem, hμ0]; simp [mgf, probReal_univ, Bsq]
  have htil0 : (finsetSumLaw μ).tilted ((0 : ℝ) * ·) = finsetSumLaw μ := by
    rw [show ((fun z : ℝ ↦ (0 : ℝ) * z) : ℝ → ℝ) = 0 by ext z; simp, tilted_zero]
  have hbe := tilted_finsetSumLaw_berry_esseen_le hs (by norm_num : |(0 : ℝ)| ≤ 1 / 50)
    (x / Real.sqrt Bsq)
  dsimp only at hbe
  rwa [hμ0, hv0, htil0, zero_add, div_mul_cancel₀ x hsB_pos.ne', ← cdf_eq_real] at hbe

/-- Laplace-tilted tail approximation for `finsetSumLaw μ` at any `0 < h ≤ 1 / 50`. -/
theorem sakhanenko_cramer_tail_approx_le {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 50) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    let μh : ℝ := deriv (cgf id (finsetSumLaw μ)) h
    let vh : ℝ := iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h
    let σ : ℝ := Real.sqrt vh
    let Cbe : ℝ := 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * 20
    |(finsetSumLaw μ).real (Ioi μh) -
        Real.exp (cgf id (finsetSumLaw μ) h - h * μh) *
          (Real.exp ((h * σ) ^ 2 / 2) * gaussianQ (h * σ))| ≤
      Real.exp (cgf id (finsetSumLaw μ) h - h * μh) * (2 * Cbe / Real.sqrt Bsq) := by
  intro Bsq μh vh σ Cbe
  have _ : IsProbabilityMeasure (finsetSumLaw μ) := hs.isProbabilityMeasure_sum
  have habs_h : |h| ≤ 1 / 50 := by rwa [abs_of_pos hh0]
  have hmem := mem_integrableExpSet_finsetSumLaw hs (habs_h.trans (by norm_num))
  have hBsq_pos : 0 < Bsq := hs.integral_sq_finsetSumLaw_pos
  have hvh_bd := (iteratedDeriv_two_cgf_finsetSumLaw_bounds hs habs_h).1
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith)
  set νtil : Measure ℝ := (finsetSumLaw μ).tilted (h * ·)
  have _ : IsProbabilityMeasure νtil := isProbabilityMeasure_tilted hmem
  have htail := measureReal_Ioi_eq_exp_mul_integral_tilted (μ := finsetSumLaw μ) hh0 hmem μh
  rw [htail, ← integral_exp_mul_cdf_gaussianReal_sub_half hh0 hσ_pos, ← mul_sub, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  have hbe_cdf (t : ℝ) : |cdf νtil (μh + t) - cdf (gaussianReal 0 1) (t / σ)| ≤
      Cbe / Real.sqrt Bsq := by
    rw [cdf_eq_real]
    have hbe := tilted_finsetSumLaw_berry_esseen_le hs habs_h (t / σ)
    dsimp only at hbe; rwa [div_mul_cancel₀ t hσ_pos.ne'] at hbe
  have hioc_eq (t : ℝ) (ht : 0 ≤ t) :
      νtil.real (Ioc μh (μh + t)) = cdf νtil (μh + t) - cdf νtil μh := by
    have hsub : Ioc μh (μh + t) = Iic (μh + t) \ Iic μh := by
      ext z; simp only [mem_Ioc, Set.mem_sdiff, mem_Iic, not_le]; tauto
    rw [hsub, measureReal_sdiff (Iic_subset_Iic.mpr (by linarith)) measurableSet_Iic,
      cdf_eq_real, cdf_eq_real]
  have hbe_ioc (t : ℝ) (ht : 0 < t) :
      |νtil.real (Ioc μh (μh + t)) - (cdf (gaussianReal 0 1) (t / σ) - 1 / 2)| ≤
        2 * Cbe / Real.sqrt Bsq := by
    have h0 := hbe_cdf 0
    rw [add_zero, zero_div, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero] at h0
    rw [hioc_eq t ht.le, show (cdf νtil (μh + t) - cdf νtil μh) -
        (cdf (gaussianReal 0 1) (t / σ) - 1 / 2) =
      (cdf νtil (μh + t) - cdf (gaussianReal 0 1) (t / σ)) - (cdf νtil μh - 1 / 2) by ring]
    calc |(cdf νtil (μh + t) - cdf (gaussianReal 0 1) (t / σ)) - (cdf νtil μh - 1 / 2)|
        ≤ |cdf νtil (μh + t) - cdf (gaussianReal 0 1) (t / σ)| + |cdf νtil μh - 1 / 2| :=
          abs_sub _ _
      _ ≤ Cbe / Real.sqrt Bsq + Cbe / Real.sqrt Bsq := add_le_add (hbe_cdf t) h0
      _ = 2 * Cbe / Real.sqrt Bsq := by ring
  have hint_exp : IntegrableOn (fun t : ℝ ↦ h * Real.exp (-h * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -h < 0) 0).const_mul h
  have hint1 : IntegrableOn (fun t : ℝ ↦ h * Real.exp (-h * t) * νtil.real (Ioc μh (μh + t)))
      (Ioi 0) := by
    have hcdf : (fun t : ℝ ↦ νtil.real (Ioc μh (μh + t))) =
        fun t ↦ if 0 ≤ t then cdf νtil (μh + t) - cdf νtil μh else 0 := funext fun t ↦ by
      split_ifs with ht
      · exact hioc_eq t ht
      · rw [Ioc_eq_empty (by linarith), measureReal_empty]
    have hmeas_ioc : Measurable (fun t : ℝ ↦ νtil.real (Ioc μh (μh + t))) := by
      rw [hcdf]
      exact Measurable.ite measurableSet_Ici
        (((cdf νtil).mono.measurable.comp (measurable_const.add measurable_id)).sub
          measurable_const) measurable_const
    refine hint_exp.mono' (by fun_prop) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg hh0.le (Real.exp_pos _).le)
      measureReal_nonneg)]
    exact mul_le_of_le_one_right (mul_nonneg hh0.le (Real.exp_pos _).le)
      ((measureReal_mono (subset_univ _)).trans_eq probReal_univ)
  have hint2 : IntegrableOn
      (fun t : ℝ ↦ h * Real.exp (-h * t) * (cdf (gaussianReal 0 1) (t / σ) - 1 / 2)) (Ioi 0) := by
    have hmeas2 : Measurable (fun t : ℝ ↦ cdf (gaussianReal 0 1) (t / σ) - 1 / 2) :=
      ((cdf (gaussianReal 0 1)).mono.measurable.comp (measurable_id.div_const σ)).sub
        measurable_const
    refine hint_exp.mono' ((measurable_const.mul (Real.measurable_exp.comp
      (measurable_const.mul measurable_id))).mul hmeas2).aestronglyMeasurable
      (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hh0 (Real.exp_pos _))]
    have habs : |cdf (gaussianReal 0 1) (t / σ) - 1 / 2| ≤ 1 := abs_le.mpr
      ⟨by linarith [cdf_nonneg (gaussianReal 0 1) (t / σ)],
       by linarith [cdf_le_one (gaussianReal 0 1) (t / σ)]⟩
    nlinarith [mul_pos hh0 (Real.exp_pos (-h * t))]
  rw [← integral_sub hint1 hint2]
  have hnorm_le := (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
    (hint1.sub hint2).norm (hint_exp.const_mul (2 * Cbe / Real.sqrt Bsq)) measurableSet_Ioi
    fun t ht ↦ by
      dsimp only [Pi.sub_apply]
      rw [← mul_sub, Real.norm_eq_abs, abs_mul, abs_of_pos (mul_pos hh0 (Real.exp_pos _)), mul_comm]
      exact mul_le_mul_of_nonneg_right (hbe_ioc t ht) (mul_pos hh0 (Real.exp_pos _)).le)
  rw [Real.norm_eq_abs, integral_const_mul, integral_mul_exp_neg_Ioi hh0, mul_one] at hnorm_le
  exact hnorm_le

private lemma sakhanenko_cramer_main_ratio_eq {Bsq : ℝ} (hBsq : 0 < Bsq)
    (κ h μh u v : ℝ) (hv_eq : v = μh / Real.sqrt Bsq) :
    Real.exp (κ - h * μh) * (Real.exp (u ^ 2 / 2) * gaussianQ u) =
      Real.exp ((κ - h * μh + μh ^ 2 / (2 * Bsq)) +
        (Real.log (millsRatio u) - Real.log (millsRatio v))) * gaussianQ v := by
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hRv : millsRatio v ≠ 0 := millsRatio_ne_zero v
  have hmv : -(v ^ 2 / 2) = -(μh ^ 2 / (2 * Bsq)) := by
    rw [hv_eq, div_pow, Real.sq_sqrt hBsq.le]; ring
  have hQv : gaussianQ v = Real.exp (-(v ^ 2 / 2)) * (millsRatio v / Real.sqrt (2 * Real.pi)) := by
    rw [← exp_mul_gaussianQ_eq_millsRatio_div v, ← mul_assoc, ← Real.exp_add]; ring_nf; simp
  rw [exp_mul_gaussianQ_eq_millsRatio_div u, hQv, hmv, Real.exp_add,
    Real.exp_sub (Real.log (millsRatio u)),
    Real.exp_log (millsRatio_pos u), Real.exp_log (millsRatio_pos v)]
  have hcancel : Real.exp (κ - h * μh + μh ^ 2 / (2 * Bsq)) *
      Real.exp (-(μh ^ 2 / (2 * Bsq))) = Real.exp (κ - h * μh) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (κ - h * μh) * (millsRatio u / Real.sqrt (2 * Real.pi))
      = (Real.exp (κ - h * μh + μh ^ 2 / (2 * Bsq)) * Real.exp (-(μh ^ 2 / (2 * Bsq)))) *
          ((millsRatio u / millsRatio v) * (millsRatio v / Real.sqrt (2 * Real.pi))) := by
            rw [hcancel]; field_simp [hRv, hpi_ne]
    _ = Real.exp (κ - h * μh + μh ^ 2 / (2 * Bsq)) * (millsRatio u / millsRatio v) *
          (Real.exp (-(μh ^ 2 / (2 * Bsq))) * (millsRatio v / Real.sqrt (2 * Real.pi))) := by ring

private lemma sakhanenko_cramer_rel_eps_le {Cbe B σ h : ℝ}
    (hCbe : 0 < Cbe) (hB : 0 < B) (hh : 0 < h) (hσ_pos : 0 < σ) (hσ_le : σ ≤ 2 * B) :
    let u := h * σ
    let M₀ := Real.exp (u ^ 2 / 2) * gaussianQ u
    (2 * Cbe / B) / M₀ ≤ 6 * Cbe * (1 / B + 2 * h) := by
  intro u M₀
  have hpi_le : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hu_pos : 0 < u := mul_pos hh hσ_pos
  have hM₀_ge : 1 / (3 * (u + 1)) ≤ M₀ := by
    rw [show M₀ = millsRatio u / Real.sqrt (2 * Real.pi) from exp_mul_gaussianQ_eq_millsRatio_div u,
      show 1 / (3 * (u + 1)) = (1 / (u + 1)) / 3 by
        have : u + 1 ≠ 0 := by linarith
        field_simp [this]]
    exact (div_le_div_of_nonneg_right (inv_add_one_le_millsRatio hu_pos.le) (by norm_num)).trans
      (div_le_div_of_nonneg_left (millsRatio_nonneg u) (Real.sqrt_pos.mpr (by positivity)) hpi_le)
  have hu_div : u / B ≤ 2 * h := (div_le_iff₀ hB).mpr (by
    calc u = h * σ := rfl
      _ ≤ h * (2 * B) := mul_le_mul_of_nonneg_left hσ_le hh.le
      _ = 2 * h * B := by ring)
  calc (2 * Cbe / B) / M₀ ≤ (2 * Cbe / B) / (1 / (3 * (u + 1))) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hM₀_ge
    _ = 6 * Cbe * (u / B + 1 / B) := by field_simp [hB.ne']; ring
    _ ≤ 6 * Cbe * (1 / B + 2 * h) := by nlinarith

private lemma sakhanenko_cramer_exponent_error_le {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 50) :
    let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
    let μh : ℝ := deriv (cgf id (finsetSumLaw μ)) h
    |cgf id (finsetSumLaw μ) h - h * μh + μh ^ 2 / (2 * Bsq)| ≤ 6 * Bsq * h ^ 3 := by
  intro Bsq μh
  have hBsq_pos : 0 < Bsq := hs.integral_sq_finsetSumLaw_pos
  have hh_half : |h| ≤ 1 / 2 := by rw [abs_of_pos hh0]; exact hh1.trans (by norm_num)
  have hcgf := abs_cgf_finsetSumLaw_sub_le hs hh_half
  have hmean := abs_deriv_cgf_finsetSumLaw_sub_le hs hh_half
  dsimp only at hcgf hmean; rw [abs_of_pos hh0] at hcgf
  have hsq_err : (μh - Bsq * h) ^ 2 / (2 * Bsq) ≤ (25 / 16 : ℝ) * Bsq * h ^ 3 := by
    have h1 := pow_le_pow_left₀ (abs_nonneg _) hmean 2; rw [sq_abs] at h1
    have h4 : h ^ 4 ≤ (1 / 50 : ℝ) * h ^ 3 := by
      rw [show h ^ 4 = h * h ^ 3 by ring]; exact mul_le_mul_of_nonneg_right hh1 (by positivity)
    rw [div_le_iff₀ (by positivity)]
    calc (μh - Bsq * h) ^ 2 ≤ ((25 / 2 : ℝ) * Bsq * h ^ 2) ^ 2 := h1
      _ = ((625 / 8 : ℝ) * Bsq * h ^ 4) * (2 * Bsq) := by ring
      _ ≤ ((625 / 8 : ℝ) * Bsq * ((1 / 50 : ℝ) * h ^ 3)) * (2 * Bsq) := by gcongr
      _ = (25 / 16 : ℝ) * Bsq * h ^ 3 * (2 * Bsq) := by ring
  rw [show cgf id (finsetSumLaw μ) h - h * μh + μh ^ 2 / (2 * Bsq) =
      (cgf id (finsetSumLaw μ) h - Bsq * h ^ 2 / 2) + (μh - Bsq * h) ^ 2 / (2 * Bsq) by
    field_simp [hBsq_pos.ne']; ring]
  have htri := abs_add_le (cgf id (finsetSumLaw μ) h - Bsq * h ^ 2 / 2)
    ((μh - Bsq * h) ^ 2 / (2 * Bsq))
  have hnn : 0 ≤ (μh - Bsq * h) ^ 2 / (2 * Bsq) := by positivity
  rw [abs_of_nonneg hnn] at htri
  linarith [pow_pos hh0 3]

private lemma sakhanenko_cramer_log_millsRatio_error_le {n : ℕ} {μ : Fin n → Measure ℝ}
    (hs : IsSakhanenkoSum μ 1) {h x : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1 / 50)
    (hx_ge : (1 / 2 : ℝ) * (∫ z, z ^ 2 ∂finsetSumLaw μ) * h ≤ x)
    (hμh_eq : deriv (cgf id (finsetSumLaw μ)) h = x) :
    let Bsq : ℝ := ∫ z, z ^ 2 ∂finsetSumLaw μ
    let vh : ℝ := iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h
    let u : ℝ := h * Real.sqrt vh
    let v : ℝ := x / Real.sqrt Bsq
    |Real.log (millsRatio u) - Real.log (millsRatio v)| ≤ 150 * h := by
  intro Bsq vh u v
  have hBsq_pos : 0 < Bsq := hs.integral_sq_finsetSumLaw_pos
  have hB_pos : 0 < Real.sqrt Bsq := Real.sqrt_pos.mpr hBsq_pos
  have hB_sq : Real.sqrt Bsq ^ 2 = Bsq := Real.sq_sqrt hBsq_pos.le
  have habs_h : |h| ≤ 1 / 50 := by rwa [abs_of_pos hh0]
  have hvh_bounds := iteratedDeriv_two_cgf_finsetSumLaw_bounds hs habs_h
  dsimp only at hvh_bounds
  have hu_nn : 0 ≤ u := by dsimp only [u]; positivity
  have hv_nn : 0 ≤ v := by
    have : 0 ≤ x := by nlinarith [hBsq_pos]
    dsimp only [v]; positivity
  have hsqrt_vh_ge : (1 / 2 : ℝ) * Real.sqrt Bsq ≤ Real.sqrt vh := by
    refine Real.le_sqrt_of_sq_le ?_; rw [mul_pow, hB_sq]; linarith [hvh_bounds.1]
  have hu_ge : (1 / 2 : ℝ) * (Real.sqrt Bsq * h) ≤ u := by dsimp only [u]; nlinarith
  have hv_ge : (1 / 2 : ℝ) * (Real.sqrt Bsq * h) ≤ v := by
    dsimp only [v]; rw [le_div_iff₀ hB_pos]
    calc (1 / 2 : ℝ) * (Real.sqrt Bsq * h) * Real.sqrt Bsq = (1 / 2 : ℝ) * Real.sqrt Bsq ^ 2 * h :=
          by ring
      _ = (1 / 2 : ℝ) * Bsq * h := by rw [hB_sq]
      _ ≤ x := hx_ge
  have hden_pos : 0 < min u v + 1 := by linarith [le_min hu_nn hv_nn]
  have hden_ge : (1 / 2 : ℝ) * (Real.sqrt Bsq * h) ≤ min u v + 1 := by
    linarith [le_min hu_ge hv_ge]
  have hsqrt_diff : |Real.sqrt vh / Real.sqrt Bsq - 1| ≤ 25 * h := by
    have hvh_nn : 0 ≤ vh := by linarith [hvh_bounds.1]
    rw [← Real.sqrt_div hvh_nn Bsq]
    have hpos : 1 ≤ Real.sqrt (vh / Bsq) + 1 := by linarith [Real.sqrt_nonneg (vh / Bsq)]
    have hfac : (Real.sqrt (vh / Bsq) - 1) * (Real.sqrt (vh / Bsq) + 1) = vh / Bsq - 1 := by
      have hsq := Real.sq_sqrt (by positivity : 0 ≤ vh / Bsq); nlinarith
    have hmul : |Real.sqrt (vh / Bsq) - 1| * (Real.sqrt (vh / Bsq) + 1) = |vh / Bsq - 1| := by
      rw [← abs_of_pos (by linarith : 0 < Real.sqrt (vh / Bsq) + 1), ← abs_mul, hfac]
    have hvar_div : |vh / Bsq - 1| ≤ 25 * h := by
      have hvar := abs_iteratedDeriv_two_cgf_finsetSumLaw_sub_le hs (habs_h.trans (by norm_num))
      dsimp only at hvar; rw [abs_of_pos hh0] at hvar
      rw [show vh / Bsq - 1 = (vh - Bsq) / Bsq by field_simp [hBsq_pos.ne'], abs_div,
        abs_of_pos hBsq_pos, div_le_iff₀ hBsq_pos]
      linarith
    nlinarith [abs_nonneg (Real.sqrt (vh / Bsq) - 1)]
  have hmean_div : |h - x / Bsq| ≤ (25 / 2 : ℝ) * h ^ 2 := by
    have hm := abs_deriv_cgf_finsetSumLaw_sub_le hs (habs_h.trans (by norm_num))
    dsimp only at hm; rw [hμh_eq] at hm
    rw [show h - x / Bsq = (Bsq * h - x) / Bsq by field_simp [hBsq_pos.ne'], abs_div,
      abs_of_pos hBsq_pos, div_le_iff₀ hBsq_pos, abs_sub_comm]
    linarith
  have huv_diff : |u - v| ≤ (75 / 2 : ℝ) * Real.sqrt Bsq * h ^ 2 := by
    have hu_eq : u = Real.sqrt Bsq * (h * (Real.sqrt vh / Real.sqrt Bsq)) := by
      dsimp only [u]; field_simp [hB_pos.ne']
    have hv_eq' : v = Real.sqrt Bsq * (x / Bsq) := by
      dsimp only [v]; rw [mul_div_assoc', div_eq_div_iff hB_pos.ne' hBsq_pos.ne']
      linear_combination -x * hB_sq
    rw [show u - v = Real.sqrt Bsq * (h * (Real.sqrt vh / Real.sqrt Bsq - 1) + (h - x / Bsq)) by
        rw [hu_eq, hv_eq']; ring,
      abs_mul, abs_of_pos hB_pos]
    calc Real.sqrt Bsq * |h * (Real.sqrt vh / Real.sqrt Bsq - 1) + (h - x / Bsq)|
        ≤ Real.sqrt Bsq * (h * |Real.sqrt vh / Real.sqrt Bsq - 1| + |h - x / Bsq|) := by
          gcongr; exact (abs_add_le _ _).trans (by rw [abs_mul, abs_of_pos hh0])
      _ ≤ Real.sqrt Bsq * (h * (25 * h) + (25 / 2 : ℝ) * h ^ 2) := by gcongr
      _ = (75 / 2 : ℝ) * Real.sqrt Bsq * h ^ 2 := by ring
  refine (abs_log_millsRatio_sub_le hu_nn hv_nn).trans ?_
  rw [div_le_iff₀ hden_pos]
  calc 2 * |u - v| ≤ 2 * ((75 / 2 : ℝ) * Real.sqrt Bsq * h ^ 2) := by linarith
    _ = 150 * h * ((1 / 2 : ℝ) * (Real.sqrt Bsq * h)) := by ring
    _ ≤ 150 * h * (min u v + 1) := mul_le_mul_of_nonneg_left hden_ge (by positivity)

/-- Two-sided relative Cramér moderate-deviation tail bounds for `(finsetSumLaw μ).real (Ioi x)`
compared with `gaussianQ (x / √Bsq)`, with universal constants `c₂`, `C₆`, `B₀` independent of `n`
and `μ`. -/
theorem sakhanenko_cramer_rel_tail_bounds :
    ∃ (c₂ C₆ B₀ : ℝ), 0 < c₂ ∧ 0 < C₆ ∧ 1 ≤ B₀ ∧
      ∀ {n : ℕ} {μ : Fin n → Measure ℝ}, IsSakhanenkoSum μ 1 →
        let Bsq : ℝ := ∫ x, x ^ 2 ∂finsetSumLaw μ
        let B : ℝ := Real.sqrt Bsq
        B₀ ≤ B → ∀ {x : ℝ}, 0 < x → x ≤ c₂ * Bsq →
          Real.exp (-C₆ * (1 / B + x / Bsq + x ^ 3 / Bsq ^ 2)) * gaussianQ (x / B) ≤
            (finsetSumLaw μ).real (Ioi x) ∧
          (finsetSumLaw μ).real (Ioi x) ≤
            Real.exp (C₆ * (1 / B + x / Bsq + x ^ 3 / Bsq ^ 2)) * gaussianQ (x / B) := by
  let Cbe : ℝ := 27 * (2 : ℝ) ^ (3 / 2 : ℝ) * 20
  have hCbe_pos : 0 < Cbe := by positivity
  let c₂ : ℝ := min (1 / 100 : ℝ) (1 / (96 * Cbe))
  let B₀ : ℝ := max 1 (24 * Cbe)
  let C₆ : ℝ := max (12 * Cbe) (max (300 + 48 * Cbe) 48)
  refine ⟨c₂, C₆, B₀, lt_min (by norm_num) (by positivity),
    lt_of_lt_of_le (by positivity) (le_max_left _ _), le_max_left _ _, ?_⟩
  intro n μ hs Bsq B hB x hx0 hx1
  have hBsq_pos : 0 < Bsq := hs.integral_sq_finsetSumLaw_pos
  have hB_pos : 0 < B := Real.sqrt_pos.mpr hBsq_pos
  have hB_sq : B ^ 2 = Bsq := Real.sq_sqrt hBsq_pos.le
  have hx_le_100 : |x| ≤ (1 / 100 : ℝ) * Bsq := by
    rw [abs_of_pos hx0]
    exact hx1.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hBsq_pos.le)
  obtain ⟨h, hh_abs, hμh_eq, hh_ge_u, hh_le_u, hh_nonneg⟩ :=
    cramer_invert_mean_finsetSumLaw hs hx_le_100
  have hh0 : 0 < h := by
    have h1 := (show 0 < (1 / 2 : ℝ) * |x| / Bsq by positivity).trans_le hh_ge_u
    rwa [abs_of_nonneg (hh_nonneg hx0.le)] at h1
  have hh_le_150 : h ≤ 1 / 50 := by rwa [abs_of_pos hh0] at hh_abs
  have hh_le_2x : h ≤ 2 * x / Bsq := by rwa [abs_of_pos hh0, abs_of_pos hx0] at hh_le_u
  have hh_le_c2 : h ≤ 1 / (48 * Cbe) := by
    have h1 : x / Bsq ≤ 1 / (96 * Cbe) := (div_le_iff₀ hBsq_pos).mpr
      (hx1.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hBsq_pos.le))
    calc h ≤ 2 * x / Bsq := hh_le_2x
      _ = 2 * (x / Bsq) := mul_div_assoc 2 x Bsq
      _ ≤ 2 * (1 / (96 * Cbe)) := mul_le_mul_of_nonneg_left h1 (by norm_num)
      _ = 1 / (48 * Cbe) := by field_simp [hCbe_pos.ne']; ring
  have happrox := sakhanenko_cramer_tail_approx_le hs hh0 hh_le_150
  dsimp only at happrox; rw [hμh_eq] at happrox
  set μh := deriv (cgf id (finsetSumLaw μ)) h
  set vh := iteratedDeriv 2 (cgf id (finsetSumLaw μ)) h
  set σ := Real.sqrt vh; set u := h * σ; set v := x / B
  have hvh_bounds := iteratedDeriv_two_cgf_finsetSumLaw_bounds hs hh_abs
  dsimp only at hvh_bounds
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by linarith [hvh_bounds.1])
  have hσ_le : σ ≤ 2 * B := by
    dsimp only [σ]
    calc Real.sqrt vh ≤ Real.sqrt (4 * Bsq) := Real.sqrt_le_sqrt (by linarith [hvh_bounds.2])
      _ = Real.sqrt (2 ^ 2 * B ^ 2) := by rw [hB_sq]; norm_num
      _ = 2 * B := by rw [← mul_pow, Real.sqrt_sq (by positivity)]
  set E₀ : ℝ := Real.exp (cgf id (finsetSumLaw μ) h - h * μh)
  set M₀ : ℝ := Real.exp (u ^ 2 / 2) * gaussianQ u
  set ε : ℝ := (2 * Cbe / B) / M₀
  have hE₀_pos : 0 < E₀ := Real.exp_pos _
  have hM₀_pos : 0 < M₀ := mul_pos (Real.exp_pos _) (gaussianQ_pos u)
  have hε_nn : 0 ≤ ε := by positivity
  have hε_le := sakhanenko_cramer_rel_eps_le hCbe_pos hB_pos hh0 hσ_pos hσ_le
  dsimp only at hε_le
  have hε_half : ε ≤ 1 / 2 := by
    have h1 := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 24 * Cbe)
      ((le_max_right 1 (24 * Cbe)).trans hB)
    have h2 : 2 * h ≤ 1 / (24 * Cbe) := by
      have : 2 * (1 / (48 * Cbe)) = 1 / (24 * Cbe) := by field_simp [hCbe_pos.ne']; ring
      linarith
    have h4 : 6 * Cbe * (1 / (24 * Cbe) + 1 / (24 * Cbe)) = 1 / 2 := by
      field_simp [hCbe_pos.ne']; ring
    exact hε_le.trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity)).trans_eq h4)
  have hratio := sakhanenko_cramer_main_ratio_eq hBsq_pos (cgf id (finsetSumLaw μ) h) h μh u v
    (by rw [hμh_eq])
  set Δ₁ : ℝ := cgf id (finsetSumLaw μ) h - h * μh + μh ^ 2 / (2 * Bsq)
  set Δ₂ : ℝ := Real.log (millsRatio u) - Real.log (millsRatio v)
  have hΔ₁ : |Δ₁| ≤ 48 * (x ^ 3 / Bsq ^ 2) := by
    have h1 := sakhanenko_cramer_exponent_error_le hs hh0 hh_le_150; dsimp only at h1
    have hh3_le : Bsq * h ^ 3 ≤ 8 * (x ^ 3 / Bsq ^ 2) :=
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh0.le hh_le_2x 3) hBsq_pos.le).trans_eq
        (by field_simp [hBsq_pos.ne']; ring)
    linarith
  have hΔ₂ : |Δ₂| ≤ 300 * (x / Bsq) := by
    have hx_ge : (1 / 2 : ℝ) * Bsq * h ≤ x := by rw [le_div_iff₀ hBsq_pos] at hh_le_2x; linarith
    have h1 := sakhanenko_cramer_log_millsRatio_error_le hs hh0 hh_le_150 hx_ge hμh_eq
    dsimp only at h1
    calc |Δ₂| ≤ 150 * h := h1
      _ ≤ 150 * (2 * x / Bsq) := mul_le_mul_of_nonneg_left hh_le_2x (by norm_num)
      _ = 300 * (x / Bsq) := by ring
  set Err : ℝ := C₆ * (1 / B + x / Bsq + x ^ 3 / Bsq ^ 2)
  have htot : |Δ₁| + |Δ₂| + 2 * ε ≤ Err := by
    have h2ε : 2 * ε ≤ 12 * Cbe * (1 / B) + 48 * Cbe * (x / Bsq) := by
      calc 2 * ε ≤ 2 * (6 * Cbe * (1 / B + 2 * h)) := mul_le_mul_of_nonneg_left hε_le (by norm_num)
        _ = 12 * Cbe * (1 / B) + 24 * Cbe * h := by ring
        _ ≤ 12 * Cbe * (1 / B) + 24 * Cbe * (2 * x / Bsq) := by gcongr
        _ = 12 * Cbe * (1 / B) + 48 * Cbe * (x / Bsq) := by ring
    have ha : 12 * Cbe * (1 / B) ≤ C₆ * (1 / B) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    have hb : (300 + 48 * Cbe) * (x / Bsq) ≤ C₆ * (x / Bsq) :=
      mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (by positivity)
    have hc : 48 * (x ^ 3 / Bsq ^ 2) ≤ C₆ * (x ^ 3 / Bsq ^ 2) :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)
    have hErr_eq : Err = C₆ * (1 / B) + C₆ * (x / Bsq) + C₆ * (x ^ 3 / Bsq ^ 2) := by
      dsimp only [Err]; ring
    linarith
  have hε_eq : ε * (E₀ * M₀) = E₀ * (2 * Cbe / B) := by dsimp only [ε]; field_simp [hM₀_pos.ne']
  have hE₀_eq : E₀ = Real.exp (cgf id (finsetSumLaw μ) h - h * x) := by dsimp only [E₀]; rw [hμh_eq]
  have happrox' : |(finsetSumLaw μ).real (Ioi x) - E₀ * M₀| ≤ E₀ * (2 * Cbe / B) := by
    rw [hE₀_eq]; exact happrox
  have hmul_lo : (1 - ε) * (E₀ * M₀) ≤ (finsetSumLaw μ).real (Ioi x) := by
    have hsub := (abs_le.mp happrox').1; linarith
  have hmul_hi : (finsetSumLaw μ).real (Ioi x) ≤ (1 + ε) * (E₀ * M₀) := by
    have hsub := (abs_le.mp happrox').2; linarith
  have hQ_pos : 0 < gaussianQ v := gaussianQ_pos v
  constructor
  · rw [show -C₆ * (1 / B + x / Bsq + x ^ 3 / Bsq ^ 2) = -Err by dsimp only [Err]; ring]
    calc Real.exp (-Err) * gaussianQ v
        ≤ Real.exp (-2 * ε + (Δ₁ + Δ₂)) * gaussianQ v := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith [neg_abs_le Δ₁, neg_abs_le Δ₂])) hQ_pos.le
      _ = Real.exp (-2 * ε) * (E₀ * M₀) := by rw [Real.exp_add, mul_assoc, ← hratio]
      _ ≤ (1 - ε) * (E₀ * M₀) := mul_le_mul_of_nonneg_right
          (exp_neg_two_mul_le_one_sub hε_nn hε_half) (mul_pos hE₀_pos hM₀_pos).le
      _ ≤ (finsetSumLaw μ).real (Ioi x) := hmul_lo
  · calc (finsetSumLaw μ).real (Ioi x) ≤ (1 + ε) * (E₀ * M₀) := hmul_hi
      _ ≤ Real.exp ε * (E₀ * M₀) := mul_le_mul_of_nonneg_right
          (by linarith [Real.add_one_le_exp ε]) (mul_pos hE₀_pos hM₀_pos).le
      _ = Real.exp (ε + (Δ₁ + Δ₂)) * gaussianQ v := by rw [hratio, ← mul_assoc, ← Real.exp_add]
      _ ≤ Real.exp Err * gaussianQ v := mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.mpr (by linarith [le_abs_self Δ₁, le_abs_self Δ₂])) hQ_pos.le

end TiltedBerryEsseen

end ProbabilityTheory
