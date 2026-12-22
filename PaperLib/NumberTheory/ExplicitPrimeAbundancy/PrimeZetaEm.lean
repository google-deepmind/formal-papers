/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaMellinKernel
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Complex.SummableUniformlyOn
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import TauCeti.NumberTheory.LSeries.RiemannZeta.Basic
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Order-4 Euler-Maclaurin Formula for the Riemann Zeta Function

This module establishes the order-4 Euler-Maclaurin summation formula for `riemannZeta s`
on the half-plane `0 < s.re` (`s ≠ 1`) via four-fold integration by parts on unit intervals
and analytic continuation through `riemannZeta₁`, together with an explicit rational-friendly
remainder bound and sign certification theorems for Hardy's `Z`-function.

## Main declarations

* `ExplicitPrimeAbundancy.em4MainSum`: main finite sum plus Euler-Maclaurin correction terms.
* `ExplicitPrimeAbundancy.thetaMain`: leading Stirling phase
  `(t / 2) log(t / (2π)) - t / 2 - π / 8`.
* `ExplicitPrimeAbundancy.riemannZeta_eq_em4`: exact order-4 Euler-Maclaurin identity on `Re s > 0`.
* `ExplicitPrimeAbundancy.norm_riemannZeta_sub_em4MainSum_le`:
  explicit remainder bound on `Re s = 1/2`.
* `ExplicitPrimeAbundancy.hardyZ_pos_of_em4`, `ExplicitPrimeAbundancy.hardyZ_neg_of_em4`:
  sign certification for `hardyZ t` from `em4MainSum`.
-/

open Complex Real Filter Set Topology MeasureTheory
open scoped Real Interval

namespace ExplicitPrimeAbundancy

public section

/-- Main finite sum and order-4 Euler-Maclaurin boundary terms for `ζ(s)` with cutoff `N`. -/
noncomputable def em4MainSum (s : ℂ) (N : ℕ) : ℂ :=
  (∑ n ∈ Finset.range (N - 1), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) +
    ((1 / 2 : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (-s) +
    ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
    (s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1) -
    (s * (s + 1) * (s + 2) / 720) * ((N : ℝ) : ℂ) ^ (-s - 3)

/-- Unfolding identity for `em4MainSum`. -/
theorem em4MainSum_eq (s : ℂ) (N : ℕ) :
    em4MainSum s N =
      (∑ n ∈ Finset.range (N - 1), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) +
        ((1 / 2 : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (-s) +
        ((N : ℝ) : ℂ) ^ (1 - s) / (s - 1) +
        (s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1) -
        (s * (s + 1) * (s + 2) / 720) * ((N : ℝ) : ℂ) ^ (-s - 3) := by
  rw [em4MainSum]

/-- Leading asymptotic phase `(t / 2) * log (t / (2π)) - t / 2 - π / 8` for `riemannSiegelTheta`. -/
noncomputable def thetaMain (t : ℝ) : ℝ :=
  (t / 2) * Real.log (t / (2 * π)) - t / 2 - π / 8

/-- Unfolding identity for `thetaMain`. -/
theorem thetaMain_eq (t : ℝ) :
    thetaMain t = (t / 2) * Real.log (t / (2 * π)) - t / 2 - π / 8 := by
  rw [thetaMain]

private noncomputable def emPoly1 (u : ℝ) : ℝ := u - 1 / 2

private noncomputable def emPoly2 (u : ℝ) : ℝ := (u ^ 2 - u + 1 / 6) / 2

private noncomputable def emPoly3 (u : ℝ) : ℝ := (u ^ 3 - 3 / 2 * u ^ 2 + 1 / 2 * u) / 6

private noncomputable def emPoly4 (u : ℝ) : ℝ := (u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30) / 24

private lemma abs_emPoly4_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |emPoly4 u| ≤ 1 / 720 := by
  have h1 : 0 ≤ u * (1 - u) := mul_nonneg hu0 (by linarith)
  have h2 : u * (1 - u) ≤ 1 / 4 := by nlinarith [sq_nonneg (u - 1 / 2)]
  have h3 : (u * (1 - u)) ^ 2 ≤ 1 / 16 := by nlinarith
  have h4 : u ^ 4 - 2 * u ^ 3 + u ^ 2 = (u * (1 - u)) ^ 2 := by ring
  rw [emPoly4, abs_le]
  constructor <;> nlinarith [sq_nonneg (u * (1 - u))]

private lemma hasDerivAt_emPoly1_c (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (emPoly1 x : ℂ)) 1 u := by
  have h : HasDerivAt emPoly1 1 u := (hasDerivAt_id u).sub_const (1 / 2 : ℝ)
  simpa using h.ofReal_comp

private lemma hasDerivAt_emPoly2_c (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (emPoly2 x : ℂ)) (emPoly1 u : ℂ) u := by
  have h : HasDerivAt emPoly2 (emPoly1 u) u := by
    have h1 := (((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).add_const (1 / 6 : ℝ)).div_const 2
    refine h1.congr_deriv ?_
    simp [emPoly1]; ring
  exact h.ofReal_comp

private lemma hasDerivAt_emPoly3_c (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (emPoly3 x : ℂ)) (emPoly2 u : ℂ) u := by
  have h : HasDerivAt emPoly3 (emPoly2 u) u := by
    have h1 := ((((hasDerivAt_pow 3 u).sub ((hasDerivAt_pow 2 u).const_mul (3 / 2 : ℝ))).add
      ((hasDerivAt_id u).const_mul (1 / 2 : ℝ)))).div_const 6
    refine h1.congr_deriv ?_
    simp [emPoly2]; ring
  exact h.ofReal_comp

private lemma hasDerivAt_emPoly4_c (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ (emPoly4 x : ℂ)) (emPoly3 u : ℂ) u := by
  have h : HasDerivAt emPoly4 (emPoly3 u) u := by
    have h1 := (((((hasDerivAt_pow 4 u).sub ((hasDerivAt_pow 3 u).const_mul (2 : ℝ))).add
      (hasDerivAt_pow 2 u)).sub_const (1 / 30 : ℝ))).div_const 24
    refine h1.congr_deriv ?_
    simp [emPoly3]; ring
  exact h.ofReal_comp

private lemma continuous_emPoly1_c : Continuous (fun x : ℝ ↦ (emPoly1 x : ℂ)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_emPoly1_c x).continuousAt

private lemma continuous_emPoly2_c : Continuous (fun x : ℝ ↦ (emPoly2 x : ℂ)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_emPoly2_c x).continuousAt

private lemma continuous_emPoly3_c : Continuous (fun x : ℝ ↦ (emPoly3 x : ℂ)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_emPoly3_c x).continuousAt

private lemma continuous_emPoly4_c : Continuous (fun x : ℝ ↦ (emPoly4 x : ℂ)) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_emPoly4_c x).continuousAt

private lemma hasDerivAt_shift_cpow {a : ℝ} (ha : 0 < a) (w : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x : ℝ ↦ ((a + x : ℝ) : ℂ) ^ w)
      (w * ((a + u : ℝ) : ℂ) ^ (w - 1)) u := by
  have hmem : ((a + u : ℝ) : ℂ) ∈ slitPlane := Or.inl (by simp; linarith)
  have h1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ w) (w * ((a + u : ℝ) : ℂ) ^ (w - 1)) (a + u) :=
    (Complex.hasStrictDerivAt_cpow_const (c := w) hmem).hasDerivAt.comp_ofReal
  have h2 := h1.scomp u ((hasDerivAt_id' u).const_add a)
  simpa only [Function.comp_def, one_smul] using h2

private lemma continuousOn_shift_cpow {a : ℝ} (ha : 0 < a) (w : ℂ) :
    ContinuousOn (fun x : ℝ ↦ ((a + x : ℝ) : ℂ) ^ w) (Set.uIcc (0 : ℝ) 1) := by
  intro u hu
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
  exact (hasDerivAt_shift_cpow ha w hu.1).continuousAt.continuousWithinAt

/-- Single unit-interval order-4 Euler-Maclaurin step on `[a, a + 1]` for `0 < a` and `s ≠ 1`. -/
private lemma em4_unit_step {a : ℝ} (ha : 0 < a) {s : ℂ} (hs1 : s ≠ 1) :
    ((1 / 2 : ℝ) : ℂ) * ((a : ℂ) ^ (-s) + ((a + 1 : ℝ) : ℂ) ^ (-s)) =
      ((a : ℂ) ^ (1 - s) - ((a + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
      (s / 12) * ((a : ℂ) ^ (-s - 1) - ((a + 1 : ℝ) : ℂ) ^ (-s - 1)) -
      (s * (s + 1) * (s + 2) / 720) * ((a : ℂ) ^ (-s - 3) - ((a + 1 : ℝ) : ℂ) ^ (-s - 3)) -
      s * (s + 1) * (s + 2) * (s + 3) *
        ∫ u : ℝ in (0 : ℝ)..1, ((emPoly4 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 4) := by
  have hmem01 : ∀ u ∈ Set.uIcc (0 : ℝ) 1, 0 ≤ u := fun u hu ↦ by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu; exact hu.1
  have hint_g0 : ∫ u : ℝ in (0 : ℝ)..1, ((a + u : ℝ) : ℂ) ^ (-s) =
      ((a : ℂ) ^ (1 - s) - ((a + 1 : ℝ) : ℂ) ^ (1 - s)) / (s - 1) := by
    have hs1' : 1 - s ≠ 0 := sub_ne_zero.mpr hs1.symm
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ ((a + x : ℝ) : ℂ) ^ (1 - s) / (1 - s))
          (((a + u : ℝ) : ℂ) ^ (-s)) u := by
      intro u hu
      have h1 := (hasDerivAt_shift_cpow ha (1 - s) (hmem01 u hu)).div_const (1 - s)
      refine h1.congr_deriv ?_
      rw [show (1 - s) - 1 = -s by ring, mul_div_cancel_left₀ _ hs1']
    have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (continuousOn_shift_cpow ha (-s)).intervalIntegrable
    rw [hint]
    simp only [add_zero]
    field_simp [hs1', sub_ne_zero.mpr hs1]
    ring
  have hstep1 : ∫ u : ℝ in (0 : ℝ)..1, ((a + u : ℝ) : ℂ) ^ (-s) =
      ((1 / 2 : ℝ) : ℂ) * ((a : ℂ) ^ (-s) + ((a + 1 : ℝ) : ℂ) ^ (-s)) +
      s * ∫ u : ℝ in (0 : ℝ)..1, ((emPoly1 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 1) := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (u := fun x : ℝ ↦ ((a + x : ℝ) : ℂ) ^ (-s))
      (u' := fun x : ℝ ↦ (-s) * ((a + x : ℝ) : ℂ) ^ (-s - 1))
      (v := fun x : ℝ ↦ (emPoly1 x : ℂ))
      (v' := fun _ : ℝ ↦ (1 : ℂ))
      (fun u hu ↦ hasDerivAt_shift_cpow ha (-s) (hmem01 u hu))
      (fun u _ ↦ hasDerivAt_emPoly1_c u)
      ((continuousOn_shift_cpow ha (-s - 1)).const_mul (-s)).intervalIntegrable
      continuousOn_const.intervalIntegrable
    simp only [mul_one, add_zero] at hibp
    have hp1 : (emPoly1 1 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num [emPoly1]
    have hp0 : (emPoly1 0 : ℂ) = -((1 / 2 : ℝ) : ℂ) := by norm_num [emPoly1]
    rw [hp1, hp0] at hibp
    have hrhs : ∫ x : ℝ in (0 : ℝ)..1, (-s) * ((a + x : ℝ) : ℂ) ^ (-s - 1) * (emPoly1 x : ℂ) =
        (-s) * ∫ u : ℝ in (0 : ℝ)..1, ((emPoly1 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    rw [hrhs] at hibp
    linear_combination hibp
  have hstep2 : ∫ u : ℝ in (0 : ℝ)..1, ((emPoly1 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 1) =
      ((1 / 12 : ℝ) : ℂ) * (((a + 1 : ℝ) : ℂ) ^ (-s - 1) - (a : ℂ) ^ (-s - 1)) +
      (s + 1) * ∫ u : ℝ in (0 : ℝ)..1, ((emPoly2 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2) := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (u := fun x : ℝ ↦ ((a + x : ℝ) : ℂ) ^ (-s - 1))
      (u' := fun x : ℝ ↦ (-s - 1) * ((a + x : ℝ) : ℂ) ^ (-s - 2))
      (v := fun x : ℝ ↦ (emPoly2 x : ℂ))
      (v' := fun x : ℝ ↦ (emPoly1 x : ℂ))
      (fun u hu ↦ by
        simpa [show (-s - 1) - 1 = -s - 2 by ring] using
          hasDerivAt_shift_cpow ha (-s - 1) (hmem01 u hu))
      (fun u _ ↦ hasDerivAt_emPoly2_c u)
      ((continuousOn_shift_cpow ha (-s - 2)).const_mul (-s - 1)).intervalIntegrable
      (continuous_emPoly1_c.intervalIntegrable 0 1)
    simp only [add_zero] at hibp
    have hp1 : (emPoly2 1 : ℂ) = ((1 / 12 : ℝ) : ℂ) := by norm_num [emPoly2]
    have hp0 : (emPoly2 0 : ℂ) = ((1 / 12 : ℝ) : ℂ) := by norm_num [emPoly2]
    rw [hp1, hp0] at hibp
    have hlhs : ∫ x : ℝ in (0 : ℝ)..1, ((a + x : ℝ) : ℂ) ^ (-s - 1) * (emPoly1 x : ℂ) =
        ∫ u : ℝ in (0 : ℝ)..1, ((emPoly1 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 1) := by
      congr 1; ext x; ring
    have hrhs : ∫ x : ℝ in (0 : ℝ)..1,
        (-s - 1) * ((a + x : ℝ) : ℂ) ^ (-s - 2) * (emPoly2 x : ℂ) =
        (-(s + 1)) *
          ∫ u : ℝ in (0 : ℝ)..1, ((emPoly2 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    rw [hlhs, hrhs] at hibp
    linear_combination hibp
  have hstep3 : ∫ u : ℝ in (0 : ℝ)..1, ((emPoly2 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2) =
      (s + 2) * ∫ u : ℝ in (0 : ℝ)..1, ((emPoly3 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 3) := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (u := fun x : ℝ ↦ ((a + x : ℝ) : ℂ) ^ (-s - 2))
      (u' := fun x : ℝ ↦ (-s - 2) * ((a + x : ℝ) : ℂ) ^ (-s - 3))
      (v := fun x : ℝ ↦ (emPoly3 x : ℂ))
      (v' := fun x : ℝ ↦ (emPoly2 x : ℂ))
      (fun u hu ↦ by
        simpa [show (-s - 2) - 1 = -s - 3 by ring] using
          hasDerivAt_shift_cpow ha (-s - 2) (hmem01 u hu))
      (fun u _ ↦ hasDerivAt_emPoly3_c u)
      ((continuousOn_shift_cpow ha (-s - 3)).const_mul (-s - 2)).intervalIntegrable
      (continuous_emPoly2_c.intervalIntegrable 0 1)
    simp only [add_zero] at hibp
    have hp1 : (emPoly3 1 : ℂ) = 0 := by norm_num [emPoly3]
    have hp0 : (emPoly3 0 : ℂ) = 0 := by norm_num [emPoly3]
    rw [hp1, hp0] at hibp
    have hlhs : ∫ x : ℝ in (0 : ℝ)..1, ((a + x : ℝ) : ℂ) ^ (-s - 2) * (emPoly2 x : ℂ) =
        ∫ u : ℝ in (0 : ℝ)..1, ((emPoly2 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 2) := by
      congr 1; ext x; ring
    have hrhs : ∫ x : ℝ in (0 : ℝ)..1,
        (-s - 2) * ((a + x : ℝ) : ℂ) ^ (-s - 3) * (emPoly3 x : ℂ) =
        (-(s + 2)) *
          ∫ u : ℝ in (0 : ℝ)..1, ((emPoly3 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 3) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    rw [hlhs, hrhs] at hibp
    linear_combination hibp
  have hstep4 : ∫ u : ℝ in (0 : ℝ)..1, ((emPoly3 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 3) =
      -((1 / 720 : ℝ) : ℂ) * (((a + 1 : ℝ) : ℂ) ^ (-s - 3) - (a : ℂ) ^ (-s - 3)) +
      (s + 3) * ∫ u : ℝ in (0 : ℝ)..1, ((emPoly4 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 4) := by
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := 1)
      (u := fun x : ℝ ↦ ((a + x : ℝ) : ℂ) ^ (-s - 3))
      (u' := fun x : ℝ ↦ (-s - 3) * ((a + x : ℝ) : ℂ) ^ (-s - 4))
      (v := fun x : ℝ ↦ (emPoly4 x : ℂ))
      (v' := fun x : ℝ ↦ (emPoly3 x : ℂ))
      (fun u hu ↦ by
        simpa [show (-s - 3) - 1 = -s - 4 by ring] using
          hasDerivAt_shift_cpow ha (-s - 3) (hmem01 u hu))
      (fun u _ ↦ hasDerivAt_emPoly4_c u)
      ((continuousOn_shift_cpow ha (-s - 4)).const_mul (-s - 3)).intervalIntegrable
      (continuous_emPoly3_c.intervalIntegrable 0 1)
    simp only [add_zero] at hibp
    have hp1 : (emPoly4 1 : ℂ) = -((1 / 720 : ℝ) : ℂ) := by norm_num [emPoly4]
    have hp0 : (emPoly4 0 : ℂ) = -((1 / 720 : ℝ) : ℂ) := by norm_num [emPoly4]
    rw [hp1, hp0] at hibp
    have hlhs : ∫ x : ℝ in (0 : ℝ)..1, ((a + x : ℝ) : ℂ) ^ (-s - 3) * (emPoly3 x : ℂ) =
        ∫ u : ℝ in (0 : ℝ)..1, ((emPoly3 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 3) := by
      congr 1; ext x; ring
    have hrhs : ∫ x : ℝ in (0 : ℝ)..1,
        (-s - 3) * ((a + x : ℝ) : ℂ) ^ (-s - 4) * (emPoly4 x : ℂ) =
        (-(s + 3)) *
          ∫ u : ℝ in (0 : ℝ)..1, ((emPoly4 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 4) := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; ext x; ring
    rw [hlhs, hrhs] at hibp
    linear_combination hibp
  have hc12 : ((1 / 12 : ℝ) : ℂ) = (1 : ℂ) / 12 := by push_cast; rfl
  have hc720 : ((1 / 720 : ℝ) : ℂ) = (1 : ℂ) / 720 := by push_cast; rfl
  rw [hc12] at hstep2
  rw [hc720] at hstep4
  linear_combination -hstep1 + hint_g0 - s * hstep2 - s * (s + 1) * hstep3 -
    s * (s + 1) * (s + 2) * hstep4

private lemma em4_term_norm_le {a : ℝ} (ha : 0 < a) (s : ℂ) :
    ‖∫ u : ℝ in (0 : ℝ)..1, ((emPoly4 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤
      (1 / 720 : ℝ) * ∫ u : ℝ in (0 : ℝ)..1, (a + u) ^ (-(s.re + 4)) := by
  have hbd : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ‖((emPoly4 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤
        (1 / 720 : ℝ) * (a + u) ^ (-(s.re + 4)) := by
    intro u hu
    have hau : 0 < a + u := by linarith [hu.1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hau]
    have hre : (-s - 4).re = -(s.re + 4) := by simp; ring
    rw [hre]
    exact mul_le_mul_of_nonneg_right (abs_emPoly4_le hu.1.le hu.2) (by positivity)
  have hint_r : IntervalIntegrable (fun u : ℝ ↦ (1 / 720 : ℝ) * (a + u) ^ (-(s.re + 4)))
      volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    exact (continuousAt_const.mul ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by simp; linarith [hu.1])))).continuousWithinAt
  have h1 := intervalIntegral.norm_integral_le_of_norm_le (a := (0 : ℝ)) (b := 1)
    (by norm_num) (Eventually.of_forall hbd) hint_r
  simpa [intervalIntegral.integral_const_mul] using h1

private lemma em4_term_norm_le_inv_pow4 {a : ℝ} (ha : 1 ≤ a) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ u : ℝ in (0 : ℝ)..1, ((emPoly4 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤
      (1 / 720 : ℝ) * a ^ (-4 : ℝ) := by
  have ha0 : 0 < a := by linarith
  have h1 := em4_term_norm_le ha0 s
  have h2 : ∫ u : ℝ in (0 : ℝ)..1, (a + u) ^ (-(s.re + 4)) ≤ a ^ (-4 : ℝ) := by
    have hint : IntervalIntegrable (fun u : ℝ ↦ (a + u) ^ (-(s.re + 4))) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable ?_
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      exact ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl (by simp; linarith [hu.1]))).continuousWithinAt
    have hle := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) (by norm_num)
      hint intervalIntegrable_const fun u hu ↦ by
        have hau1 : 1 ≤ a + u := by linarith [hu.1]
        calc (a + u) ^ (-(s.re + 4)) ≤ (a + u) ^ (-4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hau1 (by linarith)
          _ ≤ a ^ (-4 : ℝ) := by
              rw [Real.rpow_neg (by linarith), Real.rpow_neg ha0.le]
              exact inv_anti₀ (Real.rpow_pos_of_pos ha0 _)
                (Real.rpow_le_rpow ha0.le (by linarith [hu.1]) (by norm_num))
    simpa using hle
  exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))

private lemma integral_rpow_unit {a α : ℝ} (ha : 0 < a) (hα : 1 < α) :
    ∫ u : ℝ in (0 : ℝ)..1, (a + u) ^ (-α) =
      (a ^ (1 - α) - (a + 1) ^ (1 - α)) / (α - 1) := by
  have hα' : 1 - α ≠ 0 := by linarith
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (a + x) ^ (1 - α) / (1 - α)) ((a + u) ^ (-α)) u := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have h1 : HasDerivAt (fun x : ℝ ↦ (a + x) ^ (1 - α) / (1 - α))
        (1 * (1 - α) * (a + u) ^ ((1 - α) - 1) / (1 - α)) u :=
      (((hasDerivAt_id u).const_add a).rpow_const
        (Or.inl (by simp; linarith [hu.1]))).div_const (1 - α)
    refine h1.congr_deriv ?_
    rw [show (1 - α) - 1 = -α by ring, one_mul, mul_div_cancel_left₀ _ hα']
  have hcont : ContinuousOn (fun x : ℝ ↦ (a + x) ^ (-α)) (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    exact ((continuousAt_const.add continuousAt_id).rpow_const
      (Or.inl (by simp; linarith [hu.1]))).continuousWithinAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable, add_zero]
  field_simp [hα', show α - 1 ≠ 0 by linarith]
  ring

private lemma em4_unit_int_differentiableAt {a : ℝ} (ha : 1 ≤ a) {s₀ : ℂ} (hs₀ : 0 < s₀.re) :
    DifferentiableAt ℂ
      (fun s : ℂ ↦ ∫ u : ℝ in (0 : ℝ)..1, ((emPoly4 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 4))
      s₀ := by
  have ha0 : 0 < a := by linarith
  set F : ℂ → ℝ → ℂ := fun s u ↦ ((emPoly4 u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 4)
  set F' : ℂ → ℝ → ℂ := fun s u ↦
    -((emPoly4 u : ℝ) : ℂ) * (Complex.log ((a + u : ℝ) : ℂ) * ((a + u : ℝ) : ℂ) ^ (-s - 4))
  set B : ℝ := (1 / 720 : ℝ) * Real.log (a + 1)
  have hF_cont : ∀ s : ℂ, ContinuousOn (F s) (Set.uIcc (0 : ℝ) 1) := fun s ↦
    continuous_emPoly4_c.continuousOn.mul (continuousOn_shift_cpow ha0 (-s - 4))
  have hF'_cont : ContinuousOn (F' s₀) (Set.uIcc (0 : ℝ) 1) := by
    have hp : ContinuousOn (fun u : ℝ ↦ -((emPoly4 u : ℝ) : ℂ)) (Set.uIcc (0 : ℝ) 1) :=
      continuous_emPoly4_c.neg.continuousOn
    have hlog : ContinuousOn (fun u : ℝ ↦ Complex.log ((a + u : ℝ) : ℂ)) (Set.uIcc (0 : ℝ) 1) := by
      intro u hu
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
      have h1 : ContinuousAt (fun x : ℝ ↦ ((a + x : ℝ) : ℂ)) u := by fun_prop
      have hclog : ContinuousAt Complex.log ((a + u : ℝ) : ℂ) :=
        (Complex.hasDerivAt_log (Or.inl (by simp; linarith [hu.1]))).continuousAt
      exact (ContinuousAt.comp (g := Complex.log) (f := fun x : ℝ ↦ ((a + x : ℝ) : ℂ))
        hclog h1).continuousWithinAt
    exact hp.mul (hlog.mul (continuousOn_shift_cpow ha0 (-s₀ - 4)))
  have hF_diff : ∀ u ∈ Set.uIoc (0 : ℝ) 1, ∀ s ∈ Metric.ball s₀ 1,
      HasDerivAt (fun z : ℂ ↦ F z u) (F' s u) s := by
    intro u hu s _
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hne : ((a + u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith [hu.1])
    have hexp : HasDerivAt (fun z : ℂ ↦ -z - 4) (-1) s := by
      simpa using (hasDerivAt_id s).neg.sub_const (4 : ℂ)
    have hcp := hexp.const_cpow (c := ((a + u : ℝ) : ℂ)) (Or.inl hne)
    refine (hcp.const_mul ((emPoly4 u : ℝ) : ℂ)).congr_deriv ?_
    simp only [F']; ring
  have hF'_bd : ∀ u ∈ Set.uIoc (0 : ℝ) 1, ∀ s ∈ Metric.ball s₀ 1, ‖F' s u‖ ≤ B := by
    intro u hu s hs
    rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
    have hau1 : 1 ≤ a + u := by linarith [hu.1]
    have hau0 : 0 < a + u := by linarith
    have hdist : |s.re - s₀.re| < 1 := by
      have h1 : |s.re - s₀.re| ≤ ‖s - s₀‖ := by
        simpa [Complex.sub_re] using Complex.abs_re_le_norm (s - s₀)
      exact h1.trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hs)
    have hsre : -(s.re + 4) ≤ 0 := by linarith [(abs_lt.mp hdist).1]
    have hp4 : ‖((emPoly4 u : ℝ) : ℂ)‖ ≤ 1 / 720 := by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_emPoly4_le hu.1.le hu.2
    have hlog_le : ‖Complex.log ((a + u : ℝ) : ℂ)‖ ≤ Real.log (a + 1) := by
      rw [← Complex.ofReal_log hau0.le, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (Real.log_nonneg hau1)]
      exact Real.log_le_log hau0 (by linarith [hu.2])
    have hpow_le : ‖((a + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤ 1 := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hau0,
        show (-s - 4).re = -(s.re + 4) by simp; ring]
      exact Real.rpow_le_one_of_one_le_of_nonpos hau1 hsre
    simp only [F', norm_mul, norm_neg, B]
    have h2 : ‖Complex.log ((a + u : ℝ) : ℂ)‖ * ‖((a + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤
        Real.log (a + 1) * 1 :=
      mul_le_mul hlog_le hpow_le (norm_nonneg _) (Real.log_nonneg (by linarith))
    rw [mul_one] at h2
    exact mul_le_mul hp4 h2 (by positivity) (by norm_num)
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := (0 : ℝ)) (b := 1) (x₀ := s₀) (s := Metric.ball s₀ 1)
    (F := F) (F' := F') (bound := fun _ : ℝ ↦ B)
    (Metric.ball_mem_nhds s₀ zero_lt_one)
    (Eventually.of_forall fun s ↦
      ((hF_cont s).mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (hF_cont s₀).intervalIntegrable
    ((hF'_cont.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Eventually.of_forall hF'_bd)
    intervalIntegrable_const
    (Eventually.of_forall hF_diff)
  exact hres.2.differentiableAt

private lemma em4_tsum_differentiableOn {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ
      (fun s : ℂ ↦ ∑' k : ℕ, ∫ u : ℝ in (0 : ℝ)..1,
        ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4))
      {s : ℂ | 0 < s.re} := by
  have hopen : IsOpen {s : ℂ | 0 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hsum4 : Summable (fun k : ℕ ↦ (1 / 720 : ℝ) * (((N + k : ℕ) : ℝ) ^ (-4 : ℝ))) := by
    have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (4 : ℝ))⁻¹) :=
      (Real.summable_nat_rpow_inv (p := 4)).mpr (by norm_num)
    have h2 := h1.comp_injective (add_right_injective N)
    refine (h2.mul_left (1 / 720 : ℝ)).congr fun k ↦ ?_
    simp
  have hloc : SummableLocallyUniformlyOn
      (fun (k : ℕ) (s : ℂ) ↦ ∫ u : ℝ in (0 : ℝ)..1,
        ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4))
      {s : ℂ | 0 < s.re} := by
    refine SummableLocallyUniformlyOn_of_locally_bounded hopen fun K hK _ ↦ ?_
    refine ⟨fun k ↦ (1 / 720 : ℝ) * (((N + k : ℕ) : ℝ) ^ (-4 : ℝ)), hsum4, fun k s hs ↦ ?_⟩
    have ha : (1 : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + k)
    exact em4_term_norm_le_inv_pow4 ha (hK hs)
  refine hloc.differentiableOn hopen fun k s hs ↦ ?_
  have ha : (1 : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + k)
  exact em4_unit_int_differentiableAt ha hs

private lemma sum_half_add_succ {α : Type*} [CommRing α] (c : α) (g : ℕ → α) (M : ℕ) :
    ∑ k ∈ Finset.range M, c * (g k + g (k + 1)) =
      2 * c * (∑ k ∈ Finset.range M, g k) - c * g 0 + c * g M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma tendsto_add_left_atTop_nat (N : ℕ) :
    Tendsto (fun M : ℕ ↦ N + M) atTop atTop :=
  (tendsto_add_atTop_nat N).congr fun M ↦ add_comm M N

private lemma tendsto_nat_add_cpow_zero (N : ℕ) {w : ℂ} (hw : w.re < 0) :
    Tendsto (fun M : ℕ ↦ (((N + M : ℕ) : ℝ) : ℂ) ^ w) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun x : ℝ ↦ x ^ w.re) atTop (𝓝 0) := by
    simpa only [neg_neg] using tendsto_rpow_neg_atTop (by linarith : 0 < -w.re)
  have h2 : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_left_atTop_nat N)
  refine (h1.comp h2).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with M hM
  have hpos : (0 : ℝ) < ((N + M : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + M)
  change ((N + M : ℕ) : ℝ) ^ w.re = ‖(((N + M : ℕ) : ℝ) : ℂ) ^ w‖
  exact (Complex.norm_cpow_eq_rpow_re_of_pos hpos w).symm

private lemma riemannZeta_eq_em4_of_one_lt_re {s : ℂ} (hs : 1 < s.re) {N : ℕ} (hN : 1 ≤ N) :
    riemannZeta s =
      em4MainSum s N -
      s * (s + 1) * (s + 2) * (s + 3) *
        ∑' k : ℕ, ∫ u : ℝ in (0 : ℝ)..1,
          ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4) := by
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hrem_sum : Summable (fun k : ℕ ↦ ∫ u : ℝ in (0 : ℝ)..1,
      ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)) := by
    have hsum4 : Summable (fun k : ℕ ↦ (1 / 720 : ℝ) * (((N + k : ℕ) : ℝ) ^ (-4 : ℝ))) := by
      have h1 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (4 : ℝ))⁻¹) :=
        (Real.summable_nat_rpow_inv (p := 4)).mpr (by norm_num)
      refine ((h1.comp_injective (add_right_injective N)).mul_left (1 / 720 : ℝ)).congr fun k ↦ ?_
      simp
    refine Summable.of_norm_bounded hsum4 fun k ↦ ?_
    have ha : (1 : ℝ) ≤ ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N + k)
    exact em4_term_norm_le_inv_pow4 ha (by linarith)
  have hfinite : ∀ M : ℕ,
      (∑ n ∈ Finset.range (N - 1 + M), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) =
        (∑ n ∈ Finset.range (N - 1), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) +
        ((1 / 2 : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (-s) -
        ((1 / 2 : ℝ) : ℂ) * (((N + M : ℕ) : ℝ) : ℂ) ^ (-s) +
        (((N : ℝ) : ℂ) ^ (1 - s) - (((N + M : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
        (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + M : ℕ) : ℝ) : ℂ) ^ (-s - 1)) -
        (s * (s + 1) * (s + 2) / 720) *
          (((N : ℝ) : ℂ) ^ (-s - 3) - (((N + M : ℕ) : ℝ) : ℂ) ^ (-s - 3)) -
        s * (s + 1) * (s + 2) * (s + 3) *
          ∑ k ∈ Finset.range M, ∫ u : ℝ in (0 : ℝ)..1,
            ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4) := by
    intro M
    have hsplit : ∑ n ∈ Finset.range (N - 1 + M), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) =
        (∑ n ∈ Finset.range (N - 1), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) +
        ∑ k ∈ Finset.range M, (((N + k : ℕ) : ℝ) : ℂ) ^ (-s) := by
      rw [Finset.sum_range_add]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      congr 1
      have hcast : ((N - 1 + k : ℕ) : ℝ) + 1 = ((N + k : ℕ) : ℝ) := by
        have hnat : N - 1 + k + 1 = N + k := by omega
        exact_mod_cast hnat
      rw [hcast]
    have hstep_sum :
        ∑ k ∈ Finset.range M, ((1 / 2 : ℝ) : ℂ) *
          ((((N + k : ℕ) : ℝ) : ℂ) ^ (-s) + (((N + (k + 1) : ℕ) : ℝ) : ℂ) ^ (-s)) =
        ((((N : ℝ) : ℂ) ^ (1 - s) - (((N + M : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1)) +
        (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + M : ℕ) : ℝ) : ℂ) ^ (-s - 1)) -
        (s * (s + 1) * (s + 2) / 720) *
          (((N : ℝ) : ℂ) ^ (-s - 3) - (((N + M : ℕ) : ℝ) : ℂ) ^ (-s - 3)) -
        s * (s + 1) * (s + 2) * (s + 3) *
          ∑ k ∈ Finset.range M, ∫ u : ℝ in (0 : ℝ)..1,
            ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4) := by
      have hpt : ∀ k : ℕ, ((1 / 2 : ℝ) : ℂ) *
            ((((N + k : ℕ) : ℝ) : ℂ) ^ (-s) + (((N + (k + 1) : ℕ) : ℝ) : ℂ) ^ (-s)) =
          (((((N + k : ℕ) : ℝ) : ℂ) ^ (1 - s) -
              (((N + (k + 1) : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1)) +
          (s / 12) * ((((N + k : ℕ) : ℝ) : ℂ) ^ (-s - 1) -
              (((N + (k + 1) : ℕ) : ℝ) : ℂ) ^ (-s - 1)) -
          (s * (s + 1) * (s + 2) / 720) * ((((N + k : ℕ) : ℝ) : ℂ) ^ (-s - 3) -
              (((N + (k + 1) : ℕ) : ℝ) : ℂ) ^ (-s - 3)) -
          s * (s + 1) * (s + 2) * (s + 3) *
            ∫ u : ℝ in (0 : ℝ)..1,
              ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4) := by
        intro k
        have ha : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + k)
        have hstep := em4_unit_step ha hs1
        have hsucc : (((N + k : ℕ) : ℝ) + 1) = ((N + (k + 1) : ℕ) : ℝ) := by push_cast; ring
        simpa only [hsucc] using hstep
      simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
        ← Finset.mul_sum]
      have htel : ∀ w : ℂ, ∑ k ∈ Finset.range M,
            ((((N + k : ℕ) : ℝ) : ℂ) ^ w - (((N + (k + 1) : ℕ) : ℝ) : ℂ) ^ w) =
          ((N : ℝ) : ℂ) ^ w - (((N + M : ℕ) : ℝ) : ℂ) ^ w := fun w ↦ by
        simpa using Finset.sum_range_sub' (fun k ↦ (((N + k : ℕ) : ℝ) : ℂ) ^ w) M
      rw [htel (1 - s), htel (-s - 1), htel (-s - 3)]
    have hhalf := sum_half_add_succ ((1 / 2 : ℝ) : ℂ) (fun k ↦ (((N + k : ℕ) : ℝ) : ℂ) ^ (-s)) M
    have htwo : (2 : ℂ) * ((1 / 2 : ℝ) : ℂ) = 1 := by push_cast; ring
    rw [htwo, one_mul, Nat.add_zero] at hhalf
    rw [hsplit]
    linear_combination hstep_sum - hhalf
  have hlhs_lim : Tendsto (fun M : ℕ ↦
      ∑ n ∈ Finset.range (N - 1 + M), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    have hsum_z : Summable (fun n : ℕ ↦ (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) := by
      have h1 := (Real.summable_nat_rpow_inv (p := s.re)).mpr hs
      refine Summable.of_norm_bounded (h1.comp_injective Nat.succ_injective) fun n ↦ ?_
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos, Complex.neg_re, Real.rpow_neg hpos.le]
      simp
    have htsum_eq : ∑' n : ℕ, (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s) = riemannZeta s := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
      congr 1; ext n
      rw [one_div, ← Complex.cpow_neg]
      push_cast; rfl
    rw [← htsum_eq]
    exact hsum_z.hasSum.tendsto_sum_nat.comp (tendsto_add_left_atTop_nat (N - 1))
  have hrhs_lim : Tendsto (fun M : ℕ ↦
      (∑ n ∈ Finset.range (N - 1), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) +
      ((1 / 2 : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (-s) -
      ((1 / 2 : ℝ) : ℂ) * (((N + M : ℕ) : ℝ) : ℂ) ^ (-s) +
      (((N : ℝ) : ℂ) ^ (1 - s) - (((N + M : ℕ) : ℝ) : ℂ) ^ (1 - s)) / (s - 1) +
      (s / 12) * (((N : ℝ) : ℂ) ^ (-s - 1) - (((N + M : ℕ) : ℝ) : ℂ) ^ (-s - 1)) -
      (s * (s + 1) * (s + 2) / 720) *
        (((N : ℝ) : ℂ) ^ (-s - 3) - (((N + M : ℕ) : ℝ) : ℂ) ^ (-s - 3)) -
      s * (s + 1) * (s + 2) * (s + 3) *
        ∑ k ∈ Finset.range M, ∫ u : ℝ in (0 : ℝ)..1,
          ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4))
      atTop (𝓝 (em4MainSum s N -
        s * (s + 1) * (s + 2) * (s + 3) *
          ∑' k : ℕ, ∫ u : ℝ in (0 : ℝ)..1,
            ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4))) := by
    have h0 := tendsto_nat_add_cpow_zero N (w := -s) (by simp; linarith)
    have h1 := tendsto_nat_add_cpow_zero N (w := 1 - s) (by simp; linarith)
    have h2 := tendsto_nat_add_cpow_zero N (w := -s - 1) (by simp; linarith)
    have h3 := tendsto_nat_add_cpow_zero N (w := -s - 3) (by simp; linarith)
    have h4 := hrem_sum.hasSum.tendsto_sum_nat
    have hc0 : Tendsto (fun _ : ℕ ↦
        (∑ n ∈ Finset.range (N - 1), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) +
          ((1 / 2 : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (-s)) atTop
        (𝓝 ((∑ n ∈ Finset.range (N - 1), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) +
          ((1 / 2 : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (-s))) := tendsto_const_nhds
    have hc1 : Tendsto (fun _ : ℕ ↦ ((N : ℝ) : ℂ) ^ (1 - s)) atTop
        (𝓝 (((N : ℝ) : ℂ) ^ (1 - s))) := tendsto_const_nhds
    have hc2 : Tendsto (fun _ : ℕ ↦ ((N : ℝ) : ℂ) ^ (-s - 1)) atTop
        (𝓝 (((N : ℝ) : ℂ) ^ (-s - 1))) := tendsto_const_nhds
    have hc3 : Tendsto (fun _ : ℕ ↦ ((N : ℝ) : ℂ) ^ (-s - 3)) atTop
        (𝓝 (((N : ℝ) : ℂ) ^ (-s - 3))) := tendsto_const_nhds
    have hcomb := (((((hc0.sub (h0.const_mul ((1 / 2 : ℝ) : ℂ))).add
      ((hc1.sub h1).div_const (s - 1))).add
      ((hc2.sub h2).const_mul (s / 12))).sub
      ((hc3.sub h3).const_mul (s * (s + 1) * (s + 2) / 720))).sub
      (h4.const_mul (s * (s + 1) * (s + 2) * (s + 3))))
    simpa only [em4MainSum, mul_zero, sub_zero] using hcomb
  exact tendsto_nhds_unique hlhs_lim (hrhs_lim.congr fun M ↦ (hfinite M).symm)

/-- **Order-4 Euler-Maclaurin summation formula for `riemannZeta`** on `0 < s.re`, `s ≠ 1`:
for any integer cutoff `N ≥ 1`, `riemannZeta s` equals `em4MainSum s N` minus the order-4
Bernoulli-polynomial remainder series. -/
theorem riemannZeta_eq_em4 {s : ℂ} (hs : 0 < s.re) (hs1 : s ≠ 1) {N : ℕ} (hN : 1 ≤ N) :
    riemannZeta s =
      em4MainSum s N -
      s * (s + 1) * (s + 2) * (s + 3) *
        ∑' k : ℕ, ∫ u : ℝ in (0 : ℝ)..1,
          (((u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30) / 24 : ℝ) : ℂ) *
            ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNne : ((N : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hNpos.ne'
  set G : ℂ → ℂ := fun z ↦
    (z - 1) * (∑ n ∈ Finset.range (N - 1), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-z)) +
    (z - 1) * (((1 / 2 : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (-z)) +
    ((N : ℝ) : ℂ) ^ (1 - z) +
    (z - 1) * ((z / 12) * ((N : ℝ) : ℂ) ^ (-z - 1)) -
    (z - 1) * ((z * (z + 1) * (z + 2) / 720) * ((N : ℝ) : ℂ) ^ (-z - 3)) -
    (z - 1) * (z * (z + 1) * (z + 2) * (z + 3) *
      ∑' k : ℕ, ∫ u : ℝ in (0 : ℝ)..1,
        ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-z - 4))
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hG_diff : DifferentiableOn ℂ G {z : ℂ | 0 < z.re} := by
    have hsum_d : DifferentiableOn ℂ
        (fun z : ℂ ↦ ∑ n ∈ Finset.range (N - 1), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-z))
        {z : ℂ | 0 < z.re} :=
      DifferentiableOn.fun_sum fun n _ ↦
        (differentiableOn_id.neg.const_cpow
          (Or.inl (Complex.ofReal_ne_zero.mpr (by positivity))))
    have hd1 : DifferentiableOn ℂ (fun z : ℂ ↦ ((N : ℝ) : ℂ) ^ (-z)) {z : ℂ | 0 < z.re} :=
      differentiableOn_id.neg.const_cpow (Or.inl hNne)
    have hd2 : DifferentiableOn ℂ (fun z : ℂ ↦ ((N : ℝ) : ℂ) ^ (1 - z)) {z : ℂ | 0 < z.re} :=
      (differentiableOn_const 1 |>.sub differentiableOn_id).const_cpow (Or.inl hNne)
    have hd3 : DifferentiableOn ℂ (fun z : ℂ ↦ ((N : ℝ) : ℂ) ^ (-z - 1)) {z : ℂ | 0 < z.re} :=
      (differentiableOn_id.neg.sub (differentiableOn_const 1)).const_cpow (Or.inl hNne)
    have hd4 : DifferentiableOn ℂ (fun z : ℂ ↦ ((N : ℝ) : ℂ) ^ (-z - 3)) {z : ℂ | 0 < z.re} :=
      (differentiableOn_id.neg.sub (differentiableOn_const 3)).const_cpow (Or.inl hNne)
    have hts := em4_tsum_differentiableOn hN
    have hsub1 : DifferentiableOn ℂ (fun z : ℂ ↦ z - 1) {z : ℂ | 0 < z.re} :=
      differentiableOn_id.sub_const 1
    have hpoly3 : DifferentiableOn ℂ (fun z : ℂ ↦ z * (z + 1) * (z + 2) / 720)
        {z : ℂ | 0 < z.re} :=
      ((differentiableOn_id.mul (differentiableOn_id.add_const 1)).mul
        (differentiableOn_id.add_const 2)).div_const 720
    have hpoly4 : DifferentiableOn ℂ (fun z : ℂ ↦ z * (z + 1) * (z + 2) * (z + 3))
        {z : ℂ | 0 < z.re} :=
      ((differentiableOn_id.mul (differentiableOn_id.add_const 1)).mul
        (differentiableOn_id.add_const 2)).mul (differentiableOn_id.add_const 3)
    exact ((((hsub1.mul hsum_d).add (hsub1.mul (hd1.const_mul _))).add hd2).add
      (hsub1.mul ((differentiableOn_id.div_const 12).mul hd3))).sub
      (hsub1.mul (hpoly3.mul hd4)) |>.sub (hsub1.mul (hpoly4.mul hts))
  have hG_an : AnalyticOnNhd ℂ G {z : ℂ | 0 < z.re} := hG_diff.analyticOnNhd hopen
  have hZ_an : AnalyticOnNhd ℂ riemannZeta₁ {z : ℂ | 0 < z.re} :=
    differentiable_riemannZeta₁.differentiableOn.analyticOnNhd hopen
  have heq_nhds : G =ᶠ[𝓝 (2 : ℂ)] riemannZeta₁ := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (by norm_num : (2 : ℂ) ∈ {z : ℂ | 1 < z.re})] with z hz
    have hz1 : z ≠ 1 := fun h ↦ by simp [h] at hz
    have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
    have hem := riemannZeta_eq_em4_of_one_lt_re hz hN
    rw [riemannZeta_eq_inv_sub_mul hz1] at hem
    simp only [G, em4MainSum] at hem ⊢
    field_simp [hz1'] at hem ⊢
    linear_combination -hem
  have hEq := hG_an.eqOn_of_preconnected_of_eventuallyEq hZ_an
    (convex_halfSpace_re_gt 0).isPreconnected (by norm_num : (2 : ℂ) ∈ {z : ℂ | 0 < z.re})
    heq_nhds hs
  have hs1' : s - 1 ≠ 0 := sub_ne_zero.mpr hs1
  set rem : ℂ := ∑' k : ℕ, ∫ u : ℝ in (0 : ℝ)..1,
    (((u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30) / 24 : ℝ) : ℂ) *
      ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)
  have hEq' : (s - 1) * (∑ n ∈ Finset.range (N - 1), (((n : ℝ) + 1 : ℝ) : ℂ) ^ (-s)) +
      (s - 1) * (((1 / 2 : ℝ) : ℂ) * ((N : ℝ) : ℂ) ^ (-s)) +
      ((N : ℝ) : ℂ) ^ (1 - s) +
      (s - 1) * ((s / 12) * ((N : ℝ) : ℂ) ^ (-s - 1)) -
      (s - 1) * ((s * (s + 1) * (s + 2) / 720) * ((N : ℝ) : ℂ) ^ (-s - 3)) -
      (s - 1) * (s * (s + 1) * (s + 2) * (s + 3) * rem) = riemannZeta₁ s := by
    simpa only [G, emPoly4, rem] using hEq
  rw [riemannZeta_eq_inv_sub_mul hs1, em4MainSum]
  change (s - 1)⁻¹ * riemannZeta₁ s = _ - s * (s + 1) * (s + 2) * (s + 3) * rem
  apply mul_left_cancel₀ hs1'
  rw [← mul_assoc, mul_inv_cancel₀ hs1', one_mul]
  have hdiv : (s - 1) * (((N : ℝ) : ℂ) ^ (1 - s) / (s - 1)) = ((N : ℝ) : ℂ) ^ (1 - s) :=
    mul_div_cancel₀ _ hs1'
  rw [mul_sub, mul_sub, mul_add, mul_add, mul_add, hdiv]
  linear_combination -hEq'

/-- Explicit remainder bound for the order-4 Euler-Maclaurin approximation on the critical line:
`‖ζ(1/2 + i t) - em4MainSum (1/2 + i t) N‖ ≤ (t ^ 2 + 21 / 4) ^ 2 / (2520 * N ^ (7 / 2))`. -/
theorem norm_riemannZeta_sub_em4MainSum_le (t : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * I) -
        em4MainSum ((1 / 2 : ℂ) + (t : ℂ) * I) N‖ ≤
      (t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ (7 / 2 : ℝ)) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_pos : 0 < s.re := by linarith
  have hs1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.re h; simp [s] at this
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hem := riemannZeta_eq_em4 hs_pos hs1 hN
  have hsub : riemannZeta s - em4MainSum s N =
      -(s * (s + 1) * (s + 2) * (s + 3) *
        ∑' k : ℕ, ∫ u : ℝ in (0 : ℝ)..1,
          ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)) := by
    simp only [emPoly4]
    linear_combination hem
  rw [hsub, norm_neg, norm_mul]
  have hpoly_norm : ‖s * (s + 1) * (s + 2) * (s + 3)‖ ≤ (t ^ 2 + 21 / 4) ^ 2 := by
    have hnsq : ∀ c : ℝ, ‖(c : ℂ) + (t : ℂ) * I‖ ^ 2 = c ^ 2 + t ^ 2 := fun c ↦ by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
    have h0 : ‖s‖ ^ 2 = (1 / 2 : ℝ) ^ 2 + t ^ 2 := by
      simpa [s] using hnsq (1 / 2)
    have h1 : ‖s + 1‖ ^ 2 = (3 / 2 : ℝ) ^ 2 + t ^ 2 := by
      rw [show s + 1 = ((3 / 2 : ℝ) : ℂ) + (t : ℂ) * I by simp [s]; ring]
      exact hnsq (3 / 2)
    have h2 : ‖s + 2‖ ^ 2 = (5 / 2 : ℝ) ^ 2 + t ^ 2 := by
      rw [show s + 2 = ((5 / 2 : ℝ) : ℂ) + (t : ℂ) * I by simp [s]; ring]
      exact hnsq (5 / 2)
    have h3 : ‖s + 3‖ ^ 2 = (7 / 2 : ℝ) ^ 2 + t ^ 2 := by
      rw [show s + 3 = ((7 / 2 : ℝ) : ℂ) + (t : ℂ) * I by simp [s]; ring]
      exact hnsq (7 / 2)
    have hprod_sq : ‖s * (s + 1) * (s + 2) * (s + 3)‖ ^ 2 ≤ ((t ^ 2 + 21 / 4) ^ 2) ^ 2 := by
      simp only [norm_mul, mul_pow, h0, h1, h2, h3]
      have ha : ((1 / 2 : ℝ) ^ 2 + t ^ 2) * ((7 / 2 : ℝ) ^ 2 + t ^ 2) ≤ (t ^ 2 + 25 / 4) ^ 2 := by
        nlinarith
      have hb : ((3 / 2 : ℝ) ^ 2 + t ^ 2) * ((5 / 2 : ℝ) ^ 2 + t ^ 2) ≤ (t ^ 2 + 17 / 4) ^ 2 := by
        nlinarith
      have hc : (t ^ 2 + 25 / 4) ^ 2 * (t ^ 2 + 17 / 4) ^ 2 ≤ ((t ^ 2 + 21 / 4) ^ 2) ^ 2 := by
        have h1' : (t ^ 2 + 25 / 4) * (t ^ 2 + 17 / 4) ≤ (t ^ 2 + 21 / 4) ^ 2 := by nlinarith
        have h2' : 0 ≤ (t ^ 2 + 25 / 4) * (t ^ 2 + 17 / 4) := by positivity
        nlinarith
      calc ((1 / 2 : ℝ) ^ 2 + t ^ 2) * ((3 / 2 : ℝ) ^ 2 + t ^ 2) *
            ((5 / 2 : ℝ) ^ 2 + t ^ 2) * ((7 / 2 : ℝ) ^ 2 + t ^ 2)
          = (((1 / 2 : ℝ) ^ 2 + t ^ 2) * ((7 / 2 : ℝ) ^ 2 + t ^ 2)) *
            (((3 / 2 : ℝ) ^ 2 + t ^ 2) * ((5 / 2 : ℝ) ^ 2 + t ^ 2)) := by ring
        _ ≤ (t ^ 2 + 25 / 4) ^ 2 * (t ^ 2 + 17 / 4) ^ 2 :=
            mul_le_mul ha hb (by positivity) (by positivity)
        _ ≤ ((t ^ 2 + 21 / 4) ^ 2) ^ 2 := hc
    nlinarith [norm_nonneg (s * (s + 1) * (s + 2) * (s + 3)),
      show 0 ≤ (t ^ 2 + 21 / 4) ^ 2 by positivity]
  have htel_hasSum : HasSum (fun k : ℕ ↦
      (1 / 2520 : ℝ) * (((N + k : ℕ) : ℝ) ^ (-(7 / 2 : ℝ)) -
        (((N + (k + 1) : ℕ) : ℝ) ^ (-(7 / 2 : ℝ)))))
      ((1 / 2520 : ℝ) * (N : ℝ) ^ (-(7 / 2 : ℝ))) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have htel_eq : ∀ M : ℕ, ∑ k ∈ Finset.range M,
          (1 / 2520 : ℝ) * (((N + k : ℕ) : ℝ) ^ (-(7 / 2 : ℝ)) -
            (((N + (k + 1) : ℕ) : ℝ) ^ (-(7 / 2 : ℝ)))) =
          (1 / 2520 : ℝ) * ((N : ℝ) ^ (-(7 / 2 : ℝ)) -
            ((N + M : ℕ) : ℝ) ^ (-(7 / 2 : ℝ))) := fun M ↦ by
        rw [← Finset.mul_sum]
        congr 1
        simpa using Finset.sum_range_sub' (fun k ↦ ((N + k : ℕ) : ℝ) ^ (-(7 / 2 : ℝ))) M
      simp_rw [htel_eq]
      have htail : Tendsto (fun M : ℕ ↦ ((N + M : ℕ) : ℝ) ^ (-(7 / 2 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 7 / 2)).comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_left_atTop_nat N))
      simpa using (tendsto_const_nhds.sub htail).const_mul (1 / 2520 : ℝ)
    · intro k
      have hk0 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + k)
      have hle : ((N + (k + 1) : ℕ) : ℝ) ^ (-(7 / 2 : ℝ)) ≤
          ((N + k : ℕ) : ℝ) ^ (-(7 / 2 : ℝ)) := by
        rw [Real.rpow_neg (by positivity), Real.rpow_neg hk0.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hk0 _)
          (Real.rpow_le_rpow hk0.le (by exact_mod_cast (by omega : N + k ≤ N + (k + 1)))
            (by norm_num))
      linarith
  have hterm_le : ∀ k : ℕ,
      ‖∫ u : ℝ in (0 : ℝ)..1,
          ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤
        (1 / 2520 : ℝ) * (((N + k : ℕ) : ℝ) ^ (-(7 / 2 : ℝ)) -
          (((N + (k + 1) : ℕ) : ℝ) ^ (-(7 / 2 : ℝ)))) := by
    intro k
    have hk0 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N + k)
    have h1 := em4_term_norm_le hk0 s
    rw [hs_re, show (1 / 2 : ℝ) + 4 = 9 / 2 by norm_num] at h1
    have h2 := integral_rpow_unit hk0 (by norm_num : (1 : ℝ) < 9 / 2)
    rw [h2] at h1
    have hsucc : ((N + k : ℕ) : ℝ) + 1 = ((N + (k + 1) : ℕ) : ℝ) := by push_cast; ring
    rw [hsucc, show (1 : ℝ) - 9 / 2 = -(7 / 2 : ℝ) by norm_num,
      show (9 / 2 : ℝ) - 1 = 7 / 2 by norm_num] at h1
    calc _ ≤ _ := h1
      _ = _ := by ring
  have hrem_norm :
      ‖∑' k : ℕ, ∫ u : ℝ in (0 : ℝ)..1,
          ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)‖ ≤
        (1 / 2520 : ℝ) * (N : ℝ) ^ (-(7 / 2 : ℝ)) := by
    calc ‖∑' k : ℕ, ∫ u : ℝ in (0 : ℝ)..1,
            ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)‖
        ≤ ∑' k : ℕ, ‖∫ u : ℝ in (0 : ℝ)..1,
            ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)‖ :=
          norm_tsum_le_tsum_norm (htel_hasSum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            hterm_le)
      _ ≤ ∑' k : ℕ, (1 / 2520 : ℝ) * (((N + k : ℕ) : ℝ) ^ (-(7 / 2 : ℝ)) -
            (((N + (k + 1) : ℕ) : ℝ) ^ (-(7 / 2 : ℝ)))) :=
          Summable.tsum_le_tsum hterm_le
            (htel_hasSum.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le)
            htel_hasSum.summable
      _ = (1 / 2520 : ℝ) * (N : ℝ) ^ (-(7 / 2 : ℝ)) := htel_hasSum.tsum_eq
  calc ‖s * (s + 1) * (s + 2) * (s + 3)‖ *
        ‖∑' k : ℕ, ∫ u : ℝ in (0 : ℝ)..1,
          ((emPoly4 u : ℝ) : ℂ) * ((((N + k : ℕ) : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)‖
      ≤ (t ^ 2 + 21 / 4) ^ 2 * ((1 / 2520 : ℝ) * (N : ℝ) ^ (-(7 / 2 : ℝ))) :=
        mul_le_mul hpoly_norm hrem_norm (norm_nonneg _) (by positivity)
    _ = (t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ (7 / 2 : ℝ)) := by
        rw [Real.rpow_neg hNpos.le]; ring

/-- Cosine-rotated order-4 Euler-Maclaurin approximation for `hardyZ t`: for `t ≥ 10`,
there exists `c > 0` (`c = cos (riemannSiegelTheta t - thetaMain t)`) such that
`|hardyZ t * c - (exp (I * thetaMain t) * em4MainSum (1/2 + i t) N).re|` satisfies the explicit
order-4 remainder bound. -/
theorem hardyZ_mul_cos_sub_em4_le {t : ℝ} (ht : 10 ≤ t) {N : ℕ} (hN : 1 ≤ N) :
    ∃ c : ℝ, 0 < c ∧
      |hardyZ t * c -
        (Complex.exp (I * (thetaMain t : ℂ)) *
          em4MainSum ((1 / 2 : ℂ) + (t : ℂ) * I) N).re| ≤
        (t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ (7 / 2 : ℝ)) := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * I
  set δ : ℝ := riemannSiegelTheta t - thetaMain t
  have hδ : |δ| ≤ 5 / t := by
    simpa [δ, thetaMain] using abs_riemannSiegelTheta_sub_le (by linarith : (1 : ℝ) ≤ t)
  have hδ_lt : |δ| < π / 2 := by
    have h1 : 5 / t ≤ 1 / 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    linarith [Real.two_le_pi]
  refine ⟨Real.cos δ,
    Real.cos_pos_of_mem_Ioo
      ⟨by linarith [(abs_lt.mp hδ_lt).1], by linarith [(abs_lt.mp hδ_lt).2]⟩, ?_⟩
  have hrot : (Complex.exp (I * (thetaMain t : ℂ)) * riemannZeta s).re =
      hardyZ t * Real.cos δ := by
    have hmul : Complex.exp (I * (thetaMain t : ℂ)) * riemannZeta s =
        Complex.exp (-(I * (δ : ℂ))) * (hardyZ t : ℂ) := by
      rw [← exp_riemannSiegelTheta_mul_zeta_eq_hardyZ t, ← mul_assoc, ← Complex.exp_add]
      congr 2
      simp only [δ, Complex.ofReal_sub]; ring
    rw [hmul, show -(I * (δ : ℂ)) = ((-δ : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin, Complex.mul_re, Complex.add_re, Complex.neg_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [← hrot, ← Complex.sub_re, ← mul_sub]
  calc |(Complex.exp (I * (thetaMain t : ℂ)) * (riemannZeta s - em4MainSum s N)).re|
      ≤ ‖Complex.exp (I * (thetaMain t : ℂ)) * (riemannZeta s - em4MainSum s N)‖ :=
        Complex.abs_re_le_norm _
    _ = ‖Complex.exp (I * (thetaMain t : ℂ))‖ * ‖riemannZeta s - em4MainSum s N‖ := norm_mul _ _
    _ = ‖riemannZeta s - em4MainSum s N‖ := by
        rw [mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ ≤ (t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ (7 / 2 : ℝ)) :=
        norm_riemannZeta_sub_em4MainSum_le t hN

/-- Positive sign certification for `hardyZ t` from the order-4 Euler-Maclaurin approximation
rotated by `thetaMain t`. -/
theorem hardyZ_pos_of_em4 {t : ℝ} (ht : 10 ≤ t) {N : ℕ} (hN : 1 ≤ N)
    (h : (t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ (7 / 2 : ℝ)) <
      (Complex.exp (I * (thetaMain t : ℂ)) *
        em4MainSum ((1 / 2 : ℂ) + (t : ℂ) * I) N).re) :
    0 < hardyZ t := by
  obtain ⟨c, hc, hbd⟩ := hardyZ_mul_cos_sub_em4_le ht hN
  have hprod : 0 < hardyZ t * c := by linarith [(abs_le.mp hbd).1]
  exact pos_of_mul_pos_left hprod hc.le

/-- Negative sign certification for `hardyZ t` from the order-4 Euler-Maclaurin approximation
rotated by `thetaMain t`. -/
theorem hardyZ_neg_of_em4 {t : ℝ} (ht : 10 ≤ t) {N : ℕ} (hN : 1 ≤ N)
    (h : (Complex.exp (I * (thetaMain t : ℂ)) *
        em4MainSum ((1 / 2 : ℂ) + (t : ℂ) * I) N).re <
      -((t ^ 2 + 21 / 4) ^ 2 / (2520 * (N : ℝ) ^ (7 / 2 : ℝ)))) :
    hardyZ t < 0 := by
  obtain ⟨c, hc, hbd⟩ := hardyZ_mul_cos_sub_em4_le ht hN
  have hprod : hardyZ t * c < 0 := by linarith [(abs_le.mp hbd).2]
  by_contra hge
  push Not at hge
  linarith [mul_nonneg hge hc.le]

/-- Elementary partial-sum bound `∑ n < N, (n + 1)^{-1/2} ≤ 2 * √N`. -/
theorem sum_inv_sqrt_le_two_sqrt (N : ℕ) :
    ∑ n ∈ Finset.range N, ((n : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hstep : ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) ≤
        2 * (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) := by
      have hN1 : 0 < (N : ℝ) + 1 := by positivity
      have hsq : Real.sqrt ((N : ℝ) + 1) + Real.sqrt (N : ℝ) ≤ 2 * Real.sqrt ((N : ℝ) + 1) := by
        linarith [Real.sqrt_le_sqrt (by linarith : (N : ℝ) ≤ (N : ℝ) + 1)]
      have hdiff : (Real.sqrt ((N : ℝ) + 1) - Real.sqrt (N : ℝ)) *
          (Real.sqrt ((N : ℝ) + 1) + Real.sqrt (N : ℝ)) = 1 := by
        have h1 : Real.sqrt ((N : ℝ) + 1) ^ 2 = (N : ℝ) + 1 := Real.sq_sqrt hN1.le
        have h2 : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt (Nat.cast_nonneg N)
        nlinarith only [h1, h2]
      have hinv : ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) = (Real.sqrt ((N : ℝ) + 1))⁻¹ := by
        rw [Real.rpow_neg hN1.le, Real.sqrt_eq_rpow]
      rw [hinv]
      have hmul : (Real.sqrt ((N : ℝ) + 1))⁻¹ * (Real.sqrt ((N : ℝ) + 1) + Real.sqrt (N : ℝ)) ≤
          2 := by
        have hs_pos : 0 < Real.sqrt ((N : ℝ) + 1) := Real.sqrt_pos.mpr hN1
        rw [inv_mul_le_iff₀ hs_pos]; linarith only [hsq]
      nlinarith only [hdiff, hmul, Real.sqrt_pos.mpr hN1, Real.sqrt_nonneg (N : ℝ)]
    push_cast
    linarith only [ih, hstep]

/-- Integral-comparison tail bound `∑' n, (N + n + 1)^{-p} ≤ N^{1 - p} / (p - 1)` for `1 < p`
and `1 ≤ N`. -/
theorem tsum_tail_rpow_le {p : ℝ} (hp : 1 < p) {N : ℕ} (hN : 1 ≤ N) :
    ∑' n : ℕ, (((N + n : ℕ) : ℝ) + 1) ^ (-p) ≤ (N : ℝ) ^ (1 - p) / (p - 1) := by
  have hp0 : 0 < p - 1 := sub_pos.mpr hp
  have hterm : ∀ n : ℕ, (((N + n : ℕ) : ℝ) + 1) ^ (-p) ≤
      ((((N + n : ℕ) : ℝ)) ^ (1 - p) - (((N + n : ℕ) : ℝ) + 1) ^ (1 - p)) / (p - 1) := by
    intro n
    set a : ℝ := ((N + n : ℕ) : ℝ)
    have ha : 0 < a := by positivity
    have hftc : ∫ x : ℝ in a..(a + 1), x ^ (-p) =
        (a ^ (1 - p) - (a + 1) ^ (1 - p)) / (p - 1) := by
      have hd : ∀ x ∈ uIcc a (a + 1),
          HasDerivAt (fun t : ℝ ↦ t ^ (1 - p) / (1 - p)) (x ^ (-p)) x := fun x hx ↦ by
        rw [uIcc_of_le (by linarith : a ≤ a + 1)] at hx
        have hx0 : x ≠ 0 := by linarith [hx.1]
        have h1 := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl hx0)).div_const (1 - p)
        convert h1 using 1
        have hne : 1 - p ≠ 0 := by linarith
        have hexp : 1 - p - 1 = -p := by ring
        rw [hexp]; field_simp [hne]
      have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-p)) (Icc a (a + 1)) :=
        fun x hx ↦ (Real.continuousAt_rpow_const x (-p)
          (Or.inl (by linarith [hx.1]))).continuousWithinAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hcont.intervalIntegrable_of_Icc (by linarith : a ≤ a + 1))]
      field_simp [hp0.ne', (by linarith : 1 - p ≠ 0)]; ring
    rw [← hftc]
    have hle : ∫ x : ℝ in a..(a + 1), (a + 1) ^ (-p) ≤ ∫ x : ℝ in a..(a + 1), x ^ (-p) := by
      refine intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_const) ?_ fun x hx ↦ ?_
      · have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (-p)) (Icc a (a + 1)) :=
          fun x hx ↦ (Real.continuousAt_rpow_const x (-p)
            (Or.inl (by linarith [hx.1]))).continuousWithinAt
        exact hcont.intervalIntegrable_of_Icc (by linarith)
      · rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith [hx.1])]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith [hx.1]) p)
          (Real.rpow_le_rpow (by linarith [hx.1]) hx.2 (by linarith))
    simpa only [intervalIntegral.integral_const, add_sub_cancel_left, one_smul] using hle
  have hsumm : Summable (fun n : ℕ ↦ (((N + n : ℕ) : ℝ) + 1) ^ (-p)) := by
    have h1 := (Real.summable_nat_rpow_inv (p := p)).mpr hp
    have h2 := h1.comp_injective (fun a b (hab : N + a + 1 = N + b + 1) ↦ by omega)
    refine h2.congr fun n ↦ ?_
    simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
    rw [Real.rpow_neg (by positivity)]
  have htel : ∀ M : ℕ, ∑ n ∈ Finset.range M,
      ((((N + n : ℕ) : ℝ)) ^ (1 - p) - (((N + n : ℕ) : ℝ) + 1) ^ (1 - p)) =
      (N : ℝ) ^ (1 - p) - ((N + M : ℕ) : ℝ) ^ (1 - p) := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ih]
      have hcast : ((N + (M + 1) : ℕ) : ℝ) = ((N + M : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [hcast]; ring
  have hpart : ∀ M : ℕ, ∑ n ∈ Finset.range M, (((N + n : ℕ) : ℝ) + 1) ^ (-p) ≤
      (N : ℝ) ^ (1 - p) / (p - 1) := fun M ↦ by
    have h1 : ∑ n ∈ Finset.range M, (((N + n : ℕ) : ℝ) + 1) ^ (-p) ≤
        ∑ n ∈ Finset.range M,
          ((((N + n : ℕ) : ℝ)) ^ (1 - p) - (((N + n : ℕ) : ℝ) + 1) ^ (1 - p)) / (p - 1) :=
      Finset.sum_le_sum fun n _ ↦ hterm n
    rw [← Finset.sum_div, htel M] at h1
    have hnn : 0 ≤ ((N + M : ℕ) : ℝ) ^ (1 - p) / (p - 1) := by positivity
    linarith [sub_div ((N : ℝ) ^ (1 - p)) (((N + M : ℕ) : ℝ) ^ (1 - p)) (p - 1)]
  exact le_of_tendsto hsumm.hasSum.tendsto_sum_nat (Eventually.of_forall hpart)

end

end ExplicitPrimeAbundancy
