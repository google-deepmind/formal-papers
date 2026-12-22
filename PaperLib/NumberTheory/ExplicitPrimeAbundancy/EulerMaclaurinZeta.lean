module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.StirlingRightHalf
public import PaperLib.NumberTheory.LFunctions.RiemannSiegel
public import Mathlib.NumberTheory.LSeries.HardyZ

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.PSeries

/-!
# Order-3 Euler–Maclaurin Formula for the Riemann Zeta Function

This module establishes the order-3 (5th-Bernoulli-polynomial) Euler–Maclaurin representation
for `riemannZeta s` on the open right half-plane `0 < s.re` (`s ≠ 1`), together with an explicit
error bound and two evaluation corollaries:
1. `norm_riemannZeta_sub_zetaEM3_le`: explicit remainder bound for `riemannZeta s - zetaEM3 N s`.
2. `abs_hardyZ_sub_em3_le`: approximation bound for `hardyZ t` using `zetaEM3` and an approximate
   phase `θ` against `RiemannSiegel.theta t`.
3. `re_riemannZeta_ge_of_em3_interval`: monotonicity-based lower bound for
   `(riemannZeta (σ + t * I)).re` uniformly on an interval `σ ∈ [σ₀, σ₁]`.
-/

@[expose] public section

open Complex Real Filter Topology MeasureTheory

namespace Nat.ExplicitPrimeAbundancy

/-- Scaled 5th Bernoulli polynomial $P_5(u) = B_5(u) / 120$ on $[0, 1]$. -/
noncomputable def emPoly5 (u : ℝ) : ℝ :=
  (u ^ 5 - (5 / 2 : ℝ) * u ^ 4 + (5 / 3 : ℝ) * u ^ 3 - (1 / 6 : ℝ) * u) / 120

/-- Explicit formula for `emPoly5`. -/
theorem emPoly5_def (u : ℝ) :
    emPoly5 u =
      (u ^ 5 - (5 / 2 : ℝ) * u ^ 4 + (5 / 3 : ℝ) * u ^ 3 - (1 / 6 : ℝ) * u) / 120 := rfl

@[simp]
theorem emPoly5_zero : emPoly5 0 = 0 := by
  rw [emPoly5_def]
  norm_num

@[simp]
theorem emPoly5_one : emPoly5 1 = 0 := by
  rw [emPoly5_def]
  norm_num

/-- Sharp elementary bound $|P_5(u)| \le 1 / 4000$ for $u \in [0, 1]$. -/
theorem abs_emPoly5_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |emPoly5 u| ≤ 1 / 4000 := by
  set v : ℝ := (u - 1 / 2) ^ 2
  have hv0 : 0 ≤ v := sq_nonneg _
  have hv1 : v ≤ 1 / 4 := by
    have : |u - 1 / 2| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsq : (u - 1 / 2) ^ 2 ≤ 1 / 4 := by nlinarith [sq_abs (u - 1 / 2)]
    exact hsq
  have hB5 : (u ^ 5 - (5 / 2 : ℝ) * u ^ 4 + (5 / 3 : ℝ) * u ^ 3 - (1 / 6 : ℝ) * u) ^ 2 =
      v * (1 / 4 - v) ^ 2 * (7 / 12 - v) ^ 2 := by
    dsimp [v]
    ring
  have hv_cubic : v * (1 / 4 - v) ^ 2 ≤ 1 / 432 := by
    have hident : 1 / 432 - v * (1 / 4 - v) ^ 2 = (v - 1 / 12) ^ 2 * (1 / 3 - v) := by ring
    have hpos : 0 ≤ (v - 1 / 12) ^ 2 * (1 / 3 - v) := by
      exact mul_nonneg (sq_nonneg _) (by linarith)
    linarith
  have hfac : (7 / 12 - v) ^ 2 ≤ (7 / 12) ^ 2 := by nlinarith
  have hB5_sq : (u ^ 5 - (5 / 2 : ℝ) * u ^ 4 + (5 / 3 : ℝ) * u ^ 3 - (1 / 6 : ℝ) * u) ^ 2 ≤
      (1 / 432) * (7 / 12) ^ 2 := by
    rw [hB5]
    exact mul_le_mul hv_cubic hfac (sq_nonneg _) (by norm_num)
  have hem_sq : (emPoly5 u) ^ 2 ≤ (1 / 4000 : ℝ) ^ 2 := by
    rw [emPoly5_def, div_pow]
    nlinarith [hB5_sq]
  rw [← sq_abs] at hem_sq
  nlinarith [abs_nonneg (emPoly5 u)]

/-- Main (finite-sum plus boundary) part of the order-3 Euler–Maclaurin formula for
`riemannZeta`. -/
noncomputable def zetaEM3 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
    (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (s / 12) * (N : ℂ) ^ (-s - 1) -
    (s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3)

/-- Explicit formula for `zetaEM3`. -/
theorem zetaEM3_def (N : ℕ) (s : ℂ) :
    zetaEM3 N s =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)) + (N : ℂ) ^ (1 - s) / (s - 1) -
        (1 / 2 : ℂ) * (N : ℂ) ^ (-s) + (s / 12) * (N : ℂ) ^ (-s - 1) -
        (s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3) := rfl

/-- Remainder series in the order-3 Euler–Maclaurin formula for `riemannZeta`. -/
noncomputable def zetaEM3Rem (N : ℕ) (s : ℂ) : ℂ :=
  -(s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
    ∑' m : ℕ, ∫ u in (0 : ℝ)..1,
      (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)

/-- Explicit formula for `zetaEM3Rem`. -/
theorem zetaEM3Rem_def (N : ℕ) (s : ℂ) :
    zetaEM3Rem N s =
      -(s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
        ∑' m : ℕ, ∫ u in (0 : ℝ)..1,
          (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5) := rfl

private lemma hasDerivAt_ofReal_add_cpow {a : ℝ} (ha : 0 < a) (w : ℂ) {u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x : ℝ ↦ ((a + x : ℝ) : ℂ) ^ w)
      (w * ((a + u : ℝ) : ℂ) ^ (w - 1)) u := by
  have hpos : 0 < a + u := by linarith
  have h1 : HasDerivAt (fun z : ℂ ↦ z ^ w) (w * ((a + u : ℝ) : ℂ) ^ (w - 1))
      ((a + u : ℝ) : ℂ) := by
    simpa [mul_one] using (hasDerivAt_id ((a + u : ℝ) : ℂ)).cpow_const
      (Or.inl (by simpa using hpos))
  have h2 : HasDerivAt (fun x : ℝ ↦ a + x) 1 u := (hasDerivAt_id u).const_add a
  have h3 := HasDerivAt.scomp u h1.comp_ofReal h2
  simpa [Function.comp_def, one_smul] using h3

private lemma cpow_step_identity (m : ℕ) (hm : 1 ≤ m) (s : ℂ) :
    (∫ u in (0 : ℝ)..1, (((m : ℝ) + u : ℝ) : ℂ) ^ (-s)) -
      (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
        (∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 5)) =
      (1 / 2 : ℂ) * (((m + 1 : ℕ) : ℂ) ^ (-s) + (m : ℂ) ^ (-s)) +
        (s / 12) * (((m + 1 : ℕ) : ℂ) ^ (-s - 1) - (m : ℂ) ^ (-s - 1)) -
        (s * (s + 1) * (s + 2) / 720) * (((m + 1 : ℕ) : ℂ) ^ (-s - 3) - (m : ℂ) ^ (-s - 3)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let p1 : ℝ → ℂ := fun u ↦ ((u - 1 / 2 : ℝ) : ℂ)
  let p2 : ℝ → ℂ := fun u ↦ (((u ^ 2 - u + 1 / 6) / 2 : ℝ) : ℂ)
  let p3 : ℝ → ℂ := fun u ↦ (((u ^ 3 - (3 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * u) / 6 : ℝ) : ℂ)
  let p4 : ℝ → ℂ := fun u ↦ (((u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30) / 24 : ℝ) : ℂ)
  let p5 : ℝ → ℂ := fun u ↦ (emPoly5 u : ℂ)
  let g0 : ℝ → ℂ := fun u ↦ (((m : ℝ) + u : ℝ) : ℂ) ^ (-s)
  let g1 : ℝ → ℂ := fun u ↦ -s * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 1)
  let g2 : ℝ → ℂ := fun u ↦ s * (s + 1) * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 2)
  let g3 : ℝ → ℂ := fun u ↦ -(s * (s + 1) * (s + 2)) * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 3)
  let g4 : ℝ → ℂ := fun u ↦
    s * (s + 1) * (s + 2) * (s + 3) * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 4)
  let g5 : ℝ → ℂ := fun u ↦
    -(s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 5)
  let F : ℝ → ℂ := fun u ↦
    p1 u * g0 u - p2 u * g1 u + p3 u * g2 u - p4 u * g3 u + p5 u * g4 u
  have hF_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F (g0 u + p5 u * g5 u) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hu0 : 0 ≤ u := hu.1
    have hp1 : HasDerivAt p1 1 u := by
      have h : HasDerivAt (fun x : ℝ ↦ x - 1 / 2) 1 u := (hasDerivAt_id u).sub_const _
      simpa [p1] using h.ofReal_comp
    have hp2 : HasDerivAt p2 (p1 u) u := by
      have h : HasDerivAt (fun x : ℝ ↦ (x ^ 2 - x + 1 / 6) / 2) (u - 1 / 2) u := by
        have h0 := (((hasDerivAt_pow 2 u).sub (hasDerivAt_id u)).add_const (1 / 6 : ℝ)).div_const 2
        refine h0.congr_deriv ?_; ring
      simpa [p2, p1] using h.ofReal_comp
    have hp3 : HasDerivAt p3 (p2 u) u := by
      have h : HasDerivAt (fun x : ℝ ↦ (x ^ 3 - (3 / 2 : ℝ) * x ^ 2 + (1 / 2 : ℝ) * x) / 6)
          ((u ^ 2 - u + 1 / 6) / 2) u := by
        have h0 := (((hasDerivAt_pow 3 u).sub ((hasDerivAt_pow 2 u).const_mul (3 / 2 : ℝ))).add
          ((hasDerivAt_id u).const_mul (1 / 2 : ℝ))).div_const 6
        refine h0.congr_deriv ?_; ring
      simpa [p3, p2] using h.ofReal_comp
    have hp4 : HasDerivAt p4 (p3 u) u := by
      have h : HasDerivAt (fun x : ℝ ↦ (x ^ 4 - 2 * x ^ 3 + x ^ 2 - 1 / 30) / 24)
          ((u ^ 3 - (3 / 2 : ℝ) * u ^ 2 + (1 / 2 : ℝ) * u) / 6) u := by
        have h0 := ((((hasDerivAt_pow 4 u).sub ((hasDerivAt_pow 3 u).const_mul 2)).add
          (hasDerivAt_pow 2 u)).sub_const (1 / 30 : ℝ)).div_const 24
        refine h0.congr_deriv ?_; ring
      simpa [p4, p3] using h.ofReal_comp
    have hp5 : HasDerivAt p5 (p4 u) u := by
      have h : HasDerivAt emPoly5 ((u ^ 4 - 2 * u ^ 3 + u ^ 2 - 1 / 30) / 24) u := by
        have h0 := ((((hasDerivAt_pow 5 u).sub ((hasDerivAt_pow 4 u).const_mul (5 / 2 : ℝ))).add
          ((hasDerivAt_pow 3 u).const_mul (5 / 3 : ℝ))).sub
          ((hasDerivAt_id u).const_mul (1 / 6 : ℝ))).div_const 120
        refine h0.congr_deriv ?_; ring
      simpa [p5, p4] using h.ofReal_comp
    have hg0 : HasDerivAt g0 (g1 u) u := by
      simpa [g0, g1] using hasDerivAt_ofReal_add_cpow hm_pos (-s) hu0
    have hg1 : HasDerivAt g1 (g2 u) u := by
      have h := (hasDerivAt_ofReal_add_cpow hm_pos (-s - 1) hu0).const_mul (-s)
      refine h.congr_deriv ?_
      simp only [g2]
      have hexp : -s - 1 - 1 = -s - 2 := by ring
      rw [hexp]; ring
    have hg2 : HasDerivAt g2 (g3 u) u := by
      have h := (hasDerivAt_ofReal_add_cpow hm_pos (-s - 2) hu0).const_mul (s * (s + 1))
      refine h.congr_deriv ?_
      simp only [g3]
      have hexp : -s - 2 - 1 = -s - 3 := by ring
      rw [hexp]; ring
    have hg3 : HasDerivAt g3 (g4 u) u := by
      have h := (hasDerivAt_ofReal_add_cpow hm_pos (-s - 3) hu0).const_mul
        (-(s * (s + 1) * (s + 2)))
      refine h.congr_deriv ?_
      simp only [g4]
      have hexp : -s - 3 - 1 = -s - 4 := by ring
      rw [hexp]; ring
    have hg4 : HasDerivAt g4 (g5 u) u := by
      have h := (hasDerivAt_ofReal_add_cpow hm_pos (-s - 4) hu0).const_mul
        (s * (s + 1) * (s + 2) * (s + 3))
      refine h.congr_deriv ?_
      simp only [g5]
      have hexp : -s - 4 - 1 = -s - 5 := by ring
      rw [hexp]; ring
    have hsum := ((((hp1.mul hg0).sub (hp2.mul hg1)).add (hp3.mul hg2)).sub (hp4.mul hg3)).add
      (hp5.mul hg4)
    refine hsum.congr_deriv ?_
    ring
  have hcont_g0 : ContinuousOn g0 (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact (hasDerivAt_ofReal_add_cpow hm_pos (-s) hu.1).continuousAt.continuousWithinAt
  have hcont_rem : ContinuousOn (fun u ↦ p5 u * g5 u) (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hp5c : ContinuousAt p5 u := by
      change ContinuousAt (fun x : ℝ ↦ (emPoly5 x : ℂ)) u
      exact continuous_ofReal.continuousAt.comp (by rw [funext emPoly5_def]; fun_prop)
    have hg5c : ContinuousAt g5 u :=
      ((hasDerivAt_ofReal_add_cpow hm_pos (-s - 5) hu.1).continuousAt).const_mul _
    exact (hp5c.mul hg5c).continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont_g0.add hcont_rem).intervalIntegrable
  rw [intervalIntegral.integral_add hcont_g0.intervalIntegrable hcont_rem.intervalIntegrable]
    at hftc
  have hrem_pull :
      (∫ u in (0 : ℝ)..1, p5 u * g5 u) =
        -(s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
          ∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((m : ℝ) + u : ℝ) : ℂ) ^ (-s - 5) := by
    rw [← intervalIntegral.integral_const_mul]
    congr 1; ext u; simp only [p5, g5]; ring
  rw [hrem_pull] at hftc
  have hval : F 1 - F 0 =
      (1 / 2 : ℂ) * (((m + 1 : ℕ) : ℂ) ^ (-s) + (m : ℂ) ^ (-s)) +
        (s / 12) * (((m + 1 : ℕ) : ℂ) ^ (-s - 1) - (m : ℂ) ^ (-s - 1)) -
        (s * (s + 1) * (s + 2) / 720) *
          (((m + 1 : ℕ) : ℂ) ^ (-s - 3) - (m : ℂ) ^ (-s - 3)) := by
    have hm0 : (((m : ℝ) + (0 : ℝ) : ℝ) : ℂ) = (m : ℂ) := by simp
    have hm1 : (((m : ℝ) + (1 : ℝ) : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by simp
    simp only [F, p1, p2, p3, p4, p5, g0, g1, g2, g3, g4, emPoly5_zero, emPoly5_one, hm0, hm1]
    norm_num
    ring
  rw [hval] at hftc
  simpa [g0, sub_eq_add_neg] using hftc

private lemma integral_cpow_unit (m : ℕ) (hm : 1 ≤ m) {s : ℂ} (hne : s ≠ 1) :
    (∫ u in (0 : ℝ)..1, (((m : ℝ) + u : ℝ) : ℂ) ^ (-s)) =
      (((m : ℂ) ^ (1 - s)) - (((m + 1 : ℕ) : ℂ) ^ (1 - s))) / (s - 1) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1s : 1 - s ≠ 0 := sub_ne_zero.mpr hne.symm
  have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ (((m : ℝ) + x : ℝ) : ℂ) ^ (1 - s) / (1 - s))
        ((((m : ℝ) + u : ℝ) : ℂ) ^ (-s)) u := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    have h := (hasDerivAt_ofReal_add_cpow hm_pos (1 - s) hu.1).div_const (1 - s)
    refine h.congr_deriv ?_
    rw [mul_div_cancel_left₀ _ h1s]
    have : 1 - s - 1 = -s := by ring
    rw [this]
  have hcont : ContinuousOn (fun u : ℝ ↦ (((m : ℝ) + u : ℝ) : ℂ) ^ (-s))
      (Set.uIcc (0 : ℝ) 1) := by
    intro u hu
    rw [Set.uIcc_of_le zero_le_one] at hu
    exact (hasDerivAt_ofReal_add_cpow hm_pos (-s) hu.1).continuousAt.continuousWithinAt
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable
  rw [hftc]
  have hm0 : (((m : ℝ) + (0 : ℝ) : ℝ) : ℂ) = (m : ℂ) := by simp
  have hm1 : (((m : ℝ) + (1 : ℝ) : ℝ) : ℂ) = ((m + 1 : ℕ) : ℂ) := by simp
  rw [hm0, hm1]
  have hs1 : s - 1 ≠ 0 := sub_ne_zero.mpr hne
  field_simp [h1s, hs1]
  ring

private lemma norm_em5_term_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hre : 0 < s.re) (m : ℕ) :
    ‖∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)‖ ≤
      (1 / 4000 : ℝ) *
        ((((N + m : ℕ) : ℝ) ^ (-(s.re + 4)) - ((N + m + 1 : ℕ) : ℝ) ^ (-(s.re + 4))) /
          (s.re + 4)) := by
  have hpos_m : (0 : ℝ) < ((N + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnorm_u : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
      ‖(emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)‖ ≤
        (1 / 4000 : ℝ) * ((N + m : ℕ) + u : ℝ) ^ (-(s.re + 5)) := by
    intro u hu
    have hpu : 0 < ((N + m : ℕ) + u : ℝ) := by linarith [hu.1]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos hpu]
    have hre_eq : (-s - 5).re = -(s.re + 5) := by simp; ring
    rw [hre_eq]
    exact mul_le_mul_of_nonneg_right (abs_emPoly5_le hu.1.le hu.2) (Real.rpow_nonneg hpu.le _)
  have hint_rhs : IntervalIntegrable
      (fun u : ℝ ↦ (1 / 4000 : ℝ) * ((N + m : ℕ) + u : ℝ) ^ (-(s.re + 5))) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
    rw [Set.uIcc_of_le zero_le_one] at hu
    have hpu : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith [hu.1]
    have hc : ContinuousAt (fun x : ℝ ↦ ((N + m : ℕ) : ℝ) + x) u :=
      continuousAt_const.add continuousAt_id
    exact ((hc.rpow_const (Or.inl hpu.ne')).const_mul _).continuousWithinAt
  have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
    (ae_of_all _ hnorm_u) hint_rhs
  have heval : ∫ u in (0 : ℝ)..1, ((N + m : ℕ) + u : ℝ) ^ (-(s.re + 5)) =
      (((N + m : ℕ) : ℝ) ^ (-(s.re + 4)) - ((N + m + 1 : ℕ) : ℝ) ^ (-(s.re + 4))) /
        (s.re + 4) := by
    have hne : -(s.re + 4) ≠ 0 := by linarith
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ (((N + m : ℕ) : ℝ) + x) ^ (-(s.re + 4)) / (-(s.re + 4)))
          ((((N + m : ℕ) : ℝ) + u) ^ (-(s.re + 5))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpu : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith [hu.1]
      have h0 : HasDerivAt (fun x : ℝ ↦ ((N + m : ℕ) : ℝ) + x) 1 u :=
        (hasDerivAt_id u).const_add _
      have h1 := (h0.rpow_const (p := -(s.re + 4)) (Or.inl hpu.ne')).div_const (-(s.re + 4))
      refine h1.congr_deriv ?_
      rw [one_mul, mul_div_cancel_left₀ _ hne]
      congr 1; ring
    have hcont : ContinuousOn (fun u : ℝ ↦ (((N + m : ℕ) : ℝ) + u) ^ (-(s.re + 5)))
        (Set.uIcc (0 : ℝ) 1) := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hpu : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith [hu.1]
      exact ((continuousAt_const.add continuousAt_id).rpow_const
        (Or.inl hpu.ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hcont.intervalIntegrable]
    have h1 : ((N + m : ℕ) : ℝ) + 1 = ((N + m + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [add_zero, h1]
    field_simp [hne, show s.re + 4 ≠ 0 by linarith]
    ring
  rw [intervalIntegral.integral_const_mul, heval] at hle
  exact hle

private lemma hasSum_telescope_rpow {N : ℕ} (hN : 1 ≤ N) {α : ℝ} (hα : 0 < α) :
    HasSum (fun m : ℕ ↦
      ((N + m : ℕ) : ℝ) ^ (-α) - ((N + m + 1 : ℕ) : ℝ) ^ (-α))
      ((N : ℝ) ^ (-α)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg]
  · have hsum : ∀ K : ℕ,
        ∑ m ∈ Finset.range K, (((N + m : ℕ) : ℝ) ^ (-α) - ((N + m + 1 : ℕ) : ℝ) ^ (-α)) =
          (N : ℝ) ^ (-α) - ((N + K : ℕ) : ℝ) ^ (-α) := by
      intro K
      induction K with
      | zero => simp
      | succ K ih =>
        rw [Finset.sum_range_succ, ih]
        have : N + (K + 1) = N + K + 1 := by omega
        rw [this]; ring
    simp_rw [hsum]
    have htend : Tendsto (fun K : ℕ ↦ ((N + K : ℕ) : ℝ) ^ (-α)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun K : ℕ ↦ ((N + K : ℕ) : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (by simpa [add_comm] using tendsto_add_atTop_nat N)
      exact (tendsto_rpow_neg_atTop hα).comp h1
    simpa using tendsto_const_nhds.sub htend
  · intro m
    have hpos : (0 : ℝ) < ((N + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle : ((N + m : ℕ) : ℝ) ≤ ((N + m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ _
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos hpos hle (by linarith))

private lemma riemannZeta_eq_em3_of_one_lt_re {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = zetaEM3 N s + zetaEM3Rem N s := by
  have hne : s ≠ 1 := by
    intro h
    have : s.re = 1 := by rw [h]; simp
    linarith
  have hre0 : 0 < s.re := by linarith
  have hstep_sum : ∀ K : ℕ,
      (∑ n ∈ Finset.Icc 1 (N + K), (n : ℂ) ^ (-s)) =
        zetaEM3 N s -
          (((N + K : ℕ) : ℂ) ^ (1 - s) / (s - 1) -
            (1 / 2 : ℂ) * ((N + K : ℕ) : ℂ) ^ (-s) +
            (s / 12) * ((N + K : ℕ) : ℂ) ^ (-s - 1) -
            (s * (s + 1) * (s + 2) / 720) * ((N + K : ℕ) : ℂ) ^ (-s - 3)) -
          (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
            ∑ m ∈ Finset.range K,
              ∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5) := by
    intro K
    induction K with
    | zero =>
      simp [zetaEM3_def]
    | succ K ih =>
      have hIcc : Finset.Icc 1 (N + (K + 1)) = insert (N + K + 1) (Finset.Icc 1 (N + K)) := by
        ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : N + K + 1 ∉ Finset.Icc 1 (N + K) := by simp
      rw [hIcc, Finset.sum_insert hnotmem, ih, Finset.sum_range_succ]
      have hid := cpow_step_identity (N + K) (by omega) s
      rw [integral_cpow_unit (N + K) (by omega) hne] at hid
      have hcast : (N + (K + 1) : ℕ) = N + K + 1 := by omega
      rw [hcast]
      have hstep_eq :
          (((N + K + 1 : ℕ) : ℂ) ^ (-s)) =
            (((N + K : ℕ) : ℂ) ^ (1 - s) - ((N + K + 1 : ℕ) : ℂ) ^ (1 - s)) / (s - 1) +
            (1 / 2 : ℂ) * (((N + K + 1 : ℕ) : ℂ) ^ (-s) - ((N + K : ℕ) : ℂ) ^ (-s)) -
            (s / 12) * (((N + K + 1 : ℕ) : ℂ) ^ (-s - 1) - ((N + K : ℕ) : ℂ) ^ (-s - 1)) +
            (s * (s + 1) * (s + 2) / 720) *
              (((N + K + 1 : ℕ) : ℂ) ^ (-s - 3) - ((N + K : ℕ) : ℂ) ^ (-s - 3)) -
            (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
              ∫ u in (0 : ℝ)..1,
                (emPoly5 u : ℂ) * (((N + K : ℕ) + u : ℝ) : ℂ) ^ (-s - 5) := by
        linear_combination -hid
      linear_combination hstep_eq
  -- Take K → ∞: LHS tends to `riemannZeta s`, boundary terms tend to 0, remainder tends to
  -- `zetaEM3Rem`.
  have hzeta_sum : HasSum (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) (riemannZeta s) := by
    rw [zeta_eq_tsum_one_div_nat_cpow hs]
    have hsumm : Summable (fun n : ℕ ↦ 1 / (n : ℂ) ^ s) := by
      refine Summable.of_norm ?_
      have hr : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ s.re) :=
        Real.summable_one_div_nat_rpow.mpr hs
      refine hr.congr fun n ↦ ?_
      rcases eq_or_ne n 0 with rfl | hn
      · have hs0 : s ≠ 0 := by intro h; rw [h] at hs; simp at hs; linarith
        have hre0' : s.re ≠ 0 := by linarith
        simp [Complex.zero_cpow hs0, Real.zero_rpow hre0']
      · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        rw [one_div, one_div, norm_inv, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hn_pos]
    exact hsumm.hasSum
  have hlhs_tend : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.Icc 1 (N + K), (n : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s)) := by
    have hadd : Tendsto (fun K : ℕ ↦ N + K + 1) atTop atTop :=
      (tendsto_add_atTop_nat (N + 1)).congr fun K ↦ by omega
    have hshift : Tendsto (fun K : ℕ ↦ ∑ n ∈ Finset.range (N + K + 1), 1 / (n : ℂ) ^ s)
        atTop (𝓝 (riemannZeta s)) :=
      hzeta_sum.tendsto_sum_nat.comp hadd
    refine hshift.congr fun K ↦ ?_
    have h0 : (0 : ℂ) ^ s = 0 :=
      Complex.zero_cpow (by intro h0; rw [h0] at hs; simp at hs; linarith)
    rw [Finset.range_eq_Ico, show N + K + 1 = (N + K) + 1 from rfl]
    have hsplit : Finset.Ico 0 (N + K + 1) = insert 0 (Finset.Icc 1 (N + K)) := by
      ext n; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert (by simp), Nat.cast_zero, h0, div_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [one_div, Complex.cpow_neg]
  have hcpow_zero : ∀ w : ℂ, w.re < 0 →
      Tendsto (fun K : ℕ ↦ ((N + K : ℕ) : ℂ) ^ w) atTop (𝓝 0) := by
    intro w hw
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : ∀ K : ℕ, ‖((N + K : ℕ) : ℂ) ^ w‖ = ((N + K : ℕ) : ℝ) ^ w.re := by
      intro K
      have hpos : (0 : ℝ) < ((N + K : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      simpa using Complex.norm_cpow_eq_rpow_re_of_pos hpos w
    simp_rw [h1]
    have hneg : 0 < -w.re := by linarith
    have h2 : Tendsto (fun K : ℕ ↦ ((N + K : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (by simpa [add_comm] using tendsto_add_atTop_nat N)
    simpa [Function.comp_def, neg_neg] using (tendsto_rpow_neg_atTop hneg).comp h2
  have hrem_sum : Summable (fun m : ℕ ↦
      ∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)) := by
    have hdom : Summable (fun m : ℕ ↦
        (1 / 4000 : ℝ) *
          ((((N + m : ℕ) : ℝ) ^ (-(s.re + 4)) - ((N + m + 1 : ℕ) : ℝ) ^ (-(s.re + 4))) /
            (s.re + 4))) := by
      simpa [mul_div_assoc] using
        ((hasSum_telescope_rpow hN (by linarith : 0 < s.re + 4)).summable.div_const
          (s.re + 4)).mul_left (1 / 4000 : ℝ)
    exact Summable.of_norm_bounded hdom fun m ↦ norm_em5_term_le hN hre0 m
  have hrhs_tend : Tendsto (fun K : ℕ ↦
        zetaEM3 N s -
          (((N + K : ℕ) : ℂ) ^ (1 - s) / (s - 1) -
            (1 / 2 : ℂ) * ((N + K : ℕ) : ℂ) ^ (-s) +
            (s / 12) * ((N + K : ℕ) : ℂ) ^ (-s - 1) -
            (s * (s + 1) * (s + 2) / 720) * ((N + K : ℕ) : ℂ) ^ (-s - 3)) -
          (s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) *
            ∑ m ∈ Finset.range K,
              ∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5))
      atTop (𝓝 (zetaEM3 N s + zetaEM3Rem N s)) := by
    have ht1 := (hcpow_zero (1 - s) (by simp; linarith)).div_const (s - 1)
    have ht2 := (hcpow_zero (-s) (by simp; linarith)).const_mul (1 / 2 : ℂ)
    have ht3 := (hcpow_zero (-s - 1) (by simp; linarith)).const_mul (s / 12)
    have ht4 := (hcpow_zero (-s - 3) (by simp; linarith)).const_mul (s * (s + 1) * (s + 2) / 720)
    have hbdry : Tendsto (fun K : ℕ ↦
        ((N + K : ℕ) : ℂ) ^ (1 - s) / (s - 1) -
          (1 / 2 : ℂ) * ((N + K : ℕ) : ℂ) ^ (-s) +
          (s / 12) * ((N + K : ℕ) : ℂ) ^ (-s - 1) -
          (s * (s + 1) * (s + 2) / 720) * ((N + K : ℕ) : ℂ) ^ (-s - 3)) atTop (𝓝 0) := by
      simpa using ((ht1.sub ht2).add ht3).sub ht4
    have hrem := hrem_sum.hasSum.tendsto_sum_nat.const_mul
      (s * (s + 1) * (s + 2) * (s + 3) * (s + 4))
    have hcomb := (tendsto_const_nhds (x := zetaEM3 N s) |>.sub hbdry).sub hrem
    simpa [zetaEM3Rem_def, sub_eq_add_neg, neg_mul] using hcomb
  exact tendsto_nhds_unique hlhs_tend (hrhs_tend.congr fun K ↦ (hstep_sum K).symm)

private lemma differentiableOn_zetaEM3Rem {N : ℕ} (hN : 1 ≤ N) :
    DifferentiableOn ℂ (zetaEM3Rem N) {s : ℂ | 0 < s.re} := by
  intro s₀ hs₀
  have hre0 : 0 < s₀.re := hs₀
  set r : ℝ := s₀.re / 2
  have hr_pos : 0 < r := by positivity
  have hball_re : ∀ s ∈ Metric.ball s₀ r, r < s.re := by
    intro s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have h1 := (Complex.abs_re_le_norm (s - s₀)).trans_lt hs
    have h2 := (abs_lt.mp h1).1
    simp only [Complex.sub_re] at h2
    dsimp [r] at h2 ⊢
    linarith
  let g : ℕ → ℂ → ℂ := fun m s ↦
    ∫ u in (0 : ℝ)..1, (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)
  let g' : ℕ → ℂ → ℂ := fun m s ↦
    ∫ u in (0 : ℝ)..1,
      (emPoly5 u : ℂ) * ((((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5) *
        (-Complex.log (((N + m : ℕ) + u : ℝ) : ℂ)))
  have hg_deriv : ∀ m : ℕ, ∀ s ∈ Metric.ball s₀ r, HasDerivAt (g m) (g' m s) s := by
    intro m s hs
    have hball_nhds : Metric.ball s₀ r ∈ 𝓝 s := Metric.isOpen_ball.mem_nhds hs
    have hpos_m : (0 : ℝ) < ((N + m : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    let bound : ℝ → ℝ := fun _ ↦
      (1 / 4000 : ℝ) * (((N + m : ℕ) : ℝ) ^ (-(r + 5)) * |Real.log (((N + m : ℕ) : ℝ) + 1)|)
    have hmeas : ∀ᶠ z in 𝓝 s, AEStronglyMeasurable
        (fun u : ℝ ↦ (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-z - 5))
        (volume.restrict (Set.uIoc 0 1)) := by
      refine Filter.Eventually.of_forall fun z ↦ ?_
      refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_uIoc
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hp5 : ContinuousAt (fun x : ℝ ↦ (emPoly5 x : ℂ)) u :=
        continuous_ofReal.continuousAt.comp (by rw [funext emPoly5_def]; fun_prop)
      have hcp : ContinuousAt (fun x : ℝ ↦ (((N + m : ℕ) + x : ℝ) : ℂ) ^ (-z - 5)) u :=
        (hasDerivAt_ofReal_add_cpow hpos_m (-z - 5) hu.1.le).continuousAt
      exact (hp5.mul hcp).continuousWithinAt
    have hint : IntervalIntegrable
        (fun u : ℝ ↦ (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)) volume 0 1 := by
      refine ContinuousOn.intervalIntegrable fun u hu ↦ ?_
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hp5 : ContinuousAt (fun x : ℝ ↦ (emPoly5 x : ℂ)) u :=
        continuous_ofReal.continuousAt.comp (by rw [funext emPoly5_def]; fun_prop)
      have hcp : ContinuousAt (fun x : ℝ ↦ (((N + m : ℕ) + x : ℝ) : ℂ) ^ (-s - 5)) u :=
        (hasDerivAt_ofReal_add_cpow hpos_m (-s - 5) hu.1).continuousAt
      exact (hp5.mul hcp).continuousWithinAt
    have hmeas' : AEStronglyMeasurable
        (fun u : ℝ ↦ (emPoly5 u : ℂ) *
          ((((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5) *
            (-Complex.log (((N + m : ℕ) + u : ℝ) : ℂ))))
        (volume.restrict (Set.uIoc 0 1)) := by
      refine ContinuousOn.aestronglyMeasurable (fun u hu ↦ ?_) measurableSet_uIoc
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hpu : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith [hu.1]
      have hp5 : ContinuousAt (fun x : ℝ ↦ (emPoly5 x : ℂ)) u :=
        continuous_ofReal.continuousAt.comp (by rw [funext emPoly5_def]; fun_prop)
      have hcp : ContinuousAt (fun x : ℝ ↦ (((N + m : ℕ) + x : ℝ) : ℂ) ^ (-s - 5)) u :=
        (hasDerivAt_ofReal_add_cpow hpos_m (-s - 5) hu.1.le).continuousAt
      have hlg : ContinuousAt (fun x : ℝ ↦ -Complex.log (((N + m : ℕ) + x : ℝ) : ℂ)) u := by
        have hmem : (((N + m : ℕ) + u : ℝ) : ℂ) ∈ slitPlane :=
          Complex.mem_slitPlane_iff.mpr (Or.inl (by simpa using hpu))
        have hc : ContinuousAt (fun x : ℝ ↦ (((N + m : ℕ) + x : ℝ) : ℂ)) u :=
          continuous_ofReal.continuousAt.comp (continuousAt_const.add continuousAt_id)
        have hclog : ContinuousAt Complex.log (((N + m : ℕ) + u : ℝ) : ℂ) :=
          (Complex.hasDerivAt_log hmem).continuousAt
        exact (hclog.comp (f := fun x : ℝ ↦ (((N + m : ℕ) + x : ℝ) : ℂ)) hc).neg
      exact (hp5.mul (hcp.mul hlg)).continuousWithinAt
    have hbd : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → ∀ z ∈ Metric.ball s₀ r,
        ‖(emPoly5 u : ℂ) * ((((N + m : ℕ) + u : ℝ) : ℂ) ^ (-z - 5) *
          (-Complex.log (((N + m : ℕ) + u : ℝ) : ℂ)))‖ ≤ bound u := by
      refine ae_of_all _ fun u hu z hz ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hpu : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) + u := by
        have : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + m by omega)
        linarith [hu.1]
      have hpu_pos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hpu_pos,
        ← Complex.ofReal_log hpu_pos.le, Complex.norm_real, Real.norm_eq_abs]
      have hre_z : r < z.re := hball_re z hz
      have hpow_le : (((N + m : ℕ) : ℝ) + u) ^ (-z - 5).re ≤
          ((N + m : ℕ) : ℝ) ^ (-(r + 5)) := by
        have hexp : (-z - 5).re = -(z.re + 5) := by simp; ring
        rw [hexp]
        calc (((N + m : ℕ) : ℝ) + u) ^ (-(z.re + 5))
            ≤ (((N + m : ℕ) : ℝ) + u) ^ (-(r + 5)) :=
              Real.rpow_le_rpow_of_exponent_le hpu (by linarith)
          _ ≤ ((N + m : ℕ) : ℝ) ^ (-(r + 5)) :=
              Real.rpow_le_rpow_of_nonpos hpos_m (by linarith [hu.1]) (by linarith)
      have hlog_le : |Real.log (((N + m : ℕ) : ℝ) + u)| ≤
          |Real.log (((N + m : ℕ) : ℝ) + 1)| := by
        have h0a : 0 ≤ Real.log (((N + m : ℕ) : ℝ) + u) := Real.log_nonneg hpu
        have h0b : 0 ≤ Real.log (((N + m : ℕ) : ℝ) + 1) := Real.log_nonneg (by linarith [hu.2])
        rw [abs_of_nonneg h0a, abs_of_nonneg h0b]
        exact Real.log_le_log hpu_pos (by linarith [hu.2])
      exact mul_le_mul (abs_emPoly5_le hu.1.le hu.2)
        (mul_le_mul hpow_le hlog_le (abs_nonneg _) (Real.rpow_nonneg hpos_m.le _))
        (by positivity) (by norm_num)
    have hdiff : ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 → ∀ z ∈ Metric.ball s₀ r,
        HasDerivAt (fun w : ℂ ↦ (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-w - 5))
          ((emPoly5 u : ℂ) * ((((N + m : ℕ) + u : ℝ) : ℂ) ^ (-z - 5) *
            (-Complex.log (((N + m : ℕ) + u : ℝ) : ℂ)))) z := by
      refine ae_of_all _ fun u hu z _ ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hpu : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith [hu.1]
      have hne0 : (((N + m : ℕ) + u : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpu.ne'
      have hexp : HasDerivAt (fun w : ℂ ↦ -w - 5) (-1) z :=
        (hasDerivAt_id z).neg.sub_const 5
      have hcp := HasDerivAt.const_cpow hexp (Or.inl hne0)
      refine (hcp.const_mul (emPoly5 u : ℂ)).congr_deriv ?_
      ring
    exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hball_nhds
      hmeas hint hmeas' hbd intervalIntegrable_const hdiff).2
  -- Uniform summable bound for `‖g' m s‖` on `ball s₀ r`:
  let u_bd : ℕ → ℝ := fun m ↦ (1 / 4000 : ℝ) * (((N + m : ℕ) : ℝ) ^ (-(3 : ℝ)))
  have hu_sum : Summable u_bd := by
    have hp : Summable (fun k : ℕ ↦ ((k : ℝ) ^ (3 : ℝ))⁻¹) :=
      Real.summable_nat_rpow_inv.mpr (by norm_num)
    have hshift : Summable (fun m : ℕ ↦ (((N + m : ℕ) : ℝ) ^ (3 : ℝ))⁻¹) := by
      simpa [add_comm] using (summable_nat_add_iff N).mpr hp
    refine (hshift.mul_left (1 / 4000 : ℝ)).congr fun m ↦ ?_
    simp [u_bd]
  have hg'_bd : ∀ m : ℕ, ∀ s ∈ Metric.ball s₀ r, ‖g' m s‖ ≤ u_bd m := by
    intro m s hs
    have hpos_m : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ N + m by omega)
    have hnorm_u : ∀ u ∈ Set.Ioc (0 : ℝ) 1,
        ‖(emPoly5 u : ℂ) * ((((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5) *
          (-Complex.log (((N + m : ℕ) + u : ℝ) : ℂ)))‖ ≤ u_bd m := by
      intro u hu
      have hpu : (1 : ℝ) ≤ ((N + m : ℕ) : ℝ) + u := by linarith [hu.1]
      have hpu_pos : (0 : ℝ) < ((N + m : ℕ) : ℝ) + u := by linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_cpow_eq_rpow_re_of_pos hpu_pos,
        ← Complex.ofReal_log hpu_pos.le, Complex.norm_real, Real.norm_eq_abs]
      have hre_s : r < s.re := hball_re s hs
      have hlog_le : |Real.log (((N + m : ℕ) : ℝ) + u)| ≤ ((N + m : ℕ) : ℝ) + u := by
        rw [abs_of_nonneg (Real.log_nonneg hpu)]
        linarith [Real.log_le_sub_one_of_pos hpu_pos]
      have hpow_le : (((N + m : ℕ) : ℝ) + u) ^ (-s - 5).re *
          |Real.log (((N + m : ℕ) : ℝ) + u)| ≤ ((N + m : ℕ) : ℝ) ^ (-(3 : ℝ)) := by
        have hexp : (-s - 5).re = -(s.re + 5) := by simp; ring
        rw [hexp]
        calc (((N + m : ℕ) : ℝ) + u) ^ (-(s.re + 5)) * |Real.log (((N + m : ℕ) : ℝ) + u)|
            ≤ (((N + m : ℕ) : ℝ) + u) ^ (-(s.re + 5)) * (((N + m : ℕ) : ℝ) + u) ^ (1 : ℝ) := by
              rw [Real.rpow_one]
              exact mul_le_mul_of_nonneg_left hlog_le (Real.rpow_nonneg hpu_pos.le _)
          _ = (((N + m : ℕ) : ℝ) + u) ^ (-(s.re + 4)) := by
              rw [← Real.rpow_add hpu_pos]; congr 1; ring
          _ ≤ (((N + m : ℕ) : ℝ) + u) ^ (-(3 : ℝ)) :=
              Real.rpow_le_rpow_of_exponent_le hpu (by linarith)
          _ ≤ ((N + m : ℕ) : ℝ) ^ (-(3 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hu.1]) (by norm_num)
      exact mul_le_mul (abs_emPoly5_le hu.1.le hu.2) hpow_le (by positivity) (by norm_num)
    have hle := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ hnorm_u) (intervalIntegrable_const (μ := volume))
    simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] using hle
  have hg0 : Summable fun m ↦ g m s₀ := by
    have hdom : Summable (fun m : ℕ ↦
        (1 / 4000 : ℝ) *
          ((((N + m : ℕ) : ℝ) ^ (-(s₀.re + 4)) - ((N + m + 1 : ℕ) : ℝ) ^ (-(s₀.re + 4))) /
            (s₀.re + 4))) := by
      simpa [mul_div_assoc] using
        ((hasSum_telescope_rpow hN (by linarith : 0 < s₀.re + 4)).summable.div_const
          (s₀.re + 4)).mul_left (1 / 4000 : ℝ)
    exact Summable.of_norm_bounded hdom fun m ↦ norm_em5_term_le hN hre0 m
  have htsum_diff : DifferentiableAt ℂ (fun s ↦ ∑' m : ℕ, g m s) s₀ :=
    (hasDerivAt_tsum_of_isPreconnected hu_sum Metric.isOpen_ball
      (convex_ball s₀ r).isPreconnected hg_deriv hg'_bd
      (Metric.mem_ball_self hr_pos) hg0 (Metric.mem_ball_self hr_pos)).differentiableAt
  have hpoly : DifferentiableAt ℂ
      (fun s : ℂ ↦ -(s * (s + 1) * (s + 2) * (s + 3) * (s + 4))) s₀ := by
    fun_prop
  have hprod : DifferentiableAt ℂ (zetaEM3Rem N) s₀ := by
    have hfun : zetaEM3Rem N =
        fun s ↦ -(s * (s + 1) * (s + 2) * (s + 3) * (s + 4)) * ∑' m : ℕ, g m s := by
      funext s; exact zetaEM3Rem_def N s
    rw [hfun]
    exact hpoly.fun_mul htsum_diff
  exact hprod.differentiableWithinAt

private lemma convex_comb_gt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : c < x) (hy : c < y) : c < a * x + b * y := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, one_mul, zero_add]; exact hy
  · have h1 : a * c < a * x := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * c ≤ b * y := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : (a + b) * c = c := by rw [hab, one_mul]
    linarith

private lemma convex_comb_lt {a b x y c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x < c) (hy : y < c) : a * x + b * y < c := by
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    rw [hb1, zero_mul, one_mul, zero_add]; exact hy
  · have h1 : a * x < a * c := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * y ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    have h3 : (a + b) * c = c := by rw [hab, one_mul]
    linarith

private lemma isPreconnected_rightHalf_punctured :
    IsPreconnected {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
  let A : Set ℂ := {s : ℂ | 0 < s.re ∧ 0 < s.im}
  let B : Set ℂ := {s : ℂ | 0 < s.re ∧ s.im < 0}
  let C : Set ℂ := {s : ℂ | 1 < s.re}
  let D : Set ℂ := {s : ℂ | 0 < s.re ∧ s.re < 1}
  have hconvA : Convex ℝ A := by
    intro x hx y hy a b ha hb hab
    exact ⟨by simpa using convex_comb_gt ha hb hab hx.1 hy.1,
      by simpa using convex_comb_gt ha hb hab hx.2 hy.2⟩
  have hconvB : Convex ℝ B := by
    intro x hx y hy a b ha hb hab
    exact ⟨by simpa using convex_comb_gt ha hb hab hx.1 hy.1,
      by simpa using convex_comb_lt ha hb hab hx.2 hy.2⟩
  have hconvC : Convex ℝ C := by
    intro x hx y hy a b ha hb hab
    change 1 < (a • x + b • y).re
    simpa using convex_comb_gt ha hb hab hx hy
  have hconvD : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    exact ⟨by simpa using convex_comb_gt ha hb hab hx.1 hy.1,
      by simpa using convex_comb_lt ha hb hab hx.2 hy.2⟩
  have hCA : IsPreconnected (C ∪ A) :=
    hconvC.isPreconnected.union (2 + I) (by simp [C]) (by simp [A]) hconvA.isPreconnected
  have hCAB : IsPreconnected ((C ∪ A) ∪ B) :=
    hCA.union (2 - I) (Or.inl (by simp [C])) (by simp [B]) hconvB.isPreconnected
  have hCABD : IsPreconnected (((C ∪ A) ∪ B) ∪ D) :=
    hCAB.union (1 / 2 + I) (Or.inl (Or.inr (by simp [A]))) (by simp [D]; norm_num)
      hconvD.isPreconnected
  have heq : (((C ∪ A) ∪ B) ∪ D) = {s : ℂ | 0 < s.re ∧ s ≠ 1} := by
    ext s
    change (((1 < s.re ∨ (0 < s.re ∧ 0 < s.im)) ∨ (0 < s.re ∧ s.im < 0)) ∨
      (0 < s.re ∧ s.re < 1)) ↔ (0 < s.re ∧ s ≠ 1)
    constructor
    · rintro (((hC | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact ⟨by linarith, fun h ↦ by rw [h] at hC; simp at hC⟩
      · exact ⟨h1, fun h ↦ by rw [h] at h2; simp at h2⟩
      · exact ⟨h1, fun h ↦ by rw [h] at h2; simp at h2⟩
      · exact ⟨h1, fun h ↦ by rw [h] at h2; simp at h2⟩
    · rintro ⟨hre, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq1 | hgt
      · exact Or.inr ⟨hre, hlt⟩
      · rcases lt_trichotomy s.im 0 with him | him0 | him
        · exact Or.inl (Or.inr ⟨hre, him⟩)
        · exfalso; exact hne (Complex.ext (by simpa using heq1) (by simpa using him0))
        · exact Or.inl (Or.inl (Or.inr ⟨hre, him⟩))
      · exact Or.inl (Or.inl (Or.inl hgt))
  rwa [← heq]

/-- Order-3 Euler–Maclaurin formula for `riemannZeta s` on the open right half-plane
`0 < s.re`, `s ≠ 1`, for every `N ≥ 1`. -/
theorem riemannZeta_eq_zetaEM3_add_rem {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hre : 0 < s.re)
    (hne : s ≠ 1) :
    riemannZeta s = zetaEM3 N s + zetaEM3Rem N s := by
  let U : Set ℂ := {z : ℂ | 0 < z.re ∧ z ≠ 1}
  have hU_open : IsOpen U :=
    (isOpen_lt continuous_const Complex.continuous_re).inter isOpen_ne
  have hU_pre : IsPreconnected U := isPreconnected_rightHalf_punctured
  have hana_lhs : AnalyticOnNhd ℂ riemannZeta U := by
    have hdiff : DifferentiableOn ℂ riemannZeta U := fun z hz ↦
      (differentiableAt_riemannZeta hz.2).differentiableWithinAt
    exact hdiff.analyticOnNhd hU_open
  have hana_rhs : AnalyticOnNhd ℂ (fun z ↦ zetaEM3 N z + zetaEM3Rem N z) U := by
    have hdiff_main : DifferentiableOn ℂ (zetaEM3 N) U := by
      intro z hz
      have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsum : DifferentiableAt ℂ (fun w : ℂ ↦ ∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) z := by
        refine DifferentiableAt.fun_sum fun n hn ↦ ?_
        have hn0 : (n : ℂ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
        exact ((differentiableAt_id.neg).const_cpow (Or.inl hn0))
      have ht1 : DifferentiableAt ℂ (fun w : ℂ ↦ (N : ℂ) ^ (1 - w) / (w - 1)) z :=
        ((differentiableAt_const (1 : ℂ)).sub differentiableAt_id).const_cpow (Or.inl hN0) |>.div
          (differentiableAt_id.sub (differentiableAt_const 1)) (sub_ne_zero.mpr hz.2)
      have ht2 : DifferentiableAt ℂ (fun w : ℂ ↦ (1 / 2 : ℂ) * (N : ℂ) ^ (-w)) z :=
        (differentiableAt_id.neg.const_cpow (Or.inl hN0)).const_mul _
      have ht3 : DifferentiableAt ℂ (fun w : ℂ ↦ (w / 12) * (N : ℂ) ^ (-w - 1)) z :=
        (differentiableAt_id.div_const 12).mul
          ((differentiableAt_id.neg.sub_const 1).const_cpow (Or.inl hN0))
      have ht4 : DifferentiableAt ℂ
          (fun w : ℂ ↦ (w * (w + 1) * (w + 2) / 720) * (N : ℂ) ^ (-w - 3)) z := by
        have hp : DifferentiableAt ℂ (fun w : ℂ ↦ w * (w + 1) * (w + 2) / 720) z := by fun_prop
        exact hp.mul ((differentiableAt_id.neg.sub_const 3).const_cpow (Or.inl hN0))
      have hfun : zetaEM3 N = fun w : ℂ ↦
          (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-w)) + (N : ℂ) ^ (1 - w) / (w - 1) -
            (1 / 2 : ℂ) * (N : ℂ) ^ (-w) + (w / 12) * (N : ℂ) ^ (-w - 1) -
            (w * (w + 1) * (w + 2) / 720) * (N : ℂ) ^ (-w - 3) := by
        funext w; exact zetaEM3_def N w
      rw [hfun]
      exact ((((hsum.fun_add ht1).fun_sub ht2).fun_add ht3).fun_sub ht4).differentiableWithinAt
    have hdiff_rem : DifferentiableOn ℂ (zetaEM3Rem N) U :=
      (differentiableOn_zetaEM3Rem hN).mono fun _ hz ↦ hz.1
    exact (hdiff_main.add hdiff_rem).analyticOnNhd hU_open
  have hev : riemannZeta =ᶠ[𝓝 (2 : ℂ)] (fun z ↦ zetaEM3 N z + zetaEM3Rem N z) := by
    have hopen : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
    exact Filter.eventually_of_mem hopen fun z hz ↦ riemannZeta_eq_em3_of_one_lt_re hN hz
  have h2U : (2 : ℂ) ∈ U := ⟨by simp, by norm_num⟩
  exact hana_lhs.eqOn_of_preconnected_of_eventuallyEq hana_rhs hU_pre h2U hev ⟨hre, hne⟩

/-- Explicit error bound for the order-3 Euler–Maclaurin approximation `zetaEM3 N s`
on the open right half-plane `0 < s.re`, `s ≠ 1`, for every `N ≥ 1`. -/
theorem norm_riemannZeta_sub_zetaEM3_le {N : ℕ} (hN : 1 ≤ N) {s : ℂ} (hre : 0 < s.re)
    (hne : s ≠ 1) :
    ‖riemannZeta s - zetaEM3 N s‖ ≤
      (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖) /
        (4000 * (s.re + 4) * (N : ℝ) ^ (s.re + 4)) := by
  rw [riemannZeta_eq_zetaEM3_add_rem hN hre hne, add_sub_cancel_left, zetaEM3Rem_def, norm_mul,
    norm_neg, norm_mul, norm_mul, norm_mul, norm_mul]
  have hhas := (hasSum_telescope_rpow hN (by linarith : 0 < s.re + 4)).div_const (s.re + 4)
  have hhas2 := hhas.mul_left (1 / 4000 : ℝ)
  have htsum_bd : ‖∑' m : ℕ, ∫ u in (0 : ℝ)..1,
        (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)‖ ≤
      (1 / 4000 : ℝ) * ((N : ℝ) ^ (-(s.re + 4)) / (s.re + 4)) := by
    calc ‖∑' m : ℕ, ∫ u in (0 : ℝ)..1,
            (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)‖
        ≤ ∑' m : ℕ, ‖∫ u in (0 : ℝ)..1,
            (emPoly5 u : ℂ) * (((N + m : ℕ) + u : ℝ) : ℂ) ^ (-s - 5)‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
            (fun m ↦ norm_em5_term_le hN hre m) hhas2.summable)
      _ ≤ ∑' m : ℕ, (1 / 4000 : ℝ) *
            ((((N + m : ℕ) : ℝ) ^ (-(s.re + 4)) - ((N + m + 1 : ℕ) : ℝ) ^ (-(s.re + 4))) /
              (s.re + 4)) :=
          Summable.tsum_le_tsum (fun m ↦ norm_em5_term_le hN hre m)
            (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
              (fun m ↦ norm_em5_term_le hN hre m) hhas2.summable)
            hhas2.summable
      _ = (1 / 4000 : ℝ) * ((N : ℝ) ^ (-(s.re + 4)) / (s.re + 4)) := hhas2.tsum_eq
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrhs_eq :
      (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖) *
        ((1 / 4000 : ℝ) * ((N : ℝ) ^ (-(s.re + 4)) / (s.re + 4))) =
      (‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖) /
        (4000 * (s.re + 4) * (N : ℝ) ^ (s.re + 4)) := by
    rw [Real.rpow_neg hNpos.le]
    field_simp [(Real.rpow_pos_of_pos hNpos _).ne', show s.re + 4 ≠ 0 by linarith]
  rw [← hrhs_eq]
  exact mul_le_mul_of_nonneg_left htsum_bd (by positivity)

/-- Approximation of `hardyZ t` by the order-3 Euler–Maclaurin sum `zetaEM3 N (1 / 2 + t * I)`
with an arbitrary approximate phase `θ`. -/
theorem abs_hardyZ_sub_em3_le {N : ℕ} (hN : 1 ≤ N) (t θ : ℝ) :
    |hardyZ t - (Complex.exp ((θ : ℂ) * I) * zetaEM3 N (1 / 2 + t * I)).re| ≤
      |RiemannSiegel.theta t - θ| * ‖zetaEM3 N (1 / 2 + t * I)‖ +
        (‖(1 / 2 : ℂ) + t * I‖ * ‖(3 / 2 : ℂ) + t * I‖ * ‖(5 / 2 : ℂ) + t * I‖ *
          ‖(7 / 2 : ℂ) + t * I‖ * ‖(9 / 2 : ℂ) + t * I‖) /
          (18000 * (N : ℝ) ^ (9 / 2 : ℝ)) := by
  set s : ℂ := 1 / 2 + t * I
  set ϑ : ℝ := RiemannSiegel.theta t
  have hs_re : s.re = 1 / 2 := by simp [s]
  have hs_ne : s ≠ 1 := by
    intro h
    have : s.re = 1 := by rw [h]; simp
    linarith
  have hZ : hardyZ t = (Complex.exp ((ϑ : ℂ) * I) * riemannZeta s).re := by
    have h := congrArg Complex.re (RiemannSiegel.exp_I_theta_mul_riemannZeta t)
    rw [mul_comm I (RiemannSiegel.theta t : ℂ)] at h
    simpa [s, ϑ] using h.symm
  have hdiff : hardyZ t - (Complex.exp ((θ : ℂ) * I) * zetaEM3 N s).re =
      (Complex.exp ((ϑ : ℂ) * I) * (riemannZeta s - zetaEM3 N s)).re +
      ((Complex.exp ((ϑ : ℂ) * I) - Complex.exp ((θ : ℂ) * I)) *
        zetaEM3 N s).re := by
    rw [hZ]
    simp only [mul_sub, sub_mul, Complex.sub_re]
    ring
  rw [hdiff]
  have h1 : |(Complex.exp ((ϑ : ℂ) * I) * (riemannZeta s - zetaEM3 N s)).re| ≤
      ‖riemannZeta s - zetaEM3 N s‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have h2 : |((Complex.exp ((ϑ : ℂ) * I) - Complex.exp ((θ : ℂ) * I)) *
      zetaEM3 N s).re| ≤ |ϑ - θ| * ‖zetaEM3 N s‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul]
    have hexp_lip : ‖Complex.exp ((ϑ : ℂ) * I) - Complex.exp ((θ : ℂ) * I)‖ ≤ |ϑ - θ| := by
      have hsub : Complex.exp ((ϑ : ℂ) * I) - Complex.exp ((θ : ℂ) * I) =
          Complex.exp ((θ : ℂ) * I) *
            (Complex.exp (((ϑ - θ : ℝ) : ℂ) * I) - 1) := by
        rw [mul_sub, mul_one, ← Complex.exp_add]
        congr 2; simp only [Complex.ofReal_sub]; ring
      rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      set x : ℝ := ϑ - θ
      have hftc : (∫ u in (0 : ℝ)..x, I * Complex.exp ((u : ℂ) * I)) =
          Complex.exp ((x : ℂ) * I) - 1 := by
        have hd : ∀ u ∈ Set.uIcc (0 : ℝ) x,
            HasDerivAt (fun r : ℝ ↦ Complex.exp ((r : ℂ) * I))
              (I * Complex.exp ((u : ℂ) * I)) u := by
          intro u _
          have h1 : HasDerivAt (fun r : ℝ ↦ (r : ℂ) * I) I u := by
            simpa using (hasDerivAt_id u).ofReal_comp.mul_const I
          simpa [mul_comm] using h1.cexp
        have hc : ContinuousOn (fun r : ℝ ↦ I * Complex.exp ((r : ℂ) * I)) (Set.uIcc 0 x) :=
          (continuous_const.mul (Complex.continuous_exp.comp
            (continuous_ofReal.mul continuous_const))).continuousOn
        simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable
      rw [← hftc]
      have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (C := (1 : ℝ))
        (a := (0 : ℝ)) (b := x) (f := fun u : ℝ ↦ I * Complex.exp ((u : ℂ) * I))
        (fun u _ ↦ by rw [norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul])
      simpa using hbd
    exact mul_le_mul_of_nonneg_right hexp_lip (norm_nonneg _)
  have hem := norm_riemannZeta_sub_zetaEM3_le hN (by linarith : 0 < s.re) hs_ne
  have hs1 : s + 1 = (3 / 2 : ℂ) + t * I := by dsimp [s]; ring
  have hs2 : s + 2 = (5 / 2 : ℂ) + t * I := by dsimp [s]; ring
  have hs3 : s + 3 = (7 / 2 : ℂ) + t * I := by dsimp [s]; ring
  have hs4 : s + 4 = (9 / 2 : ℂ) + t * I := by dsimp [s]; ring
  rw [hs_re, hs1, hs2, hs3, hs4] at hem
  have hdenom : 4000 * (1 / 2 + 4 : ℝ) = 18000 := by norm_num
  have hexp92 : (1 / 2 + 4 : ℝ) = (9 / 2 : ℝ) := by norm_num
  rw [hdenom, hexp92] at hem
  linarith [abs_add_le
    (Complex.exp ((ϑ : ℂ) * I) * (riemannZeta s - zetaEM3 N s)).re
    ((Complex.exp ((ϑ : ℂ) * I) - Complex.exp ((θ : ℂ) * I)) *
      zetaEM3 N s).re]

private lemma norm_ofReal_add_mul_I_le {a b t : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    ‖(a : ℂ) + t * I‖ ≤ Real.sqrt (b ^ 2 + t ^ 2) := by
  have hsq : ‖(a : ℂ) + t * I‖ ^ 2 = a ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]
  exact Real.sqrt_le_sqrt (by nlinarith)

/-- Uniform interval lower bound on `Re ζ(σ + t * I)` for `σ ∈ [σ₀, σ₁]`, using monotonicity of
`n ^ (-σ)` in `σ` so no derivative estimate is needed. -/
theorem re_riemannZeta_ge_of_em3_interval {N : ℕ} (hN : 1 ≤ N) {σ₀ σ₁ σ t : ℝ}
    (hσ₀ : 0 < σ₀) (hlo : σ₀ ≤ σ) (hhi : σ ≤ σ₁) (ht : 0 < t) :
    (∑ n ∈ Finset.Icc 1 N,
        (if 0 ≤ Real.cos (t * Real.log n) then (n : ℝ) ^ (-σ₁) else (n : ℝ) ^ (-σ₀)) *
          Real.cos (t * Real.log n)) -
      ((N : ℝ) ^ (1 - σ₀) / t + (1 / 2 : ℝ) * (N : ℝ) ^ (-σ₀) +
        (Real.sqrt (σ₁ ^ 2 + t ^ 2) / 12) * (N : ℝ) ^ (-σ₀ - 1) +
        (Real.sqrt (σ₁ ^ 2 + t ^ 2) * Real.sqrt ((σ₁ + 1) ^ 2 + t ^ 2) *
          Real.sqrt ((σ₁ + 2) ^ 2 + t ^ 2) / 720) * (N : ℝ) ^ (-σ₀ - 3) +
        (Real.sqrt (σ₁ ^ 2 + t ^ 2) * Real.sqrt ((σ₁ + 1) ^ 2 + t ^ 2) *
          Real.sqrt ((σ₁ + 2) ^ 2 + t ^ 2) * Real.sqrt ((σ₁ + 3) ^ 2 + t ^ 2) *
          Real.sqrt ((σ₁ + 4) ^ 2 + t ^ 2)) /
          (4000 * (σ₀ + 4) * (N : ℝ) ^ (σ₀ + 4))) ≤
      (riemannZeta ((σ : ℂ) + t * I)).re := by
  set s : ℂ := (σ : ℂ) + t * I
  have hs_re : s.re = σ := by simp [s]
  have hs_im : s.im = t := by simp [s]
  have hs_pos : 0 < s.re := by linarith
  have hs_ne : s ≠ 1 := by
    intro h
    have : s.im = 0 := by rw [h]; simp
    linarith
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  -- 1. Finite sum real part lower bound by monotonicity of `n ^ (-σ)`
  have hsum_re :
      (∑ n ∈ Finset.Icc 1 N,
        (if 0 ≤ Real.cos (t * Real.log n) then (n : ℝ) ^ (-σ₁) else (n : ℝ) ^ (-σ₀)) *
          Real.cos (t * Real.log n)) ≤
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)).re := by
    rw [Complex.re_sum]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn).1
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hterm_re : ((n : ℂ) ^ (-s)).re = (n : ℝ) ^ (-σ) * Real.cos (t * Real.log n) := by
      have hn0 : (n : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hn).1; omega)
      rw [Complex.cpow_def_of_ne_zero hn0, ← Complex.ofReal_natCast,
        ← Complex.ofReal_log hn_pos.le]
      have harg : (Real.log n : ℂ) * (-s) =
          ((-σ * Real.log n : ℝ) : ℂ) + (-(t * Real.log n) : ℝ) * I := by
        apply Complex.ext <;> simp [s] <;> ring
      rw [harg, Complex.exp_add, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
        Complex.exp_ofReal_mul_I_re, zero_mul, sub_zero, Real.cos_neg,
        Real.rpow_def_of_pos hn_pos, mul_comm (-σ)]
    rw [hterm_re]
    split_ifs with hc
    · exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hc
    · push Not at hc
      exact mul_le_mul_of_nonpos_right
        (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hc.le
  -- 2. Norms of `s + k`
  have hσ0_le : 0 ≤ σ := by linarith
  have hn0 : ‖s‖ ≤ Real.sqrt (σ₁ ^ 2 + t ^ 2) := norm_ofReal_add_mul_I_le hσ0_le hhi
  have hn1 : ‖s + 1‖ ≤ Real.sqrt ((σ₁ + 1) ^ 2 + t ^ 2) := by
    have : s + 1 = ((σ + 1 : ℝ) : ℂ) + t * I := by simp [s]; ring
    rw [this]; exact norm_ofReal_add_mul_I_le (by linarith) (by linarith)
  have hn2 : ‖s + 2‖ ≤ Real.sqrt ((σ₁ + 2) ^ 2 + t ^ 2) := by
    have : s + 2 = ((σ + 2 : ℝ) : ℂ) + t * I := by simp [s]; ring
    rw [this]; exact norm_ofReal_add_mul_I_le (by linarith) (by linarith)
  have hn3 : ‖s + 3‖ ≤ Real.sqrt ((σ₁ + 3) ^ 2 + t ^ 2) := by
    have : s + 3 = ((σ + 3 : ℝ) : ℂ) + t * I := by simp [s]; ring
    rw [this]; exact norm_ofReal_add_mul_I_le (by linarith) (by linarith)
  have hn4 : ‖s + 4‖ ≤ Real.sqrt ((σ₁ + 4) ^ 2 + t ^ 2) := by
    have : s + 4 = ((σ + 4 : ℝ) : ℂ) + t * I := by simp [s]; ring
    rw [this]; exact norm_ofReal_add_mul_I_le (by linarith) (by linarith)
  -- 3. Boundary term bounds
  have hb1 : ‖(N : ℂ) ^ (1 - s) / (s - 1)‖ ≤ (N : ℝ) ^ (1 - σ₀) / t := by
    rw [norm_div, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    have hre1 : (1 - s).re = 1 - σ := by simp [s]
    rw [hre1]
    have hden : t ≤ ‖s - 1‖ := by
      have := Complex.abs_im_le_norm (s - 1)
      have him : (s - 1).im = t := by simp [s]
      rw [him, abs_of_pos ht] at this
      exact this
    exact div_le_div₀ (Real.rpow_nonneg hNpos.le _)
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) ht hden
  have hb2 : ‖(1 / 2 : ℂ) * (N : ℂ) ^ (-s)‖ ≤ (1 / 2 : ℝ) * (N : ℝ) ^ (-σ₀) := by
    rw [norm_mul, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    have hhalf : ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) := by norm_num
    have hre2 : (-s).re = -σ := by simp [s]
    rw [hhalf, hre2]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)) (by norm_num)
  have hb3 : ‖(s / 12) * (N : ℂ) ^ (-s - 1)‖ ≤
      (Real.sqrt (σ₁ ^ 2 + t ^ 2) / 12) * (N : ℝ) ^ (-σ₀ - 1) := by
    rw [norm_mul, norm_div, Complex.norm_ofNat, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    have hre3 : (-s - 1).re = -σ - 1 := by simp [s]
    rw [hre3]
    exact mul_le_mul (div_le_div_of_nonneg_right hn0 (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
      (Real.rpow_nonneg hNpos.le _) (by positivity)
  have hb4 : ‖(s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3)‖ ≤
      (Real.sqrt (σ₁ ^ 2 + t ^ 2) * Real.sqrt ((σ₁ + 1) ^ 2 + t ^ 2) *
        Real.sqrt ((σ₁ + 2) ^ 2 + t ^ 2) / 720) * (N : ℝ) ^ (-σ₀ - 3) := by
    rw [norm_mul, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos hNpos]
    have hre4 : (-s - 3).re = -σ - 3 := by simp [s]
    rw [hre4]
    have hprod3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤
        Real.sqrt (σ₁ ^ 2 + t ^ 2) * Real.sqrt ((σ₁ + 1) ^ 2 + t ^ 2) *
          Real.sqrt ((σ₁ + 2) ^ 2 + t ^ 2) :=
      mul_le_mul (mul_le_mul hn0 hn1 (norm_nonneg _) (Real.sqrt_nonneg _)) hn2
        (norm_nonneg _) (by positivity)
    exact mul_le_mul (div_le_div_of_nonneg_right hprod3 (by norm_num))
      (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
      (Real.rpow_nonneg hNpos.le _) (by positivity)
  have hrem := norm_riemannZeta_sub_zetaEM3_le hN hs_pos hs_ne
  rw [hs_re] at hrem
  have hrem2 : ‖riemannZeta s - zetaEM3 N s‖ ≤
      (Real.sqrt (σ₁ ^ 2 + t ^ 2) * Real.sqrt ((σ₁ + 1) ^ 2 + t ^ 2) *
        Real.sqrt ((σ₁ + 2) ^ 2 + t ^ 2) * Real.sqrt ((σ₁ + 3) ^ 2 + t ^ 2) *
        Real.sqrt ((σ₁ + 4) ^ 2 + t ^ 2)) / (4000 * (σ₀ + 4) * (N : ℝ) ^ (σ₀ + 4)) := by
    refine hrem.trans ?_
    have hnum : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ * ‖s + 3‖ * ‖s + 4‖ ≤
        Real.sqrt (σ₁ ^ 2 + t ^ 2) * Real.sqrt ((σ₁ + 1) ^ 2 + t ^ 2) *
          Real.sqrt ((σ₁ + 2) ^ 2 + t ^ 2) * Real.sqrt ((σ₁ + 3) ^ 2 + t ^ 2) *
          Real.sqrt ((σ₁ + 4) ^ 2 + t ^ 2) := by
      have hp3 : ‖s‖ * ‖s + 1‖ * ‖s + 2‖ ≤
          Real.sqrt (σ₁ ^ 2 + t ^ 2) * Real.sqrt ((σ₁ + 1) ^ 2 + t ^ 2) *
            Real.sqrt ((σ₁ + 2) ^ 2 + t ^ 2) :=
        mul_le_mul (mul_le_mul hn0 hn1 (norm_nonneg _) (Real.sqrt_nonneg _)) hn2
          (norm_nonneg _) (by positivity)
      have hp4 := mul_le_mul hp3 hn3 (norm_nonneg _) (by positivity)
      exact mul_le_mul hp4 hn4 (norm_nonneg _) (by positivity)
    have hden : 4000 * (σ₀ + 4) * (N : ℝ) ^ (σ₀ + 4) ≤ 4000 * (σ + 4) * (N : ℝ) ^ (σ + 4) := by
      exact mul_le_mul (by linarith) (Real.rpow_le_rpow_of_exponent_le hN1 (by linarith))
        (Real.rpow_nonneg hNpos.le _) (by linarith)
    exact div_le_div₀ (by positivity) hnum (by positivity) hden
  -- Combine real parts:
  have hsplit : (riemannZeta s).re =
      (∑ n ∈ Finset.Icc 1 N, (n : ℂ) ^ (-s)).re +
      ((N : ℂ) ^ (1 - s) / (s - 1)).re -
      ((1 / 2 : ℂ) * (N : ℂ) ^ (-s)).re +
      ((s / 12) * (N : ℂ) ^ (-s - 1)).re -
      ((s * (s + 1) * (s + 2) / 720) * (N : ℂ) ^ (-s - 3)).re +
      (riemannZeta s - zetaEM3 N s).re := by
    have : riemannZeta s = zetaEM3 N s + (riemannZeta s - zetaEM3 N s) := by ring
    conv_lhs => rw [this]
    simp only [zetaEM3_def, Complex.add_re, Complex.sub_re]
  rw [hsplit]
  have hr1 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb1)).1
  have hr2 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb2)).2
  have hr3 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb3)).1
  have hr4 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hb4)).2
  have hr5 := (abs_le.mp ((Complex.abs_re_le_norm _).trans hrem2)).1
  linarith

end Nat.ExplicitPrimeAbundancy
