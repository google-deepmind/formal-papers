/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
public import Mathlib.Basic.Real.Sign

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.ZetaValues

/-!
# Twisted Trigonometric Lattice Sums

Establishes closed-form evaluations and convergence theorems for twisted and untwisted
one-dimensional trigonometric lattice sums over `ℤ`:

1. **Linear twisted lattice sum** (`TwistedLattice.tendsto_sum_exp_mul_div_add`): for `0 < θ < 1`
   and `x ∉ 2πℤ`, the symmetric partial sums `∑_{m=-M}^M exp(i x (m + θ)) / (m + θ)` converge as
   `M → ∞` to `(π / sin(πθ)) * exp(2π i θ (⌊x / (2π)⌋ + 1/2))`.
2. **Midpoint evaluation at integer multiples**
   (`TwistedLattice.tendsto_sum_exp_mul_div_add_at_int_mul`): at `x = 2π k` (`k ∈ ℤ`), the
   symmetric partial sums converge to `(π / sin(πθ)) * cos(πθ) * exp(2π i θ k)`.
3. **Quadratic twisted lattice sum** (`TwistedLattice.summable_exp_mul_div_add_sq`,
   `TwistedLattice.tsum_exp_mul_div_add_sq`): for `0 < θ < 1` and all `x ∈ ℝ`, the series
   `∑_{m ∈ ℤ} exp(i x (m + θ)) / (m + θ)^2` converges absolutely to the piecewise linear-twisted
   polynomial `(π / sin(πθ))^2 * exp(2π i θ ⌊x / (2π) + 1/2⌋) + (i π / sin(πθ)) *
   (x - 2π ⌊x / (2π) + 1/2⌋) * exp(2π i θ (⌊x / (2π)⌋ + 1/2))`.
4. **Integer-lattice sawtooth and quadratic sums** (`TwistedLattice.tsum_inv_sq_mul_exp`,
   `TwistedLattice.tendsto_sum_inv_mul_exp`): the `θ → 0` counterparts over `ℤ \ {0}`.
5. **Nontrivial witness** (`TwistedLattice.twistedLattice_half_pi_witness`): explicit evaluation at
   `θ = 1/2` and `x = π` yielding `i π`.

## Main declarations

* `TwistedLattice.tendsto_sum_exp_mul_div_add`: linear twisted lattice sum away from `2πℤ`.
* `TwistedLattice.tendsto_sum_exp_mul_div_add_at_int_mul`: midpoint evaluation at `2π k`.
* `TwistedLattice.summable_exp_mul_div_add_sq`, `TwistedLattice.hasSum_exp_mul_div_add_sq`,
  `TwistedLattice.tsum_exp_mul_div_add_sq`: absolute summability and exact value of the quadratic
  twisted lattice sum for all `x ∈ ℝ`.
* `TwistedLattice.summable_inv_sq_mul_exp`, `TwistedLattice.tsum_inv_sq_mul_exp`,
  `TwistedLattice.tendsto_sum_inv_mul_exp`: untwisted quadratic and linear lattice sums.
* `TwistedLattice.twistedLattice_half_pi_witness`: explicit evaluation at `θ = 1/2`, `x = π`.

## References

* Etienne Granet, *Wavelet representation of hardcore bosons*, arXiv:2303.17494 (2023) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped Real Topology

namespace TwistedLattice

/-! ### 1. Floor Reduction and Oscillatory Integration by Parts -/

private lemma exp_I_mul_sub_two_pi_mul_int (x θ : ℝ) (k m : ℤ) :
    Complex.exp (Complex.I * x * ((m : ℂ) + θ)) =
      Complex.exp (2 * Real.pi * Complex.I * θ * (k : ℂ)) *
        Complex.exp (Complex.I * (x - 2 * Real.pi * k) * ((m : ℂ) + θ)) := by
  have hexp : Complex.exp (((-(k * m) : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I (-(k * m))
  rw [← Complex.exp_add, ← mul_one (Complex.exp (Complex.I * x * ((m : ℂ) + θ))),
    ← hexp, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma sub_two_pi_mul_floor_mem_Ico (x : ℝ) :
    x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋ ∈ Set.Ico 0 (2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  have hle : 2 * Real.pi * ⌊x / (2 * Real.pi)⌋ ≤ x :=
    (le_div_iff₀' hpi).mp (Int.floor_le _)
  have hlt : x < 2 * Real.pi * ((⌊x / (2 * Real.pi)⌋ : ℝ) + 1) :=
    (div_lt_iff₀' hpi).mp (Int.lt_floor_add_one _)
  exact ⟨by linarith, by linarith⟩

private lemma sub_two_pi_mul_floor_mem_Ioo {x : ℝ} (hx : ∀ k : ℤ, x ≠ 2 * Real.pi * k) :
    x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋ ∈ Set.Ioo 0 (2 * Real.pi) := by
  have hico := sub_two_pi_mul_floor_mem_Ico x
  refine ⟨lt_of_le_of_ne hico.1 fun h ↦ hx ⌊x / (2 * Real.pi)⌋ (by linarith), hico.2⟩

private lemma floor_add_half_eq_of_lt {x : ℝ}
    (hy : x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋ < Real.pi) :
    ⌊x / (2 * Real.pi) + 1 / 2⌋ = ⌊x / (2 * Real.pi)⌋ := by
  set n : ℤ := ⌊x / (2 * Real.pi)⌋
  set y : ℝ := x - 2 * Real.pi * n
  have hy0 : 0 ≤ y := (sub_two_pi_mul_floor_mem_Ico x).1
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdecomp : x / (2 * Real.pi) + 1 / 2 = (n : ℝ) + (y / (2 * Real.pi) + 1 / 2) := by
    dsimp [y]; field_simp; ring
  have hy_half : y / (2 * Real.pi) < 1 / 2 := by rw [div_lt_iff₀ hpi]; linarith
  rw [hdecomp, Int.floor_intCast_add,
    Int.floor_eq_zero_iff.mpr ⟨by positivity, by linarith⟩, add_zero]

private lemma floor_add_half_eq_of_le {x : ℝ}
    (hy : Real.pi ≤ x - 2 * Real.pi * ⌊x / (2 * Real.pi)⌋) :
    ⌊x / (2 * Real.pi) + 1 / 2⌋ = ⌊x / (2 * Real.pi)⌋ + 1 := by
  set n : ℤ := ⌊x / (2 * Real.pi)⌋
  set y : ℝ := x - 2 * Real.pi * n
  have hy2 : y < 2 * Real.pi := (sub_two_pi_mul_floor_mem_Ico x).2
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdecomp : x / (2 * Real.pi) + 1 / 2 = ((n + 1 : ℤ) : ℝ) + (y / (2 * Real.pi) - 1 / 2) := by
    dsimp [y]; push_cast; field_simp; ring
  have h12 : 1 / 2 ≤ y / (2 * Real.pi) := by rw [le_div_iff₀ hpi]; linarith
  have hlt1 : y / (2 * Real.pi) < 1 := (div_lt_one hpi).mpr hy2
  rw [hdecomp, Int.floor_intCast_add,
    Int.floor_eq_zero_iff.mpr ⟨by linarith, by linarith⟩, add_zero]

private lemma insert_Icc_succ (M : ℕ) :
    Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) =
      insert ((M : ℤ) + 1) (insert (-((M : ℤ) + 1)) (Finset.Icc (-(M : ℤ)) M)) := by
  ext m
  simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]
  omega

private lemma exp_sub_neg_mul_sum_exp (M : ℕ) (t : ℝ) :
    (Complex.exp (Complex.I * t / 2) - Complex.exp (-Complex.I * t / 2)) *
        ∑ m ∈ Finset.Icc (-(M : ℤ)) M, Complex.exp (Complex.I * t * m) =
      Complex.exp (Complex.I * ((M : ℂ) + 1 / 2) * t) -
        Complex.exp (-Complex.I * ((M : ℂ) + 1 / 2) * t) := by
  induction M with
  | zero =>
    simp only [CharP.cast_eq_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton, Int.cast_zero,
      mul_zero, Complex.exp_zero, mul_one, zero_add]
    congr 2 <;> ring
  | succ M ih =>
    have hnm1 : -((M : ℤ) + 1) ∉ Finset.Icc (-(M : ℤ)) M := by simp
    have hnm2 : (M : ℤ) + 1 ∉ insert (-((M : ℤ) + 1)) (Finset.Icc (-(M : ℤ)) M) := by
      simp; omega
    rw [insert_Icc_succ, Finset.sum_insert hnm2, Finset.sum_insert hnm1, mul_add, mul_add, ih]
    have h1 : (Complex.exp (Complex.I * t / 2) - Complex.exp (-Complex.I * t / 2)) *
        Complex.exp (Complex.I * t * (((M : ℤ) + 1 : ℤ) : ℂ)) =
        Complex.exp (Complex.I * (((M + 1 : ℕ) : ℂ) + 1 / 2) * t) -
          Complex.exp (Complex.I * ((M : ℂ) + 1 / 2) * t) := by
      rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> · push_cast; ring
    have h2 : (Complex.exp (Complex.I * t / 2) - Complex.exp (-Complex.I * t / 2)) *
        Complex.exp (Complex.I * t * ((-((M : ℤ) + 1) : ℤ) : ℂ)) =
        Complex.exp (-Complex.I * ((M : ℂ) + 1 / 2) * t) -
          Complex.exp (-Complex.I * (((M + 1 : ℕ) : ℂ) + 1 / 2) * t) := by
      rw [sub_mul, ← Complex.exp_add, ← Complex.exp_add]
      congr 2 <;> · push_cast; ring
    rw [h1, h2]
    ring

private lemma ofReal_sin_eq_exp_sub (u : ℝ) :
    (Real.sin u : ℂ) =
      (Complex.exp (Complex.I * u) - Complex.exp (-(Complex.I * u))) / (2 * Complex.I) := by
  rw [Complex.ofReal_sin, Complex.sin,
    show -((u : ℂ)) * Complex.I = -(Complex.I * u) by ring,
    show ((u : ℂ)) * Complex.I = Complex.I * u by ring]
  field_simp [Complex.I_ne_zero]
  linear_combination -(Complex.exp (Complex.I * u) - Complex.exp (-(Complex.I * u))) *
    Complex.I_sq

private lemma exp_sub_neg_eq_two_mul_I_mul_sin (t : ℝ) :
    Complex.exp (Complex.I * t / 2) - Complex.exp (-Complex.I * t / 2) =
      2 * Complex.I * (Real.sin (t / 2) : ℂ) := by
  rw [ofReal_sin_eq_exp_sub (t / 2)]
  push_cast
  field_simp [Complex.I_ne_zero]

private lemma hasDerivAt_cexp_const_mul (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * s)) (c * Complex.exp (c * t)) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
  exact ((Complex.hasDerivAt_exp _).comp t hlin).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_two_mul_sin_half (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ 2 * (Real.sin (s / 2) : ℂ)) (Real.cos (t / 2) : ℂ) t := by
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s / 2)) (Real.cos (t / 2) * (1 / 2)) t :=
    ((hasDerivAt_id t).div_const 2).sin
  convert hsin.ofReal_comp.const_mul 2 using 1
  push_cast; ring

private lemma sin_half_pos_of_mem_Ioo {t : ℝ} (ht : t ∈ Set.Ioo 0 (2 * Real.pi)) :
    0 < Real.sin (t / 2) :=
  Real.sin_pos_of_pos_of_lt_pi (by linarith [ht.1]) (by linarith [ht.2])

private lemma uIcc_pi_subset_Ioo {y : ℝ} (hy : y ∈ Set.Ioo 0 (2 * Real.pi)) :
    Set.uIcc Real.pi y ⊆ Set.Ioo 0 (2 * Real.pi) :=
  fun _ ht ↦ ⟨lt_of_lt_of_le (lt_min Real.pi_pos hy.1) ht.1,
    lt_of_le_of_lt ht.2 (max_lt (by linarith [Real.pi_pos]) hy.2)⟩

private lemma norm_intervalIntegral_mul_exp_I_mul_le (a b : ℝ) {ψ ψ' : ℝ → ℂ}
    (hψ : ∀ t ∈ Set.uIcc a b, HasDerivAt ψ (ψ' t) t)
    (hψ' : ContinuousOn ψ' (Set.uIcc a b)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ α : ℝ, α ≠ 0 →
      ‖∫ t in a..b, ψ t * Complex.exp (Complex.I * α * t)‖ ≤ C / |α| := by
  obtain ⟨K, hK⟩ := isCompact_uIcc.exists_bound_of_continuousOn hψ'
  have hK0 : 0 ≤ K := le_trans (norm_nonneg _) (hK a Set.left_mem_uIcc)
  refine ⟨‖ψ b‖ + ‖ψ a‖ + K * |b - a|, by positivity, fun α hα ↦ ?_⟩
  let Φ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * α * t) / (Complex.I * α)
  have hΦ : ∀ t ∈ Set.uIcc a b, HasDerivAt Φ (Complex.exp (Complex.I * α * t)) t := fun t _ ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * α * s))
        (Complex.I * α * Complex.exp (Complex.I * α * t)) t := by
      simpa [mul_assoc] using hasDerivAt_cexp_const_mul (Complex.I * α) t
    have hIα : Complex.I * (α : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hα)
    exact (hexp.div_const (Complex.I * α)).congr_deriv
      (by rw [mul_comm (Complex.I * (α : ℂ)), mul_div_cancel_right₀ _ hIα])
  have hΦ_norm : ∀ t : ℝ, ‖Φ t‖ = 1 / |α| := fun t ↦ by
    have hexp1 : ‖Complex.exp (Complex.I * α * t)‖ = 1 := by
      rw [show Complex.I * (α : ℂ) * (t : ℂ) = ((α * t : ℝ) : ℂ) * Complex.I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp [Φ, hexp1]
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hψ hΦ hψ'.intervalIntegrable
    (Continuous.intervalIntegrable (by fun_prop) a b)]
  have hint_bound : ‖∫ t in a..b, ψ' t * Φ t‖ ≤ (K / |α|) * |b - a| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    rw [norm_mul, hΦ_norm t, ← mul_one_div K |α|]
    exact mul_le_mul_of_nonneg_right (hK t (Set.uIoc_subset_uIcc ht))
      (one_div_nonneg.mpr (abs_nonneg α))
  calc
    ‖ψ b * Φ b - ψ a * Φ a - ∫ t in a..b, ψ' t * Φ t‖
      ≤ ‖ψ b * Φ b - ψ a * Φ a‖ + ‖∫ t in a..b, ψ' t * Φ t‖ := norm_sub_le _ _
    _ ≤ (‖ψ b * Φ b‖ + ‖ψ a * Φ a‖) + ‖∫ t in a..b, ψ' t * Φ t‖ := by
        gcongr; exact norm_sub_le _ _
    _ ≤ (‖ψ b‖ * (1 / |α|) + ‖ψ a‖ * (1 / |α|)) + (K / |α|) * |b - a| := by
        rw [norm_mul, norm_mul, hΦ_norm b, hΦ_norm a]; gcongr
    _ = (‖ψ b‖ + ‖ψ a‖ + K * |b - a|) / |α| := by ring

private lemma tendsto_intervalIntegral_mul_exp_diff (a b : ℝ) {ψ ψ' : ℝ → ℂ}
    (hψ : ∀ t ∈ Set.uIcc a b, HasDerivAt ψ (ψ' t) t)
    (hψ' : ContinuousOn ψ' (Set.uIcc a b)) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∫ t in a..b,
        ψ t * (Complex.exp (Complex.I * ((M : ℂ) + 1 / 2) * t) -
          Complex.exp (-Complex.I * ((M : ℂ) + 1 / 2) * t)))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hC0, hC⟩ := norm_intervalIntegral_mul_exp_I_mul_le a b hψ hψ'
  have hbound : Filter.Tendsto (fun M : ℕ ↦ C / ((M : ℝ) + 1 / 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht1 : Filter.Tendsto
      (fun M : ℕ ↦ ∫ t in a..b, ψ t * Complex.exp (Complex.I * ((M : ℂ) + 1 / 2) * t))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hbound
    have hpos : (0 : ℝ) < (M : ℝ) + 1 / 2 := by positivity
    have h1 := hC ((M : ℝ) + 1 / 2) hpos.ne'
    rw [abs_of_pos hpos] at h1
    simpa [Complex.ofReal_add] using h1
  have ht2 : Filter.Tendsto
      (fun M : ℕ ↦ ∫ t in a..b, ψ t * Complex.exp (-Complex.I * ((M : ℂ) + 1 / 2) * t))
      Filter.atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun M ↦ ?_) hbound
    have hpos : (0 : ℝ) < (M : ℝ) + 1 / 2 := by positivity
    have hneg : -((M : ℝ) + 1 / 2) ≠ 0 := by linarith
    have h2 := hC (-((M : ℝ) + 1 / 2)) hneg
    rw [abs_neg, abs_of_pos hpos] at h2
    have heq : (fun t : ℝ ↦ ψ t * Complex.exp (-Complex.I * ((M : ℂ) + 1 / 2) * t)) =
        (fun t : ℝ ↦ ψ t * Complex.exp (Complex.I * (((-((M : ℝ) + 1 / 2) : ℝ) : ℂ)) * t)) := by
      ext t; congr 2; push_cast; ring
    rw [heq]
    exact h2
  have hψ_cont : ContinuousOn ψ (Set.uIcc a b) :=
    fun t ht ↦ (hψ t ht).continuousAt.continuousWithinAt
  have hsub := ht1.sub ht2
  rw [sub_zero] at hsub
  refine hsub.congr fun M ↦ ?_
  have hi1 : IntervalIntegrable
      (fun t ↦ ψ t * Complex.exp (Complex.I * ((M : ℂ) + 1 / 2) * t)) volume a b :=
    (hψ_cont.mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable
  have hi2 : IntervalIntegrable
      (fun t ↦ ψ t * Complex.exp (-Complex.I * ((M : ℂ) + 1 / 2) * t)) volume a b :=
    (hψ_cont.mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable
  rw [← intervalIntegral.integral_sub hi1 hi2]
  exact intervalIntegral.integral_congr fun t _ ↦ by ring

/-! ### 2. Cotangent Partial-Fraction Bridge at `x = 0` and `x = π` -/

private lemma neg_ofReal_mem_integerComplement {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (-(θ : ℂ)) ∈ integerComplement := by
  rintro ⟨n, hEq⟩
  have hre : (n : ℝ) = -θ := by simpa using congrArg Complex.re hEq
  have hn1 : (-1 : ℤ) < n := by exact_mod_cast (by linarith : (-1 : ℝ) < (n : ℝ))
  have hn0 : n < 0 := by exact_mod_cast (by linarith : (n : ℝ) < 0)
  omega

private lemma sum_Icc_one_div_add (M : ℕ) (z : ℂ) :
    ∑ m ∈ Finset.Icc (-(M : ℤ)) M, 1 / ((m : ℂ) + z) =
      1 / z - ∑ j ∈ Finset.range M, (1 / (-z - ((j : ℂ) + 1)) + 1 / (-z + ((j : ℂ) + 1))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have hnm1 : -((M : ℤ) + 1) ∉ Finset.Icc (-(M : ℤ)) M := by simp
    have hnm2 : (M : ℤ) + 1 ∉ insert (-((M : ℤ) + 1)) (Finset.Icc (-(M : ℤ)) M) := by
      simp; omega
    rw [insert_Icc_succ, Finset.sum_insert hnm2, Finset.sum_insert hnm1, ih, Finset.sum_range_succ]
    have h1 : -z - ((M : ℂ) + 1) = -((((M : ℤ) + 1 : ℤ) : ℂ) + z) := by push_cast; ring
    have h2 : -z + ((M : ℂ) + 1) = -(((-((M : ℤ) + 1) : ℤ) : ℂ) + z) := by push_cast; ring
    rw [h1, h2, div_neg, div_neg]
    ring

private lemma tendsto_sum_Icc_one_div_add {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, 1 / ((m : ℂ) + θ))
      Filter.atTop
      (nhds ((Real.pi : ℂ) * Complex.cot (Real.pi * θ))) := by
  have hz : (-(θ : ℂ)) ∈ integerComplement := neg_ofReal_mem_integerComplement hθ0 hθ1
  have hsum := (summable_cotTerm hz).hasSum.tendsto_sum_nat
  rw [← cot_series_rep' hz] at hsum
  have htend := (tendsto_const_nhds (x := (1 : ℂ) / θ)).sub hsum
  have hlim : (1 : ℂ) / θ - ((Real.pi : ℂ) * Complex.cot (Real.pi * (-θ)) - 1 / (-θ)) =
      (Real.pi : ℂ) * Complex.cot (Real.pi * θ) := by
    rw [show (Real.pi : ℂ) * -(θ : ℂ) = -(Real.pi * θ) by ring,
      Complex.cot_eq_cos_div_sin, Complex.cos_neg, Complex.sin_neg, div_neg,
      ← Complex.cot_eq_cos_div_sin]
    ring
  rw [hlim] at htend
  exact htend.congr fun M ↦ (sum_Icc_one_div_add M θ).symm

private lemma sum_Icc_two_mul_neg_one_pow (N : ℕ) (θ : ℂ) :
    ∑ m ∈ Finset.Icc (-((2 * N : ℕ) : ℤ)) (2 * N : ℕ), (-1 : ℂ) ^ m / ((m : ℂ) + θ) =
      ∑ k ∈ Finset.Icc (-(N : ℤ)) N, 1 / ((k : ℂ) + θ / 2) -
        ∑ m ∈ Finset.Icc (-((2 * N : ℕ) : ℤ)) (2 * N : ℕ), 1 / ((m : ℂ) + θ) := by
  induction N with
  | zero =>
    simp only [mul_zero, CharP.cast_eq_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton,
      Int.cast_zero, zpow_zero, zero_add]
    ring
  | succ N ih =>
    have hnm1 : -((N : ℤ) + 1) ∉ Finset.Icc (-(N : ℤ)) N := by simp
    have hnm2 : (N : ℤ) + 1 ∉ insert (-((N : ℤ) + 1)) (Finset.Icc (-(N : ℤ)) N) := by
      simp; omega
    let S0 := Finset.Icc (-((2 * N : ℕ) : ℤ)) (2 * N : ℕ)
    let a1 : ℤ := -((2 * N : ℤ) + 1)
    let a2 : ℤ := (2 * N : ℤ) + 1
    let a3 : ℤ := -((2 * N : ℤ) + 2)
    let a4 : ℤ := (2 * N : ℤ) + 2
    have ha1 : a1 ∉ S0 := by simp [S0, a1]
    have ha2 : a2 ∉ insert a1 S0 := by simp [S0, a1, a2]; omega
    have ha3 : a3 ∉ insert a2 (insert a1 S0) := by simp [S0, a1, a2, a3]; omega
    have ha4 : a4 ∉ insert a3 (insert a2 (insert a1 S0)) := by
      simp [S0, a1, a2, a3, a4]; omega
    have hIcc2N : Finset.Icc (-((2 * (N + 1) : ℕ) : ℤ)) (2 * (N + 1) : ℕ) =
        insert a4 (insert a3 (insert a2 (insert a1 S0))) := by
      ext m
      simp only [S0, a1, a2, a3, a4, Finset.mem_Icc, Finset.mem_insert, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      omega
    rw [hIcc2N, Finset.sum_insert ha4, Finset.sum_insert ha3, Finset.sum_insert ha2,
      Finset.sum_insert ha1, Finset.sum_insert ha4, Finset.sum_insert ha3, Finset.sum_insert ha2,
      Finset.sum_insert ha1, insert_Icc_succ, Finset.sum_insert hnm2, Finset.sum_insert hnm1, ih]
    have hp1 : (-1 : ℂ) ^ a1 = -1 := by
      rw [show a1 = -(2 * (N : ℤ) + 1) by rfl, zpow_neg, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    have hp2 : (-1 : ℂ) ^ a2 = -1 := by
      rw [show a2 = 2 * (N : ℤ) + 1 by rfl, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    have hp3 : (-1 : ℂ) ^ a3 = 1 := by
      rw [show a3 = -(2 * ((N : ℤ) + 1)) by dsimp [a3]; ring, zpow_neg, zpow_mul]
      norm_num
    have hp4 : (-1 : ℂ) ^ a4 = 1 := by
      rw [show a4 = 2 * ((N : ℤ) + 1) by dsimp [a4]; ring, zpow_mul]
      norm_num
    have hdiv1 : (1 : ℂ) / ((((N : ℤ) + 1 : ℤ) : ℂ) + θ / 2) = 2 / ((a4 : ℂ) + θ) := by
      dsimp [a4]; push_cast; field_simp
    have hdiv2 : (1 : ℂ) / (((-((N : ℤ) + 1) : ℤ) : ℂ) + θ / 2) = 2 / ((a3 : ℂ) + θ) := by
      dsimp [a3]; push_cast; field_simp
    rw [hp1, hp2, hp3, hp4, hdiv1, hdiv2]
    ring

private lemma pi_mul_cot_half_sub_pi_mul_cot {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    (Real.pi : ℂ) * Complex.cot (Real.pi * (θ / 2)) - (Real.pi : ℂ) * Complex.cot (Real.pi * θ) =
      (Real.pi : ℂ) / Complex.sin (Real.pi * θ) := by
  set α : ℂ := (Real.pi : ℂ) * (θ / 2)
  have h2α : (Real.pi : ℂ) * θ = 2 * α := by dsimp [α]; ring
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsin_half_pos : 0 < Real.sin (Real.pi * (θ / 2)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hs2 : Complex.sin (2 * α) ≠ 0 := by
    rw [← h2α, ← Complex.ofReal_mul, ← Complex.ofReal_sin]
    exact Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hs1 : Complex.sin α ≠ 0 := by
    have hα : Complex.sin α = (Real.sin (Real.pi * (θ / 2)) : ℂ) := by
      dsimp [α]; push_cast; rfl
    rw [hα]
    exact Complex.ofReal_ne_zero.mpr hsin_half_pos.ne'
  rw [h2α, Complex.cot_eq_cos_div_sin, Complex.cot_eq_cos_div_sin,
    Complex.sin_two_mul, Complex.cos_two_mul]
  field_simp
  ring

private lemma tendsto_one_div_add_ofReal_zero (a b : ℝ) (ha : 0 < a) :
    Filter.Tendsto (fun N : ℕ ↦ (1 : ℂ) / ((a * (N : ℝ) + b : ℝ) : ℂ))
      Filter.atTop (nhds 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp only [one_div, norm_inv, Complex.norm_real, Real.norm_eq_abs]
  exact tendsto_inv_atTop_zero.comp (tendsto_abs_atTop_atTop.comp
    ((tendsto_natCast_atTop_atTop.const_mul_atTop ha).atTop_add tendsto_const_nhds))

private lemma tendsto_sum_Icc_neg_one_pow_div_add {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (-1 : ℂ) ^ m / ((m : ℂ) + θ))
      Filter.atTop
      (nhds ((Real.pi : ℂ) / Complex.sin (Real.pi * θ))) := by
  let f : ℕ → ℂ := fun M ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (-1 : ℂ) ^ m / ((m : ℂ) + θ)
  let L : ℂ := (Real.pi : ℂ) / Complex.sin (Real.pi * θ)
  have h1 := tendsto_sum_Icc_one_div_add (by linarith : 0 < θ / 2) (by linarith : θ / 2 < 1)
  have h2N : Filter.Tendsto (fun N : ℕ ↦ 2 * N) Filter.atTop Filter.atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by omega⟩
  have h2 := (tendsto_sum_Icc_one_div_add hθ0 hθ1).comp h2N
  have heven : Filter.Tendsto (fun N : ℕ ↦ f (2 * N)) Filter.atTop (nhds L) := by
    have hsub := h1.sub h2
    simp only [Complex.ofReal_div, Complex.ofReal_ofNat] at hsub
    rw [pi_mul_cot_half_sub_pi_mul_cot hθ0 hθ1] at hsub
    exact hsub.congr fun N ↦ (sum_Icc_two_mul_neg_one_pow N θ).symm
  have hodd : Filter.Tendsto (fun N : ℕ ↦ f (2 * N + 1)) Filter.atTop (nhds L) := by
    have hinv1 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℂ) / (((2 * N + 1 : ℕ) : ℂ) + θ))
        Filter.atTop (nhds 0) := by
      refine (tendsto_one_div_add_ofReal_zero 2 (1 + θ) two_pos).congr fun N ↦ ?_
      congr 1; push_cast; ring
    have hinv2 : Filter.Tendsto (fun N : ℕ ↦ (1 : ℂ) / ((-((2 * N + 1 : ℕ) : ℤ) : ℂ) + θ))
        Filter.atTop (nhds 0) := by
      have hneg := (tendsto_one_div_add_ofReal_zero 2 (1 - θ) two_pos).neg
      rw [neg_zero] at hneg
      refine hneg.congr fun N ↦ ?_
      rw [← div_neg]
      congr 1; push_cast; ring
    have hcomb := (heven.sub hinv1).sub hinv2
    rw [sub_zero, sub_zero] at hcomb
    refine hcomb.congr fun N ↦ ?_
    have hnm1 : -(2 * (N : ℤ) + 1) ∉ Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)) := by
      simp
    have hnm2 : (2 * (N : ℤ) + 1) ∉
        insert (-(2 * (N : ℤ) + 1)) (Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ))) := by
      simp; omega
    have hIcc : Finset.Icc (-(2 * (N : ℤ) + 1)) (2 * (N : ℤ) + 1) =
        insert (2 * (N : ℤ) + 1)
          (insert (-(2 * (N : ℤ) + 1)) (Finset.Icc (-(2 * (N : ℤ))) (2 * (N : ℤ)))) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    dsimp [f]
    push_cast
    rw [hIcc, Finset.sum_insert hnm2, Finset.sum_insert hnm1]
    have hp1 : (-1 : ℂ) ^ (-(2 * (N : ℤ) + 1)) = -1 := by
      rw [zpow_neg, zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    have hp2 : (-1 : ℂ) ^ (2 * (N : ℤ) + 1) = -1 := by
      rw [zpow_add₀ (by norm_num), zpow_mul]
      norm_num
    rw [hp1, hp2]
    push_cast
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N1, hN1⟩ := Metric.tendsto_atTop.mp heven ε hε
  obtain ⟨N2, hN2⟩ := Metric.tendsto_atTop.mp hodd ε hε
  refine ⟨2 * max N1 N2, fun M hM ↦ ?_⟩
  rcases Nat.even_or_odd' M with ⟨k, rfl | rfl⟩
  · exact hN1 k (le_trans (le_max_left N1 N2) (by omega))
  · exact hN2 k (le_trans (le_max_right N1 N2) (by omega))

/-! ### 3. Linear Twisted Lattice Sum and Midpoint Evaluation -/

private lemma add_real_ne_zero_of_mem_Ioo {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (m : ℤ) :
    ((m : ℂ) + θ) ≠ 0 := by
  intro h0
  have hre : (m : ℝ) + θ = 0 := by simpa using congrArg Complex.re h0
  have hm1 : (-1 : ℤ) < m := by exact_mod_cast (by linarith : (-1 : ℝ) < (m : ℝ))
  have hm0 : (0 : ℝ) ≤ m := Int.cast_nonneg (by omega)
  linarith

private lemma tendsto_sum_exp_mul_div_add_of_mem_Ioo {θ y : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hy : y ∈ Set.Ioo 0 (2 * Real.pi)) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        Complex.exp (Complex.I * y * ((m : ℂ) + θ)) / ((m : ℂ) + θ))
      Filter.atTop
      (nhds ((Real.pi / Real.sin (Real.pi * θ)) * Complex.exp (Complex.I * Real.pi * θ))) := by
  let S : ℕ → ℝ → ℂ := fun M t ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
    Complex.exp (Complex.I * t * ((m : ℂ) + θ)) / ((m : ℂ) + θ)
  let ψ : ℝ → ℂ := fun t ↦ Complex.exp (Complex.I * θ * t) / (2 * (Real.sin (t / 2) : ℂ))
  let ψ' : ℝ → ℂ := fun t ↦
    (Complex.I * θ * Complex.exp (Complex.I * θ * t) * (2 * (Real.sin (t / 2) : ℂ)) -
      Complex.exp (Complex.I * θ * t) * (Real.cos (t / 2) : ℂ)) /
      (2 * (Real.sin (t / 2) : ℂ)) ^ 2
  have huIcc : Set.uIcc Real.pi y ⊆ Set.Ioo 0 (2 * Real.pi) := uIcc_pi_subset_Ioo hy
  have hψ_deriv : ∀ t ∈ Set.uIcc Real.pi y, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hsin_ne : (2 * (Real.sin (t / 2) : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr (sin_half_pos_of_mem_Ioo (huIcc ht)).ne')
    have hnum : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * θ * s))
        (Complex.exp (Complex.I * θ * t) * (Complex.I * θ)) t :=
      (hasDerivAt_cexp_const_mul (Complex.I * θ) t).congr_deriv (mul_comm _ _)
    convert hnum.div (hasDerivAt_two_mul_sin_half t) hsin_ne using 1
    dsimp [ψ']; ring
  have hψ'_cont : ContinuousOn ψ' (Set.uIcc Real.pi y) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ pow_ne_zero 2
      (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr (sin_half_pos_of_mem_Ioo (huIcc ht)).ne'))
  have hS_deriv : ∀ M : ℕ, ∀ t ∈ Set.uIcc Real.pi y,
      HasDerivAt (S M) (ψ t * (Complex.exp (Complex.I * ((M : ℂ) + 1 / 2) * t) -
        Complex.exp (-Complex.I * ((M : ℂ) + 1 / 2) * t))) t := by
    intro M t ht
    have hterm : ∀ m ∈ Finset.Icc (-(M : ℤ)) M,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * s * ((m : ℂ) + θ)) / ((m : ℂ) + θ))
          (Complex.I * Complex.exp (Complex.I * t * ((m : ℂ) + θ))) t := by
      intro m _
      have hmθ := add_real_ne_zero_of_mem_Ioo hθ0 hθ1 m
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * s * ((m : ℂ) + θ)))
          (Complex.I * ((m : ℂ) + θ) * Complex.exp (Complex.I * t * ((m : ℂ) + θ))) t := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          hasDerivAt_cexp_const_mul (Complex.I * ((m : ℂ) + θ)) t
      exact (hexp.div_const ((m : ℂ) + θ)).congr_deriv
        (by rw [mul_assoc, mul_comm ((m : ℂ) + θ), ← mul_assoc, mul_div_cancel_right₀ _ hmθ])
    convert HasDerivAt.fun_sum hterm using 1
    rw [← Finset.mul_sum]
    have hexp_split : (∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        Complex.exp (Complex.I * t * ((m : ℂ) + θ))) =
        Complex.exp (Complex.I * θ * t) *
          ∑ m ∈ Finset.Icc (-(M : ℤ)) M, Complex.exp (Complex.I * t * m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [← Complex.exp_add]; congr 1; ring
    have hsin_ne : (Real.sin (t / 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sin_half_pos_of_mem_Ioo (huIcc ht)).ne'
    rw [hexp_split, ← exp_sub_neg_mul_sum_exp M t, exp_sub_neg_eq_two_mul_I_mul_sin t]
    dsimp [ψ]
    field_simp [hsin_ne]
  have hdiff_tendsto : Filter.Tendsto (fun M : ℕ ↦ S M y - S M Real.pi) Filter.atTop (nhds 0) := by
    refine (tendsto_intervalIntegral_mul_exp_diff Real.pi y hψ_deriv hψ'_cont).congr fun M ↦ ?_
    have hψ_cont : ContinuousOn ψ (Set.uIcc Real.pi y) :=
      fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (hS_deriv M)
      ((hψ_cont.mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable)
  have hpi_tendsto : Filter.Tendsto (fun M : ℕ ↦ S M Real.pi) Filter.atTop
      (nhds ((Real.pi / Real.sin (Real.pi * θ)) * Complex.exp (Complex.I * Real.pi * θ))) := by
    have hbase := (tendsto_sum_Icc_neg_one_pow_div_add hθ0 hθ1).const_mul
      (Complex.exp (Complex.I * Real.pi * θ))
    have hlim : Complex.exp (Complex.I * Real.pi * θ) *
        ((Real.pi : ℂ) / Complex.sin (Real.pi * θ)) =
        (Real.pi / Real.sin (Real.pi * θ)) * Complex.exp (Complex.I * Real.pi * θ) := by
      rw [← Complex.ofReal_mul, ← Complex.ofReal_sin, ← Complex.ofReal_div]; ring
    rw [hlim] at hbase
    refine hbase.congr fun M ↦ ?_
    change Complex.exp (Complex.I * Real.pi * θ) *
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M, (-1 : ℂ) ^ m / ((m : ℂ) + θ) =
      ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        Complex.exp (Complex.I * Real.pi * ((m : ℂ) + θ)) / ((m : ℂ) + θ)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hm_pow : Complex.exp (Complex.I * Real.pi * (m : ℂ)) = (-1 : ℂ) ^ m := by
      rw [show Complex.I * Real.pi * (m : ℂ) = (m : ℂ) * (Real.pi * Complex.I) by ring,
        exp_intCast_mul, Complex.exp_pi_mul_I]
    rw [← hm_pow, mul_div_assoc', ← Complex.exp_add]
    congr 2
    ring
  have hadd := hdiff_tendsto.add hpi_tendsto
  rw [zero_add] at hadd
  exact hadd.congr fun M ↦ sub_add_cancel (S M y) (S M Real.pi)

/-- **Linear twisted lattice sum**: for `0 < θ < 1` and `x ∉ 2πℤ`, the symmetric partial sums
`∑_{m=-M}^M exp(i x (m + θ)) / (m + θ)` converge to
`(π / sin(πθ)) * exp(2π i θ (⌊x / (2π)⌋ + 1/2))`. -/
theorem tendsto_sum_exp_mul_div_add {θ x : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hx : ∀ k : ℤ, x ≠ 2 * Real.pi * k) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        Complex.exp (Complex.I * x * ((m : ℂ) + θ)) / ((m : ℂ) + θ))
      Filter.atTop
      (nhds ((Real.pi / Real.sin (Real.pi * θ)) *
        Complex.exp (2 * Real.pi * Complex.I * θ * ((⌊x / (2 * Real.pi)⌋ : ℂ) + 1 / 2)))) := by
  set k : ℤ := ⌊x / (2 * Real.pi)⌋
  have hbase := (tendsto_sum_exp_mul_div_add_of_mem_Ioo hθ0 hθ1
    (sub_two_pi_mul_floor_mem_Ioo hx)).const_mul
    (Complex.exp (2 * Real.pi * Complex.I * θ * (k : ℂ)))
  have hlim : Complex.exp (2 * Real.pi * Complex.I * θ * (k : ℂ)) *
      ((Real.pi / Real.sin (Real.pi * θ)) * Complex.exp (Complex.I * Real.pi * θ)) =
      (Real.pi / Real.sin (Real.pi * θ)) *
        Complex.exp (2 * Real.pi * Complex.I * θ * ((k : ℂ) + 1 / 2)) := by
    rw [mul_left_comm, ← Complex.exp_add]
    congr 2; ring
  rw [hlim] at hbase
  refine hbase.congr fun M ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  push_cast
  rw [mul_div_assoc', ← exp_I_mul_sub_two_pi_mul_int x θ k m]

/-- **Midpoint evaluation at integer multiples**: for `0 < θ < 1` and `k ∈ ℤ`, at `x = 2π k` the
symmetric partial sums `∑_{m=-M}^M exp(2π i k (m + θ)) / (m + θ)` converge to
`(π / sin(πθ)) * cos(πθ) * exp(2π i θ k)`. -/
theorem tendsto_sum_exp_mul_div_add_at_int_mul {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (k : ℤ) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        Complex.exp (Complex.I * (2 * Real.pi * k) * ((m : ℂ) + θ)) / ((m : ℂ) + θ))
      Filter.atTop
      (nhds ((Real.pi / Real.sin (Real.pi * θ)) * Real.cos (Real.pi * θ) *
        Complex.exp (2 * Real.pi * Complex.I * θ * k))) := by
  have hbase := (tendsto_sum_Icc_one_div_add hθ0 hθ1).const_mul
    (Complex.exp (2 * Real.pi * Complex.I * θ * k))
  have hlim : Complex.exp (2 * Real.pi * Complex.I * θ * k) *
      ((Real.pi : ℂ) * Complex.cot (Real.pi * θ)) =
      (Real.pi / Real.sin (Real.pi * θ)) * Real.cos (Real.pi * θ) *
        Complex.exp (2 * Real.pi * Complex.I * θ * k) := by
    rw [Complex.cot_eq_cos_div_sin, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
    ring
  rw [hlim] at hbase
  refine hbase.congr fun M ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hexp : Complex.exp (Complex.I * (2 * Real.pi * k) * ((m : ℂ) + θ)) =
      Complex.exp (2 * Real.pi * Complex.I * θ * k) := by
    simpa [sub_self] using exp_I_mul_sub_two_pi_mul_int (2 * Real.pi * k) θ k m
  rw [hexp, mul_one_div]

/-! ### 4. Quadratic Twisted Lattice Sum -/

/-- The quadratic twisted lattice series `∑_{m ∈ ℤ} exp(i x (m + θ)) / (m + θ)^2` is
summable for all `0 < θ < 1` and `x ∈ ℝ`. -/
theorem summable_exp_mul_div_add_sq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : ℝ) :
    Summable (fun m : ℤ ↦ Complex.exp (Complex.I * x * ((m : ℂ) + θ)) / ((m : ℂ) + θ) ^ 2) := by
  have hint : Summable (fun m : ℤ ↦ (1 : ℝ) / (m : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two
  have hshift : Summable (fun m : ℤ ↦ (1 : ℝ) / ((m : ℝ) + 1) ^ 2) := by
    convert (Equiv.addRight (1 : ℤ)).summable_iff.mpr hint using 2
    simp
  have h0 : Summable (fun m : ℤ ↦ if m = 0 then 1 / θ ^ 2 else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ite_eq_right (by simpa using hm)
  have hm1 : Summable (fun m : ℤ ↦ if m = -1 then 1 / (1 - θ) ^ 2 else (0 : ℝ)) :=
    summable_of_ne_finset_zero (s := {-1}) fun m hm ↦ ite_eq_right (by simpa using hm)
  have hdom : Summable (fun m : ℤ ↦
      (if m = 0 then 1 / θ ^ 2 else 0) + (if m = -1 then 1 / (1 - θ) ^ 2 else 0) +
        (1 / (m : ℝ) ^ 2 + 1 / ((m : ℝ) + 1) ^ 2)) :=
    (h0.add hm1).add (hint.add hshift)
  refine Summable.of_norm_bounded hdom fun m ↦ ?_
  have hexp : ‖Complex.exp (Complex.I * x * ((m : ℂ) + θ))‖ = 1 := by
    rw [show Complex.I * (x : ℂ) * ((m : ℂ) + θ) =
      ((x * ((m : ℝ) + θ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hden : ‖((m : ℂ) + θ) ^ 2‖ = ((m : ℝ) + θ) ^ 2 := by
    rw [norm_pow, ← Complex.ofReal_intCast, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, sq_abs]
  rw [norm_div, hexp, hden]
  rcases m with ((_ | k) | (_ | k))
  · simp only [Int.ofNat_eq_natCast, CharP.cast_eq_zero, Int.cast_zero, zero_add, ↓reduceIte]
    have hnonneg : (0 : ℝ) ≤ (if (0 : ℤ) = -1 then 1 / (1 - θ) ^ 2 else 0) +
        (1 / (0 : ℝ) ^ 2 + 1 / ((0 : ℝ) + 1) ^ 2) := by positivity
    linarith
  · rw [Int.ofNat_eq_natCast]
    push_cast
    have h1 : (1 : ℝ) / ((k : ℝ) + 1 + θ) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have hnonneg : (0 : ℝ) ≤ (if (k : ℤ) + 1 = 0 then 1 / θ ^ 2 else 0) +
        (if (k : ℤ) + 1 = -1 then 1 / (1 - θ) ^ 2 else 0) +
        1 / ((k : ℝ) + 1 + 1) ^ 2 := by positivity
    linarith
  · rw [Int.negSucc_eq]
    simp only [CharP.cast_eq_zero, zero_add, Int.cast_neg, Int.cast_one, ↓reduceIte]
    have hsq : (-1 + θ) ^ 2 = (1 - θ) ^ 2 := by ring
    rw [hsq]
    have hnonneg : (0 : ℝ) ≤ (if (-1 : ℤ) = 0 then 1 / θ ^ 2 else 0) +
        (1 / (-1 : ℝ) ^ 2 + 1 / ((-1 : ℝ) + 1) ^ 2) := by positivity
    linarith
  · rw [Int.negSucc_eq]
    push_cast
    have hsq1 : (-((k : ℝ) + 1 + 1) + θ) ^ 2 = ((k : ℝ) + 2 - θ) ^ 2 := by ring
    have hsq2 : (-((k : ℝ) + 1 + 1) + 1) ^ 2 = ((k : ℝ) + 1) ^ 2 := by ring
    rw [hsq1, hsq2]
    have h2 : (1 : ℝ) / ((k : ℝ) + 2 - θ) ^ 2 ≤ 1 / ((k : ℝ) + 1) ^ 2 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    have hnonneg : (0 : ℝ) ≤ (if -((k : ℤ) + 1 + 1) = 0 then 1 / θ ^ 2 else 0) +
        (if -((k : ℤ) + 1 + 1) = -1 then 1 / (1 - θ) ^ 2 else 0) +
        1 / (-((k : ℝ) + 1 + 1)) ^ 2 := by positivity
    linarith

/-- **Quadratic twisted lattice sum (`HasSum` form)**: for `0 < θ < 1` and all `x ∈ ℝ`,
the series `∑_{m ∈ ℤ} exp(i x (m + θ)) / (m + θ)^2` has sum
`(π / sin(πθ))^2 * exp(2π i θ ⌊x / (2π) + 1/2⌋) + (i π / sin(πθ)) *
(x - 2π ⌊x / (2π) + 1/2⌋) * exp(2π i θ (⌊x / (2π)⌋ + 1/2))`. -/
theorem hasSum_exp_mul_div_add_sq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : ℝ) :
    HasSum
      (fun m : ℤ ↦ Complex.exp (Complex.I * x * ((m : ℂ) + θ)) / ((m : ℂ) + θ) ^ 2)
      ((Real.pi / Real.sin (Real.pi * θ)) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * θ * (⌊x / (2 * Real.pi) + 1 / 2⌋ : ℂ)) +
        (Complex.I * Real.pi / Real.sin (Real.pi * θ)) *
          ((x : ℂ) - 2 * Real.pi * (⌊x / (2 * Real.pi) + 1 / 2⌋ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * θ * ((⌊x / (2 * Real.pi)⌋ : ℂ) + 1 / 2))) := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  have hsin_pos : 0 < Real.sin (Real.pi * θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsin_ne : (Real.sin (Real.pi * θ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr hsin_pos.ne'
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  let A : ℂ := ((Real.pi / Real.sin (Real.pi * θ) : ℝ) : ℂ) ^ 2
  let B : ℂ := Complex.I * (Real.pi : ℂ) / (Real.sin (Real.pi * θ) : ℂ) *
    Complex.exp (Complex.I * Real.pi * θ)
  have hA_val : A = (Real.pi / Real.sin (Real.pi * θ) : ℂ) ^ 2 := by
    dsimp [A]; push_cast; rfl
  let f0 : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * y * θ) * (A + B * y)
  have hperiod_rel : Complex.exp (-2 * Real.pi * Complex.I * θ) * (A + B * (2 * Real.pi)) = A := by
    let e : ℂ := Complex.exp (Complex.I * Real.pi * θ)
    have he_ne : e ≠ 0 := Complex.exp_ne_zero _
    have he_inv : Complex.exp (-Complex.I * Real.pi * θ) = e⁻¹ := by
      rw [← Complex.exp_neg]; congr 1; ring
    have he_neg2 : Complex.exp (-2 * Real.pi * Complex.I * θ) = e⁻¹ ^ 2 := by
      rw [← Complex.exp_neg, ← exp_natCast_mul]; congr 1; push_cast; ring
    have hsin_eq : (Real.sin (Real.pi * θ) : ℂ) = (e - e⁻¹) / (2 * Complex.I) := by
      rw [ofReal_sin_eq_exp_sub (Real.pi * θ), Complex.ofReal_mul, ← mul_assoc,
        show -(Complex.I * (Real.pi : ℂ) * θ) = -Complex.I * Real.pi * θ by ring, ← he_inv]
    have hB2pi : B * (2 * Real.pi) = A * (e ^ 2 - 1) := by
      rw [hA_val]; dsimp [B]; rw [hsin_eq]
      have hee : e - e⁻¹ ≠ 0 := fun h0 ↦ hsin_ne (by rw [hsin_eq, h0, zero_div])
      field_simp [Complex.I_ne_zero, hee, he_ne]
      ring
    rw [he_neg2, hB2pi]
    field_simp [he_ne]
    ring
  have hf0_end : f0 0 = f0 (2 * Real.pi) := by
    simp only [f0, Complex.ofReal_zero, mul_zero, zero_mul, add_zero,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [Complex.exp_zero, one_mul,
      show -Complex.I * (2 * (Real.pi : ℂ)) * θ = -2 * Real.pi * Complex.I * θ by ring,
      hperiod_rel]
  let h : C(AddCircle (2 * Real.pi), ℂ) :=
    ⟨AddCircle.liftIco (2 * Real.pi) 0 f0,
      AddCircle.liftIco_zero_continuous hf0_end (by fun_prop)⟩
  have hcoeff : ∀ m : ℤ, AddCircle.fourierCoeff h m = 1 / ((m : ℂ) + θ) ^ 2 := by
    intro m
    have hmθ := add_real_ne_zero_of_mem_Ioo hθ0 hθ1 m
    let ω : ℂ := -Complex.I * ((m : ℂ) + θ)
    have hω : ω ≠ 0 := mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hmθ
    let G : ℝ → ℂ := fun y ↦ ((A + B * y) / ω - B / ω ^ 2) * Complex.exp (ω * y)
    have hG : ∀ y ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt G ((A + B * y) * Complex.exp (ω * y)) y := by
      intro y _
      have h1 : HasDerivAt (fun s : ℝ ↦ (A + B * (s : ℂ)) / ω - B / ω ^ 2) (B / ω) y := by
        simpa using (((Complex.ofRealCLM.hasDerivAt (x := y)).const_mul B).const_add A
          |>.div_const ω).sub_const (B / ω ^ 2)
      have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (ω * (s : ℂ)))
          (Complex.exp (ω * y) * ω) y :=
        (hasDerivAt_cexp_const_mul ω y).congr_deriv (mul_comm _ _)
      convert h1.mul h2 using 1
      field_simp [hω]
      ring
    have hint_eq : ∫ y in (0 : ℝ)..(2 * Real.pi), (A + B * y) * Complex.exp (ω * y) =
        G (2 * Real.pi) - G 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        (Continuous.intervalIntegrable (by fun_prop) _ _)
    have hfc : AddCircle.fourierCoeff h m =
        (1 / (2 * Real.pi)) • ∫ y in (0 : ℝ)..(2 * Real.pi), (A + B * y) * Complex.exp (ω * y) := by
      have h1 := AddCircle.fourierCoeff_liftIco_eq (T := 2 * Real.pi) (a := 0) f0 m
      rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, zero_add] at h1
      change AddCircle.fourierCoeff h m = _ at h1
      rw [h1]
      congr 1
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      rw [smul_eq_mul, AddCircle.fourier_coe_apply]
      dsimp [f0, ω]
      rw [← mul_assoc, mul_comm _ (A + B * (y : ℂ)), mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; field_simp [hpiC, two_ne_zero]; ring
    have hexp_2pi : Complex.exp (ω * (2 * Real.pi : ℂ)) =
        Complex.exp (-2 * Real.pi * Complex.I * θ) := by
      have hm_one : Complex.exp (((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
        Complex.exp_int_mul_two_pi_mul_I (-m)
      rw [← mul_one (Complex.exp (-2 * Real.pi * Complex.I * θ)), ← hm_one, ← Complex.exp_add]
      congr 1; dsimp [ω]; push_cast; ring
    rw [hfc, hint_eq, real_smul, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    simp only [G, Complex.ofReal_zero, mul_zero, add_zero, Complex.exp_zero, mul_one,
      Complex.ofReal_mul, Complex.ofReal_ofNat]
    rw [hexp_2pi]
    have hG_diff : ((A + B * (2 * (Real.pi : ℂ))) / ω - B / ω ^ 2) *
        Complex.exp (-2 * Real.pi * Complex.I * θ) - (A / ω - B / ω ^ 2) =
        -(B / ω ^ 2) * (Complex.exp (-2 * Real.pi * Complex.I * θ) - 1) := by
      calc
        ((A + B * (2 * (Real.pi : ℂ))) / ω - B / ω ^ 2) *
            Complex.exp (-2 * Real.pi * Complex.I * θ) - (A / ω - B / ω ^ 2)
          = (Complex.exp (-2 * Real.pi * Complex.I * θ) * (A + B * (2 * Real.pi)) - A) / ω -
              (B / ω ^ 2) * (Complex.exp (-2 * Real.pi * Complex.I * θ) - 1) := by ring
        _ = -(B / ω ^ 2) * (Complex.exp (-2 * Real.pi * Complex.I * θ) - 1) := by
            rw [hperiod_rel, sub_self, zero_div, zero_sub]
            ring
    have hω2 : ω ^ 2 = -((m : ℂ) + θ) ^ 2 := by
      dsimp [ω]
      calc
        (-Complex.I * ((m : ℂ) + θ)) ^ 2 = Complex.I ^ 2 * ((m : ℂ) + θ) ^ 2 := by ring
        _ = -((m : ℂ) + θ) ^ 2 := by rw [Complex.I_sq, neg_one_mul]
    have hsin_exp : Complex.exp (Complex.I * Real.pi * θ) *
        (Complex.exp (-2 * Real.pi * Complex.I * θ) - 1) =
        -(2 * Complex.I * (Real.sin (Real.pi * θ) : ℂ)) := by
      rw [ofReal_sin_eq_exp_sub (Real.pi * θ), mul_sub, ← Complex.exp_add, mul_one,
        show Complex.I * Real.pi * θ + -2 * Real.pi * Complex.I * θ =
          -(Complex.I * ((Real.pi * θ : ℝ) : ℂ)) by push_cast; ring,
        show Complex.I * Real.pi * θ = Complex.I * ((Real.pi * θ : ℝ) : ℂ) by push_cast; ring]
      field_simp [Complex.I_ne_zero]
      ring
    rw [hG_diff]
    dsimp [B]
    rw [hω2, div_neg]
    have hmul : 1 / (2 * (Real.pi : ℂ)) * (-( -(Complex.I * (Real.pi : ℂ) /
        (Real.sin (Real.pi * θ) : ℂ) * Complex.exp (Complex.I * Real.pi * θ) /
        ((m : ℂ) + θ) ^ 2)) * (Complex.exp (-2 * Real.pi * Complex.I * θ) - 1)) =
        (Complex.I * (Real.pi : ℂ) *
          (Complex.exp (Complex.I * Real.pi * θ) *
            (Complex.exp (-2 * Real.pi * Complex.I * θ) - 1))) /
          (2 * (Real.pi : ℂ)) / (Real.sin (Real.pi * θ) : ℂ) / ((m : ℂ) + θ) ^ 2 := by
      simp only [div_eq_mul_inv]
      ring
    rw [hmul, hsin_exp]
    field_simp [hpiC, two_ne_zero, hsin_ne, hmθ]
    linear_combination -Complex.I_sq
  have hsumm_coeff : Summable (AddCircle.fourierCoeff h) :=
    ((summable_exp_mul_div_add_sq hθ0 hθ1 0).congr fun m ↦ by simp).congr fun m ↦
      (hcoeff m).symm
  have hpoint := (AddCircle.hasSum_fourier_series_apply_of_summable hsumm_coeff
    (x : AddCircle (2 * Real.pi))).mul_left (Complex.exp (Complex.I * x * θ))
  set n : ℤ := ⌊x / (2 * Real.pi)⌋
  set y : ℝ := x - 2 * Real.pi * n
  have hy : y ∈ Set.Ico 0 (2 * Real.pi) := sub_two_pi_mul_floor_mem_Ico x
  have hcoe_eq : (x : AddCircle (2 * Real.pi)) = (y : AddCircle (2 * Real.pi)) := by
    have hx_eq : x = y + n • (2 * Real.pi) := by dsimp [y]; rw [zsmul_eq_mul]; ring
    rw [hx_eq, QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period,
      smul_zero, add_zero]
  have hh_val : h (x : AddCircle (2 * Real.pi)) = f0 y := by
    dsimp [h]
    rw [hcoe_eq, AddCircle.liftIco_zero_coe_apply hy]
  have hexp_half : Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)) *
      Complex.exp (Complex.I * Real.pi * θ) =
      Complex.exp (2 * Real.pi * Complex.I * θ * ((n : ℂ) + 1 / 2)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hrhs_eq : Complex.exp (Complex.I * x * θ) * h (x : AddCircle (2 * Real.pi)) =
      (Real.pi / Real.sin (Real.pi * θ)) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * θ * (⌊x / (2 * Real.pi) + 1 / 2⌋ : ℂ)) +
        (Complex.I * Real.pi / Real.sin (Real.pi * θ)) *
          ((x : ℂ) - 2 * Real.pi * (⌊x / (2 * Real.pi) + 1 / 2⌋ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * θ * ((n : ℂ) + 1 / 2)) := by
    rw [hh_val]
    dsimp [f0]
    have hexp_n : Complex.exp (Complex.I * x * θ) * Complex.exp (-Complex.I * y * θ) =
        Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; dsimp [y]; push_cast; ring
    rw [← mul_assoc, hexp_n]
    rcases lt_or_ge y Real.pi with hy_lt | hy_ge
    · rw [floor_add_half_eq_of_lt hy_lt, hA_val]
      dsimp [B, y]
      calc
        Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)) *
            ((Real.pi / Real.sin (Real.pi * θ) : ℂ) ^ 2 +
              Complex.I * (Real.pi : ℂ) / (Real.sin (Real.pi * θ) : ℂ) *
                Complex.exp (Complex.I * Real.pi * θ) * ((x - 2 * Real.pi * n : ℝ) : ℂ))
          = (Real.pi / Real.sin (Real.pi * θ) : ℂ) ^ 2 *
              Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)) +
            (Complex.I * Real.pi / Real.sin (Real.pi * θ)) *
              ((x : ℂ) - 2 * Real.pi * (n : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)) *
                Complex.exp (Complex.I * Real.pi * θ)) := by push_cast; ring
        _ = _ := by rw [hexp_half]
    · rw [floor_add_half_eq_of_le hy_ge]
      have hexp_n1 : Complex.exp (2 * Real.pi * Complex.I * θ * ((n + 1 : ℤ) : ℂ)) =
          Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)) *
            Complex.exp (2 * Real.pi * Complex.I * θ) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hA_eq : A * Complex.exp (2 * Real.pi * Complex.I * θ) = A + B * (2 * Real.pi) := by
        have hexp_2pi : Complex.exp (2 * Real.pi * Complex.I * θ) *
            Complex.exp (-2 * Real.pi * Complex.I * θ) = 1 := by
          rw [← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * θ +
            -2 * (Real.pi : ℂ) * Complex.I * θ = 0 by ring, Complex.exp_zero]
        calc
          A * Complex.exp (2 * Real.pi * Complex.I * θ)
            = (Complex.exp (-2 * Real.pi * Complex.I * θ) * (A + B * (2 * Real.pi))) *
                Complex.exp (2 * Real.pi * Complex.I * θ) := by rw [hperiod_rel]
          _ = (A + B * (2 * Real.pi)) * (Complex.exp (2 * Real.pi * Complex.I * θ) *
                Complex.exp (-2 * Real.pi * Complex.I * θ)) := by ring
          _ = A + B * (2 * Real.pi) := by rw [hexp_2pi, mul_one]
      have hstep : Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)) * (A + B * y) =
          A * Complex.exp (2 * Real.pi * Complex.I * θ * ((n + 1 : ℤ) : ℂ)) +
            B * (y - 2 * Real.pi) * Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)) := by
        rw [hexp_n1, show (A : ℂ) + B * (y : ℂ) = (A + B * (2 * Real.pi)) + B * (y - 2 * Real.pi)
          by ring, ← hA_eq]
        ring
      rw [hstep, hA_val]
      dsimp [B, y]
      calc
        (Real.pi / Real.sin (Real.pi * θ) : ℂ) ^ 2 *
            Complex.exp (2 * Real.pi * Complex.I * θ * ((n + 1 : ℤ) : ℂ)) +
          Complex.I * (Real.pi : ℂ) / (Real.sin (Real.pi * θ) : ℂ) *
            Complex.exp (Complex.I * Real.pi * θ) *
            (((x - 2 * Real.pi * n : ℝ) : ℂ) - 2 * Real.pi) *
            Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ))
          = (Real.pi / Real.sin (Real.pi * θ) : ℂ) ^ 2 *
              Complex.exp (2 * Real.pi * Complex.I * θ * ((n + 1 : ℤ) : ℂ)) +
            (Complex.I * Real.pi / Real.sin (Real.pi * θ)) *
              ((x : ℂ) - 2 * Real.pi * ((n + 1 : ℤ) : ℂ)) *
              (Complex.exp (2 * Real.pi * Complex.I * θ * (n : ℂ)) *
                Complex.exp (Complex.I * Real.pi * θ)) := by push_cast; ring
        _ = _ := by rw [hexp_half]
  rw [hrhs_eq] at hpoint
  refine hpoint.congr_fun fun m ↦ ?_
  rw [hcoeff m, smul_eq_mul, AddCircle.fourier_coe_apply, one_div_mul_eq_div, mul_div_assoc',
    ← Complex.exp_add]
  congr 2
  push_cast
  field_simp [hpiC, two_ne_zero]
  ring

/-- **Quadratic twisted lattice sum**: for `0 < θ < 1` and all `x : ℝ`,
`∑' m : ℤ, exp(i x (m + θ)) / (m + θ)^2` equals
`(π / sin(πθ))^2 * exp(2π i θ ⌊x / (2π) + 1/2⌋) + (i π / sin(πθ)) *
(x - 2π ⌊x / (2π) + 1/2⌋) * exp(2π i θ (⌊x / (2π)⌋ + 1/2))`. -/
theorem tsum_exp_mul_div_add_sq {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) (x : ℝ) :
    ∑' m : ℤ, Complex.exp (Complex.I * x * ((m : ℂ) + θ)) / ((m : ℂ) + θ) ^ 2 =
      ((Real.pi / Real.sin (Real.pi * θ)) ^ 2 *
          Complex.exp (2 * Real.pi * Complex.I * θ * ((⌊x / (2 * Real.pi) + 1 / 2⌋ : ℂ))) +
        (Complex.I * Real.pi / Real.sin (Real.pi * θ)) *
          ((x : ℂ) - 2 * Real.pi * (⌊x / (2 * Real.pi) + 1 / 2⌋ : ℂ)) *
          Complex.exp (2 * Real.pi * Complex.I * θ * ((⌊x / (2 * Real.pi)⌋ : ℂ) + 1 / 2))) :=
  (hasSum_exp_mul_div_add_sq hθ0 hθ1 x).tsum_eq

/-! ### 5. Integer-Lattice Sawtooth and Quadratic Sums (`θ → 0` Counterparts) -/

/-- The untwisted quadratic trigonometric series `∑_{m ∈ ℤ \ {0}} exp(i x m) / m^2` is
summable for all `x : ℝ`. -/
theorem summable_inv_sq_mul_exp (x : ℝ) :
    Summable (fun m : {m : ℤ // m ≠ 0} ↦ Complex.exp (Complex.I * x * m) / (m : ℂ) ^ 2) := by
  have hint : Summable (fun m : ℤ ↦ (1 : ℝ) / (m : ℝ) ^ 2) :=
    (Real.summable_one_div_int_pow (p := 2)).mpr one_lt_two
  refine Summable.of_norm_bounded (hint.subtype _) fun m ↦ ?_
  have hexp : ‖Complex.exp (Complex.I * x * (m : ℤ))‖ = 1 := by
    rw [show Complex.I * (x : ℂ) * ((m : ℤ) : ℂ) =
      ((x * ((m : ℤ) : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  rw [norm_div, hexp, norm_pow, ← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs,
    sq_abs]
  rfl

/-- **Untwisted quadratic trigonometric lattice sum**: for all `x : ℝ`,
`∑' m : {m : ℤ // m ≠ 0}, exp(i x m) / m^2` equals the periodic quadratic Bernoulli spline
`π^2 / 3 - π |z| + z^2 / 2` where `z = x - 2π ⌊x / (2π) + 1/2⌋`. -/
theorem tsum_inv_sq_mul_exp (x : ℝ) :
    ∑' m : {m : ℤ // m ≠ 0}, Complex.exp (Complex.I * x * m) / (m : ℂ) ^ 2 =
      ((Real.pi ^ 2 / 3 -
        Real.pi * |x - 2 * Real.pi * ⌊x / (2 * Real.pi) + 1 / 2⌋| +
        (x - 2 * Real.pi * ⌊x / (2 * Real.pi) + 1 / 2⌋) ^ 2 / 2 : ℝ) : ℂ) := by
  set n : ℤ := ⌊x / (2 * Real.pi)⌋
  set y : ℝ := x - 2 * Real.pi * n
  set u : ℝ := y / (2 * Real.pi)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hpiC : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hy : y ∈ Set.Ico 0 (2 * Real.pi) := sub_two_pi_mul_floor_mem_Ico x
  have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hy.1 hpi.le, (div_le_one hpi).mpr hy.2.le⟩
  have hzeta := hasSum_one_div_pow_mul_fourier_mul_bernoulliFun (k := 2) (by norm_num) hu_mem
  let F : ℤ → ℂ := fun m ↦ Complex.exp (Complex.I * x * m) / (m : ℂ) ^ 2
  have hF_eq : ∀ m : ℤ, 1 / (m : ℂ) ^ 2 * AddCircle.fourier m (u : AddCircle (1 : ℝ)) = F m := by
    intro m
    simp only [AddCircle.fourier_coe_apply, Complex.ofReal_one, div_one]
    have hexp_u :
        Complex.exp (2 * Real.pi * Complex.I * m * u) = Complex.exp (Complex.I * y * m) := by
      congr 1; dsimp [u]; push_cast; field_simp [hpiC, two_ne_zero]
    have hexp_xy : Complex.exp (Complex.I * x * m) = Complex.exp (Complex.I * y * m) := by
      simpa [y] using exp_I_mul_sub_two_pi_mul_int x 0 n m
    dsimp [F]
    rw [hexp_u, hexp_xy]
    ring
  have hF_sum := hzeta.congr_fun fun m ↦ (hF_eq m).symm
  have hsupp : Function.support F ⊆ {m : ℤ | m ≠ 0} := fun m hm h0 ↦ by
    subst h0; simp [F] at hm
  have htsum : ∑' m : {m : ℤ // m ≠ 0}, F m =
      -(2 * (Real.pi : ℂ) * Complex.I) ^ 2 / ((Nat.factorial 2 : ℕ) : ℂ) * bernoulliFun 2 u :=
    ((hasSum_subtype_iff_of_support_subset hsupp).mpr hF_sum).tsum_eq
  change ∑' m : {m : ℤ // m ≠ 0}, F m = _
  rw [htsum, bernoulliFun_two]
  have hlim_real : -(2 * (Real.pi : ℂ) * Complex.I) ^ 2 / ((Nat.factorial 2 : ℕ) : ℂ) *
      ((u ^ 2 - u + 6⁻¹ : ℝ) : ℂ) =
      ((2 * Real.pi ^ 2 * (u ^ 2 - u + 6⁻¹) : ℝ) : ℂ) := by
    have h2 : ((Nat.factorial 2 : ℕ) : ℂ) = 2 := by norm_num
    rw [h2]
    push_cast
    calc
      -(2 * (Real.pi : ℂ) * Complex.I) ^ 2 / 2 * ((u : ℂ) ^ 2 - u + (6⁻¹ : ℂ))
        = -(4 * (Real.pi : ℂ) ^ 2 * Complex.I ^ 2) / 2 * ((u : ℂ) ^ 2 - u + (6⁻¹ : ℂ)) := by ring
      _ = 2 * (Real.pi : ℂ) ^ 2 * ((u : ℂ) ^ 2 - u + (6⁻¹ : ℂ)) := by rw [Complex.I_sq]; ring
  rw [hlim_real, Complex.ofReal_inj]
  have hy_quad : 2 * Real.pi ^ 2 * (u ^ 2 - u + 6⁻¹) =
      Real.pi ^ 2 / 3 - Real.pi * y + y ^ 2 / 2 := by
    dsimp [u]; field_simp; ring
  rw [hy_quad]
  rcases lt_or_ge y Real.pi with hy_lt | hy_ge
  · rw [floor_add_half_eq_of_lt hy_lt, abs_of_nonneg hy.1]
  · rw [floor_add_half_eq_of_le hy_ge]
    have hneg : x - 2 * Real.pi * ((n + 1 : ℤ) : ℝ) < 0 := by
      dsimp [y] at hy ⊢; push_cast; linarith [hy.2]
    rw [abs_of_neg hneg]
    dsimp [y]; push_cast; ring

private lemma sum_erase_zero_pi_eq_zero (M : ℕ) :
    ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
      Complex.exp (Complex.I * Real.pi * m) / (m : ℂ) = 0 := by
  let S := (Finset.Icc (-(M : ℤ)) M).erase 0
  have hneg_eq : ∑ m ∈ S, Complex.exp (Complex.I * Real.pi * ((-m : ℤ) : ℂ)) / ((-m : ℤ) : ℂ) =
      ∑ m ∈ S, Complex.exp (Complex.I * Real.pi * m) / (m : ℂ) := by
    refine Finset.sum_equiv (Equiv.neg ℤ) ?_ (fun _ _ ↦ rfl)
    intro m
    simp only [S, Equiv.neg_apply, Finset.mem_erase, Finset.mem_Icc, neg_ne_zero]
    omega
  have hneg_term : ∀ m : ℤ,
      Complex.exp (Complex.I * Real.pi * ((-m : ℤ) : ℂ)) / ((-m : ℤ) : ℂ) =
        -(Complex.exp (Complex.I * Real.pi * m) / (m : ℂ)) := by
    intro m
    have h1 : Complex.exp (Complex.I * Real.pi * ((-m : ℤ) : ℂ)) = (-1 : ℂ) ^ (-m) := by
      rw [show Complex.I * Real.pi * ((-m : ℤ) : ℂ) =
        ((-m : ℤ) : ℂ) * (Real.pi * Complex.I) by ring,
        exp_intCast_mul, Complex.exp_pi_mul_I]
    have h2 : Complex.exp (Complex.I * Real.pi * (m : ℂ)) = (-1 : ℂ) ^ m := by
      rw [show Complex.I * Real.pi * (m : ℂ) = (m : ℂ) * (Real.pi * Complex.I) by ring,
        exp_intCast_mul, Complex.exp_pi_mul_I]
    have hp : (-1 : ℂ) ^ (-m) = (-1 : ℂ) ^ m := by
      rw [zpow_neg, ← inv_zpow, show (-1 : ℂ)⁻¹ = -1 by norm_num]
    rw [h1, h2, hp, Int.cast_neg, div_neg]
  simp_rw [hneg_term, Finset.sum_neg_distrib] at hneg_eq
  have h2 : (2 : ℂ) * ∑ m ∈ S, Complex.exp (Complex.I * Real.pi * m) / (m : ℂ) = 0 := by
    linear_combination -hneg_eq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

private lemma tendsto_sum_inv_mul_exp_of_mem_Ioo {y : ℝ} (hy : y ∈ Set.Ioo 0 (2 * Real.pi)) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
        Complex.exp (Complex.I * y * m) / (m : ℂ))
      Filter.atTop
      (nhds (Complex.I * (Real.pi - y))) := by
  let U : ℕ → ℝ → ℂ := fun M t ↦ ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
    Complex.exp (Complex.I * t * m) / (m : ℂ)
  let ψ : ℝ → ℂ := fun t ↦ 1 / (2 * (Real.sin (t / 2) : ℂ))
  let ψ' : ℝ → ℂ := fun t ↦ -(Real.cos (t / 2) : ℂ) / (2 * (Real.sin (t / 2) : ℂ)) ^ 2
  have huIcc : Set.uIcc Real.pi y ⊆ Set.Ioo 0 (2 * Real.pi) := uIcc_pi_subset_Ioo hy
  have hψ_deriv : ∀ t ∈ Set.uIcc Real.pi y, HasDerivAt ψ (ψ' t) t := by
    intro t ht
    have hsin_ne : (2 * (Real.sin (t / 2) : ℂ)) ≠ 0 :=
      mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr (sin_half_pos_of_mem_Ioo (huIcc ht)).ne')
    convert (hasDerivAt_const t (1 : ℂ)).div (hasDerivAt_two_mul_sin_half t) hsin_ne using 1
    dsimp [ψ']; ring
  have hψ'_cont : ContinuousOn ψ' (Set.uIcc Real.pi y) :=
    ContinuousOn.div (by fun_prop) (by fun_prop) fun t ht ↦ pow_ne_zero 2
      (mul_ne_zero two_ne_zero
        (Complex.ofReal_ne_zero.mpr (sin_half_pos_of_mem_Ioo (huIcc ht)).ne'))
  have hU_deriv : ∀ M : ℕ, ∀ t ∈ Set.uIcc Real.pi y,
      HasDerivAt (U M) (ψ t * (Complex.exp (Complex.I * ((M : ℂ) + 1 / 2) * t) -
        Complex.exp (-Complex.I * ((M : ℂ) + 1 / 2) * t)) - Complex.I) t := by
    intro M t ht
    have hterm : ∀ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
        HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * s * m) / (m : ℂ))
          (Complex.I * Complex.exp (Complex.I * t * m)) t := by
      intro m hm
      have hm0 : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (Finset.mem_erase.mp hm).1
      have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (Complex.I * s * (m : ℂ)))
          (Complex.I * (m : ℂ) * Complex.exp (Complex.I * t * (m : ℂ))) t := by
        simpa [mul_comm, mul_left_comm, mul_assoc] using
          hasDerivAt_cexp_const_mul (Complex.I * (m : ℂ)) t
      exact (hexp.div_const (m : ℂ)).congr_deriv
        (by rw [mul_assoc, mul_comm (m : ℂ), ← mul_assoc, mul_div_cancel_right₀ _ hm0])
    convert HasDerivAt.fun_sum hterm using 1
    rw [← Finset.mul_sum]
    have h0mem : (0 : ℤ) ∈ Finset.Icc (-(M : ℤ)) M := by simp
    have herase : (∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0, Complex.exp (Complex.I * t * m)) =
        (∑ m ∈ Finset.Icc (-(M : ℤ)) M, Complex.exp (Complex.I * t * m)) - 1 := by
      have had := Finset.add_sum_erase (Finset.Icc (-(M : ℤ)) M)
        (fun m ↦ Complex.exp (Complex.I * t * m)) h0mem
      simp only [Int.cast_zero, mul_zero, Complex.exp_zero] at had
      exact eq_sub_of_add_eq' had
    have hsin_ne : (Real.sin (t / 2) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (sin_half_pos_of_mem_Ioo (huIcc ht)).ne'
    rw [herase, ← exp_sub_neg_mul_sum_exp M t, exp_sub_neg_eq_two_mul_I_mul_sin t]
    dsimp [ψ]
    field_simp [hsin_ne]
  have hsub := (tendsto_intervalIntegral_mul_exp_diff Real.pi y hψ_deriv hψ'_cont).sub_const
    (((y - Real.pi : ℝ) : ℂ) * Complex.I)
  have hlim : (0 : ℂ) - ((y - Real.pi : ℝ) : ℂ) * Complex.I = Complex.I * (Real.pi - y) := by
    push_cast; ring
  rw [hlim] at hsub
  refine hsub.congr fun M ↦ ?_
  have hψ_cont : ContinuousOn ψ (Set.uIcc Real.pi y) :=
    fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt
  have hi1 : IntervalIntegrable
      (fun t ↦ ψ t * (Complex.exp (Complex.I * ((M : ℂ) + 1 / 2) * t) -
        Complex.exp (-Complex.I * ((M : ℂ) + 1 / 2) * t)))
      volume Real.pi y :=
    (hψ_cont.mul (Continuous.continuousOn (by fun_prop))).intervalIntegrable
  have hi2 : IntervalIntegrable (fun _ : ℝ ↦ Complex.I) volume Real.pi y :=
    intervalIntegrable_const
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (hU_deriv M) (hi1.sub hi2)
  change _ = U M y - U M Real.pi at hftc
  dsimp [U] at hftc
  rw [sum_erase_zero_pi_eq_zero M, sub_zero, intervalIntegral.integral_sub hi1 hi2,
    intervalIntegral.integral_const, real_smul] at hftc
  exact hftc

/-- **Untwisted linear trigonometric lattice sum**: for `x ∉ 2πℤ`, the symmetric partial sums
`∑_{m ∈ [-M, M] \ {0}} exp(i x m) / m` converge to `i (π - |z|) sign(z)`, where
`z = x - 2π ⌊x / (2π) + 1/2⌋`. -/
theorem tendsto_sum_inv_mul_exp {x : ℝ} (hx : ∀ k : ℤ, x ≠ 2 * Real.pi * k) :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ (Finset.Icc (-(M : ℤ)) M).erase 0,
        Complex.exp (Complex.I * x * m) / (m : ℂ))
      Filter.atTop
      (nhds (Complex.I * ((Real.pi - |x - 2 * Real.pi * ⌊x / (2 * Real.pi) + 1 / 2⌋|) *
        Real.sign (x - 2 * Real.pi * ⌊x / (2 * Real.pi) + 1 / 2⌋)))) := by
  set n : ℤ := ⌊x / (2 * Real.pi)⌋
  set y : ℝ := x - 2 * Real.pi * n
  have hy : y ∈ Set.Ioo 0 (2 * Real.pi) := sub_two_pi_mul_floor_mem_Ioo hx
  have hbase := tendsto_sum_inv_mul_exp_of_mem_Ioo hy
  have hlim : Complex.I * (Real.pi - y) =
      Complex.I * ((Real.pi - |x - 2 * Real.pi * ⌊x / (2 * Real.pi) + 1 / 2⌋|) *
        Real.sign (x - 2 * Real.pi * ⌊x / (2 * Real.pi) + 1 / 2⌋)) := by
    congr 1
    rw [← Complex.ofReal_sub, ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_inj]
    rcases lt_trichotomy y Real.pi with hy_lt | hy_eq | hy_gt
    · rw [floor_add_half_eq_of_lt hy_lt, abs_of_pos hy.1, Real.sign_of_pos hy.1]
      ring
    · rw [floor_add_half_eq_of_le (le_of_eq hy_eq.symm)]
      have hneg : x - 2 * Real.pi * ((n + 1 : ℤ) : ℝ) < 0 := by
        dsimp [y] at hy_eq ⊢; push_cast; linarith [Real.pi_pos]
      rw [abs_of_neg hneg, Real.sign_of_neg hneg]
      dsimp [y] at hy_eq ⊢; push_cast; linarith
    · rw [floor_add_half_eq_of_le hy_gt.le]
      have hneg : x - 2 * Real.pi * ((n + 1 : ℤ) : ℝ) < 0 := by
        dsimp [y] at hy ⊢; push_cast; linarith [hy.2]
      rw [abs_of_neg hneg, Real.sign_of_neg hneg]
      dsimp [y]; push_cast; ring
  rw [hlim] at hbase
  refine hbase.congr fun M ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  have hexp : Complex.exp (Complex.I * x * (m : ℤ)) = Complex.exp (Complex.I * y * (m : ℤ)) := by
    simpa [y] using exp_I_mul_sub_two_pi_mul_int x 0 n m
  rw [hexp]

/-! ### 6. Nontrivial Evaluation Witness -/

/-- **Nontrivial witness at `θ = 1/2`, `x = π`**:
`∑_{m=-M}^M exp(i π (m + 1/2)) / (m + 1/2) → i π` as `M → ∞`. -/
theorem twistedLattice_half_pi_witness :
    Filter.Tendsto
      (fun M : ℕ ↦ ∑ m ∈ Finset.Icc (-(M : ℤ)) M,
        Complex.exp (Complex.I * Real.pi * ((m : ℂ) + 1 / 2)) / ((m : ℂ) + 1 / 2))
      Filter.atTop
      (nhds (Complex.I * Real.pi)) := by
  have hx : ∀ k : ℤ, Real.pi ≠ 2 * Real.pi * k := by
    intro k hk
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have h1 : (1 : ℝ) = 2 * (k : ℝ) := by field_simp [hpi] at hk ⊢; linarith
    have hk_int : (1 : ℤ) = 2 * k := by exact_mod_cast h1
    omega
  have hbase := tendsto_sum_exp_mul_div_add (θ := 1 / 2) (x := Real.pi)
    (by norm_num) (by norm_num) hx
  have hfl : ⌊Real.pi / (2 * Real.pi)⌋ = 0 := by
    rw [Int.floor_eq_zero_iff]
    have hpi : 0 < Real.pi := Real.pi_pos
    exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩
  have hlim : (Real.pi / Real.sin (Real.pi * (1 / 2))) *
      Complex.exp (2 * Real.pi * Complex.I * (1 / 2) *
        ((⌊Real.pi / (2 * Real.pi)⌋ : ℂ) + 1 / 2)) =
      Complex.I * Real.pi := by
    rw [hfl, show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    simp only [Complex.ofReal_one, div_one, Int.cast_zero, zero_add]
    have hexp : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (1 / 2) * (1 / 2)) = Complex.I := by
      have harg : 2 * (Real.pi : ℂ) * Complex.I * (1 / 2) * (1 / 2) =
          (((Real.pi / 2 : ℝ) : ℂ)) * Complex.I := by push_cast; ring
      rw [harg, Complex.exp_mul_I]
      simp
    rw [hexp]
    ring
  push_cast at hlim hbase
  rw [hlim] at hbase
  exact hbase

end TwistedLattice

end
