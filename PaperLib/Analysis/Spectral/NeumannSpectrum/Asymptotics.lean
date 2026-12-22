/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.NeumannSpectrum.Basic
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Semiclassical Constants, Riesz Means, and Neumann Asymptotic Predicates

Reusable Layer 3 asymptotic infrastructure for the variational Neumann Laplacian on open subsets
`Ω ⊆ ℝ^n`:

* `TauCeti.PDE.semiclassicalConst`: the semiclassical Weyl / Lieb–Thirring constant
  `L_{γ, n} = Γ(γ + 1) / ((4π)^{n/2} Γ(γ + 1 + n/2))`, positivity, special values (`L_{0, 0}`,
  `L_{0, 1}`, `L_{0, 2}`, `L_{1/2, 1}`), unit-ball volume formula `L_{0, n} (2π)^n = ω_n`,
  dimension recurrence, and product identity `L_{γ, m} L_{γ + m/2, n} = L_{γ, m + n}`.
* `TauCeti.PDE.neumannRieszMean`: the variational Neumann Riesz mean
  `R_γ(Ω, λ) = ∑_{μ_k(Ω) < λ} (λ - μ_k(Ω))^γ`, finite-sum representation, Beta-integral formula
  `integral_rpow_sub_mul_rpow_eq_gamma`, and Aizenman–Lieb monotonicity (`strict_rieszMean_of_lt`).
* `TauCeti.PDE.HasNeumannSeeleyUpperBound`, `TauCeti.PDE.HasNeumannSeeleyLowerBound`,
  `TauCeti.PDE.HasNeumannWeylTwoTermLowerBound`, `TauCeti.PDE.HasNeumannRieszAsymptotic`:
  canonical domain-agnostic spectral asymptotic predicates for Seeley remainder bounds, two-term
  Weyl lower bounds, and two-term Riesz-mean asymptotics, with `_def` lemmas, Frank–Larson
  eventual lower/upper bounds (`hasNeumannRiesz_eventually_ge_one_fifth`,
  `hasNeumannRiesz_eventually_le_two_mul`), and positive/negative non-vacuity witnesses on `⊥`.

## Main declarations

* `TauCeti.PDE.semiclassicalConst`, `TauCeti.PDE.semiclassicalConst_def`,
  `TauCeti.PDE.semiclassicalConst_pos`, `TauCeti.PDE.semiclassicalConst_mul_half`,
  `TauCeti.PDE.semiclassicalConst_mul_add_half`,
  `TauCeti.PDE.volume_real_unitBall_eq_semiclassicalConst`.
* `TauCeti.PDE.neumannRieszMean`, `TauCeti.PDE.neumannRieszMean_def`,
  `TauCeti.PDE.neumannRieszMean_eq_sum`, `TauCeti.PDE.integral_rpow_sub_mul_rpow_eq_gamma`,
  `TauCeti.PDE.strict_rieszMean_of_lt`.
* `TauCeti.PDE.HasNeumannSeeleyUpperBound`, `TauCeti.PDE.HasNeumannSeeleyLowerBound`,
  `TauCeti.PDE.HasNeumannWeylTwoTermLowerBound`, `TauCeti.PDE.HasNeumannRieszAsymptotic`,
  `TauCeti.PDE.hasNeumannRiesz_eventually_ge_one_fifth`,
  `TauCeti.PDE.hasNeumannRiesz_eventually_le_two_mul`.
* Non-vacuity witnesses: `TauCeti.PDE.hasNeumannSeeleyUpperBound_bot`,
  `TauCeti.PDE.hasNeumannSeeleyLowerBound_bot`,
  `TauCeti.PDE.not_hasNeumannWeylTwoTermLowerBound_bot`,
  `TauCeti.PDE.not_hasNeumannRieszAsymptotic_bot`.

## References

* Xiang He, Renjin Jiang, Fanghua Lin, Zuoqin Wang, *New Qualitative and Quantitative Estimates
  for Neumann Eigenvalues toward Pólya's Conjecture*, arXiv:2610.19455 (2026) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace TauCeti.PDE

open Filter _root_.MeasureTheory Metric Set TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### Section 1: Semiclassical Constants `L_{γ, n}` -/

section SemiclassicalConstants

/-- The semiclassical Weyl / Lieb–Thirring constant
`L_{γ, n} = Γ(γ + 1) / ((4π)^{n/2} Γ(γ + 1 + n/2))`. -/
def semiclassicalConst (γ : ℝ) (n : ℕ) : ℝ :=
  Real.Gamma (γ + 1) / ((4 * Real.pi) ^ ((n : ℝ) / 2) * Real.Gamma (γ + 1 + (n : ℝ) / 2))

theorem semiclassicalConst_def (γ : ℝ) (n : ℕ) :
    semiclassicalConst γ n =
      Real.Gamma (γ + 1) / ((4 * Real.pi) ^ ((n : ℝ) / 2) * Real.Gamma (γ + 1 + (n : ℝ) / 2)) :=
  rfl

theorem semiclassicalConst_pos {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    0 < semiclassicalConst γ n := by
  unfold semiclassicalConst
  have h1 : 0 < γ + 1 := by linarith
  have h2 : 0 < γ + 1 + (n : ℝ) / 2 := by positivity
  exact div_pos (Real.Gamma_pos_of_pos h1)
    (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.Gamma_pos_of_pos h2))

theorem semiclassicalConst_nonneg {γ : ℝ} (hγ : 0 ≤ γ) (n : ℕ) :
    0 ≤ semiclassicalConst γ n :=
  (semiclassicalConst_pos hγ n).le

@[simp, grind =]
theorem semiclassicalConst_zero_dim {γ : ℝ} (hγ : 0 ≤ γ) :
    semiclassicalConst γ 0 = 1 := by
  unfold semiclassicalConst
  have hpos : 0 < γ + 1 := by linarith
  simp [(Real.Gamma_pos_of_pos hpos).ne']

@[simp, grind =]
theorem semiclassicalConst_zero_one :
    semiclassicalConst 0 1 = 1 / Real.pi := by
  unfold semiclassicalConst
  have hGamma : Real.Gamma (1 + (1 : ℝ) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    have h := Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0)
    rw [Real.Gamma_one_half_eq] at h
    convert h using 2
    ring
  have h4pi : (4 * Real.pi) ^ ((1 : ℝ) / 2) = 2 * Real.sqrt Real.pi := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  simp only [zero_add, Nat.cast_one, Real.Gamma_one, hGamma, h4pi]
  have hpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_pos.le
  field_simp
  nlinarith [hpi]

@[simp, grind =]
theorem semiclassicalConst_zero_two :
    semiclassicalConst 0 2 = 1 / (4 * Real.pi) := by
  unfold semiclassicalConst
  have hGamma2 : Real.Gamma (1 + 1 : ℝ) = 1 := by
    rw [Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  simp [hGamma2]

@[simp, grind =]
theorem semiclassicalConst_half_one :
    semiclassicalConst (2⁻¹ : ℝ) 1 = 1 / 4 := by
  unfold semiclassicalConst
  have h1 : Real.Gamma ((2⁻¹ : ℝ) + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    rw [show (2⁻¹ : ℝ) = 1 / 2 by norm_num,
      Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  have h2 : Real.Gamma ((2⁻¹ : ℝ) + 1 + (1 : ℝ) / 2) = 1 := by
    have : (2⁻¹ : ℝ) + 1 + (1 : ℝ) / 2 = 1 + 1 := by ring
    rw [this, Real.Gamma_add_one one_ne_zero, Real.Gamma_one, mul_one]
  have h4pi : (4 * Real.pi) ^ ((1 : ℝ) / 2) = 2 * Real.sqrt Real.pi := by
    rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  simp only [Nat.cast_one, h1, h2, h4pi]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  field_simp
  norm_num

/-- Product identity `L_{0, m} * L_{m/2, n} = L_{0, m + n}`. -/
theorem semiclassicalConst_mul_half (m n : ℕ) :
    semiclassicalConst 0 m * semiclassicalConst ((m : ℝ) / 2) n =
      semiclassicalConst 0 (m + n) := by
  unfold semiclassicalConst
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hm : 0 < (m : ℝ) / 2 + 1 := by positivity
  have hmn : 0 < (1 : ℝ) + ((m : ℝ) + (n : ℝ)) / 2 := by positivity
  have hG1 : Real.Gamma (1 + (m : ℝ) / 2) = Real.Gamma ((m : ℝ) / 2 + 1) := by ring_nf
  have hG2 : Real.Gamma ((m : ℝ) / 2 + 1 + (n : ℝ) / 2) =
      Real.Gamma (1 + ((m : ℝ) + (n : ℝ)) / 2) := by ring_nf
  have hpow : (4 * Real.pi) ^ ((m : ℝ) / 2) * (4 * Real.pi) ^ ((n : ℝ) / 2) =
      (4 * Real.pi) ^ (((m : ℝ) + (n : ℝ)) / 2) := by
    rw [← Real.rpow_add h4pi]
    congr 1
    ring
  simp only [zero_add, Real.Gamma_one, Nat.cast_add, hG1, hG2]
  have hGm : Real.Gamma ((m : ℝ) / 2 + 1) ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hGmn : Real.Gamma (1 + ((m : ℝ) + (n : ℝ)) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hmn).ne'
  have hp1 : (4 * Real.pi) ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h4pi _).ne'
  have hp2 : (4 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h4pi _).ne'
  rw [← hpow]
  field_simp

/-- General product identity `L_{γ, m} * L_{γ + m/2, n} = L_{γ, m + n}` for `γ ≥ 0`. -/
theorem semiclassicalConst_mul_add_half {γ : ℝ} (hγ : 0 ≤ γ) (m n : ℕ) :
    semiclassicalConst γ m * semiclassicalConst (γ + (m : ℝ) / 2) n =
      semiclassicalConst γ (m + n) := by
  unfold semiclassicalConst
  have h4pi : 0 < 4 * Real.pi := by positivity
  have hm : 0 < γ + 1 + (m : ℝ) / 2 := by positivity
  have hmn : 0 < γ + 1 + ((m : ℝ) + (n : ℝ)) / 2 := by positivity
  have hG1 : Real.Gamma (γ + (m : ℝ) / 2 + 1) = Real.Gamma (γ + 1 + (m : ℝ) / 2) := by ring_nf
  have hG2 : Real.Gamma (γ + (m : ℝ) / 2 + 1 + (n : ℝ) / 2) =
      Real.Gamma (γ + 1 + ((m : ℝ) + (n : ℝ)) / 2) := by ring_nf
  have hpow : (4 * Real.pi) ^ ((m : ℝ) / 2) * (4 * Real.pi) ^ ((n : ℝ) / 2) =
      (4 * Real.pi) ^ (((m : ℝ) + (n : ℝ)) / 2) := by
    rw [← Real.rpow_add h4pi]
    congr 1
    ring
  simp only [Nat.cast_add, hG1, hG2]
  have hGm : Real.Gamma (γ + 1 + (m : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hGmn : Real.Gamma (γ + 1 + ((m : ℝ) + (n : ℝ)) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hmn).ne'
  have hp1 : (4 * Real.pi) ^ ((m : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h4pi _).ne'
  have hp2 : (4 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos h4pi _).ne'
  rw [← hpow]
  field_simp

/-- Relation `L_{0, n} * (2π)^n = ω_n = volume.real (ball 0 1)` in `ℝ^n`. -/
theorem volume_real_unitBall_eq_semiclassicalConst (n : ℕ) :
    volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) =
      semiclassicalConst 0 n * (2 * Real.pi) ^ n := by
  by_cases hn : n = 0
  · subst hn
    have hb : ball (0 : EuclideanSpace ℝ (Fin 0)) 1 = Set.univ := by
      ext x
      simp [Subsingleton.elim x 0]
    have hvol : volume (Set.univ : Set (EuclideanSpace ℝ (Fin 0))) = 1 := by
      rw [← (PiLp.volume_preserving_toLp (Fin 0)).measure_preimage
        MeasurableSet.univ.nullMeasurableSet]
      have huniv : (Set.univ : Set (Fin 0 → ℝ)) = Set.univ.pi (fun _ : Fin 0 ↦ Set.univ) := by
        ext x; simp
      rw [Set.preimage_univ, huniv]
      change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) _ = 1
      rw [Measure.pi_pi]
      simp
    simp [hb, Measure.real, hvol]
  have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
  rw [Measure.real, EuclideanSpace.volume_ball, Fintype.card_fin, ENNReal.ofReal_one, one_pow,
    one_mul, ENNReal.toReal_ofReal (by positivity)]
  unfold semiclassicalConst
  simp only [zero_add, Real.Gamma_one]
  have hG : Real.Gamma ((n : ℝ) / 2 + 1) = Real.Gamma (1 + (n : ℝ) / 2) := by ring_nf
  rw [hG]
  have h2pi : (2 * Real.pi) ^ n = (4 * Real.pi) ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) Real.pi_pos.le, ← Real.rpow_natCast]
    have h4 : (4 * Real.pi) * Real.pi = (2 * Real.pi) ^ 2 := by ring
    rw [h4, ← Real.rpow_natCast (2 * Real.pi) 2, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  rw [h2pi]
  have h4pi_ne : (4 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hG_ne : Real.Gamma (1 + (n : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hsqrt : Real.sqrt Real.pi ^ n = Real.pi ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul Real.pi_pos.le]
    congr 1; ring
  rw [hsqrt]
  field_simp

/-- Equivalent form `L_{0, n} = ω_n / (2π)^n`. -/
theorem semiclassicalConst_zero_eq_volume_ball_div (n : ℕ) :
    semiclassicalConst 0 n =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / (2 * Real.pi) ^ n := by
  rw [volume_real_unitBall_eq_semiclassicalConst,
    mul_div_cancel_right₀ _ (pow_ne_zero n (by positivity))]

/-- Equivalent form `L_{0, n} * π^n = ω_n / 2^n`. -/
theorem semiclassicalConst_zero_mul_pi_pow (n : ℕ) :
    semiclassicalConst 0 n * Real.pi ^ n =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1) / 2 ^ n := by
  rw [volume_real_unitBall_eq_semiclassicalConst, mul_pow]
  have h2 : (2 : ℝ) ^ n ≠ 0 := pow_ne_zero n two_ne_zero
  field_simp

/-- Two-step dimension recurrence `L_{0, n + 2} * π^(n + 2) = (L_{0, n} * π^n) * π / (2n + 4)`. -/
theorem semiclassicalConst_zero_pi_pow_add_two (n : ℕ) :
    semiclassicalConst 0 (n + 2) * Real.pi ^ (n + 2) =
      (semiclassicalConst 0 n * Real.pi ^ n) * (Real.pi / (2 * (n : ℝ) + 4)) := by
  unfold semiclassicalConst
  simp only [zero_add, Real.Gamma_one]
  have hstep : (1 : ℝ) + ((n + 2 : ℕ) : ℝ) / 2 = (1 + (n : ℝ) / 2) + 1 := by
    push_cast; ring
  have hGpos : (0 : ℝ) < 1 + (n : ℝ) / 2 := by positivity
  rw [hstep, Real.Gamma_add_one hGpos.ne']
  have hpow : (4 * Real.pi) ^ (((n + 2 : ℕ) : ℝ) / 2) =
      (4 * Real.pi) ^ ((n : ℝ) / 2) * (4 * Real.pi) := by
    rw [show (((n + 2 : ℕ) : ℝ) / 2) = (n : ℝ) / 2 + 1 by push_cast; ring,
      Real.rpow_add (by positivity), Real.rpow_one]
  rw [hpow, pow_add]
  have h4pi : (4 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
  have hGne : Real.Gamma (1 + (n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos hGpos).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have h2n4 : (2 * (n : ℝ) + 4) ≠ 0 := by positivity
  field_simp
  ring

/-- Upper bound `L_{0, n} * π^n ≤ π / 4` for all `n ≥ 2`. -/
theorem semiclassicalConst_zero_mul_pi_pow_le_pi_div_four {n : ℕ} (hn : 2 ≤ n) :
    semiclassicalConst 0 n * Real.pi ^ n ≤ Real.pi / 4 := by
  have hA2 : semiclassicalConst 0 2 * Real.pi ^ 2 = Real.pi / 4 := by
    rw [semiclassicalConst_zero_two]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp
  have hA3 : semiclassicalConst 0 3 * Real.pi ^ 3 ≤ Real.pi / 4 := by
    have hrec := semiclassicalConst_zero_pi_pow_add_two 1
    simp only [Nat.reduceAdd, semiclassicalConst_zero_one, pow_one,
      one_div_mul_cancel Real.pi_pos.ne', one_mul, Nat.cast_one] at hrec
    rw [hrec]
    have hpi : 0 < Real.pi := Real.pi_pos
    nlinarith
  have hstep : ∀ k : ℕ, 2 ≤ k →
      semiclassicalConst 0 (k + 2) * Real.pi ^ (k + 2) ≤ semiclassicalConst 0 k * Real.pi ^ k := by
    intro k hk
    rw [semiclassicalConst_zero_pi_pow_add_two]
    have hratio : Real.pi / (2 * (k : ℝ) + 4) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith [Real.pi_lt_four]
    exact mul_le_of_le_one_right
      (mul_nonneg (semiclassicalConst_nonneg le_rfl k) (pow_nonneg Real.pi_pos.le k)) hratio
  induction n using Nat.strong_induction_on with
  | ind m ih =>
    rcases (show m = 2 ∨ m = 3 ∨ 4 ≤ m by omega) with rfl | rfl | hm4
    · exact hA2.le
    · exact hA3
    · have hm2 : m = (m - 2) + 2 := by omega
      rw [hm2]
      exact (hstep (m - 2) (by omega)).trans (ih (m - 2) (by omega) (by omega))

/-- Upper bound `L_{0, n} * π^n ≤ 1` for all `n ≥ 1`. -/
theorem semiclassicalConst_zero_mul_pi_pow_le_one {n : ℕ} (hn : 1 ≤ n) :
    semiclassicalConst 0 n * Real.pi ^ n ≤ 1 := by
  by_cases h1 : n = 1
  · subst h1
    rw [semiclassicalConst_zero_one, pow_one, one_div_mul_cancel Real.pi_pos.ne']
  · exact (semiclassicalConst_zero_mul_pi_pow_le_pi_div_four (by omega)).trans
      (by linarith [Real.pi_lt_four])

/-- For `n ≥ 2`, `L_{0, n} ≤ 1 / (4π)`. -/
theorem semiclassicalConst_zero_le_inv_four_pi {n : ℕ} (hn : 2 ≤ n) :
    semiclassicalConst 0 n ≤ 1 / (4 * Real.pi) := by
  have hAn := semiclassicalConst_zero_mul_pi_pow_le_pi_div_four hn
  have hpi2 : Real.pi ^ 2 ≤ Real.pi ^ n :=
    pow_le_pow_right₀ (by linarith [Real.pi_gt_three]) hn
  have hpos : 0 < semiclassicalConst 0 n := semiclassicalConst_pos le_rfl n
  have h1 : semiclassicalConst 0 n * Real.pi ^ 2 ≤ Real.pi / 4 :=
    (mul_le_mul_of_nonneg_left hpi2 hpos.le).trans hAn
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg Real.pi]

end SemiclassicalConstants

/-! ### Section 2: Riesz Means and Aizenman–Lieb Identity -/

section RieszMeans

variable {n : ℕ}

/-- The Neumann Riesz mean `∑_{μ_k(Ω) < λ} (λ - μ_k(Ω))^γ` of order `γ ≥ 0`, summed over the
(finite, when `W^{1,2}(Ω) ↪ L²(Ω)` is compact) index set `{k | μ_k(Ω) < λ}`. -/
def neumannRieszMean (Ω : Opens (EuclideanSpace ℝ (Fin n))) (γ lam : ℝ) : ℝ :=
  ∑' k : ℕ, if neumannEigenvalue Ω k < lam then (lam - neumannEigenvalue Ω k) ^ γ else 0

theorem neumannRieszMean_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (γ lam : ℝ) :
    neumannRieszMean Ω γ lam =
      ∑' k : ℕ, if neumannEigenvalue Ω k < lam then (lam - neumannEigenvalue Ω k) ^ γ else 0 :=
  rfl

/-- Finite-sum representation of `neumannRieszMean Ω γ lam` when `W^{1,2}(Ω) ↪ L²(Ω)` is
compact on a nonempty open set `Ω ⊆ ℝ^n` (`n ≥ 1`). -/
theorem neumannRieszMean_eq_sum (hn : 1 ≤ n)
    {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    (γ lam : ℝ) :
    neumannRieszMean Ω γ lam =
      ∑ k ∈ (finite_setOf_neumannEigenvalue_lt hn hne hK lam).toFinset,
        (lam - neumannEigenvalue Ω k) ^ γ := by
  unfold neumannRieszMean
  rw [tsum_eq_sum (s := (finite_setOf_neumannEigenvalue_lt hn hne hK lam).toFinset)]
  · refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Set.Finite.mem_toFinset] at hk
    have hlt : neumannEigenvalue Ω k < lam := hk
    split_ifs
    rfl
  · intro k hk
    rw [Set.Finite.mem_toFinset] at hk
    have hnot : ¬ neumannEigenvalue Ω k < lam := hk
    split_ifs
    rfl

/-- Explicit Gamma-ratio form of the Beta integral: for `a ≥ 0`, `α > 0`, `δ > 0`,
`∫_0^a (a - t)^α t^{δ - 1} dt = (Γ(α + 1) Γ(δ) / Γ(α + δ + 1)) a^{α + δ}`. -/
theorem integral_rpow_sub_mul_rpow_eq_gamma {a α δ : ℝ} (ha : 0 ≤ a) (hα : 0 < α) (hδ : 0 < δ) :
    ∫ t in (0 : ℝ)..a, (a - t) ^ α * t ^ (δ - 1) =
      (Real.Gamma (α + 1) * Real.Gamma δ / Real.Gamma (α + δ + 1)) * a ^ (α + δ) := by
  by_cases ha0 : a = 0
  · subst ha0
    simp [Real.zero_rpow (by linarith : α + δ ≠ 0)]
  have hapos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hscaled := Complex.betaIntegral_scaled (s := (δ : ℂ)) (t := (α + 1 : ℂ)) hapos
  have hgamma := Complex.betaIntegral_eq_Gamma_mul_div (u := (δ : ℂ)) (v := (α + 1 : ℂ))
    (by simp [hδ]) (by simp; linarith)
  rw [hgamma] at hscaled
  have hre := congrArg Complex.re hscaled
  have hLHS : (∫ x in (0 : ℝ)..a, (x : ℂ) ^ ((δ : ℂ) - 1) * ((a : ℂ) - x) ^ ((α + 1 : ℂ) - 1)).re =
      ∫ t in (0 : ℝ)..a, (a - t) ^ α * t ^ (δ - 1) := by
    rw [intervalIntegral.integral_of_le hapos.le, intervalIntegral.integral_of_le hapos.le]
    have hcongr : ∀ t ∈ Set.Ioc (0 : ℝ) a,
        (t : ℂ) ^ ((δ : ℂ) - 1) * ((a : ℂ) - t) ^ ((α + 1 : ℂ) - 1) =
          (((a - t) ^ α * t ^ (δ - 1) : ℝ) : ℂ) := by
      intro t ht
      have ht0 : 0 ≤ t := ht.1.le
      have hta : 0 ≤ a - t := sub_nonneg.mpr ht.2
      have h1 : ((δ : ℂ) - 1) = ((δ - 1 : ℝ) : ℂ) := by push_cast; ring
      have h2 : ((α + 1 : ℂ) - 1) = (α : ℂ) := by ring
      have h3 : ((a : ℂ) - (t : ℂ)) = ((a - t : ℝ) : ℂ) := by push_cast; rfl
      rw [h1, h2, h3, ← Complex.ofReal_cpow ht0, ← Complex.ofReal_cpow hta, ← Complex.ofReal_mul,
        mul_comm]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
    have hof : ∫ x in Set.Ioc (0 : ℝ) a, (((a - x) ^ α * x ^ (δ - 1) : ℝ) : ℂ) =
        ((∫ x in Set.Ioc (0 : ℝ) a, (a - x) ^ α * x ^ (δ - 1) : ℝ) : ℂ) :=
      integral_ofReal (f := fun x ↦ (a - x) ^ α * x ^ (δ - 1))
    rw [hof, Complex.ofReal_re]
  have hRHS : ((a : ℂ) ^ ((δ : ℂ) + (α + 1 : ℂ) - 1) *
      (Complex.Gamma (δ : ℂ) * Complex.Gamma (α + 1 : ℂ) /
        Complex.Gamma ((δ : ℂ) + (α + 1 : ℂ)))).re =
      (Real.Gamma (α + 1) * Real.Gamma δ / Real.Gamma (α + δ + 1)) * a ^ (α + δ) := by
    have he1 : (δ : ℂ) + (α + 1 : ℂ) - 1 = ((α + δ : ℝ) : ℂ) := by push_cast; ring
    have he3 : (δ : ℂ) + (α + 1 : ℂ) = ((α + δ + 1 : ℝ) : ℂ) := by push_cast; ring
    have he2 : (α + 1 : ℂ) = ((α + 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [he1, he3, he2, ← Complex.ofReal_cpow hapos.le,
      Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal]
    have : (((a ^ (α + δ) : ℝ) : ℂ) * ((((Real.Gamma δ : ℝ) : ℂ) * ((Real.Gamma (α + 1) : ℝ) : ℂ)) /
        ((Real.Gamma (α + δ + 1) : ℝ) : ℂ))).re =
        a ^ (α + δ) * (Real.Gamma δ * Real.Gamma (α + 1) / Real.Gamma (α + δ + 1)) := by
      norm_cast
    rw [this]
    ring
  rw [← hLHS, hre, hRHS]

/-- **Aizenman–Lieb monotonicity**: if a finite nonnegative spectrum satisfies the strict Riesz
mean lower bound of order `α > 0` for all `λ > 0`, then it also satisfies the strict Riesz mean
lower bound of any higher order `γ > α` for all `λ > 0`. -/
theorem strict_rieszMean_of_lt {Ω : Opens (EuclideanSpace ℝ (Fin n))} (hn : 1 ≤ n)
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hK : IsCompactOperator (W1p.value (mu := volume) (Omega := Ω) (p := 2)))
    {α γ : ℝ} (hα : 0 < α) (hαγ : α < γ)
    (hstrict : ∀ lam > 0, semiclassicalConst α n *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * lam ^ (α + (n : ℝ) / 2) <
      neumannRieszMean Ω α lam) :
    ∀ lam > 0, semiclassicalConst γ n *
      volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * lam ^ (γ + (n : ℝ) / 2) <
      neumannRieszMean Ω γ lam := by
  intro lam hlam
  set δ : ℝ := γ - α
  have hδ : 0 < δ := sub_pos.mpr hαγ
  have hBpos : 0 < Real.Gamma (α + 1) * Real.Gamma δ / Real.Gamma (α + δ + 1) :=
    div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos hδ))
      (Real.Gamma_pos_of_pos (by linarith))
  have hS := finite_setOf_neumannEigenvalue_lt hn hne hK lam
  have hterm_int : ∀ k ∈ hS.toFinset,
      let a := lam - neumannEigenvalue Ω k
      IntervalIntegrable (fun t ↦
        (if neumannEigenvalue Ω k < lam - t then
          (lam - t - neumannEigenvalue Ω k) ^ α else 0) * t ^ (δ - 1)) volume 0 a ∧
      IntervalIntegrable (fun t ↦
        (if neumannEigenvalue Ω k < lam - t then
          (lam - t - neumannEigenvalue Ω k) ^ α else 0) * t ^ (δ - 1)) volume a lam := by
    intro k hk
    rw [Set.Finite.mem_toFinset] at hk
    dsimp only
    set a : ℝ := lam - neumannEigenvalue Ω k
    have ha : 0 < a := sub_pos.mpr hk
    have ha_le : a ≤ lam := sub_le_self lam (neumannEigenvalue_nonneg Ω k)
    constructor
    · have h1 : ContinuousOn (fun t ↦ (a - t) ^ α) (Set.uIcc 0 a) :=
        ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          (fun _ _ ↦ Or.inr hα.le)
      have h2 : IntervalIntegrable (fun t ↦ t ^ (δ - 1)) volume 0 a :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      refine (h2.continuousOn_mul h1).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le ha.le] at ht
      by_cases hta : t = a
      · subst hta
        have : ¬ neumannEigenvalue Ω k < lam - a := by simp [a]
        simp [this, Real.zero_rpow hα.ne']
      · have hlt : neumannEigenvalue Ω k < lam - t := by
          have : t < a := lt_of_le_of_ne ht.2 hta
          linarith
        split_ifs
        have : lam - t - neumannEigenvalue Ω k = a - t := by simp [a]; ring
        rw [this]
    · refine (intervalIntegrable_const (c := (0 : ℝ))).congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le ha_le] at ht
      have hnot : ¬ neumannEigenvalue Ω k < lam - t := by linarith [ht.1]
      simp [hnot]
  have hint_each : ∀ k ∈ hS.toFinset,
      IntervalIntegrable (fun t ↦
        (if neumannEigenvalue Ω k < lam - t then
          (lam - t - neumannEigenvalue Ω k) ^ α else 0) * t ^ (δ - 1)) volume 0 lam :=
    fun k hk ↦ (hterm_int k hk).1.trans (hterm_int k hk).2
  have hLHS : (Real.Gamma (α + 1) * Real.Gamma δ / Real.Gamma (α + δ + 1)) *
      neumannRieszMean Ω γ lam =
      ∫ t in (0 : ℝ)..lam, neumannRieszMean Ω α (lam - t) * t ^ (δ - 1) := by
    rw [neumannRieszMean_eq_sum hn hne hK γ lam, Finset.mul_sum]
    have hterm : ∀ k ∈ hS.toFinset,
        (Real.Gamma (α + 1) * Real.Gamma δ / Real.Gamma (α + δ + 1)) *
          (lam - neumannEigenvalue Ω k) ^ γ =
        ∫ t in (0 : ℝ)..lam,
          (if neumannEigenvalue Ω k < lam - t then
            (lam - t - neumannEigenvalue Ω k) ^ α else 0) * t ^ (δ - 1) := by
      intro k hk
      have hk' : neumannEigenvalue Ω k < lam := (Set.Finite.mem_toFinset hS).mp hk
      set a : ℝ := lam - neumannEigenvalue Ω k
      have ha : 0 < a := sub_pos.mpr hk'
      have ha_le : a ≤ lam := sub_le_self lam (neumannEigenvalue_nonneg Ω k)
      have hsplit := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hterm_int k hk).1 (hterm_int k hk).2).symm
      have hpart2 : ∫ t in a..lam,
          (if neumannEigenvalue Ω k < lam - t then
            (lam - t - neumannEigenvalue Ω k) ^ α else 0) * t ^ (δ - 1) = 0 := by
        rw [intervalIntegral.integral_of_le ha_le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have hnot : ¬ neumannEigenvalue Ω k < lam - t := by linarith [ht.1]
        simp [hnot]
      have hpart1 : ∫ t in (0 : ℝ)..a,
          (if neumannEigenvalue Ω k < lam - t then
            (lam - t - neumannEigenvalue Ω k) ^ α else 0) * t ^ (δ - 1) =
          ∫ t in (0 : ℝ)..a, (a - t) ^ α * t ^ (δ - 1) := by
        rw [intervalIntegral.integral_of_le ha.le, intervalIntegral.integral_of_le ha.le]
        refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
        by_cases hta : t = a
        · subst hta
          have : ¬ neumannEigenvalue Ω k < lam - a := by simp [a]
          simp [this, Real.zero_rpow hα.ne']
        · have hlt : neumannEigenvalue Ω k < lam - t := by
            have : t < a := lt_of_le_of_ne ht.2 hta
            linarith
          split_ifs
          have : lam - t - neumannEigenvalue Ω k = a - t := by simp [a]; ring
          rw [this]
      rw [hsplit, hpart1, hpart2, add_zero, integral_rpow_sub_mul_rpow_eq_gamma ha.le hα hδ]
      have hγ_eq : α + δ = γ := by simp [δ]
      rw [hγ_eq]
    rw [Finset.sum_congr rfl hterm]
    simp_rw [intervalIntegral.integral_of_le hlam.le]
    rw [← MeasureTheory.integral_finsetSum _ fun k hk ↦ (hint_each k hk).1]
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [← Finset.sum_mul, neumannRieszMean_eq_sum hn hne hK α (lam - t)]
    congr 1
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext k
    simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by linarith [ht.1], h⟩⟩
  have hRHS : (Real.Gamma (α + 1) * Real.Gamma δ / Real.Gamma (α + δ + 1)) *
      (semiclassicalConst γ n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
        lam ^ (γ + (n : ℝ) / 2)) =
      ∫ t in (0 : ℝ)..lam, (semiclassicalConst α n *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * (lam - t) ^ (α + (n : ℝ) / 2)) *
        t ^ (δ - 1) := by
    have hint_g := integral_rpow_sub_mul_rpow_eq_gamma (a := lam) (α := α + (n : ℝ) / 2)
      (δ := δ) hlam.le (by positivity) hδ
    have hfactor : ∫ t in (0 : ℝ)..lam, (semiclassicalConst α n *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * (lam - t) ^ (α + (n : ℝ) / 2)) *
        t ^ (δ - 1) =
        (semiclassicalConst α n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))) *
          ∫ t in (0 : ℝ)..lam, (lam - t) ^ (α + (n : ℝ) / 2) * t ^ (δ - 1) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun _ _ ↦ by ring
    rw [hfactor, hint_g]
    have hexp : α + (n : ℝ) / 2 + δ = γ + (n : ℝ) / 2 := by dsimp [δ]; ring
    rw [hexp]
    unfold semiclassicalConst
    have h1 : α + (n : ℝ) / 2 + 1 = α + 1 + (n : ℝ) / 2 := by ring
    have h2 : γ + (n : ℝ) / 2 + 1 = γ + 1 + (n : ℝ) / 2 := by ring
    have h3 : α + δ + 1 = γ + 1 := by dsimp [δ]; ring
    rw [h1, h2, h3]
    have hγpos : 0 < γ := lt_trans hα hαγ
    have hG1 : Real.Gamma (α + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG2 : Real.Gamma (γ + 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hG3 : Real.Gamma (α + 1 + (n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hG4 : Real.Gamma (γ + 1 + (n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h4pi : (4 * Real.pi) ^ ((n : ℝ) / 2) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    field_simp
  have hlt : ∫ t in (0 : ℝ)..lam, (semiclassicalConst α n *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * (lam - t) ^ (α + (n : ℝ) / 2)) *
        t ^ (δ - 1) <
      ∫ t in (0 : ℝ)..lam, neumannRieszMean Ω α (lam - t) * t ^ (δ - 1) := by
    rw [intervalIntegral.integral_of_le hlam.le, intervalIntegral.integral_of_le hlam.le]
    have hαn_pos : 0 < α + (n : ℝ) / 2 := by positivity
    have hint1 : IntegrableOn (fun t ↦ (semiclassicalConst α n *
        volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * (lam - t) ^ (α + (n : ℝ) / 2)) *
        t ^ (δ - 1)) (Set.Ioc 0 lam) volume := by
      have hc : ContinuousOn (fun t ↦ semiclassicalConst α n *
          volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) * (lam - t) ^ (α + (n : ℝ) / 2))
          (Set.uIcc 0 lam) :=
        continuousOn_const.mul (ContinuousOn.rpow_const (continuousOn_const.sub continuousOn_id)
          fun _ _ ↦ Or.inr hαn_pos.le)
      have hbase : IntervalIntegrable (fun t ↦ t ^ (δ - 1)) volume 0 lam :=
        intervalIntegral.intervalIntegrable_rpow' (by linarith)
      exact (hbase.continuousOn_mul hc).1
    have hint2 : IntegrableOn (fun t ↦ neumannRieszMean Ω α (lam - t) * t ^ (δ - 1))
        (Set.Ioc 0 lam) volume := by
      have hcongr : Set.EqOn (fun t ↦ neumannRieszMean Ω α (lam - t) * t ^ (δ - 1))
          (fun t ↦ ∑ k ∈ hS.toFinset,
            (if neumannEigenvalue Ω k < lam - t then
              (lam - t - neumannEigenvalue Ω k) ^ α else 0) * t ^ (δ - 1)) (Set.Ioc 0 lam) := by
        intro t ht
        change neumannRieszMean Ω α (lam - t) * t ^ (δ - 1) =
          ∑ k ∈ hS.toFinset,
            (if neumannEigenvalue Ω k < lam - t then
              (lam - t - neumannEigenvalue Ω k) ^ α else 0) * t ^ (δ - 1)
        rw [← Finset.sum_mul, neumannRieszMean_eq_sum hn hne hK α (lam - t)]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext k
        simp only [Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
        exact ⟨fun h ↦ ⟨by linarith [ht.1], h⟩, fun ⟨_, h⟩ ↦ h⟩
      refine IntegrableOn.congr_fun ?_ hcongr.symm measurableSet_Ioc
      exact MeasureTheory.integrable_finsetSum _ fun k hk ↦ (hint_each k hk).1
    have hdiff_pos : 0 < ∫ t in Set.Ioc 0 lam,
        (neumannRieszMean Ω α (lam - t) * t ^ (δ - 1) -
          (semiclassicalConst α n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
            (lam - t) ^ (α + (n : ℝ) / 2)) * t ^ (δ - 1)) := by
      have hmeas_pos : 0 < volume (Set.Ioo (0 : ℝ) lam) := by
        rw [Real.volume_Ioo]
        exact ENNReal.ofReal_pos.mpr (by linarith)
      refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hint2.sub hint1)).mpr ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        change (0 : ℝ) ≤ neumannRieszMean Ω α (lam - t) * t ^ (δ - 1) -
          (semiclassicalConst α n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
            (lam - t) ^ (α + (n : ℝ) / 2)) * t ^ (δ - 1)
        have ht_pos : 0 < t ^ (δ - 1) := Real.rpow_pos_of_pos ht.1 _
        by_cases htl : t = lam
        · subst htl
          have hR0 : neumannRieszMean Ω α 0 = 0 := by
            rw [neumannRieszMean_eq_sum hn hne hK α 0]
            refine Finset.sum_eq_zero fun k hk ↦ ?_
            rw [Set.Finite.mem_toFinset] at hk
            have hk_lt : neumannEigenvalue Ω k < 0 := hk
            linarith [neumannEigenvalue_nonneg Ω k]
          simp [hR0, Real.zero_rpow hαn_pos.ne']
        · have hlt_t := hstrict (lam - t) (sub_pos.mpr (lt_of_le_of_ne ht.2 htl))
          nlinarith
      · have hsup : Set.Ioo (0 : ℝ) lam ⊆
            Function.support (fun t ↦ neumannRieszMean Ω α (lam - t) * t ^ (δ - 1) -
              (semiclassicalConst α n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
                (lam - t) ^ (α + (n : ℝ) / 2)) * t ^ (δ - 1)) := by
          intro t ht
          simp only [Function.mem_support, ne_eq, sub_eq_zero]
          have ht_pos : 0 < t ^ (δ - 1) := Real.rpow_pos_of_pos ht.1 _
          have hlt_t := hstrict (lam - t) (sub_pos.mpr ht.2)
          exact (mul_lt_mul_of_pos_right hlt_t ht_pos).ne'
        calc 0 < volume (Set.Ioo (0 : ℝ) lam) := hmeas_pos
          _ = volume (Set.Ioo (0 : ℝ) lam ∩ Set.Ioc (0 : ℝ) lam) := by
            rw [Set.inter_eq_left.mpr Set.Ioo_subset_Ioc_self]
          _ ≤ volume (Function.support _ ∩ Set.Ioc (0 : ℝ) lam) :=
            measure_mono (Set.inter_subset_inter_left _ hsup)
    rw [integral_sub hint2 hint1] at hdiff_pos
    linarith
  rw [← hLHS, ← hRHS] at hlt
  exact lt_of_mul_lt_mul_left hlt hBpos.le

end RieszMeans

/-! ### Section 3: Neumann Asymptotic Regularity Predicates and Witnesses -/

section AsymptoticPredicates

variable {n : ℕ}

/-- Seeley upper remainder bound on `N^N_U(λ)`: there exists `α > 0` such that
`N^N_U(λ) ≤ L_{0, n} |U| λ^{n/2} + α λ^{(n-1)/2} + 1` for all `λ > 0`. -/
def HasNeumannSeeleyUpperBound (U : Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ lam : ℝ, 0 < lam →
    (neumannCounting U lam : ℝ) ≤
      semiclassicalConst 0 n * volume.real (U : Set (EuclideanSpace ℝ (Fin n))) *
        lam ^ ((n : ℝ) / 2) + α * lam ^ (((n : ℝ) - 1) / 2) + 1

theorem hasNeumannSeeleyUpperBound_def (U : Opens (EuclideanSpace ℝ (Fin n))) :
    HasNeumannSeeleyUpperBound U ↔
      ∃ α : ℝ, 0 < α ∧ ∀ lam : ℝ, 0 < lam →
        (neumannCounting U lam : ℝ) ≤
          semiclassicalConst 0 n * volume.real (U : Set (EuclideanSpace ℝ (Fin n))) *
            lam ^ ((n : ℝ) / 2) + α * lam ^ (((n : ℝ) - 1) / 2) + 1 :=
  Iff.rfl

/-- Seeley lower remainder bound on `N^N_U(λ)`: there exists `α > 0` such that
`N^N_U(λ) ≥ L_{0, n} |U| λ^{n/2} - α λ^{(n-1)/2}` for all `λ > 0`. -/
def HasNeumannSeeleyLowerBound (U : Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ α : ℝ, 0 < α ∧ ∀ lam : ℝ, 0 < lam →
    semiclassicalConst 0 n * volume.real (U : Set (EuclideanSpace ℝ (Fin n))) *
      lam ^ ((n : ℝ) / 2) - α * lam ^ (((n : ℝ) - 1) / 2) ≤ (neumannCounting U lam : ℝ)

theorem hasNeumannSeeleyLowerBound_def (U : Opens (EuclideanSpace ℝ (Fin n))) :
    HasNeumannSeeleyLowerBound U ↔
      ∃ α : ℝ, 0 < α ∧ ∀ lam : ℝ, 0 < lam →
        semiclassicalConst 0 n * volume.real (U : Set (EuclideanSpace ℝ (Fin n))) *
          lam ^ ((n : ℝ) / 2) - α * lam ^ (((n : ℝ) - 1) / 2) ≤
          (neumannCounting U lam : ℝ) :=
  Iff.rfl

/-- Eventual two-term lower Weyl bound: there exist `c > 0` and `Λ > 0` such that for all `λ > Λ`,
`N^N_Ω(λ) ≥ L_{0, n} |Ω| λ^{n/2} + c λ^{(n-1)/2}`. -/
def HasNeumannWeylTwoTermLowerBound (Ω : Opens (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ c Λ : ℝ, 0 < c ∧ 0 < Λ ∧ ∀ lam : ℝ, Λ < lam →
    semiclassicalConst 0 n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
      lam ^ ((n : ℝ) / 2) + c * lam ^ (((n : ℝ) - 1) / 2) ≤ (neumannCounting Ω lam : ℝ)

theorem hasNeumannWeylTwoTermLowerBound_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) :
    HasNeumannWeylTwoTermLowerBound Ω ↔
      ∃ c Λ : ℝ, 0 < c ∧ 0 < Λ ∧ ∀ lam : ℝ, Λ < lam →
        semiclassicalConst 0 n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
          lam ^ ((n : ℝ) / 2) + c * lam ^ (((n : ℝ) - 1) / 2) ≤
          (neumannCounting Ω lam : ℝ) :=
  Iff.rfl

/-- Two-term Frank–Larson Riesz-mean asymptotic: for a given perimeter/surface-measure constant
`P > 0` and order `γ`,
`R_γ(Ω, λ) = L_{γ, n} |Ω| λ^{γ + n/2} + (1/4) L_{γ, n-1} P λ^{γ + (n-1)/2} + o(λ^{γ + (n-1)/2})`
as `λ → ∞`. -/
def HasNeumannRieszAsymptotic (Ω : Opens (EuclideanSpace ℝ (Fin n))) (γ P : ℝ) : Prop :=
  0 < P ∧ Tendsto (fun lam : ℝ ↦
    (neumannRieszMean Ω γ lam -
      semiclassicalConst γ n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
        lam ^ (γ + (n : ℝ) / 2) -
      (1 / 4 : ℝ) * semiclassicalConst γ (n - 1) * P * lam ^ (γ + ((n : ℝ) - 1) / 2)) /
      lam ^ (γ + ((n : ℝ) - 1) / 2)) atTop (𝓝 0)

theorem hasNeumannRieszAsymptotic_def (Ω : Opens (EuclideanSpace ℝ (Fin n))) (γ P : ℝ) :
    HasNeumannRieszAsymptotic Ω γ P ↔
      0 < P ∧ Tendsto (fun lam : ℝ ↦
        (neumannRieszMean Ω γ lam -
          semiclassicalConst γ n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
            lam ^ (γ + (n : ℝ) / 2) -
          (1 / 4 : ℝ) * semiclassicalConst γ (n - 1) * P * lam ^ (γ + ((n : ℝ) - 1) / 2)) /
          lam ^ (γ + ((n : ℝ) - 1) / 2)) atTop (𝓝 0) :=
  Iff.rfl

/-- Eventual `(1/5)` two-term lower bound on `R_γ(Ω, λ)` deduced from
`HasNeumannRieszAsymptotic Ω γ P` for all sufficiently large `λ > Λ`. -/
theorem hasNeumannRiesz_eventually_ge_one_fifth {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    {γ P : ℝ} (hγ : 0 < γ) (hFL : HasNeumannRieszAsymptotic Ω γ P) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam : ℝ, Λ < lam →
      semiclassicalConst γ n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
        lam ^ (γ + (n : ℝ) / 2) +
        (1 / 5 : ℝ) * semiclassicalConst γ (n - 1) * P * lam ^ (γ + ((n : ℝ) - 1) / 2) ≤
        neumannRieszMean Ω γ lam := by
  have hε : 0 < (1 / 20 : ℝ) * semiclassicalConst γ (n - 1) * P :=
    mul_pos (mul_pos (by norm_num) (semiclassicalConst_pos hγ.le (n - 1))) hFL.1
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hFL.2 _ hε)
  refine ⟨max M 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_trans (lt_of_lt_of_le one_pos (le_max_right _ _)) hlam
  have hlamM : M ≤ lam := (le_max_left M 1).trans hlam.le
  have hdist := hM lam hlamM
  rw [Real.dist_eq, sub_zero, abs_lt] at hdist
  have hpow : 0 < lam ^ (γ + ((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hlam_pos _
  have hlow := (lt_div_iff₀ hpow).mp hdist.1
  linarith

/-- Eventual upper bound `R_γ(Ω, λ) ≤ 2 L_{γ, n} |Ω| λ^{γ + n/2}` deduced from
`HasNeumannRieszAsymptotic Ω γ P` on a nonempty finite-measure open set. -/
theorem hasNeumannRiesz_eventually_le_two_mul {Ω : Opens (EuclideanSpace ℝ (Fin n))}
    (hne : (Ω : Set (EuclideanSpace ℝ (Fin n))).Nonempty)
    (hfin : volume (Ω : Set (EuclideanSpace ℝ (Fin n))) < ⊤)
    {γ P : ℝ} (hγ : 0 < γ) (hFL : HasNeumannRieszAsymptotic Ω γ P) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∀ lam : ℝ, Λ < lam →
      neumannRieszMean Ω γ lam ≤
        2 * semiclassicalConst γ n * volume.real (Ω : Set (EuclideanSpace ℝ (Fin n))) *
          lam ^ (γ + (n : ℝ) / 2) := by
  set V : ℝ := volume.real (Ω : Set (EuclideanSpace ℝ (Fin n)))
  have hV : 0 < V := ENNReal.toReal_pos (Ω.isOpen.measure_pos volume hne).ne' hfin.ne
  have hL : 0 < semiclassicalConst γ n := semiclassicalConst_pos hγ.le n
  set B : ℝ := (1 / 4 : ℝ) * semiclassicalConst γ (n - 1) * P + 1
  have hB : 0 < B := by
    have hpos := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 1 / 4)
      (semiclassicalConst_pos hγ.le (n - 1))) hFL.1
    dsimp only [B]
    linarith
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hFL.2 1 one_pos
  set Λ : ℝ := max (max M 1) ((B / (semiclassicalConst γ n * V)) ^ 2)
  have hΛ : 0 < Λ := lt_of_lt_of_le (lt_of_lt_of_le one_pos (le_max_right M 1)) (le_max_left _ _)
  refine ⟨Λ, hΛ, fun lam hlam ↦ ?_⟩
  have hlam_pos : 0 < lam := lt_trans hΛ hlam
  have hlamM : M ≤ lam := ((le_max_left M 1).trans (le_max_left _ _)).trans hlam.le
  have hdist := hM lam hlamM
  rw [Real.dist_eq, sub_zero, abs_lt] at hdist
  have hpow_small : 0 < lam ^ (γ + ((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hlam_pos _
  have hup := (div_lt_iff₀ hpow_small).mp hdist.2
  have hsqrt : B / (semiclassicalConst γ n * V) ≤ lam ^ ((1 : ℝ) / 2) := by
    have hsq : (B / (semiclassicalConst γ n * V)) ^ 2 ≤ lam :=
      (le_max_right _ _).trans hlam.le
    rw [← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le hsq
  have hB_le : B ≤ semiclassicalConst γ n * V * lam ^ ((1 : ℝ) / 2) :=
    (div_le_iff₀ (mul_pos hL hV)).mp hsqrt |>.trans_eq (mul_comm _ _)
  have hpow_mul : lam ^ (γ + ((n : ℝ) - 1) / 2) * lam ^ ((1 : ℝ) / 2) =
      lam ^ (γ + (n : ℝ) / 2) := by
    rw [← Real.rpow_add hlam_pos]
    congr 1; ring
  have hrem : B * lam ^ (γ + ((n : ℝ) - 1) / 2) ≤
      semiclassicalConst γ n * V * lam ^ (γ + (n : ℝ) / 2) := by
    calc B * lam ^ (γ + ((n : ℝ) - 1) / 2)
        ≤ (semiclassicalConst γ n * V * lam ^ ((1 : ℝ) / 2)) * lam ^ (γ + ((n : ℝ) - 1) / 2) :=
          mul_le_mul_of_nonneg_right hB_le hpow_small.le
      _ = semiclassicalConst γ n * V * (lam ^ (γ + ((n : ℝ) - 1) / 2) * lam ^ ((1 : ℝ) / 2)) := by
          ring
      _ = semiclassicalConst γ n * V * lam ^ (γ + (n : ℝ) / 2) := by rw [hpow_mul]
  dsimp only [B] at hrem
  linarith

/-! ### Section 4: Boundary and Non-Vacuity Witnesses -/

private theorem neumannCounting_bot_eq_zero (lam : ℝ) :
    neumannCounting (⊥ : Opens (EuclideanSpace ℝ (Fin n))) lam = 0 := by
  rw [neumannCounting_def]
  refine le_antisymm ?_ (Nat.zero_le _)
  refine csSup_le ⟨0, LinearMap.BilinForm.zero_mem_negDefDims _ _⟩ ?_
  rintro d ⟨W, _, _, hNeg, rfl⟩
  by_contra hpos
  have hfin : 0 < Module.finrank ℝ W := Nat.pos_of_ne_zero (by omega)
  obtain ⟨u, huW, hu0⟩ :=
    LinearMap.BilinForm.exists_ne_zero_of_finrank_pos (W := W) hfin
  have hneg := hNeg u huW hu0
  have hgrad0 : W1p.gradient u = 0 := by
    apply Lp.ext
    simp only [Opens.coe_bot, Measure.restrict_empty]
    exact Filter.eventually_iff.mpr (by simp)
  have hval0 : W1p.value u = 0 := by
    apply Lp.ext
    simp only [Opens.coe_bot, Measure.restrict_empty]
    exact Filter.eventually_iff.mpr (by simp)
  simp only [LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
    neumannDirichletBilin_self, neumannL2Bilin_self, hgrad0, hval0, norm_zero] at hneg
  linarith

/-- Positive witness: the empty open set trivially satisfies `HasNeumannSeeleyUpperBound`. -/
theorem hasNeumannSeeleyUpperBound_bot :
    HasNeumannSeeleyUpperBound (⊥ : Opens (EuclideanSpace ℝ (Fin n))) :=
  ⟨1, one_pos, fun lam hlam ↦ by
    rw [neumannCounting_bot_eq_zero]
    have hv0 : volume.real ((⊥ : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) = 0 := by simp [Measure.real]
    rw [hv0]
    have hpow : 0 ≤ lam ^ (((n : ℝ) - 1) / 2) := Real.rpow_nonneg hlam.le _
    simp only [Nat.cast_zero, mul_zero, zero_mul, one_mul, zero_add]
    linarith⟩

/-- Positive witness: the empty open set trivially satisfies `HasNeumannSeeleyLowerBound`. -/
theorem hasNeumannSeeleyLowerBound_bot :
    HasNeumannSeeleyLowerBound (⊥ : Opens (EuclideanSpace ℝ (Fin n))) :=
  ⟨1, one_pos, fun lam hlam ↦ by
    rw [neumannCounting_bot_eq_zero]
    have hv0 : volume.real ((⊥ : Opens (EuclideanSpace ℝ (Fin n))) :
        Set (EuclideanSpace ℝ (Fin n))) = 0 := by simp [Measure.real]
    rw [hv0]
    have hpow : 0 ≤ lam ^ (((n : ℝ) - 1) / 2) := Real.rpow_nonneg hlam.le _
    simp only [Nat.cast_zero, mul_zero, zero_mul, one_mul, zero_sub]
    linarith⟩

/-- Negative witness: the empty open set fails `HasNeumannWeylTwoTermLowerBound`. -/
theorem not_hasNeumannWeylTwoTermLowerBound_bot :
    ¬ HasNeumannWeylTwoTermLowerBound (⊥ : Opens (EuclideanSpace ℝ (Fin n))) := by
  rintro ⟨c, Λ, hc, hΛ, hbd⟩
  have hlam : 0 < max Λ 1 + 1 := by positivity
  have h1 := hbd (max Λ 1 + 1) (lt_of_le_of_lt (le_max_left Λ 1) (by linarith))
  rw [neumannCounting_bot_eq_zero] at h1
  have hv0 : volume.real ((⊥ : Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) = 0 := by simp [Measure.real]
  rw [hv0] at h1
  have hpow : 0 < (max Λ 1 + 1) ^ (((n : ℝ) - 1) / 2) := Real.rpow_pos_of_pos hlam _
  have hpos : 0 < c * (max Λ 1 + 1) ^ (((n : ℝ) - 1) / 2) := mul_pos hc hpow
  simp only [mul_zero, zero_mul, zero_add, Nat.cast_zero] at h1
  linarith

/-- Negative witness: for every `γ ≥ 0` and `P : ℝ`, the empty open set fails
`HasNeumannRieszAsymptotic ⊥ γ P`. -/
theorem not_hasNeumannRieszAsymptotic_bot {γ P : ℝ} (hγ : 0 ≤ γ) :
    ¬ HasNeumannRieszAsymptotic (⊥ : Opens (EuclideanSpace ℝ (Fin n))) γ P := by
  rintro ⟨hP, hlim⟩
  have hsub : Subsingleton (W1p volume (⊥ : Opens (EuclideanSpace ℝ (Fin n))) 2) :=
    ⟨fun u v ↦ W1p.ext_value (Lp.ext (by
      simp only [Opens.coe_bot, Measure.restrict_empty]
      exact Filter.eventually_iff.mpr (by simp)))⟩
  have heig0 : ∀ k : ℕ, neumannEigenvalue (⊥ : Opens (EuclideanSpace ℝ (Fin n))) k = 0 := by
    intro k
    rw [neumannEigenvalue_def, LinearMap.BilinForm.courantFischer_def]
    have hempty : ((neumannDirichletBilin (⊥ : Opens (EuclideanSpace ℝ (Fin n)))).courantFischerSet
        (neumannL2Bilin (⊥ : Opens (EuclideanSpace ℝ (Fin n)))) ⊤ k) = ∅ := by
      ext r
      simp only [Set.mem_empty_iff_false, iff_false]
      rintro ⟨W, ⟨_, _, hdim⟩, _⟩
      have hWsub : Subsingleton W := ⟨fun a b ↦ Subtype.ext (Subsingleton.elim a.val b.val)⟩
      have h0 : Module.finrank ℝ W = 0 := Module.finrank_zero_of_subsingleton
      omega
    rw [hempty, Real.sInf_empty]
  have hR_nonneg : ∀ lam : ℝ, 0 < lam →
      0 ≤ neumannRieszMean (⊥ : Opens (EuclideanSpace ℝ (Fin n))) γ lam := by
    intro lam _
    rw [neumannRieszMean_def]
    refine tsum_nonneg fun k ↦ ?_
    split_ifs
    · exact Real.rpow_nonneg (by linarith [heig0 k]) _
    · exact le_rfl
  have hR_sum : ∀ lam : ℝ, 0 < lam →
      neumannRieszMean (⊥ : Opens (EuclideanSpace ℝ (Fin n))) γ lam = 0 ∨
      ¬ Summable (fun k : ℕ ↦
        if neumannEigenvalue (⊥ : Opens (EuclideanSpace ℝ (Fin n))) k < lam then
          (lam - neumannEigenvalue (⊥ : Opens (EuclideanSpace ℝ (Fin n))) k) ^ γ
        else 0) := by
    intro lam hlam
    right
    intro hsum
    have hconst : (fun k : ℕ ↦
        if neumannEigenvalue (⊥ : Opens (EuclideanSpace ℝ (Fin n))) k < lam then
          (lam - neumannEigenvalue (⊥ : Opens (EuclideanSpace ℝ (Fin n))) k) ^ γ
        else 0) = fun _ : ℕ ↦ lam ^ γ := by
      ext k
      simp [heig0 k, hlam]
    rw [hconst] at hsum
    have htend := hsum.tendsto_atTop_zero
    have hpos : 0 < lam ^ γ := Real.rpow_pos_of_pos hlam γ
    have hmem := (Metric.tendsto_atTop.mp htend) (lam ^ γ / 2) (by linarith)
    obtain ⟨N, hN⟩ := hmem
    have hdist := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist
    linarith
  have hR0 : ∀ lam : ℝ, 0 < lam →
      neumannRieszMean (⊥ : Opens (EuclideanSpace ℝ (Fin n))) γ lam = 0 := by
    intro lam hlam
    rcases hR_sum lam hlam with h0 | hnsum
    · exact h0
    · rw [neumannRieszMean_def]
      exact tsum_eq_zero_of_not_summable hnsum
  have hv0 : volume.real ((⊥ : Opens (EuclideanSpace ℝ (Fin n))) :
      Set (EuclideanSpace ℝ (Fin n))) = 0 := by simp [Measure.real]
  have hconst_pos : 0 < (1 / 4 : ℝ) * semiclassicalConst γ (n - 1) * P :=
    mul_pos (mul_pos (by norm_num) (semiclassicalConst_pos hγ (n - 1))) hP
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ((1 / 8 : ℝ) * semiclassicalConst γ (n - 1) * P)
    (by linarith)
  have hlam : 0 < max M 1 := lt_of_lt_of_le one_pos (le_max_right M 1)
  have hdist := hM (max M 1) (le_max_left M 1)
  have hpow_ne : (max M 1) ^ (γ + ((n : ℝ) - 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos hlam _).ne'
  rw [hR0 (max M 1) hlam, hv0] at hdist
  have hval : (0 - semiclassicalConst γ n * 0 * (max M 1) ^ (γ + (n : ℝ) / 2) -
      (1 / 4 : ℝ) * semiclassicalConst γ (n - 1) * P * (max M 1) ^ (γ + ((n : ℝ) - 1) / 2)) /
      (max M 1) ^ (γ + ((n : ℝ) - 1) / 2) =
      -((1 / 4 : ℝ) * semiclassicalConst γ (n - 1) * P) := by
    field_simp [hpow_ne]
    ring
  rw [hval, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hconst_pos] at hdist
  linarith

end AsymptoticPredicates

end TauCeti.PDE
