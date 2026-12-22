/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Fourier.SineCosineSeries
import TauCeti.Analysis.Fourier.Uniqueness
import TauCeti.MeasureTheory.Function.LocallyIntegrable

/-!
# Samarskii--Ionkin Biorthogonal System on `[0, 1]`: Structure, Biorthogonality, and Completeness

For a real parameter `β ≠ -1`, the Samarskii--Ionkin spectral problem on `[0, 1]` studies `-u''`
subject to the non-local boundary conditions `u(0) = β u(1)` and `u'(0) = u'(1)`. Its root
functions form a complete minimal biorthogonal system `{X_n}_{n ≥ 0}` in `L²(0, 1)` with explicit
dual system `{Y_n}_{n ≥ 0}`, parameterized by `λ_k = 2 k π`, `p = (1 - β) / (1 + β)`, and
`q = β / (1 + β)`.

## Main declarations

* `Fourier.samarskiiIonkinFreq`, `Fourier.samarskiiIonkinP`, `Fourier.samarskiiIonkinQ`:
  harmonic frequencies `λ_k = 2 k π` and non-local boundary parameters `p = (1 - β) / (1 + β)`,
  `q = β / (1 + β)`, together with their algebraic relations.
* `Fourier.samarskiiIonkinPrimal`, `Fourier.samarskiiIonkinDual`, `Fourier.samarskiiIonkinCoeff`:
  the primal root-function system `{X_n}`, the biorthogonal dual system `{Y_n}`, and the
  expansion coefficients `c_n(v) = ∫_0^1 v(x) Y_n(x) dx`.
* `Fourier.samarskiiIonkinPrimal_zero_eq_beta_mul_one`,
  `Fourier.deriv_samarskiiIonkinPrimal_zero_eq_one`,
  `Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_zero`,
  `Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_add_one`,
  `Fourier.iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_succ`:
  non-local boundary conditions and root-vector differential equations.
* `Fourier.samarskiiIonkinPrimal_zero_half`,
  `Fourier.samarskiiIonkinPrimal_two_mul_add_one_half`,
  `Fourier.samarskiiIonkinPrimal_two_mul_succ_half`,
  `Fourier.integral_samarskiiIonkinPrimal_zero`,
  `Fourier.integral_samarskiiIonkinPrimal_succ`:
  midpoint evaluations at `x = 1 / 2` and integrals of primal modes over `[0, 1]`.
* `Fourier.integral_samarskiiIonkin_biorthogonal`,
  `Fourier.samarskiiIonkinCoeff_samarskiiIonkinPrimal`:
  biorthogonality `∫_0^1 X_m(x) Y_n(x) dx = δ_{m, n}`.
* `Fourier.ae_eq_zero_of_forall_samarskiiIonkinCoeff_eq_zero`,
  `Fourier.eq_zero_on_Icc_of_forall_samarskiiIonkinCoeff_eq_zero`:
  completeness (uniqueness of dual expansion) in `L²(0, 1)` and `C([0, 1])` under standard
  Lean axioms.

## References

* G. Yu. Mehdiyeva, Y. T. Mehraliyev, E. I. Azizbayov, *Nonlinear inverse problem for
  identifying a coefficient of the lowest term in hyperbolic equation with nonlocal conditions*,
  arXiv:2110.15578 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Set intervalIntegral
open scoped Interval Real

namespace Fourier

/-! ### 1. Frequencies and Non-Local Boundary Parameters -/

/-- The `k`-th angular frequency `λ_k = 2 k π` of the Samarskii--Ionkin system on `[0, 1]`. -/
def samarskiiIonkinFreq (k : ℕ) : ℝ := 2 * (k : ℝ) * Real.pi

lemma samarskiiIonkinFreq_def (k : ℕ) :
    samarskiiIonkinFreq k = 2 * (k : ℝ) * Real.pi := by rfl

@[simp, grind =]
lemma samarskiiIonkinFreq_zero : samarskiiIonkinFreq 0 = 0 := by
  simp [samarskiiIonkinFreq]

/-- Explicit formula for `samarskiiIonkinFreq (k + 1)`. -/
lemma samarskiiIonkinFreq_succ (k : ℕ) :
    samarskiiIonkinFreq (k + 1) = 2 * ((k : ℝ) + 1) * Real.pi := by
  simp [samarskiiIonkinFreq]

/-- Positive indices have strictly positive frequencies. -/
lemma samarskiiIonkinFreq_pos {k : ℕ} (hk : 0 < k) : 0 < samarskiiIonkinFreq k := by
  rw [samarskiiIonkinFreq_def]
  positivity

/-- Every shifted frequency `samarskiiIonkinFreq (k + 1)` is strictly positive. -/
lemma samarskiiIonkinFreq_succ_pos (k : ℕ) : 0 < samarskiiIonkinFreq (k + 1) :=
  samarskiiIonkinFreq_pos (Nat.succ_pos k)

/-- Nonzero indices have nonzero frequencies. -/
lemma samarskiiIonkinFreq_ne_zero {k : ℕ} (hk : k ≠ 0) : samarskiiIonkinFreq k ≠ 0 :=
  (samarskiiIonkinFreq_pos (Nat.pos_of_ne_zero hk)).ne'

/-- Every shifted frequency `samarskiiIonkinFreq (k + 1)` is nonzero. -/
lemma samarskiiIonkinFreq_succ_ne_zero (k : ℕ) : samarskiiIonkinFreq (k + 1) ≠ 0 :=
  (samarskiiIonkinFreq_succ_pos k).ne'

@[simp, grind =]
lemma cos_samarskiiIonkinFreq (k : ℕ) : Real.cos (samarskiiIonkinFreq k) = 1 := by
  have h : samarskiiIonkinFreq k = ((2 * k : ℕ) : ℝ) * Real.pi := by
    simp [samarskiiIonkinFreq, mul_assoc, mul_left_comm]
  rw [h, Real.cos_nat_mul_pi]
  simp [pow_mul]

@[simp, grind =]
lemma sin_samarskiiIonkinFreq (k : ℕ) : Real.sin (samarskiiIonkinFreq k) = 0 := by
  have h : samarskiiIonkinFreq k = ((2 * k : ℕ) : ℝ) * Real.pi := by
    simp [samarskiiIonkinFreq, mul_assoc, mul_left_comm]
  rw [h, Real.sin_nat_mul_pi]

@[simp, grind =]
lemma cos_samarskiiIonkinFreq_mul_half (k : ℕ) :
    Real.cos (samarskiiIonkinFreq k * 2⁻¹) = (-1 : ℝ) ^ k := by
  have h : samarskiiIonkinFreq k * 2⁻¹ = (k : ℝ) * Real.pi := by
    simp [samarskiiIonkinFreq]
    ring
  rw [h, Real.cos_nat_mul_pi]

@[simp, grind =]
lemma sin_samarskiiIonkinFreq_mul_half (k : ℕ) :
    Real.sin (samarskiiIonkinFreq k * 2⁻¹) = 0 := by
  have h : samarskiiIonkinFreq k * 2⁻¹ = (k : ℝ) * Real.pi := by
    simp [samarskiiIonkinFreq]
    ring
  rw [h, Real.sin_nat_mul_pi]

/-- The slope parameter `p(β) = (1 - β) / (1 + β)` of the Samarskii--Ionkin system. -/
def samarskiiIonkinP (β : ℝ) : ℝ := (1 - β) / (1 + β)

/-- The intercept parameter `q(β) = β / (1 + β)` of the Samarskii--Ionkin system. -/
def samarskiiIonkinQ (β : ℝ) : ℝ := β / (1 + β)

lemma samarskiiIonkinP_def (β : ℝ) : samarskiiIonkinP β = (1 - β) / (1 + β) := by rfl

lemma samarskiiIonkinQ_def (β : ℝ) : samarskiiIonkinQ β = β / (1 + β) := by rfl

@[simp, grind =]
lemma samarskiiIonkinP_zero : samarskiiIonkinP 0 = 1 := by
  simp [samarskiiIonkinP]

@[simp, grind =]
lemma samarskiiIonkinQ_zero : samarskiiIonkinQ 0 = 0 := by
  simp [samarskiiIonkinQ]

private lemma one_add_ne_zero_of_ne_neg_one {β : ℝ} (hβ : β ≠ -1) : 1 + β ≠ 0 := by
  intro h
  apply hβ
  linarith

/-- Fundamental normalization `p(β) + 2 q(β) = 1` for `β ≠ -1`. -/
lemma samarskiiIonkinP_add_two_mul_samarskiiIonkinQ {β : ℝ} (hβ : β ≠ -1) :
    samarskiiIonkinP β + 2 * samarskiiIonkinQ β = 1 := by
  have h1 : 1 + β ≠ 0 := one_add_ne_zero_of_ne_neg_one hβ
  simp only [samarskiiIonkinP_def, samarskiiIonkinQ_def]
  field_simp [h1]
  ring

/-- Dual boundary weight identity `1 - q(β) = p(β) + q(β)` for `β ≠ -1`. -/
lemma one_sub_samarskiiIonkinQ_eq_add {β : ℝ} (hβ : β ≠ -1) :
    1 - samarskiiIonkinQ β = samarskiiIonkinP β + samarskiiIonkinQ β := by
  linarith [samarskiiIonkinP_add_two_mul_samarskiiIonkinQ hβ]

/-- Boundary ratio `q(β) = β (p(β) + q(β))` for `β ≠ -1`. -/
lemma samarskiiIonkinQ_eq_beta_mul_add {β : ℝ} (hβ : β ≠ -1) :
    samarskiiIonkinQ β = β * (samarskiiIonkinP β + samarskiiIonkinQ β) := by
  have h1 : 1 + β ≠ 0 := one_add_ne_zero_of_ne_neg_one hβ
  simp only [samarskiiIonkinP_def, samarskiiIonkinQ_def]
  field_simp [h1]
  ring

/-- Midpoint identity `p(β) * (1 / 2) + q(β) = 1 / 2` for `β ≠ -1`. -/
lemma samarskiiIonkinP_mul_half_add_samarskiiIonkinQ {β : ℝ} (hβ : β ≠ -1) :
    samarskiiIonkinP β * (1 / 2) + samarskiiIonkinQ β = 1 / 2 := by
  linarith [samarskiiIonkinP_add_two_mul_samarskiiIonkinQ hβ]

/-- Non-degeneracy `p(β) ≠ 0` whenever `β ≠ 1` and `β ≠ -1`. -/
lemma samarskiiIonkinP_ne_zero {β : ℝ} (hβ1 : β ≠ 1) (hβ2 : β ≠ -1) :
    samarskiiIonkinP β ≠ 0 := by
  rw [samarskiiIonkinP_def]
  exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hβ1)) (one_add_ne_zero_of_ne_neg_one hβ2)

/-! ### 2. Primal and Dual Systems and Expansion Coefficients -/

/-- The primal Samarskii--Ionkin root-function system `{X_n}_{n ≥ 0}` on `[0, 1]`:
`X_0(x) = p x + q`, `X_{2k+1}(x) = (p x + q) cos(λ_{k+1} x)`, and
`X_{2(k+1)}(x) = sin(λ_{k+1} x)`. -/
def samarskiiIonkinPrimal (β : ℝ) : ℕ → ℝ → ℝ
  | 0, x => samarskiiIonkinP β * x + samarskiiIonkinQ β
  | n + 1, x =>
    if Even (n + 1) then
      Real.sin (samarskiiIonkinFreq ((n + 1) / 2) * x)
    else
      (samarskiiIonkinP β * x + samarskiiIonkinQ β) *
        Real.cos (samarskiiIonkinFreq ((n + 1) / 2 + 1) * x)

lemma samarskiiIonkinPrimal_def (β : ℝ) (n : ℕ) (x : ℝ) :
    samarskiiIonkinPrimal β n x =
      match n with
      | 0 => samarskiiIonkinP β * x + samarskiiIonkinQ β
      | m + 1 =>
        if Even (m + 1) then
          Real.sin (samarskiiIonkinFreq ((m + 1) / 2) * x)
        else
          (samarskiiIonkinP β * x + samarskiiIonkinQ β) *
            Real.cos (samarskiiIonkinFreq ((m + 1) / 2 + 1) * x) := by
  cases n <;> rfl

@[simp, grind =]
lemma samarskiiIonkinPrimal_zero (β x : ℝ) :
    samarskiiIonkinPrimal β 0 x = samarskiiIonkinP β * x + samarskiiIonkinQ β := by rfl

@[simp, grind =]
lemma samarskiiIonkinPrimal_two_mul_add_one (β : ℝ) (k : ℕ) (x : ℝ) :
    samarskiiIonkinPrimal β (2 * k + 1) x =
      (samarskiiIonkinP β * x + samarskiiIonkinQ β) *
        Real.cos (samarskiiIonkinFreq (k + 1) * x) := by
  have hodd : ¬ Even (2 * k + 1) := by simp
  have hdiv : (2 * k + 1) / 2 + 1 = k + 1 := by omega
  simp [samarskiiIonkinPrimal, hodd, hdiv]

@[simp, grind =]
lemma samarskiiIonkinPrimal_two_mul_add_two (β : ℝ) (k : ℕ) (x : ℝ) :
    samarskiiIonkinPrimal β (2 * k + 2) x = Real.sin (samarskiiIonkinFreq (k + 1) * x) := by
  have heven : Even (2 * k + 2) := ⟨k + 1, by omega⟩
  have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
  simp [samarskiiIonkinPrimal, heven, hdiv]

/-- Evaluation of `Fourier.samarskiiIonkinPrimal` at `2 * (k + 1)`. -/
lemma samarskiiIonkinPrimal_two_mul_succ (β : ℝ) (k : ℕ) (x : ℝ) :
    samarskiiIonkinPrimal β (2 * (k + 1)) x = Real.sin (samarskiiIonkinFreq (k + 1) * x) := by
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, samarskiiIonkinPrimal_two_mul_add_two]

/-- Evaluation of `Fourier.samarskiiIonkinPrimal` at `2 * k - 1` for `k ≥ 1`. -/
lemma samarskiiIonkinPrimal_two_mul_sub_one (β : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    samarskiiIonkinPrimal β (2 * k - 1) x =
      (samarskiiIonkinP β * x + samarskiiIonkinQ β) *
        Real.cos (samarskiiIonkinFreq k * x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, samarskiiIonkinPrimal_two_mul_add_one]

/-- Evaluation of `Fourier.samarskiiIonkinPrimal` at `2 * k` for `k ≥ 1`. -/
lemma samarskiiIonkinPrimal_two_mul (β : ℝ) {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    samarskiiIonkinPrimal β (2 * k) x = Real.sin (samarskiiIonkinFreq k * x) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact samarskiiIonkinPrimal_two_mul_succ β m x

/-- The biorthogonal dual Samarskii--Ionkin system `{Y_n}_{n ≥ 0}` on `[0, 1]`:
`Y_0(x) = 2`, `Y_{2k+1}(x) = 4 cos(λ_{k+1} x)`, and
`Y_{2(k+1)}(x) = 4 (1 - q - p x) sin(λ_{k+1} x)`. -/
def samarskiiIonkinDual (β : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 2
  | n + 1, x =>
    if Even (n + 1) then
      4 * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) *
        Real.sin (samarskiiIonkinFreq ((n + 1) / 2) * x)
    else
      4 * Real.cos (samarskiiIonkinFreq ((n + 1) / 2 + 1) * x)

lemma samarskiiIonkinDual_def (β : ℝ) (n : ℕ) (x : ℝ) :
    samarskiiIonkinDual β n x =
      match n with
      | 0 => 2
      | m + 1 =>
        if Even (m + 1) then
          4 * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) *
            Real.sin (samarskiiIonkinFreq ((m + 1) / 2) * x)
        else
          4 * Real.cos (samarskiiIonkinFreq ((m + 1) / 2 + 1) * x) := by
  cases n <;> rfl

@[simp, grind =]
lemma samarskiiIonkinDual_zero (β x : ℝ) : samarskiiIonkinDual β 0 x = 2 := by rfl

@[simp, grind =]
lemma samarskiiIonkinDual_two_mul_add_one (β : ℝ) (k : ℕ) (x : ℝ) :
    samarskiiIonkinDual β (2 * k + 1) x = 4 * Real.cos (samarskiiIonkinFreq (k + 1) * x) := by
  have hodd : ¬ Even (2 * k + 1) := by simp
  have hdiv : (2 * k + 1) / 2 + 1 = k + 1 := by omega
  simp [samarskiiIonkinDual, hodd, hdiv]

@[simp, grind =]
lemma samarskiiIonkinDual_two_mul_add_two (β : ℝ) (k : ℕ) (x : ℝ) :
    samarskiiIonkinDual β (2 * k + 2) x =
      4 * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) *
        Real.sin (samarskiiIonkinFreq (k + 1) * x) := by
  have heven : Even (2 * k + 2) := ⟨k + 1, by omega⟩
  have hdiv : (2 * k + 2) / 2 = k + 1 := by omega
  simp [samarskiiIonkinDual, heven, hdiv]

/-- Evaluation of `Fourier.samarskiiIonkinDual` at `2 * (k + 1)`. -/
lemma samarskiiIonkinDual_two_mul_succ (β : ℝ) (k : ℕ) (x : ℝ) :
    samarskiiIonkinDual β (2 * (k + 1)) x =
      4 * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) *
        Real.sin (samarskiiIonkinFreq (k + 1) * x) := by
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, samarskiiIonkinDual_two_mul_add_two]

/-- The `n`-th Samarskii--Ionkin expansion coefficient `c_n(v) = ∫_0^1 v(x) Y_n(x) dx`. -/
def samarskiiIonkinCoeff (β : ℝ) (v : ℝ → ℝ) (n : ℕ) : ℝ :=
  ∫ x in (0 : ℝ)..1, v x * samarskiiIonkinDual β n x

lemma samarskiiIonkinCoeff_def (β : ℝ) (v : ℝ → ℝ) (n : ℕ) :
    samarskiiIonkinCoeff β v n = ∫ x in (0 : ℝ)..1, v x * samarskiiIonkinDual β n x := by rfl

@[simp, grind =]
lemma samarskiiIonkinCoeff_zero (β : ℝ) (v : ℝ → ℝ) :
    samarskiiIonkinCoeff β v 0 = ∫ x in (0 : ℝ)..1, v x * 2 := by
  simp [samarskiiIonkinCoeff]

@[simp, grind =]
lemma samarskiiIonkinCoeff_two_mul_add_one (β : ℝ) (v : ℝ → ℝ) (k : ℕ) :
    samarskiiIonkinCoeff β v (2 * k + 1) =
      ∫ x in (0 : ℝ)..1, v x * (4 * Real.cos (samarskiiIonkinFreq (k + 1) * x)) := by
  simp [samarskiiIonkinCoeff]

@[simp, grind =]
lemma samarskiiIonkinCoeff_two_mul_add_two (β : ℝ) (v : ℝ → ℝ) (k : ℕ) :
    samarskiiIonkinCoeff β v (2 * k + 2) =
      ∫ x in (0 : ℝ)..1,
        v x * (4 * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) *
          Real.sin (samarskiiIonkinFreq (k + 1) * x)) := by
  simp [samarskiiIonkinCoeff]

/-- Evaluation of `Fourier.samarskiiIonkinCoeff` at `2 * (k + 1)`. -/
lemma samarskiiIonkinCoeff_two_mul_succ (β : ℝ) (v : ℝ → ℝ) (k : ℕ) :
    samarskiiIonkinCoeff β v (2 * (k + 1)) =
      ∫ x in (0 : ℝ)..1,
        v x * (4 * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) *
          Real.sin (samarskiiIonkinFreq (k + 1) * x)) := by
  rw [show 2 * (k + 1) = 2 * k + 2 by omega, samarskiiIonkinCoeff_two_mul_add_two]

/-- Two functions agreeing on `[0, 1]` have identical Samarskii--Ionkin expansion coefficients. -/
theorem samarskiiIonkinCoeff_congr_Icc {β : ℝ} {v₁ v₂ : ℝ → ℝ}
    (h : Set.EqOn v₁ v₂ (Set.Icc 0 1)) (n : ℕ) :
    samarskiiIonkinCoeff β v₁ n = samarskiiIonkinCoeff β v₂ n := by
  rw [samarskiiIonkinCoeff_def, samarskiiIonkinCoeff_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le zero_le_one] at hx
  rw [h hx]

/-! ### 3. Regularity, Derivatives, Non-Local Boundary Conditions, Midpoints, and Integrals -/

private lemma nat_cases_zero_odd_even (n : ℕ) :
    n = 0 ∨ (∃ k, n = 2 * k + 1) ∨ (∃ k, n = 2 * k + 2) := by
  rcases n with _ | m
  · exact Or.inl rfl
  · rcases Nat.even_or_odd (m + 1) with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine Or.inr (Or.inr ⟨r - 1, ?_⟩)
      omega
    · exact Or.inr (Or.inl ⟨r, hr⟩)

/-- Every primal Samarskii--Ionkin mode `X_n` is `C^m` smooth on `ℝ` for every `m`. -/
theorem contDiff_samarskiiIonkinPrimal (β : ℝ) (n : ℕ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (samarskiiIonkinPrimal β n) := by
  rcases nat_cases_zero_odd_even n with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : samarskiiIonkinPrimal β 0 = fun x ↦ samarskiiIonkinP β * x + samarskiiIonkinQ β := rfl
    rw [h]
    fun_prop
  · have h : samarskiiIonkinPrimal β (2 * k + 1) = fun x ↦
        (samarskiiIonkinP β * x + samarskiiIonkinQ β) *
          Real.cos (samarskiiIonkinFreq (k + 1) * x) :=
      funext (samarskiiIonkinPrimal_two_mul_add_one β k)
    rw [h]
    fun_prop
  · have h : samarskiiIonkinPrimal β (2 * k + 2) = fun x ↦
        Real.sin (samarskiiIonkinFreq (k + 1) * x) :=
      funext (samarskiiIonkinPrimal_two_mul_add_two β k)
    rw [h]
    fun_prop

/-- Every dual Samarskii--Ionkin mode `Y_n` is `C^m` smooth on `ℝ` for every `m`. -/
theorem contDiff_samarskiiIonkinDual (β : ℝ) (n : ℕ) (m : WithTop ℕ∞) :
    ContDiff ℝ m (samarskiiIonkinDual β n) := by
  rcases nat_cases_zero_odd_even n with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h : samarskiiIonkinDual β 0 = fun _ ↦ (2 : ℝ) := rfl
    rw [h]
    fun_prop
  · have h : samarskiiIonkinDual β (2 * k + 1) = fun x ↦
        4 * Real.cos (samarskiiIonkinFreq (k + 1) * x) :=
      funext (samarskiiIonkinDual_two_mul_add_one β k)
    rw [h]
    fun_prop
  · have h : samarskiiIonkinDual β (2 * k + 2) = fun x ↦
        4 * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) *
          Real.sin (samarskiiIonkinFreq (k + 1) * x) :=
      funext (samarskiiIonkinDual_two_mul_add_two β k)
    rw [h]
    fun_prop

private lemma hasDerivAt_affine (a b x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a * t + b) a x := by
  simpa using ((hasDerivAt_id x).const_mul a).add_const b

private lemma hasDerivAt_cos_mul (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (a * t)) (-a * Real.sin (a * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  convert hlin.cos using 1
  ring

private lemma hasDerivAt_sin_mul (a x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.sin (a * t)) (a * Real.cos (a * x)) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ a * t) a x := by
    simpa using (hasDerivAt_id x).const_mul a
  convert hlin.sin using 1
  ring

private lemma hasDerivAt_primal_zero (β x : ℝ) :
    HasDerivAt (samarskiiIonkinPrimal β 0) (samarskiiIonkinP β) x :=
  hasDerivAt_affine (samarskiiIonkinP β) (samarskiiIonkinQ β) x

private lemma hasDerivAt_primal_odd (β : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (samarskiiIonkinPrimal β (2 * k + 1))
      (samarskiiIonkinP β * Real.cos (samarskiiIonkinFreq (k + 1) * x) -
        (samarskiiIonkinP β * x + samarskiiIonkinQ β) * samarskiiIonkinFreq (k + 1) *
          Real.sin (samarskiiIonkinFreq (k + 1) * x)) x := by
  have hfun : samarskiiIonkinPrimal β (2 * k + 1) = fun t ↦
      (samarskiiIonkinP β * t + samarskiiIonkinQ β) *
        Real.cos (samarskiiIonkinFreq (k + 1) * t) :=
    funext (samarskiiIonkinPrimal_two_mul_add_one β k)
  rw [hfun]
  have ha := hasDerivAt_affine (samarskiiIonkinP β) (samarskiiIonkinQ β) x
  have hc := hasDerivAt_cos_mul (samarskiiIonkinFreq (k + 1)) x
  convert ha.mul hc using 1
  ring

private lemma hasDerivAt_primal_even (β : ℝ) (k : ℕ) (x : ℝ) :
    HasDerivAt (samarskiiIonkinPrimal β (2 * k + 2))
      (samarskiiIonkinFreq (k + 1) * Real.cos (samarskiiIonkinFreq (k + 1) * x)) x := by
  have hfun : samarskiiIonkinPrimal β (2 * k + 2) = fun t ↦
      Real.sin (samarskiiIonkinFreq (k + 1) * t) :=
    funext (samarskiiIonkinPrimal_two_mul_add_two β k)
  rw [hfun]
  exact hasDerivAt_sin_mul (samarskiiIonkinFreq (k + 1)) x

/-- First derivative of `X_0`. -/
theorem deriv_samarskiiIonkinPrimal_zero (β x : ℝ) :
    deriv (samarskiiIonkinPrimal β 0) x = samarskiiIonkinP β :=
  (hasDerivAt_primal_zero β x).deriv

/-- First derivative of `X_{2k+1}`. -/
theorem deriv_samarskiiIonkinPrimal_two_mul_add_one (β : ℝ) (k : ℕ) (x : ℝ) :
    deriv (samarskiiIonkinPrimal β (2 * k + 1)) x =
      samarskiiIonkinP β * Real.cos (samarskiiIonkinFreq (k + 1) * x) -
        (samarskiiIonkinP β * x + samarskiiIonkinQ β) * samarskiiIonkinFreq (k + 1) *
          Real.sin (samarskiiIonkinFreq (k + 1) * x) :=
  (hasDerivAt_primal_odd β k x).deriv

/-- First derivative of `X_{2(k+1)}`. -/
theorem deriv_samarskiiIonkinPrimal_two_mul_succ (β : ℝ) (k : ℕ) (x : ℝ) :
    deriv (samarskiiIonkinPrimal β (2 * (k + 1))) x =
      samarskiiIonkinFreq (k + 1) * Real.cos (samarskiiIonkinFreq (k + 1) * x) := by
  rw [show 2 * (k + 1) = 2 * k + 2 by omega]
  exact (hasDerivAt_primal_even β k x).deriv

/-- Every primal mode `X_n` satisfies the first non-local boundary condition
`X_n(0) = β X_n(1)` for `β ≠ -1`. -/
theorem samarskiiIonkinPrimal_zero_eq_beta_mul_one {β : ℝ} (hβ : β ≠ -1) (n : ℕ) :
    samarskiiIonkinPrimal β n 0 = β * samarskiiIonkinPrimal β n 1 := by
  rcases nat_cases_zero_odd_even n with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [samarskiiIonkinPrimal_zero, mul_zero, zero_add, mul_one]
    exact samarskiiIonkinQ_eq_beta_mul_add hβ
  · simp only [samarskiiIonkinPrimal_two_mul_add_one, mul_zero, zero_add, Real.cos_zero,
      mul_one, cos_samarskiiIonkinFreq]
    exact samarskiiIonkinQ_eq_beta_mul_add hβ
  · simp

/-- Every primal mode `X_n` satisfies the second (periodic derivative) boundary condition
`X_n'(0) = X_n'(1)`. -/
theorem deriv_samarskiiIonkinPrimal_zero_eq_one (β : ℝ) (n : ℕ) :
    deriv (samarskiiIonkinPrimal β n) 0 = deriv (samarskiiIonkinPrimal β n) 1 := by
  rcases nat_cases_zero_odd_even n with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp [deriv_samarskiiIonkinPrimal_zero]
  · simp [deriv_samarskiiIonkinPrimal_two_mul_add_one]
  · rw [show 2 * k + 2 = 2 * (k + 1) by omega]
    simp [deriv_samarskiiIonkinPrimal_two_mul_succ]

/-- Second derivative of `X_0`: `X_0''(x) = 0`. -/
theorem iteratedDeriv_two_samarskiiIonkinPrimal_zero (β x : ℝ) :
    iteratedDeriv 2 (samarskiiIonkinPrimal β 0) x = 0 := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hd : deriv (samarskiiIonkinPrimal β 0) = fun _ ↦ samarskiiIonkinP β :=
    funext (deriv_samarskiiIonkinPrimal_zero β)
  rw [hd]
  simp

/-- Second derivative of `X_{2k+1}`:
`X_{2k+1}''(x) = -λ_{k+1}^2 X_{2k+1}(x) - 2 p λ_{k+1} X_{2(k+1)}(x)`. -/
theorem iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_add_one (β : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv 2 (samarskiiIonkinPrimal β (2 * k + 1)) x =
      -(samarskiiIonkinFreq (k + 1)) ^ 2 * samarskiiIonkinPrimal β (2 * k + 1) x -
        2 * samarskiiIonkinP β * samarskiiIonkinFreq (k + 1) *
          samarskiiIonkinPrimal β (2 * (k + 1)) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hd : deriv (samarskiiIonkinPrimal β (2 * k + 1)) = fun t ↦
      samarskiiIonkinP β * Real.cos (samarskiiIonkinFreq (k + 1) * t) -
        (samarskiiIonkinP β * t + samarskiiIonkinQ β) * samarskiiIonkinFreq (k + 1) *
          Real.sin (samarskiiIonkinFreq (k + 1) * t) :=
    funext (deriv_samarskiiIonkinPrimal_two_mul_add_one β k)
  rw [hd]
  set lam := samarskiiIonkinFreq (k + 1)
  have h1 : HasDerivAt (fun t : ℝ ↦ samarskiiIonkinP β * Real.cos (lam * t))
      (samarskiiIonkinP β * (-lam * Real.sin (lam * x))) x :=
    (hasDerivAt_cos_mul lam x).const_mul (samarskiiIonkinP β)
  have h2a : HasDerivAt
      (fun t : ℝ ↦ (samarskiiIonkinP β * t + samarskiiIonkinQ β) * lam)
      (samarskiiIonkinP β * lam) x :=
    (hasDerivAt_affine (samarskiiIonkinP β) (samarskiiIonkinQ β) x).mul_const lam
  have h2b := hasDerivAt_sin_mul lam x
  have htot : HasDerivAt (fun t : ℝ ↦
      samarskiiIonkinP β * Real.cos (lam * t) -
        (samarskiiIonkinP β * t + samarskiiIonkinQ β) * lam * Real.sin (lam * t))
      (samarskiiIonkinP β * (-lam * Real.sin (lam * x)) -
        ((samarskiiIonkinP β * lam) * Real.sin (lam * x) +
          (samarskiiIonkinP β * x + samarskiiIonkinQ β) * lam * (lam * Real.cos (lam * x)))) x :=
    h1.sub (h2a.mul h2b)
  rw [htot.deriv, samarskiiIonkinPrimal_two_mul_add_one, samarskiiIonkinPrimal_two_mul_succ]
  dsimp only [lam]
  ring

/-- Second derivative of `X_{2(k+1)}`: `X_{2(k+1)}''(x) = -λ_{k+1}^2 X_{2(k+1)}(x)`. -/
theorem iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_succ (β : ℝ) (k : ℕ) (x : ℝ) :
    iteratedDeriv 2 (samarskiiIonkinPrimal β (2 * (k + 1))) x =
      -(samarskiiIonkinFreq (k + 1)) ^ 2 * samarskiiIonkinPrimal β (2 * (k + 1)) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]
  have hd : deriv (samarskiiIonkinPrimal β (2 * (k + 1))) = fun t ↦
      samarskiiIonkinFreq (k + 1) * Real.cos (samarskiiIonkinFreq (k + 1) * t) :=
    funext (deriv_samarskiiIonkinPrimal_two_mul_succ β k)
  rw [hd]
  set lam := samarskiiIonkinFreq (k + 1)
  have h1 : HasDerivAt (fun t : ℝ ↦ lam * Real.cos (lam * t))
      (lam * (-lam * Real.sin (lam * x))) x :=
    (hasDerivAt_cos_mul lam x).const_mul lam
  rw [h1.deriv, samarskiiIonkinPrimal_two_mul_succ]
  dsimp only [lam]
  ring

/-- Midpoint value `X_0(1 / 2) = 1 / 2` for `β ≠ -1`. -/
theorem samarskiiIonkinPrimal_zero_half {β : ℝ} (hβ : β ≠ -1) :
    samarskiiIonkinPrimal β 0 (1 / 2) = 1 / 2 := by
  rw [samarskiiIonkinPrimal_zero, samarskiiIonkinP_mul_half_add_samarskiiIonkinQ hβ]

/-- Midpoint value `X_{2k+1}(1 / 2) = (1 / 2) * (-1) ^ (k + 1)` for `β ≠ -1`. -/
theorem samarskiiIonkinPrimal_two_mul_add_one_half {β : ℝ} (hβ : β ≠ -1) (k : ℕ) :
    samarskiiIonkinPrimal β (2 * k + 1) (1 / 2) = (1 / 2) * (-1 : ℝ) ^ (k + 1) := by
  rw [samarskiiIonkinPrimal_two_mul_add_one, samarskiiIonkinP_mul_half_add_samarskiiIonkinQ hβ]
  simp

/-- Midpoint value `X_{2(k+1)}(1 / 2) = 0`. -/
theorem samarskiiIonkinPrimal_two_mul_succ_half (β : ℝ) (k : ℕ) :
    samarskiiIonkinPrimal β (2 * (k + 1)) (1 / 2) = 0 := by
  rw [samarskiiIonkinPrimal_two_mul_succ]
  simp

/-- Midpoint second derivative `X_0''(1 / 2) = 0`. -/
theorem iteratedDeriv_two_samarskiiIonkinPrimal_zero_half (β : ℝ) :
    iteratedDeriv 2 (samarskiiIonkinPrimal β 0) (1 / 2) = 0 :=
  iteratedDeriv_two_samarskiiIonkinPrimal_zero β (1 / 2)

/-- Midpoint second derivative `X_{2k+1}''(1 / 2) = -(1 / 2) * (-1) ^ (k + 1) * λ_{k+1}^2`
for `β ≠ -1`. -/
theorem iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_add_one_half {β : ℝ} (hβ : β ≠ -1)
    (k : ℕ) :
    iteratedDeriv 2 (samarskiiIonkinPrimal β (2 * k + 1)) (1 / 2) =
      -(1 / 2) * (-1 : ℝ) ^ (k + 1) * (samarskiiIonkinFreq (k + 1)) ^ 2 := by
  rw [iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_add_one,
    samarskiiIonkinPrimal_two_mul_add_one_half hβ,
    samarskiiIonkinPrimal_two_mul_succ_half]
  ring

/-- Midpoint second derivative `X_{2(k+1)}''(1 / 2) = 0`. -/
theorem iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_succ_half (β : ℝ) (k : ℕ) :
    iteratedDeriv 2 (samarskiiIonkinPrimal β (2 * (k + 1))) (1 / 2) = 0 := by
  rw [iteratedDeriv_two_samarskiiIonkinPrimal_two_mul_succ,
    samarskiiIonkinPrimal_two_mul_succ_half, mul_zero]

/-! ### 4. Harmonic Orthogonality, Primal Integrals, and Biorthogonality on `[0, 1]` -/

private lemma cos_two_pi_int_mul (m : ℤ) : Real.cos (2 * (m : ℝ) * Real.pi) = 1 := by
  have h : 2 * (m : ℝ) * Real.pi = 0 + (m : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_int_mul_two_pi, Real.cos_zero]

private lemma sin_two_pi_int_mul (m : ℤ) : Real.sin (2 * (m : ℝ) * Real.pi) = 0 := by
  have h : 2 * (m : ℝ) * Real.pi = 0 + (m : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.sin_add_int_mul_two_pi, Real.sin_zero]

private lemma integral_cos_two_pi_int_mul (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.cos (2 * (m : ℝ) * Real.pi * x) = if m = 0 then 1 else 0 := by
  split_ifs with hm
  · simp [hm]
  · have hc : 2 * (m : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm)) Real.pi_ne_zero
    have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.cos u) hc (a := 0) (b := 1)
    rw [mul_zero, mul_one, integral_cos, Real.sin_zero, sub_zero, sin_two_pi_int_mul,
      smul_zero] at h
    exact h

private lemma integral_sin_two_pi_int_mul (m : ℤ) :
    ∫ x in (0 : ℝ)..1, Real.sin (2 * (m : ℝ) * Real.pi * x) = 0 := by
  by_cases hm : m = 0
  · simp [hm]
  · have hc : 2 * (m : ℝ) * Real.pi ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Int.cast_ne_zero.mpr hm)) Real.pi_ne_zero
    have h := intervalIntegral.integral_comp_mul_left (fun u : ℝ ↦ Real.sin u) hc (a := 0) (b := 1)
    rw [mul_zero, mul_one, integral_sin, Real.cos_zero, cos_two_pi_int_mul, sub_self,
      smul_zero] at h
    exact h

private lemma integral_cos_freq_succ (k : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.cos (samarskiiIonkinFreq (k + 1) * x) = 0 := by
  have h : (fun x : ℝ ↦ Real.cos (samarskiiIonkinFreq (k + 1) * x)) =
      fun x ↦ Real.cos (2 * (((k + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x) := by
    ext x
    simp [samarskiiIonkinFreq]
  rw [h, integral_cos_two_pi_int_mul ((k + 1 : ℕ) : ℤ)]
  have hne : ((k + 1 : ℕ) : ℤ) ≠ 0 := by omega
  exact ite_eq_right_iff.mpr fun h0 ↦ absurd h0 hne

private lemma integral_sin_freq_succ (k : ℕ) :
    ∫ x in (0 : ℝ)..1, Real.sin (samarskiiIonkinFreq (k + 1) * x) = 0 := by
  have h : (fun x : ℝ ↦ Real.sin (samarskiiIonkinFreq (k + 1) * x)) =
      fun x ↦ Real.sin (2 * (((k + 1 : ℕ) : ℤ) : ℝ) * Real.pi * x) := by
    ext x
    simp [samarskiiIonkinFreq]
  rw [h, integral_sin_two_pi_int_mul ((k + 1 : ℕ) : ℤ)]

private lemma integral_id_mul_cos_freq_succ (k : ℕ) :
    ∫ x in (0 : ℝ)..1, x * Real.cos (samarskiiIonkinFreq (k + 1) * x) = 0 := by
  set lam := samarskiiIonkinFreq (k + 1)
  have hlam : lam ≠ 0 := samarskiiIonkinFreq_succ_ne_zero k
  have hu : ∀ x ∈ [[(0 : ℝ), 1]], HasDerivAt (fun t : ℝ ↦ t) 1 x := fun x _ ↦ hasDerivAt_id x
  have hv : ∀ x ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun t : ℝ ↦ Real.sin (lam * t) / lam) (Real.cos (lam * x)) x := by
    intro x _
    convert (hasDerivAt_sin_mul lam x).div_const lam using 1
    field_simp [hlam]
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv
    (continuous_const.intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ ↦ Real.cos (lam * x)).intervalIntegrable 0 1)
  have h1 : Real.sin (lam * 1) = 0 := by
    rw [mul_one]
    exact sin_samarskiiIonkinFreq (k + 1)
  have h0 : Real.sin (lam * 0) = 0 := by simp
  rw [h1, h0] at hibp
  simp only [one_mul, zero_div, mul_zero, sub_zero, zero_sub, intervalIntegral.integral_div] at hibp
  dsimp only [lam] at hibp
  rw [integral_sin_freq_succ k, zero_div, neg_zero] at hibp
  exact hibp

/-- The integral of the zero-index primal mode `X_0` over `[0, 1]` equals `1 / 2` for `β ≠ -1`. -/
theorem integral_samarskiiIonkinPrimal_zero {β : ℝ} (hβ : β ≠ -1) :
    ∫ x in (0 : ℝ)..1, samarskiiIonkinPrimal β 0 x = 1 / 2 := by
  simp only [samarskiiIonkinPrimal_zero]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x : ℝ ↦ samarskiiIonkinP β * x).intervalIntegrable 0 1)
    (continuous_const.intervalIntegrable 0 1),
    intervalIntegral.integral_const_mul, integral_id, intervalIntegral.integral_const]
  norm_num
  linarith [samarskiiIonkinP_add_two_mul_samarskiiIonkinQ hβ]

/-- Every positive-index primal mode `X_{n+1}` has zero integral over `[0, 1]`. -/
theorem integral_samarskiiIonkinPrimal_succ (β : ℝ) (n : ℕ) :
    ∫ x in (0 : ℝ)..1, samarskiiIonkinPrimal β (n + 1) x = 0 := by
  rcases Nat.even_or_odd (n + 1) with ⟨r, hr⟩ | ⟨k, hk⟩
  · have hn : n + 1 = 2 * (r - 1) + 2 := by omega
    rw [hn]
    simp only [samarskiiIonkinPrimal_two_mul_add_two]
    exact integral_sin_freq_succ (r - 1)
  · rw [hk]
    simp only [samarskiiIonkinPrimal_two_mul_add_one]
    have hsplit : (fun x : ℝ ↦
        (samarskiiIonkinP β * x + samarskiiIonkinQ β) *
          Real.cos (samarskiiIonkinFreq (k + 1) * x)) =
        fun x ↦ samarskiiIonkinP β * (x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) +
          samarskiiIonkinQ β * Real.cos (samarskiiIonkinFreq (k + 1) * x) := by
      ext x; ring
    rw [hsplit, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦ samarskiiIonkinP β *
        (x * Real.cos (samarskiiIonkinFreq (k + 1) * x))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun x : ℝ ↦ samarskiiIonkinQ β *
        Real.cos (samarskiiIonkinFreq (k + 1) * x)).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id_mul_cos_freq_succ, integral_cos_freq_succ]
    ring

private lemma freq_succ_int_add_eq (j k : ℕ) (x : ℝ) :
    2 * ((((j + 1 : ℤ) + (k + 1 : ℤ)) : ℤ) : ℝ) * Real.pi * x =
      samarskiiIonkinFreq (j + 1) * x + samarskiiIonkinFreq (k + 1) * x := by
  simp [samarskiiIonkinFreq]
  ring

private lemma freq_succ_int_sub_eq (j k : ℕ) (x : ℝ) :
    2 * ((((j + 1 : ℤ) - (k + 1 : ℤ)) : ℤ) : ℝ) * Real.pi * x =
      samarskiiIonkinFreq (j + 1) * x - samarskiiIonkinFreq (k + 1) * x := by
  simp [samarskiiIonkinFreq]
  ring

/-- Orthogonality of cosine modes `cos(λ_{j+1} x)` and `cos(λ_{k+1} x)` on `[0, 1]`. -/
theorem integral_cos_samarskiiIonkinFreq_succ_mul_cos (j k : ℕ) :
    ∫ x in (0 : ℝ)..1,
      Real.cos (samarskiiIonkinFreq (j + 1) * x) *
        Real.cos (samarskiiIonkinFreq (k + 1) * x) = if j = k then 1 / 2 else 0 := by
  set a : ℤ := (j + 1 : ℤ) + (k + 1 : ℤ)
  set s : ℤ := (j + 1 : ℤ) - (k + 1 : ℤ)
  have htrig : ∀ x : ℝ,
      Real.cos (samarskiiIonkinFreq (j + 1) * x) *
        Real.cos (samarskiiIonkinFreq (k + 1) * x) =
      (Real.cos (2 * (a : ℝ) * Real.pi * x) + Real.cos (2 * (s : ℝ) * Real.pi * x)) / 2 := by
    intro x
    rw [freq_succ_int_add_eq j k x, freq_succ_int_sub_eq j k x, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [htrig, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_add
    ((by fun_prop : Continuous fun x : ℝ ↦
      Real.cos (2 * (a : ℝ) * Real.pi * x)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ ↦
      Real.cos (2 * (s : ℝ) * Real.pi * x)).intervalIntegrable 0 1),
    integral_cos_two_pi_int_mul a, integral_cos_two_pi_int_mul s]
  have hadd : a ≠ 0 := by omega
  have hsub : (s = 0) ↔ j = k := by omega
  simp only [hadd, hsub, ↓reduceIte]
  split_ifs <;> ring

/-- Orthogonality of sine modes `sin(λ_{j+1} x)` and `sin(λ_{k+1} x)` on `[0, 1]`. -/
theorem integral_sin_samarskiiIonkinFreq_succ_mul_sin (j k : ℕ) :
    ∫ x in (0 : ℝ)..1,
      Real.sin (samarskiiIonkinFreq (j + 1) * x) *
        Real.sin (samarskiiIonkinFreq (k + 1) * x) = if j = k then 1 / 2 else 0 := by
  set a : ℤ := (j + 1 : ℤ) + (k + 1 : ℤ)
  set s : ℤ := (j + 1 : ℤ) - (k + 1 : ℤ)
  have htrig : ∀ x : ℝ,
      Real.sin (samarskiiIonkinFreq (j + 1) * x) *
        Real.sin (samarskiiIonkinFreq (k + 1) * x) =
      (Real.cos (2 * (s : ℝ) * Real.pi * x) - Real.cos (2 * (a : ℝ) * Real.pi * x)) / 2 := by
    intro x
    rw [freq_succ_int_add_eq j k x, freq_succ_int_sub_eq j k x, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [htrig, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun x : ℝ ↦
      Real.cos (2 * (s : ℝ) * Real.pi * x)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ ↦
      Real.cos (2 * (a : ℝ) * Real.pi * x)).intervalIntegrable 0 1),
    integral_cos_two_pi_int_mul s, integral_cos_two_pi_int_mul a]
  have hadd : a ≠ 0 := by omega
  have hsub : (s = 0) ↔ j = k := by omega
  simp only [hadd, hsub, ↓reduceIte]
  split_ifs <;> ring

/-- Cross-orthogonality of `cos(λ_{j+1} x)` and `sin(λ_{k+1} x)` on `[0, 1]`. -/
theorem integral_cos_samarskiiIonkinFreq_succ_mul_sin (j k : ℕ) :
    ∫ x in (0 : ℝ)..1,
      Real.cos (samarskiiIonkinFreq (j + 1) * x) *
        Real.sin (samarskiiIonkinFreq (k + 1) * x) = 0 := by
  set a : ℤ := (j + 1 : ℤ) + (k + 1 : ℤ)
  set s : ℤ := (j + 1 : ℤ) - (k + 1 : ℤ)
  have htrig : ∀ x : ℝ,
      Real.cos (samarskiiIonkinFreq (j + 1) * x) *
        Real.sin (samarskiiIonkinFreq (k + 1) * x) =
      (Real.sin (2 * (a : ℝ) * Real.pi * x) - Real.sin (2 * (s : ℝ) * Real.pi * x)) / 2 := by
    intro x
    rw [freq_succ_int_add_eq j k x, freq_succ_int_sub_eq j k x, Real.sin_add, Real.sin_sub]
    ring
  simp_rw [htrig, intervalIntegral.integral_div]
  rw [intervalIntegral.integral_sub
    ((by fun_prop : Continuous fun x : ℝ ↦
      Real.sin (2 * (a : ℝ) * Real.pi * x)).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun x : ℝ ↦
      Real.sin (2 * (s : ℝ) * Real.pi * x)).intervalIntegrable 0 1),
    integral_sin_two_pi_int_mul a, integral_sin_two_pi_int_mul s]
  simp

private lemma cos_two_pi_int_mul_one_sub (m : ℤ) (x : ℝ) :
    Real.cos (2 * (m : ℝ) * Real.pi * (1 - x)) = Real.cos (2 * (m : ℝ) * Real.pi * x) := by
  have h : 2 * (m : ℝ) * Real.pi * (1 - x) =
      2 * (m : ℝ) * Real.pi - 2 * (m : ℝ) * Real.pi * x := by ring
  rw [h, Real.cos_sub, cos_two_pi_int_mul, sin_two_pi_int_mul]
  ring

private lemma sin_two_pi_int_mul_one_sub (m : ℤ) (x : ℝ) :
    Real.sin (2 * (m : ℝ) * Real.pi * (1 - x)) = -Real.sin (2 * (m : ℝ) * Real.pi * x) := by
  have h : 2 * (m : ℝ) * Real.pi * (1 - x) =
      2 * (m : ℝ) * Real.pi - 2 * (m : ℝ) * Real.pi * x := by ring
  rw [h, Real.sin_sub, sin_two_pi_int_mul, cos_two_pi_int_mul]
  ring

private lemma cos_freq_succ_one_sub (k : ℕ) (x : ℝ) :
    Real.cos (samarskiiIonkinFreq (k + 1) * (1 - x)) =
      Real.cos (samarskiiIonkinFreq (k + 1) * x) := by
  have h : samarskiiIonkinFreq (k + 1) * (1 - x) =
      samarskiiIonkinFreq (k + 1) - samarskiiIonkinFreq (k + 1) * x := by ring
  rw [h, Real.cos_sub, cos_samarskiiIonkinFreq, sin_samarskiiIonkinFreq]
  ring

private lemma sin_freq_succ_one_sub (k : ℕ) (x : ℝ) :
    Real.sin (samarskiiIonkinFreq (k + 1) * (1 - x)) =
      -Real.sin (samarskiiIonkinFreq (k + 1) * x) := by
  have h : samarskiiIonkinFreq (k + 1) * (1 - x) =
      samarskiiIonkinFreq (k + 1) - samarskiiIonkinFreq (k + 1) * x := by ring
  rw [h, Real.sin_sub, sin_samarskiiIonkinFreq, cos_samarskiiIonkinFreq]
  ring

private lemma integral_one_sub_reflection (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..1, f (1 - x) = ∫ x in (0 : ℝ)..1, f x := by
  simp

private lemma integral_id_mul_even_symm {P : ℝ → ℝ} (hP_cont : Continuous P)
    (hP_symm : ∀ x, P (1 - x) = P x) :
    ∫ x in (0 : ℝ)..1, x * P x = (1 / 2) * ∫ x in (0 : ℝ)..1, P x := by
  have hrefl : ∫ x in (0 : ℝ)..1, (1 - x) * P x = ∫ x in (0 : ℝ)..1, x * P x := by
    have h1 := integral_one_sub_reflection (fun x ↦ x * P x)
    have hcongr : ∫ x in (0 : ℝ)..1, (1 - x) * P (1 - x) =
        ∫ x in (0 : ℝ)..1, (1 - x) * P x := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [hP_symm x]
    rw [← hcongr, h1]
  have hsum : (∫ x in (0 : ℝ)..1, (1 - x) * P x) + (∫ x in (0 : ℝ)..1, x * P x) =
      ∫ x in (0 : ℝ)..1, P x := by
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x ↦ (1 - x) * P x).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun x ↦ x * P x).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    ring
  linarith

private lemma integral_id_mul_cos_freq_succ_mul_cos (j k : ℕ) :
    ∫ x in (0 : ℝ)..1,
      x * (Real.cos (samarskiiIonkinFreq (j + 1) * x) *
        Real.cos (samarskiiIonkinFreq (k + 1) * x)) = if j = k then 1 / 4 else 0 := by
  rw [integral_id_mul_even_symm (by fun_prop) (fun x ↦ by simp [cos_freq_succ_one_sub]),
    integral_cos_samarskiiIonkinFreq_succ_mul_cos]
  split_ifs <;> ring

private lemma integral_id_mul_sin_freq_succ_mul_sin (j k : ℕ) :
    ∫ x in (0 : ℝ)..1,
      x * (Real.sin (samarskiiIonkinFreq (j + 1) * x) *
        Real.sin (samarskiiIonkinFreq (k + 1) * x)) = if j = k then 1 / 4 else 0 := by
  rw [integral_id_mul_even_symm (by fun_prop) (fun x ↦ by simp [sin_freq_succ_one_sub]),
    integral_sin_samarskiiIonkinFreq_succ_mul_sin]
  split_ifs <;> ring

private lemma integral_anti_symm_eq_zero {f : ℝ → ℝ} (hf : ∀ x, f (1 - x) = -f x) :
    ∫ x in (0 : ℝ)..1, f x = 0 := by
  have hrefl := integral_one_sub_reflection f
  have hneg : ∫ x in (0 : ℝ)..1, f (1 - x) = -(∫ x in (0 : ℝ)..1, f x) := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun x _ ↦ hf x
  linarith

private lemma integral_even_symm_mul_sin_freq_succ {g : ℝ → ℝ} (hg : ∀ x, g (1 - x) = g x)
    (k : ℕ) :
    ∫ x in (0 : ℝ)..1, g x * Real.sin (samarskiiIonkinFreq (k + 1) * x) = 0 :=
  integral_anti_symm_eq_zero fun x ↦ by
    rw [hg x, sin_freq_succ_one_sub]
    ring

private lemma dual_weight_one_sub {β : ℝ} (hβ : β ≠ -1) (x : ℝ) :
    1 - samarskiiIonkinQ β - samarskiiIonkinP β * (1 - x) =
      samarskiiIonkinP β * x + samarskiiIonkinQ β := by
  linarith [samarskiiIonkinP_add_two_mul_samarskiiIonkinQ hβ]

/-- **Biorthogonality of the Samarskii--Ionkin system on `[0, 1]`.** For every `β ≠ -1` and
`m, n : ℕ`, `∫_0^1 X_m(x) Y_n(x) dx = δ_{m, n}`. -/
theorem integral_samarskiiIonkin_biorthogonal {β : ℝ} (hβ : β ≠ -1) (m n : ℕ) :
    ∫ x in (0 : ℝ)..1, samarskiiIonkinPrimal β m x * samarskiiIonkinDual β n x =
      if m = n then 1 else 0 := by
  set p := samarskiiIonkinP β
  set q := samarskiiIonkinQ β
  have hpq : p + 2 * q = 1 := samarskiiIonkinP_add_two_mul_samarskiiIonkinQ hβ
  rcases nat_cases_zero_odd_even m with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
    rcases nat_cases_zero_odd_even n with rfl | ⟨k, rfl⟩ | ⟨k, rfl⟩
  · simp only [samarskiiIonkinPrimal_zero, samarskiiIonkinDual_zero, ↓reduceIte]
    have hrew : (fun x : ℝ ↦ (p * x + q) * 2) = fun x ↦ 2 * samarskiiIonkinPrimal β 0 x := by
      ext x; simp [samarskiiIonkinPrimal_zero, p, q]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_samarskiiIonkinPrimal_zero hβ]
    norm_num
  · simp only [samarskiiIonkinPrimal_zero, samarskiiIonkinDual_two_mul_add_one,
      Nat.zero_ne_add_one, ↓reduceIte]
    have hrew : (fun x : ℝ ↦ (p * x + q) * (4 * Real.cos (samarskiiIonkinFreq (k + 1) * x))) =
        fun x ↦ 4 * samarskiiIonkinPrimal β (2 * k + 1) x := by
      ext x; simp [samarskiiIonkinPrimal_two_mul_add_one, p, q]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_samarskiiIonkinPrimal_succ, mul_zero]
  · simp only [samarskiiIonkinPrimal_zero, samarskiiIonkinDual_two_mul_add_two,
      Nat.zero_ne_add_one, ↓reduceIte]
    have hrew : (fun x : ℝ ↦
        (p * x + q) * (4 * (1 - q - p * x) * Real.sin (samarskiiIonkinFreq (k + 1) * x))) =
        fun x ↦ (4 * (p * x + q) * (1 - q - p * x)) *
          Real.sin (samarskiiIonkinFreq (k + 1) * x) := by
      ext x; ring
    rw [hrew]
    refine integral_even_symm_mul_sin_freq_succ (fun x ↦ ?_) k
    have hw : 1 - q - p * (1 - x) = p * x + q := dual_weight_one_sub hβ x
    have hw' : p * (1 - x) + q = 1 - q - p * x := by linarith
    dsimp only [p, q] at hw hw' ⊢
    rw [hw, hw']
    ring
  · simp only [samarskiiIonkinPrimal_two_mul_add_one, samarskiiIonkinDual_zero,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    have hrew : (fun x : ℝ ↦ ((p * x + q) * Real.cos (samarskiiIonkinFreq (j + 1) * x)) * 2) =
        fun x ↦ 2 * samarskiiIonkinPrimal β (2 * j + 1) x := by
      ext x; simp [samarskiiIonkinPrimal_two_mul_add_one, p, q]; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_samarskiiIonkinPrimal_succ, mul_zero]
  · simp only [samarskiiIonkinPrimal_two_mul_add_one, samarskiiIonkinDual_two_mul_add_one]
    have hsplit : (fun x : ℝ ↦
        ((p * x + q) * Real.cos (samarskiiIonkinFreq (j + 1) * x)) *
          (4 * Real.cos (samarskiiIonkinFreq (k + 1) * x))) =
        fun x ↦ (4 * p) * (x * (Real.cos (samarskiiIonkinFreq (j + 1) * x) *
            Real.cos (samarskiiIonkinFreq (k + 1) * x))) +
          (4 * q) * (Real.cos (samarskiiIonkinFreq (j + 1) * x) *
            Real.cos (samarskiiIonkinFreq (k + 1) * x)) := by
      ext x; ring
    rw [hsplit, intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x : ℝ ↦
        (4 * p) * (x * (Real.cos (samarskiiIonkinFreq (j + 1) * x) *
          Real.cos (samarskiiIonkinFreq (k + 1) * x)))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun x : ℝ ↦
        (4 * q) * (Real.cos (samarskiiIonkinFreq (j + 1) * x) *
          Real.cos (samarskiiIonkinFreq (k + 1) * x))).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_id_mul_cos_freq_succ_mul_cos, integral_cos_samarskiiIonkinFreq_succ_mul_cos]
    have hidx : (2 * j + 1 = 2 * k + 1) ↔ j = k := by omega
    simp only [hidx]
    split_ifs <;> linarith
  · have hne : 2 * j + 1 ≠ 2 * k + 2 := by omega
    simp only [samarskiiIonkinPrimal_two_mul_add_one, samarskiiIonkinDual_two_mul_add_two,
      hne, ↓reduceIte]
    have hrew : (fun x : ℝ ↦
        ((p * x + q) * Real.cos (samarskiiIonkinFreq (j + 1) * x)) *
          (4 * (1 - q - p * x) * Real.sin (samarskiiIonkinFreq (k + 1) * x))) =
        fun x ↦ (4 * (p * x + q) * (1 - q - p * x) *
          Real.cos (samarskiiIonkinFreq (j + 1) * x)) *
          Real.sin (samarskiiIonkinFreq (k + 1) * x) := by
      ext x; ring
    rw [hrew]
    refine integral_even_symm_mul_sin_freq_succ (fun x ↦ ?_) k
    have hw : 1 - q - p * (1 - x) = p * x + q := dual_weight_one_sub hβ x
    have hw' : p * (1 - x) + q = 1 - q - p * x := by linarith
    dsimp only [p, q] at hw hw' ⊢
    rw [hw, hw', cos_freq_succ_one_sub]
    ring
  · simp only [samarskiiIonkinPrimal_two_mul_add_two, samarskiiIonkinDual_zero,
      Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]
    have hrew : (fun x : ℝ ↦ Real.sin (samarskiiIonkinFreq (j + 1) * x) * 2) =
        fun x ↦ 2 * Real.sin (samarskiiIonkinFreq (j + 1) * x) := by
      ext x; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_sin_freq_succ, mul_zero]
  · have hne : 2 * j + 2 ≠ 2 * k + 1 := by omega
    simp only [samarskiiIonkinPrimal_two_mul_add_two, samarskiiIonkinDual_two_mul_add_one,
      hne, ↓reduceIte]
    have hrew : (fun x : ℝ ↦
        Real.sin (samarskiiIonkinFreq (j + 1) * x) *
          (4 * Real.cos (samarskiiIonkinFreq (k + 1) * x))) =
        fun x ↦ 4 * (Real.cos (samarskiiIonkinFreq (k + 1) * x) *
          Real.sin (samarskiiIonkinFreq (j + 1) * x)) := by
      ext x; ring
    rw [hrew, intervalIntegral.integral_const_mul, integral_cos_samarskiiIonkinFreq_succ_mul_sin,
      mul_zero]
  · simp only [samarskiiIonkinPrimal_two_mul_add_two, samarskiiIonkinDual_two_mul_add_two]
    have hsplit : (fun x : ℝ ↦
        Real.sin (samarskiiIonkinFreq (j + 1) * x) *
          (4 * (1 - q - p * x) * Real.sin (samarskiiIonkinFreq (k + 1) * x))) =
        fun x ↦ (4 * (1 - q)) * (Real.sin (samarskiiIonkinFreq (j + 1) * x) *
            Real.sin (samarskiiIonkinFreq (k + 1) * x)) -
          (4 * p) * (x * (Real.sin (samarskiiIonkinFreq (j + 1) * x) *
            Real.sin (samarskiiIonkinFreq (k + 1) * x))) := by
      ext x; ring
    rw [hsplit, intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x : ℝ ↦
        (4 * (1 - q)) * (Real.sin (samarskiiIonkinFreq (j + 1) * x) *
          Real.sin (samarskiiIonkinFreq (k + 1) * x))).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun x : ℝ ↦
        (4 * p) * (x * (Real.sin (samarskiiIonkinFreq (j + 1) * x) *
          Real.sin (samarskiiIonkinFreq (k + 1) * x)))).intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      integral_sin_samarskiiIonkinFreq_succ_mul_sin, integral_id_mul_sin_freq_succ_mul_sin]
    have hidx : (2 * j + 2 = 2 * k + 2) ↔ j = k := by omega
    simp only [hidx]
    split_ifs <;> linarith

/-- The `n`-th Samarskii--Ionkin expansion coefficient of the `m`-th primal mode `X_m` is `δ_{m, n}`
whenever `β ≠ -1`. -/
theorem samarskiiIonkinCoeff_samarskiiIonkinPrimal {β : ℝ} (hβ : β ≠ -1) (m n : ℕ) :
    samarskiiIonkinCoeff β (samarskiiIonkinPrimal β m) n = if m = n then 1 else 0 :=
  integral_samarskiiIonkin_biorthogonal hβ m n

/-! ### 5. Completeness of the Dual System in `L²(0, 1)` and `C([0, 1])` -/

private lemma memLp_comp_one_sub {v : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Ioc (0 : ℝ) 1))) :
    MemLp (fun x : ℝ ↦ v (1 - x)) 2 (volume.restrict (Ioc (0 : ℝ) 1)) := by
  have hmp : MeasurePreserving (fun x : ℝ ↦ (1 : ℝ) - x) (volume.restrict (Ioc (0 : ℝ) 1))
      (volume.restrict (Ico (0 : ℝ) 1)) := by
    have h0 := ((volume : Measure ℝ).measurePreserving_sub_left (1 : ℝ)).restrict_preimage
      (measurableSet_Ico (a := (0 : ℝ)) (b := (1 : ℝ)))
    rwa [preimage_const_sub_Ico, sub_self, sub_zero] at h0
  have hv' : MemLp v 2 (volume.restrict (Ico (0 : ℝ) 1)) := by
    rwa [Measure.restrict_congr_set Ico_ae_eq_Ioc]
  exact hv'.comp_measurePreserving hmp

private lemma intervalIntegrable_of_memLp_Ioc {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1))) : IntervalIntegrable g volume 0 1 :=
  (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (hg.integrable one_le_two)

private lemma fourier_unit_eq_cos_sub_sin (m : ℤ) (x : ℝ) :
    AddCircle.fourier (-m) (x : AddCircle ((1 : ℝ) - 0)) =
      (Real.cos (2 * (m : ℝ) * Real.pi * x) : ℂ) -
        Complex.I * (Real.sin (2 * (m : ℝ) * Real.pi * x) : ℂ) := by
  rw [AddCircle.fourier_coe_apply]
  have harg : (2 : ℂ) * ↑Real.pi * Complex.I * ↑(-m) * ↑x / ↑((1 : ℝ) - 0) =
      ↑(-(2 * (m : ℝ) * Real.pi * x)) * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
    Real.cos_neg, Real.sin_neg]
  push_cast
  ring

private lemma fourierCoeffOn_unit_ofReal_eq_zero {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1))) (m : ℤ)
    (hcos : ∫ x in (0 : ℝ)..1, g x * Real.cos (2 * (m : ℝ) * Real.pi * x) = 0)
    (hsin : ∫ x in (0 : ℝ)..1, g x * Real.sin (2 * (m : ℝ) * Real.pi * x) = 0) :
    AddCircle.fourierCoeffOn zero_lt_one (fun x ↦ (g x : ℂ)) m = 0 := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [sub_zero, div_one, one_smul, smul_eq_mul]
  have hgc : IntervalIntegrable (fun x : ℝ ↦ (g x : ℂ)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (hg.ofReal.integrable one_le_two)
  have hrew : (fun x : ℝ ↦ AddCircle.fourier (-m) (x : AddCircle ((1 : ℝ) - 0)) * (g x : ℂ)) =
      fun x : ℝ ↦ ((g x * Real.cos (2 * (m : ℝ) * Real.pi * x) : ℝ) : ℂ) -
        Complex.I * ((g x * Real.sin (2 * (m : ℝ) * Real.pi * x) : ℝ) : ℂ) := by
    ext x
    rw [fourier_unit_eq_cos_sub_sin]
    push_cast
    ring
  have hcos_int : IntervalIntegrable
      (fun x : ℝ ↦ ((g x * Real.cos (2 * (m : ℝ) * Real.pi * x) : ℝ) : ℂ)) volume 0 1 := by
    have hr : (fun x : ℝ ↦ ((g x * Real.cos (2 * (m : ℝ) * Real.pi * x) : ℝ) : ℂ)) =
        fun x : ℝ ↦ (g x : ℂ) * (Real.cos (2 * (m : ℝ) * Real.pi * x) : ℂ) := by
      ext x; push_cast; rfl
    rw [hr]
    exact hgc.mul_continuousOn
      (by fun_prop : Continuous fun x : ℝ ↦
        (Real.cos (2 * (m : ℝ) * Real.pi * x) : ℂ)).continuousOn
  have hsin_int : IntervalIntegrable
      (fun x : ℝ ↦ Complex.I * ((g x * Real.sin (2 * (m : ℝ) * Real.pi * x) : ℝ) : ℂ))
      volume 0 1 := by
    have hr : (fun x : ℝ ↦ Complex.I * ((g x * Real.sin (2 * (m : ℝ) * Real.pi * x) : ℝ) : ℂ)) =
        fun x : ℝ ↦ (g x : ℂ) * (Complex.I * (Real.sin (2 * (m : ℝ) * Real.pi * x) : ℂ)) := by
      ext x; push_cast; ring
    rw [hr]
    exact hgc.mul_continuousOn
      (by fun_prop : Continuous fun x : ℝ ↦
        Complex.I * (Real.sin (2 * (m : ℝ) * Real.pi * x) : ℂ)).continuousOn
  rw [hrew, intervalIntegral.integral_sub hcos_int hsin_int, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal, hcos, hsin]
  simp

private lemma ae_eq_zero_of_even_symm {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1))) (hsymm : ∀ x, g (1 - x) = g x)
    (hmean : ∫ x in (0 : ℝ)..1, g x = 0)
    (hcos : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, g x * Real.cos (samarskiiIonkinFreq (k + 1) * x) = 0) :
    g =ᵐ[volume.restrict (Ioc 0 1)] 0 := by
  have hfc : ∀ m : ℤ, AddCircle.fourierCoeffOn zero_lt_one (fun x ↦ (g x : ℂ)) m = 0 := by
    intro m
    refine fourierCoeffOn_unit_ofReal_eq_zero hg m ?_ ?_
    · rcases m with k | k
      · rcases k with _ | k
        · simpa using hmean
        · have heq : (fun x : ℝ ↦
              g x * Real.cos (2 * ((Int.ofNat (k + 1) : ℤ) : ℝ) * Real.pi * x)) =
              fun x ↦ g x * Real.cos (samarskiiIonkinFreq (k + 1) * x) := by
            ext x; simp [samarskiiIonkinFreq, Int.ofNat_eq_natCast]
          rw [heq]
          exact hcos k
      · have heq : (fun x : ℝ ↦ g x * Real.cos (2 * ((Int.negSucc k : ℤ) : ℝ) * Real.pi * x)) =
            fun x ↦ g x * Real.cos (samarskiiIonkinFreq (k + 1) * x) := by
          ext x
          have harg : 2 * ((Int.negSucc k : ℤ) : ℝ) * Real.pi * x =
              -(samarskiiIonkinFreq (k + 1) * x) := by
            simp [samarskiiIonkinFreq]; ring
          rw [harg, Real.cos_neg]
        rw [heq]
        exact hcos k
    · exact integral_anti_symm_eq_zero fun x ↦ by
        rw [hsymm x, sin_two_pi_int_mul_one_sub]
        ring
  have hae := IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero
    (f := fun x : ℝ ↦ (g x : ℂ)) zero_lt_one (hg.ofReal.integrable one_le_two) hfc
  filter_upwards [hae] with x hx
  exact Complex.ofReal_eq_zero.mp hx

private lemma ae_eq_zero_of_odd_symm {g : ℝ → ℝ}
    (hg : MemLp g 2 (volume.restrict (Ioc 0 1))) (hsymm : ∀ x, g (1 - x) = -g x)
    (hsin : ∀ k : ℕ, ∫ x in (0 : ℝ)..1, g x * Real.sin (samarskiiIonkinFreq (k + 1) * x) = 0) :
    g =ᵐ[volume.restrict (Ioc 0 1)] 0 := by
  have hfc : ∀ m : ℤ, AddCircle.fourierCoeffOn zero_lt_one (fun x ↦ (g x : ℂ)) m = 0 := by
    intro m
    refine fourierCoeffOn_unit_ofReal_eq_zero hg m ?_ ?_
    · exact integral_anti_symm_eq_zero fun x ↦ by
        rw [hsymm x, cos_two_pi_int_mul_one_sub]
        ring
    · rcases m with k | k
      · rcases k with _ | k
        · simp
        · have heq : (fun x : ℝ ↦
              g x * Real.sin (2 * ((Int.ofNat (k + 1) : ℤ) : ℝ) * Real.pi * x)) =
              fun x ↦ g x * Real.sin (samarskiiIonkinFreq (k + 1) * x) := by
            ext x; simp [samarskiiIonkinFreq, Int.ofNat_eq_natCast]
          rw [heq]
          exact hsin k
      · have heq : (fun x : ℝ ↦ g x * Real.sin (2 * ((Int.negSucc k : ℤ) : ℝ) * Real.pi * x)) =
            fun x ↦ -(g x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) := by
          ext x
          have harg : 2 * ((Int.negSucc k : ℤ) : ℝ) * Real.pi * x =
              -(samarskiiIonkinFreq (k + 1) * x) := by
            simp [samarskiiIonkinFreq]; ring
          rw [harg, Real.sin_neg]
          ring
        rw [heq, intervalIntegral.integral_neg, hsin k, neg_zero]
  have hae := IntegrableOn.ae_eq_zero_of_forall_fourierCoeffOn_eq_zero
    (f := fun x : ℝ ↦ (g x : ℂ)) zero_lt_one (hg.ofReal.integrable one_le_two) hfc
  filter_upwards [hae] with x hx
  exact Complex.ofReal_eq_zero.mp hx

/-- **Completeness of the dual Samarskii--Ionkin system in `L²(0, 1)`.** For any `β ≠ -1` and
`v ∈ L²(0, 1]`, if `c_n(v) = 0` for every `n : ℕ`, then `v = 0` almost everywhere on `(0, 1]`. -/
theorem ae_eq_zero_of_forall_samarskiiIonkinCoeff_eq_zero {β : ℝ} (hβ : β ≠ -1) {v : ℝ → ℝ}
    (hv : MemLp v 2 (volume.restrict (Set.Ioc 0 1)))
    (h : ∀ n : ℕ, samarskiiIonkinCoeff β v n = 0) :
    v =ᵐ[volume.restrict (Set.Ioc 0 1)] 0 := by
  have hv_refl : MemLp (fun x ↦ v (1 - x)) 2 (volume.restrict (Ioc 0 1)) := memLp_comp_one_sub hv
  let vEven : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (v x + v (1 - x))
  let vOdd : ℝ → ℝ := fun x ↦ (1 / 2 : ℝ) * (v x - v (1 - x))
  have hvEven_lp : MemLp vEven 2 (volume.restrict (Ioc 0 1)) :=
    (hv.add hv_refl).const_mul (1 / 2 : ℝ)
  have hvOdd_lp : MemLp vOdd 2 (volume.restrict (Ioc 0 1)) :=
    (hv.sub hv_refl).const_mul (1 / 2 : ℝ)
  have hvi := intervalIntegrable_of_memLp_Ioc hv
  have hvi_refl := intervalIntegrable_of_memLp_Ioc hv_refl
  have hv0 : ∫ x in (0 : ℝ)..1, v x = 0 := by
    have hc0 := h 0
    rw [samarskiiIonkinCoeff_zero, intervalIntegral.integral_mul_const] at hc0
    linarith
  have hvEven_mean : ∫ x in (0 : ℝ)..1, vEven x = 0 := by
    dsimp only [vEven]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add hvi hvi_refl,
      integral_one_sub_reflection, hv0]
    norm_num
  have hvEven_cos : ∀ k : ℕ,
      ∫ x in (0 : ℝ)..1, vEven x * Real.cos (samarskiiIonkinFreq (k + 1) * x) = 0 := by
    intro k
    have hc1 := h (2 * k + 1)
    have hrew1 : samarskiiIonkinCoeff β v (2 * k + 1) =
        4 * ∫ x in (0 : ℝ)..1, v x * Real.cos (samarskiiIonkinFreq (k + 1) * x) := by
      rw [samarskiiIonkinCoeff_two_mul_add_one, ← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ ↦ by ring
    rw [hrew1] at hc1
    have hvc : ∫ x in (0 : ℝ)..1, v x * Real.cos (samarskiiIonkinFreq (k + 1) * x) = 0 := by
      linarith
    have hvc_refl :
        ∫ x in (0 : ℝ)..1, v (1 - x) * Real.cos (samarskiiIonkinFreq (k + 1) * x) = 0 := by
      have hcongr : ∫ x in (0 : ℝ)..1, v (1 - x) * Real.cos (samarskiiIonkinFreq (k + 1) * x) =
          ∫ x in (0 : ℝ)..1,
            v (1 - x) * Real.cos (samarskiiIonkinFreq (k + 1) * (1 - x)) := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [cos_freq_succ_one_sub]
      rw [hcongr, integral_one_sub_reflection (fun x ↦
        v x * Real.cos (samarskiiIonkinFreq (k + 1) * x)), hvc]
    have hsplit : (fun x : ℝ ↦ vEven x * Real.cos (samarskiiIonkinFreq (k + 1) * x)) =
        fun x ↦ (1 / 2 : ℝ) * (v x * Real.cos (samarskiiIonkinFreq (k + 1) * x) +
          v (1 - x) * Real.cos (samarskiiIonkinFreq (k + 1) * x)) := by
      ext x; dsimp only [vEven]; ring
    rw [hsplit, intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hvi.mul_continuousOn (by fun_prop : Continuous _).continuousOn)
      (hvi_refl.mul_continuousOn (by fun_prop : Continuous _).continuousOn),
      hvc, hvc_refl]
    norm_num
  have hvEven_symm : ∀ x : ℝ, vEven (1 - x) = vEven x := by
    intro x
    dsimp only [vEven]
    rw [show 1 - (1 - x) = x by ring]
    ring
  have hvOdd_symm : ∀ x : ℝ, vOdd (1 - x) = -vOdd x := by
    intro x
    dsimp only [vOdd]
    rw [show 1 - (1 - x) = x by ring]
    ring
  have hvEven_ae : vEven =ᵐ[volume.restrict (Ioc 0 1)] 0 :=
    ae_eq_zero_of_even_symm hvEven_lp hvEven_symm hvEven_mean hvEven_cos
  have hv_eq_odd : v =ᵐ[volume.restrict (Ioc 0 1)] vOdd := by
    filter_upwards [hvEven_ae] with x (hx : vEven x = 0)
    have hsum : v x = vEven x + vOdd x := by dsimp only [vEven, vOdd]; ring
    linarith
  have hvOdd_sin : ∀ k : ℕ,
      ∫ x in (0 : ℝ)..1, vOdd x * Real.sin (samarskiiIonkinFreq (k + 1) * x) = 0 := by
    intro k
    have hc2 : samarskiiIonkinCoeff β vOdd (2 * k + 2) = 0 := by
      rw [← h (2 * k + 2), samarskiiIonkinCoeff_def, samarskiiIonkinCoeff_def]
      refine (intervalIntegral.integral_congr_ae ?_).symm
      rw [uIoc_of_le zero_le_one, ← ae_restrict_iff' measurableSet_Ioc]
      filter_upwards [hv_eq_odd] with x hx
      rw [hx]
    rw [samarskiiIonkinCoeff_two_mul_add_two] at hc2
    have hvi_odd := intervalIntegrable_of_memLp_Ioc hvOdd_lp
    have hpq : samarskiiIonkinP β + 2 * samarskiiIonkinQ β = 1 :=
      samarskiiIonkinP_add_two_mul_samarskiiIonkinQ hβ
    have hsplit : (fun x : ℝ ↦
        vOdd x * (4 * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) *
          Real.sin (samarskiiIonkinFreq (k + 1) * x))) =
        fun x ↦ 2 * (vOdd x * Real.sin (samarskiiIonkinFreq (k + 1) * x)) +
          (vOdd x * (4 * samarskiiIonkinP β * (1 / 2 - x))) *
            Real.sin (samarskiiIonkinFreq (k + 1) * x) := by
      ext x
      have hw : 4 * (1 - samarskiiIonkinQ β - samarskiiIonkinP β * x) =
          2 + 4 * samarskiiIonkinP β * (1 / 2 - x) := by linarith
      rw [hw]
      ring
    rw [hsplit, intervalIntegral.integral_add
      ((hvi_odd.mul_continuousOn (by fun_prop : Continuous _).continuousOn).const_mul 2)
      (by
        have hrew2 : (fun x : ℝ ↦
            (vOdd x * (4 * samarskiiIonkinP β * (1 / 2 - x))) *
              Real.sin (samarskiiIonkinFreq (k + 1) * x)) =
            fun x ↦ vOdd x * ((4 * samarskiiIonkinP β * (1 / 2 - x)) *
              Real.sin (samarskiiIonkinFreq (k + 1) * x)) := by ext x; ring
        rw [hrew2]
        exact hvi_odd.mul_continuousOn (by fun_prop : Continuous _).continuousOn),
      intervalIntegral.integral_const_mul] at hc2
    have hsymm_zero : ∫ x in (0 : ℝ)..1,
        (vOdd x * (4 * samarskiiIonkinP β * (1 / 2 - x))) *
          Real.sin (samarskiiIonkinFreq (k + 1) * x) = 0 :=
      integral_even_symm_mul_sin_freq_succ (fun x ↦ by rw [hvOdd_symm x]; ring) k
    linarith
  have hvOdd_ae : vOdd =ᵐ[volume.restrict (Ioc 0 1)] 0 :=
    ae_eq_zero_of_odd_symm hvOdd_lp hvOdd_symm hvOdd_sin
  exact hv_eq_odd.trans hvOdd_ae

/-- **Completeness of the dual Samarskii--Ionkin system in `C([0, 1])`.** For any `β ≠ -1` and
continuous `v` on `[0, 1]`, if `c_n(v) = 0` for every `n : ℕ`, then `v(x) = 0` for all
`x ∈ [0, 1]`. -/
theorem eq_zero_on_Icc_of_forall_samarskiiIonkinCoeff_eq_zero {β : ℝ} (hβ : β ≠ -1) {v : ℝ → ℝ}
    (hv : ContinuousOn v (Set.Icc 0 1)) (h : ∀ n : ℕ, samarskiiIonkinCoeff β v n = 0) :
    ∀ x ∈ Set.Icc 0 1, v x = 0 := by
  have hlp : MemLp v 2 (volume.restrict (Set.Ioc 0 1)) :=
    hv.memLp_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self 2
  have hae_ioc := ae_eq_zero_of_forall_samarskiiIonkinCoeff_eq_zero hβ hlp h
  have hae_icc : v =ᵐ[volume.restrict (Set.Icc 0 1)] (0 : ℝ → ℝ) := by
    rwa [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
  exact Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hae_icc hv continuousOn_const

end Fourier
