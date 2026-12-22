module

public import PaperLib.Analysis.Fourier.FejerQuadrature
public import PaperLib.Analysis.Fourier.FejerSzaszBound

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.RingTheory.Polynomial.Chebyshev
import Mathlib.Tactic.Positivity

/-!
# Egerváry--Szász Extremal Polynomials and Uniqueness

This module defines the extremal Egerváry--Szász cosine polynomials and proves their exact
coefficient formulas, sum-of-squares factorization, nodal vanishing, and uniqueness for the
Fejér--Egerváry--Szász extremal problem:

1. **Extremal coefficients (`Real.egervarySzaszCoeff`)**: closed-form expressions
   `Real.egervarySzaszCoeff_zero`, `Real.egervarySzaszCoeff_of_lt`,
   `Real.egervarySzaszCoeff_eq_cos_add_sin`, `Real.egervarySzaszCoeff_eq_sub_sin`,
   `Real.egervarySzaszCoeff_one`, and strict positivity `Real.egervarySzaszCoeff_pos`.
2. **Extremal trigonometric polynomial (`Real.egervarySzaszPoly`)**: Fejér--Riesz squared-norm
   representation (`Real.egervarySzaszPoly_eq_norm_sq`), nonnegativity
   (`Real.egervarySzaszPoly_nonneg`), and vanishing at the interior Fejér nodes
   (`Real.egervarySzaszPoly_eq_zero_at_node`).
3. **Uniqueness**: `Real.eq_egervarySzaszCoeff_of_cos_eq`,
   `Real.eq_or_eq_neg_one_pow_egervarySzaszCoeff_of_abs_cos_eq`, and
   `Real.abs_eq_egervarySzaszCoeff_of_abs_cos_eq`.

## Main declarations

* `Real.egervarySzaszCoeff`, `Real.egervarySzaszCoeff_def`, `Real.egervarySzaszCoeff_zero`,
  `Real.egervarySzaszCoeff_of_lt`, `Real.egervarySzaszCoeff_one`, `Real.egervarySzaszCoeff_pos`,
  `Real.egervarySzaszCoeff_eq_cos_add_sin`, `Real.egervarySzaszCoeff_eq_sub_sin`.
* `Real.egervarySzaszPoly`, `Real.egervarySzaszPoly_def`, `Real.egervarySzaszPoly_eq_norm_sq`,
  `Real.egervarySzaszPoly_nonneg`, `Real.egervarySzaszPoly_eq_zero_at_node`.
* `Real.eq_egervarySzaszCoeff_of_cos_eq`,
  `Real.eq_or_eq_neg_one_pow_egervarySzaszCoeff_of_abs_cos_eq`,
  `Real.abs_eq_egervarySzaszCoeff_of_abs_cos_eq`.

## References

* Dmitriy Dmitrishin, Daniel Gray, Alexander Stokolos, Iryna Tarasenko, *An extremal problem for
  odd univalent polynomials*, arXiv:2208.02054 (2022) (source licensed under CC BY 4.0).
-/

public section

open Polynomial Polynomial.Chebyshev Finset

namespace Real

/-! ### Egerváry--Szász extremal coefficients -/

/-- The `k`-th Fourier cosine coefficient of the degree-`n` Egerváry--Szász extremal
polynomial. -/
noncomputable def egervarySzaszCoeff (n k : ℕ) : ℝ :=
  (2 / (n + 2 : ℝ)) * ∑ j ∈ Finset.range (n + 1 - k),
    Real.sin (((j : ℝ) + 1) * Real.pi / (n + 2 : ℝ)) *
      Real.sin (((j : ℝ) + k + 1) * Real.pi / (n + 2 : ℝ))

/-- Definitional formula for `Real.egervarySzaszCoeff`. -/
theorem egervarySzaszCoeff_def (n k : ℕ) :
    egervarySzaszCoeff n k =
      (2 / (n + 2 : ℝ)) * ∑ j ∈ Finset.range (n + 1 - k),
        Real.sin (((j : ℝ) + 1) * Real.pi / (n + 2 : ℝ)) *
          Real.sin (((j : ℝ) + k + 1) * Real.pi / (n + 2 : ℝ)) := by
  rfl

/-- Vanishing of `Real.egervarySzaszCoeff n k` for `n < k`. -/
@[simp]
theorem egervarySzaszCoeff_of_lt {n k : ℕ} (hk : n < k) :
    egervarySzaszCoeff n k = 0 := by
  rw [egervarySzaszCoeff_def, Nat.sub_eq_zero_of_le (by omega), Finset.range_zero,
    Finset.sum_empty, mul_zero]

/-- Constant-term normalization `Real.egervarySzaszCoeff n 0 = 1`. -/
@[simp]
theorem egervarySzaszCoeff_zero (n : ℕ) : egervarySzaszCoeff n 0 = 1 := by
  rw [egervarySzaszCoeff_def, Nat.sub_zero]
  let δ : ℝ := Real.pi / (n + 2 : ℝ)
  have hterm : ∀ j : ℕ,
      Real.sin (((j : ℝ) + 1) * Real.pi / (n + 2 : ℝ)) *
        Real.sin (((j : ℝ) + (0 : ℕ) + 1) * Real.pi / (n + 2 : ℝ)) =
      (1 - Real.cos (2 * (((j : ℝ) + 1) * δ))) / 2 := by
    intro j
    have hsq := Real.cos_two_mul_eq_one_sub (((j : ℝ) + 1) * δ)
    have harg : ((j : ℝ) + (0 : ℕ) + 1) * Real.pi / (n + 2 : ℝ) = ((j : ℝ) + 1) * δ := by
      dsimp [δ]
      simp [mul_div_assoc]
    rw [harg, show ((j : ℝ) + 1) * Real.pi / (n + 2 : ℝ) = ((j : ℝ) + 1) * δ by
      dsimp [δ]; ring]
    linarith
  have ha_ne : ∀ k : ℤ, 2 * δ ≠ k * (2 * Real.pi) := by
    intro k hk
    have hmul : (1 : ℝ) = (k : ℝ) * ((n : ℝ) + 2) := by
      have hden : (n : ℝ) + 2 ≠ 0 := by positivity
      dsimp [δ] at hk
      field_simp [Real.pi_ne_zero, hden] at hk
      linarith
    have hint : (1 : ℤ) = k * ((n : ℤ) + 2) := by
      exact_mod_cast hmul
    have hdvd : ((n : ℤ) + 2) ∣ 1 := ⟨k, by linarith⟩
    have hle := Int.le_of_dvd zero_lt_one hdvd
    omega
  have hsum_all := Real.sum_cos (n + 2) ha_ne 0
  have hsin_pi : Real.sin ((n + 2 : ℕ) * (2 * δ) / 2) = 0 := by
    have harg : ((n + 2 : ℕ) : ℝ) * (2 * δ) / 2 = Real.pi := by
      have hden : (n : ℝ) + 2 ≠ 0 := by positivity
      dsimp [δ]
      push_cast
      field_simp [hden]
    rw [harg, Real.sin_pi]
  rw [hsin_pi, zero_mul, zero_div] at hsum_all
  have hsplit : ∑ i ∈ Finset.range (n + 2), Real.cos ((2 * δ) * (i : ℝ) + 0) =
      Real.cos 0 + ∑ j ∈ Finset.range (n + 1), Real.cos (2 * (((j : ℝ) + 1) * δ)) := by
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 1
    push_cast
    ring
  have hcos_sum : ∑ j ∈ Finset.range (n + 1), Real.cos (2 * (((j : ℝ) + 1) * δ)) = -1 := by
    rw [hsplit, Real.cos_zero] at hsum_all
    linarith
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, hcos_sum]
  push_cast
  have hden : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [hden]
  ring

private lemma sin_pi_div_add_two_pos (n : ℕ) : 0 < Real.sin (Real.pi / (n + 2 : ℝ)) := by
  refine Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (by positivity)) ?_
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

/-- Closed-form cosine/sine-ratio formula for `Real.egervarySzaszCoeff n k` (`k ≤ n`). -/
theorem egervarySzaszCoeff_eq_cos_add_sin {n k : ℕ} (hk : k ≤ n) :
    egervarySzaszCoeff n k =
      (((n : ℝ) - (k : ℝ) + 1) * Real.cos ((k : ℝ) * Real.pi / (n + 2 : ℝ)) +
        Real.sin (((k : ℝ) + 1) * Real.pi / (n + 2 : ℝ)) /
          Real.sin (Real.pi / (n + 2 : ℝ))) / (n + 2 : ℝ) := by
  let δ : ℝ := Real.pi / (n + 2 : ℝ)
  have hsinδ : 0 < Real.sin δ := sin_pi_div_add_two_pos n
  have hterm : ∀ j : ℕ,
      Real.sin (((j : ℝ) + 1) * Real.pi / (n + 2 : ℝ)) *
        Real.sin (((j : ℝ) + k + 1) * Real.pi / (n + 2 : ℝ)) =
      (Real.cos ((k : ℝ) * δ) - Real.cos ((2 * (j : ℝ) + (k : ℝ) + 2) * δ)) / 2 := by
    intro j
    have h2 := Real.two_mul_sin_mul_sin (((j : ℝ) + k + 1) * δ) (((j : ℝ) + 1) * δ)
    have hsub : ((j : ℝ) + k + 1) * δ - ((j : ℝ) + 1) * δ = (k : ℝ) * δ := by ring
    have hadd : ((j : ℝ) + k + 1) * δ + ((j : ℝ) + 1) * δ =
        (2 * (j : ℝ) + (k : ℝ) + 2) * δ := by ring
    rw [hsub, hadd] at h2
    have h1 : ((j : ℝ) + 1) * Real.pi / (n + 2 : ℝ) = ((j : ℝ) + 1) * δ := by
      dsimp [δ]; ring
    have h2' : ((j : ℝ) + k + 1) * Real.pi / (n + 2 : ℝ) = ((j : ℝ) + k + 1) * δ := by
      dsimp [δ]; ring
    rw [h1, h2']
    linarith
  have htel : ∀ j : ℕ,
      2 * Real.sin δ * Real.cos ((2 * (j : ℝ) + (k : ℝ) + 2) * δ) =
        Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + (k : ℝ) + 1) * δ) -
          Real.sin ((2 * (j : ℝ) + (k : ℝ) + 1) * δ) := by
    intro j
    have h2 := Real.two_mul_sin_mul_cos δ ((2 * (j : ℝ) + (k : ℝ) + 2) * δ)
    have hsub : δ - (2 * (j : ℝ) + (k : ℝ) + 2) * δ =
        -((2 * (j : ℝ) + (k : ℝ) + 1) * δ) := by ring
    have hadd : δ + (2 * (j : ℝ) + (k : ℝ) + 2) * δ =
        (2 * ((j + 1 : ℕ) : ℝ) + (k : ℝ) + 1) * δ := by
      push_cast
      ring
    rw [hsub, Real.sin_neg, hadd] at h2
    linarith
  have hsum_cos :
      2 * Real.sin δ * ∑ j ∈ Finset.range (n + 1 - k),
        Real.cos ((2 * (j : ℝ) + (k : ℝ) + 2) * δ) =
      -2 * Real.sin (((k : ℝ) + 1) * δ) := by
    rw [Finset.mul_sum]
    simp_rw [htel]
    rw [Finset.sum_range_sub (fun j ↦ Real.sin ((2 * (j : ℝ) + (k : ℝ) + 1) * δ)) (n + 1 - k)]
    have hcast : (2 * ((n + 1 - k : ℕ) : ℝ) + (k : ℝ) + 1) * δ =
        2 * Real.pi - ((k : ℝ) + 1) * δ := by
      have hsub : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) + 1 - (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
      have hden : (n : ℝ) + 2 ≠ 0 := by positivity
      rw [hsub]
      dsimp [δ]
      field_simp [hden]
      ring
    rw [hcast, Real.sin_two_pi_sub]
    simp only [Nat.cast_zero, mul_zero, zero_add]
    ring
  have hcos_val :
      ∑ j ∈ Finset.range (n + 1 - k), Real.cos ((2 * (j : ℝ) + (k : ℝ) + 2) * δ) =
        -Real.sin (((k : ℝ) + 1) * δ) / Real.sin δ := by
    have hmul : (2 * Real.sin δ) *
        ∑ j ∈ Finset.range (n + 1 - k), Real.cos ((2 * (j : ℝ) + (k : ℝ) + 2) * δ) =
        (2 * Real.sin δ) * (-Real.sin (((k : ℝ) + 1) * δ) / Real.sin δ) := by
      rw [hsum_cos]
      field_simp [hsinδ.ne']
    exact mul_left_cancel₀ (mul_ne_zero two_ne_zero hsinδ.ne') hmul
  rw [egervarySzaszCoeff_def]
  simp_rw [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, hcos_val]
  have hsub : ((n + 1 - k : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    ring
  rw [hsub]
  have hargk : (k : ℝ) * Real.pi / (n + 2 : ℝ) = (k : ℝ) * δ := by dsimp [δ]; ring
  have hargk1 : ((k : ℝ) + 1) * Real.pi / (n + 2 : ℝ) = ((k : ℝ) + 1) * δ := by dsimp [δ]; ring
  rw [hargk, hargk1]
  dsimp only [δ]
  ring

/-- Sine-difference closed form for `Real.egervarySzaszCoeff n k` (`k ≤ n`). -/
theorem egervarySzaszCoeff_eq_sub_sin {n k : ℕ} (hk : k ≤ n) :
    egervarySzaszCoeff n k =
      (((n : ℝ) - (k : ℝ) + 3) * Real.sin (((k : ℝ) + 1) * Real.pi / (n + 2 : ℝ)) -
        ((n : ℝ) - (k : ℝ) + 1) * Real.sin (((k : ℝ) - 1) * Real.pi / (n + 2 : ℝ))) /
        (2 * (n + 2 : ℝ) * Real.sin (Real.pi / (n + 2 : ℝ))) := by
  rw [egervarySzaszCoeff_eq_cos_add_sin hk]
  let δ : ℝ := Real.pi / (n + 2 : ℝ)
  have hsinδ : Real.sin δ ≠ 0 := (sin_pi_div_add_two_pos n).ne'
  have hden : (n : ℝ) + 2 ≠ 0 := by positivity
  have h2 := Real.two_mul_sin_mul_cos δ ((k : ℝ) * δ)
  have hsub : δ - (k : ℝ) * δ = -(((k : ℝ) - 1) * δ) := by ring
  have hadd : δ + (k : ℝ) * δ = ((k : ℝ) + 1) * δ := by ring
  rw [hsub, Real.sin_neg, hadd] at h2
  have hprod : 2 * Real.cos ((k : ℝ) * δ) * Real.sin δ =
      Real.sin (((k : ℝ) + 1) * δ) - Real.sin (((k : ℝ) - 1) * δ) := by
    linarith
  have hargk : (k : ℝ) * Real.pi / (n + 2 : ℝ) = (k : ℝ) * δ := by dsimp [δ]; ring
  have hargk1 : ((k : ℝ) + 1) * Real.pi / (n + 2 : ℝ) = ((k : ℝ) + 1) * δ := by dsimp [δ]; ring
  have hargkm1 : ((k : ℝ) - 1) * Real.pi / (n + 2 : ℝ) = ((k : ℝ) - 1) * δ := by dsimp [δ]; ring
  have hpiδ : Real.pi / (n + 2 : ℝ) = δ := rfl
  rw [hargk, hargk1, hargkm1, hpiδ]
  rw [div_eq_div_iff hden (mul_ne_zero (mul_ne_zero two_ne_zero hden) hsinδ)]
  have hmul_sin :
      (((n : ℝ) - (k : ℝ) + 1) * Real.cos ((k : ℝ) * δ) +
          Real.sin (((k : ℝ) + 1) * δ) / Real.sin δ) *
        (2 * ((n : ℝ) + 2) * Real.sin δ) =
      ((n : ℝ) + 2) * (((n : ℝ) - (k : ℝ) + 1) * (2 * Real.cos ((k : ℝ) * δ) * Real.sin δ) +
        2 * Real.sin (((k : ℝ) + 1) * δ)) := by
    field_simp [hsinδ]
  rw [hmul_sin, hprod]
  ring

/-- First coefficient `Real.egervarySzaszCoeff n 1 = cos (π / (n + 2))` for `1 ≤ n`. -/
theorem egervarySzaszCoeff_one {n : ℕ} (hn : 1 ≤ n) :
    egervarySzaszCoeff n 1 = Real.cos (Real.pi / (n + 2 : ℝ)) := by
  rw [egervarySzaszCoeff_eq_sub_sin hn]
  simp only [Nat.cast_one, sub_self, zero_mul, zero_div, Real.sin_zero, mul_zero, sub_zero]
  have hsin : Real.sin (Real.pi / (n + 2 : ℝ)) ≠ 0 := (sin_pi_div_add_two_pos n).ne'
  have hden : (n : ℝ) + 2 ≠ 0 := by positivity
  have h2 : Real.sin (((1 : ℝ) + 1) * Real.pi / (n + 2 : ℝ)) =
      2 * Real.sin (Real.pi / (n + 2 : ℝ)) * Real.cos (Real.pi / (n + 2 : ℝ)) := by
    rw [show ((1 : ℝ) + 1) * Real.pi / (n + 2 : ℝ) = 2 * (Real.pi / (n + 2 : ℝ)) by ring,
      Real.sin_two_mul]
  rw [h2]
  field_simp [hsin, hden]
  ring

/-- Strict positivity of `Real.egervarySzaszCoeff n k` for `k ≤ n`. -/
theorem egervarySzaszCoeff_pos {n k : ℕ} (hk : k ≤ n) :
    0 < egervarySzaszCoeff n k := by
  rw [egervarySzaszCoeff_def]
  refine mul_pos (div_pos zero_lt_two (by positivity)) ?_
  refine Finset.sum_pos (fun j hj ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega)⟩
  rw [Finset.mem_range] at hj
  refine mul_pos (Real.sin_pos_of_pos_of_lt_pi ?_ ?_) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
  · exact div_pos (mul_pos (by positivity) Real.pi_pos) (by positivity)
  · rw [div_lt_iff₀ (by positivity)]
    have hjlt : (j : ℝ) + 1 < (n : ℝ) + 2 := by exact_mod_cast show j + 1 < n + 2 by omega
    nlinarith [Real.pi_pos]
  · exact div_pos (mul_pos (by positivity) Real.pi_pos) (by positivity)
  · rw [div_lt_iff₀ (by positivity)]
    have hjlt : (j : ℝ) + (k : ℝ) + 1 < (n : ℝ) + 2 := by
      exact_mod_cast show j + k + 1 < n + 2 by omega
    nlinarith [Real.pi_pos]

/-! ### Egerváry--Szász extremal polynomial -/

/-- The degree-`n` Egerváry--Szász extremal cosine polynomial. -/
noncomputable def egervarySzaszPoly (n : ℕ) (θ : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.Icc 1 n, egervarySzaszCoeff n k * Real.cos ((k : ℝ) * θ)

/-- Definitional formula for `Real.egervarySzaszPoly`. -/
theorem egervarySzaszPoly_def (n : ℕ) (θ : ℝ) :
    egervarySzaszPoly n θ =
      1 + 2 * ∑ k ∈ Finset.Icc 1 n, egervarySzaszCoeff n k * Real.cos ((k : ℝ) * θ) := by
  rfl

private lemma sum_square_diag_offdiag (m : ℕ) (F : ℕ → ℕ → ℝ)
    (hF : ∀ j l, F j l = F l j) :
    ∑ j ∈ Finset.range m, ∑ l ∈ Finset.range m, F j l =
      (∑ j ∈ Finset.range m, F j j) +
        2 * ∑ k ∈ Finset.Icc 1 (m - 1), ∑ j ∈ Finset.range (m - k), F j (j + k) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    simp_rw [Finset.sum_range_succ]
    rw [Finset.sum_add_distrib, ih]
    have hsym : ∑ j ∈ Finset.range m, F m j = ∑ j ∈ Finset.range m, F j m :=
      Finset.sum_congr rfl fun j _ ↦ hF m j
    rw [hsym]
    have hborder : ∑ j ∈ Finset.range m, F j m =
        ∑ k ∈ Finset.Icc 1 m, F (m - k) m := by
      refine Finset.sum_bij (fun j _ ↦ m - j) ?_ ?_ ?_ ?_
      · intro j hj
        rw [Finset.mem_range] at hj
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j1 hj1 j2 hj2 heq
        rw [Finset.mem_range] at hj1 hj2
        omega
      · intro k hk
        rw [Finset.mem_Icc] at hk
        refine ⟨m - k, Finset.mem_range.mpr (by omega), by omega⟩
      · intro j hj
        rw [Finset.mem_range] at hj
        congr 1
        omega
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have hsucc : m + 1 - 1 = m := by omega
    rw [hsucc, hborder]
    have hsplit : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hm_not : m ∉ Finset.Icc 1 (m - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]
      intro _
      omega
    have hjoin :
        (∑ k ∈ Finset.Icc 1 (m - 1), ∑ j ∈ Finset.range (m - k), F j (j + k)) +
          ∑ k ∈ Finset.Icc 1 m, F (m - k) m =
        ∑ k ∈ Finset.Icc 1 m, ∑ j ∈ Finset.range (m + 1 - k), F j (j + k) := by
      have hterm : ∀ k ∈ Finset.Icc 1 (m - 1),
          ∑ j ∈ Finset.range (m + 1 - k), F j (j + k) =
            (∑ j ∈ Finset.range (m - k), F j (j + k)) + F (m - k) m := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        rw [show m + 1 - k = (m - k) + 1 by omega, Finset.sum_range_succ,
          show (m - k) + k = m by omega]
      rw [hsplit, Finset.sum_insert hm_not, Finset.sum_insert hm_not, Finset.sum_congr rfl hterm,
        Finset.sum_add_distrib, show m + 1 - m = 1 by omega, Finset.range_one,
        Finset.sum_singleton, Nat.sub_self, zero_add]
      ring
    linarith [hjoin]

/-- Fejér--Riesz squared-norm representation of `Real.egervarySzaszPoly n θ`. -/
theorem egervarySzaszPoly_eq_norm_sq (n : ℕ) (θ : ℝ) :
    egervarySzaszPoly n θ = (2 / (n + 2 : ℝ)) *
      ‖∑ j ∈ Finset.range (n + 1),
        (Real.sin (((j : ℝ) + 1) * Real.pi / (n + 2 : ℝ)) : ℂ) *
          Complex.exp ((j : ℝ) * (θ : ℂ) * Complex.I)‖ ^ 2 := by
  let v : ℕ → ℝ := fun j ↦ Real.sin (((j : ℝ) + 1) * Real.pi / (n + 2 : ℝ))
  let Z : ℂ := ∑ j ∈ Finset.range (n + 1),
    (v j : ℂ) * Complex.exp ((j : ℝ) * (θ : ℂ) * Complex.I)
  have hZre : Z.re = ∑ j ∈ Finset.range (n + 1), v j * Real.cos ((j : ℝ) * θ) := by
    dsimp [Z]
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (j : ℂ) * (θ : ℂ) * Complex.I = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hZim : Z.im = ∑ j ∈ Finset.range (n + 1), v j * Real.sin ((j : ℝ) * θ) := by
    dsimp [Z]
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show (j : ℂ) * (θ : ℂ) * Complex.I = (((j : ℝ) * θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  let F : ℕ → ℕ → ℝ := fun j l ↦ v j * v l * Real.cos (((l : ℝ) - (j : ℝ)) * θ)
  have hFsym : ∀ j l, F j l = F l j := by
    intro j l
    dsimp [F]
    rw [show ((l : ℝ) - (j : ℝ)) * θ = -(((j : ℝ) - (l : ℝ)) * θ) by ring, Real.cos_neg]
    ring
  have hnorm : ‖Z‖ ^ 2 = ∑ j ∈ Finset.range (n + 1), ∑ l ∈ Finset.range (n + 1), F j l := by
    rw [Complex.sq_norm, Complex.normSq_apply, hZre, hZim, ← sq, ← sq, sq, sq,
      Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    dsimp [F]
    rw [sub_mul, Real.cos_sub]
    ring
  have hsplit := sum_square_diag_offdiag (n + 1) F hFsym
  rw [show n + 1 - 1 = n by omega] at hsplit
  have hdiag : (2 / (n + 2 : ℝ)) * ∑ j ∈ Finset.range (n + 1), F j j = 1 := by
    have hFj : ∀ j, F j j = v j * v j := fun j ↦ by
      dsimp [F]
      simp
    simp_rw [hFj]
    have hc0 := egervarySzaszCoeff_zero n
    rw [egervarySzaszCoeff_def, Nat.sub_zero] at hc0
    simpa [v] using hc0
  have hoff : (2 / (n + 2 : ℝ)) *
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1 - k), F j (j + k) =
      ∑ k ∈ Finset.Icc 1 n, egervarySzaszCoeff n k * Real.cos ((k : ℝ) * θ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hFjk : ∀ j, F j (j + k) = (v j * v (j + k)) * Real.cos ((k : ℝ) * θ) := by
      intro j
      dsimp [F]
      push_cast
      ring_nf
    simp_rw [hFjk, ← Finset.sum_mul, ← mul_assoc]
    congr 1
    rw [egervarySzaszCoeff_def]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [v]
    push_cast
    ring_nf
  rw [egervarySzaszPoly_def]
  change _ = (2 / ((n : ℝ) + 2)) * ‖Z‖ ^ 2
  rw [hnorm, hsplit, mul_add, hdiag, show (2 / ((n : ℝ) + 2)) * (2 *
      ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1 - k), F j (j + k)) =
      2 * ((2 / ((n : ℝ) + 2)) *
        ∑ k ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range (n + 1 - k), F j (j + k)) by ring, hoff]

/-- Nonnegativity of `Real.egervarySzaszPoly n θ` for all `n : ℕ` and `θ : ℝ`. -/
theorem egervarySzaszPoly_nonneg (n : ℕ) (θ : ℝ) : 0 ≤ egervarySzaszPoly n θ := by
  rw [egervarySzaszPoly_eq_norm_sq]
  positivity

private lemma fejer_quadrature_eq_zero_of_cos_eq {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℝ)
    (hnonneg : ∀ θ : ℝ, 0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * θ))
    (hc1 : c 1 = Real.cos (Real.pi / (n + 2 : ℝ))) :
    ∀ m ∈ Finset.Icc 1 n,
      1 + 2 * ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * fejerNode (n + 2) m) = 0 := by
  let f : ℝ → ℝ := fun θ ↦ 1 + 2 * ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * θ)
  have hsplit : Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have h1_not : (1 : ℕ) ∉ Finset.Icc 2 n := by simp
  have hquad : ∑ m ∈ Finset.range (n + 2), fejerWeight n m * f (fejerNode (n + 2) m) = 0 := by
    have hcos_sum :
        ∑ k ∈ Finset.Icc 1 n, c k * ∑ m ∈ Finset.range (n + 2),
          fejerWeight n m * Real.cos ((k : ℝ) * fejerNode (n + 2) m) =
        -((n + 2 : ℝ) / 2) := by
      rw [hsplit, Finset.sum_insert h1_not]
      have hrest :
          ∑ k ∈ Finset.Icc 2 n, c k * ∑ m ∈ Finset.range (n + 2),
            fejerWeight n m * Real.cos ((k : ℝ) * fejerNode (n + 2) m) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        rw [Finset.mem_Icc] at hk
        rw [sum_fejerWeight_mul_cos_eq_zero hn hk.1 hk.2, mul_zero]
      rw [hrest, add_zero, Nat.cast_one]
      simp_rw [one_mul, sum_fejerWeight_mul_cos_one hn, hc1]
      have hcos_ne : Real.cos (Real.pi / (n + 2 : ℝ)) ≠ 0 := by
        refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
        · have hden : (0 : ℝ) < (n + 2 : ℝ) := by positivity
          have hpos' : 0 < Real.pi / (n + 2 : ℝ) := div_pos Real.pi_pos hden
          linarith [Real.pi_pos, hpos']
        · rw [div_lt_div_iff_of_pos_left Real.pi_pos (by positivity) zero_lt_two]
          exact_mod_cast show 2 < n + 2 by omega
      field_simp [hcos_ne]
    dsimp [f]
    simp_rw [mul_add, mul_one, Finset.sum_add_distrib, sum_fejerWeight_eq hn, Finset.mul_sum]
    rw [Finset.sum_comm]
    have h2 : ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.range (n + 2),
        fejerWeight n m * (2 * (c k * Real.cos ((k : ℝ) * fejerNode (n + 2) m))) =
        2 * ∑ k ∈ Finset.Icc 1 n, c k * ∑ m ∈ Finset.range (n + 2),
          fejerWeight n m * Real.cos ((k : ℝ) * fejerNode (n + 2) m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ by ring
    rw [h2, hcos_sum]
    ring
  have hterm_zero : ∀ m ∈ Finset.range (n + 2),
      fejerWeight n m * f (fejerNode (n + 2) m) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun m _ ↦
      mul_nonneg (fejerWeight_nonneg hn m) (hnonneg _)).mp hquad
  intro m hm
  rw [Finset.mem_Icc] at hm
  have hwt := (fejerWeight_pos hn hm.1 hm.2).ne'
  have hz := hterm_zero m (Finset.mem_range.mpr (by omega))
  exact (mul_eq_zero.mp hz).resolve_left hwt

/-- Vanishing of `Real.egervarySzaszPoly n` at the `n` interior Fejér nodes `1 ≤ m ≤ n`. -/
theorem egervarySzaszPoly_eq_zero_at_node {n m : ℕ} (hn : 1 ≤ n) (hm1 : 1 ≤ m) (hmn : m ≤ n) :
    egervarySzaszPoly n (fejerNode (n + 2) m) = 0 := by
  rw [egervarySzaszPoly_def]
  exact fejer_quadrature_eq_zero_of_cos_eq hn (egervarySzaszCoeff n)
    (egervarySzaszPoly_nonneg n) (egervarySzaszCoeff_one hn) m (Finset.mem_Icc.mpr ⟨hm1, hmn⟩)

/-! ### Uniqueness of the extremal cosine polynomial -/

private noncomputable def cosPoly (n : ℕ) (c : ℕ → ℝ) : ℝ[X] :=
  1 + C 2 * ∑ k ∈ Finset.Icc 1 n, C (c k) * T ℝ k

private lemma cosPoly_eval_cos (n : ℕ) (c : ℕ → ℝ) (θ : ℝ) :
    (cosPoly n c).eval (Real.cos θ) =
      1 + 2 * ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * θ) := by
  dsimp [cosPoly]
  simp only [eval_add, eval_one, eval_mul, eval_C, eval_finsetSum, T_real_cos, Int.cast_natCast]

private lemma cosPoly_degree_le (n : ℕ) (c : ℕ → ℝ) : (cosPoly n c).degree ≤ (n : WithBot ℕ) := by
  dsimp [cosPoly]
  refine (degree_add_le _ _).trans (max_le
    ((degree_one_le (R := ℝ)).trans (WithBot.coe_le_coe.mpr (Nat.zero_le n))) ?_)
  refine (degree_mul_le _ _).trans ?_
  have hdeg2 : (C (2 : ℝ)).degree ≤ 0 := degree_C_le
  have hsum : (∑ k ∈ Finset.Icc 1 n, C (c k) * T ℝ k).degree ≤ (n : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
    rw [Finset.mem_Icc] at hk
    refine (degree_mul_le _ _).trans ?_
    have hck : (C (c k)).degree ≤ 0 := degree_C_le
    have hTk : (T ℝ k).degree = (k : WithBot ℕ) := by
      rw [degree_T, Int.natAbs_natCast]
    rw [hTk]
    have hk_le : (k : WithBot ℕ) ≤ (n : WithBot ℕ) := by exact_mod_cast hk.2
    calc
      (C (c k)).degree + (k : WithBot ℕ) ≤ 0 + (n : WithBot ℕ) := add_le_add hck hk_le
      _ = (n : WithBot ℕ) := zero_add _
  calc
    (C (2 : ℝ)).degree + (∑ k ∈ Finset.Icc 1 n, C (c k) * T ℝ k).degree
      ≤ 0 + (n : WithBot ℕ) := add_le_add hdeg2 hsum
    _ = (n : WithBot ℕ) := zero_add _

private lemma sum_cosPoly_eval_fejerNode (n : ℕ) (c : ℕ → ℝ) :
    ∑ m ∈ Finset.range (n + 2), (cosPoly n c).eval (Real.cos (fejerNode (n + 2) m)) =
      (n : ℝ) + 2 := by
  simp_rw [cosPoly_eval_cos, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hzero : ∑ k ∈ Finset.Icc 1 n,
      c k * ∑ m ∈ Finset.range (n + 2), Real.cos ((k : ℝ) * fejerNode (n + 2) m) = 0 := by
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_Icc] at hk
    have hk_sum := sum_cos_mul_fejerNode_eq_zero (M := n + 2) (k := k) (by
      intro hdvd
      have := Nat.le_of_dvd hk.1 hdvd
      omega)
    rw [hk_sum, mul_zero]
  have hinner : ∑ k ∈ Finset.Icc 1 n, ∑ m ∈ Finset.range (n + 2),
      c k * Real.cos ((k : ℝ) * fejerNode (n + 2) m) = 0 := by
    simp_rw [← Finset.mul_sum]
    exact hzero
  rw [hinner, mul_zero, add_zero]
  push_cast
  ring

private lemma sq_X_sub_C_dvd_of_isRoot_of_deriv {P : ℝ[X]} {a : ℝ}
    (h1 : P.IsRoot a) (h2 : (derivative P).IsRoot a) :
    (X - C a) ^ 2 ∣ P := by
  obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr h1
  have hd : derivative P = Q + (X - C a) * derivative Q := by
    rw [hPQ, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hQ : Q.IsRoot a := by
    have hev := congr_arg (fun g : ℝ[X] ↦ g.eval a) hd
    rw [Polynomial.IsRoot] at h2
    simp only [h2, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
      at hev
    exact hev.symm
  obtain ⟨R, hQR⟩ := Polynomial.dvd_iff_isRoot.mpr hQ
  refine ⟨R, ?_⟩
  rw [hPQ, hQR]
  ring

private noncomputable def canonicalExtremalFactor (n : ℕ) : ℝ[X] :=
  (if Even n then 1 else X + 1) *
    ∏ m ∈ Finset.Icc 1 (n / 2), (X - C (Real.cos (fejerNode (n + 2) m))) ^ 2

private lemma canonicalExtremalFactor_monic (n : ℕ) : (canonicalExtremalFactor n).Monic := by
  dsimp [canonicalExtremalFactor]
  refine Monic.mul ?_ (Polynomial.monic_prod_of_monic _ _ fun m _ ↦ ?_)
  · split_ifs
    · exact Polynomial.monic_one
    · exact Polynomial.monic_X_add_C 1
  · exact (Polynomial.monic_X_sub_C _).pow 2

private lemma canonicalExtremalFactor_natDegree (n : ℕ) :
    (canonicalExtremalFactor n).natDegree = n := by
  dsimp [canonicalExtremalFactor]
  have hleft : (if Even n then (1 : ℝ[X]) else X + 1).Monic := by
    split_ifs
    · exact Polynomial.monic_one
    · exact Polynomial.monic_X_add_C 1
  have hright : (∏ m ∈ Finset.Icc 1 (n / 2),
      (X - C (Real.cos (fejerNode (n + 2) m))) ^ 2).Monic :=
    Polynomial.monic_prod_of_monic _ _ fun m _ ↦ (Polynomial.monic_X_sub_C _).pow 2
  rw [Polynomial.natDegree_mul hleft.ne_zero hright.ne_zero]
  have hdeg_right : (∏ m ∈ Finset.Icc 1 (n / 2),
      (X - C (Real.cos (fejerNode (n + 2) m))) ^ 2).natDegree = 2 * (n / 2) := by
    have hne : ∀ m ∈ Finset.Icc 1 (n / 2),
        ((X - C (Real.cos (fejerNode (n + 2) m))) ^ 2 : ℝ[X]) ≠ 0 := fun m _ ↦
      ((Polynomial.monic_X_sub_C _).pow 2).ne_zero
    rw [Polynomial.natDegree_prod _ _ hne]
    have hterm : ∀ m ∈ Finset.Icc 1 (n / 2),
        ((X - C (Real.cos (fejerNode (n + 2) m))) ^ 2).natDegree = 2 := fun m _ ↦ by
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, smul_eq_mul]
    omega
  rw [hdeg_right]
  split_ifs with hev
  · rw [Polynomial.natDegree_one, zero_add]
    obtain ⟨r, rfl⟩ := hev
    omega
  · rw [show (X + 1 : ℝ[X]) = X + C 1 by rw [C_1], Polynomial.natDegree_X_add_C]
    have hodd : n % 2 = 1 := Nat.odd_iff.mp (Nat.not_even_iff_odd.mp hev)
    omega

private lemma canonicalExtremalFactor_dvd {n : ℕ} (hn : 1 ≤ n) {P : ℝ[X]}
    (hP_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ P.eval x)
    (hP_roots : ∀ m ∈ Finset.Icc 1 n, P.eval (Real.cos (fejerNode (n + 2) m)) = 0) :
    canonicalExtremalFactor n ∣ P := by
  let xNode : ℕ → ℝ := fun m ↦ Real.cos (fejerNode (n + 2) m)
  have hangle : ∀ m ∈ Finset.Icc 1 (n / 2), fejerNode (n + 2) m ∈ Set.Ioo 0 Real.pi := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    refine ⟨fejerNode_pos (by omega) m, ?_⟩
    rw [fejerNode_def, div_lt_iff₀ (by positivity)]
    have hle : (2 * (m : ℝ) + 1) < ((n + 2 : ℕ) : ℝ) := by
      exact_mod_cast show 2 * m + 1 < n + 2 by omega
    nlinarith [Real.pi_pos]
  have hx_Ioo : ∀ m ∈ Finset.Icc 1 (n / 2), xNode m ∈ Set.Ioo (-1 : ℝ) 1 := by
    intro m hm
    have ha := hangle m hm
    refine ⟨?_, ?_⟩
    · rw [← Real.cos_pi]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi ha.1.le le_rfl ha.2
    · rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl ha.2.le ha.1
  have hx_inj : Set.InjOn xNode (Finset.Icc 1 (n / 2)) := by
    intro m1 hm1 m2 hm2 heq
    have ha1 := hangle m1 hm1
    have ha2 := hangle m2 hm2
    have hnod := Real.injOn_cos ⟨ha1.1.le, ha1.2.le⟩ ⟨ha2.1.le, ha2.2.le⟩ heq
    rw [fejerNode_def, fejerNode_def] at hnod
    have hden : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    have hmul : (2 * (m1 : ℝ) + 1) * Real.pi = (2 * (m2 : ℝ) + 1) * Real.pi :=
      (div_left_inj₀ hden).mp hnod
    have hlin : 2 * (m1 : ℝ) + 1 = 2 * (m2 : ℝ) + 1 := (mul_left_inj' Real.pi_ne_zero).mp hmul
    have hm_eq : (m1 : ℝ) = (m2 : ℝ) := by linarith
    exact Nat.cast_injective hm_eq
  have hsq_dvd : ∀ m ∈ Finset.Icc 1 (n / 2), (X - C (xNode m)) ^ 2 ∣ P := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    have hm_n : m ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨hm.1, by omega⟩
    have hroot : P.IsRoot (xNode m) := hP_roots m hm_n
    have hx_mem := hx_Ioo m (Finset.mem_Icc.mpr hm)
    have hloc : IsLocalMin P.eval (xNode m) := by
      refine eventually_nhds_iff.mpr ⟨Set.Ioo (-1 : ℝ) 1, fun y hy ↦ ?_, isOpen_Ioo, hx_mem⟩
      dsimp only
      rw [hroot]
      exact hP_nonneg y ⟨hy.1.le, hy.2.le⟩
    have hderiv : (derivative P).IsRoot (xNode m) := by
      rw [Polynomial.IsRoot, ← Polynomial.deriv]
      exact hloc.deriv_eq_zero
    exact sq_X_sub_C_dvd_of_isRoot_of_deriv hroot hderiv
  have hprod_dvd : (∏ m ∈ Finset.Icc 1 (n / 2), (X - C (xNode m)) ^ 2) ∣ P := by
    refine Finset.prod_dvd_of_coprime ?_ hsq_dvd
    intro m1 hm1 m2 hm2 hne
    have hne_x : xNode m1 ≠ xNode m2 := fun heq ↦ hne (hx_inj hm1 hm2 heq)
    have hcop : IsCoprime (X - C (xNode m1)) (X - C (xNode m2)) :=
      Polynomial.isCoprime_X_sub_C_of_isUnit_sub
        (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_x))
    exact hcop.pow
  dsimp [canonicalExtremalFactor]
  split_ifs with hev
  · rwa [one_mul]
  · have hodd_node : n / 2 + 1 ∈ Finset.Icc 1 n := by
      rw [Finset.mem_Icc]
      omega
    have hnode_pi : fejerNode (n + 2) (n / 2 + 1) = Real.pi := by
      rw [fejerNode_def]
      have hnum : 2 * ((n / 2 + 1 : ℕ) : ℝ) + 1 = (n + 2 : ℕ) := by
        have hodd : n % 2 = 1 := Nat.not_even_iff_odd.mp hev |> Nat.odd_iff.mp
        exact_mod_cast show 2 * (n / 2 + 1) + 1 = n + 2 by omega
      have hden : ((n + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      rw [hnum, mul_div_cancel_left₀ _ hden]
    have hroot_neg_one : (X + 1 : ℝ[X]) ∣ P := by
      have hrt : P.IsRoot (-1) := by
        rw [Polynomial.IsRoot, ← Real.cos_pi, ← hnode_pi]
        exact hP_roots (n / 2 + 1) hodd_node
      have hdvd := Polynomial.dvd_iff_isRoot.mpr hrt
      rwa [map_neg, map_one, sub_neg_eq_add] at hdvd
    have hcop_all : IsCoprime (X + 1 : ℝ[X])
        (∏ m ∈ Finset.Icc 1 (n / 2), (X - C (xNode m)) ^ 2) := by
      refine IsCoprime.prod_right fun m hm ↦ ?_
      have hne_neg : (-1 : ℝ) ≠ xNode m := (hx_Ioo m hm).1.ne
      have hcop : IsCoprime (X - C (-1 : ℝ)) (X - C (xNode m)) :=
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub
          (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_neg))
      rw [map_neg, map_one, sub_neg_eq_add] at hcop
      exact hcop.pow_right
    exact hcop_all.mul_dvd hroot_neg_one hprod_dvd

private lemma cosPoly_eq_const_mul_canonical {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℝ)
    (hnonneg : ∀ θ : ℝ, 0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * θ))
    (hc1 : c 1 = Real.cos (Real.pi / (n + 2 : ℝ))) :
    ∃ α : ℝ, cosPoly n c = C α * canonicalExtremalFactor n := by
  have hP_nonneg : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ (cosPoly n c).eval x := by
    intro x hx
    rw [← Real.cos_arccos hx.1 hx.2, cosPoly_eval_cos]
    exact hnonneg (Real.arccos x)
  have hP_roots : ∀ m ∈ Finset.Icc 1 n,
      (cosPoly n c).eval (Real.cos (fejerNode (n + 2) m)) = 0 := by
    intro m hm
    rw [cosPoly_eval_cos]
    exact fejer_quadrature_eq_zero_of_cos_eq hn c hnonneg hc1 m hm
  obtain ⟨R, hPR⟩ := canonicalExtremalFactor_dvd hn hP_nonneg hP_roots
  have hP_ne : cosPoly n c ≠ 0 := by
    intro h0
    have hsum := sum_cosPoly_eval_fejerNode n c
    rw [h0] at hsum
    simp only [eval_zero, Finset.sum_const_zero] at hsum
    linarith
  have hQ_ne : canonicalExtremalFactor n ≠ 0 := (canonicalExtremalFactor_monic n).ne_zero
  have hR_ne : R ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hPR
    exact hP_ne hPR
  have hP_deg : (cosPoly n c).natDegree ≤ n := by
    exact Polynomial.natDegree_le_of_degree_le (cosPoly_degree_le n c)
  have hR_deg : R.natDegree = 0 := by
    have hmul := Polynomial.natDegree_mul hQ_ne hR_ne
    rw [← hPR, canonicalExtremalFactor_natDegree] at hmul
    omega
  refine ⟨R.coeff 0, ?_⟩
  rw [Polynomial.eq_C_of_natDegree_eq_zero hR_deg] at hPR
  rw [hPR, mul_comm]

private lemma sum_C_mul_T_eq_zero_iff (n : ℕ) (d : ℕ → ℝ) :
    (∑ k ∈ Finset.range (n + 1), C (d k) * T ℝ k = 0) → ∀ k ≤ n, d k = 0 := by
  induction n with
  | zero =>
    intro h k hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [zero_add, Finset.range_one, Finset.sum_singleton] at h
    simpa using congr_arg (fun g : ℝ[X] ↦ g.coeff 0) h
  | succ n ih =>
    intro h
    have hdn : d (n + 1) = 0 := by
      by_contra hne
      rw [Finset.sum_range_succ] at h
      have heq : C (d (n + 1)) * T ℝ (n + 1) =
          -∑ k ∈ Finset.range (n + 1), C (d k) * T ℝ k := eq_neg_of_add_eq_zero_right h
      have hdeg_lhs : (C (d (n + 1)) * T ℝ (n + 1)).degree = ((n + 1 : ℕ) : WithBot ℕ) := by
        rw [Polynomial.degree_C_mul hne, degree_T]
        have hnat : ((n : ℤ) + 1).natAbs = n + 1 := by omega
        push_cast
        rw [show ((n : ℤ) + 1) = (n + 1 : ℤ) by rfl, hnat]
        rfl
      have hdeg_rhs : (-∑ k ∈ Finset.range (n + 1), C (d k) * T ℝ k).degree ≤ (n : WithBot ℕ) := by
        rw [Polynomial.degree_neg]
        refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun k hk ↦ ?_)
        rw [Finset.mem_range] at hk
        refine (degree_mul_le _ _).trans ?_
        have hck : (C (d k)).degree ≤ 0 := degree_C_le
        have hTk : (T ℝ k).degree = (k : WithBot ℕ) := by rw [degree_T, Int.natAbs_natCast]
        rw [hTk]
        have hk_le : (k : WithBot ℕ) ≤ (n : WithBot ℕ) := by exact_mod_cast Nat.le_of_lt_succ hk
        calc
          (C (d k)).degree + (k : WithBot ℕ) ≤ 0 + (n : WithBot ℕ) := add_le_add hck hk_le
          _ = (n : WithBot ℕ) := zero_add _
      rw [heq] at hdeg_lhs
      rw [hdeg_lhs] at hdeg_rhs
      have hcontr : n + 1 ≤ n := by exact_mod_cast hdeg_rhs
      omega
    rw [Finset.sum_range_succ, hdn, map_zero, zero_mul, add_zero] at h
    intro k hk
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact hdn
    · exact ih h k (Nat.lt_succ_iff.mp hlt)

/-- Uniqueness of the extremal cosine polynomial in the Fejér--Egerváry--Szász theorem: if
`1 ≤ n`, `1 + 2 ∑_{k=1}^n c_k cos(kθ) ≥ 0` everywhere, and `c_1 = cos (π / (n + 2))`, then
`c_k = egervarySzaszCoeff n k` for all `1 ≤ k ≤ n`. -/
theorem eq_egervarySzaszCoeff_of_cos_eq {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℝ)
    (hnonneg : ∀ θ : ℝ, 0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * θ))
    (hc1 : c 1 = Real.cos (Real.pi / (n + 2 : ℝ))) :
    ∀ k ∈ Finset.Icc 1 n, c k = egervarySzaszCoeff n k := by
  obtain ⟨α, hPc⟩ := cosPoly_eq_const_mul_canonical hn c hnonneg hc1
  obtain ⟨β, hPes⟩ := cosPoly_eq_const_mul_canonical hn (egervarySzaszCoeff n)
    (egervarySzaszPoly_nonneg n) (egervarySzaszCoeff_one hn)
  let S_Q : ℝ :=
    ∑ m ∈ Finset.range (n + 2), (canonicalExtremalFactor n).eval (Real.cos (fejerNode (n + 2) m))
  have hsum_c : (n : ℝ) + 2 = α * S_Q := by
    rw [← sum_cosPoly_eval_fejerNode n c, hPc]
    dsimp [S_Q]
    simp_rw [eval_mul, eval_C, ← Finset.mul_sum]
  have hsum_es : (n : ℝ) + 2 = β * S_Q := by
    rw [← sum_cosPoly_eval_fejerNode n (egervarySzaszCoeff n), hPes]
    dsimp [S_Q]
    simp_rw [eval_mul, eval_C, ← Finset.mul_sum]
  have hSQ_ne : S_Q ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hsum_c
    linarith
  have hαβ : α = β := mul_right_cancel₀ hSQ_ne (hsum_c.symm.trans hsum_es)
  have hpoly_eq : cosPoly n c = cosPoly n (egervarySzaszCoeff n) := by
    rw [hPc, hPes, hαβ]
  let d : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 2 * (c k - egervarySzaszCoeff n k)
  have hd_sum : ∑ k ∈ Finset.range (n + 1), C (d k) * T ℝ k = 0 := by
    have hdiff : cosPoly n c - cosPoly n (egervarySzaszCoeff n) = 0 := sub_eq_zero.mpr hpoly_eq
    have hsplit : Finset.range (n + 1) = insert 0 (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
    dsimp [d]
    simp only [map_zero, zero_mul, zero_add]
    have hterm : ∑ k ∈ Finset.Icc 1 n,
        C (if k = 0 then 0 else 2 * (c k - egervarySzaszCoeff n k)) * T ℝ k =
        cosPoly n c - cosPoly n (egervarySzaszCoeff n) := by
      dsimp [cosPoly]
      have hterm' : ∀ k ∈ Finset.Icc 1 n,
          C (if k = 0 then 0 else 2 * (c k - egervarySzaszCoeff n k)) * T ℝ k =
            C 2 * (C (c k) * T ℝ k) - C 2 * (C (egervarySzaszCoeff n k) * T ℝ k) := by
        intro k hk
        rw [Finset.mem_Icc] at hk
        have hkne : k ≠ 0 := by omega
        simp only [hkne, ↓reduceIte, map_mul, map_ofNat, map_sub]
        ring
      rw [Finset.sum_congr rfl hterm', Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      ring
    rw [hterm, hdiff]
  have hd_zero := sum_C_mul_T_eq_zero_iff n d hd_sum
  intro k hk
  rw [Finset.mem_Icc] at hk
  have hdk := hd_zero k hk.2
  dsimp [d] at hdk
  have hkne : k ≠ 0 := by omega
  simp only [hkne, ↓reduceIte] at hdk
  linarith

/-- Sign-dichotomy uniqueness when `|c 1| = cos (π / (n + 2))` for `1 ≤ n`: either `c_k`
equals `egervarySzaszCoeff n k` for all `1 ≤ k ≤ n`, or `c_k = (-1)^k * egervarySzaszCoeff n k`
for all `1 ≤ k ≤ n`. -/
theorem eq_or_eq_neg_one_pow_egervarySzaszCoeff_of_abs_cos_eq {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℝ)
    (hnonneg : ∀ θ : ℝ, 0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * θ))
    (hc1 : |c 1| = Real.cos (Real.pi / (n + 2 : ℝ))) :
    (∀ k ∈ Finset.Icc 1 n, c k = egervarySzaszCoeff n k) ∨
      (∀ k ∈ Finset.Icc 1 n, c k = (-1 : ℝ) ^ k * egervarySzaszCoeff n k) := by
  have hcos_nonneg : 0 ≤ Real.cos (Real.pi / (n + 2 : ℝ)) := hc1 ▸ abs_nonneg (c 1)
  rcases (abs_eq hcos_nonneg).mp hc1 with hpos | hneg
  · exact Or.inl (eq_egervarySzaszCoeff_of_cos_eq hn c hnonneg hpos)
  · right
    let c' : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * c k
    have hnonneg' : ∀ θ : ℝ,
        0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 n, c' k * Real.cos ((k : ℝ) * θ) := by
      intro θ
      have hterm : ∀ k, c' k * Real.cos ((k : ℝ) * θ) =
          c k * Real.cos ((k : ℝ) * (θ + Real.pi)) := by
        intro k
        dsimp [c']
        rw [mul_add, Real.cos_add_nat_mul_pi]
        ring
      simp_rw [hterm]
      exact hnonneg (θ + Real.pi)
    have hc1' : c' 1 = Real.cos (Real.pi / (n + 2 : ℝ)) := by
      dsimp [c']
      rw [pow_one, neg_one_mul, hneg, neg_neg]
    have heq' := eq_egervarySzaszCoeff_of_cos_eq hn c' hnonneg' hc1'
    intro k hk
    have hk' := heq' k hk
    dsimp [c'] at hk'
    have hpow : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * c k) = c k := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [← hpow, hk']

/-- Absolute-value uniqueness when `|c 1| = cos (π / (n + 2))` for `1 ≤ n`:
`|c k| = egervarySzaszCoeff n k` for all `1 ≤ k ≤ n`. -/
theorem abs_eq_egervarySzaszCoeff_of_abs_cos_eq {n : ℕ} (hn : 1 ≤ n) (c : ℕ → ℝ)
    (hnonneg : ∀ θ : ℝ, 0 ≤ 1 + 2 * ∑ k ∈ Finset.Icc 1 n, c k * Real.cos ((k : ℝ) * θ))
    (hc1 : |c 1| = Real.cos (Real.pi / (n + 2 : ℝ))) :
    ∀ k ∈ Finset.Icc 1 n, |c k| = egervarySzaszCoeff n k := by
  rcases eq_or_eq_neg_one_pow_egervarySzaszCoeff_of_abs_cos_eq hn c hnonneg hc1 with h1 | h2
  · intro k hk
    have hpos := (egervarySzaszCoeff_pos (Finset.mem_Icc.mp hk).2).le
    rw [h1 k hk, abs_of_nonneg hpos]
  · intro k hk
    have hpos := (egervarySzaszCoeff_pos (Finset.mem_Icc.mp hk).2).le
    rw [h2 k hk, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg hpos]

end Real
