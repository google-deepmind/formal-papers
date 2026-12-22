/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.AdelicCurve.Basic

import PaperLib.Meta.Megatheorem
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.NumberTheory.NumberField.Global.Places.Rat

/-!
# Adelic Dyson Approximation Theorem (Dolce–Zucconi)

This module formalizes the approximation-matrix height scales, the `h`-gap property, and the
partitioned column-bounding condition on an `AdelicCurve K Ω` (`def:ac-hgap-bounding`), declares
the Dolce–Zucconi adelic Dyson approximation theorem as a canonical `PaperLib` `megatheorem`
(`thm:ac-dyson-approximation`), derives its uniform single-set specialization as a
`@[megatheorem_corollary]` (`cor:ac-dyson-uniform`), and establishes three unmarked results under
standard Lean axioms (`prop:ac-dyson-base-sharpness`): the empty-partition base case, an explicit
`2`-adic rational power-tower witness at the minimal integer dimension `N = 306` (`n = 1`), and an
explicit normalized Northcott non-proper adelic curve on `ℚ` demonstrating that properness is
indispensable.

## Main declarations

* `AdelicCurve.HasComponentwiseDistinctRows`, `AdelicCurve.hasComponentwiseDistinctRows_def`,
  `AdelicCurve.hasComponentwiseDistinctRows_iff`: within each column `j : Fin N`, the entries
  `α 0 j, …, α (n - 1) j` are pairwise distinct and distinct from `β j`.
* `AdelicCurve.boxRho`, `AdelicCurve.boxRho_def`, `AdelicCurve.sixteen_le_boxRho`,
  `AdelicCurve.one_lt_boxRho`, `AdelicCurve.boxRho_pos`, `AdelicCurve.log_boxRho_pos`,
  `AdelicCurve.log_boxRho_eq`, `AdelicCurve.boxRho_zero_left`, `AdelicCurve.boxRho_zero_right`,
  `AdelicCurve.boxRho_neg_left`, `AdelicCurve.boxRho_neg_right`: primary height scale `ρ_j` and its
  positivity, logarithmic, and algebraic API.
* `AdelicCurve.boxRho'`, `AdelicCurve.boxRho'_def`, `AdelicCurve.four_le_boxRho'`,
  `AdelicCurve.one_lt_boxRho'`, `AdelicCurve.boxRho'_pos`, `AdelicCurve.log_boxRho'_pos`,
  `AdelicCurve.log_boxRho'_eq`, `AdelicCurve.boxRho'_zero_left`, `AdelicCurve.boxRho'_zero_right`,
  `AdelicCurve.boxRho'_neg_left`, `AdelicCurve.boxRho'_neg_right`: secondary height scale `ρ'_j`
  and its positivity, logarithmic, and algebraic API.
* `AdelicCurve.HasHGap`, `AdelicCurve.hasHGap_def`, `AdelicCurve.hasHGap_iff`: rapid height-growth
  condition `log ρ_j / log ρ'_{j+1} < 1 / (4 n N^2 N!)` across consecutive columns.
* `AdelicCurve.IsColumnBounding`, `AdelicCurve.isColumnBounding_def`,
  `AdelicCurve.isColumnBounding_iff`, `AdelicCurve.IsColumnBounding.absVal_sub_le_one`: measurable
  pairwise-disjoint partition `S : Fin n → Set Ω` and integrable nonnegative exponent `θ : Ω → ℝ`
  bounded columnwise by `-log |α_{h,j} - β_j|_ω / log ρ_j`.
* `AdelicCurve.integral_le_of_hasHGap_of_isColumnBounding`: canonical `megatheorem` for the
  Dolce–Zucconi (2023) adelic Dyson approximation inequality
  `∫ ω in ⋃ h, S h, θ ω ∂X.measure < 2 + 7 * √(log (2 n)) / √N`.
* `AdelicCurve.integral_le_of_uniform_columnBounding`: `@[megatheorem_corollary]` specialization
  when the column-bounding estimate holds uniformly across all `h : Fin n` on a measurable `U`.
* `AdelicCurve.integral_eq_zero_of_isColumnBounding_empty`,
  `AdelicCurve.integral_le_of_hasHGap_of_isColumnBounding_rat_two_adic`,
  `AdelicCurve.not_integral_le_of_not_isProper`: unmarked base-case verifications and properness
  sharpness counterexample proved under standard Lean axioms.

## References

* Paolo Dolce, *A note on some Diophantine inequalities over adelic curves*, arXiv:2308.02998
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function MeasureTheory
open scoped ENNReal NumberField

namespace AdelicCurve

/-! ### Componentwise distinctness of approximation matrices -/

section DistinctRows

variable {K : Type*} {n N : ℕ}

/-- An `(n + 1) × N` approximation matrix `(α, β)` has **componentwise distinct rows** (within each
column `j : Fin N`) if `α h₁ j ≠ α h₂ j` for `h₁ ≠ h₂` and `α h j ≠ β j` for every `h : Fin n`. -/
def HasComponentwiseDistinctRows (α : Fin n → Fin N → K) (β : Fin N → K) : Prop :=
  (∀ j : Fin N, ∀ h₁ h₂ : Fin n, h₁ ≠ h₂ → α h₁ j ≠ α h₂ j) ∧
    (∀ j : Fin N, ∀ h : Fin n, α h j ≠ β j)

/-- Propositional unfolding equation for `AdelicCurve.HasComponentwiseDistinctRows`. -/
theorem hasComponentwiseDistinctRows_def (α : Fin n → Fin N → K) (β : Fin N → K) :
    HasComponentwiseDistinctRows α β =
      ((∀ j : Fin N, ∀ h₁ h₂ : Fin n, h₁ ≠ h₂ → α h₁ j ≠ α h₂ j) ∧
        (∀ j : Fin N, ∀ h : Fin n, α h j ≠ β j)) := rfl

/-- Logical equivalence characterization of `AdelicCurve.HasComponentwiseDistinctRows`. -/
@[grind =]
theorem hasComponentwiseDistinctRows_iff {α : Fin n → Fin N → K} {β : Fin N → K} :
    HasComponentwiseDistinctRows α β ↔
      (∀ j : Fin N, ∀ h₁ h₂ : Fin n, h₁ ≠ h₂ → α h₁ j ≠ α h₂ j) ∧
        (∀ j : Fin N, ∀ h : Fin n, α h j ≠ β j) := Iff.rfl

end DistinctRows

/-! ### Height scale parameters `boxRho` and `boxRho'`, `h`-gap, and column-bounding -/

section ScalesAndBounding

variable {K Ω : Type*} [Field K] [MeasurableSpace Ω]

/-- The primary column height scale `ρ_j` attached to column `j : Fin N` of `(α, β)` on an adelic
curve `X`: `4 ^ (2 * N!) * H_X(β_j) * ∏ h, H_X(α_{h,j}) ^ (2 * N! / n)`. -/
noncomputable def boxRho (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : ℝ :=
  (4 : ℝ) ^ (2 * N.factorial) * X.mulHeight (β j) *
    ∏ h : Fin n, X.mulHeight (α h j) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ))

/-- Defining equation of `AdelicCurve.boxRho`. -/
theorem boxRho_def (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) :
    X.boxRho α β j =
      (4 : ℝ) ^ (2 * N.factorial) * X.mulHeight (β j) *
        ∏ h : Fin n, X.mulHeight (α h j) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) := rfl

/-- Every column scale `X.boxRho α β j` is at least `16`. -/
theorem sixteen_le_boxRho (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : 16 ≤ X.boxRho α β j := by
  rw [boxRho_def]
  have h16 : (16 : ℝ) ≤ (4 : ℝ) ^ (2 * N.factorial) := by
    have h2 : 2 ≤ 2 * N.factorial := Nat.le_mul_of_pos_right 2 (Nat.factorial_pos N)
    calc
      (16 : ℝ) = (4 : ℝ) ^ 2 := by norm_num
      _ ≤ (4 : ℝ) ^ (2 * N.factorial) := pow_le_pow_right₀ (by norm_num) h2
  have hprod : 1 ≤ ∏ h : Fin n, X.mulHeight (α h j) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
      fun h _ ↦ Real.one_le_rpow (X.one_le_mulHeight (α h j)) (by positivity)
  have hβ : 1 ≤ X.mulHeight (β j) := X.one_le_mulHeight (β j)
  have hleft : 16 ≤ (4 : ℝ) ^ (2 * N.factorial) * X.mulHeight (β j) := by nlinarith
  nlinarith

/-- Every column scale `X.boxRho α β j` is strictly greater than `1`. -/
theorem one_lt_boxRho (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : 1 < X.boxRho α β j :=
  lt_of_lt_of_le (by norm_num) (X.sixteen_le_boxRho α β j)

/-- Every column scale `X.boxRho α β j` is strictly positive. -/
theorem boxRho_pos (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : 0 < X.boxRho α β j :=
  zero_lt_one.trans (X.one_lt_boxRho α β j)

/-- The logarithm `Real.log (X.boxRho α β j)` is strictly positive. -/
theorem log_boxRho_pos (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : 0 < Real.log (X.boxRho α β j) :=
  Real.log_pos (X.one_lt_boxRho α β j)

/-- Logarithmic expansion of `X.boxRho α β j` in terms of `X.logHeight`. -/
theorem log_boxRho_eq (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) :
    Real.log (X.boxRho α β j) =
      2 * (N.factorial : ℝ) * Real.log 4 + X.logHeight (β j) +
        (2 * (N.factorial : ℝ) / (n : ℝ)) * ∑ h : Fin n, X.logHeight (α h j) := by
  have h4 : (4 : ℝ) ^ (2 * N.factorial) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hβ : X.mulHeight (β j) ≠ 0 := (X.mulHeight_pos (β j)).ne'
  have hrpow : ∀ h : Fin n,
      X.mulHeight (α h j) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) ≠ 0 :=
    fun h ↦ (Real.rpow_pos_of_pos (X.mulHeight_pos (α h j)) _).ne'
  have hprod :
      (∏ h : Fin n, X.mulHeight (α h j) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun h _ ↦ hrpow h
  rw [boxRho_def, Real.log_mul (mul_ne_zero h4 hβ) hprod, Real.log_mul h4 hβ, Real.log_pow,
    Nat.cast_mul, Nat.cast_ofNat, X.log_mulHeight, Real.log_prod fun h _ ↦ hrpow h]
  have hsum :
      ∑ h : Fin n, Real.log (X.mulHeight (α h j) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ))) =
        (2 * (N.factorial : ℝ) / (n : ℝ)) * ∑ h : Fin n, X.logHeight (α h j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Real.log_rpow (X.mulHeight_pos (α h j)), X.log_mulHeight]
  rw [hsum]

/-- Evaluating `X.boxRho` when the matrix `α` is identically `0`. -/
@[simp]
theorem boxRho_zero_left (X : AdelicCurve K Ω) {n N : ℕ} (β : Fin N → K) (j : Fin N) :
    X.boxRho (0 : Fin n → Fin N → K) β j = (4 : ℝ) ^ (2 * N.factorial) * X.mulHeight (β j) := by
  simp [boxRho_def]

/-- Evaluating `X.boxRho` when the target vector `β` is `0`. -/
@[simp]
theorem boxRho_zero_right (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (j : Fin N) :
    X.boxRho α 0 j =
      (4 : ℝ) ^ (2 * N.factorial) *
        ∏ h : Fin n, X.mulHeight (α h j) ^ ((2 * (N.factorial : ℝ)) / (n : ℝ)) := by
  simp [boxRho_def]

/-- Negating `α` preserves `X.boxRho`. -/
@[simp]
theorem boxRho_neg_left (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : X.boxRho (-α) β j = X.boxRho α β j := by
  simp [boxRho_def]

/-- Negating `β` preserves `X.boxRho`. -/
@[simp]
theorem boxRho_neg_right (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : X.boxRho α (-β) j = X.boxRho α β j := by
  simp [boxRho_def]

/-- The secondary column height scale `ρ'_j` attached to column `j : Fin N` of `(α, β)` on an
adelic curve `X`: `4 ^ N! * H_X(β_j) * ∏ h, H_X(α_{h,j}) ^ (N! / (2 * n))`. -/
noncomputable def boxRho' (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : ℝ :=
  (4 : ℝ) ^ N.factorial * X.mulHeight (β j) *
    ∏ h : Fin n, X.mulHeight (α h j) ^ ((N.factorial : ℝ) / (2 * (n : ℝ)))

/-- Defining equation of `AdelicCurve.boxRho'`. -/
theorem boxRho'_def (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) :
    X.boxRho' α β j =
      (4 : ℝ) ^ N.factorial * X.mulHeight (β j) *
        ∏ h : Fin n, X.mulHeight (α h j) ^ ((N.factorial : ℝ) / (2 * (n : ℝ))) := rfl

/-- Every secondary column scale `X.boxRho' α β j` is at least `4`. -/
theorem four_le_boxRho' (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : 4 ≤ X.boxRho' α β j := by
  rw [boxRho'_def]
  have h4 : (4 : ℝ) ≤ (4 : ℝ) ^ N.factorial := by
    calc
      (4 : ℝ) = (4 : ℝ) ^ 1 := by norm_num
      _ ≤ (4 : ℝ) ^ N.factorial := pow_le_pow_right₀ (by norm_num) (Nat.factorial_pos N)
  have hprod : 1 ≤ ∏ h : Fin n, X.mulHeight (α h j) ^ ((N.factorial : ℝ) / (2 * (n : ℝ))) := by
    simpa only [Finset.prod_const_one] using Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
      fun h _ ↦ Real.one_le_rpow (X.one_le_mulHeight (α h j)) (by positivity)
  have hβ : 1 ≤ X.mulHeight (β j) := X.one_le_mulHeight (β j)
  have hleft : 4 ≤ (4 : ℝ) ^ N.factorial * X.mulHeight (β j) := by nlinarith
  nlinarith

/-- Every secondary column scale `X.boxRho' α β j` is strictly greater than `1`. -/
theorem one_lt_boxRho' (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : 1 < X.boxRho' α β j :=
  lt_of_lt_of_le (by norm_num) (X.four_le_boxRho' α β j)

/-- Every secondary column scale `X.boxRho' α β j` is strictly positive. -/
theorem boxRho'_pos (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : 0 < X.boxRho' α β j :=
  zero_lt_one.trans (X.one_lt_boxRho' α β j)

/-- The logarithm `Real.log (X.boxRho' α β j)` is strictly positive. -/
theorem log_boxRho'_pos (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : 0 < Real.log (X.boxRho' α β j) :=
  Real.log_pos (X.one_lt_boxRho' α β j)

/-- Logarithmic expansion of `X.boxRho' α β j` in terms of `X.logHeight`. -/
theorem log_boxRho'_eq (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) :
    Real.log (X.boxRho' α β j) =
      (N.factorial : ℝ) * Real.log 4 + X.logHeight (β j) +
        ((N.factorial : ℝ) / (2 * (n : ℝ))) * ∑ h : Fin n, X.logHeight (α h j) := by
  have h4 : (4 : ℝ) ^ N.factorial ≠ 0 := pow_ne_zero _ (by norm_num)
  have hβ : X.mulHeight (β j) ≠ 0 := (X.mulHeight_pos (β j)).ne'
  have hrpow : ∀ h : Fin n,
      X.mulHeight (α h j) ^ ((N.factorial : ℝ) / (2 * (n : ℝ))) ≠ 0 :=
    fun h ↦ (Real.rpow_pos_of_pos (X.mulHeight_pos (α h j)) _).ne'
  have hprod :
      (∏ h : Fin n, X.mulHeight (α h j) ^ ((N.factorial : ℝ) / (2 * (n : ℝ)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun h _ ↦ hrpow h
  rw [boxRho'_def, Real.log_mul (mul_ne_zero h4 hβ) hprod, Real.log_mul h4 hβ, Real.log_pow,
    X.log_mulHeight, Real.log_prod fun h _ ↦ hrpow h]
  have hsum :
      ∑ h : Fin n, Real.log (X.mulHeight (α h j) ^ ((N.factorial : ℝ) / (2 * (n : ℝ)))) =
        ((N.factorial : ℝ) / (2 * (n : ℝ))) * ∑ h : Fin n, X.logHeight (α h j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [Real.log_rpow (X.mulHeight_pos (α h j)), X.log_mulHeight]
  rw [hsum]

/-- Evaluating `X.boxRho'` when the matrix `α` is identically `0`. -/
@[simp]
theorem boxRho'_zero_left (X : AdelicCurve K Ω) {n N : ℕ} (β : Fin N → K) (j : Fin N) :
    X.boxRho' (0 : Fin n → Fin N → K) β j = (4 : ℝ) ^ N.factorial * X.mulHeight (β j) := by
  simp [boxRho'_def]

/-- Evaluating `X.boxRho'` when the target vector `β` is `0`. -/
@[simp]
theorem boxRho'_zero_right (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (j : Fin N) :
    X.boxRho' α 0 j =
      (4 : ℝ) ^ N.factorial *
        ∏ h : Fin n, X.mulHeight (α h j) ^ ((N.factorial : ℝ) / (2 * (n : ℝ))) := by
  simp [boxRho'_def]

/-- Negating `α` preserves `X.boxRho'`. -/
@[simp]
theorem boxRho'_neg_left (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : X.boxRho' (-α) β j = X.boxRho' α β j := by
  simp [boxRho'_def]

/-- Negating `β` preserves `X.boxRho'`. -/
@[simp]
theorem boxRho'_neg_right (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (j : Fin N) : X.boxRho' α (-β) j = X.boxRho' α β j := by
  simp [boxRho'_def]

/-- The **`h`-gap property** for `(α, β)` on an adelic curve `X`: every consecutive column pair
`(j, j + 1)` satisfies `log ρ_j / log ρ'_{j+1} < 1 / (4 * n * N^2 * N!)`. -/
def HasHGap (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K) : Prop :=
  ∀ j : Fin N, (hj : j.val + 1 < N) →
    Real.log (X.boxRho α β j) / Real.log (X.boxRho' α β ⟨j.val + 1, hj⟩) <
      1 / (4 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ))

/-- Propositional unfolding equation for `AdelicCurve.HasHGap`. -/
theorem hasHGap_def (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K) :
    X.HasHGap α β =
      (∀ j : Fin N, (hj : j.val + 1 < N) →
        Real.log (X.boxRho α β j) / Real.log (X.boxRho' α β ⟨j.val + 1, hj⟩) <
          1 / (4 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ))) := rfl

/-- Logical equivalence characterization of `AdelicCurve.HasHGap`. -/
@[grind =]
theorem hasHGap_iff (X : AdelicCurve K Ω) {n N : ℕ} {α : Fin n → Fin N → K} {β : Fin N → K} :
    X.HasHGap α β ↔
      ∀ j : Fin N, (hj : j.val + 1 < N) →
        Real.log (X.boxRho α β j) / Real.log (X.boxRho' α β ⟨j.val + 1, hj⟩) <
          1 / (4 * (n : ℝ) * (N : ℝ) ^ 2 * (N.factorial : ℝ)) := Iff.rfl

/-- An exponent function `θ : Ω → ℝ` and indexed family `S : Fin n → Set Ω` are
**column-bounding** with respect to `(α, β)` on `X` if the sets `S h` are measurable and pairwise
disjoint, `θ` is integrable and nonnegative on `⋃ h, S h`, and on each piece `S h` every column
`j : Fin N` satisfies `θ ω ≤ -(Real.log (X.absVal ω (α h j - β j)) / Real.log (X.boxRho α β j))`. -/
def IsColumnBounding (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    (S : Fin n → Set Ω) (θ : Ω → ℝ) : Prop :=
  (∀ h, MeasurableSet (S h)) ∧
    Pairwise (Disjoint on S) ∧
    MeasureTheory.IntegrableOn θ (⋃ h, S h) X.measure ∧
    (∀ ω ∈ ⋃ h, S h, 0 ≤ θ ω) ∧
    (∀ (j : Fin N) (h : Fin n), ∀ ω ∈ S h,
      θ ω ≤ -(Real.log (X.absVal ω (α h j - β j)) / Real.log (X.boxRho α β j)))

/-- Propositional unfolding equation for `AdelicCurve.IsColumnBounding`. -/
theorem isColumnBounding_def (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K)
    (β : Fin N → K) (S : Fin n → Set Ω) (θ : Ω → ℝ) :
    X.IsColumnBounding α β S θ =
      ((∀ h, MeasurableSet (S h)) ∧
        Pairwise (Disjoint on S) ∧
        MeasureTheory.IntegrableOn θ (⋃ h, S h) X.measure ∧
        (∀ ω ∈ ⋃ h, S h, 0 ≤ θ ω) ∧
        (∀ (j : Fin N) (h : Fin n), ∀ ω ∈ S h,
          θ ω ≤ -(Real.log (X.absVal ω (α h j - β j)) / Real.log (X.boxRho α β j)))) := rfl

/-- Logical equivalence characterization of `AdelicCurve.IsColumnBounding`. -/
@[grind =]
theorem isColumnBounding_iff (X : AdelicCurve K Ω) {n N : ℕ} {α : Fin n → Fin N → K}
    {β : Fin N → K} {S : Fin n → Set Ω} {θ : Ω → ℝ} :
    X.IsColumnBounding α β S θ ↔
      (∀ h, MeasurableSet (S h)) ∧
        Pairwise (Disjoint on S) ∧
        MeasureTheory.IntegrableOn θ (⋃ h, S h) X.measure ∧
        (∀ ω ∈ ⋃ h, S h, 0 ≤ θ ω) ∧
        (∀ (j : Fin N) (h : Fin n), ∀ ω ∈ S h,
          θ ω ≤ -(Real.log (X.absVal ω (α h j - β j)) / Real.log (X.boxRho α β j))) := Iff.rfl

/-- Under `X.IsColumnBounding α β S θ`, every place `ω ∈ S h` and column `j : Fin N` satisfy
`X.absVal ω (α h j - β j) ≤ 1`. -/
theorem IsColumnBounding.absVal_sub_le_one {X : AdelicCurve K Ω} {n N : ℕ}
    {α : Fin n → Fin N → K} {β : Fin N → K} {S : Fin n → Set Ω} {θ : Ω → ℝ}
    (hbdd : X.IsColumnBounding α β S θ) (j : Fin N) {h : Fin n} {ω : Ω} (hω : ω ∈ S h) :
    X.absVal ω (α h j - β j) ≤ 1 := by
  by_contra! hgt
  have hmem : ω ∈ ⋃ i, S i := Set.mem_iUnion.mpr ⟨h, hω⟩
  have hnn : 0 ≤ θ ω := hbdd.2.2.2.1 ω hmem
  have hle : θ ω ≤ -(Real.log (X.absVal ω (α h j - β j)) / Real.log (X.boxRho α β j)) :=
    hbdd.2.2.2.2 j h ω hω
  have hpos : 0 < Real.log (X.absVal ω (α h j - β j)) / Real.log (X.boxRho α β j) :=
    div_pos (Real.log_pos hgt) (X.log_boxRho_pos α β j)
  linarith

end ScalesAndBounding

/-! ### Canonical megatheorem and uniform specialization -/

/-- **Adelic Dyson approximation theorem** (Dolce–Zucconi, 2023): on any proper normalized adelic
curve `X` over a field `K` of characteristic zero, if `1 ≤ n`, `21^2 * log (2 n) < N`, and `(α, β)`
has componentwise distinct rows and satisfies `X.HasHGap α β`, then every column-bounding pair
`(S, θ)` satisfies `∫ ω in ⋃ h, S h, θ ω ∂X.measure < 2 + 7 * √(log (2 n)) / √N`. -/
megatheorem integral_le_of_hasHGap_of_isColumnBounding.{u, v}
    {K : Type u} {Ω : Type v} [Field K] [CharZero K] [MeasurableSpace Ω]
    (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {n N : ℕ} (hn : 1 ≤ n) (hN : 21 ^ 2 * Real.log (2 * (n : ℝ)) < (N : ℝ))
    (α : Fin n → Fin N → K) (β : Fin N → K)
    (hdistinct : HasComponentwiseDistinctRows α β) (hgap : X.HasHGap α β)
    (S : Fin n → Set Ω) (θ : Ω → ℝ) (hbdd : X.IsColumnBounding α β S θ) :
    ∫ ω in ⋃ h, S h, θ ω ∂X.measure <
      2 + 7 * Real.sqrt (Real.log (2 * (n : ℝ))) / Real.sqrt (N : ℝ)

/-- **Uniform single-set adelic Dyson bound**: under the hypotheses of
`AdelicCurve.integral_le_of_hasHGap_of_isColumnBounding`, if `U : Set Ω` is measurable and
`θ : Ω → ℝ` is integrable and nonnegative on `U` with
`θ ω ≤ -(Real.log (X.absVal ω (α h j - β j)) / Real.log (X.boxRho α β j))` for all `j`, `h`, and
`ω ∈ U`, then `∫ ω in U, θ ω ∂X.measure < 2 + 7 * √(log (2 n)) / √N`. -/
@[megatheorem_corollary]
theorem integral_le_of_uniform_columnBounding.{u, v}
    {K : Type u} {Ω : Type v} [Field K] [CharZero K] [MeasurableSpace Ω]
    (X : AdelicCurve K Ω) [X.IsProper] [X.IsNormalized]
    {n N : ℕ} (hn : 1 ≤ n) (hN : 21 ^ 2 * Real.log (2 * (n : ℝ)) < (N : ℝ))
    (α : Fin n → Fin N → K) (β : Fin N → K)
    (hdistinct : HasComponentwiseDistinctRows α β) (hgap : X.HasHGap α β)
    {U : Set Ω} (hU : MeasurableSet U) {θ : Ω → ℝ} (hθ_int : IntegrableOn θ U X.measure)
    (hθ_nn : ∀ ω ∈ U, 0 ≤ θ ω)
    (hθ_le : ∀ (j : Fin N) (h : Fin n), ∀ ω ∈ U,
      θ ω ≤ -(Real.log (X.absVal ω (α h j - β j)) / Real.log (X.boxRho α β j))) :
    ∫ ω in U, θ ω ∂X.measure <
      2 + 7 * Real.sqrt (Real.log (2 * (n : ℝ))) / Real.sqrt (N : ℝ) := by
  let i₀ : Fin n := ⟨0, hn⟩
  let S : Fin n → Set Ω := fun h ↦ if h = i₀ then U else ∅
  have hU_eq : (⋃ h, S h) = U := by
    ext ω
    simp only [Set.mem_iUnion, S]
    refine ⟨?_, fun hω ↦ ⟨i₀, by simp [hω]⟩⟩
    rintro ⟨h, hω⟩
    split_ifs at hω
    · exact hω
    · exact False.elim hω
  have hbdd : X.IsColumnBounding α β S θ := by
    rw [isColumnBounding_iff]
    refine ⟨fun h ↦ ?_, fun h₁ h₂ hne ↦ ?_, ?_, ?_, fun j h ω hω ↦ ?_⟩
    · dsimp only [S]
      split_ifs
      · exact hU
      · exact MeasurableSet.empty
    · by_cases hh₁ : h₁ = i₀ <;> by_cases hh₂ : h₂ = i₀
      · exact absurd (hh₁.trans hh₂.symm) hne
      · simp [Function.onFun, S, hh₁, hh₂]
      · simp [Function.onFun, S, hh₁, hh₂]
      · simp [Function.onFun, S, hh₁, hh₂]
    · rwa [hU_eq]
    · rwa [hU_eq]
    · dsimp only [S] at hω
      split_ifs at hω
      · exact hθ_le j h ω hω
      · exact False.elim hω
  have hlt := X.integral_le_of_hasHGap_of_isColumnBounding hn hN α β hdistinct hgap S θ hbdd
  rwa [hU_eq] at hlt

/-! ### Base cases and properness-sharpness counterexample under standard Lean axioms -/

/-- **Empty-partition base case**: whenever `S h = ∅` for all `h : Fin n`, every `θ : Ω → ℝ` is
vacuously column-bounding on `S` and `∫ ω in ⋃ h, S h, θ ω ∂X.measure = 0`, which is strictly less
than `2 + 7 * √(log (2 n)) / √N`. -/
theorem integral_eq_zero_of_isColumnBounding_empty
    {K : Type*} {Ω : Type*} [Field K] [MeasurableSpace Ω]
    (X : AdelicCurve K Ω) {n N : ℕ} (α : Fin n → Fin N → K) (β : Fin N → K)
    {S : Fin n → Set Ω} (hS : ∀ h, S h = ∅) (θ : Ω → ℝ) :
    X.IsColumnBounding α β S θ ∧
      ∫ ω in ⋃ h, S h, θ ω ∂X.measure = 0 ∧
      0 < 2 + 7 * Real.sqrt (Real.log (2 * (n : ℝ))) / Real.sqrt (N : ℝ) := by
  have hU : (⋃ h, S h) = ∅ := by simp [hS]
  refine ⟨?_, ?_, ?_⟩
  · rw [isColumnBounding_iff]
    refine ⟨fun h ↦ ?_, fun h₁ h₂ _ ↦ ?_, ?_, fun ω hω ↦ ?_, fun j h ω hω ↦ ?_⟩
    · rw [hS h]; exact MeasurableSet.empty
    · rw [Function.onFun, hS h₁, hS h₂]; exact Set.disjoint_empty ∅
    · rw [hU]; exact integrableOn_empty
    · rw [hU] at hω; exact False.elim hω
    · rw [hS h] at hω; exact False.elim hω
  · rw [hU, setIntegral_empty]
  · have hnn : 0 ≤ 7 * Real.sqrt (Real.log (2 * (n : ℝ))) / Real.sqrt (N : ℝ) :=
      div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
    linarith

private lemma log_two_lt_thirty_four_div_forty_nine : Real.log 2 < 34 / 49 :=
  lt_trans Real.log_two_lt_d9 (by norm_num)

private lemma dyson_threshold_lt_306 : 21 ^ 2 * Real.log (2 * (1 : ℝ)) < (306 : ℝ) := by
  rw [mul_one]
  linarith [log_two_lt_thirty_four_div_forty_nine]

private lemma dyson_rhs_306_lt_five :
    2 + 7 * Real.sqrt (Real.log (2 * (1 : ℝ))) / Real.sqrt (306 : ℝ) < 5 := by
  rw [mul_one]
  have hlog_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hsqrt_num : Real.sqrt (Real.log 2) ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlog_le
  have hsqrt_den : (3 : ℝ) ≤ Real.sqrt 306 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hdiv : 7 * Real.sqrt (Real.log 2) / Real.sqrt 306 ≤ 7 / 3 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.sqrt_nonneg (Real.log 2)]
  linarith

private noncomputable def twoAdicPlaceRat : NumberField.FinitePlace ℚ :=
  NumberField.FinitePlace.mk
    ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes))

private lemma twoAdicPlaceRat_apply_two : twoAdicPlaceRat (2 : ℚ) = 1 / 2 := by
  let p : Nat.Primes := ⟨2, Nat.prime_two⟩
  have hp : twoAdicPlaceRat (2 : ℚ) =
      NumberField.FinitePlace.mk ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p)
        (2 : ℚ) := rfl
  rw [hp, Nat.Primes.finitePlace_mk_apply]
  have h := congrArg ((↑) : ℚ → ℝ) (padicNorm.padicNorm_p_of_prime (p := 2))
  norm_num at h ⊢
  exact h

private lemma logHeight_adelicCurve_rat_two :
    (NumberField.adelicCurve ℚ).logHeight (2 : ℚ) = Real.log 2 := by
  let X := NumberField.adelicCurve ℚ
  have hle : X.logHeight (2 : ℚ) ≤ Real.log 2 := AdelicCurve.IsNormalized.logHeight_two_le
  obtain ⟨v₀⟩ : Nonempty (NumberField.InfinitePlace ℚ) := inferInstance
  let ω_inf : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ := Sum.inl v₀
  have hmeas : X.measure {ω_inf} = 1 := by
    rw [NumberField.adelicCurve_rat_measure_apply, Measure.count_singleton]
  have hv2 : X.absVal ω_inf (2 : ℚ) = 2 := by
    rw [NumberField.adelicCurve_absVal_inl, ← NumberField.InfinitePlace.coe_apply,
      show (2 : ℚ) = ((2 : ℕ) : ℚ) from rfl, NumberField.InfinitePlace.map_natCast, Nat.cast_ofNat]
  have hset : ∫ ω in {ω_inf}, Real.posLog (X.absVal ω (2 : ℚ)) ∂X.measure = Real.log 2 := by
    have hcongr : ∫ ω in {ω_inf}, Real.posLog (X.absVal ω (2 : ℚ)) ∂X.measure =
        ∫ _ in {ω_inf}, Real.log 2 ∂X.measure := by
      refine setIntegral_congr_fun (measurableSet_singleton ω_inf) fun ω hω ↦ ?_
      rw [Set.mem_singleton_iff.mp hω, hv2, Real.posLog_eq_log (by norm_num)]
    rw [hcongr, setIntegral_const, measureReal_def, hmeas, ENNReal.toReal_one, one_smul]
  have hge : Real.log 2 ≤ X.logHeight (2 : ℚ) := by
    rw [← hset, X.logHeight_def]
    exact setIntegral_le_integral (X.integrable_posLog_absVal 2)
      (ae_of_all _ fun _ ↦ Real.posLog_nonneg)
  exact le_antisymm hle hge

private lemma logHeight_adelicCurve_rat_two_pow (k : ℕ) :
    (NumberField.adelicCurve ℚ).logHeight ((2 : ℚ) ^ k) = (k : ℝ) * Real.log 2 := by
  rw [(NumberField.adelicCurve ℚ).logHeight_pow 2 k, logHeight_adelicCurve_rat_two]

private lemma ratTowerConst_gt_four_mul_factorial {N : ℕ} (hN : 1 ≤ N) :
    4 * N.factorial < 8 * N ^ 2 * N.factorial := by
  have hF : 0 < N.factorial := Nat.factorial_pos N
  have hN2 : 1 ≤ N ^ 2 := Nat.one_le_pow 2 N hN
  have h8 : 4 < 8 * N ^ 2 := by omega
  exact Nat.mul_lt_mul_of_pos_right h8 hF

private lemma four_mul_factorial_lt_ratTowerExp {N : ℕ} (hN : 1 ≤ N) (m : ℕ) :
    4 * N.factorial < (8 * N ^ 2 * N.factorial) ^ (m + 1) := by
  have hlt : 4 * N.factorial < 8 * N ^ 2 * N.factorial := ratTowerConst_gt_four_mul_factorial hN
  have hC_pos : 0 < 8 * N ^ 2 * N.factorial := lt_of_le_of_lt (Nat.zero_le _) hlt
  have hpow : (8 * N ^ 2 * N.factorial) ^ 1 ≤ (8 * N ^ 2 * N.factorial) ^ (m + 1) :=
    Nat.pow_le_pow_right hC_pos (Nat.succ_le_succ (Nat.zero_le m))
  rw [pow_one] at hpow
  exact lt_of_lt_of_le hlt hpow

private lemma hasHGap_adelicCurve_rat_tower {N : ℕ} (hN : 1 ≤ N) :
    let C : ℕ := 8 * N ^ 2 * N.factorial
    (NumberField.adelicCurve ℚ).HasHGap (fun (_ : Fin 1) (_ : Fin N) ↦ (0 : ℚ))
      (fun j : Fin N ↦ (2 : ℚ) ^ (C ^ (j.val + 1))) := by
  intro C
  rw [hasHGap_iff]
  intro j hj
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set F : ℝ := (N.factorial : ℝ)
  set E : ℝ := ((C ^ (j.val + 1) : ℕ) : ℝ)
  have hF_pos : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h4F_lt_E : 4 * F < E := by
    dsimp only [F, E]
    have hcast : ((4 * N.factorial : ℕ) : ℝ) < ((C ^ (j.val + 1) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (four_mul_factorial_lt_ratTowerExp hN j.val)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  have hE_pos : 0 < E := by linarith
  have hC_real : (C : ℝ) = 8 * (N : ℝ) ^ 2 * F := by
    dsimp only [C]
    push_cast
    ring
  have hC_pos : 0 < (C : ℝ) := by rw [hC_real]; positivity
  have hlog_rho :
      Real.log ((NumberField.adelicCurve ℚ).boxRho
        (fun (_ : Fin 1) (_ : Fin N) ↦ (0 : ℚ))
        (fun i : Fin N ↦ (2 : ℚ) ^ (C ^ (i.val + 1))) j) =
        (4 * F + E) * Real.log 2 := by
    rw [(NumberField.adelicCurve ℚ).log_boxRho_eq, logHeight_adelicCurve_rat_two_pow,
      Real.log_four_eq]
    simp only [logHeight_zero, Finset.sum_const_zero, mul_zero, add_zero]
    ring
  have hlog_rho' :
      Real.log ((NumberField.adelicCurve ℚ).boxRho'
        (fun (_ : Fin 1) (_ : Fin N) ↦ (0 : ℚ))
        (fun i : Fin N ↦ (2 : ℚ) ^ (C ^ (i.val + 1))) ⟨j.val + 1, hj⟩) =
        (2 * F + (C : ℝ) * E) * Real.log 2 := by
    rw [(NumberField.adelicCurve ℚ).log_boxRho'_eq, logHeight_adelicCurve_rat_two_pow,
      Real.log_four_eq]
    simp only [logHeight_zero, Finset.sum_const_zero, mul_zero, add_zero]
    have hexp : ((C ^ (j.val + 1 + 1) : ℕ) : ℝ) = (C : ℝ) * E := by
      rw [pow_succ', Nat.cast_mul]
    rw [hexp]
    ring
  rw [hlog_rho, hlog_rho', mul_div_mul_right _ _ hlog2_pos.ne']
  have hstep1 : (4 * F + E) / (2 * F + (C : ℝ) * E) < (2 * E) / ((C : ℝ) * E) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    have hCE : 4 * (C : ℝ) * F < (C : ℝ) * E := by
      have hmul := mul_lt_mul_of_pos_left h4F_lt_E hC_pos
      linarith
    have hCEE : (4 * (C : ℝ) * F) * E < ((C : ℝ) * E) * E :=
      mul_lt_mul_of_pos_right hCE hE_pos
    have hFE : 0 < F * E := mul_pos hF_pos hE_pos
    have hlhs : (4 * F + E) * ((C : ℝ) * E) = (4 * (C : ℝ) * F) * E + ((C : ℝ) * E) * E := by ring
    have hrhs : 2 * E * (2 * F + (C : ℝ) * E) = 4 * (F * E) + 2 * (((C : ℝ) * E) * E) := by ring
    linarith
  have hstep2 : (2 * E) / ((C : ℝ) * E) = 1 / (4 * ((1 : ℕ) : ℝ) * (N : ℝ) ^ 2 * F) := by
    rw [mul_div_mul_right _ _ hE_pos.ne', hC_real, Nat.cast_one]
    field_simp [hN_pos.ne', hF_pos.ne']
    ring
  exact hstep1.trans_eq hstep2

private lemma half_le_neg_log_twoAdic_div_log_boxRho {N : ℕ} (hN : 1 ≤ N) (j : Fin N) :
    let X := NumberField.adelicCurve ℚ
    let C : ℕ := 8 * N ^ 2 * N.factorial
    let α : Fin 1 → Fin N → ℚ := fun _ _ ↦ (0 : ℚ)
    let β : Fin N → ℚ := fun i ↦ (2 : ℚ) ^ (C ^ (i.val + 1))
    (1 / 2 : ℝ) ≤
      -(Real.log (X.absVal (Sum.inr twoAdicPlaceRat) (0 - β j)) / Real.log (X.boxRho α β j)) := by
  intro X C α β
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set F : ℝ := (N.factorial : ℝ)
  set E : ℝ := ((C ^ (j.val + 1) : ℕ) : ℝ)
  have hF_pos : 0 < F := Nat.cast_pos.mpr (Nat.factorial_pos N)
  have h4F_lt : 4 * F < E := by
    dsimp only [F, E]
    have hcast : ((4 * N.factorial : ℕ) : ℝ) < ((C ^ (j.val + 1) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (four_mul_factorial_lt_ratTowerExp hN j.val)
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
  have habs : X.absVal (Sum.inr twoAdicPlaceRat) (0 - β j) = ((2 : ℝ) ^ (C ^ (j.val + 1)))⁻¹ := by
    rw [zero_sub, (X.absVal _).map_neg, NumberField.adelicCurve_absVal_inr,
      ← NumberField.FinitePlace.coe_apply]
    dsimp only [β]
    rw [map_pow, twoAdicPlaceRat_apply_two, one_div, inv_pow]
  have hlog_num : Real.log (X.absVal (Sum.inr twoAdicPlaceRat) (0 - β j)) =
      -(E * Real.log 2) := by
    rw [habs, Real.log_inv, Real.log_pow]
  have hlog_den : Real.log (X.boxRho α β j) = (4 * F + E) * Real.log 2 := by
    rw [X.log_boxRho_eq, logHeight_adelicCurve_rat_two_pow, Real.log_four_eq]
    simp only [α, logHeight_zero, Finset.sum_const_zero, mul_zero, add_zero]
    ring
  rw [hlog_num, hlog_den, neg_div, neg_neg, mul_div_mul_right _ _ hlog2_pos.ne',
    le_div_iff₀ (by linarith)]
  linarith

private lemma dyson_half_lt_rhs_306 :
    (1 / 2 : ℝ) < 2 + 7 * Real.sqrt (Real.log (2 * (1 : ℝ))) / Real.sqrt (306 : ℝ) := by
  have hnn : 0 ≤ 7 * Real.sqrt (Real.log (2 * (1 : ℝ))) / Real.sqrt (306 : ℝ) :=
    div_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)
  linarith

private lemma rat_two_adic_base_props {N : ℕ} (hN : 1 ≤ N) :
    let X := NumberField.adelicCurve ℚ
    let C : ℕ := 8 * N ^ 2 * N.factorial
    let α : Fin 1 → Fin N → ℚ := fun _ _ ↦ (0 : ℚ)
    let β : Fin N → ℚ := fun j ↦ (2 : ℚ) ^ (C ^ (j.val + 1))
    let S : Fin 1 → Set (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
      fun _ ↦ {Sum.inr twoAdicPlaceRat}
    let θ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    HasComponentwiseDistinctRows α β ∧
      X.HasHGap α β ∧
      X.IsColumnBounding α β S θ ∧
      ∫ ω in ⋃ h, S h, θ ω ∂X.measure = 1 / 2 := by
  intro X C α β S θ
  let ω₀ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ := Sum.inr twoAdicPlaceRat
  have hU_eq : (⋃ h, S h) = {ω₀} := Set.iUnion_const {ω₀}
  have hmeas_ω₀ : X.measure {ω₀} = 1 := by
    rw [NumberField.adelicCurve_rat_measure_apply, Measure.count_singleton]
  have hdistinct : HasComponentwiseDistinctRows α β := by
    rw [hasComponentwiseDistinctRows_iff]
    refine ⟨fun _ h₁ h₂ hne ↦ absurd (Subsingleton.elim h₁ h₂) hne, fun j _ ↦ ?_⟩
    exact (pow_pos (by norm_num : (0 : ℚ) < 2) _).ne
  have hbdd : X.IsColumnBounding α β S θ := by
    rw [isColumnBounding_iff]
    refine ⟨fun _ ↦ MeasurableSet.of_discrete,
      fun h₁ h₂ hne ↦ absurd (Subsingleton.elim h₁ h₂) hne, ?_,
      fun _ _ ↦ by norm_num, fun j _ ω hω ↦ ?_⟩
    · rw [hU_eq]
      exact integrableOn_const (hs := by rw [hmeas_ω₀]; exact ENNReal.one_ne_top)
    · rw [Set.mem_singleton_iff.mp hω]
      exact half_le_neg_log_twoAdic_div_log_boxRho hN j
  have hint_eq : ∫ ω in ⋃ h, S h, θ ω ∂X.measure = 1 / 2 := by
    rw [hU_eq, setIntegral_const, measureReal_def, hmeas_ω₀, ENNReal.toReal_one, one_smul]
  exact ⟨hdistinct, hasHGap_adelicCurve_rat_tower hN, hbdd, hint_eq⟩

private lemma nonproper_rat_two_adic_props {N : ℕ} (hN : 1 ≤ N) :
    ∃ X' : AdelicCurve ℚ (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ),
      X'.absVal = (NumberField.adelicCurve ℚ).absVal ∧
      X'.measure {Sum.inr twoAdicPlaceRat} = 10 ∧
      (∀ ω ≠ Sum.inr twoAdicPlaceRat, X'.measure {ω} = 1) ∧
      X'.IsNormalized ∧
      X'.HasNorthcott ∧
      ¬ X'.IsProper ∧
      let C : ℕ := 8 * N ^ 2 * N.factorial
      let α : Fin 1 → Fin N → ℚ := fun _ _ ↦ (0 : ℚ)
      let β : Fin N → ℚ := fun j ↦ (2 : ℚ) ^ (C ^ (j.val + 1))
      let S : Fin 1 → Set (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
        fun _ ↦ {Sum.inr twoAdicPlaceRat}
      let θ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ → ℝ := fun _ ↦ (1 / 2 : ℝ)
      HasComponentwiseDistinctRows α β ∧
        X'.HasHGap α β ∧
        X'.IsColumnBounding α β S θ ∧
        ∫ ω in ⋃ h, S h, θ ω ∂X'.measure = 5 := by
  let X := NumberField.adelicCurve ℚ
  let ω₀ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ := Sum.inr twoAdicPlaceRat
  let μₑ : Measure (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
    (9 : ℝ≥0∞) • Measure.dirac ω₀
  have hint_dirac : ∀ {g : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ → ℝ},
      Integrable g μₑ := fun {g} ↦
    (integrable_dirac (a := ω₀) eNorm_lt_top).smul_measure (by norm_num)
  let X' : AdelicCurve ℚ (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
    { measure := X.measure + μₑ
      absVal := X.absVal
      measurable_log := fun ha ↦ X.measurable_log ha
      integrable_log := fun ha ↦ (X.integrable_log ha).add_measure hint_dirac }
  have hmeas_ω₀ : X'.measure {ω₀} = 10 := by
    change X.measure {ω₀} + ((9 : ℝ≥0∞) • Measure.dirac ω₀) {ω₀} = 10
    rw [NumberField.adelicCurve_rat_measure_apply, Measure.count_singleton, smul_apply,
      Measure.dirac_apply, Set.indicator_of_mem (Set.mem_singleton _), Pi.one_apply, smul_eq_mul]
    norm_num
  have hmeas_ne : ∀ ω ≠ ω₀, X'.measure {ω} = 1 := by
    intro ω hne
    change X.measure {ω} + ((9 : ℝ≥0∞) • Measure.dirac ω₀) {ω} = 1
    have hnotMem : ω₀ ∉ ({ω} : Set _) := fun h ↦ hne (Set.mem_singleton_iff.mp h).symm
    rw [NumberField.adelicCurve_rat_measure_apply, Measure.count_singleton, smul_apply,
      Measure.dirac_apply, Set.indicator_of_notMem hnotMem, smul_zero, add_zero]
  have hlogH_add : ∀ x : ℚ,
      X'.logHeight x = X.logHeight x + 9 * Real.posLog (twoAdicPlaceRat x) := by
    intro x
    rw [X'.logHeight_def]
    change ∫ ω, Real.posLog (X.absVal ω x) ∂(X.measure + μₑ) = _
    rw [integral_add_measure (X.integrable_posLog_absVal x) hint_dirac, ← X.logHeight_def,
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofNat, smul_eq_mul,
      NumberField.adelicCurve_absVal_inr, NumberField.FinitePlace.coe_apply]
  have hlogH_two_pow : ∀ k : ℕ, X'.logHeight ((2 : ℚ) ^ k) = X.logHeight ((2 : ℚ) ^ k) := by
    intro k
    rw [hlogH_add, map_pow, twoAdicPlaceRat_apply_two]
    have hnn_pow : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
    have hle1 : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hp0 : Real.posLog ((1 / 2 : ℝ) ^ k) = 0 :=
      (Real.posLog_eq_zero_iff _).mpr (abs_le.mpr ⟨by linarith, hle1⟩)
    rw [hp0, mul_zero, add_zero]
  have hnorm : X'.IsNormalized := by
    rw [AdelicCurve.isNormalized_iff]
    have h2 := hlogH_two_pow 1
    rw [pow_one] at h2
    rw [h2]
    exact AdelicCurve.IsNormalized.logHeight_two_le
  have hnorth : X'.HasNorthcott := by
    rw [AdelicCurve.hasNorthcott_iff]
    intro B
    refine ((NumberField.hasNorthcott_adelicCurve ℚ).finite_logHeight_le B).subset fun x hx ↦ ?_
    rw [Set.mem_ofPred_eq] at hx ⊢
    have hge : X.logHeight x ≤ X'.logHeight x := by
      rw [hlogH_add]
      linarith [Real.posLog_nonneg (x := twoAdicPlaceRat x)]
    exact hge.trans hx
  have hnot_prop : ¬ X'.IsProper := by
    rw [AdelicCurve.isProper_iff]
    intro hprop
    have h0 := hprop 2 two_ne_zero
    change ∫ ω, Real.log (X.absVal ω 2) ∂(X.measure + μₑ) = 0 at h0
    rw [integral_add_measure (X.integrable_log two_ne_zero) hint_dirac,
      AdelicCurve.IsProper.integral_log_eq_zero (X := X) 2 two_ne_zero, zero_add,
      integral_smul_measure, integral_dirac, ENNReal.toReal_ofNat, smul_eq_mul,
      NumberField.adelicCurve_absVal_inr, ← NumberField.FinitePlace.coe_apply,
      twoAdicPlaceRat_apply_two, one_div, Real.log_inv] at h0
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    linarith
  let C : ℕ := 8 * N ^ 2 * N.factorial
  let α : Fin 1 → Fin N → ℚ := fun _ _ ↦ (0 : ℚ)
  let β : Fin N → ℚ := fun j ↦ (2 : ℚ) ^ (C ^ (j.val + 1))
  let S : Fin 1 → Set (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) := fun _ ↦ {ω₀}
  let θ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ → ℝ := fun _ ↦ (1 / 2 : ℝ)
  have hmulH_β : ∀ j : Fin N, X'.mulHeight (β j) = X.mulHeight (β j) := fun j ↦ by
    rw [X'.mulHeight_def, X.mulHeight_def, hlogH_two_pow]
  have hrho_eq : ∀ j : Fin N, X'.boxRho α β j = X.boxRho α β j := fun j ↦ by
    simp only [boxRho_def, α, mulHeight_zero, Real.one_rpow, Finset.prod_const_one, mul_one,
      hmulH_β]
  have hrho'_eq : ∀ j : Fin N, X'.boxRho' α β j = X.boxRho' α β j := fun j ↦ by
    simp only [boxRho'_def, α, mulHeight_zero, Real.one_rpow, Finset.prod_const_one, mul_one,
      hmulH_β]
  have hgap' : X'.HasHGap α β := by
    rw [hasHGap_iff]
    intro j hj
    rw [hrho_eq j, hrho'_eq ⟨j.val + 1, hj⟩]
    exact (X.hasHGap_iff.mp (hasHGap_adelicCurve_rat_tower hN)) j hj
  obtain ⟨hdistinct, -, -, -⟩ := rat_two_adic_base_props hN
  have hU_eq : (⋃ h, S h) = {ω₀} := Set.iUnion_const {ω₀}
  have hbdd' : X'.IsColumnBounding α β S θ := by
    rw [isColumnBounding_iff]
    refine ⟨fun _ ↦ MeasurableSet.of_discrete,
      fun h₁ h₂ hne ↦ absurd (Subsingleton.elim h₁ h₂) hne, ?_,
      fun _ _ ↦ by norm_num, fun j _ ω hω ↦ ?_⟩
    · rw [hU_eq]
      exact integrableOn_const (hs := by rw [hmeas_ω₀]; norm_num)
    · rw [Set.mem_singleton_iff.mp hω, hrho_eq j]
      exact half_le_neg_log_twoAdic_div_log_boxRho hN j
  have hint_eq : ∫ ω in ⋃ h, S h, θ ω ∂X'.measure = 5 := by
    rw [hU_eq, setIntegral_const, measureReal_def, hmeas_ω₀, ENNReal.toReal_ofNat, smul_eq_mul]
    norm_num
  exact ⟨X', rfl, hmeas_ω₀, hmeas_ne, hnorm, hnorth, hnot_prop, hdistinct, hgap', hbdd', hint_eq⟩

/-- **Explicit `2`-adic rational power-tower base case (`n = 1`, `N = 306`)**: on the canonical
rational adelic curve `NumberField.adelicCurve ℚ` at the `2`-adic finite place `p₂`, the matrix
`α ≡ 0`, `β_j = 2 ^ (C ^ (j + 1))` (`C = 8 * 306^2 * 306!`) and constant function `θ ≡ 1 / 2` on
`S = {Sum.inr p₂}` satisfy every hypothesis and the strict integral bound of the adelic Dyson
approximation theorem under standard Lean axioms. -/
theorem integral_le_of_hasHGap_of_isColumnBounding_rat_two_adic :
    ∃ p₂ : NumberField.FinitePlace ℚ,
      p₂ (2 : ℚ) = 1 / 2 ∧
      let X := NumberField.adelicCurve ℚ
      let C : ℕ := 8 * 306 ^ 2 * (306 : ℕ).factorial
      let α : Fin 1 → Fin 306 → ℚ := fun _ _ ↦ (0 : ℚ)
      let β : Fin 306 → ℚ := fun j ↦ (2 : ℚ) ^ (C ^ (j.val + 1))
      let S : Fin 1 → Set (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
        fun _ ↦ {Sum.inr p₂}
      let θ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ → ℝ := fun _ ↦ (1 / 2 : ℝ)
      21 ^ 2 * Real.log (2 * (1 : ℝ)) < (306 : ℝ) ∧
        HasComponentwiseDistinctRows α β ∧
        X.HasHGap α β ∧
        X.IsColumnBounding α β S θ ∧
        ∫ ω in ⋃ h, S h, θ ω ∂X.measure = 1 / 2 ∧
        (1 / 2 : ℝ) < 2 + 7 * Real.sqrt (Real.log (2 * (1 : ℝ))) / Real.sqrt (306 : ℝ) := by
  obtain ⟨hdist, hgap, hbdd, hint⟩ := rat_two_adic_base_props (N := 306) (by norm_num)
  exact ⟨twoAdicPlaceRat, twoAdicPlaceRat_apply_two, dyson_threshold_lt_306, hdist, hgap, hbdd,
    hint, dyson_half_lt_rhs_306⟩

/-- **Sharpness of properness (`¬ X'.IsProper`)**: rescaling the `2`-adic place weight of `ℚ` from
`1` to `10` while keeping unit weight at all other places produces a normalized adelic curve `X'`
on `ℚ` satisfying Northcott's property that fails properness, satisfies every remaining hypothesis
of `AdelicCurve.integral_le_of_hasHGap_of_isColumnBounding` at `n = 1`, `N = 306`, and violates its
integral bound (`5 > 2 + 7 * √(log 2) / √306`). -/
theorem not_integral_le_of_not_isProper :
    ∃ (X' : AdelicCurve ℚ (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ))
      (p₂ : NumberField.FinitePlace ℚ),
      p₂ (2 : ℚ) = 1 / 2 ∧
      X'.absVal = (NumberField.adelicCurve ℚ).absVal ∧
      X'.measure {Sum.inr p₂} = 10 ∧
      (∀ ω ≠ Sum.inr p₂, X'.measure {ω} = 1) ∧
      X'.IsNormalized ∧
      X'.HasNorthcott ∧
      ¬ X'.IsProper ∧
      let C : ℕ := 8 * 306 ^ 2 * (306 : ℕ).factorial
      let α : Fin 1 → Fin 306 → ℚ := fun _ _ ↦ (0 : ℚ)
      let β : Fin 306 → ℚ := fun j ↦ (2 : ℚ) ^ (C ^ (j.val + 1))
      let S : Fin 1 → Set (NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ) :=
        fun _ ↦ {Sum.inr p₂}
      let θ : NumberField.InfinitePlace ℚ ⊕ NumberField.FinitePlace ℚ → ℝ := fun _ ↦ (1 / 2 : ℝ)
      21 ^ 2 * Real.log (2 * (1 : ℝ)) < (306 : ℝ) ∧
        HasComponentwiseDistinctRows α β ∧
        X'.HasHGap α β ∧
        X'.IsColumnBounding α β S θ ∧
        ∫ ω in ⋃ h, S h, θ ω ∂X'.measure = 5 ∧
        2 + 7 * Real.sqrt (Real.log (2 * (1 : ℝ))) / Real.sqrt (306 : ℝ) < 5 := by
  obtain ⟨X', habs, hm10, hm1, hnorm, hnorth, hnprop, hdist, hgap, hbdd, hint⟩ :=
    nonproper_rat_two_adic_props (N := 306) (by norm_num)
  exact ⟨X', twoAdicPlaceRat, twoAdicPlaceRat_apply_two, habs, hm10, hm1, hnorm, hnorth, hnprop,
    dyson_threshold_lt_306, hdist, hgap, hbdd, hint, dyson_rhs_306_lt_five⟩

end AdelicCurve
