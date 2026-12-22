/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.JordanBanach.Subalgebras
public import Mathlib.Analysis.Normed.Algebra.Exponential

import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# The Jordan Exponential, Scalar Suzuki Remainders, and Jordan Invertibility

This module develops the exponential series in unital Jordan–Banach algebras over `𝕜 ∈ {ℝ, ℂ}`,
scalar Suzuki exponential remainder bounds, the singly generated Banach embedding, Jordan
invertibility of `exp 𝕜 a`, and basic norm, telescoping, continuity, and homomorphism laws:

1. **Jordan exponential series**: `JordanBanach.expTerm`, `JordanBanach.expPartialSum`,
   `JordanBanach.exp`, and `JordanBanach.expTail`, absolute summability without assuming
   `‖(1 : A)‖ ≤ 1`, `JordanBanach.exp_zero`, `JordanBanach.exp_smul_one`, and scalar coincidences
   `Real.jordanBanach_exp_eq_exp` and `Complex.jordanBanach_exp_eq_exp`.
2. **Scalar Suzuki remainder estimates**: Taylor tail formulas and bounds
   (`Real.exp_sub_sum_range_eq_tsum`, `Real.exp_sub_sum_range_nonneg`,
   `Real.exp_sub_sum_range_le`, `Real.exp_sub_one_sub_le`, `Real.exp_sub_quadratic_le`),
   binomial-to-exponential bounds (`Real.inv_factorial_sub_choose_div_pow_nonneg`,
   `Real.exp_sub_one_add_div_pow_nonneg`, `Real.exp_sub_one_add_div_pow_le`,
   `Real.one_add_div_pow_eq_sum`), and general normed tail
   comparison (`JordanBanach.norm_tsum_sub_sum_range_le_of_ge`,
   `JordanBanach.norm_tsum_sub_sum_range_le`).
3. **Singly generated embedding and Jordan invertibility**:
   `CommJordan.SingleGenSubalgebra.val_exp`, `JordanBanach.exp_mem_singleGen`,
   `JordanBanach.exp_smul_add`, `JordanBanach.exp_mul_exp_neg`, `JordanBanach.exp_neg_mul_exp`,
   `JordanBanach.unitalMulPow_exp`, and `JordanBanach.isJordanInverse_exp_neg` with
   `CommJordan.quadOp` identities.
4. **Norm bounds, telescoping, continuity, and homomorphisms**: `JordanBanach.norm_expTail_le`,
   `JordanBanach.norm_exp_sub_one_le`, `JordanBanach.norm_exp_sub_one_sub_le`,
   `JordanBanach.norm_exp_le_of_norm_one_le`, `JordanBanach.norm_exp_le`, `JBAlgebra.norm_exp_le`,
   unconditional power-difference telescoping (`JordanBanach.norm_unitalMulPow_sub_unitalMulPow_le`,
   `JordanBanach.norm_unitalMulPow_sub_unitalMulPow_le_max`), `JordanBanach.norm_exp_sub_exp_le`,
   `JordanBanach.continuous_exp`, `JordanBanach.map_exp_of_continuous`, and
   `JordanBanach.map_exp_of_isometry`.

## Main declarations

* `JordanBanach.expTerm`, `JordanBanach.expPartialSum`, `JordanBanach.exp`, `JordanBanach.expTail`,
  `JordanBanach.summable_norm_expTerm`, `JordanBanach.summable_expTerm`, `JordanBanach.hasSum_exp`,
  `JordanBanach.expTail_eq_tsum`, `JordanBanach.hasSum_expTail`, `JordanBanach.exp_zero`,
  `JordanBanach.exp_smul_one`, `Real.jordanBanach_exp_eq_exp`, `Complex.jordanBanach_exp_eq_exp`
* `Real.exp_sub_sum_range_eq_tsum`, `Real.exp_sub_sum_range_nonneg`, `Real.exp_sub_sum_range_le`,
  `Real.exp_sub_one_sub_le`, `Real.exp_sub_quadratic_le`,
  `Real.inv_factorial_sub_choose_div_pow_nonneg`, `Real.exp_sub_one_add_div_pow_nonneg`,
  `Real.exp_sub_one_add_div_pow_le`, `Real.one_add_div_pow_eq_sum`,
  `JordanBanach.norm_tsum_sub_sum_range_le_of_ge`, `JordanBanach.norm_tsum_sub_sum_range_le`
* `CommJordan.SingleGenSubalgebra.val_exp`, `JordanBanach.exp_mem_singleGen`,
  `JordanBanach.exp_smul_add`, `JordanBanach.exp_mul_exp_neg`, `JordanBanach.exp_neg_mul_exp`,
  `JordanBanach.unitalMulPow_exp`, `JordanBanach.isJordanInverse_exp_neg`,
  `JordanBanach.quadOp_exp_exp_neg`, `JordanBanach.quadOp_exp_mul_self_exp_neg`,
  `JordanBanach.quadOp_exp_comp_quadOp_exp_neg`, `JordanBanach.quadOp_exp_neg_comp_quadOp_exp`,
  `JordanBanach.quadOp_exp_one`
* `JordanBanach.norm_expTail_le`, `JordanBanach.norm_exp_sub_one_le`,
  `JordanBanach.norm_exp_sub_one_sub_le`, `JordanBanach.norm_exp_le_of_norm_one_le`,
  `JordanBanach.norm_exp_le`, `JBAlgebra.norm_exp_le`,
  `JordanBanach.norm_unitalMulPow_sub_unitalMulPow_le`,
  `JordanBanach.norm_unitalMulPow_sub_unitalMulPow_le_max`, `JordanBanach.norm_exp_sub_exp_le`,
  `JordanBanach.continuous_exp`, `JordanBanach.map_exp_of_continuous`,
  `JordanBanach.map_exp_of_isometry`

## References

* Sarah Chehade, Shuzhou Wang, Zhenhua Wang, *Suzuki Type Estimates for Exponentiated Sums and
  Generalized Lie-Trotter Formulas in JB-Algebras*, arXiv:2306.13168 (2023) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Filter Topology PaperLib.CommJordan PaperLib.JordanBanach
open scoped JordanAlgHom Nat

/-! ### 1. Jordan Exponential Series -/

namespace JordanBanach

section Series

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- The `n`-th term `(n !⁻¹ : 𝕜) • unitalMulPow a n` of the Jordan exponential series of `a`. -/
def expTerm (a : A) (n : ℕ) : A := (n !⁻¹ : 𝕜) • unitalMulPow a n

/-- Definitional formula for `JordanBanach.expTerm`. -/
theorem expTerm_def (a : A) (n : ℕ) : expTerm 𝕜 a n = (n !⁻¹ : 𝕜) • unitalMulPow a n := rfl

@[simp]
theorem expTerm_zero (a : A) : expTerm 𝕜 a 0 = 1 := by
  simp [expTerm_def]

/-- First-order term `expTerm 𝕜 a 1 = a` of the Jordan exponential series. -/
theorem expTerm_one (a : A) : expTerm 𝕜 a 1 = a := by
  simp [expTerm_def]

/-- Second-order term `expTerm 𝕜 a 2 = (2⁻¹ : 𝕜) • (a * a)` of the Jordan exponential series. -/
theorem expTerm_two (a : A) : expTerm 𝕜 a 2 = (2⁻¹ : 𝕜) • (a * a) := by
  simp [expTerm_def, unitalMulPow_succ, Nat.factorial_two]

/-- Positive-degree norm bound `‖expTerm 𝕜 a n‖ ≤ ‖a‖ ^ n / (n ! : ℝ)` valid without unit norm
assumptions. -/
theorem norm_expTerm_le_of_pos (a : A) {n : ℕ} (hn : 0 < n) :
    ‖expTerm 𝕜 a n‖ ≤ ‖a‖ ^ n / (n ! : ℝ) := by
  rw [expTerm_def, norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_unitalMulPow_le_of_pos a hn) (by positivity)

/-- Full-range norm bound `‖expTerm 𝕜 a n‖ ≤ ‖a‖ ^ n / (n ! : ℝ)` assuming `‖(1 : A)‖ ≤ 1`. -/
theorem norm_expTerm_le (h1 : ‖(1 : A)‖ ≤ 1) (a : A) (n : ℕ) :
    ‖expTerm 𝕜 a n‖ ≤ ‖a‖ ^ n / (n ! : ℝ) := by
  rw [expTerm_def, norm_smul, norm_inv, RCLike.norm_natCast, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (norm_unitalMulPow_le h1 a n) (by positivity)

/-- The `N`-th partial sum `∑ n ∈ Finset.range (N + 1), expTerm 𝕜 a n` of the Jordan exponential
series of `a`. -/
def expPartialSum (N : ℕ) (a : A) : A := ∑ n ∈ Finset.range (N + 1), expTerm 𝕜 a n

/-- Definitional formula for `JordanBanach.expPartialSum`. -/
theorem expPartialSum_def (N : ℕ) (a : A) :
    expPartialSum 𝕜 N a = ∑ n ∈ Finset.range (N + 1), expTerm 𝕜 a n := rfl

/-- Zeroth partial sum `expPartialSum 𝕜 0 a = 1`. -/
theorem expPartialSum_zero (a : A) : expPartialSum 𝕜 0 a = 1 := by
  simp [expPartialSum_def]

/-- First partial sum `expPartialSum 𝕜 1 a = 1 + a`. -/
theorem expPartialSum_one (a : A) : expPartialSum 𝕜 1 a = 1 + a := by
  rw [expPartialSum_def, Finset.sum_range_succ, Finset.sum_range_one, expTerm_zero, expTerm_one]

/-- Second partial sum `expPartialSum 𝕜 2 a = 1 + a + (2⁻¹ : 𝕜) • (a * a)`. -/
theorem expPartialSum_two (a : A) :
    expPartialSum 𝕜 2 a = 1 + a + (2⁻¹ : 𝕜) • (a * a) := by
  rw [expPartialSum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    expTerm_zero, expTerm_one, expTerm_two]

/-- The Jordan exponential `exp 𝕜 a = ∑' n : ℕ, expTerm 𝕜 a n` in a unital Jordan–Banach
`𝕜`-algebra `A`. -/
def exp (a : A) : A := ∑' n : ℕ, expTerm 𝕜 a n

/-- Definitional series formula for `JordanBanach.exp`. -/
theorem exp_def (a : A) : exp 𝕜 a = ∑' n : ℕ, expTerm 𝕜 a n := rfl

/-- The `N`-th tail `exp 𝕜 a - expPartialSum 𝕜 N a` of the Jordan exponential series of `a`. -/
def expTail (N : ℕ) (a : A) : A := exp 𝕜 a - expPartialSum 𝕜 N a

/-- Definitional formula for `JordanBanach.expTail`. -/
theorem expTail_def (N : ℕ) (a : A) : expTail 𝕜 N a = exp 𝕜 a - expPartialSum 𝕜 N a := rfl

/-- Absolute summability of the Jordan exponential series in any unital Jordan–Banach algebra. -/
theorem summable_norm_expTerm (a : A) : Summable fun n ↦ ‖expTerm 𝕜 a n‖ := by
  rw [← summable_nat_add_iff 1]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun n ↦ norm_expTerm_le_of_pos 𝕜 a n.succ_pos)
    ((summable_nat_add_iff 1).mpr (Real.summable_pow_div_factorial ‖a‖))

/-- Summability of the Jordan exponential series `expTerm 𝕜 a`. -/
theorem summable_expTerm (a : A) : Summable (expTerm 𝕜 a) :=
  (summable_norm_expTerm 𝕜 a).of_norm

/-- `HasSum` witness for the Jordan exponential `JordanBanach.exp 𝕜 a`. -/
theorem hasSum_exp (a : A) : HasSum (expTerm 𝕜 a) (exp 𝕜 a) :=
  (summable_expTerm 𝕜 a).hasSum

/-- `HasSum` witness for the shifted tail series of `JordanBanach.expTail 𝕜 N a`. -/
theorem hasSum_expTail (N : ℕ) (a : A) :
    HasSum (fun n ↦ expTerm 𝕜 a (n + (N + 1))) (expTail 𝕜 N a) := by
  rw [expTail_def, expPartialSum_def]
  exact (hasSum_nat_add_iff' (N + 1)).mpr (hasSum_exp 𝕜 a)

/-- Shifted series representation `expTail 𝕜 N a = ∑' n, expTerm 𝕜 a (n + (N + 1))`. -/
theorem expTail_eq_tsum (N : ℕ) (a : A) :
    expTail 𝕜 N a = ∑' n : ℕ, expTerm 𝕜 a (n + (N + 1)) :=
  (hasSum_expTail 𝕜 N a).tsum_eq.symm

/-- The Jordan exponential of zero is the multiplicative identity: `exp 𝕜 (0 : A) = 1`. -/
@[simp]
theorem exp_zero : exp 𝕜 (0 : A) = 1 := by
  have hsingle : expTerm 𝕜 (0 : A) = Pi.single 0 (1 : A) := by
    ext n
    cases n with
    | zero => simp
    | succ k =>
      have hz : unitalMulPow (0 : A) (k + 1) = 0 := by
        cases k <;> simp [unitalMulPow_succ, rightMulPow_succ]
      rw [expTerm_def, hz, smul_zero, Pi.single_eq_of_ne (Nat.succ_ne_zero k)]
  rw [exp_def, hsingle, tsum_pi_single]

private lemma unitalMulPow_succ_left {𝕜' A' : Type*} [RCLike 𝕜'] [JordanBanachAlgebra 𝕜' A']
    (x : A') (n : ℕ) : unitalMulPow x (n + 1) = x * unitalMulPow x n := by
  rw [add_comm, PaperLib.JordanBanach.unitalMulPow_add, unitalMulPow_one]

private lemma unitalMulPow_smul_one (s : 𝕜) (n : ℕ) :
    unitalMulPow (s • (1 : A)) n = s ^ n • (1 : A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [unitalMulPow_succ_left, ih, smul_mul_smul_comm, one_mul, pow_succ']

/-- Scalar-identity exponential: `exp 𝕜 (s • (1 : A)) = NormedSpace.exp s • (1 : A)`. -/
theorem exp_smul_one (s : 𝕜) : exp 𝕜 (s • (1 : A)) = NormedSpace.exp s • (1 : A) := by
  let L : 𝕜 →L[𝕜] A := (ContinuousLinearMap.id 𝕜 𝕜).smulRight (1 : A)
  have hsum : HasSum (fun n ↦ L ((n !⁻¹ : 𝕜) • s ^ n)) (L (NormedSpace.exp s)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) s).map L L.continuous
  have hterm : (fun n ↦ L ((n !⁻¹ : 𝕜) • s ^ n)) = expTerm 𝕜 (s • (1 : A)) := by
    ext n
    simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, expTerm_def,
      unitalMulPow_smul_one, smul_smul, smul_eq_mul]
  rw [hterm] at hsum
  exact (hasSum_exp 𝕜 (s • (1 : A))).unique hsum

end Series

end JordanBanach

/-- On `ℝ`, `JordanBanach.exp ℝ` coincides with `Real.exp`. -/
theorem Real.jordanBanach_exp_eq_exp (x : ℝ) : JordanBanach.exp ℝ x = Real.exp x := by
  have hx : x • (1 : ℝ) = x := by simp
  simpa only [hx, smul_eq_mul, mul_one, ← Real.exp_eq_exp_ℝ] using
    JordanBanach.exp_smul_one ℝ (A := ℝ) x

/-- On `ℂ`, `JordanBanach.exp ℂ` coincides with `Complex.exp`. -/
theorem Complex.jordanBanach_exp_eq_exp (z : ℂ) : JordanBanach.exp ℂ z = Complex.exp z := by
  have hz : z • (1 : ℂ) = z := by simp
  simpa only [hz, smul_eq_mul, mul_one, ← Complex.exp_eq_exp_ℂ] using
    JordanBanach.exp_smul_one ℂ (A := ℂ) z

/-! ### 2. Scalar Suzuki Remainder Estimates and Tail Comparison -/

namespace Real

private lemma hasSum_pow_div_factorial (x : ℝ) :
    HasSum (fun n ↦ x ^ n / (n ! : ℝ)) (Real.exp x) := by
  have h := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  simpa only [smul_eq_mul, inv_mul_eq_div, ← Real.exp_eq_exp_ℝ] using h

/-- Tail series representation for `Real.exp x` after subtracting its degree-`< N` partial sum. -/
theorem exp_sub_sum_range_eq_tsum (x : ℝ) (N : ℕ) :
    Real.exp x - ∑ k ∈ Finset.range N, x ^ k / (k ! : ℝ) =
      ∑' j : ℕ, x ^ (N + j) / ((N + j)! : ℝ) := by
  have h := (hasSum_nat_add_iff' N).mpr (hasSum_pow_div_factorial x)
  simp_rw [add_comm _ N] at h
  exact h.tsum_eq.symm

/-- Nonnegativity of the Taylor remainder `Real.exp x - ∑ k ∈ Finset.range N, x ^ k / (k ! : ℝ)`
for `0 ≤ x`. -/
theorem exp_sub_sum_range_nonneg {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    0 ≤ Real.exp x - ∑ k ∈ Finset.range N, x ^ k / (k ! : ℝ) :=
  sub_nonneg.mpr (sum_le_exp_of_nonneg hx N)

/-- Suzuki scalar Taylor tail estimate: for `0 ≤ x` and `N : ℕ`,
`Real.exp x - ∑ k ∈ Finset.range N, x ^ k / (k ! : ℝ) ≤ x ^ N / (N ! : ℝ) * Real.exp x`. -/
theorem exp_sub_sum_range_le {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    Real.exp x - ∑ k ∈ Finset.range N, x ^ k / (k ! : ℝ) ≤
      x ^ N / (N ! : ℝ) * Real.exp x := by
  rw [exp_sub_sum_range_eq_tsum]
  have hsumL : Summable (fun j : ℕ ↦ x ^ (N + j) / ((N + j)! : ℝ)) := by
    simpa only [add_comm] using (summable_nat_add_iff N).mpr (summable_pow_div_factorial x)
  have hsumR : Summable (fun j : ℕ ↦ (x ^ N / (N ! : ℝ)) * (x ^ j / (j ! : ℝ))) :=
    (summable_pow_div_factorial x).mul_left _
  have htsumR : (∑' j : ℕ, (x ^ N / (N ! : ℝ)) * (x ^ j / (j ! : ℝ))) =
      x ^ N / (N ! : ℝ) * Real.exp x := by
    rw [tsum_mul_left, (hasSum_pow_div_factorial x).tsum_eq]
  rw [← htsumR]
  refine hsumL.tsum_le_tsum (fun j ↦ ?_) hsumR
  have hchoose : 1 ≤ (N + j).choose N := Nat.choose_pos (Nat.le_add_right N j)
  have hfac_nat : N ! * j ! ≤ (N + j)! := by
    have hmul := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right N j)
    rw [Nat.add_sub_cancel_left] at hmul
    nlinarith
  have hfac : (N ! : ℝ) * (j ! : ℝ) ≤ ((N + j)! : ℝ) := by exact_mod_cast hfac_nat
  calc
    x ^ (N + j) / ((N + j)! : ℝ) = (x ^ N * x ^ j) / ((N + j)! : ℝ) := by rw [pow_add]
    _ ≤ (x ^ N * x ^ j) / ((N ! : ℝ) * (j ! : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
    _ = (x ^ N / (N ! : ℝ)) * (x ^ j / (j ! : ℝ)) := by ring

/-- Second-order scalar exponential remainder bound `Real.exp x - 1 - x ≤ x ^ 2 / 2 * Real.exp x`
for `0 ≤ x`. -/
theorem exp_sub_one_sub_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x ≤ x ^ 2 / 2 * Real.exp x := by
  have h := exp_sub_sum_range_le hx 2
  rw [Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, sub_add_eq_sub_sub] using h

/-- Third-order scalar exponential remainder bound
`Real.exp x - 1 - x - x ^ 2 / 2 ≤ x ^ 3 / 6 * Real.exp x` for `0 ≤ x`. -/
theorem exp_sub_quadratic_le {x : ℝ} (hx : 0 ≤ x) :
    Real.exp x - 1 - x - x ^ 2 / 2 ≤ x ^ 3 / 6 * Real.exp x := by
  have h := exp_sub_sum_range_le hx 3
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  have hfac : ((3 : ℕ)! : ℝ) = 6 := by norm_num [Nat.factorial]
  rw [hfac] at h
  simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, sub_add_eq_sub_sub] using h

/-- Nonnegativity of `(k ! : ℝ)⁻¹ - (n.choose k : ℝ) / (n : ℝ) ^ k` for `0 < n` and all `k : ℕ`. -/
theorem inv_factorial_sub_choose_div_pow_nonneg {n : ℕ} (hn : 0 < n) (k : ℕ) :
    0 ≤ (k ! : ℝ)⁻¹ - (n.choose k : ℝ) / (n : ℝ) ^ k := by
  rw [sub_nonneg, div_le_iff₀ (pow_pos (Nat.cast_pos.mpr hn) k)]
  have hnat : n.choose k * k ! ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  have hreal : (n.choose k : ℝ) * (k ! : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast hnat
  have hk : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  calc
    (n.choose k : ℝ) = (k ! : ℝ)⁻¹ * ((n.choose k : ℝ) * (k ! : ℝ)) := by
      rw [mul_comm (n.choose k : ℝ), ← mul_assoc, inv_mul_cancel₀ hk, one_mul]
    _ ≤ (k ! : ℝ)⁻¹ * (n : ℝ) ^ k := mul_le_mul_of_nonneg_left hreal (by positivity)

/-- Nonnegativity of `Real.exp x - (1 + x / (n : ℝ)) ^ n` for `0 ≤ x`. -/
theorem exp_sub_one_add_div_pow_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    0 ≤ Real.exp x - (1 + x / (n : ℝ)) ^ n :=
  sub_nonneg.mpr (one_add_div_pow_le_exp ((neg_nonpos.mpr n.cast_nonneg).trans hx))

/-- Suzuki binomial-to-exponential remainder bound: for `0 ≤ x` and `0 < n`,
`Real.exp x - (1 + x / (n : ℝ)) ^ n ≤ x ^ 2 / (2 * n) * Real.exp x`. -/
theorem exp_sub_one_add_div_pow_le {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (hn : 0 < n) :
    Real.exp x - (1 + x / (n : ℝ)) ^ n ≤ x ^ 2 / (2 * (n : ℝ)) * Real.exp x := by
  let u : ℝ := Real.exp (x / (n : ℝ))
  let v : ℝ := 1 + x / (n : ℝ)
  have hv_nonneg : 0 ≤ v := by positivity
  have hvu : v ≤ u := by
    rw [show v = x / (n : ℝ) + 1 by ring]
    exact add_one_le_exp (x / (n : ℝ))
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hun : u ^ n = Real.exp x := by
    rw [show u ^ n = (Real.exp (x / (n : ℝ))) ^ n from rfl, ← exp_natCast_mul,
      mul_div_cancel₀ x hnR]
  have huv_bound : u - v ≤ (x / (n : ℝ)) ^ 2 / 2 * u := by
    simpa only [u, v, sub_sub] using exp_sub_one_sub_le (div_nonneg hx n.cast_nonneg)
  have hpow_diff : u ^ n - v ^ n ≤ (n : ℝ) * (u - v) * u ^ (n - 1) := by
    have hnorm := Ring.norm_pow_sub_pow_le_max u v hn
    have hvn_le : v ^ n ≤ u ^ n := pow_le_pow_left₀ hv_nonneg hvu n
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hvn_le), Real.norm_of_nonneg (sub_nonneg.mpr hvu),
      Real.norm_of_nonneg (exp_nonneg _), Real.norm_of_nonneg hv_nonneg,
      max_eq_left hvu] at hnorm
    exact hnorm
  have hu_prod : u * u ^ (n - 1) = Real.exp x := by
    rw [← hun, ← pow_succ', Nat.sub_add_cancel hn]
  calc
    Real.exp x - (1 + x / (n : ℝ)) ^ n = u ^ n - v ^ n := by rw [hun]
    _ ≤ (n : ℝ) * (u - v) * u ^ (n - 1) := hpow_diff
    _ ≤ (n : ℝ) * ((x / (n : ℝ)) ^ 2 / 2 * u) * u ^ (n - 1) := by gcongr
    _ = ((n : ℝ) * ((x / (n : ℝ)) ^ 2 / 2)) * (u * u ^ (n - 1)) := by ring
    _ = x ^ 2 / (2 * (n : ℝ)) * Real.exp x := by rw [hu_prod]; field_simp [hnR]

/-- Binomial expansion `(1 + x / n) ^ n = ∑ k ∈ range (n + 1), (n.choose k / n ^ k) * x ^ k`
for `0 < n`. -/
theorem one_add_div_pow_eq_sum {x : ℝ} {n : ℕ} (hn : 0 < n) :
    (1 + x / (n : ℝ)) ^ n =
      ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℝ) / (n : ℝ) ^ k) * x ^ k := by
  rw [add_comm, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [one_pow, mul_one, div_pow]
  ring

end Real

namespace JordanBanach

/-- Tail truncation norm bound assuming absolute summability of `f` and majorization from `N`
onward (`∀ n, N ≤ n → ‖f n‖ ≤ α n`), without requiring majorization for `k < N`. -/
theorem norm_tsum_sub_sum_range_le_of_ge {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f g : ℕ → E} {α : ℕ → ℝ} {N : ℕ}
    (hf_norm : Summable fun n ↦ ‖f n‖) (hf : ∀ n, N ≤ n → ‖f n‖ ≤ α n)
    (hα : Summable α) (hfg : ∀ k < N, f k = g k) :
    ‖(∑' n, f n) - ∑ k ∈ Finset.range N, g k‖ ≤ (∑' n, α n) - ∑ k ∈ Finset.range N, α k := by
  have hsum_fg : ∑ k ∈ Finset.range N, f k = ∑ k ∈ Finset.range N, g k :=
    Finset.sum_congr rfl fun k hk ↦ hfg k (Finset.mem_range.mp hk)
  have hf_shift := (hasSum_nat_add_iff' N).mpr hf_norm.of_norm.hasSum
  have hα_shift := (hasSum_nat_add_iff' N).mpr hα.hasSum
  rw [← hsum_fg, ← hf_shift.tsum_eq, ← hα_shift.tsum_eq]
  have hf_nshift : Summable fun m ↦ ‖f (m + N)‖ := (summable_nat_add_iff N).mpr hf_norm
  have hα_nshift : Summable fun m ↦ α (m + N) := (summable_nat_add_iff N).mpr hα
  exact (norm_tsum_le_tsum_norm hf_nshift).trans
    (hf_nshift.tsum_le_tsum (fun m ↦ hf (m + N) (Nat.le_add_left N m)) hα_nshift)

/-- Tail truncation norm bound: if `∀ n, ‖f n‖ ≤ α n`, `Summable α`, and `∀ k < N, f k = g k`,
then `‖(∑' n, f n) - ∑ k ∈ Finset.range N, g k‖ ≤ (∑' n, α n) - ∑ k ∈ Finset.range N, α k`. -/
theorem norm_tsum_sub_sum_range_le {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {f g : ℕ → E} {α : ℕ → ℝ} {N : ℕ}
    (hf : ∀ n, ‖f n‖ ≤ α n) (hα : Summable α) (hfg : ∀ k < N, f k = g k) :
    ‖(∑' n, f n) - ∑ k ∈ Finset.range N, g k‖ ≤ (∑' n, α n) - ∑ k ∈ Finset.range N, α k :=
  norm_tsum_sub_sum_range_le_of_ge
    (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hf hα)
    (fun n _ ↦ hf n) hα hfg

end JordanBanach

/-! ### 3. Singly Generated Embedding and Jordan Invertibility -/

namespace CommJordan.SingleGenSubalgebra

/-- Coercing the Banach-algebra exponential `NormedSpace.exp x` out of `SingleGenSubalgebra 𝕜 a`
recovers `JordanBanach.exp 𝕜 x.val`. -/
theorem val_exp {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A] {a : A}
    (x : SingleGenSubalgebra 𝕜 a) :
    (NormedSpace.exp x).val = JordanBanach.exp 𝕜 x.val := by
  have hsum : HasSum (fun n ↦ valHom 𝕜 a ((n !⁻¹ : 𝕜) • x ^ n))
      (valHom 𝕜 a (NormedSpace.exp x)) :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) x).map (valHom 𝕜 a) isometry_valHom.continuous
  have hterm : (fun n ↦ valHom 𝕜 a ((n !⁻¹ : 𝕜) • x ^ n)) = JordanBanach.expTerm 𝕜 x.val := by
    ext n
    simp only [valHom_apply, map_smul, val_pow, JordanBanach.expTerm_def]
  rw [hterm] at hsum
  exact ((JordanBanach.hasSum_exp 𝕜 x.val).unique hsum).symm

end CommJordan.SingleGenSubalgebra

namespace JordanBanach

section Algebraic

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- The Jordan exponential `exp 𝕜 a` belongs to
`CommJordan.ClosedJordanSubalgebra.singleGen 𝕜 a`. -/
theorem exp_mem_singleGen (a : A) :
    exp 𝕜 a ∈ CommJordan.ClosedJordanSubalgebra.singleGen 𝕜 a := by
  simpa only [CommJordan.SingleGenSubalgebra.val_gen, CommJordan.SingleGenSubalgebra.val_exp]
    using (NormedSpace.exp (CommJordan.SingleGenSubalgebra.gen 𝕜 a)).mem

variable {𝕜}

/-- Ray-addition law `exp 𝕜 ((s + t) • a) = exp 𝕜 (s • a) * exp 𝕜 (t • a)`. -/
theorem exp_smul_add (s t : 𝕜) (a : A) :
    exp 𝕜 ((s + t) • a) = exp 𝕜 (s • a) * exp 𝕜 (t • a) := by
  let g := CommJordan.SingleGenSubalgebra.gen 𝕜 a
  have hball1 : s • g ∈ Metric.eball 0
      (NormedSpace.expSeries 𝕜 (CommJordan.SingleGenSubalgebra 𝕜 a)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have hball2 : t • g ∈ Metric.eball 0
      (NormedSpace.expSeries 𝕜 (CommJordan.SingleGenSubalgebra 𝕜 a)).radius := by
    rw [NormedSpace.expSeries_radius_eq_top]
    exact edist_lt_top _ _
  have hval := congrArg CommJordan.SingleGenSubalgebra.val
    (NormedSpace.exp_add_of_mem_ball hball1 hball2)
  simpa only [g, CommJordan.SingleGenSubalgebra.val_exp, CommJordan.SingleGenSubalgebra.val_add,
    CommJordan.SingleGenSubalgebra.val_mul, CommJordan.SingleGenSubalgebra.val_smul,
    CommJordan.SingleGenSubalgebra.val_gen, ← add_smul] using hval

variable (𝕜)

/-- Right inverse product `exp 𝕜 a * exp 𝕜 (-a) = 1`. -/
theorem exp_mul_exp_neg (a : A) : exp 𝕜 a * exp 𝕜 (-a) = 1 := by
  simpa only [add_neg_cancel, zero_smul, exp_zero, one_smul, neg_smul] using
    (exp_smul_add (1 : 𝕜) (-1 : 𝕜) a).symm

/-- Left inverse product `exp 𝕜 (-a) * exp 𝕜 a = 1`. -/
theorem exp_neg_mul_exp (a : A) : exp 𝕜 (-a) * exp 𝕜 a = 1 := by
  rw [mul_comm, exp_mul_exp_neg]

/-- Natural-number power identity `unitalMulPow (exp 𝕜 a) n = exp 𝕜 ((n : 𝕜) • a)`. -/
theorem unitalMulPow_exp (a : A) (n : ℕ) :
    unitalMulPow (exp 𝕜 a) n = exp 𝕜 ((n : 𝕜) • a) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [unitalMulPow_succ_left, ih]
    nth_rw 1 [← one_smul 𝕜 a]
    rw [← exp_smul_add, add_comm (1 : 𝕜) (n : 𝕜), Nat.cast_add, Nat.cast_one]

/-- `exp 𝕜 (-a)` is the Jordan inverse of `exp 𝕜 a`. -/
theorem isJordanInverse_exp_neg (a : A) :
    CommJordan.IsJordanInverse 𝕜 (exp 𝕜 a) (exp 𝕜 (-a)) := by
  rw [CommJordan.isJordanInverse_iff]
  have hsq : exp 𝕜 a * exp 𝕜 a = exp 𝕜 ((2 : 𝕜) • a) := by
    simpa only [one_smul, one_add_one_eq_two] using (exp_smul_add (1 : 𝕜) (1 : 𝕜) a).symm
  have hneg_sq : exp 𝕜 (-a) * exp 𝕜 (-a) = exp 𝕜 ((-2 : 𝕜) • a) := by
    simpa only [neg_smul, one_smul, show (-1 : 𝕜) + (-1 : 𝕜) = -2 by ring] using
      (exp_smul_add (-1 : 𝕜) (-1 : 𝕜) a).symm
  have h21 : exp 𝕜 ((2 : 𝕜) • a) * exp 𝕜 (-a) = exp 𝕜 a := by
    simpa only [show (2 : 𝕜) + (-1 : 𝕜) = 1 by ring, one_smul, neg_smul] using
      (exp_smul_add (2 : 𝕜) (-1 : 𝕜) a).symm
  have h12 : exp 𝕜 a * exp 𝕜 ((-2 : 𝕜) • a) = exp 𝕜 (-a) := by
    simpa only [show (1 : 𝕜) + (-2 : 𝕜) = -1 by ring, one_smul, neg_smul] using
      (exp_smul_add (1 : 𝕜) (-2 : 𝕜) a).symm
  have h22 : exp 𝕜 ((2 : 𝕜) • a) * exp 𝕜 ((-2 : 𝕜) • a) = 1 := by
    simpa only [add_neg_cancel, zero_smul, exp_zero] using
      (exp_smul_add (2 : 𝕜) (-2 : 𝕜) a).symm
  refine ⟨?_, ?_⟩
  · rw [CommJordan.quadOp_apply, exp_mul_exp_neg, mul_one, hsq, h21, two_smul, add_sub_cancel_right]
  · rw [CommJordan.quadOp_apply, hneg_sq, hsq, h12, exp_mul_exp_neg, h22, two_smul,
      add_sub_cancel_right]

/-- `CommJordan.quadOp 𝕜 (exp 𝕜 a) (exp 𝕜 (-a)) = exp 𝕜 a`. -/
theorem quadOp_exp_exp_neg (a : A) :
    CommJordan.quadOp 𝕜 (exp 𝕜 a) (exp 𝕜 (-a)) = exp 𝕜 a :=
  ((CommJordan.isJordanInverse_iff 𝕜 _ _).mp (isJordanInverse_exp_neg 𝕜 a)).1

/-- `CommJordan.quadOp 𝕜 (exp 𝕜 a) (exp 𝕜 (-a) * exp 𝕜 (-a)) = 1`. -/
theorem quadOp_exp_mul_self_exp_neg (a : A) :
    CommJordan.quadOp 𝕜 (exp 𝕜 a) (exp 𝕜 (-a) * exp 𝕜 (-a)) = 1 :=
  ((CommJordan.isJordanInverse_iff 𝕜 _ _).mp (isJordanInverse_exp_neg 𝕜 a)).2

/-- Left operator inverse identity
`CommJordan.quadOp 𝕜 (exp 𝕜 a) * CommJordan.quadOp 𝕜 (exp 𝕜 (-a)) = 1`. -/
theorem quadOp_exp_comp_quadOp_exp_neg (a : A) :
    CommJordan.quadOp 𝕜 (exp 𝕜 a) * CommJordan.quadOp 𝕜 (exp 𝕜 (-a)) = 1 := by
  let _inst2 : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  exact (isJordanInverse_exp_neg 𝕜 a).quadOp_mul_quadOp

/-- Right operator inverse identity
`CommJordan.quadOp 𝕜 (exp 𝕜 (-a)) * CommJordan.quadOp 𝕜 (exp 𝕜 a) = 1`. -/
theorem quadOp_exp_neg_comp_quadOp_exp (a : A) :
    CommJordan.quadOp 𝕜 (exp 𝕜 (-a)) * CommJordan.quadOp 𝕜 (exp 𝕜 a) = 1 := by
  let _inst2 : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  exact (isJordanInverse_exp_neg 𝕜 a).quadOp_mul_quadOp_symm

/-- Evaluation `CommJordan.quadOp 𝕜 (exp 𝕜 a) 1 = exp 𝕜 ((2 : 𝕜) • a)`. -/
theorem quadOp_exp_one (a : A) :
    CommJordan.quadOp 𝕜 (exp 𝕜 a) 1 = exp 𝕜 ((2 : 𝕜) • a) := by
  rw [CommJordan.quadOp_apply_one, ← one_add_one_eq_two, exp_smul_add, one_smul]

end Algebraic

end JordanBanach

/-! ### 4. Norm Bounds, Telescoping, Continuity, and Homomorphisms -/

namespace JordanBanach

section NormAndContinuity

variable (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

/-- General tail norm bound
`‖expTail 𝕜 N a‖ ≤ Real.exp ‖a‖ - ∑ k ∈ Finset.range (N + 1), ‖a‖ ^ k / (k ! : ℝ)`
valid without unit norm assumptions. -/
theorem norm_expTail_le (N : ℕ) (a : A) :
    ‖expTail 𝕜 N a‖ ≤ Real.exp ‖a‖ - ∑ k ∈ Finset.range (N + 1), ‖a‖ ^ k / (k ! : ℝ) := by
  have hexp : Real.exp ‖a‖ = ∑' n : ℕ, ‖a‖ ^ n / (n ! : ℝ) := by
    rw [Real.exp_eq_exp_ℝ]
    exact congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) ‖a‖
  rw [expTail_def, exp_def, expPartialSum_def, hexp]
  exact norm_tsum_sub_sum_range_le_of_ge (summable_norm_expTerm 𝕜 a)
    (fun n hn ↦ norm_expTerm_le_of_pos 𝕜 a (lt_of_lt_of_le (Nat.succ_pos N) hn))
    (Real.summable_pow_div_factorial ‖a‖) (fun _ _ ↦ rfl)

/-- Exponential increment norm bound `‖exp 𝕜 a - 1‖ ≤ Real.exp ‖a‖ - 1`. -/
theorem norm_exp_sub_one_le (a : A) : ‖exp 𝕜 a - 1‖ ≤ Real.exp ‖a‖ - 1 := by
  have h := norm_expTail_le 𝕜 0 a
  simpa only [expTail_def, expPartialSum_zero, zero_add, Finset.sum_range_one, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one] using h

/-- Linear-approximation exponential remainder bound
`‖exp 𝕜 a - 1 - a‖ ≤ Real.exp ‖a‖ - 1 - ‖a‖`. -/
theorem norm_exp_sub_one_sub_le (a : A) :
    ‖exp 𝕜 a - 1 - a‖ ≤ Real.exp ‖a‖ - 1 - ‖a‖ := by
  have h := norm_expTail_le 𝕜 1 a
  rw [expTail_def, expPartialSum_one, ← sub_sub, Finset.sum_range_succ, Finset.sum_range_one] at h
  simpa only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    ← sub_sub] using h

/-- Norm bound `‖exp 𝕜 a‖ ≤ Real.exp ‖a‖` when `‖(1 : A)‖ ≤ 1`. -/
theorem norm_exp_le_of_norm_one_le (h1 : ‖(1 : A)‖ ≤ 1) (a : A) :
    ‖exp 𝕜 a‖ ≤ Real.exp ‖a‖ := by
  calc
    ‖exp 𝕜 a‖ = ‖(1 : A) + (exp 𝕜 a - 1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖(1 : A)‖ + ‖exp 𝕜 a - 1‖ := norm_add_le _ _
    _ ≤ 1 + (Real.exp ‖a‖ - 1) := add_le_add h1 (norm_exp_sub_one_le 𝕜 a)
    _ = Real.exp ‖a‖ := by ring

/-- Unconditional exponential norm bound `‖exp 𝕜 a‖ ≤ ‖(1 : A)‖ + Real.exp ‖a‖ - 1`. -/
theorem norm_exp_le (a : A) : ‖exp 𝕜 a‖ ≤ ‖(1 : A)‖ + Real.exp ‖a‖ - 1 := by
  calc
    ‖exp 𝕜 a‖ = ‖(1 : A) + (exp 𝕜 a - 1)‖ := by rw [add_sub_cancel]
    _ ≤ ‖(1 : A)‖ + ‖exp 𝕜 a - 1‖ := norm_add_le _ _
    _ ≤ ‖(1 : A)‖ + (Real.exp ‖a‖ - 1) := add_le_add le_rfl (norm_exp_sub_one_le 𝕜 a)
    _ = ‖(1 : A)‖ + Real.exp ‖a‖ - 1 := by ring

end NormAndContinuity

end JordanBanach

/-- In any unital JB-algebra, `‖JordanBanach.exp ℝ a‖ ≤ Real.exp ‖a‖`. -/
theorem JBAlgebra.norm_exp_le {A : Type*} [JBAlgebra A] (a : A) :
    ‖JordanBanach.exp ℝ a‖ ≤ Real.exp ‖a‖ :=
  JordanBanach.norm_exp_le_of_norm_one_le ℝ (JBAlgebra.norm_one_le (A := A)) a

namespace JordanBanach

section TelescopingAndMaps

variable {𝕜 A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]

private lemma norm_unitalMulPow_sub_unitalMulPow_le_aux (a b : A) (m : ℕ) :
    ‖unitalMulPow a (m + 1) - unitalMulPow b (m + 1)‖ ≤
      ‖a - b‖ * ∑ k ∈ Finset.range (m + 1), ‖a‖ ^ (m - k) * ‖b‖ ^ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hid : unitalMulPow a (m + 2) - unitalMulPow b (m + 2) =
        (a - b) * unitalMulPow a (m + 1) +
          b * (unitalMulPow a (m + 1) - unitalMulPow b (m + 1)) := by
      rw [unitalMulPow_succ_left a (m + 1), unitalMulPow_succ_left b (m + 1)]
      simp only [sub_mul, mul_sub]
      abel
    have hstep : ‖unitalMulPow a (m + 2) - unitalMulPow b (m + 2)‖ ≤
        ‖a - b‖ * ‖a‖ ^ (m + 1) +
          ‖b‖ * ‖unitalMulPow a (m + 1) - unitalMulPow b (m + 1)‖ := by
      rw [hid]
      refine (norm_add_le _ _).trans
        (add_le_add ?_ (PaperLib.JordanBanach.norm_mul_le' _ _))
      exact (PaperLib.JordanBanach.norm_mul_le' _ _).trans
        (mul_le_mul_of_nonneg_left (norm_unitalMulPow_le_of_pos a m.succ_pos) (norm_nonneg _))
    have hsum :
        ‖a - b‖ * ‖a‖ ^ (m + 1) +
          ‖b‖ * (‖a - b‖ * ∑ k ∈ Finset.range (m + 1), ‖a‖ ^ (m - k) * ‖b‖ ^ k) =
        ‖a - b‖ * ∑ k ∈ Finset.range (m + 2), ‖a‖ ^ (m + 1 - k) * ‖b‖ ^ k := by
      conv_rhs => rw [Finset.sum_range_succ', Nat.sub_zero, pow_zero, mul_one, mul_add]
      have hcongr : ∑ k ∈ Finset.range (m + 1), ‖b‖ * (‖a‖ ^ (m - k) * ‖b‖ ^ k) =
          ∑ k ∈ Finset.range (m + 1), ‖a‖ ^ (m + 1 - (k + 1)) * ‖b‖ ^ (k + 1) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [show m + 1 - (k + 1) = m - k by omega, pow_succ', mul_left_comm]
      rw [← mul_assoc, mul_comm ‖b‖ ‖a - b‖, mul_assoc, Finset.mul_sum, hcongr, add_comm]
    calc
      ‖unitalMulPow a (m + 2) - unitalMulPow b (m + 2)‖
          ≤ ‖a - b‖ * ‖a‖ ^ (m + 1) +
            ‖b‖ * ‖unitalMulPow a (m + 1) - unitalMulPow b (m + 1)‖ := hstep
      _ ≤ ‖a - b‖ * ‖a‖ ^ (m + 1) +
            ‖b‖ * (‖a - b‖ * ∑ k ∈ Finset.range (m + 1), ‖a‖ ^ (m - k) * ‖b‖ ^ k) := by gcongr
      _ = ‖a - b‖ * ∑ k ∈ Finset.range (m + 2), ‖a‖ ^ (m + 1 - k) * ‖b‖ ^ k := hsum

/-- Unconditional nonassociative power-difference telescoping bound for `0 < n` (valid without
assuming `‖(1 : A)‖ ≤ 1`). -/
theorem norm_unitalMulPow_sub_unitalMulPow_le (a b : A) {n : ℕ} (hn : 0 < n) :
    ‖unitalMulPow a n - unitalMulPow b n‖ ≤
      ‖a - b‖ * ∑ k ∈ Finset.range n, ‖a‖ ^ (n - 1 - k) * ‖b‖ ^ k := by
  cases n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m => simpa only [Nat.add_sub_cancel] using norm_unitalMulPow_sub_unitalMulPow_le_aux a b m

/-- Uniform max-norm power-difference bound
`‖unitalMulPow a n - unitalMulPow b n‖ ≤ n * ‖a - b‖ * max ‖a‖ ‖b‖ ^ (n - 1)` for `0 < n`. -/
theorem norm_unitalMulPow_sub_unitalMulPow_le_max (a b : A) {n : ℕ} (hn : 0 < n) :
    ‖unitalMulPow a n - unitalMulPow b n‖ ≤
      (n : ℝ) * ‖a - b‖ * max ‖a‖ ‖b‖ ^ (n - 1) := by
  have hsum :
      ∑ k ∈ Finset.range n, ‖a‖ ^ (n - 1 - k) * ‖b‖ ^ k ≤
        (n : ℝ) * max ‖a‖ ‖b‖ ^ (n - 1) := by
    calc
      ∑ k ∈ Finset.range n, ‖a‖ ^ (n - 1 - k) * ‖b‖ ^ k
          ≤ ∑ _k ∈ Finset.range n, max ‖a‖ ‖b‖ ^ (n - 1) := by
            refine Finset.sum_le_sum fun k hk ↦ ?_
            have hk_le : k ≤ n - 1 := Nat.le_pred_of_lt (Finset.mem_range.mp hk)
            calc
              ‖a‖ ^ (n - 1 - k) * ‖b‖ ^ k
                  ≤ max ‖a‖ ‖b‖ ^ (n - 1 - k) * max ‖a‖ ‖b‖ ^ k := by
                    gcongr <;> [exact le_max_left _ _; exact le_max_right _ _]
              _ = max ‖a‖ ‖b‖ ^ (n - 1) := by rw [← pow_add, Nat.sub_add_cancel hk_le]
      _ = (n : ℝ) * max ‖a‖ ‖b‖ ^ (n - 1) := by simp
  calc
    ‖unitalMulPow a n - unitalMulPow b n‖
        ≤ ‖a - b‖ * ∑ k ∈ Finset.range n, ‖a‖ ^ (n - 1 - k) * ‖b‖ ^ k :=
      norm_unitalMulPow_sub_unitalMulPow_le a b hn
    _ ≤ ‖a - b‖ * ((n : ℝ) * max ‖a‖ ‖b‖ ^ (n - 1)) := by gcongr
    _ = (n : ℝ) * ‖a - b‖ * max ‖a‖ ‖b‖ ^ (n - 1) := by ring

variable (𝕜)

/-- Local Lipschitz bound `‖exp 𝕜 a - exp 𝕜 b‖ ≤ Real.exp (max ‖a‖ ‖b‖) * ‖a - b‖` valid
unconditionally in any unital Jordan–Banach algebra. -/
theorem norm_exp_sub_exp_le (a b : A) :
    ‖exp 𝕜 a - exp 𝕜 b‖ ≤ Real.exp (max ‖a‖ ‖b‖) * ‖a - b‖ := by
  have hdiff_sum : Summable fun n ↦ expTerm 𝕜 a n - expTerm 𝕜 b n :=
    (summable_expTerm 𝕜 a).sub (summable_expTerm 𝕜 b)
  have hdiff_norm : Summable fun n ↦ ‖expTerm 𝕜 a n - expTerm 𝕜 b n‖ :=
    ((summable_norm_expTerm 𝕜 a).add (summable_norm_expTerm 𝕜 b)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) (fun n ↦ norm_sub_le _ _)
  have htsum : exp 𝕜 a - exp 𝕜 b = ∑' n, (expTerm 𝕜 a n - expTerm 𝕜 b n) := by
    rw [exp_def, exp_def, (summable_expTerm 𝕜 a).tsum_sub (summable_expTerm 𝕜 b)]
  have hshift := (hasSum_nat_add_iff' 1).mpr hdiff_sum.hasSum
  have h0 : ∑ k ∈ Finset.range 1, (expTerm 𝕜 a k - expTerm 𝕜 b k) = 0 := by simp
  rw [h0, sub_zero] at hshift
  rw [htsum, ← hshift.tsum_eq]
  have hnshift : Summable fun m ↦ ‖expTerm 𝕜 a (m + 1) - expTerm 𝕜 b (m + 1)‖ :=
    (summable_nat_add_iff 1).mpr hdiff_norm
  have hrhs_sum : Summable fun m : ℕ ↦ (max ‖a‖ ‖b‖ ^ m / (m ! : ℝ)) * ‖a - b‖ :=
    (Real.summable_pow_div_factorial (max ‖a‖ ‖b‖)).mul_right ‖a - b‖
  have hrhs_tsum :
      (∑' m : ℕ, (max ‖a‖ ‖b‖ ^ m / (m ! : ℝ)) * ‖a - b‖) =
        Real.exp (max ‖a‖ ‖b‖) * ‖a - b‖ := by
    rw [tsum_mul_right, Real.exp_eq_exp_ℝ,
      ← congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) (max ‖a‖ ‖b‖)]
  rw [← hrhs_tsum]
  refine (norm_tsum_le_tsum_norm hnshift).trans (hnshift.tsum_le_tsum (fun m ↦ ?_) hrhs_sum)
  have hm0 : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
  calc
    ‖expTerm 𝕜 a (m + 1) - expTerm 𝕜 b (m + 1)‖
        = (((m + 1)! : ℝ)⁻¹) * ‖unitalMulPow a (m + 1) - unitalMulPow b (m + 1)‖ := by
          rw [expTerm_def, expTerm_def, ← smul_sub, norm_smul, norm_inv, RCLike.norm_natCast]
    _ ≤ (((m + 1)! : ℝ)⁻¹) * (((m + 1 : ℕ) : ℝ) * ‖a - b‖ * max ‖a‖ ‖b‖ ^ m) := by
          gcongr
          simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using
            norm_unitalMulPow_sub_unitalMulPow_le_max a b m.succ_pos
    _ = (max ‖a‖ ‖b‖ ^ m / (m ! : ℝ)) * ‖a - b‖ := by
          rw [Nat.factorial_succ, Nat.cast_mul]; field_simp [hm0]

/-- Continuity of the Jordan exponential map `JordanBanach.exp 𝕜 : A → A`. -/
theorem continuous_exp : Continuous (exp 𝕜 : A → A) := by
  rw [continuous_iff_continuousAt]
  intro a
  refine continuousAt_of_locally_lipschitz zero_lt_one (Real.exp (‖a‖ + 1)) fun b hb ↦ ?_
  have hb_norm : ‖b‖ ≤ ‖a‖ + 1 := by
    have hdiff : ‖b‖ - ‖a‖ ≤ ‖b - a‖ := norm_sub_norm_le b a
    rw [← dist_eq_norm] at hdiff
    linarith
  have hmax : max ‖b‖ ‖a‖ ≤ ‖a‖ + 1 := max_le hb_norm (by linarith)
  calc
    dist (exp 𝕜 b) (exp 𝕜 a) = ‖exp 𝕜 b - exp 𝕜 a‖ := dist_eq_norm _ _
    _ ≤ Real.exp (max ‖b‖ ‖a‖) * ‖b - a‖ := norm_exp_sub_exp_le 𝕜 b a
    _ ≤ Real.exp (‖a‖ + 1) * dist b a := by rw [dist_eq_norm]; gcongr

variable {𝕜}

/-- Any continuous unital Jordan algebra homomorphism preserves `JordanBanach.exp`. -/
theorem map_exp_of_continuous {B : Type*} [JordanBanachAlgebra 𝕜 B]
    (f : A →ⱼ[𝕜] B) (hf : Continuous f) (a : A) :
    f (exp 𝕜 a) = exp 𝕜 (f a) := by
  have hsum : HasSum (fun n ↦ f (expTerm 𝕜 a n)) (f (exp 𝕜 a)) :=
    (hasSum_exp 𝕜 a).map f hf
  have hterm : (fun n ↦ f (expTerm 𝕜 a n)) = expTerm 𝕜 (f a) := by
    ext n
    simp only [expTerm_def, map_smul, JordanAlgHom.map_unitalMulPow]
  rw [hterm] at hsum
  exact ((hasSum_exp 𝕜 (f a)).unique hsum).symm

/-- Any isometric unital Jordan algebra homomorphism preserves `JordanBanach.exp`. -/
theorem map_exp_of_isometry {B : Type*} [JordanBanachAlgebra 𝕜 B]
    (f : A →ⱼ[𝕜] B) (hf : Isometry f) (a : A) :
    f (exp 𝕜 a) = exp 𝕜 (f a) :=
  map_exp_of_continuous f hf.continuous a

end TelescopingAndMaps

end JordanBanach
