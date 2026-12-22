module

public import PaperLib.Combinatorics.ParkingFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.PSeries

/-!
# Borel Distribution and Diaconis–Hicks Marginal Asymptotics

This module develops the Borel(1) probability distribution `borelWeight i = e^{-i} i^{i - 1} / i!`
for `i ≥ 1`, the uniform one-coordinate parking marginal `parkingMarginal`, its normalized
deviation `parkingMarginalDev` (`g_n(j) = n μ_n(j) - 1`), and the Borel difference kernel
`parkingDelta` (`δ_n(i) = q_i q_{n + 1 - i} / q_{n + 1}`).

Starting from the exact combinatorial identities in
`PaperLib.Combinatorics.ParkingFunction.Basic` and Robbins's factorial double bounds in
`PaperLib.Analysis.SpecialFunctions.StirlingBinet`, we establish:
* sharp Robbins–Stirling asymptotics for `borelWeight` and `parkingDelta`,
* the total probability mass `HasSum borelWeight 1` via the symmetry of `parkingDelta`,
* Borel tail asymptotics `∑_{i ≥ j} q_i = √(2 / π) j^{-1/2} + O(j^{-3/2})`, and
* the complete analytic bounds for `parkingMarginalDev`: monotonicity, boundary and reflection
  identities, uniform bounds `e^{-1} ≤ 1 + g_n(j) ≤ 2`, pointwise upper and lower square-root
  profile bounds, the `L^2` logarithmic asymptotic `∑ g_n(j)^2 = (4 / π) log n + O(1)` with
  uniform `c log n` lower bound, and the uniform `L^3` bound `∑ |g_n(j)|^3 ≤ C`.

## Main declarations

* `Combinatorics.borelWeight`, `Combinatorics.borelWeight_def`, `Combinatorics.borelWeight_zero`,
  `Combinatorics.borelWeight_of_pos`, `Combinatorics.borelWeight_pos`,
  `Combinatorics.borelWeight_nonneg`, `Combinatorics.borelWeight_one`,
  `Combinatorics.borelWeight_lt_stirling`, `Combinatorics.stirling_mul_exp_lt_borelWeight`,
  `Combinatorics.borelWeight_asymptotic`, `Combinatorics.summable_borelWeight`:
  Borel weights, Robbins–Stirling bounds, and summability.
* `Combinatorics.parkingMarginal`, `Combinatorics.parkingMarginal_def`,
  `Combinatorics.parkingMarginal_pos`, `Combinatorics.parkingMarginal_nonneg`,
  `Combinatorics.sum_parkingMarginal`, `Combinatorics.parkingMarginal_antitone`:
  one-coordinate uniform parking marginal `μ_n(j)`.
* `Combinatorics.parkingMarginalDev`, `Combinatorics.parkingMarginalDev_def`,
  `Combinatorics.parkingMarginalDev_antitone`, `Combinatorics.sum_parkingMarginalDev_eq_zero`,
  `Combinatorics.parkingMarginalDev_zero`, `Combinatorics.one_add_parkingMarginalDev_last`,
  `Combinatorics.parkingMarginalDev_reflection`:
  normalized deviation `g_n(j) = n μ_n(j) - 1` and its exact algebraic identities.
* `Combinatorics.parkingDelta`, `Combinatorics.parkingDelta_def`,
  `Combinatorics.parkingDelta_of_mem`, `Combinatorics.parkingDelta_symm`,
  `Combinatorics.parkingDelta_pos`, `Combinatorics.parkingDelta_one`,
  `Combinatorics.parkingMarginalDev_sub_succ`,
  `Combinatorics.parkingMarginalDev_eq_zero_sub_sum_delta`,
  `Combinatorics.sum_parkingDelta`, `Combinatorics.parkingDelta_asymptotic`:
  Borel difference kernel `δ_n(i)`, consecutive-difference identity, total sum, and asymptotics.
* `Combinatorics.hasSum_borelWeight`, `Combinatorics.tsum_borelWeight`,
  `Combinatorics.borelWeight_tail_asymptotic`:
  Borel probability normalization and tail asymptotics.
* `Combinatorics.exp_neg_one_le_one_add_parkingMarginalDev`,
  `Combinatorics.one_add_parkingMarginalDev_le_two`,
  `Combinatorics.abs_parkingMarginalDev_le`, `Combinatorics.parkingMarginalDev_ge_of_le`,
  `Combinatorics.sum_sq_parkingMarginalDev_sub_log_le`,
  `Combinatorics.sum_abs_cube_parkingMarginalDev_le`,
  `Combinatorics.sum_sq_parkingMarginalDev_ge`:
  complete Diaconis–Hicks pointwise, `L^2`, and `L^3` marginal estimates.
-/

public section

open Filter Topology

namespace Combinatorics

/-! ### Borel(1) weights and Robbins–Stirling bounds -/

/-- The Borel(1) probability weight `q_i = e^{-i} i^{i - 1} / i!` for `i ≥ 1`, with totalized
value `0` at `i = 0`. -/
noncomputable def borelWeight (i : ℕ) : ℝ :=
  if i = 0 then 0 else Real.exp (-(i : ℝ)) * (i : ℝ) ^ (i - 1) / (i.factorial : ℝ)

/-- Definitional unfolding of `Combinatorics.borelWeight`. -/
theorem borelWeight_def (i : ℕ) :
    borelWeight i =
      if i = 0 then 0 else Real.exp (-(i : ℝ)) * (i : ℝ) ^ (i - 1) / (i.factorial : ℝ) := by rfl

/-- `Combinatorics.borelWeight` vanishes at `0`. -/
@[simp, grind =]
theorem borelWeight_zero : borelWeight 0 = 0 := by simp [borelWeight_def]

/-- Explicit formula for `Combinatorics.borelWeight i` when `1 ≤ i`. -/
theorem borelWeight_of_pos {i : ℕ} (hi : 1 ≤ i) :
    borelWeight i = Real.exp (-(i : ℝ)) * (i : ℝ) ^ (i - 1) / (i.factorial : ℝ) := by
  rw [borelWeight_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

/-- `Combinatorics.borelWeight i` is strictly positive for all `i ≥ 1`. -/
theorem borelWeight_pos {i : ℕ} (hi : 1 ≤ i) : 0 < borelWeight i := by
  rw [borelWeight_of_pos hi]
  have : (0 : ℝ) < i := by exact_mod_cast hi
  have : (0 : ℝ) < i.factorial := Nat.cast_pos.mpr (Nat.factorial_pos i)
  positivity

/-- `Combinatorics.borelWeight i` is nonnegative for all `i : ℕ`. -/
theorem borelWeight_nonneg (i : ℕ) : 0 ≤ borelWeight i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi <;> [simp; exact (borelWeight_pos hi).le]

/-- Value of `Combinatorics.borelWeight` at `1`: `borelWeight 1 = Real.exp (-1)`. -/
@[simp, grind =]
theorem borelWeight_one : borelWeight 1 = Real.exp (-1) := by
  rw [borelWeight_of_pos le_rfl]; simp

private theorem rpow_neg_half_eq_inv_sqrt {x : ℝ} (hx : 0 < x) :
    x ^ (-(1 / 2 : ℝ)) = (Real.sqrt x)⁻¹ := by
  rw [Real.rpow_neg hx.le, ← Real.sqrt_eq_rpow]

private theorem rpow_neg_three_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(3 / 2 : ℝ)) = (x * Real.sqrt x)⁻¹ := by
  rw [show -(3 / 2 : ℝ) = (-1 : ℝ) + -(1 / 2 : ℝ) by norm_num, Real.rpow_add hx,
    Real.rpow_neg_one, rpow_neg_half_eq_inv_sqrt hx, mul_inv_rev, mul_comm]

private theorem rpow_neg_five_halves_eq {x : ℝ} (hx : 0 < x) :
    x ^ (-(5 / 2 : ℝ)) = (x ^ 2 * Real.sqrt x)⁻¹ := by
  rw [show -(5 / 2 : ℝ) = (-1 : ℝ) + -(3 / 2 : ℝ) by norm_num, Real.rpow_add hx,
    Real.rpow_neg_one, rpow_neg_three_halves_eq hx, ← mul_inv_rev]; congr 1; ring

private theorem inv_sqrt_two_pi_le_one : (Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 :=
  inv_le_one_of_one_le₀
    (by simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 * Real.pi by linarith [Real.two_le_pi]))

private theorem sqrt_two_div_pi_eq :
    Real.sqrt (2 / Real.pi) = 2 * (Real.sqrt (2 * Real.pi))⁻¹ := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num)]
  field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']; linarith

private theorem stirling_ratio_eq {i : ℕ} (hi : 1 ≤ i) :
    Real.exp (-(i : ℝ)) * (i : ℝ) ^ (i - 1) /
        (Real.sqrt (2 * Real.pi * (i : ℝ)) * ((i : ℝ) / Real.exp 1) ^ i) =
      (Real.sqrt (2 * Real.pi))⁻¹ * (i : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  rw [rpow_neg_three_halves_eq hi_pos, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
    div_pow, show Real.exp (-(i : ℝ)) = (Real.exp 1 ^ i)⁻¹ by
      rw [Real.exp_neg, ← Real.exp_natCast_mul, mul_one],
    show (i : ℝ) ^ i = (i : ℝ) * (i : ℝ) ^ (i - 1) by rw [← pow_succ', Nat.sub_add_cancel hi]]
  field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne',
    (Real.sqrt_pos.mpr hi_pos).ne', (pow_ne_zero i (Real.exp_pos 1).ne'),
    (pow_ne_zero (i - 1) hi_pos.ne'), hi_pos.ne']

/-- Robbins–Stirling upper bound for `Combinatorics.borelWeight i` (`1 ≤ i`):
`borelWeight i < (2 * π) ^ (-1/2) * i ^ (-3/2)`. -/
theorem borelWeight_lt_stirling {i : ℕ} (hi : 1 ≤ i) :
    borelWeight i < (Real.sqrt (2 * Real.pi))⁻¹ * (i : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  have hmain_pos : 0 < Real.sqrt (2 * Real.pi * (i : ℝ)) * ((i : ℝ) / Real.exp 1) ^ i := by
    positivity
  have hden := (lt_mul_of_one_lt_right hmain_pos
    (Real.one_lt_exp_iff.mpr (by positivity))).trans (Real.stirling_robbins_lt_factorial hi)
  rw [borelWeight_of_pos hi, ← stirling_ratio_eq hi]
  exact div_lt_div_of_pos_left (by positivity) hmain_pos hden

/-- Robbins–Stirling lower bound for `Combinatorics.borelWeight i` (`1 ≤ i`):
`(2 * π) ^ (-1/2) * i ^ (-3/2) * exp (-1 / (12 * i)) < borelWeight i`. -/
theorem stirling_mul_exp_lt_borelWeight {i : ℕ} (hi : 1 ≤ i) :
    (Real.sqrt (2 * Real.pi))⁻¹ * (i : ℝ) ^ (-(3 / 2 : ℝ)) *
        Real.exp (-(1 / (12 * (i : ℝ)))) < borelWeight i := by
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  rw [borelWeight_of_pos hi, ← stirling_ratio_eq hi,
    Real.exp_neg (1 / (12 * (i : ℝ))), ← div_eq_mul_inv, div_div]
  exact div_lt_div_of_pos_left (by positivity) (Nat.cast_pos.mpr (Nat.factorial_pos i))
    (Real.factorial_lt_stirling_robbins hi)

/-- Sharp Stirling asymptotic for `Combinatorics.borelWeight`:
`|borelWeight i - (2 * π) ^ (-1/2) * i ^ (-3/2)| ≤ C * i ^ (-5/2)` uniformly for all `i ≥ 1`. -/
theorem borelWeight_asymptotic :
    ∃ C > 0, ∀ i : ℕ, 1 ≤ i →
      |borelWeight i - (Real.sqrt (2 * Real.pi))⁻¹ * (i : ℝ) ^ (-(3 / 2 : ℝ))| ≤
        C * (i : ℝ) ^ (-(5 / 2 : ℝ)) := by
  refine ⟨1, one_pos, fun i hi ↦ ?_⟩
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  have hhi := borelWeight_lt_stirling hi
  have hlo : (Real.sqrt (2 * Real.pi))⁻¹ * (i : ℝ) ^ (-(3 / 2 : ℝ)) *
      (1 - 1 / (12 * (i : ℝ))) < borelWeight i :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left
      (by linarith [Real.add_one_le_exp (-(1 / (12 * (i : ℝ))))]) (by positivity))
      (stirling_mul_exp_lt_borelWeight hi)
  rw [abs_of_neg (sub_neg.mpr hhi), neg_sub]
  have hrew : (Real.sqrt (2 * Real.pi))⁻¹ * (i : ℝ) ^ (-(3 / 2 : ℝ)) * (1 / (12 * (i : ℝ))) =
      ((12 * Real.sqrt (2 * Real.pi))⁻¹) * (i : ℝ) ^ (-(5 / 2 : ℝ)) := by
    rw [rpow_neg_three_halves_eq hi_pos, rpow_neg_five_halves_eq hi_pos]
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2 * Real.pi)).ne',
      (Real.sqrt_pos.mpr hi_pos).ne', hi_pos.ne']
  have hconst : (12 * Real.sqrt (2 * Real.pi))⁻¹ ≤ 1 := by
    rw [mul_inv]; linarith [inv_sqrt_two_pi_le_one, Real.sqrt_nonneg (2 * Real.pi)]
  exact (show _ ≤ ((12 * Real.sqrt (2 * Real.pi))⁻¹) * (i : ℝ) ^ (-(5 / 2 : ℝ)) by linarith).trans
    (mul_le_mul_of_nonneg_right hconst (by positivity))

/-- The Borel weights are summable on `ℕ`. -/
theorem summable_borelWeight : Summable borelWeight := by
  have hdom : Summable fun i : ℕ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (i : ℝ) ^ (-(3 / 2 : ℝ)) :=
    ((Real.summable_nat_rpow_inv.mpr (by norm_num : (1 : ℝ) < 3 / 2)).mul_left _).congr
      fun i ↦ by rw [Real.rpow_neg (Nat.cast_nonneg i)]
  refine Summable.of_nonneg_of_le borelWeight_nonneg (fun i ↦ ?_) hdom
  rcases Nat.eq_zero_or_pos i with rfl | hi <;> [simp; exact (borelWeight_lt_stirling hi).le]

private theorem summable_borelWeight_ite (P : ℕ → Prop) [DecidablePred P] :
    Summable fun i : ℕ ↦ if P i then borelWeight i else 0 :=
  summable_borelWeight.of_nonneg_of_le
    (fun i ↦ by split_ifs; exacts [borelWeight_nonneg i, le_rfl])
    (fun i ↦ by split_ifs; exacts [le_rfl, borelWeight_nonneg i])

private theorem Icc_one_succ (m : ℕ) : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
  ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem sum_range_succ_borelWeight (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), borelWeight i = ∑ i ∈ Finset.Icc 1 m, borelWeight i := by
  rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos m), borelWeight_zero, zero_add]
  exact Finset.sum_congr (by ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega) fun _ _ ↦ rfl

/-! ### Uniform one-coordinate marginal, normalized deviation, and Borel difference kernel -/

/-- The uniform one-coordinate marginal probability `μ_n(j)` of a uniformly random parking
function of length `n` taking value `j : Fin n` in its first coordinate. -/
noncomputable def parkingMarginal (n : ℕ) (j : Fin n) : ℝ :=
  (parkingFirstCount n j : ℝ) / ((parkingFunctions n).card : ℝ)

/-- Definitional unfolding of `Combinatorics.parkingMarginal`. -/
theorem parkingMarginal_def (n : ℕ) (j : Fin n) :
    parkingMarginal n j = (parkingFirstCount n j : ℝ) / ((parkingFunctions n).card : ℝ) := by rfl

/-- `Combinatorics.parkingMarginal n j` is nonnegative. -/
theorem parkingMarginal_nonneg (n : ℕ) (j : Fin n) : 0 ≤ parkingMarginal n j := by
  rw [parkingMarginal_def]; positivity

/-- `Combinatorics.parkingMarginal n j` is strictly positive for every `j : Fin n`. -/
theorem parkingMarginal_pos (n : ℕ) (j : Fin n) : 0 < parkingMarginal n j := by
  have hn : 1 ≤ n := Fin.pos j
  rw [parkingMarginal_def]
  have hden : (0 : ℝ) < (parkingFunctions n).card := by rw [card_parkingFunctions]; positivity
  have hlast : 0 < parkingFirstCount n ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [show (⟨m + 1 - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin (m + 1)) = Fin.last m from
      Fin.ext (by simp), parkingFirstCount_last m, card_parkingFunctions]; positivity
  exact div_pos (Nat.cast_pos.mpr (hlast.trans_le (parkingFirstCount_antitone n
    (show j ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ by change j.val ≤ n - 1; omega)))) hden

/-- The one-coordinate marginals sum to `1` for every `n ≥ 1`. -/
theorem sum_parkingMarginal {n : ℕ} (hn : 1 ≤ n) : ∑ j : Fin n, parkingMarginal n j = 1 := by
  simp only [parkingMarginal_def, ← Finset.sum_div]
  have hsum : (∑ j : Fin n, (parkingFirstCount n j : ℝ)) = ((parkingFunctions n).card : ℝ) := by
    exact_mod_cast sum_parkingFirstCount hn
  rw [hsum, div_self (by rw [card_parkingFunctions]; positivity)]

/-- `Combinatorics.parkingMarginal n` is antitone in `j : Fin n`. -/
theorem parkingMarginal_antitone (n : ℕ) : Antitone (parkingMarginal n) := fun _ _ hle ↦ by
  rw [parkingMarginal_def, parkingMarginal_def]
  exact div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (parkingFirstCount_antitone n hle)) (by positivity)

/-- Normalized deviation `g_n(j) = n * μ_n(j) - 1` of the one-coordinate parking marginal from
the uniform distribution `1 / n`. -/
noncomputable def parkingMarginalDev (n : ℕ) (j : Fin n) : ℝ :=
  (n : ℝ) * parkingMarginal n j - 1

/-- Definitional unfolding of `Combinatorics.parkingMarginalDev`. -/
theorem parkingMarginalDev_def (n : ℕ) (j : Fin n) :
    parkingMarginalDev n j = (n : ℝ) * parkingMarginal n j - 1 := by rfl

/-- `Combinatorics.parkingMarginalDev n` is antitone in `j : Fin n`. -/
theorem parkingMarginalDev_antitone (n : ℕ) : Antitone (parkingMarginalDev n) := fun _ _ hle ↦ by
  rw [parkingMarginalDev_def, parkingMarginalDev_def]
  linarith [mul_le_mul_of_nonneg_left (parkingMarginal_antitone n hle) (Nat.cast_nonneg n)]

/-- The normalized deviations `Combinatorics.parkingMarginalDev n` have zero sum for `n ≥ 1`. -/
theorem sum_parkingMarginalDev_eq_zero {n : ℕ} (hn : 1 ≤ n) :
    ∑ j : Fin n, parkingMarginalDev n j = 0 := by
  simp only [parkingMarginalDev_def, Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_parkingMarginal hn, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, sub_self]

/-- Exact value of `Combinatorics.parkingMarginalDev` at slot `0`:
`g_n(0) = (n - 1) / (n + 1)` for all `n ≥ 1`. -/
theorem parkingMarginalDev_zero {n : ℕ} (hn : 1 ≤ n) :
    parkingMarginalDev n ⟨0, hn⟩ = ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
  rw [parkingMarginalDev_def, parkingMarginal_def, card_parkingFunctions]
  have hmul : (((n + 1 : ℕ) : ℝ)) * (parkingFirstCount n ⟨0, hn⟩ : ℝ) =
      2 * ((n + 1 : ℕ) : ℝ) ^ (n - 1) := by exact_mod_cast mul_parkingFirstCount_zero hn
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have hpf0 : (parkingFirstCount n ⟨0, hn⟩ : ℝ) / ((n : ℝ) + 1) ^ (n - 1) =
      2 / ((n : ℝ) + 1) := by
    push_cast at hmul; field_simp [hn1, pow_ne_zero (n - 1) hn1]; linarith
  push_cast; rw [hpf0]; field_simp [hn1]; ring

/-- Exact value of `1 + g_n(n - 1)` at the last slot:
`1 + parkingMarginalDev n (n - 1) = (n / (n + 1)) ^ (n - 1)` for all `n ≥ 1`. -/
theorem one_add_parkingMarginalDev_last {n : ℕ} (hn : 1 ≤ n) :
    1 + parkingMarginalDev n ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ =
      ((n : ℝ) / ((n : ℝ) + 1)) ^ (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [parkingMarginalDev_def, parkingMarginal_def, card_parkingFunctions,
    show (⟨m + 1 - 1, Nat.sub_lt hn Nat.one_pos⟩ : Fin (m + 1)) = Fin.last m from
      Fin.ext (by simp), parkingFirstCount_last m, card_parkingFunctions]
  have h1 : (m + 1 : ℕ) * (m + 1 : ℕ) ^ (m - 1) = (m + 1 : ℕ) ^ m := by
    rcases Nat.eq_zero_or_pos m with rfl | hm <;> [simp; rw [← pow_succ', Nat.sub_add_cancel hm]]
  have h1R : ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ (m - 1) = ((m : ℝ) + 1) ^ m := by exact_mod_cast h1
  push_cast; rw [← mul_div_assoc, h1R, div_pow]; ring

/-- **Reflection symmetry** for `Combinatorics.parkingMarginalDev`: for `n ≥ 2` and `1 ≤ j < n`,
`g_n(j) + g_n(n - j) = -2 / (n + 1)`. -/
theorem parkingMarginalDev_reflection {n : ℕ} (hn : 2 ≤ n) {j : ℕ} (hj1 : 1 ≤ j) (hjn : j < n) :
    parkingMarginalDev n ⟨j, hjn⟩ + parkingMarginalDev n ⟨n - j, by omega⟩ =
      -2 / ((n : ℝ) + 1) := by
  have hrefl : (parkingFirstCount n ⟨j, hjn⟩ : ℝ) + (parkingFirstCount n ⟨n - j, by omega⟩ : ℝ) =
      (parkingFirstCount n ⟨0, by omega⟩ : ℝ) := by
    exact_mod_cast parkingFirstCount_add_reflection hn hj1 hjn
  have h0 := parkingMarginalDev_zero (n := n) (by omega)
  simp only [parkingMarginalDev_def, parkingMarginal_def] at h0 ⊢
  have hsum : (n : ℝ) * ((parkingFirstCount n ⟨j, hjn⟩ : ℝ) / ((parkingFunctions n).card : ℝ)) +
      (n : ℝ) * ((parkingFirstCount n ⟨n - j, by omega⟩ : ℝ) / ((parkingFunctions n).card : ℝ)) =
      (n : ℝ) * ((parkingFirstCount n ⟨0, by omega⟩ : ℝ) / ((parkingFunctions n).card : ℝ)) := by
    rw [← mul_add, ← add_div, hrefl]
  have : ((n : ℝ) - 1) / ((n : ℝ) + 1) - 1 = -2 / ((n : ℝ) + 1) := by
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
  linarith

/-- The Borel difference kernel `δ_n(i) = q_i * q_{n + 1 - i} / q_{n + 1}` for `1 ≤ i ≤ n`,
and `0` outside that range. -/
noncomputable def parkingDelta (n i : ℕ) : ℝ :=
  if 1 ≤ i ∧ i ≤ n then borelWeight i * borelWeight (n + 1 - i) / borelWeight (n + 1) else 0

/-- Definitional unfolding of `Combinatorics.parkingDelta`. -/
theorem parkingDelta_def (n i : ℕ) :
    parkingDelta n i =
      if 1 ≤ i ∧ i ≤ n then borelWeight i * borelWeight (n + 1 - i) / borelWeight (n + 1)
      else 0 := by rfl

/-- Formula for `Combinatorics.parkingDelta n i` on `1 ≤ i ≤ n`. -/
theorem parkingDelta_of_mem {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    parkingDelta n i = borelWeight i * borelWeight (n + 1 - i) / borelWeight (n + 1) := by
  rw [parkingDelta_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi1, hin⟩ h

/-- Symmetry `δ_n(n + 1 - i) = δ_n(i)` for `1 ≤ i ≤ n`. -/
theorem parkingDelta_symm {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) :
    parkingDelta n (n + 1 - i) = parkingDelta n i := by
  rw [parkingDelta_of_mem (by omega) (by omega), parkingDelta_of_mem hi1 hin,
    show n + 1 - (n + 1 - i) = i by omega, mul_comm]

/-- `Combinatorics.parkingDelta n i` is strictly positive for `1 ≤ i ≤ n`. -/
theorem parkingDelta_pos {n i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n) : 0 < parkingDelta n i := by
  rw [parkingDelta_of_mem hi1 hin]
  exact div_pos (mul_pos (borelWeight_pos hi1) (borelWeight_pos (by omega)))
    (borelWeight_pos (by omega))

/-- Exact boundary evaluation `δ_n(1) = (n / (n + 1)) ^ (n - 1)` for all `n ≥ 1`. -/
theorem parkingDelta_one {n : ℕ} (hn : 1 ≤ n) :
    parkingDelta n 1 = ((n : ℝ) / ((n : ℝ) + 1)) ^ (n - 1) := by
  rw [parkingDelta_of_mem le_rfl hn, show n + 1 - 1 = n by omega,
    borelWeight_one, borelWeight_of_pos hn, borelWeight_of_pos (by omega)]
  have hexp : Real.exp (-1) * Real.exp (-(n : ℝ)) = Real.exp (-((n + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1; push_cast; ring
  have hfac : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  rw [show n + 1 - 1 = n from Nat.add_sub_cancel n 1, hfac, div_pow,
    show Real.exp (-1) * (Real.exp (-(n : ℝ)) * (n : ℝ) ^ (n - 1) / (n.factorial : ℝ)) =
      Real.exp (-((n + 1 : ℕ) : ℝ)) * (n : ℝ) ^ (n - 1) / (n.factorial : ℝ) by rw [← hexp]; ring,
    show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring,
    show ((n : ℝ) + 1) ^ n = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel hn]]
  field_simp [(by positivity : (n : ℝ) + 1 ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), (Real.exp_pos _).ne']

/-- **Consecutive-difference identity** for `Combinatorics.parkingMarginalDev`:
for `j.1 + 1 < n`, `g_n(j) - g_n(j + 1) = δ_n(j + 1)`. -/
theorem parkingMarginalDev_sub_succ {n : ℕ} (j : Fin n) (hj : j.val + 1 < n) :
    parkingMarginalDev n j - parkingMarginalDev n ⟨j.val + 1, hj⟩ = parkingDelta n (j.val + 1) := by
  let i : ℕ := j.val + 1
  have hi1 : 1 ≤ i := Nat.succ_pos j.val; have hin : i ≤ n := le_of_lt hj
  have hni : 1 ≤ n + 1 - i := by omega
  have hsubR : (parkingFirstCount n j : ℝ) - (parkingFirstCount n ⟨j.val + 1, hj⟩ : ℝ) =
      ((n - 1).choose j.val : ℝ) * ((parkingFunctions j.val).card : ℝ) *
        ((parkingFunctions (n - 1 - j.val)).card : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (parkingFirstCount_sub_succ j hj)
    push_cast at h; linarith
  have hcard_pf : ∀ m : ℕ, 1 ≤ m → (m : ℝ) * ((parkingFunctions (m - 1)).card : ℝ) =
      (m : ℝ) ^ (m - 1) := fun m hm ↦ by
    rw [card_parkingFunctions, Nat.sub_add_cancel hm]
    rcases eq_or_lt_of_le hm with rfl | hgt
    · simp
    · push_cast; rw [← pow_succ', show m - 1 - 1 + 1 = m - 1 by omega]
  have hpf1 : (i : ℝ) * ((parkingFunctions j.val).card : ℝ) = (i : ℝ) ^ j.val := by
    simpa [i] using hcard_pf i hi1
  have hpf2 : ((n + 1 - i : ℕ) : ℝ) * ((parkingFunctions (n - 1 - j.val)).card : ℝ) =
      ((n + 1 - i : ℕ) : ℝ) ^ (n - 1 - j.val) := by
    rw [show n - 1 - j.val = n + 1 - i - 1 by omega]; exact hcard_pf (n + 1 - i) hni
  have hch : ((n - 1).choose j.val : ℝ) * (j.val.factorial : ℝ) * ((n - 1 - j.val).factorial : ℝ) =
      ((n - 1).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (show j.val ≤ n - 1 by omega)
  have hfac_n : ((n + 1).factorial : ℝ) = ((n : ℝ) + 1) * (n : ℝ) * ((n - 1).factorial : ℝ) := by
    exact_mod_cast (show (n + 1).factorial = (n + 1) * n * (n - 1).factorial by
      rw [Nat.factorial_succ, mul_assoc, Nat.mul_factorial_pred (by omega)])
  have hfac_i : (i.factorial : ℝ) = (i : ℝ) * (j.val.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ j.val
  have hfac_ni : ((n + 1 - i).factorial : ℝ) =
      ((n + 1 - i : ℕ) : ℝ) * ((n - 1 - j.val).factorial : ℝ) := by
    exact_mod_cast (show (n + 1 - i).factorial = (n + 1 - i) * (n - 1 - j.val).factorial by
      rw [show n - 1 - j.val = (n + 1 - i) - 1 by omega, Nat.mul_factorial_pred (by omega)])
  have hexp : Real.exp (-(i : ℝ)) * Real.exp (-((n + 1 - i : ℕ) : ℝ)) =
      Real.exp (-((n + 1 : ℕ) : ℝ)) := by
    rw [← Real.exp_add]; congr 1
    have : (i : ℝ) + ((n + 1 - i : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show i + (n + 1 - i) = n + 1 by omega)
    linarith
  rw [parkingMarginalDev_def, parkingMarginalDev_def, parkingMarginal_def, parkingMarginal_def,
    card_parkingFunctions, parkingDelta_of_mem hi1 hin,
    borelWeight_of_pos hi1, borelWeight_of_pos hni, borelWeight_of_pos (by omega)]
  have hlhs : (n : ℝ) * ((parkingFirstCount n j : ℝ) / (((n + 1) ^ (n - 1) : ℕ) : ℝ)) - 1 -
      ((n : ℝ) * ((parkingFirstCount n ⟨j.val + 1, hj⟩ : ℝ) / (((n + 1) ^ (n - 1) : ℕ) : ℝ)) - 1) =
      (n : ℝ) * ((parkingFirstCount n j : ℝ) - (parkingFirstCount n ⟨j.val + 1, hj⟩ : ℝ)) /
        ((n : ℝ) + 1) ^ (n - 1) := by push_cast; ring
  change _ = Real.exp (-(i : ℝ)) * (i : ℝ) ^ (i - 1) / (i.factorial : ℝ) *
    (Real.exp (-((n + 1 - i : ℕ) : ℝ)) * ((n + 1 - i : ℕ) : ℝ) ^ (n + 1 - i - 1) /
      ((n + 1 - i).factorial : ℝ)) /
    (Real.exp (-((n + 1 : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ (n + 1 - 1) / ((n + 1).factorial : ℝ))
  rw [hlhs, hsubR, show i - 1 = j.val from rfl, show n + 1 - i - 1 = n - 1 - j.val by omega,
    show n + 1 - 1 = n from Nat.add_sub_cancel n 1]
  have hnum : Real.exp (-(i : ℝ)) * (i : ℝ) ^ j.val / (i.factorial : ℝ) *
      (Real.exp (-((n + 1 - i : ℕ) : ℝ)) * ((n + 1 - i : ℕ) : ℝ) ^ (n - 1 - j.val) /
        ((n + 1 - i).factorial : ℝ)) =
      Real.exp (-((n + 1 : ℕ) : ℝ)) *
        ((i : ℝ) ^ j.val * ((n + 1 - i : ℕ) : ℝ) ^ (n - 1 - j.val)) /
        ((i.factorial : ℝ) * ((n + 1 - i).factorial : ℝ)) := by rw [← hexp]; ring
  rw [hnum, show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by push_cast; ring, hfac_n, hfac_i, hfac_ni,
    ← hpf1, ← hpf2, ← hch,
    show ((n : ℝ) + 1) ^ n = ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ (n - 1) by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]]
  field_simp [(Real.exp_pos _).ne', (Nat.cast_ne_zero.mpr (by omega : i ≠ 0)),
    (Nat.cast_ne_zero.mpr (by omega : n + 1 - i ≠ 0)), (by positivity : (n : ℝ) + 1 ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j.val)),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1 - j.val)))]

/-- Telescoping representation of `Combinatorics.parkingMarginalDev`: for every `j : Fin n`,
`g_n(j) = g_n(0) - ∑_{i=1}^{j} δ_n(i)`. -/
theorem parkingMarginalDev_eq_zero_sub_sum_delta {n : ℕ} (j : Fin n) :
    parkingMarginalDev n j =
      parkingMarginalDev n ⟨0, Fin.pos j⟩ - ∑ i ∈ Finset.Icc 1 j.val, parkingDelta n i := by
  suffices ∀ k : ℕ, (hk : k < n) →
      parkingMarginalDev n ⟨k, hk⟩ =
        parkingMarginalDev n ⟨0, by omega⟩ - ∑ i ∈ Finset.Icc 1 k, parkingDelta n i from
    this j.val j.isLt
  intro k; induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro hk; have hprev := ih (by omega)
    have hstep := parkingMarginalDev_sub_succ (n := n) ⟨k, by omega⟩ hk
    rw [Icc_one_succ, Finset.sum_insert (by simp)]; dsimp only at hstep; linarith

/-- Total sum of the Borel difference kernel:
`∑_{i=1}^{n} δ_n(i) = 2 * n / (n + 1)` for every `n ≥ 1`. -/
theorem sum_parkingDelta {n : ℕ} (hn : 1 ≤ n) :
    ∑ i ∈ Finset.Icc 1 n, parkingDelta n i = 2 * (n : ℝ) / ((n : ℝ) + 1) := by
  rw [show Finset.Icc 1 n = insert n (Finset.Icc 1 (n - 1)) by
        ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
  have htel := parkingMarginalDev_eq_zero_sub_sum_delta (n := n) ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
  have h0 := parkingMarginalDev_zero hn; have hlast := one_add_parkingMarginalDev_last hn
  have hdn : parkingDelta n n = ((n : ℝ) / ((n : ℝ) + 1)) ^ (n - 1) := by
    simpa [show n + 1 - 1 = n from Nat.add_sub_cancel n 1, parkingDelta_one hn] using
      parkingDelta_symm (n := n) le_rfl hn
  dsimp only at htel
  have hsum_prev : ∑ i ∈ Finset.Icc 1 (n - 1), parkingDelta n i =
      ((n : ℝ) - 1) / ((n : ℝ) + 1) - (((n : ℝ) / ((n : ℝ) + 1)) ^ (n - 1) - 1) := by linarith
  rw [hsum_prev, hdn]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring

/-! ### Asymptotics of `parkingDelta`, Borel total mass, and Borel tails -/

private theorem exp_le_one_add_two_mul {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2) :
    Real.exp v ≤ 1 + 2 * v := by
  have h1 : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
  have hpos : 0 < 1 - v := by linarith
  have h2 : Real.exp v ≤ (1 - v)⁻¹ := by
    rw [← inv_inv (Real.exp v), ← Real.exp_neg]; exact inv_anti₀ hpos h1
  have h3 : (1 - v)⁻¹ ≤ 1 + 2 * v := by
    rw [inv_le_comm₀ hpos (by linarith)]
    nlinarith [mul_nonneg hv0 (show 0 ≤ 1 - 2 * v by linarith),
      inv_mul_cancel₀ (show (1 + 2 * v) ≠ 0 by linarith),
      show (1 - v) * (1 + 2 * v) = 1 + v * (1 - 2 * v) by ring]
  exact h2.trans h3

private theorem parkingDelta_sub_borelWeight_le {n i : ℕ} (hn : 2 ≤ n) (hi1 : 1 ≤ i)
    (h2i : 2 * i ≤ n + 1) :
    |parkingDelta n i - borelWeight i| ≤ 10 * borelWeight i * ((i : ℝ) / (n : ℝ)) := by
  let m : ℕ := n + 1 - i; have hm1 : 1 ≤ m := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi1
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
  have h2mR : (n : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : n < 2 * m)
  have hi1R : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1
  have hqi_pos : 0 < borelWeight i := borelWeight_pos hi1
  have hqn1_pos : 0 < borelWeight (n + 1) := borelWeight_pos (by omega)
  have hpi_pos : 0 < (Real.sqrt (2 * Real.pi))⁻¹ := by positivity
  rw [show parkingDelta n i - borelWeight i =
      borelWeight i * (borelWeight m / borelWeight (n + 1) - 1) by
        rw [parkingDelta_of_mem hi1 (by omega)]; ring, abs_mul, abs_of_pos hqi_pos]
  suffices |borelWeight m / borelWeight (n + 1) - 1| ≤ 10 * ((i : ℝ) / (n : ℝ)) by
    nlinarith [mul_le_mul_of_nonneg_left this hqi_pos.le]
  have hlo : 1 - (i : ℝ) / (n : ℝ) ≤ borelWeight m / borelWeight (n + 1) := by
    have hdiv := (div_lt_div_of_pos_right (stirling_mul_exp_lt_borelWeight hm1)
      (by positivity : 0 < (Real.sqrt (2 * Real.pi))⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)))).trans
      (div_lt_div_of_pos_left (borelWeight_pos hm1) hqn1_pos
        (borelWeight_lt_stirling (i := n + 1) (by omega)))
    have hpow_ge : (1 : ℝ) ≤ (m : ℝ) ^ (-(3 / 2 : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rw [one_le_div (by positivity), Real.rpow_neg hm_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (by positivity)
        (Real.rpow_le_rpow hm_pos.le (by exact_mod_cast (by omega : m ≤ n + 1)) (by norm_num))
    rw [show ((Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(1 / (12 * (m : ℝ))))) /
        ((Real.sqrt (2 * Real.pi))⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) =
        ((m : ℝ) ^ (-(3 / 2 : ℝ)) / ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) *
          Real.exp (-(1 / (12 * (m : ℝ)))) by field_simp [hpi_pos.ne']] at hdiv
    have h12m : 1 / (12 * (m : ℝ)) ≤ (i : ℝ) / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    have hexp_ge : 1 - 1 / (12 * (m : ℝ)) ≤ Real.exp (-(1 / (12 * (m : ℝ)))) := by
      linarith [Real.add_one_le_exp (-(1 / (12 * (m : ℝ))))]
    linarith [hexp_ge.trans (le_mul_of_one_le_left (Real.exp_nonneg _) hpow_ge)]
  have hhi : borelWeight m / borelWeight (n + 1) ≤ 1 + 10 * ((i : ℝ) / (n : ℝ)) := by
    let u : ℝ := (i : ℝ) / (m : ℝ); let v : ℝ := 1 / (12 * ((n + 1 : ℕ) : ℝ))
    have hdiv := (div_lt_div_of_pos_right (borelWeight_lt_stirling hm1) hqn1_pos).trans
      (div_lt_div_of_pos_left (by positivity) (by positivity)
        (stirling_mul_exp_lt_borelWeight (i := n + 1) (by omega)))
    have hu0 : 0 < u := div_pos hi_pos hm_pos
    have hu1 : u ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast (by omega : i ≤ m))
    have hu_n : u ≤ 2 * ((i : ℝ) / (n : ℝ)) := by
      dsimp only [u]; rw [mul_div_assoc', div_le_div_iff₀ hm_pos hn_pos]; nlinarith
    have hv_le : v ≤ 1 / 36 := by
      have hn3 : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ n + 1)
      dsimp only [v]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    have hv_n : v ≤ (i : ℝ) / (n : ℝ) := by
      have hn1_ge : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ n + 1)
      dsimp only [v]; rw [div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
    have h1u : 1 + u = ((n + 1 : ℕ) : ℝ) / (m : ℝ) := by
      have : (m : ℝ) + (i : ℝ) = ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast (show m + i = n + 1 by omega)
      dsimp only [u]; field_simp [hm_pos.ne']; linarith
    have hrpow_eq : ((Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ))) /
        ((Real.sqrt (2 * Real.pi))⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) * Real.exp (-v)) =
        (1 + u) ^ (3 / 2 : ℝ) * Real.exp v := by
      rw [h1u, Real.div_rpow (by positivity) hm_pos.le, Real.rpow_neg hm_pos.le,
        Real.rpow_neg (by positivity), Real.exp_neg]
      field_simp [hpi_pos.ne', (Real.rpow_pos_of_pos hm_pos _).ne',
        (Real.rpow_pos_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)) _).ne', (Real.exp_pos v).ne']
    change borelWeight m / borelWeight (n + 1) < _ at hdiv
    rw [show ((Real.sqrt (2 * Real.pi))⁻¹ * (m : ℝ) ^ (-(3 / 2 : ℝ))) /
        ((Real.sqrt (2 * Real.pi))⁻¹ * ((n + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) *
          Real.exp (-(1 / (12 * ((n + 1 : ℕ) : ℝ))))) = (1 + u) ^ (3 / 2 : ℝ) * Real.exp v from
      hrpow_eq] at hdiv
    have hpow_le : (1 + u) ^ (3 / 2 : ℝ) ≤ 1 + 3 * u := by
      have h1 := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 1 + u by linarith)
        (show (3 / 2 : ℝ) ≤ 2 by norm_num)
      rw [Real.rpow_two] at h1; nlinarith
    have hprod := mul_le_mul hpow_le (exp_le_one_add_two_mul (by positivity) (by linarith))
      (Real.exp_nonneg v) (by linarith)
    nlinarith
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

/-- Uniform first-half asymptotic for `Combinatorics.parkingDelta`:
`|δ_n(i) - q_i| ≤ C * q_i * (i / n)` for all `n ≥ 2` and `1 ≤ i` with `2 * i ≤ n + 1`. -/
theorem parkingDelta_asymptotic :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ i : ℕ, 1 ≤ i → 2 * i ≤ n + 1 →
      |parkingDelta n i - borelWeight i| ≤ C * borelWeight i * ((i : ℝ) / (n : ℝ)) :=
  ⟨10, by norm_num, fun _ hn _ hi1 h2i ↦ parkingDelta_sub_borelWeight_le hn hi1 h2i⟩

private theorem sum_inv_sqrt_le (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, (1 : ℝ) / Real.sqrt (i : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Icc_one_succ, Finset.sum_insert (by simp)]
    have ha_pos : 0 < Real.sqrt ((N + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hsq : Real.sqrt ((N + 1 : ℕ) : ℝ) ^ 2 - Real.sqrt (N : ℝ) ^ 2 = 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt (Nat.cast_nonneg _)]; push_cast; ring
    have hstep : (1 : ℝ) / Real.sqrt ((N + 1 : ℕ) : ℝ) ≤
        2 * (Real.sqrt ((N + 1 : ℕ) : ℝ) - Real.sqrt (N : ℝ)) := by
      rw [div_le_iff₀ ha_pos]
      nlinarith [Real.sqrt_nonneg (N : ℝ),
        Real.sqrt_le_sqrt (show (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ) by exact_mod_cast Nat.le_succ N)]
    linarith

private theorem abs_sum_delta_sub_borelWeight_le {n j : ℕ} (hn : 2 ≤ n) (h2j : 2 * j ≤ n + 1) :
    |∑ i ∈ Finset.Icc 1 j, (parkingDelta n i - borelWeight i)| ≤
      20 * Real.sqrt (j : ℝ) / (n : ℝ) := by
  calc |∑ i ∈ Finset.Icc 1 j, (parkingDelta n i - borelWeight i)|
      ≤ ∑ i ∈ Finset.Icc 1 j, |parkingDelta n i - borelWeight i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.Icc 1 j, (10 / (n : ℝ)) * (1 / Real.sqrt (i : ℝ)) :=
        Finset.sum_le_sum fun i hi ↦ by
          have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
          have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi1
          have h1 : |parkingDelta n i - borelWeight i| ≤
              (10 / (n : ℝ)) * (borelWeight i * (i : ℝ)) :=
            (parkingDelta_sub_borelWeight_le hn hi1
              (by have := (Finset.mem_Icc.mp hi).2; omega)).trans_eq (by ring)
          have hqi1 : borelWeight i ≤ (i : ℝ) ^ (-(3 / 2 : ℝ)) :=
            (borelWeight_lt_stirling hi1).le.trans
              (mul_le_of_le_one_left (by positivity) inv_sqrt_two_pi_le_one)
          have hprod : borelWeight i * (i : ℝ) ≤ 1 / Real.sqrt (i : ℝ) :=
            (mul_le_mul_of_nonneg_right hqi1 hi_pos.le).trans_eq (by
              rw [rpow_neg_three_halves_eq hi_pos]
              field_simp [hi_pos.ne', (Real.sqrt_pos.mpr hi_pos).ne'])
          exact h1.trans (mul_le_mul_of_nonneg_left hprod (by positivity))
    _ = (10 / (n : ℝ)) * ∑ i ∈ Finset.Icc 1 j, 1 / Real.sqrt (i : ℝ) := by rw [Finset.mul_sum]
    _ ≤ (10 / (n : ℝ)) * (2 * Real.sqrt (j : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_sqrt_le j) (by positivity)
    _ = 20 * Real.sqrt (j : ℝ) / (n : ℝ) := by ring

private theorem sum_parkingDelta_half (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, parkingDelta (2 * N) i = (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · have htot := sum_parkingDelta (n := 2 * N) (by omega)
    have hsplit : Finset.Icc 1 (2 * N) = Finset.Icc 1 N ∪ Finset.Icc (N + 1) (2 * N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (2 * N)) :=
      Finset.disjoint_left.mpr fun m h1 h2 ↦ by
        have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Icc.mp h2).1; omega
    have hsymm : ∑ i ∈ Finset.Icc (N + 1) (2 * N), parkingDelta (2 * N) i =
        ∑ i ∈ Finset.Icc 1 N, parkingDelta (2 * N) i :=
      Finset.sum_bij (fun i _ ↦ 2 * N + 1 - i)
        (fun i hi ↦ by have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
        (fun i₁ h1 i₂ h2 heq ↦ by
          have := Finset.mem_Icc.mp h1; have := Finset.mem_Icc.mp h2; omega)
        (fun i hi ↦ ⟨2 * N + 1 - i,
          by have := Finset.mem_Icc.mp hi; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
          by have := Finset.mem_Icc.mp hi; omega⟩)
        (fun i hi ↦ (parkingDelta_symm (n := 2 * N)
          (by have := Finset.mem_Icc.mp hi; omega) (by have := Finset.mem_Icc.mp hi; omega)).symm)
    rw [hsplit, Finset.sum_union hdisj, hsymm] at htot; push_cast at htot
    linarith [show 2 * (2 * (N : ℝ)) / (2 * (N : ℝ) + 1) =
      2 * ((2 * (N : ℝ)) / (2 * (N : ℝ) + 1)) by ring]

/-- **Borel probability normalization**: the Borel(1) weights sum to `1`. -/
theorem hasSum_borelWeight : HasSum borelWeight 1 := by
  rw [summable_borelWeight.hasSum_iff_tendsto_nat]
  have hmain : Tendsto (fun N : ℕ ↦ (2 * (N : ℝ)) / (2 * (N : ℝ) + 1)) atTop (𝓝 1) := by
    have hinv : Tendsto (fun N : ℕ ↦ (1 : ℝ) / (2 * (N : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
    rw [show (fun N : ℕ ↦ (2 * (N : ℝ)) / (2 * (N : ℝ) + 1)) =
        fun N : ℕ ↦ 1 - 1 / (2 * (N : ℝ) + 1) by
      funext N; field_simp [(by positivity : 2 * (N : ℝ) + 1 ≠ 0)]; ring]
    simpa using tendsto_const_nhds.sub hinv
  have herr : Tendsto (fun N : ℕ ↦ 10 / Real.sqrt (N : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hbound : ∀ N : ℕ, 1 ≤ N →
      |(2 * (N : ℝ)) / (2 * (N : ℝ) + 1) - ∑ i ∈ Finset.range (N + 1), borelWeight i| ≤
        10 / Real.sqrt (N : ℝ) := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [sum_range_succ_borelWeight N, ← sum_parkingDelta_half N, ← Finset.sum_sub_distrib]
    refine (abs_sum_delta_sub_borelWeight_le (by omega) (by omega)).trans_eq ?_
    have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
    push_cast; field_simp [hN_pos.ne', (Real.sqrt_pos.mpr hN_pos).ne']; linarith
  exact (tendsto_add_atTop_iff_nat 1).mp <|
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hmain.sub herr)
      (by simpa using hmain.add herr)
      (by filter_upwards [eventually_ge_atTop 1] with N hN; linarith [(abs_le.mp (hbound N hN)).2])
      (by filter_upwards [eventually_ge_atTop 1] with N hN; linarith [(abs_le.mp (hbound N hN)).1])

/-- The infinite series of `Combinatorics.borelWeight` evaluates to `1`. -/
@[simp]
theorem tsum_borelWeight : ∑' i : ℕ, borelWeight i = 1 := hasSum_borelWeight.tsum_eq

private theorem rpow_neg_three_halves_sub_diff {i : ℕ} (hi : 1 ≤ i) :
    0 < (i : ℝ) ^ (-(3 / 2 : ℝ)) -
        2 * ((i : ℝ) ^ (-(1 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      (i : ℝ) ^ (-(3 / 2 : ℝ)) -
          2 * ((i : ℝ) ^ (-(1 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) ≤
        (3 / 4 : ℝ) * (i : ℝ) ^ (-(5 / 2 : ℝ)) := by
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  have hi1_pos : (0 : ℝ) < (i + 1 : ℕ) := by positivity
  let a := Real.sqrt (i : ℝ); let b := Real.sqrt ((i + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hi_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hi1_pos
  have ha2 : a ^ 2 = (i : ℝ) := Real.sq_sqrt hi_pos.le
  have hb2 : b ^ 2 = (i : ℝ) + 1 := by
    change Real.sqrt ((i + 1 : ℕ) : ℝ) ^ 2 = _; rw [Real.sq_sqrt hi1_pos.le]; push_cast; ring
  have hab : a < b := Real.sqrt_lt_sqrt hi_pos.le (by exact_mod_cast Nat.lt_succ_self i)
  have hdiff_id : (i : ℝ) ^ (-(3 / 2 : ℝ)) -
        2 * ((i : ℝ) ^ (-(1 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) =
      (a * b - a ^ 2 + 1) / (a ^ 3 * b * (a + b)) := by
    rw [rpow_neg_three_halves_eq hi_pos, rpow_neg_half_eq_inv_sqrt hi_pos,
      rpow_neg_half_eq_inv_sqrt hi1_pos]
    change ((i : ℝ) * a)⁻¹ - 2 * (a⁻¹ - b⁻¹) = _; rw [← ha2]
    field_simp [ha_pos.ne', hb_pos.ne', (by positivity : a + b ≠ 0)]; nlinarith
  rw [hdiff_id]
  refine ⟨div_pos (by nlinarith) (by positivity), ?_⟩
  rw [rpow_neg_five_halves_eq hi_pos]
  change _ ≤ (3 / 4 : ℝ) * ((i : ℝ) ^ 2 * a)⁻¹
  rw [← ha2, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
  have hba : (b - a) * (a + b) = 1 := by nlinarith
  have hnum : a * b - a ^ 2 + 1 ≤ 3 / 2 := by nlinarith
  have hden : 2 * a ^ 5 ≤ a ^ 3 * b * (a + b) := by
    nlinarith [pow_pos ha_pos 3, show 2 * a ^ 2 ≤ b * (a + b) by nlinarith]
  nlinarith [pow_pos ha_pos 5]

private theorem rpow_neg_five_halves_le_two_mul_diff {i : ℕ} (hi : 1 ≤ i) :
    (i : ℝ) ^ (-(5 / 2 : ℝ)) ≤
      2 * ((i : ℝ) ^ (-(3 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
  have hi_pos : (0 : ℝ) < i := by exact_mod_cast hi
  have hi1_pos : (0 : ℝ) < (i + 1 : ℕ) := by positivity
  let a := Real.sqrt (i : ℝ); let b := Real.sqrt ((i + 1 : ℕ) : ℝ)
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hi_pos
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hi1_pos
  have ha2 : a ^ 2 = (i : ℝ) := Real.sq_sqrt hi_pos.le
  have hb2 : b ^ 2 = (i : ℝ) + 1 := by
    change Real.sqrt ((i + 1 : ℕ) : ℝ) ^ 2 = _; rw [Real.sq_sqrt hi1_pos.le]; push_cast; ring
  have ha1 : 1 ≤ a ^ 2 := by rw [ha2]; exact_mod_cast hi
  have hdiff_id : (i : ℝ) ^ (-(3 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
      (b ^ 2 + a * b + a ^ 2) / (a ^ 3 * b ^ 3 * (a + b)) := by
    rw [rpow_neg_three_halves_eq hi_pos, rpow_neg_three_halves_eq hi1_pos]
    change ((i : ℝ) * a)⁻¹ - (((i + 1 : ℕ) : ℝ) * b)⁻¹ = _
    have hi1_eq : ((i + 1 : ℕ) : ℝ) = b ^ 2 := by push_cast; linarith
    have hcub : (b ^ 3 - a ^ 3) * (a + b) = b ^ 2 + a * b + a ^ 2 := by
      rw [show (b ^ 3 - a ^ 3) * (a + b) = (b ^ 2 - a ^ 2) * (b ^ 2 + a * b + a ^ 2) by ring,
        show b ^ 2 - a ^ 2 = 1 by linarith, one_mul]
    rw [← ha2, hi1_eq]; field_simp [ha_pos.ne', hb_pos.ne', (by positivity : a + b ≠ 0)]; linarith
  rw [hdiff_id, rpow_neg_five_halves_eq hi_pos]
  change ((i : ℝ) ^ 2 * a)⁻¹ ≤ _
  rw [← ha2, inv_eq_one_div, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_right (show b ^ 2 ≤ 2 * a ^ 2 by linarith)
    (show 0 ≤ a * b + b ^ 2 by positivity)]

private theorem hasSum_telescoping_rpow {p : ℝ} (hp : 0 < p) {j : ℕ} (hj : 1 ≤ j) :
    HasSum (fun i : ℕ ↦ if j ≤ i then (i : ℝ) ^ (-p) - ((i + 1 : ℕ) : ℝ) ^ (-p) else 0)
      ((j : ℝ) ^ (-p)) := by
  have hlim : Tendsto (fun N : ℕ ↦ ((N + j : ℕ) : ℝ) ^ (-p)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hp).comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat j))
  have hsum_range : ∀ N : ℕ,
      ∑ i ∈ Finset.range (N + j),
          (if j ≤ i then (i : ℝ) ^ (-p) - ((i + 1 : ℕ) : ℝ) ^ (-p) else 0) =
        (j : ℝ) ^ (-p) - ((N + j : ℕ) : ℝ) ^ (-p) := fun N ↦ by
    induction N with
    | zero =>
      simp only [zero_add, sub_self]
      exact Finset.sum_eq_zero fun i hi ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le_of_gt (Finset.mem_range.mp hi))
    | succ N ih =>
      rw [show N + 1 + j = N + j + 1 by omega, Finset.sum_range_succ, ih,
        ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_left j N) h]; ring
  have hnonneg : ∀ i : ℕ,
      0 ≤ if j ≤ i then (i : ℝ) ^ (-p) - ((i + 1 : ℕ) : ℝ) ^ (-p) else 0 := fun i ↦ by
    split_ifs with hji
    · have hi_pos : (0 : ℝ) < i := by exact_mod_cast (hj.trans hji)
      rw [sub_nonneg, Real.rpow_neg hi_pos.le, Real.rpow_neg (by positivity)]
      exact inv_anti₀ (Real.rpow_pos_of_pos hi_pos p)
        (Real.rpow_le_rpow hi_pos.le (by exact_mod_cast Nat.le_succ i) hp.le)
    · exact le_rfl
  have hsumm : Summable fun i : ℕ ↦
      if j ≤ i then (i : ℝ) ^ (-p) - ((i + 1 : ℕ) : ℝ) ^ (-p) else 0 :=
    summable_of_sum_range_le hnonneg fun M ↦
      ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right M j))
        fun _ _ _ ↦ hnonneg _).trans_eq (hsum_range M)).trans
        (sub_le_self _ (Real.rpow_nonneg (Nat.cast_nonneg _) _))
  have hsub : Tendsto (fun N : ℕ ↦ ∑ i ∈ Finset.range (N + j),
        (if j ≤ i then (i : ℝ) ^ (-p) - ((i + 1 : ℕ) : ℝ) ^ (-p) else 0))
      atTop (𝓝 ((j : ℝ) ^ (-p))) := by
    simp_rw [hsum_range]; simpa using tendsto_const_nhds.sub hlim
  exact hsumm.hasSum_iff_tendsto_nat.mpr ((tendsto_add_atTop_iff_nat j).mp hsub)

private theorem tsum_tail_rpow_neg_five_halves_le {j : ℕ} (hj : 1 ≤ j) :
    (∑' i : ℕ, if j ≤ i then (i : ℝ) ^ (-(5 / 2 : ℝ)) else 0) ≤
      2 * (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
  have htel := (hasSum_telescoping_rpow (p := 3 / 2) (by norm_num) hj).mul_left 2
  have hle : ∀ i : ℕ, (if j ≤ i then (i : ℝ) ^ (-(5 / 2 : ℝ)) else 0) ≤
      2 * (if j ≤ i then (i : ℝ) ^ (-(3 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) else 0) :=
    fun i ↦ by
      split_ifs with hji
      · exact rpow_neg_five_halves_le_two_mul_diff (hj.trans hji)
      · simp
  have hdom : Summable fun i : ℕ ↦ if j ≤ i then (i : ℝ) ^ (-(5 / 2 : ℝ)) else 0 :=
    htel.summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) hle
  exact (hdom.tsum_le_tsum hle htel.summable).trans_eq htel.tsum_eq

/-- **Borel tail asymptotic**: uniformly for all `j ≥ 1`,
`|∑'_{i ≥ j} borelWeight i - √(2 / π) * j ^ (-1/2)| ≤ C * j ^ (-3/2)`. -/
theorem borelWeight_tail_asymptotic :
    ∃ C > 0, ∀ j : ℕ, 1 ≤ j →
      |(∑' i : ℕ, if j ≤ i then borelWeight i else 0) -
          Real.sqrt (2 / Real.pi) * (j : ℝ) ^ (-(1 / 2 : ℝ))| ≤
        C * (j : ℝ) ^ (-(3 / 2 : ℝ)) := by
  obtain ⟨C₁, hC₁, hbw⟩ := borelWeight_asymptotic
  refine ⟨2 * (C₁ + 1), by positivity, fun j hj ↦ ?_⟩
  let f : ℕ → ℝ := fun i ↦ if j ≤ i then borelWeight i else 0
  let g : ℕ → ℝ := fun i ↦ Real.sqrt (2 / Real.pi) *
    (if j ≤ i then (i : ℝ) ^ (-(1 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) else 0)
  let h : ℕ → ℝ := fun i ↦ if j ≤ i then (C₁ + 1) * (i : ℝ) ^ (-(5 / 2 : ℝ)) else 0
  have htel : HasSum g (Real.sqrt (2 / Real.pi) * (j : ℝ) ^ (-(1 / 2 : ℝ))) :=
    (hasSum_telescoping_rpow (p := 1 / 2) (by norm_num) hj).mul_left (Real.sqrt (2 / Real.pi))
  have hsum_f : Summable f := summable_borelWeight_ite (j ≤ ·)
  have hsum_h : Summable h := by
    have htel3 := (hasSum_telescoping_rpow (p := 3 / 2) (by norm_num) hj).mul_left 2
    have h5 : Summable fun i : ℕ ↦ if j ≤ i then (i : ℝ) ^ (-(5 / 2 : ℝ)) else 0 :=
      htel3.summable.of_nonneg_of_le (fun i ↦ by split_ifs <;> positivity) fun i ↦ by
        split_ifs with hji
        · exact rpow_neg_five_halves_le_two_mul_diff (hj.trans hji)
        · simp
    exact (h5.mul_left (C₁ + 1)).congr fun i ↦ by dsimp only [h]; split_ifs <;> ring
  have hpt : ∀ i : ℕ, |f i - g i| ≤ h i := fun i ↦ by
    dsimp only [f, g, h]; split_ifs with hji
    · have hi1 : 1 ≤ i := hj.trans hji
      have h1 := hbw i hi1; have h2 := rpow_neg_three_halves_sub_diff hi1
      rw [show borelWeight i - Real.sqrt (2 / Real.pi) *
            ((i : ℝ) ^ (-(1 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) =
          (borelWeight i - (Real.sqrt (2 * Real.pi))⁻¹ * (i : ℝ) ^ (-(3 / 2 : ℝ))) +
          (Real.sqrt (2 * Real.pi))⁻¹ * ((i : ℝ) ^ (-(3 / 2 : ℝ)) -
            2 * ((i : ℝ) ^ (-(1 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) by
        rw [sqrt_two_div_pi_eq]; ring]
      have hsec : |(Real.sqrt (2 * Real.pi))⁻¹ * ((i : ℝ) ^ (-(3 / 2 : ℝ)) -
          2 * ((i : ℝ) ^ (-(1 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))))| ≤
          (3 / 4 : ℝ) * (i : ℝ) ^ (-(5 / 2 : ℝ)) := by
        rw [abs_mul, abs_of_pos (by positivity), abs_of_pos h2.1]
        simpa using mul_le_mul inv_sqrt_two_pi_le_one h2.2 h2.1.le zero_le_one
      have htri := abs_add_le
        (borelWeight i - (Real.sqrt (2 * Real.pi))⁻¹ * (i : ℝ) ^ (-(3 / 2 : ℝ)))
        ((Real.sqrt (2 * Real.pi))⁻¹ * ((i : ℝ) ^ (-(3 / 2 : ℝ)) -
          2 * ((i : ℝ) ^ (-(1 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))))
      nlinarith [Real.rpow_nonneg (Nat.cast_nonneg i) (-(5 / 2 : ℝ))]
    · simp
  have hnorm_sum : Summable fun i : ℕ ↦ ‖f i - g i‖ :=
    hsum_h.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun i ↦ by simpa [Real.norm_eq_abs] using hpt i)
  change |(∑' i : ℕ, f i) - Real.sqrt (2 / Real.pi) * (j : ℝ) ^ (-(1 / 2 : ℝ))| ≤ _
  rw [← htel.tsum_eq, ← hsum_f.tsum_sub htel.summable]
  have hts1 : |∑' i : ℕ, (f i - g i)| ≤ ∑' i : ℕ, |f i - g i| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm_sum
  have hts2 := (hnorm_sum.congr fun i ↦ Real.norm_eq_abs _).tsum_le_tsum hpt hsum_h
  have hts3 : ∑' i : ℕ, h i =
      (C₁ + 1) * ∑' i : ℕ, if j ≤ i then (i : ℝ) ^ (-(5 / 2 : ℝ)) else 0 := by
    rw [← tsum_mul_left]; congr 1; ext i; dsimp only [h]; split_ifs <;> ring
  linarith [mul_le_mul_of_nonneg_left (tsum_tail_rpow_neg_five_halves_le hj)
    (show 0 ≤ C₁ + 1 by positivity)]

/-! ### Complete Diaconis–Hicks marginal estimates -/

/-- Uniform lower bound `e^{-1} ≤ 1 + g_n(j)` for all `n ≥ 1` and `j : Fin n`. -/
theorem exp_neg_one_le_one_add_parkingMarginalDev {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    Real.exp (-1) ≤ 1 + parkingMarginalDev n j := by
  have hle := parkingMarginalDev_antitone n (show j ≤ ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ by
    change j.val ≤ n - 1; omega)
  have hlast := one_add_parkingMarginalDev_last hn
  have hbase : Real.exp (-1) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ (n - 1) := by
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
    have hpow : (((n : ℝ) + 1) / (n : ℝ)) ^ (n - 1) ≤ Real.exp 1 := by
      rw [show ((n : ℝ) + 1) / (n : ℝ) = 1 + 1 / (n : ℝ) by field_simp [hn_pos.ne']]
      calc (1 + 1 / (n : ℝ)) ^ (n - 1)
          ≤ (Real.exp (1 / (n : ℝ))) ^ (n - 1) :=
            pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (1 / (n : ℝ))]) _
        _ = Real.exp (((n - 1 : ℕ) : ℝ) / (n : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ Real.exp 1 := Real.exp_le_exp.mpr ((div_le_one hn_pos).mpr
            (by exact_mod_cast Nat.sub_le n 1))
    rw [Real.exp_neg, show (n : ℝ) / ((n : ℝ) + 1) = (((n : ℝ) + 1) / (n : ℝ))⁻¹ by rw [inv_div],
      inv_pow]
    exact inv_anti₀ (by positivity) hpow
  linarith

/-- Uniform upper bound `1 + g_n(j) ≤ 2` for all `n ≥ 1` and `j : Fin n`. -/
theorem one_add_parkingMarginalDev_le_two {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    1 + parkingMarginalDev n j ≤ 2 := by
  have hle : parkingMarginalDev n j ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) :=
    (parkingMarginalDev_antitone n (Nat.zero_le j.val)).trans_eq (parkingMarginalDev_zero hn)
  have hlt1 : ((n : ℝ) - 1) / ((n : ℝ) + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  linarith

private theorem parkingMarginalDev_eq_borelTail_sub {n : ℕ} (j : Fin n) :
    parkingMarginalDev n j =
      (∑' i : ℕ, if j.val + 1 ≤ i then borelWeight i else 0) -
        2 / ((n : ℝ) + 1) -
        ∑ i ∈ Finset.Icc 1 j.val, (parkingDelta n i - borelWeight i) := by
  have htel := parkingMarginalDev_eq_zero_sub_sum_delta j
  rw [parkingMarginalDev_zero (Fin.pos j)] at htel
  have htail : (∑' i : ℕ, if j.val + 1 ≤ i then borelWeight i else 0) =
      1 - ∑ i ∈ Finset.Icc 1 j.val, borelWeight i := by
    have h1 : ∑ i ∈ Finset.range (j.val + 1), borelWeight i =
        ∑' i : ℕ, if i < j.val + 1 then borelWeight i else 0 := by
      rw [tsum_eq_sum (s := Finset.range (j.val + 1))]
      · exact Finset.sum_congr rfl fun i hi ↦
          (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_range.mp hi) h).symm
      · intro i hi; exact ite_eq_right_iff.mpr fun h ↦ absurd (Finset.mem_range.mpr h) hi
    have hpart : (∑ i ∈ Finset.range (j.val + 1), borelWeight i) +
        (∑' i : ℕ, if j.val + 1 ≤ i then borelWeight i else 0) = 1 := by
      rw [h1, ← (summable_borelWeight_ite (· < j.val + 1)).tsum_add
        (summable_borelWeight_ite (j.val + 1 ≤ ·))]
      convert tsum_borelWeight using 1
      congr 1; ext i; split_ifs <;> first | omega | ring
    rw [sum_range_succ_borelWeight j.val] at hpart; linarith
  have h0_eq : ((n : ℝ) - 1) / ((n : ℝ) + 1) = 1 - 2 / ((n : ℝ) + 1) := by
    field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
  rw [htel, h0_eq, htail, Finset.sum_sub_distrib]; ring

private theorem parkingMarginalDev_first_half_approx :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ j : Fin n, 2 * j.val ≤ n + 1 →
      |parkingMarginalDev n j - Real.sqrt (2 / Real.pi) / Real.sqrt ((j.val + 1 : ℕ) : ℝ)| ≤
        C * (((j.val + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) +
          Real.sqrt ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
  obtain ⟨C₀, hC₀, htail⟩ := borelWeight_tail_asymptotic
  refine ⟨C₀ + 22, by positivity, fun n hn j h2j ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hk_pos : (0 : ℝ) < (j.val + 1 : ℕ) := by positivity
  rw [parkingMarginalDev_eq_borelTail_sub j,
    show Real.sqrt (2 / Real.pi) / Real.sqrt ((j.val + 1 : ℕ) : ℝ) =
      Real.sqrt (2 / Real.pi) * ((j.val + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) by
      rw [rpow_neg_half_eq_inv_sqrt hk_pos, div_eq_mul_inv]]
  let x : ℝ := ((j.val + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))
  let y : ℝ := Real.sqrt ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)
  have ht := htail (j.val + 1) (Nat.succ_pos j.val)
  have hd : |∑ i ∈ Finset.Icc 1 j.val, (parkingDelta n i - borelWeight i)| ≤ 20 * y := by
    have hsq_le : Real.sqrt (j.val : ℝ) ≤ Real.sqrt ((j.val + 1 : ℕ) : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j.val)
    dsimp only [y]; rw [← mul_div_assoc]
    exact (abs_sum_delta_sub_borelWeight_le hn h2j).trans (by gcongr)
  have h2n : 2 / ((n : ℝ) + 1) ≤ 2 * y := by
    have hsq1 : (1 : ℝ) ≤ Real.sqrt ((j.val + 1 : ℕ) : ℝ) := by simp
    dsimp only [y]; rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
  have htri1 := abs_add_le
    ((∑' i : ℕ, if j.val + 1 ≤ i then borelWeight i else 0) -
      Real.sqrt (2 / Real.pi) * ((j.val + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
    (-(2 / ((n : ℝ) + 1)) - ∑ i ∈ Finset.Icc 1 j.val, (parkingDelta n i - borelWeight i))
  have htri2 : |-(2 / ((n : ℝ) +
      1)) - ∑ i ∈ Finset.Icc 1 j.val, (parkingDelta n i - borelWeight i)| ≤
      2 / ((n : ℝ) + 1) + |∑ i ∈ Finset.Icc 1 j.val, (parkingDelta n i - borelWeight i)| :=
    (abs_sub _ _).trans_eq (by rw [abs_neg, abs_of_pos (show 0 < 2 / ((n : ℝ) + 1) by positivity)])
  have hCx : C₀ * x ≤ (C₀ + 22) * x := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have h22y : 22 * y ≤ (C₀ + 22) * y := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rw [show (∑' i : ℕ, if j.val + 1 ≤ i then borelWeight i else 0) - 2 / ((n : ℝ) + 1) -
        (∑ i ∈ Finset.Icc 1 j.val, (parkingDelta n i - borelWeight i)) -
        Real.sqrt (2 / Real.pi) * ((j.val + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) =
      ((∑' i : ℕ, if j.val + 1 ≤ i then borelWeight i else 0) -
        Real.sqrt (2 / Real.pi) * ((j.val + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) +
      (-(2 / ((n : ℝ) + 1)) - ∑ i ∈ Finset.Icc 1 j.val, (parkingDelta n i - borelWeight i)) by ring]
  change _ ≤ (C₀ + 22) * (x + y)
  linarith

/-- Pointwise square-root upper bound on `Combinatorics.parkingMarginalDev`:
`|g_n(j)| ≤ C / √(min (j + 1) (n - j))` uniformly for all `n ≥ 2` and `j : Fin n`. -/
theorem abs_parkingMarginalDev_le :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∀ j : Fin n,
      |parkingMarginalDev n j| ≤ C / Real.sqrt ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) := by
  obtain ⟨C₀, hC₀, happrox⟩ := parkingMarginalDev_first_half_approx
  let C₁ : ℝ := Real.sqrt (2 / Real.pi) + 3 * C₀
  refine ⟨C₁ + 2, by positivity, fun n hn j ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  have hfirst : ∀ k : Fin n, 2 * k.val ≤ n + 1 →
      |parkingMarginalDev n k| ≤ C₁ / Real.sqrt ((k.val + 1 : ℕ) : ℝ) := fun k h2k ↦ by
    have hk_pos : (0 : ℝ) < (k.val + 1 : ℕ) := by positivity
    have hsq_pos : 0 < Real.sqrt ((k.val + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hk_pos
    have ha := happrox n hn k h2k
    have h1 : ((k.val + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 1 / Real.sqrt ((k.val + 1 : ℕ) : ℝ) := by
      rw [rpow_neg_three_halves_eq hk_pos, one_div, inv_le_inv₀ (by positivity) hsq_pos]
      have : (1 : ℝ) ≤ (k.val + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k.val
      nlinarith
    have h2 : Real.sqrt ((k.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤ 2 / Real.sqrt ((k.val + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hsq_pos, Real.mul_self_sqrt hk_pos.le]
      exact_mod_cast (show k.val + 1 ≤ 2 * n by omega)
    have htri := abs_add_le
      (parkingMarginalDev n k - Real.sqrt (2 / Real.pi) / Real.sqrt ((k.val + 1 : ℕ) : ℝ))
      (Real.sqrt (2 / Real.pi) / Real.sqrt ((k.val + 1 : ℕ) : ℝ))
    rw [sub_add_cancel, abs_of_pos
      (show 0 < Real.sqrt (2 / Real.pi) / Real.sqrt ((k.val + 1 : ℕ) : ℝ) by positivity)] at htri
    rw [show C₁ / Real.sqrt ((k.val + 1 : ℕ) : ℝ) =
        Real.sqrt (2 / Real.pi) / Real.sqrt ((k.val + 1 : ℕ) : ℝ) +
          C₀ * (1 / Real.sqrt ((k.val + 1 : ℕ) : ℝ) + 2 / Real.sqrt ((k.val + 1 : ℕ) : ℝ)) by
        dsimp only [C₁]; ring]
    nlinarith
  have hmin_pos : (0 : ℝ) < (min (j.val + 1) (n - j.val) : ℕ) := by
    exact_mod_cast Nat.lt_min.mpr ⟨Nat.succ_pos j.val, Nat.sub_pos_of_lt j.isLt⟩
  rcases le_or_gt (2 * j.val) (n + 1) with hle | hgt
  · exact (hfirst j hle).trans (div_le_div₀ (by positivity) (by linarith)
      (Real.sqrt_pos.mpr hmin_pos) (Real.sqrt_le_sqrt (by exact_mod_cast Nat.min_le_left _ _)))
  · let j' : Fin n := ⟨n - j.val, by omega⟩
    have hrefl : parkingMarginalDev n j + parkingMarginalDev n j' = -(2 / ((n : ℝ) + 1)) := by
      rw [← neg_div]; exact parkingMarginalDev_reflection hn (by omega : 1 ≤ j.val) j.isLt
    have hgn : parkingMarginalDev n j = -parkingMarginalDev n j' - 2 / ((n : ℝ) + 1) := by linarith
    have hf' := hfirst j' (by dsimp only [j']; omega)
    have hmin_le : ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) ≤ ((j'.val + 1 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.min_le_right (j.val + 1) (n - j.val)).trans (Nat.le_succ _)
    have h2term : 2 / ((n : ℝ) + 1) ≤ 2 / Real.sqrt ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) := by
      have hge1 : (1 : ℝ) ≤ (min (j.val + 1) (n - j.val) : ℕ) := by
        exact_mod_cast Nat.le_min.mpr ⟨Nat.succ_pos j.val, Nat.sub_pos_of_lt j.isLt⟩
      have h1 : Real.sqrt ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) ≤
          ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) := by nlinarith [Real.sq_sqrt hmin_pos.le]
      have h2 : ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by
        exact_mod_cast (Nat.min_le_right (j.val + 1) (n - j.val)).trans (by omega)
      exact div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.mpr hmin_pos) (h1.trans h2)
    calc |parkingMarginalDev n j|
        ≤ |-parkingMarginalDev n j'| + |2 / ((n : ℝ) + 1)| := by rw [hgn]; exact abs_sub _ _
      _ = |parkingMarginalDev n j'| + 2 / ((n : ℝ) + 1) := by
          rw [abs_neg, abs_of_pos (show 0 < 2 / ((n : ℝ) + 1) by positivity)]
      _ ≤ C₁ / Real.sqrt ((j'.val + 1 : ℕ) : ℝ) +
            2 / Real.sqrt ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) := add_le_add hf' h2term
      _ ≤ C₁ / Real.sqrt ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) +
            2 / Real.sqrt ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) := by gcongr
      _ = (C₁ + 2) / Real.sqrt ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) := by ring

/-- Pointwise square-root lower bound on `Combinatorics.parkingMarginalDev` in the initial
window `j + 1 ≤ max 1 ⌊ε * n⌋₊`. -/
theorem parkingMarginalDev_ge_of_le :
    ∃ c > 0, ∃ ε > 0, ∀ n : ℕ, 2 ≤ n → ∀ j : Fin n,
      j.val + 1 ≤ max 1 ⌊ε * (n : ℝ)⌋₊ →
        c / Real.sqrt ((j.val + 1 : ℕ) : ℝ) ≤ parkingMarginalDev n j := by
  let c₁ : ℝ := Real.exp (-(1 / 12 : ℝ)) * Real.sqrt (2 / Real.pi)
  have hc₁ : 0 < c₁ := by positivity
  let ε : ℝ := min (1 / 2) (c₁ / 44)
  refine ⟨min (1 / 3) (c₁ / 2), lt_min (by norm_num) (by positivity),
    ε, lt_min (by norm_num) (by positivity), fun n hn j hj ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
  · rw [show j = ⟨0, by omega⟩ from Fin.ext hj0, parkingMarginalDev_zero (by omega)]
    have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hge : (1 / 3 : ℝ) ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    simpa [hj0] using (min_le_left (1 / 3 : ℝ) (c₁ / 2)).trans hge
  · have hj_le_floor : j.val + 1 ≤ ⌊ε * (n : ℝ)⌋₊ := by
      rcases max_choice 1 ⌊ε * (n : ℝ)⌋₊ with hmax | hmax <;> [rw [hmax] at hj; rwa [hmax] at hj]
      omega
    have hkj : ((j.val + 1 : ℕ) : ℝ) ≤ ε * (n : ℝ) :=
      (Nat.le_floor_iff (by positivity)).mp hj_le_floor
    have h2j : 2 * j.val ≤ n + 1 := by
      have h1 : ((j.val + 1 : ℕ) : ℝ) ≤ (1 / 2 : ℝ) * (n : ℝ) :=
        hkj.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn_pos.le)
      have h2 : 2 * (j.val + 1) ≤ n := by
        exact_mod_cast (show ((2 * (j.val + 1) : ℕ) : ℝ) ≤ n by push_cast at h1 ⊢; linarith)
      omega
    have htail_ge : c₁ / Real.sqrt ((j.val + 1 : ℕ) : ℝ) ≤
        ∑' i : ℕ, if j.val + 1 ≤ i then borelWeight i else 0 := by
      have htel := (hasSum_telescoping_rpow (p := 1 / 2)
        (by norm_num) (Nat.succ_pos j.val)).mul_left c₁
      have hpt : ∀ i : ℕ,
          c₁ * (if j.val + 1 ≤ i then (i : ℝ) ^ (-(1 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))
            else 0) ≤ if j.val + 1 ≤ i then borelWeight i else 0 := fun i ↦ by
        split_ifs with hji
        · have hi1 : 1 ≤ i := le_trans (Nat.succ_pos j.val) hji
          have hexp_ge : Real.exp (-(1 / 12 : ℝ)) ≤ Real.exp (-(1 / (12 * (i : ℝ)))) := by
            refine Real.exp_le_exp.mpr ?_
            have : (1 : ℝ) ≤ i := by exact_mod_cast hi1
            have : 1 / (12 * (i : ℝ)) ≤ 1 / 12 := by
              rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
            linarith
          have hdiff := (rpow_neg_three_halves_sub_diff hi1).1
          calc c₁ * ((i : ℝ) ^ (-(1 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))
              = Real.exp (-(1 / 12 : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹ *
                  (2 * ((i : ℝ) ^ (-(1 / 2 : ℝ)) - ((i + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)))) := by
                dsimp only [c₁]; rw [sqrt_two_div_pi_eq]; ring
            _ ≤ Real.exp (-(1 / 12 : ℝ)) * (Real.sqrt (2 * Real.pi))⁻¹ *
                  (i : ℝ) ^ (-(3 / 2 : ℝ)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (i : ℝ) ^ (-(3 / 2 : ℝ)) *
                  Real.exp (-(1 / (12 * (i : ℝ)))) := by
                have := mul_le_mul_of_nonneg_left hexp_ge
                  (show 0 ≤ (Real.sqrt (2 * Real.pi))⁻¹ * (i : ℝ) ^ (-(3 / 2 : ℝ)) by positivity)
                linarith
            _ ≤ borelWeight i := (stirling_mul_exp_lt_borelWeight hi1).le
        · simp
      have hts := htel.summable.tsum_le_tsum hpt (summable_borelWeight_ite (j.val + 1 ≤ ·))
      rwa [htel.tsum_eq, rpow_neg_half_eq_inv_sqrt (by positivity), ← div_eq_mul_inv] at hts
    rw [parkingMarginalDev_eq_borelTail_sub j]
    have hsq_pos : 0 < Real.sqrt ((j.val + 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hk_le_sq : Real.sqrt ((j.val + 1 : ℕ) : ℝ) / (n : ℝ) ≤
        ε / Real.sqrt ((j.val + 1 : ℕ) : ℝ) := by
      rw [div_le_div_iff₀ hn_pos hsq_pos, Real.mul_self_sqrt (Nat.cast_nonneg _)]; exact hkj
    have h2n : 2 / ((n : ℝ) + 1) ≤ 2 * ε / Real.sqrt ((j.val + 1 : ℕ) : ℝ) := by
      have hsq1 : (1 : ℝ) ≤ Real.sqrt ((j.val + 1 : ℕ) : ℝ) := by simp
      have h1 : 2 / ((n : ℝ) + 1) ≤ 2 * (Real.sqrt ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hn_pos]; nlinarith
      exact (h1.trans (mul_le_mul_of_nonneg_left hk_le_sq (by norm_num))).trans_eq (by ring)
    have hd' : ∑ i ∈ Finset.Icc 1 j.val, (parkingDelta n i - borelWeight i) ≤
        20 * ε / Real.sqrt ((j.val + 1 : ℕ) : ℝ) := by
      have hsq_le : Real.sqrt (j.val : ℝ) ≤ Real.sqrt ((j.val + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ j.val)
      have hd : |∑ i ∈ Finset.Icc 1 j.val, (parkingDelta n i - borelWeight i)| ≤
          20 * (Real.sqrt ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)) := by
        rw [← mul_div_assoc]; exact (abs_sum_delta_sub_borelWeight_le hn h2j).trans (by gcongr)
      exact ((le_abs_self _).trans hd |>.trans
        (mul_le_mul_of_nonneg_left hk_le_sq (by norm_num))).trans_eq (by ring)
    have hε_c : 22 * ε ≤ c₁ / 2 := by linarith [min_le_right (1 / 2 : ℝ) (c₁ / 44)]
    have hgoal : min (1 / 3) (c₁ / 2) / Real.sqrt ((j.val + 1 : ℕ) : ℝ) ≤
        (c₁ - 22 * ε) / Real.sqrt ((j.val + 1 : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right ((min_le_right _ _).trans (by linarith)) hsq_pos.le
    linarith [show (c₁ - 22 * ε) / Real.sqrt ((j.val + 1 : ℕ) : ℝ) =
      c₁ / Real.sqrt ((j.val + 1 : ℕ) : ℝ) - 2 * ε / Real.sqrt ((j.val + 1 : ℕ) : ℝ) -
        20 * ε / Real.sqrt ((j.val + 1 : ℕ) : ℝ) by ring]

private theorem sum_inv_sq_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
  suffices ∀ n : ℕ, 1 ≤ n → ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (n : ℝ) by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · linarith [this n hn, show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  intro n hn; induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · rw [Icc_one_succ, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hstep : (1 : ℝ) / (((m + 1 : ℕ) : ℝ) ^ 2) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        push_cast
        rw [show (1 : ℝ) / (m : ℝ) - 1 / ((m : ℝ) + 1) = 1 / ((m : ℝ) * ((m : ℝ) + 1)) by
          field_simp [hm_pos.ne', (by positivity : (m : ℝ) + 1 ≠ 0)]; ring]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      linarith [ih hm]

private theorem abs_harmonic_sub_log_le {m : ℕ} (hm : 1 ≤ m) :
    |∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) - Real.log (m : ℝ)| ≤ 1 := by
  have hbounds : ∀ m : ℕ, 1 ≤ m →
      Real.log ((m + 1 : ℕ) : ℝ) ≤ ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ∧
        ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (m : ℝ) := by
    intro m hm; induction m with
    | zero => omega
    | succ r ih =>
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · simp only [Nat.reduceAdd, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, div_one,
          Real.log_one, add_zero, le_refl, and_true]
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        push_cast; linarith
      · rw [Icc_one_succ, Finset.sum_insert (by simp)]
        have ⟨hlo, hhi⟩ := ih hr
        have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr
        have hstep_lo : Real.log ((r + 2 : ℕ) : ℝ) - Real.log ((r + 1 : ℕ) : ℝ) ≤
            1 / ((r + 1 : ℕ) : ℝ) := by
          rw [← Real.log_div (by positivity) (by positivity)]
          have h := Real.log_le_sub_one_of_pos
            (show (0 : ℝ) < ((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) by positivity)
          have : ((r + 2 : ℕ) : ℝ) / ((r + 1 : ℕ) : ℝ) - 1 = 1 / ((r + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [(by positivity : (r : ℝ) + 1 ≠ 0)]; ring
          linarith
        have hstep_hi : 1 / ((r + 1 : ℕ) : ℝ) ≤ Real.log ((r + 1 : ℕ) : ℝ) - Real.log (r : ℝ) := by
          rw [← Real.log_div (by positivity) hr_pos.ne']
          have h := Real.one_sub_inv_le_log_of_pos
            (show (0 : ℝ) < ((r + 1 : ℕ) : ℝ) / (r : ℝ) by positivity)
          have : 1 - (((r + 1 : ℕ) : ℝ) / (r : ℝ))⁻¹ = 1 / ((r + 1 : ℕ) : ℝ) := by
            push_cast; field_simp [hr_pos.ne', (by positivity : (r : ℝ) + 1 ≠ 0)]; ring
          linarith
        exact ⟨by linarith, by linarith⟩
  have ⟨hlo, hhi⟩ := hbounds m hm
  have hlog_le : Real.log (m : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by exact_mod_cast hm) (by exact_mod_cast Nat.le_succ m)
  rw [abs_le]; exact ⟨by linarith, by linarith⟩

private theorem abs_parkingMarginalDev_le_one {n : ℕ} (hn : 1 ≤ n) (j : Fin n) :
    |parkingMarginalDev n j| ≤ 1 := by
  have h1 := exp_neg_one_le_one_add_parkingMarginalDev hn j
  have h2 := one_add_parkingMarginalDev_le_two hn j
  rw [abs_le]; exact ⟨by linarith [Real.exp_nonneg (-1 : ℝ)], by linarith⟩

private theorem sum_sq_first_half_approx {C₀ : ℝ} (hC₀ : 0 < C₀)
    (happrox : ∀ n : ℕ, 2 ≤ n → ∀ j : Fin n, 2 * j.val ≤ n + 1 →
      |parkingMarginalDev n j - Real.sqrt (2 / Real.pi) / Real.sqrt ((j.val + 1 : ℕ) : ℝ)| ≤
        C₀ * (((j.val + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) +
          Real.sqrt ((j.val + 1 : ℕ) : ℝ) / (n : ℝ)))
    {n : ℕ} (hn : 2 ≤ n) :
    |(∑ k ∈ Finset.range (n / 2),
        if hk : k < n then (parkingMarginalDev n ⟨k, hk⟩) ^ 2 else 0) -
        (2 / Real.pi) * Real.log (n : ℝ)| ≤
      2 * Real.sqrt (2 / Real.pi) * C₀ * 3 + 2 * C₀ ^ 2 * 3 +
        (2 / Real.pi) * (1 + Real.log 3) := by
  let m : ℕ := n / 2
  have hm1 : 1 ≤ m := by omega
  have hm_lt : m < n := by omega
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 1 ≤ n)
  let f : ℕ → ℝ := fun k ↦ if hk : k < n then (parkingMarginalDev n ⟨k, hk⟩) ^ 2 else 0
  have hshift : ∑ k ∈ Finset.range m, f k = ∑ k ∈ Finset.Icc 1 m, f (k - 1) :=
    Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by have := Finset.mem_range.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun _ _ _ _ h ↦ Nat.succ.inj h)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩) (fun _ _ ↦ by simp)
  change |∑ k ∈ Finset.range m, f k - (2 / Real.pi) * Real.log (n : ℝ)| ≤ _
  rw [hshift]
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      |f (k - 1) - (2 / Real.pi) * ((1 : ℝ) / (k : ℝ))| ≤
        2 * Real.sqrt (2 / Real.pi) * C₀ * (1 / (k : ℝ) ^ 2 + 1 / (n : ℝ)) +
          2 * C₀ ^ 2 * (1 / (k : ℝ) ^ 2 + (k : ℝ) / (n : ℝ) ^ 2) := fun k hk ↦ by
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hk_lt : k - 1 < n := by omega
    have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hsq_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
    have ha := happrox n hn ⟨k - 1, hk_lt⟩ (by dsimp only; omega)
    dsimp only at ha; rw [show k - 1 + 1 = k by omega] at ha
    let g := parkingMarginalDev n ⟨k - 1, hk_lt⟩
    let a := Real.sqrt (2 / Real.pi) / Real.sqrt (k : ℝ); let e := g - a
    have ha2 : a ^ 2 = (2 / Real.pi) * (1 / (k : ℝ)) := by
      dsimp only [a]; rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hk_pos.le]; ring
    rw [show f (k - 1) = g ^ 2 by simp [f, hk_lt, g], ← ha2,
      show g ^ 2 - a ^ 2 = 2 * a * e + e ^ 2 by dsimp only [e]; ring]
    have hae : |2 * a * e| ≤
        2 * Real.sqrt (2 / Real.pi) * C₀ * (1 / (k : ℝ) ^ 2 + 1 / (n : ℝ)) := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * a)]
      refine (mul_le_mul_of_nonneg_left ha (by positivity)).trans_eq ?_
      dsimp only [a]; rw [rpow_neg_three_halves_eq hk_pos]
      have hsq2 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt hk_pos.le
      field_simp [hk_pos.ne', hsq_pos.ne', hn_pos.ne']; nlinarith
    have he2 : |e ^ 2| ≤ 2 * C₀ ^ 2 * (1 / (k : ℝ) ^ 2 + (k : ℝ) / (n : ℝ) ^ 2) := by
      rw [abs_pow]
      have hr3 : ((k : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 ≤ 1 / (k : ℝ) ^ 2 := by
        rw [rpow_neg_three_halves_eq hk_pos, inv_pow, mul_pow, Real.sq_sqrt hk_pos.le,
          one_div, inv_le_inv₀ (by positivity) (by positivity)]
        have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
        nlinarith
      have hsq_e := pow_le_pow_left₀ (abs_nonneg e) ha 2
      have ham : ((k : ℝ) ^ (-(3 / 2 : ℝ)) + Real.sqrt (k : ℝ) / (n : ℝ)) ^ 2 ≤
          2 * (((k : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 + (k : ℝ) / (n : ℝ) ^ 2) := by
        rw [← show (Real.sqrt (k : ℝ) / (n : ℝ)) ^ 2 = (k : ℝ) / (n : ℝ) ^ 2 by
          rw [div_pow, Real.sq_sqrt hk_pos.le]]
        nlinarith [sq_nonneg ((k : ℝ) ^ (-(3 / 2 : ℝ)) - Real.sqrt (k : ℝ) / (n : ℝ))]
      nlinarith [sq_nonneg C₀]
    exact (abs_add_le _ _).trans (add_le_add hae he2)
  have hsum_err : |∑ k ∈ Finset.Icc 1 m, f (k - 1) -
        (2 / Real.pi) * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ)| ≤
      2 * Real.sqrt (2 / Real.pi) * C₀ * 3 + 2 * C₀ ^ 2 * 3 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hs1 := sum_inv_sq_le m
    have hs2 : ∑ _ ∈ Finset.Icc 1 m, (1 : ℝ) / (n : ℝ) ≤ 1 := by
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        mul_one_div, div_le_one hn_pos]; exact_mod_cast hm_lt.le
    have hs3 : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / (n : ℝ) ^ 2 ≤ 1 := by
      have hle : ∑ k ∈ Finset.Icc 1 m, (k : ℝ) / (n : ℝ) ^ 2 ≤
          ∑ _ ∈ Finset.Icc 1 m, (n : ℝ) / (n : ℝ) ^ 2 :=
        Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_right
          (by exact_mod_cast (Finset.mem_Icc.mp hk).2.trans hm_lt.le) (by positivity)
      rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul,
        show (m : ℝ) * ((n : ℝ) / (n : ℝ) ^ 2) = (m : ℝ) / (n : ℝ) by
          field_simp [hn_pos.ne']] at hle
      exact hle.trans ((div_le_one hn_pos).mpr (by exact_mod_cast hm_lt.le))
    have hsum_le := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
    exact (hsum_le.trans (by gcongr : _ ≤
      2 * Real.sqrt (2 / Real.pi) * C₀ * (2 + 1) + 2 * C₀ ^ 2 * (2 + 1))).trans_eq (by ring)
  have hlog_diff : |Real.log (m : ℝ) - Real.log (n : ℝ)| ≤ Real.log 3 := by
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    rw [← Real.log_div hm_pos.ne' hn_pos.ne', abs_of_nonpos
      (Real.log_nonpos (by positivity) ((div_le_one hn_pos).mpr (by exact_mod_cast hm_lt.le))),
      ← Real.log_inv, inv_div]
    exact Real.log_le_log (by positivity)
      ((div_le_iff₀ hm_pos).mpr (by exact_mod_cast (show n ≤ 3 * m by omega)))
  rw [show ∑ k ∈ Finset.Icc 1 m, f (k - 1) - (2 / Real.pi) * Real.log (n : ℝ) =
      (∑ k ∈ Finset.Icc 1 m, f (k - 1) - (2 / Real.pi) * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ)) +
      (2 / Real.pi) * ((∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) - Real.log (m : ℝ)) +
        (Real.log (m : ℝ) - Real.log (n : ℝ))) by ring]
  have h1 := abs_add_le
    (∑ k ∈ Finset.Icc 1 m, f (k - 1) - (2 / Real.pi) * ∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ))
    ((2 / Real.pi) * ((∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) - Real.log (m : ℝ)) +
      (Real.log (m : ℝ) - Real.log (n : ℝ))))
  rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 / Real.pi)] at h1
  have h2 := abs_add_le (∑ k ∈ Finset.Icc 1 m, (1 : ℝ) / (k : ℝ) - Real.log (m : ℝ))
    (Real.log (m : ℝ) - Real.log (n : ℝ))
  nlinarith [abs_harmonic_sub_log_le hm1, show (0 : ℝ) < 2 / Real.pi by positivity]

private theorem sum_sq_second_half_diff_le {n : ℕ} (hn : 2 ≤ n) :
    |(∑ k ∈ Finset.Ico (n / 2) n,
        if hk : k < n then (parkingMarginalDev n ⟨k, hk⟩) ^ 2 else 0) -
      (∑ k ∈ Finset.range (n / 2),
        if hk : k < n then (parkingMarginalDev n ⟨k, hk⟩) ^ 2 else 0)| ≤ 16 := by
  let m : ℕ := n / 2; have hm1 : 1 ≤ m := by omega
  let f : ℕ → ℝ := fun k ↦ if hk : k < n then (parkingMarginalDev n ⟨k, hk⟩) ^ 2 else 0
  change |∑ k ∈ Finset.Ico m n, f k - ∑ k ∈ Finset.range m, f k| ≤ 16
  have hrefl_pt : ∀ k ∈ Finset.Ico m n, |f k - f (n - k)| ≤ 8 / ((n : ℝ) + 1) := fun k hk ↦ by
    have hk1 : 1 ≤ k := hm1.trans (Finset.mem_Ico.mp hk).1
    have hkn : k < n := (Finset.mem_Ico.mp hk).2; have hnk : n - k < n := by omega
    simp only [f, hkn, hnk, dite_true]
    let a := parkingMarginalDev n ⟨k, hkn⟩
    let b := parkingMarginalDev n ⟨n - k, hnk⟩
    have href : a + b = -(2 / ((n : ℝ) + 1)) := by
      rw [← neg_div]; exact parkingMarginalDev_reflection hn hk1 hkn
    have hdiff : a ^ 2 - b ^ 2 = (4 / ((n : ℝ) + 1)) * b + 4 / ((n : ℝ) + 1) ^ 2 := by
      have hab : a = -b - 2 / ((n : ℝ) + 1) := by linarith
      rw [hab]; field_simp [(by positivity : (n : ℝ) + 1 ≠ 0)]; ring
    change |a ^ 2 - b ^ 2| ≤ 8 / ((n : ℝ) + 1); rw [hdiff]
    have hb1 : |b| ≤ 1 := abs_parkingMarginalDev_le_one (by omega) ⟨n - k, hnk⟩
    have h4sq : 4 / ((n : ℝ) + 1) ^ 2 ≤ 4 / ((n : ℝ) + 1) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have htri := abs_add_le ((4 / ((n : ℝ) + 1)) * b) (4 / ((n : ℝ) + 1) ^ 2)
    rw [abs_mul, abs_of_pos (show 0 < 4 / ((n : ℝ) + 1) by positivity),
      abs_of_pos (show 0 < 4 / ((n : ℝ) + 1) ^ 2 by positivity)] at htri
    nlinarith [show (0 : ℝ) < 4 / ((n : ℝ) + 1) by positivity,
      show 8 / ((n : ℝ) + 1) = 4 / ((n : ℝ) + 1) + 4 / ((n : ℝ) + 1) by ring]
  have hsum_refl : |∑ k ∈ Finset.Ico m n, f k - ∑ k ∈ Finset.Ico m n, f (n - k)| ≤ 8 := by
    rw [← Finset.sum_sub_distrib]
    have h1 := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hrefl_pt)
    rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      show ((n - m : ℕ) : ℝ) * (8 / ((n : ℝ) + 1)) =
        8 * (((n - m : ℕ) : ℝ) / ((n : ℝ) + 1)) by ring] at h1
    have : ((n - m : ℕ) : ℝ) / ((n : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by exact_mod_cast (show n - m ≤ n + 1 by omega))
    linarith
  have hbij : ∑ k ∈ Finset.Ico m n, f (n - k) = ∑ r ∈ Finset.Icc 1 (n - m), f r :=
    Finset.sum_bij (fun k _ ↦ n - k)
      (fun k hk ↦ by have := Finset.mem_Ico.mp hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      (fun k₁ h1 k₂ h2 h ↦ by have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
      (fun r hr ↦ ⟨n - r,
        by have := Finset.mem_Icc.mp hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩,
        by have := Finset.mem_Icc.mp hr; omega⟩) (fun _ _ ↦ rfl)
  have hf_le1 : ∀ r : ℕ, 0 ≤ f r ∧ f r ≤ 1 := fun r ↦ by
    dsimp only [f]; split_ifs with hr
    · exact ⟨sq_nonneg _,
        by nlinarith [abs_le.mp (abs_parkingMarginalDev_le_one (by omega) ⟨r, hr⟩)]⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hrange_split : ∑ r ∈ Finset.range m, f r = f 0 + ∑ r ∈ Finset.Icc 1 (m - 1), f r := by
    rw [show Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) by
      ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp)]
  have hIcc_diff : |∑ r ∈ Finset.Icc 1 (n - m), f r - ∑ r ∈ Finset.range m, f r| ≤ 3 := by
    rw [hrange_split]
    have hIcc_m : Finset.Icc 1 m = insert m (Finset.Icc 1 (m - 1)) := by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rcases (by omega : n - m = m ∨ n - m = m + 1) with hnm | hnm
    · rw [hnm, hIcc_m, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have := hf_le1 0; have := hf_le1 m; rw [abs_le]; constructor <;> linarith
    · rw [hnm, Icc_one_succ, Finset.sum_insert (by simp), hIcc_m,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      have := hf_le1 0; have := hf_le1 m; have := hf_le1 (m + 1)
      rw [abs_le]; constructor <;> linarith
  rw [hbij] at hsum_refl
  rw [show ∑ k ∈ Finset.Ico m n, f k - ∑ k ∈ Finset.range m, f k =
      (∑ k ∈ Finset.Ico m n, f k - ∑ r ∈ Finset.Icc 1 (n - m), f r) +
      (∑ r ∈ Finset.Icc 1 (n - m), f r - ∑ k ∈ Finset.range m, f k) by ring]
  exact (abs_add_le _ _).trans (by linarith)

/-- **`L^2` logarithmic asymptotic** for `Combinatorics.parkingMarginalDev`:
`|∑ j : Fin n, (g_n j)^2 - (4 / π) * log n| ≤ C` uniformly for all `n ≥ 2`. -/
theorem sum_sq_parkingMarginalDev_sub_log_le :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n →
      |∑ j : Fin n, (parkingMarginalDev n j) ^ 2 - (4 / Real.pi) * Real.log (n : ℝ)| ≤ C := by
  obtain ⟨C₀, hC₀, happrox⟩ := parkingMarginalDev_first_half_approx
  let B₁ : ℝ := 2 * Real.sqrt (2 / Real.pi) * C₀ * 3 + 2 * C₀ ^ 2 * 3 +
    (2 / Real.pi) * (1 + Real.log 3)
  refine ⟨2 * B₁ + 16, by positivity, fun n hn ↦ ?_⟩
  let f : ℕ → ℝ := fun k ↦ if hk : k < n then (parkingMarginalDev n ⟨k, hk⟩) ^ 2 else 0
  have hsum_all : ∑ j : Fin n, (parkingMarginalDev n j) ^ 2 =
      (∑ k ∈ Finset.range (n / 2), f k) + (∑ k ∈ Finset.Ico (n / 2) n, f k) := by
    have h1 : ∑ j : Fin n, (parkingMarginalDev n j) ^ 2 = ∑ k ∈ Finset.range n, f k := by
      rw [← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun j _ ↦ by simp [f, j.isLt]
    rw [h1, Finset.sum_range_add_sum_Ico f (Nat.div_le_self n 2)]
  rw [hsum_all, show (∑ k ∈ Finset.range (n / 2), f k) + (∑ k ∈ Finset.Ico (n / 2) n, f k) -
        (4 / Real.pi) * Real.log (n : ℝ) =
      2 * (∑ k ∈ Finset.range (n / 2), f k - (2 / Real.pi) * Real.log (n : ℝ)) +
        (∑ k ∈ Finset.Ico (n / 2) n, f k - ∑ k ∈ Finset.range (n / 2), f k) by ring]
  have h1 := sum_sq_first_half_approx hC₀ happrox hn; have h2 := sum_sq_second_half_diff_le hn
  have htri := abs_add_le
    (2 * (∑ k ∈ Finset.range (n / 2), f k - (2 / Real.pi) * Real.log (n : ℝ)))
    (∑ k ∈ Finset.Ico (n / 2) n, f k - ∑ k ∈ Finset.range (n / 2), f k)
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri; linarith

private theorem sum_rpow_neg_three_halves_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 := by
  suffices ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 3 - 2 * (n : ℝ) ^ (-(1 / 2 : ℝ)) by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · linarith [this n hn, Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 2 : ℝ))]
  intro n hn; induction n with
  | zero => omega
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · norm_num
    · rw [Icc_one_succ, Finset.sum_insert (by simp)]
      have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
      have hm1_pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
      let a := Real.sqrt ((m + 1 : ℕ) : ℝ); let b := Real.sqrt (m : ℝ)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr hm1_pos
      have hb_pos : 0 < b := Real.sqrt_pos.mpr hm_pos
      have ha2 : a ^ 2 = ((m + 1 : ℕ) : ℝ) := Real.sq_sqrt hm1_pos.le
      have hb2 : b ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
      have hba : b ≤ a := Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ m)
      have hstep : ((m + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
          2 * ((m : ℝ) ^ (-(1 / 2 : ℝ)) - ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) := by
        rw [rpow_neg_three_halves_eq hm1_pos, rpow_neg_half_eq_inv_sqrt hm_pos,
          rpow_neg_half_eq_inv_sqrt hm1_pos]
        change (((m + 1 : ℕ) : ℝ) * a)⁻¹ ≤ 2 * (b⁻¹ - a⁻¹)
        have hba2 : a ^ 2 - b ^ 2 = 1 := by rw [ha2, hb2]; push_cast; ring
        have hdiff : b⁻¹ - a⁻¹ = 1 / (a * b * (a + b)) := by
          field_simp [ha_pos.ne', hb_pos.ne', (by positivity : a + b ≠ 0)]; nlinarith
        rw [hdiff, ← ha2, mul_one_div, inv_eq_one_div,
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith [ih hm]

/-- Uniform `L^3` bound for `Combinatorics.parkingMarginalDev`:
`∑ j : Fin n, |g_n j|^3 ≤ C` uniformly for all `n ≥ 2`. -/
theorem sum_abs_cube_parkingMarginalDev_le :
    ∃ C > 0, ∀ n : ℕ, 2 ≤ n → ∑ j : Fin n, |parkingMarginalDev n j| ^ 3 ≤ C := by
  obtain ⟨C₁, hC₁, hpt⟩ := abs_parkingMarginalDev_le
  refine ⟨6 * C₁ ^ 3, by positivity, fun n hn ↦ ?_⟩
  have hterm : ∀ j : Fin n, |parkingMarginalDev n j| ^ 3 ≤
      C₁ ^ 3 * (((j.val + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) +
          ((n - j.val : ℕ) : ℝ) ^ (-(3 / 2 : ℝ))) := by
    intro j
    have hm_pos : (0 : ℝ) < (min (j.val + 1) (n - j.val) : ℕ) := by
      exact_mod_cast Nat.lt_min.mpr ⟨Nat.succ_pos j.val, Nat.sub_pos_of_lt j.isLt⟩
    have hpow := pow_le_pow_left₀ (abs_nonneg _) (hpt n hn j) 3
    have hsq3 : (Real.sqrt ((min (j.val + 1) (n - j.val) : ℕ) : ℝ)) ^ 3 =
        ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) * Real.sqrt ((min (j.val +
            1) (n - j.val) : ℕ) : ℝ) := by
      rw [pow_succ', Real.sq_sqrt hm_pos.le]; ring
    rw [div_pow, hsq3, div_eq_mul_inv, ← rpow_neg_three_halves_eq hm_pos] at hpow
    have hmin_bound : ((min (j.val + 1) (n - j.val) : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) ≤
        ((j.val + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) + ((n - j.val : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) := by
      rcases min_choice (j.val + 1) (n - j.val) with hmin | hmin <;> rw [hmin]
      · exact le_add_of_nonneg_right (by positivity)
      · exact le_add_of_nonneg_left (by positivity)
    exact hpow.trans (mul_le_mul_of_nonneg_left hmin_bound (by positivity))
  have hs1 : ∑ j : Fin n, ((j.val + 1 : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Finset.sum_bij (fun j _ ↦ j.val + 1) (fun j _ ↦ Finset.mem_Icc.mpr ⟨Nat.succ_pos j.val, j.isLt⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.succ.inj h))
      (fun k hk ↦ ⟨⟨k - 1, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
        by have := Finset.mem_Icc.mp hk; dsimp only; omega⟩) (fun _ _ ↦ rfl)
  have hs2 : ∑ j : Fin n, ((n - j.val : ℕ) : ℝ) ^ (-(3 / 2 : ℝ)) =
      ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ (-(3 / 2 : ℝ)) :=
    Finset.sum_bij (fun j _ ↦ n -
        j.val) (fun j _ ↦ Finset.mem_Icc.mpr ⟨by omega, Nat.sub_le n j.val⟩)
      (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega))
      (fun k hk ↦ ⟨⟨n - k, by have := Finset.mem_Icc.mp hk; omega⟩, Finset.mem_univ _,
        by have := Finset.mem_Icc.mp hk; dsimp only; omega⟩) (fun _ _ ↦ rfl)
  have hsum := (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq
    (by rw [← Finset.mul_sum, Finset.sum_add_distrib, hs1, hs2])
  have hle := mul_le_mul_of_nonneg_left
    (add_le_add (sum_rpow_neg_three_halves_le n) (sum_rpow_neg_three_halves_le n))
    (show 0 ≤ C₁ ^ 3 by positivity)
  linarith

/-- Uniform logarithmic lower bound on the `L^2` energy of `Combinatorics.parkingMarginalDev`:
`c * log n ≤ ∑ j : Fin n, (g_n j)^2` for all `n ≥ 2`. -/
theorem sum_sq_parkingMarginalDev_ge :
    ∃ c > 0, ∀ n : ℕ, 2 ≤ n → c * Real.log (n : ℝ) ≤ ∑ j : Fin n, (parkingMarginalDev n j) ^ 2 := by
  obtain ⟨C, hC, hlog⟩ := sum_sq_parkingMarginalDev_sub_log_le
  let N₀ : ℕ := max 2 ⌈Real.exp (Real.pi * C / 2)⌉₊
  have hlogN₀_pos : 0 < Real.log (N₀ : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < N₀))
  let c : ℝ := min (2 / Real.pi) (1 / (9 * Real.log (N₀ : ℝ)))
  refine ⟨c, lt_min (by positivity) (by positivity), fun n hn ↦ ?_⟩
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  rcases le_or_gt N₀ n with hlarge | hsmall
  · have h1 := (abs_le.mp (hlog n hn)).1
    have hlog_ge : Real.pi * C / 2 ≤ Real.log (n : ℝ) := by
      have hexp : Real.exp (Real.pi * C / 2) ≤ (n : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hlarge)
      simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hexp
    have h2pi : C ≤ (2 / Real.pi) * Real.log (n : ℝ) := by
      have := mul_le_mul_of_nonneg_left hlog_ge (show (0 : ℝ) ≤ 2 / Real.pi by positivity)
      have : 2 / Real.pi * (Real.pi * C / 2) = C := by field_simp [Real.pi_pos.ne']
      linarith
    have hstep1 : c * Real.log (n : ℝ) ≤ (2 / Real.pi) * Real.log (n : ℝ) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hlog_nn
    linarith [show (4 / Real.pi) * Real.log (n : ℝ) =
      (2 / Real.pi) * Real.log (n : ℝ) + (2 / Real.pi) * Real.log (n : ℝ) by ring]
  · have hterm0 : (1 / 9 : ℝ) ≤ (parkingMarginalDev n ⟨0, by omega⟩) ^ 2 := by
      rw [parkingMarginalDev_zero (by omega)]
      have hn2R : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (1 / 3 : ℝ) ≤ ((n : ℝ) - 1) / ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
      nlinarith
    have hsum_ge := Finset.single_le_sum (f := fun j : Fin n ↦ (parkingMarginalDev n j) ^ 2)
      (fun j _ ↦ sq_nonneg _) (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
    have hlog_le : Real.log (n : ℝ) ≤ Real.log (N₀ : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 1 ≤ n)) (by exact_mod_cast hsmall.le)
    exact ((mul_le_mul (min_le_right _ _) hlog_le hlog_nn (by positivity)).trans_eq
      (by field_simp [hlogN₀_pos.ne'])).trans (hterm0.trans hsum_ge)

end Combinatorics
