module

public import PaperLib.Analysis.SpecialFunctions.StirlingBinet
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Second-Order Stirling Asymptotic Expansion from Robbins's Bounds

This module derives the second-order asymptotic expansion of the factorial function
$$m! = \sqrt{2 \pi m} \left(\frac{m}{e}\right)^m \left(1 + \frac{1}{12 m} + O(m^{-2})\right)$$
directly from Robbins's double-sided bounds in
`PaperLib.Analysis.SpecialFunctions.StirlingBinet`.

## Main declarations

* `Real.factorial_eq_stirling_mul_exp_robbinsRem`: exact multiplicative identity expressing
  `m!` as `√(2 * π * m) * (m / e) ^ m * exp (robbinsRem m)` for `1 ≤ m`.
* `Real.robbinsRem_sub_inv_twelve_mul_abs_le`, `Real.robbinsRem_sub_inv_twelve_mul_isBigO`:
  quantitative and asymptotic error bounds `robbinsRem m - 1 / (12 * m) = O(m⁻²)`.
* `Real.exp_robbinsRem_sub_abs_le`, `Real.exp_robbinsRem_sub_isBigO`:
  quantitative and asymptotic error bounds `exp (robbinsRem m) - (1 + 1 / (12 * m)) = O(m⁻²)`.
* `Real.factorial_div_stirling_sub_isBigO`, `Real.exists_factorial_eq_stirling_mul`:
  Robbins's second-order Stirling asymptotic expansion in ratio and multiplicative forms.
* `Real.stirling_robbins_one_bounds`, `Real.factorial_div_stirling_coeff_unique`:
  concrete non-vacuity witness at `m = 1` and uniqueness/sharpness of the `1 / (12 * m)` term.

## References

* Simone Costa, Stefano Della Fiore, *A bandwidth refinement of the Erdős distinct subset sums
  bound*, arXiv:2609.27941 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Filter
open scoped Nat

namespace Real

/-- Exact multiplicative form of Robbins's remainder for `1 ≤ m`:
`m! = √(2 * π * m) * (m / e) ^ m * exp (robbinsRem m)`. -/
theorem factorial_eq_stirling_mul_exp_robbinsRem {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) =
      sqrt (2 * Real.pi * m) * ((m : ℝ) / exp 1) ^ m * exp (robbinsRem m) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hfac_pos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr m.factorial_pos
  have h1 : exp (log (2 * Real.pi * m) / 2) = sqrt (2 * Real.pi * m) := by
    have hsq : exp (log (2 * Real.pi * m) / 2) ^ 2 = sqrt (2 * Real.pi * m) ^ 2 := by
      rw [← exp_natCast_mul,
        show (2 : ℕ) * (log (2 * Real.pi * m) / 2) = log (2 * Real.pi * m) by push_cast; ring,
        exp_log (by positivity), sq_sqrt (by positivity)]
    exact (sq_eq_sq₀ (exp_nonneg _) (sqrt_nonneg _)).mp hsq
  have h2 : exp ((m : ℝ) * log m - m) = ((m : ℝ) / exp 1) ^ m := by
    rw [show (m : ℝ) * log m - m = (m : ℕ) * (log m - 1) by ring, exp_natCast_mul, exp_sub,
      exp_log hm_pos]
  have hsum :
      ((m : ℝ) * log m - m + log (2 * Real.pi * m) / 2) + robbinsRem m =
        log (m.factorial : ℝ) := by
    rw [robbinsRem_def]
    ring
  calc
    (m.factorial : ℝ) = exp (log (m.factorial : ℝ)) := (exp_log hfac_pos).symm
    _ = exp (((m : ℝ) * log m - m + log (2 * Real.pi * m) / 2) + robbinsRem m) := by rw [hsum]
    _ = exp ((m : ℝ) * log m - m) * exp (log (2 * Real.pi * m) / 2) * exp (robbinsRem m) := by
      rw [exp_add, exp_add]
    _ = sqrt (2 * Real.pi * m) * ((m : ℝ) / exp 1) ^ m * exp (robbinsRem m) := by
      rw [h1, h2, mul_comm (sqrt (2 * Real.pi * m))]

/-- Quantitative error bound on the logarithmic Robbins remainder for `1 ≤ m`:
`|robbinsRem m - 1 / (12 * m)| ≤ 1 / (144 * m ^ 2)`. -/
theorem robbinsRem_sub_inv_twelve_mul_abs_le {m : ℕ} (hm : 1 ≤ m) :
    |robbinsRem m - 1 / (12 * (m : ℝ))| ≤ 1 / (144 * (m : ℝ) ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hlo := one_div_twelve_mul_add_one_lt_robbinsRem hm
  have hhi := robbinsRem_lt_one_div_twelve_mul hm
  rw [abs_of_neg (sub_neg.mpr hhi), neg_sub]
  have hdiff : 1 / (12 * (m : ℝ)) - 1 / (12 * (m : ℝ) + 1) =
      1 / (12 * (m : ℝ) * (12 * (m : ℝ) + 1)) := by
    field_simp [hm_pos.ne', (by positivity : (12 * (m : ℝ) + 1) ≠ 0)]
    ring
  have hden : 144 * (m : ℝ) ^ 2 ≤ 12 * (m : ℝ) * (12 * (m : ℝ) + 1) := by nlinarith
  have hbound : 1 / (12 * (m : ℝ) * (12 * (m : ℝ) + 1)) ≤ 1 / (144 * (m : ℝ) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) hden
  linarith

/-- Asymptotic error bound `robbinsRem m - 1 / (12 * m) = O(m⁻²)` as `m → ∞`. -/
theorem robbinsRem_sub_inv_twelve_mul_isBigO :
    (fun m : ℕ ↦ robbinsRem m - 1 / (12 * (m : ℝ))) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.of_bound (1 / 144) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    |robbinsRem m - 1 / (12 * (m : ℝ))| ≤ 1 / (144 * (m : ℝ) ^ 2) :=
      robbinsRem_sub_inv_twelve_mul_abs_le hm
    _ = 1 / 144 * |((m : ℝ) ^ 2)⁻¹| := by
      rw [abs_of_nonneg (by positivity)]
      ring

/-- Quantitative second-order bound on `exp (robbinsRem m)` for `1 ≤ m`:
`|exp (robbinsRem m) - (1 + 1 / (12 * m))| ≤ 1 / (72 * m ^ 2)`. -/
theorem exp_robbinsRem_sub_abs_le {m : ℕ} (hm : 1 ≤ m) :
    |exp (robbinsRem m) - (1 + 1 / (12 * (m : ℝ)))| ≤ 1 / (72 * (m : ℝ) ^ 2) := by
  have hm_ge : (1 : ℝ) ≤ m := Nat.one_le_cast.mpr hm
  have hm_pos : (0 : ℝ) < m := by linarith
  have hlo := one_div_twelve_mul_add_one_lt_robbinsRem hm
  have hhi := robbinsRem_lt_one_div_twelve_mul hm
  have hrem_pos : 0 < robbinsRem m := lt_trans (by positivity) hlo
  have hrem_le1 : |robbinsRem m| ≤ 1 := by
    rw [abs_of_pos hrem_pos]
    have h12 : 1 / (12 * (m : ℝ)) ≤ 1 / 12 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hexp := abs_exp_sub_one_sub_id_le hrem_le1
  have hrem_sq : robbinsRem m ^ 2 ≤ 1 / (144 * (m : ℝ) ^ 2) := by
    have h1 : (robbinsRem m) ^ 2 ≤ (1 / (12 * (m : ℝ))) ^ 2 := by
      exact sq_le_sq' (by linarith) hhi.le
    calc
      robbinsRem m ^ 2 ≤ (1 / (12 * (m : ℝ))) ^ 2 := h1
      _ = 1 / (144 * (m : ℝ) ^ 2) := by ring
  have hrem_diff := robbinsRem_sub_inv_twelve_mul_abs_le hm
  have htri : |exp (robbinsRem m) - (1 + 1 / (12 * (m : ℝ)))| ≤
      |exp (robbinsRem m) - 1 - robbinsRem m| + |robbinsRem m - 1 / (12 * (m : ℝ))| := by
    calc
      |exp (robbinsRem m) - (1 + 1 / (12 * (m : ℝ)))|
          = |(exp (robbinsRem m) - 1 - robbinsRem m) + (robbinsRem m - 1 / (12 * (m : ℝ)))| := by
            ring_nf
      _ ≤ |exp (robbinsRem m) - 1 - robbinsRem m| + |robbinsRem m - 1 / (12 * (m : ℝ))| :=
        abs_add_le _ _
  linarith [show (1 : ℝ) / (144 * (m : ℝ) ^ 2) + 1 / (144 * (m : ℝ) ^ 2) =
    1 / (72 * (m : ℝ) ^ 2) by ring]

/-- Asymptotic expansion `exp (robbinsRem m) - (1 + 1 / (12 * m)) = O(m⁻²)` as `m → ∞`. -/
theorem exp_robbinsRem_sub_isBigO :
    (fun m : ℕ ↦ exp (robbinsRem m) - (1 + 1 / (12 * (m : ℝ)))) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
  refine IsBigO.of_bound (1 / 72) ?_
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc
    |exp (robbinsRem m) - (1 + 1 / (12 * (m : ℝ)))| ≤ 1 / (72 * (m : ℝ) ^ 2) :=
      exp_robbinsRem_sub_abs_le hm
    _ = 1 / 72 * |((m : ℝ) ^ 2)⁻¹| := by
      rw [abs_of_nonneg (by positivity)]
      ring

/-- **Robbins's second-order Stirling ratio expansion**:
`m! / (√(2 * π * m) * (m / e) ^ m) - (1 + 1 / (12 * m)) = O(m⁻²)` as `m → ∞`. -/
theorem factorial_div_stirling_sub_isBigO :
    (fun m : ℕ ↦
      (m.factorial : ℝ) / (sqrt (2 * Real.pi * m) * ((m : ℝ) / exp 1) ^ m) -
        (1 + 1 / (12 * (m : ℝ)))) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
  refine exp_robbinsRem_sub_isBigO.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hst_ne : sqrt (2 * Real.pi * m) * ((m : ℝ) / exp 1) ^ m ≠ 0 := by positivity
  rw [factorial_eq_stirling_mul_exp_robbinsRem hm, mul_div_cancel_left₀ _ hst_ne]

/-- **Robbins's second-order Stirling multiplicative expansion**: there exists `r : ℕ → ℝ` with
`r = O(m⁻²)` such that for every `m ≥ 1`,
`m! = √(2 * π * m) * (m / e) ^ m * (1 + 1 / (12 * m) + r m)`. -/
theorem exists_factorial_eq_stirling_mul :
    ∃ r : ℕ → ℝ, r =O[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) ∧
      ∀ m : ℕ, 1 ≤ m →
        (m.factorial : ℝ) =
          sqrt (2 * Real.pi * m) * ((m : ℝ) / exp 1) ^ m * (1 + 1 / (12 * (m : ℝ)) + r m) := by
  refine ⟨fun m ↦ exp (robbinsRem m) - (1 + 1 / (12 * (m : ℝ))),
    exp_robbinsRem_sub_isBigO, fun m hm ↦ ?_⟩
  rw [factorial_eq_stirling_mul_exp_robbinsRem hm]
  ring

/-- Concrete non-vacuity witness at `m = 1`:
`√(2π) / e * exp(1/13) < 1! < √(2π) / e * exp(1/12)`. -/
theorem stirling_robbins_one_bounds :
    sqrt (2 * Real.pi) / exp 1 * exp (1 / 13) < 1 ∧
      1 < sqrt (2 * Real.pi) / exp 1 * exp (1 / 12) := by
  have hlo := stirling_robbins_lt_factorial (n := 1) le_rfl
  have hhi := factorial_lt_stirling_robbins (n := 1) le_rfl
  norm_num at hlo hhi
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv]
  exact ⟨hlo, hhi⟩

/-- Sharpness witness for the `1 / (12 * m)` coefficient: if
`m! / (√(2πm) * (m / e)^m) - (1 + c / m) = O(m⁻²)`, then necessarily `c = 1 / 12`. -/
theorem factorial_div_stirling_coeff_unique {c : ℝ}
    (hc : (fun m : ℕ ↦
      (m.factorial : ℝ) / (sqrt (2 * Real.pi * m) * ((m : ℝ) / exp 1) ^ m) -
        (1 + c / (m : ℝ))) =O[atTop]
      (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹)) :
    c = 1 / 12 := by
  have hdiff :
      (fun m : ℕ ↦ (c - 1 / 12) * ((m : ℝ))⁻¹) =O[atTop] (fun m : ℕ ↦ ((m : ℝ) ^ 2)⁻¹) := by
    have hsub := factorial_div_stirling_sub_isBigO.sub hc
    refine hsub.congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop 1] with m _
    ring
  by_contra hne
  obtain ⟨C, hC⟩ := hdiff.bound
  rw [eventually_atTop] at hC
  obtain ⟨N, hN⟩ := hC
  let M : ℕ := max N (⌈|C| / |c - 1 / 12|⌉₊ + 1)
  have hM1 : 1 ≤ M := le_trans (by omega : 1 ≤ ⌈|C| / |c - 1 / 12|⌉₊ + 1) (le_max_right _ _)
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM1
  have hMN : N ≤ M := le_max_left _ _
  have hbound := hN M hMN
  simp only [Real.norm_eq_abs, abs_mul, abs_inv, abs_of_pos hM_pos, sq] at hbound
  have hpos_coef : 0 < |c - 1 / 12| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have hC_nonneg : 0 ≤ C := by
    have h0 : 0 ≤ |c - 1 / 12| * ((M : ℝ))⁻¹ := by positivity
    have h1 := le_trans h0 hbound
    exact nonneg_of_mul_nonneg_left h1 (by positivity)
  have hM_gt : |C| / |c - 1 / 12| < M := by
    have hle : |C| / |c - 1 / 12| ≤ (⌈|C| / |c - 1 / 12|⌉₊ : ℝ) := Nat.le_ceil _
    have hcast : (⌈|C| / |c - 1 / 12|⌉₊ : ℝ) < M := by
      exact_mod_cast (by omega : ⌈|C| / |c - 1 / 12|⌉₊ < M)
    linarith
  have hmul : C < |c - 1 / 12| * M := by
    rw [abs_of_nonneg hC_nonneg, div_lt_iff₀ hpos_coef] at hM_gt
    linarith
  have hcontr : |c - 1 / 12| * (M : ℝ)⁻¹ ≤ C * ((M : ℝ) * (M : ℝ))⁻¹ := hbound
  have hmul_M2 : |c - 1 / 12| * M ≤ C := by
    have hM2_pos : (0 : ℝ) < (M : ℝ) * (M : ℝ) := by positivity
    have h2 := mul_le_mul_of_nonneg_right hcontr hM2_pos.le
    have hleft : |c - 1 / 12| * (M : ℝ)⁻¹ * ((M : ℝ) * (M : ℝ)) = |c - 1 / 12| * M := by
      field_simp [hM_pos.ne']
    have hright : C * ((M : ℝ) * (M : ℝ))⁻¹ * ((M : ℝ) * (M : ℝ)) = C := by
      field_simp [hM_pos.ne']
    rwa [hleft, hright] at h2
  linarith

end Real
