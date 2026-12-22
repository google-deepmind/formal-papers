module

public import PaperLib.Statistics.Nonparametric.MultidimensionalFejerKernel.Basic

import PaperLib.Analysis.HarmonicIdempotentConcentration.LittlewoodL1
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Fejér Stability of Exponential Sums and $L^1$ Lower Bounds on the Circle

This module establishes quantitative Fejér-kernel stability results for finite configurations on
`UnitAddCircle = ℝ / ℤ` with small low-frequency exponential sums, together with elementary
mean-zero minimum bounds and finite-set $L^1$ lower bounds on `UnitAddCircle`:

1. **Quantitative Fejér kernel lower bounds**: near `0` (`|δ| ≤ 1 / (2 n)`),
   `4 n / π² ≤ fejerKernel n (δ : UnitAddCircle)`; near a nontrivial root `k / n` (`¬ n ∣ k`,
   `|δ| ≤ 1 / (2 n)`), `4 n δ² ≤ fejerKernel n ((k / n + δ : ℝ) : UnitAddCircle)`.
2. **Pairwise Fejér energy and equispaced stability**: expressing `∑ i j, fejerKernel n (x i - x j)`
   as `∑ k, bartlettWeight n k * ‖∑ j, e(-k x j)‖²` yields `fejerKernel n (x i - x j) ≤ n ε²`
   (`i ≠ j`) when low-frequency exponential sums (`1 ≤ |k| < n`) are `≤ ε`. For `0 < ε ≤ 1 / (4 n)`,
   `x mod 1` is an `ε`-perturbation of a shifted equispaced grid `j / n + z`, with zero-sum
   perturbations `∑ j, η j = 0`, `|η j| ≤ 2 ε`.
3. **Elementary $L^1$ and mean-zero minimum bounds on `UnitAddCircle`**: a continuous mean-zero
   real function `g` attains `g x₀ ≤ -(∫ |g|) / 2`, trigonometric polynomial $L^1$ norms dominate
   each coefficient norm and their average, and the `ℤ`-indexed finite-set McGehee–Pigno–Smith
   lower bound holds with constant `1 / 80` (and hence `1 / 200`).
4. **Concrete non-vacuity witnesses**: `n = 3` equispaced grids and 3-frequency polynomials.

## Main declarations

* `AddCircle.fejerKernel_ge_four_mul_div_pi_sq_near_zero`,
  `AddCircle.fejerKernel_ge_four_mul_sq_near_root`: Fejér kernel lower bounds near `0` and roots.
* `AddCircle.sum_fejerKernel_pair_eq`, `AddCircle.sum_fejerKernel_pair_le_of_expSum_bound`,
  `AddCircle.fejerKernel_sub_le_of_expSum_bound`: pairwise Fejér energy identity and bounds.
* `AddCircle.exists_perm_shift_of_expSum_small`,
  `AddCircle.exists_perm_shift_zero_sum_of_expSum_small`: equispaced stability theorems.
* `AddCircle.min_continuous_periodic_le_neg_half_l1`,
  `AddCircle.sInf_continuous_periodic_le_neg_half_l1`: mean-zero $L^1$ minimum bounds.
* `AddCircle.l1_lower_bound_of_trigPoly`, `AddCircle.l1_lower_bound_avg_of_trigPoly`:
  single-coefficient and averaged $L^1$ lower bounds for trigonometric polynomials.
* `AddCircle.mcGeheePignoSmith_l1_lower_bound_int`,
  `AddCircle.mcGeheePignoSmith_l1_lower_bound_int_orderEmb`,
  `AddCircle.mcGeheePignoSmith_l1_lower_bound_int_one_div_200`: `ℤ`-indexed McGehee–Pigno–Smith
  $L^1$ bounds.
* `AddCircle.expSum_equispaced_eq_zero`, `AddCircle.fejerKernel_three_one_third_eq_zero`,
  `AddCircle.expSum_equispaced_three_witness`, `AddCircle.exists_perm_shift_zero_sum_three_witness`,
  `AddCircle.min_continuous_periodic_cos_witness`, `AddCircle.mcGeheePignoSmith_three_freq_witness`:
  concrete non-vacuity witnesses on `UnitAddCircle`.

## References

* Markus Faulhuber, Stefan Steinerberger, *Maximal Polarization for Periodic Configurations on
  the Real Line*, arXiv:2305.01532 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate Finset

namespace AddCircle

open PaperLib.AddCircle

/-! ### 1. Quantitative Fejér kernel lower bounds -/

private lemma coe_intCast_unitAddCircle (m : ℤ) : ((m : ℝ) : UnitAddCircle) = 0 := by
  rw [← zsmul_one m, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero]

private lemma norm_coe_unitAddCircle_le_abs (t : ℝ) : ‖(t : UnitAddCircle)‖ ≤ |t| := by
  rw [UnitAddCircle.norm_eq]
  simpa using round_le t 0

private lemma two_mul_nat_mul_abs_le_abs_sin {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : |δ| ≤ 1 / (2 * (n : ℝ))) :
    2 * (n : ℝ) * |δ| ≤ |Real.sin ((n : ℝ) * Real.pi * δ)| := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have harg : |(n : ℝ) * Real.pi * δ| ≤ Real.pi / 2 := by
    rw [abs_mul, abs_mul, abs_of_pos hn_pos, abs_of_pos Real.pi_pos]
    calc (n : ℝ) * Real.pi * |δ| ≤ (n : ℝ) * Real.pi * (1 / (2 * (n : ℝ))) := by gcongr
      _ = Real.pi / 2 := by field_simp [hn_pos.ne']
  have hj := Real.mul_abs_le_abs_sin harg
  rw [abs_mul, abs_mul, abs_of_pos hn_pos, abs_of_pos Real.pi_pos] at hj
  have hsimp : 2 / Real.pi * ((n : ℝ) * Real.pi * |δ|) = 2 * (n : ℝ) * |δ| := by
    field_simp [Real.pi_ne_zero]
  rwa [hsimp] at hj

/-- **Near-origin lower bound for the Fejér kernel**: for every `0 < n` and real shift `δ` with
`|δ| ≤ 1 / (2 * n)`, `4 * n / π ^ 2 ≤ fejerKernel n (δ : UnitAddCircle)`. -/
theorem fejerKernel_ge_four_mul_div_pi_sq_near_zero {n : ℕ} (hn : 0 < n) {δ : ℝ}
    (hδ : |δ| ≤ 1 / (2 * (n : ℝ))) :
    4 * (n : ℝ) / Real.pi ^ 2 ≤ fejerKernel n (δ : UnitAddCircle) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_ne δ 0 with rfl | hδ_ne
  · rw [QuotientAddGroup.mk_zero, fejerKernel_zero_right]
    have hpi : 4 ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
    nlinarith
  · have hδ_abs_pos : 0 < |δ| := abs_pos.mpr hδ_ne
    have hpi_abs_le : |Real.pi * δ| ≤ Real.pi / 2 := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have hhalf : |δ| ≤ 1 / 2 := hδ.trans (by
        rw [div_le_div_iff_of_pos_left zero_lt_one (by positivity) two_pos]; linarith)
      linarith [mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le]
    have hsin_low : 0 < |Real.sin (Real.pi * δ)| := by
      have hpos : 0 < 2 / Real.pi * |Real.pi * δ| := by
        rw [abs_mul, abs_of_pos Real.pi_pos]; positivity
      exact hpos.trans_le (Real.mul_abs_le_abs_sin hpi_abs_le)
    rw [fejerKernel_coe_of_sin_ne_zero hn (abs_pos.mp hsin_low)]
    have hnum := two_mul_nat_mul_abs_le_abs_sin hn hδ
    have hden : |Real.sin (Real.pi * δ)| ≤ Real.pi * |δ| := by
      simpa [abs_mul, abs_of_pos Real.pi_pos] using Real.abs_sin_le_abs (x := Real.pi * δ)
    have hquot : 2 * (n : ℝ) / Real.pi ≤
        |Real.sin ((n : ℝ) * Real.pi * δ) / Real.sin (Real.pi * δ)| := by
      rw [abs_div]
      calc 2 * (n : ℝ) / Real.pi = (2 * (n : ℝ) * |δ|) / (Real.pi * |δ|) := by
            field_simp [hδ_abs_pos.ne', Real.pi_ne_zero]
        _ ≤ |Real.sin ((n : ℝ) * Real.pi * δ)| / |Real.sin (Real.pi * δ)| :=
            div_le_div₀ (by positivity) hnum hsin_low hden
    have hsq : (2 * (n : ℝ) / Real.pi) ^ 2 ≤
        (Real.sin ((n : ℝ) * Real.pi * δ) / Real.sin (Real.pi * δ)) ^ 2 := by
      rw [← sq_abs (Real.sin ((n : ℝ) * Real.pi * δ) / Real.sin (Real.pi * δ))]
      exact pow_le_pow_left₀ (by positivity) hquot 2
    calc 4 * (n : ℝ) / Real.pi ^ 2 = (2 * (n : ℝ) / Real.pi) ^ 2 / n := by
          field_simp [hn_pos.ne', Real.pi_ne_zero]; ring
      _ ≤ (Real.sin ((n : ℝ) * Real.pi * δ) / Real.sin (Real.pi * δ)) ^ 2 / n :=
          div_le_div_of_nonneg_right hsq hn_pos.le

/-- **Near-root quadratic lower bound for the Fejér kernel**: for every `0 < n`, `k : ℤ` with
`¬ (n : ℤ) ∣ k`, and `|δ| ≤ 1 / (2 * n)`,
`4 * n * δ ^ 2 ≤ fejerKernel n (((k : ℝ) / n + δ : ℝ) : UnitAddCircle)`. -/
theorem fejerKernel_ge_four_mul_sq_near_root {n : ℕ} (hn : 0 < n) {k : ℤ}
    (hk : ¬ (n : ℤ) ∣ k) {δ : ℝ} (hδ : |δ| ≤ 1 / (2 * (n : ℝ))) :
    4 * (n : ℝ) * δ ^ 2 ≤ fejerKernel n (((k : ℝ) / n + δ : ℝ) : UnitAddCircle) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set t : ℝ := (k : ℝ) / n + δ
  have hsin_ne : Real.sin (Real.pi * t) ≠ 0 := by
    intro hzero
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp hzero
    have hm_t : t = m := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
    have hint : m * (n : ℤ) - k ≠ 0 := fun h ↦ hk ⟨m, by linarith⟩
    have habs_int : (1 : ℝ) ≤ |(m : ℝ) * n - k| := by exact_mod_cast Int.one_le_abs hint
    have hδ_eq : δ = ((m : ℝ) * n - k) / n := by
      have ht_def : (k : ℝ) / n + δ = m := hm_t
      field_simp [hn_pos.ne'] at ht_def ⊢; linarith
    have hδ_lb : 1 / (n : ℝ) ≤ |δ| := by
      rw [hδ_eq, abs_div, abs_of_pos hn_pos]
      exact div_le_div_of_nonneg_right habs_int hn_pos.le
    have hlt : 1 / (2 * (n : ℝ)) < 1 / (n : ℝ) := by
      rw [div_lt_div_iff₀ (by positivity) hn_pos]; linarith
    linarith
  rw [fejerKernel_coe_of_sin_ne_zero hn hsin_ne]
  have hsin_shift : |Real.sin ((n : ℝ) * Real.pi * t)| = |Real.sin ((n : ℝ) * Real.pi * δ)| := by
    have harg : (n : ℝ) * Real.pi * t = (k : ℝ) * Real.pi + (n : ℝ) * Real.pi * δ := by
      dsimp only [t]; field_simp [hn_pos.ne']
    rw [harg, Real.sin_add, Real.sin_int_mul_pi, zero_mul, zero_add, Real.cos_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  have hnum_sq : 4 * (n : ℝ) ^ 2 * δ ^ 2 ≤ Real.sin ((n : ℝ) * Real.pi * t) ^ 2 := by
    have hlow := two_mul_nat_mul_abs_le_abs_sin hn hδ
    rw [← hsin_shift] at hlow
    have hsq := pow_le_pow_left₀ (by positivity) hlow 2
    rw [sq_abs] at hsq
    calc 4 * (n : ℝ) ^ 2 * δ ^ 2 = (2 * (n : ℝ) * |δ|) ^ 2 := by rw [mul_pow, mul_pow, sq_abs]; ring
      _ ≤ Real.sin ((n : ℝ) * Real.pi * t) ^ 2 := hsq
  have hden_pos : 0 < Real.sin (Real.pi * t) ^ 2 := sq_pos_of_ne_zero hsin_ne
  have hden_le : Real.sin (Real.pi * t) ^ 2 ≤ 1 := Real.sin_sq_le_one _
  calc 4 * (n : ℝ) * δ ^ 2 = (4 * (n : ℝ) ^ 2 * δ ^ 2) / n := by field_simp [hn_pos.ne']
    _ ≤ Real.sin ((n : ℝ) * Real.pi * t) ^ 2 / n := div_le_div_of_nonneg_right hnum_sq hn_pos.le
    _ ≤ Real.sin ((n : ℝ) * Real.pi * t) ^ 2 / (Real.sin (Real.pi * t) ^ 2 * n) := by
        rw [div_le_div_iff₀ hn_pos (mul_pos hden_pos hn_pos)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hn_pos.le hden_le) (sq_nonneg _)
    _ = (Real.sin ((n : ℝ) * Real.pi * t) / Real.sin (Real.pi * t)) ^ 2 / n := by
        rw [div_pow, div_div, mul_comm (Real.sin (Real.pi * t) ^ 2) n]

/-! ### 2. Pairwise Fejér kernel energy and equispaced stability -/

private lemma fourier_sub_eq_conj_mul_exp (k : ℤ) (a b : ℝ) :
    fourier (T := 1) k ((a - b : ℝ) : UnitAddCircle) =
      conj (Complex.exp (-2 * Real.pi * Complex.I * k * a)) *
        Complex.exp (-2 * Real.pi * Complex.I * k * b) := by
  have hconj : conj (Complex.exp (-2 * Real.pi * Complex.I * k * a)) =
      Complex.exp (2 * Real.pi * Complex.I * k * a) := by
    rw [← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I, map_intCast]
    ring
  rw [hconj, ← Complex.exp_add, fourier_coe_apply]
  congr 1; push_cast; ring

/-- **Exact pairwise Fejér kernel identity**: for every `n : ℕ` and `x : Fin n → ℝ`, the double sum
`∑ i j, fejerKernel n (x i - x j)` equals the Bartlett-weighted spectral energy
`∑ k ∈ [-n, n], bartlettWeight n k * ‖∑ j, exp (-2 π i k x j)‖²`. -/
theorem sum_fejerKernel_pair_eq (n : ℕ) (x : Fin n → ℝ) :
    ∑ i : Fin n, ∑ j : Fin n, fejerKernel n ((x i - x j : ℝ) : UnitAddCircle) =
      ∑ k ∈ Finset.Icc (-(n : ℤ)) n, bartlettWeight n k *
        ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [ofReal_fejerKernel_eq_sum_bartlettWeight]
  calc ∑ i : Fin n, ∑ j : Fin n, ∑ k ∈ Finset.Icc (-(n : ℤ)) n,
        (bartlettWeight n k : ℂ) * fourier k ((x i - x j : ℝ) : UnitAddCircle)
      = ∑ i : Fin n, ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑ j : Fin n,
          (bartlettWeight n k : ℂ) * fourier k ((x i - x j : ℝ) : UnitAddCircle) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, ∑ i : Fin n, ∑ j : Fin n,
          (bartlettWeight n k : ℂ) * fourier k ((x i - x j : ℝ) : UnitAddCircle) :=
        Finset.sum_comm
    _ = ∑ k ∈ Finset.Icc (-(n : ℤ)) n, (bartlettWeight n k : ℂ) *
          ((‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ : ℂ) ^ 2) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        simp_rw [← Finset.mul_sum]
        congr 1
        have hfactor : ∑ i : Fin n, ∑ j : Fin n,
              fourier (T := 1) k ((x i - x j : ℝ) : UnitAddCircle) =
            (∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)) *
              conj (∑ i : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x i)) := by
          rw [map_sum, Finset.sum_mul, Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [fourier_sub_eq_conj_mul_exp, mul_comm]
        rw [hfactor, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

/-- **Pairwise Fejér kernel upper bound from exponential sums**: if `0 < n`, `0 ≤ ε`, and
`‖∑ j, exp (-2 π i k x j)‖ ≤ ε` for all `1 ≤ |k| < n`, then
`∑ i j, fejerKernel n (x i - x j) ≤ n² + n ε²`. -/
theorem sum_fejerKernel_pair_le_of_expSum_bound {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hexp : ∀ k : ℤ, 1 ≤ k.natAbs → k.natAbs < n →
      ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ≤ ε) :
    ∑ i : Fin n, ∑ j : Fin n, fejerKernel n ((x i - x j : ℝ) : UnitAddCircle) ≤
      (n : ℝ) ^ 2 + (n : ℝ) * ε ^ 2 := by
  rw [sum_fejerKernel_pair_eq]
  have hzero_mem : (0 : ℤ) ∈ Finset.Icc (-(n : ℤ)) n := by rw [Finset.mem_Icc]; omega
  rw [← Finset.add_sum_erase (Finset.Icc (-(n : ℤ)) n) _ hzero_mem]
  have hzero_term : bartlettWeight n 0 *
      ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℤ) : ℂ) * x j)‖ ^ 2 =
      (n : ℝ) ^ 2 := by
    rw [bartlettWeight_zero_right hn]; simp
  have hrest_le : ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, bartlettWeight n k *
      ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ^ 2 ≤
      ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, bartlettWeight n k * ε ^ 2 := by
    refine Finset.sum_le_sum fun k hk ↦ ?_
    rw [Finset.mem_erase, Finset.mem_Icc] at hk
    by_cases hkn : k.natAbs < n
    · have hbd := hexp k (Nat.succ_le_of_lt (Int.natAbs_pos.mpr hk.1)) hkn
      have hsq : ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ^ 2 ≤ ε ^ 2 := by
        rw [sq, sq]; exact mul_le_mul hbd hbd (norm_nonneg _) hε
      exact mul_le_mul_of_nonneg_left hsq (bartlettWeight_nonneg n k)
    · rw [bartlettWeight_of_le (Nat.not_lt.mp hkn), zero_mul, zero_mul]
  have hweight_sum : ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, bartlettWeight n k ≤ (n : ℝ) := by
    have hsum := sum_bartlettWeight hn
    rw [← Finset.add_sum_erase (Finset.Icc (-(n : ℤ)) n) _ hzero_mem,
      bartlettWeight_zero_right hn] at hsum
    linarith
  rw [hzero_term]
  calc (n : ℝ) ^ 2 + ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, bartlettWeight n k *
        ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ^ 2
      ≤ (n : ℝ) ^ 2 + ∑ k ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, bartlettWeight n k * ε ^ 2 :=
        add_le_add le_rfl hrest_le
    _ = (n : ℝ) ^ 2 + (∑ k ∈ (Finset.Icc (-(n : ℤ)) n).erase 0, bartlettWeight n k) * ε ^ 2 := by
        rw [Finset.sum_mul]
    _ ≤ (n : ℝ) ^ 2 + (n : ℝ) * ε ^ 2 := by gcongr

/-- **Off-diagonal Fejér kernel bound from exponential sums**: under the hypotheses of
`AddCircle.sum_fejerKernel_pair_le_of_expSum_bound`, every distinct pair `i ≠ j` satisfies
`fejerKernel n ((x i - x j : ℝ) : UnitAddCircle) ≤ n * ε²`. -/
theorem fejerKernel_sub_le_of_expSum_bound {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε)
    (hexp : ∀ k : ℤ, 1 ≤ k.natAbs → k.natAbs < n →
      ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ≤ ε)
    {i j : Fin n} (hij : i ≠ j) :
    fejerKernel n ((x i - x j : ℝ) : UnitAddCircle) ≤ (n : ℝ) * ε ^ 2 := by
  have hpair := sum_fejerKernel_pair_le_of_expSum_bound hn hε hexp
  have hrow_i : fejerKernel n ((x i - x i : ℝ) : UnitAddCircle) +
      fejerKernel n ((x i - x j : ℝ) : UnitAddCircle) ≤
      ∑ b : Fin n, fejerKernel n ((x i - x b : ℝ) : UnitAddCircle) :=
    Finset.add_le_sum (fun b _ ↦ fejerKernel_nonneg n ((x i - x b : ℝ) : UnitAddCircle))
      (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hdiag : (∑ a : Fin n, fejerKernel n ((x a - x a : ℝ) : UnitAddCircle)) +
      fejerKernel n ((x i - x j : ℝ) : UnitAddCircle) ≤
      ∑ a : Fin n, ∑ b : Fin n, fejerKernel n ((x a - x b : ℝ) : UnitAddCircle) := by
    have hsplit : (∑ a : Fin n, fejerKernel n ((x a - x a : ℝ) : UnitAddCircle)) +
        fejerKernel n ((x i - x j : ℝ) : UnitAddCircle) =
        ∑ a : Fin n, (fejerKernel n ((x a - x a : ℝ) : UnitAddCircle) +
          if a = i then fejerKernel n ((x i - x j : ℝ) : UnitAddCircle) else 0) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i]; simp
    rw [hsplit]
    refine Finset.sum_le_sum fun a _ ↦ ?_
    split_ifs with ha
    · exact ha ▸ hrow_i
    · rw [add_zero]
      exact Finset.single_le_sum (fun b _ ↦ fejerKernel_nonneg n ((x a - x b : ℝ) : UnitAddCircle))
        (Finset.mem_univ a)
  have hdiag_val : ∑ a : Fin n, fejerKernel n ((x a - x a : ℝ) : UnitAddCircle) = (n : ℝ) ^ 2 := by
    have hterm : ∀ a : Fin n, fejerKernel n ((x a - x a : ℝ) : UnitAddCircle) = (n : ℝ) :=
      fun a ↦ by rw [sub_self, QuotientAddGroup.mk_zero, fejerKernel_zero_right]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

private lemma half_inv_two_mul_lt_norm_sub_of_expSum_small {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / (4 * (n : ℝ)))
    (hexp : ∀ k : ℤ, 1 ≤ k.natAbs → k.natAbs < n →
      ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ≤ ε)
    {i j : Fin n} (hij : i ≠ j) :
    1 / (2 * (n : ℝ)) < ‖((x i - x j : ℝ) : UnitAddCircle)‖ := by
  by_contra hle
  push Not at hle
  set y : ℝ := x i - x j
  set δ : ℝ := y - round y
  have hδ_abs : |δ| ≤ 1 / (2 * (n : ℝ)) := by rwa [← UnitAddCircle.norm_eq]
  have hcoe : (δ : UnitAddCircle) = (y : UnitAddCircle) := by
    dsimp only [δ]; rw [coe_sub, coe_intCast_unitAddCircle, sub_zero]
  have hlb : 4 * (n : ℝ) / Real.pi ^ 2 ≤ fejerKernel n (y : UnitAddCircle) := by
    rw [← hcoe]; exact fejerKernel_ge_four_mul_div_pi_sq_near_zero hn hδ_abs
  have hub := fejerKernel_sub_le_of_expSum_bound hn hε0 hexp hij
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hε_sq : (n : ℝ) * ε ^ 2 ≤ 1 / (16 * (n : ℝ)) := by
    calc (n : ℝ) * ε ^ 2 ≤ (n : ℝ) * (1 / (4 * (n : ℝ))) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε0 hε1 2) hn_pos.le
      _ = 1 / (16 * (n : ℝ)) := by field_simp [hn_pos.ne']; ring
  have hgap : 1 / (16 * (n : ℝ)) < 4 * (n : ℝ) / Real.pi ^ 2 := by
    rw [div_lt_div_iff₀ (by positivity) (sq_pos_of_pos Real.pi_pos)]
    have hpi : Real.pi ^ 2 < 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    nlinarith
  linarith

private lemma exists_grid_offset_of_expSum_small {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (4 * (n : ℝ)))
    (hexp : ∀ k : ℤ, 1 ≤ k.natAbs → k.natAbs < n →
      ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ≤ ε)
    (i₀ i : Fin n) :
    ∃ r : Fin n, ∃ δ : ℝ, |δ| ≤ ε / 2 ∧
      ((x i - x i₀ : ℝ) : UnitAddCircle) = (((r : ℝ) / n + δ : ℝ) : UnitAddCircle) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases eq_or_ne i i₀ with rfl | hii₀
  · refine ⟨⟨0, hn⟩, 0, by rw [abs_zero]; positivity, by simp⟩
  · set t : ℝ := x i - x i₀
    set m : ℤ := round ((n : ℝ) * t)
    set δ : ℝ := t - (m : ℝ) / n
    have hδ_half : |δ| ≤ 1 / (2 * (n : ℝ)) := by
      have hround : |(n : ℝ) * t - m| ≤ 1 / 2 := abs_sub_round ((n : ℝ) * t)
      have hδ_eq : δ = ((n : ℝ) * t - m) / n := by dsimp only [δ]; field_simp [hn_pos.ne']
      rw [hδ_eq, abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
      have hcancel : 1 / (2 * (n : ℝ)) * n = 1 / 2 := by field_simp [hn_pos.ne']
      linarith
    have hm_ndvd : ¬ (n : ℤ) ∣ m := by
      rintro ⟨q, hmq⟩
      have ht_eq : t = (q : ℝ) + δ := by
        dsimp only [δ]; rw [hmq]; push_cast; field_simp [hn_pos.ne']; ring
      have hcoe : (t : UnitAddCircle) = (δ : UnitAddCircle) := by
        rw [ht_eq, coe_add, coe_intCast_unitAddCircle, zero_add]
      have hnorm : ‖(t : UnitAddCircle)‖ ≤ 1 / (2 * (n : ℝ)) := by
        rw [hcoe]; exact (norm_coe_unitAddCircle_le_abs δ).trans hδ_half
      have hsep := half_inv_two_mul_lt_norm_sub_of_expSum_small hn hε0.le hε1 hexp hii₀
      linarith
    have ht_eq : t = (m : ℝ) / n + δ := by dsimp only [δ]; ring
    have hlb : 4 * (n : ℝ) * δ ^ 2 ≤ fejerKernel n (t : UnitAddCircle) := by
      rw [ht_eq]; exact fejerKernel_ge_four_mul_sq_near_root hn hm_ndvd hδ_half
    have hub := fejerKernel_sub_le_of_expSum_bound hn hε0.le hexp hii₀
    have hδ_sq : 4 * δ ^ 2 ≤ ε ^ 2 :=
      le_of_mul_le_mul_left (by linarith : (n : ℝ) * (4 * δ ^ 2) ≤ (n : ℝ) * ε ^ 2) hn_pos
    have hδ_ε : |δ| ≤ ε / 2 := by
      have hsq : (2 * |δ|) ^ 2 ≤ ε ^ 2 := by
        calc (2 * |δ|) ^ 2 = 4 * δ ^ 2 := by rw [mul_pow, sq_abs]; norm_num
          _ ≤ ε ^ 2 := hδ_sq
      linarith [le_of_sq_le_sq hsq hε0.le]
    have hrem_nonneg : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by positivity)
    have hrem_lt : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by positivity)
    refine ⟨⟨(m % (n : ℤ)).toNat, by omega⟩, δ, hδ_ε, ?_⟩
    set q : ℤ := m / (n : ℤ)
    have hm_decomp : (m : ℝ) = (q : ℝ) * n + ((m % (n : ℤ)).toNat : ℝ) := by
      have hint : m = q * (n : ℤ) + ((m % (n : ℤ)).toNat : ℤ) := by
        linarith [Int.mul_ediv_add_emod m (n : ℤ), Int.toNat_of_nonneg hrem_nonneg]
      exact_mod_cast hint
    have hshift : t = (q : ℝ) + (((m % (n : ℤ)).toNat : ℝ) / n + δ) := by
      rw [ht_eq, hm_decomp]; field_simp [hn_pos.ne']; ring
    change (t : UnitAddCircle) = _
    rw [hshift, coe_add, coe_intCast_unitAddCircle, zero_add]

/-- **Equispaced stability from small exponential sums**: if `0 < n`, `0 < ε`, `ε ≤ 1 / (4 * n)`,
and `‖∑ j, exp (-2 π i k x j)‖ ≤ ε` for all `1 ≤ |k| < n`, then there exist a permutation
`π : Equiv.Perm (Fin n)` and a real shift `z : ℝ` such that
`‖((x (π j) - j / n - z : ℝ) : UnitAddCircle)‖ ≤ ε` for every `j : Fin n`. -/
theorem exists_perm_shift_of_expSum_small {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (4 * (n : ℝ)))
    (hexp : ∀ k : ℤ, 1 ≤ k.natAbs → k.natAbs < n →
      ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ≤ ε) :
    ∃ π : Equiv.Perm (Fin n), ∃ z : ℝ,
      ∀ j : Fin n, ‖(((x (π j) - (j : ℝ) / n - z : ℝ) : UnitAddCircle))‖ ≤ ε := by
  let i₀ : Fin n := ⟨0, hn⟩
  let z : ℝ := x i₀
  choose r δ hδ_le hcoe using fun i ↦ exists_grid_offset_of_expSum_small hn hε0 hε1 hexp i₀ i
  have hr_inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    have hdiff : ((x i - x j : ℝ) : UnitAddCircle) = ((δ i - δ j : ℝ) : UnitAddCircle) := by
      have hsub : (x i - x j : ℝ) = (x i - z) - (x j - z) := by ring
      rw [hsub, coe_sub, hcoe i, hcoe j, hij, ← coe_sub]; congr 1; ring
    have hnorm : ‖((x i - x j : ℝ) : UnitAddCircle)‖ ≤ ε := by
      rw [hdiff]
      calc ‖((δ i - δ j : ℝ) : UnitAddCircle)‖ ≤ |δ i - δ j| := norm_coe_unitAddCircle_le_abs _
        _ ≤ |δ i| + |δ j| := abs_sub _ _
        _ ≤ ε / 2 + ε / 2 := add_le_add (hδ_le i) (hδ_le j)
        _ = ε := by ring
    have hsep := half_inv_two_mul_lt_norm_sub_of_expSum_small hn hε0.le hε1 hexp hne
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hlt : 1 / (4 * (n : ℝ)) < 1 / (2 * (n : ℝ)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hr_bij : Function.Bijective r :=
    (Fintype.bijective_iff_injective_and_card r).mpr ⟨hr_inj, rfl⟩
  let π : Equiv.Perm (Fin n) := (Equiv.ofBijective r hr_bij).symm
  refine ⟨π, z, fun j ↦ ?_⟩
  have hr_eq : (r (π j) : ℕ) = (j : ℕ) :=
    congrArg Fin.val ((Equiv.ofBijective r hr_bij).apply_symm_apply j)
  have hcoe_j : ((x (π j) - (j : ℝ) / n - z : ℝ) : UnitAddCircle) =
      ((δ (π j) : ℝ) : UnitAddCircle) := by
    have hsub : (x (π j) - (j : ℝ) / n - z : ℝ) = (x (π j) - z) - (j : ℝ) / n := by ring
    rw [hsub, coe_sub, hcoe (π j), hr_eq, ← coe_sub]; congr 1; ring
  rw [hcoe_j]
  exact (norm_coe_unitAddCircle_le_abs (δ (π j))).trans (by linarith [hδ_le (π j)])

/-- **Zero-sum equispaced stability from small exponential sums**: under the hypotheses of
`AddCircle.exists_perm_shift_of_expSum_small`, one may additionally arrange the circular
perturbations `η : Fin n → ℝ` to have vanishing sum `∑ j, η j = 0` with `|η j| ≤ 2 * ε`. -/
theorem exists_perm_shift_zero_sum_of_expSum_small {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / (4 * (n : ℝ)))
    (hexp : ∀ k : ℤ, 1 ≤ k.natAbs → k.natAbs < n →
      ‖∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * x j)‖ ≤ ε) :
    ∃ π : Equiv.Perm (Fin n), ∃ z : ℝ, ∃ η : Fin n → ℝ,
      (∑ j : Fin n, η j = 0) ∧ (∀ j : Fin n, |η j| ≤ 2 * ε) ∧
      (∀ j : Fin n,
        ((x (π j) : ℝ) : UnitAddCircle) = (((j : ℝ) / n + z + η j : ℝ) : UnitAddCircle)) := by
  obtain ⟨π, z₀, hbound⟩ := exists_perm_shift_of_expSum_small hn hε0 hε1 hexp
  let η₀ : Fin n → ℝ := fun j ↦
    (x (π j) - (j : ℝ) / n - z₀) - round (x (π j) - (j : ℝ) / n - z₀)
  have hη₀_abs : ∀ j : Fin n, |η₀ j| ≤ ε := fun j ↦ by
    simpa only [UnitAddCircle.norm_eq] using hbound j
  have hη₀_coe : ∀ j : Fin n,
      ((x (π j) : ℝ) : UnitAddCircle) = (((j : ℝ) / n + z₀ + η₀ j : ℝ) : UnitAddCircle) := by
    intro j
    have hreal : (x (π j) : ℝ) =
        ((round (x (π j) - (j : ℝ) / n - z₀) : ℤ) : ℝ) + ((j : ℝ) / n + z₀ + η₀ j) := by
      dsimp only [η₀]; ring
    rw [hreal, coe_add, coe_intCast_unitAddCircle, zero_add]
  let avg : ℝ := (∑ j : Fin n, η₀ j) / n
  let z : ℝ := z₀ + avg
  let η : Fin n → ℝ := fun j ↦ η₀ j - avg
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨π, z, η, ?_, ?_, ?_⟩
  · have hsum : ∑ j : Fin n, η j = (∑ j : Fin n, η₀ j) - (n : ℝ) * avg := by
      simp [η, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    rw [hsum]; dsimp only [avg]; field_simp [hn_pos.ne']; ring
  · intro j
    have havg : |avg| ≤ ε := by
      dsimp only [avg]
      rw [abs_div, abs_of_pos hn_pos, div_le_iff₀ hn_pos]
      calc |∑ j : Fin n, η₀ j| ≤ ∑ j : Fin n, |η₀ j| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin n, ε := Finset.sum_le_sum fun i _ ↦ hη₀_abs i
        _ = ε * n := by simp [mul_comm]
    calc |η j| = |η₀ j - avg| := rfl
      _ ≤ |η₀ j| + |avg| := abs_sub _ _
      _ ≤ ε + ε := add_le_add (hη₀_abs j) havg
      _ = 2 * ε := by ring
  · intro j; rw [hη₀_coe j]; congr 1; dsimp only [z, η]; ring

/-! ### 3. Elementary $L^1$ and mean-zero minimum bounds on `UnitAddCircle` -/

private lemma exists_isLeast_unitAddCircle {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    ∃ x₀ : UnitAddCircle, IsLeast (Set.range g) (g x₀) := by
  have hcomp : IsCompact (Set.range g) := by
    rw [← Set.image_univ]; exact isCompact_univ.image hg
  obtain ⟨m, hm_mem, hm_le⟩ := hcomp.exists_isLeast (Set.range_nonempty g)
  obtain ⟨x₀, rfl⟩ := hm_mem
  exact ⟨x₀, ⟨⟨x₀, rfl⟩, hm_le⟩⟩

/-- **Mean-zero minimum bound on `UnitAddCircle`**: for any continuous `g : UnitAddCircle → ℝ` with
`∫ x, g x = 0`, there exists `x₀ : UnitAddCircle` such that `g x₀ ≤ -(∫ x, |g x|) / 2`. -/
theorem min_continuous_periodic_le_neg_half_l1 {g : UnitAddCircle → ℝ} (hg : Continuous g)
    (hmean : ∫ x : UnitAddCircle, g x = 0) :
    ∃ x₀ : UnitAddCircle, g x₀ ≤ -(∫ x : UnitAddCircle, |g x|) / 2 := by
  obtain ⟨x₀, hx₀⟩ := exists_isLeast_unitAddCircle hg
  refine ⟨x₀, ?_⟩
  have hmin : ∀ x : UnitAddCircle, g x₀ ≤ g x := fun x ↦ hx₀.2 ⟨x, rfl⟩
  have hg_int : Integrable g := hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hvol : volume.real (Set.univ : Set UnitAddCircle) = 1 := by
    simp [Measure.real, AddCircle.measure_univ]
  have hg₀_nonpos : g x₀ ≤ 0 := by
    have hle := integral_mono (integrable_const _) hg_int hmin
    rw [integral_const, smul_eq_mul, hvol, one_mul, hmean] at hle
    exact hle
  have hpt : ∀ x : UnitAddCircle, |g x| ≤ g x - 2 * g x₀ := fun x ↦ by
    rcases le_or_gt 0 (g x) with hx | hx
    · rw [abs_of_nonneg hx]; linarith
    · rw [abs_of_neg hx]; linarith [hmin x]
  have hmono : ∫ x : UnitAddCircle, |g x| ≤
      (∫ x : UnitAddCircle, g x) - ∫ _ : UnitAddCircle, 2 * g x₀ := by
    rw [← integral_sub hg_int (integrable_const _)]
    exact integral_mono (hg.abs.integrable_of_hasCompactSupport (.of_compactSpace _))
      (hg_int.sub (integrable_const _) : Integrable fun x ↦ g x - 2 * g x₀) hpt
  rw [hmean, integral_const, smul_eq_mul, hvol, one_mul, zero_sub] at hmono
  linarith

/-- **Infimum form of the mean-zero minimum bound**: for any continuous `g : UnitAddCircle → ℝ` with
`∫ x, g x = 0`, `sInf (Set.range g) ≤ -(∫ x, |g x|) / 2`. -/
theorem sInf_continuous_periodic_le_neg_half_l1 {g : UnitAddCircle → ℝ} (hg : Continuous g)
    (hmean : ∫ x : UnitAddCircle, g x = 0) :
    sInf (Set.range g) ≤ -(∫ x : UnitAddCircle, |g x|) / 2 := by
  obtain ⟨x₀, hx₀⟩ := min_continuous_periodic_le_neg_half_l1 hg hmean
  have hcomp : IsCompact (Set.range g) := by
    rw [← Set.image_univ]; exact isCompact_univ.image hg
  exact (csInf_le hcomp.bddBelow ⟨x₀, rfl⟩).trans hx₀

/-- **Single-coefficient $L^1$ lower bound for trigonometric polynomials**: for any finite
frequency set `s : Finset ℤ`, coefficient map `c : ℤ → ℂ`, and `k ∈ s`,
`‖c k‖ ≤ ∫ u : UnitAddCircle, ‖∑ j ∈ s, c j * fourier j u‖`. -/
theorem l1_lower_bound_of_trigPoly (s : Finset ℤ) (c : ℤ → ℂ) {k : ℤ} (hk : k ∈ s) :
    ‖c k‖ ≤ ∫ u : UnitAddCircle, ‖∑ j ∈ s, c j * fourier j u‖ := by
  let P : UnitAddCircle → ℂ := fun u ↦ ∑ j ∈ s, c j * fourier j u
  have hcoeff : fourierCoeff (T := 1) P k = c k := by
    have hP_sum : P = ∑ j ∈ s, fun u : UnitAddCircle ↦ c j * fourier j u := by
      ext u; simp [P]
    have hint : ∀ j ∈ s, Integrable (fun u : UnitAddCircle ↦ c j * fourier j u) haarAddCircle :=
      fun j _ ↦ (continuous_const.mul (fourier j).continuous).integrable_of_hasCompactSupport
        (.of_compactSpace _)
    rw [hP_sum, fourierCoeff_sum s _ hint, Finset.sum_apply]
    simp_rw [fourierCoeff_const_mul, fourierCoeff_fourier, Pi.single_apply]
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro hk'; exact absurd hk hk'
  have hhaar : (∫ u : UnitAddCircle, ‖P u‖ ∂haarAddCircle) = ∫ u : UnitAddCircle, ‖P u‖ := by
    rw [integral_haarAddCircle, inv_one, one_smul]
  calc ‖c k‖ = ‖fourierCoeff (T := 1) P k‖ := by rw [hcoeff]
    _ = ‖∫ u : UnitAddCircle, fourier (-k) u • P u ∂haarAddCircle‖ := rfl
    _ ≤ ∫ u : UnitAddCircle, ‖fourier (-k) u • P u‖ ∂haarAddCircle :=
        norm_integral_le_integral_norm _
    _ = ∫ u : UnitAddCircle, ‖P u‖ ∂haarAddCircle := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
        dsimp only; rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    _ = ∫ u : UnitAddCircle, ‖P u‖ := hhaar

/-- **Averaged $L^1$ lower bound for trigonometric polynomials**: for any finite `s : Finset ℤ`
and `c : ℤ → ℂ`,
`(1 / (max 1 s.card : ℝ)) * ∑ j ∈ s, ‖c j‖ ≤ ∫ u : UnitAddCircle, ‖∑ j ∈ s, c j * fourier j u‖`. -/
theorem l1_lower_bound_avg_of_trigPoly (s : Finset ℤ) (c : ℤ → ℂ) :
    (1 / (max 1 s.card : ℝ)) * ∑ j ∈ s, ‖c j‖ ≤
      ∫ u : UnitAddCircle, ‖∑ j ∈ s, c j * fourier j u‖ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hpos : 1 ≤ s.card := Finset.one_le_card.mpr hne
    have hmax : (max 1 s.card : ℝ) = s.card := by simp [hpos]
    have hsum : ∑ j ∈ s, ‖c j‖ ≤
        (s.card : ℝ) * ∫ u : UnitAddCircle, ‖∑ j ∈ s, c j * fourier j u‖ := by
      calc ∑ j ∈ s, ‖c j‖ ≤ ∑ _j ∈ s, ∫ u : UnitAddCircle, ‖∑ i ∈ s, c i * fourier i u‖ :=
            Finset.sum_le_sum fun j hj ↦ l1_lower_bound_of_trigPoly s c hj
        _ = (s.card : ℝ) * ∫ u : UnitAddCircle, ‖∑ i ∈ s, c i * fourier i u‖ := by simp
    have hcard_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
    rw [hmax, one_div, inv_mul_le_iff₀ hcard_pos]
    exact hsum

/-- **`Fin s.card`-enumerated finite-set McGehee–Pigno–Smith $L^1$ lower bound**: for every
`s : Finset ℤ` and `c : ℤ → ℂ`,
`(1 / 80) * ∑ j : Fin s.card, ‖c (s.orderEmbOfFin rfl j)‖ / (j + 1) ≤`
`∫ u, ‖∑ k ∈ s, c k * e_k(u)‖`. -/
theorem mcGeheePignoSmith_l1_lower_bound_int_orderEmb (s : Finset ℤ) (c : ℤ → ℂ) :
    (1 / 80 : ℝ) * ∑ j : Fin s.card, ‖c (s.orderEmbOfFin rfl j)‖ / ((j : ℕ) + 1 : ℝ) ≤
      ∫ u : UnitAddCircle, ‖∑ k ∈ s, c k * fourier k u‖ := by
  let e := s.orderEmbOfFin rfl
  have hsum_eq : ∀ u : UnitAddCircle,
      (∑ j : Fin s.card, c (e j) * fourier (e j) u) = ∑ k ∈ s, c k * fourier k u := fun u ↦ by
    have hs := Finset.map_orderEmbOfFin_univ s rfl
    conv_rhs => rw [← hs, Finset.sum_map]
    rfl
  have hbound := mcGeheePignoSmith_l1_lower_bound_const s.card e (fun j ↦ c (e j)) e.strictMono
  simpa only [hsum_eq] using hbound

private lemma card_filter_le_orderEmbOfFin (s : Finset ℤ) (j : Fin s.card) :
    #{m ∈ s | m ≤ s.orderEmbOfFin rfl j} = (j : ℕ) + 1 := by
  let e := s.orderEmbOfFin rfl
  have hbij : #{m ∈ s | m ≤ e j} = #{i : Fin s.card | i ≤ j} := by
    symm
    refine Finset.card_bij (fun i _ ↦ e i) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.orderEmbOfFin_mem s rfl i, e.le_iff_le.mpr hi.2⟩
    · intro m hm
      rw [Finset.mem_filter] at hm
      have hmem : m ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hm.1
      obtain ⟨i, rfl⟩ := hmem
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, e.le_iff_le.mp hm.2⟩, rfl⟩
  rw [hbij]
  have hrange : #{i : Fin s.card | i ≤ j} = #(Finset.range ((j : ℕ) + 1)) := by
    refine Finset.card_bij (fun i _ ↦ (i : ℕ)) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
    · intro i hi; rw [Finset.mem_filter] at hi; rw [Finset.mem_range]; exact Nat.lt_succ_of_le hi.2
    · intro a ha
      rw [Finset.mem_range] at ha
      have ha_le : a ≤ (j : ℕ) := Nat.lt_succ_iff.mp ha
      exact ⟨⟨a, lt_of_le_of_lt ha_le j.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr ha_le⟩, rfl⟩
  rw [hrange, Finset.card_range]

/-- **`ℤ`-indexed finite-set McGehee–Pigno–Smith $L^1$ lower bound**: for every `s : Finset ℤ` and
`c : ℤ → ℂ`,
`(1 / 80) * ∑ k ∈ s, ‖c k‖ / #{m ∈ s | m ≤ k} ≤ ∫ u, ‖∑ k ∈ s, c k * fourier k u‖`. -/
theorem mcGeheePignoSmith_l1_lower_bound_int (s : Finset ℤ) (c : ℤ → ℂ) :
    (1 / 80 : ℝ) * ∑ k ∈ s, ‖c k‖ / (#{m ∈ s | m ≤ k} : ℝ) ≤
      ∫ u : UnitAddCircle, ‖∑ k ∈ s, c k * fourier k u‖ := by
  let e := s.orderEmbOfFin rfl
  have hsum : ∑ k ∈ s, ‖c k‖ / (#{m ∈ s | m ≤ k} : ℝ) =
      ∑ j : Fin s.card, ‖c (e j)‖ / ((j : ℕ) + 1 : ℝ) := by
    have hs := Finset.map_orderEmbOfFin_univ s rfl
    nth_rw 1 [← hs]
    rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [RelEmbedding.coe_toEmbedding]
    rw [card_filter_le_orderEmbOfFin]
    push_cast; rfl
  rw [hsum]
  exact mcGeheePignoSmith_l1_lower_bound_int_orderEmb s c

/-- **Weakened `1 / 200` finite-set McGehee–Pigno–Smith $L^1$ lower bound**: immediate consequence
of `AddCircle.mcGeheePignoSmith_l1_lower_bound_int` using `1 / 200 ≤ 1 / 80`. -/
theorem mcGeheePignoSmith_l1_lower_bound_int_one_div_200 (s : Finset ℤ) (c : ℤ → ℂ) :
    (1 / 200 : ℝ) * ∑ k ∈ s, ‖c k‖ / (#{m ∈ s | m ≤ k} : ℝ) ≤
      ∫ u : UnitAddCircle, ‖∑ k ∈ s, c k * fourier k u‖ := by
  have hsum_nn : 0 ≤ ∑ k ∈ s, ‖c k‖ / (#{m ∈ s | m ≤ k} : ℝ) :=
    Finset.sum_nonneg fun k _ ↦ div_nonneg (norm_nonneg _) (Nat.cast_nonneg _)
  calc (1 / 200 : ℝ) * ∑ k ∈ s, ‖c k‖ / (#{m ∈ s | m ≤ k} : ℝ)
      ≤ (1 / 80 : ℝ) * ∑ k ∈ s, ‖c k‖ / (#{m ∈ s | m ≤ k} : ℝ) :=
        mul_le_mul_of_nonneg_right (by norm_num) hsum_nn
    _ ≤ ∫ u : UnitAddCircle, ‖∑ k ∈ s, c k * fourier k u‖ :=
        mcGeheePignoSmith_l1_lower_bound_int s c

/-! ### 4. Concrete non-vacuity witnesses -/

/-- **Exact vanishing of low-frequency exponential sums on equispaced grids**: for every `0 < n`,
`z : ℝ`, and `1 ≤ |k| < n`, `∑ j : Fin n, exp (-2 π i k (j / n + z)) = 0`. -/
theorem expSum_equispaced_eq_zero {n : ℕ} (hn : 0 < n) (z : ℝ) {k : ℤ}
    (hk1 : 1 ≤ k.natAbs) (hk2 : k.natAbs < n) :
    ∑ j : Fin n, Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n + z)) = 0 := by
  set ω : ℂ := Complex.exp (-2 * Real.pi * Complex.I * k / n)
  have hn_ne : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hterm : ∀ j : Fin n,
      Complex.exp (-2 * Real.pi * Complex.I * k * ((j : ℝ) / n + z)) =
        Complex.exp (-2 * Real.pi * Complex.I * k * z) * ω ^ (j : ℕ) := fun j ↦ by
    rw [← Complex.exp_natCast_mul, ← Complex.exp_add]
    congr 1; push_cast; field_simp [hn_ne]; ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range]
  have hω_ne : ω ≠ 1 := by
    intro h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp h1
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
        Complex.I_ne_zero
    have hdiv : -(k : ℂ) / n = m := by
      apply mul_left_cancel₀ h2piI
      calc 2 * (Real.pi : ℂ) * Complex.I * (-(k : ℂ) / n) =
            -2 * Real.pi * Complex.I * k / n := by ring
        _ = m * (2 * Real.pi * Complex.I) := hm
        _ = 2 * Real.pi * Complex.I * m := by ring
    have hkm : -(k : ℂ) = (m : ℂ) * n := by rw [← hdiv]; field_simp [hn_ne]
    have hkm_int : -k = m * (n : ℤ) := by exact_mod_cast hkm
    have hdvd : (n : ℤ) ∣ k := ⟨-m, by linarith⟩
    have hle : n ≤ k.natAbs :=
      Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) (Int.natCast_dvd.mp hdvd)
    omega
  have hω_pow : ω ^ n = 1 := by
    dsimp only [ω]
    rw [← Complex.exp_natCast_mul]
    have harg : (n : ℂ) * (-2 * Real.pi * Complex.I * k / n) =
        ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by push_cast; field_simp [hn_ne]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I (-k)
  rw [geom_sum_eq hω_ne, hω_pow, sub_self, zero_div, mul_zero]

/-- Concrete Fejér root witness at `n = 3`: `fejerKernel 3 ((1 / 3 : ℝ) : UnitAddCircle) = 0`. -/
theorem fejerKernel_three_one_third_eq_zero :
    fejerKernel 3 ((1 / 3 : ℝ) : UnitAddCircle) = 0 := by
  have hmul := mul_sin_sq_fejerKernel_coe 3 (1 / 3)
  push_cast at hmul
  have hrhs : Real.sin ((3 : ℝ) * Real.pi * (1 / 3)) ^ 2 = 0 := by
    rw [show (3 : ℝ) * Real.pi * (1 / 3) = Real.pi by ring, Real.sin_pi, zero_pow two_ne_zero]
  rw [hrhs] at hmul
  have hsin_pos : 0 < Real.sin (Real.pi * (1 / 3)) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hfac : (3 : ℝ) * Real.sin (Real.pi * (1 / 3)) ^ 2 ≠ 0 := by positivity
  exact (mul_eq_zero.mp hmul).resolve_left hfac

/-- Concrete non-vacuity witness at `n = 3`: the shifted equispaced configuration
`j ↦ (j : ℝ) / 3 + 1 / 7` satisfies the hypotheses of
`AddCircle.exists_perm_shift_of_expSum_small` with `ε = 1 / 12`. -/
theorem expSum_equispaced_three_witness :
    ∀ k : ℤ, 1 ≤ k.natAbs → k.natAbs < 3 →
      ‖∑ j : Fin 3, Complex.exp (-2 * Real.pi * Complex.I * k * (((j : ℝ) / 3 + 1 / 7 : ℝ)))‖ ≤
        (1 / 12 : ℝ) := by
  intro k hk1 hk2
  have hz := expSum_equispaced_eq_zero (n := 3) (by omega) (1 / 7 : ℝ) hk1 hk2
  have hz' : ∑ j : Fin 3, Complex.exp (-2 * Real.pi * Complex.I * k *
      (((j : ℝ) / 3 + 1 / 7 : ℝ))) = 0 := by
    convert hz using 3; push_cast; ring
  rw [hz', norm_zero]
  norm_num

/-- Joint non-vacuity instantiation of `AddCircle.exists_perm_shift_zero_sum_of_expSum_small`
on the `n = 3` shifted equispaced configuration `j ↦ (j : ℝ) / 3 + 1 / 7` with `ε = 1 / 12`. -/
theorem exists_perm_shift_zero_sum_three_witness :
    ∃ π : Equiv.Perm (Fin 3), ∃ z : ℝ, ∃ η : Fin 3 → ℝ,
      (∑ j : Fin 3, η j = 0) ∧ (∀ j : Fin 3, |η j| ≤ 2 * (1 / 12 : ℝ)) ∧
      (∀ j : Fin 3, (((j : ℝ) / 3 + 1 / 7 : ℝ) : UnitAddCircle) =
        (((π.symm j : ℝ) / 3 + z + η (π.symm j) : ℝ) : UnitAddCircle)) := by
  obtain ⟨π, z, η, hsum, hbound, hcoe⟩ := exists_perm_shift_zero_sum_of_expSum_small
    (n := 3) (x := fun j : Fin 3 ↦ ((j : ℝ) / 3 + 1 / 7 : ℝ)) (by omega) (ε := 1 / 12)
    (by norm_num) (by norm_num) expSum_equispaced_three_witness
  refine ⟨π, z, η, hsum, hbound, fun j ↦ ?_⟩
  simpa using hcoe (π.symm j)

/-- Concrete non-vacuity witness for `AddCircle.min_continuous_periodic_le_neg_half_l1` on the
mean-zero real cosine mode `u ↦ (fourier 1 u).re`. -/
theorem min_continuous_periodic_cos_witness :
    ∃ x₀ : UnitAddCircle, (fourier 1 x₀).re ≤ -(∫ u : UnitAddCircle, |(fourier 1 u).re|) / 2 := by
  have hmean : ∫ u : UnitAddCircle, (fourier 1 u).re = 0 := by
    have hcoeff : fourierCoeff (T := 1) (fourier 1) 0 = 0 := by
      rw [fourierCoeff_fourier, Pi.single_eq_of_ne (by norm_num)]
    have hint : Integrable (fun u : UnitAddCircle ↦ fourier (T := 1) 1 u) :=
      (fourier 1).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hre := congrArg Complex.re hcoeff
    rw [fourierCoeff, integral_haarAddCircle, inv_one, one_smul] at hre
    simp only [neg_zero, fourier_zero, one_smul] at hre
    have hcomm := congrArg (fun x ↦ x) (Complex.reCLM.integral_comp_comm hint).symm
    simp only [Complex.reCLM_apply] at hcomm
    rw [← hcomm, hre, Complex.zero_re]
  exact min_continuous_periodic_le_neg_half_l1 (Complex.continuous_re.comp (fourier 1).continuous)
    hmean

/-- Concrete non-vacuity witness for `AddCircle.mcGeheePignoSmith_l1_lower_bound_int` on the
three-frequency trigonometric polynomial `∑ k ∈ {1, 2, 3}, e_k`. -/
theorem mcGeheePignoSmith_three_freq_witness :
    (11 / 480 : ℝ) ≤
      ∫ u : UnitAddCircle, ‖∑ k ∈ ({1, 2, 3} : Finset ℤ), (1 : ℂ) * fourier k u‖ := by
  have h := mcGeheePignoSmith_l1_lower_bound_int ({1, 2, 3} : Finset ℤ) (fun _ ↦ 1)
  have hf1 : {m ∈ ({1, 2, 3} : Finset ℤ) | m ≤ 1} = {1} := by
    ext m; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have hf2 : {m ∈ ({1, 2, 3} : Finset ℤ) | m ≤ 2} = {1, 2} := by
    ext m; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have hf3 : {m ∈ ({1, 2, 3} : Finset ℤ) | m ≤ 3} = {1, 2, 3} := by
    ext m; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]; omega
  have h1 : #{m ∈ ({1, 2, 3} : Finset ℤ) | m ≤ 1} = 1 := by rw [hf1, Finset.card_singleton]
  have h2 : #{m ∈ ({1, 2, 3} : Finset ℤ) | m ≤ 2} = 2 := by
    rw [hf2, Finset.card_pair (by omega)]
  have h3 : #{m ∈ ({1, 2, 3} : Finset ℤ) | m ≤ 3} = 3 := by
    rw [hf3, Finset.card_insert_of_notMem (by simp), Finset.card_pair (by omega)]
  have hlhs : (1 / 80 : ℝ) * ∑ k ∈ ({1, 2, 3} : Finset ℤ),
      ‖(1 : ℂ)‖ / (#{m ∈ ({1, 2, 3} : Finset ℤ) | m ≤ k} : ℝ) = 11 / 480 := by
    rw [Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
      h1, h2, h3]
    norm_num
  exact hlhs.symm.trans_le h

end AddCircle
