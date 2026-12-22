module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.Binomial
public import TauCeti.Analysis.Analytic.TaylorSeries

import PaperLib.Analysis.Analytic.TaylorHadamard
import Mathlib.Analysis.Analytic.Binomial

/-!
# Inverse-Power Convolutions, Partition Faà di Bruno Formula, and Weighted Composition Bounds

Reusable real-analytic and formal power-series infrastructure for:
1. **Inverse-power discrete convolution inequalities**: telescoping bound `∑_{i=1}^N i⁻² ≤ 2`,
   bilinear convolution bounds for `∑_{i=1}^{M-1} i⁻ᵖ(M-i)⁻ᵠ` (`p, q ≥ 2`), specialized `(3,3)`,
   `(3,2)`, `(2,3)`, `(2,2)`, and triple-sum `(3,3,3)` corollaries, and a cubic-decay convolution
   algebra bound for powers of zero-constant-term series `PowerSeries.shiftSeries`.
2. **Integer-partition Faà di Bruno formula for real powers**: `PowerSeries.weightedPartitions`,
   `PowerSeries.partitionLength`, `PowerSeries.fallingProd`, and `PowerSeries.rpowCoeff θ a M`,
   its multinomial equivalence with powers of `shiftSeries`, and the real-analytic Taylor-series
   bridge to `TauCeti.taylorSeries (fun x ↦ (f x) ^ θ) x₀` for `f` analytic at `x₀` with `f x₀ > 0`.
3. **Weighted cubic-decay composition bounds**: uniform-in-degree estimates preserving
   `|a m| ≤ A * C ^ (m - β) / m ^ 3` (`β ∈ (1, 2)`, `C ≥ C₀`) under `rpowCoeff θ`.
4. **Concrete witnesses and sharpness**: degree-`2` coefficient of `(1 + x)^(1/2)`, degree-`3`
   vanishing of `(1 + x)^2`, and sharpness of `p, q ≥ 2` at `p = q = 1`.

## Main declarations

* `PowerSeries.sum_inv_sq_le_two`, `PowerSeries.sum_inv_pow_mul_inv_pow_le`,
  `PowerSeries.sum_inv_cube_mul_inv_cube_le`, `PowerSeries.sum_inv_cube_mul_inv_sq_le`,
  `PowerSeries.sum_inv_sq_mul_inv_cube_le`, `PowerSeries.sum_inv_sq_mul_inv_sq_le`,
  `PowerSeries.sum_triple_inv_cube_le`
* `PowerSeries.shiftSeries`, `PowerSeries.coeff_pow_shiftSeries_of_lt`,
  `PowerSeries.abs_coeff_pow_le_of_cubic_bound`
* `PowerSeries.weightedPartitions`, `PowerSeries.partitionLength`, `PowerSeries.fallingProd`,
  `PowerSeries.fallingProd_eq_factorial_mul_choose`, `PowerSeries.abs_ring_choose_le`,
  `PowerSeries.rpowCoeff`, `PowerSeries.rpowCoeff_one`, `PowerSeries.rpowCoeff_two`
* `PowerSeries.coeff_pow_shiftSeries_eq_sum_weightedPartitions`,
  `PowerSeries.rpowCoeff_eq_sum_coeff_pow`, `PowerSeries.analyticAt_rpow_of_pos`,
  `PowerSeries.coeff_taylorSeries_rpow_eq_rpowCoeff`
* `PowerSeries.abs_rpowCoeff_le_of_cubic_weight`, `PowerSeries.abs_rpowCoeff_le_cubic_plus_quad`
* `PowerSeries.rpowCoeff_half_one_add_X_two`, `PowerSeries.rpowCoeff_two_one_add_X_three`,
  `PowerSeries.not_exists_inv_mul_inv_le_div`, `PowerSeries.not_exists_inv_mul_inv_le_div_sq`

## References

* Christopher Alexander, Mahir Hadžić, Matthew Schrecker, *Supersonic Gravitational Collapse for
  Non-Isentropic Gaseous Stars*, arXiv:2311.18795 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Finset
open scoped Topology

namespace PowerSeries

/-! ### 1. Inverse-Power Convolution Inequalities and Cubic-Decay Algebra -/

section InversePowerConvolution

private lemma sum_inv_sq_le_two_sub_inv {N : ℕ} (hN : 1 ≤ N) :
    ∑ i ∈ Finset.Icc 1 N, (1 : ℝ) / (i : ℝ) ^ 2 ≤ 2 - 1 / (N : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · norm_num
    · rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1 + 1)]
      have hih := ih (by omega)
      have hpos1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have hpos2 : (0 : ℝ) < (n + 1 + 1 : ℕ) := by positivity
      have hstep : (1 : ℝ) / ((n + 1 + 1 : ℕ) : ℝ) ^ 2 ≤
          1 / ((n + 1 : ℕ) : ℝ) - 1 / ((n + 1 + 1 : ℕ) : ℝ) := by
        rw [div_sub_div _ _ hpos1.ne' hpos2.ne',
          div_le_div_iff₀ (pow_pos hpos2 2) (mul_pos hpos1 hpos2)]
        push_cast; nlinarith
      linarith

/-- Elementary telescoping bound for partial sums of inverse squares:
`∑_{i=1}^N 1 / i^2 ≤ 2` for every `N : ℕ`. -/
theorem sum_inv_sq_le_two (N : ℕ) :
    ∑ i ∈ Finset.Icc 1 N, (1 : ℝ) / (i : ℝ) ^ 2 ≤ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · norm_num
  · linarith [sum_inv_sq_le_two_sub_inv (Nat.pos_of_ne_zero hN),
      show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]

private lemma sum_inv_pow_half_le {p q M : ℕ} (hp : 2 ≤ p) (hM : 2 ≤ M) {S : Finset ℕ}
    (hS : ∀ i ∈ S, 1 ≤ i ∧ i < M ∧ M ≤ 2 * (M - i)) :
    ∑ i ∈ S, (1 : ℝ) / ((i : ℝ) ^ p * ((M - i : ℕ) : ℝ) ^ q) ≤
      (2 : ℝ) ^ (q + 1) / (M : ℝ) ^ (min p q) := by
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hterm : ∀ i ∈ S, (1 : ℝ) / ((i : ℝ) ^ p * ((M - i : ℕ) : ℝ) ^ q) ≤
      ((2 : ℝ) ^ q / (M : ℝ) ^ (min p q)) * ((1 : ℝ) / (i : ℝ) ^ 2) := fun i hi ↦ by
    obtain ⟨hi1', _, hmi'⟩ := hS i hi
    have hi1 : (1 : ℝ) ≤ (i : ℝ) := by exact_mod_cast hi1'
    have hmi : (M : ℝ) / 2 ≤ ((M - i : ℕ) : ℝ) := by
      linarith [show (M : ℝ) ≤ 2 * ((M - i : ℕ) : ℝ) by exact_mod_cast hmi']
    have hpow_mi : (M : ℝ) ^ (min p q) / (2 : ℝ) ^ q ≤ ((M - i : ℕ) : ℝ) ^ q :=
      (div_le_div_of_nonneg_right (pow_le_pow_right₀ hM1 (min_le_right p q)) (by positivity)).trans
        (by rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) hmi q)
    calc (1 : ℝ) / ((i : ℝ) ^ p * ((M - i : ℕ) : ℝ) ^ q)
        ≤ 1 / ((i : ℝ) ^ 2 * ((M : ℝ) ^ (min p q) / (2 : ℝ) ^ q)) :=
          one_div_le_one_div_of_le (by positivity)
            (mul_le_mul (pow_le_pow_right₀ hi1 hp) hpow_mi (by positivity) (by positivity))
      _ = ((2 : ℝ) ^ q / (M : ℝ) ^ (min p q)) * (1 / (i : ℝ) ^ 2) := by field_simp
  have hsub : S ⊆ Finset.Icc 1 M := fun i hi ↦
    let ⟨hi1, hiM, _⟩ := hS i hi; Finset.mem_Icc.mpr ⟨hi1, hiM.le⟩
  calc ∑ i ∈ S, (1 : ℝ) / ((i : ℝ) ^ p * ((M - i : ℕ) : ℝ) ^ q)
      ≤ ((2 : ℝ) ^ q / (M : ℝ) ^ (min p q)) * ∑ i ∈ S, (1 : ℝ) / (i : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
    _ ≤ ((2 : ℝ) ^ q / (M : ℝ) ^ (min p q)) * ∑ i ∈ Finset.Icc 1 M, (1 : ℝ) / (i : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity) (by positivity)
    _ ≤ ((2 : ℝ) ^ q / (M : ℝ) ^ (min p q)) * 2 := by gcongr; exact sum_inv_sq_le_two M
    _ = (2 : ℝ) ^ (q + 1) / (M : ℝ) ^ (min p q) := by rw [pow_succ]; ring

/-- Bilinear inverse-power discrete convolution inequality: for exponents `p, q ≥ 2` and `M ≥ 2`,
`∑_{i=1}^{M-1} 1 / (i^p * (M - i)^q) ≤ (2^(p + 1) + 2^(q + 1)) / M^(min p q)`. -/
theorem sum_inv_pow_mul_inv_pow_le {p q M : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hM : 2 ≤ M) :
    ∑ i ∈ Finset.Ico 1 M, (1 : ℝ) / ((i : ℝ) ^ p * ((M - i : ℕ) : ℝ) ^ q) ≤
      ((2 : ℝ) ^ (p + 1) + (2 : ℝ) ^ (q + 1)) / (M : ℝ) ^ (min p q) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ico 1 M) (fun i ↦ 2 * i ≤ M)]
  set S₁ := (Finset.Ico 1 M).filter (fun i ↦ 2 * i ≤ M)
  set S₂ := (Finset.Ico 1 M).filter (fun i ↦ ¬ 2 * i ≤ M)
  set T₂ := (Finset.Ico 1 M).filter (fun j ↦ 2 * j < M)
  have hS₁ : ∑ i ∈ S₁, (1 : ℝ) / ((i : ℝ) ^ p * ((M - i : ℕ) : ℝ) ^ q) ≤
      (2 : ℝ) ^ (q + 1) / (M : ℝ) ^ (min p q) :=
    sum_inv_pow_half_le hp hM fun i hi ↦ by
      simp only [S₁, Finset.mem_filter, Finset.mem_Ico] at hi; omega
  have hS₂_eq : ∑ i ∈ S₂, (1 : ℝ) / ((i : ℝ) ^ p * ((M - i : ℕ) : ℝ) ^ q) =
      ∑ j ∈ T₂, (1 : ℝ) / ((j : ℝ) ^ q * ((M - j : ℕ) : ℝ) ^ p) :=
    Finset.sum_bij (fun i _ ↦ M - i)
      (fun i hi ↦ by simp only [S₂, T₂, Finset.mem_filter, Finset.mem_Ico] at hi ⊢; omega)
      (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [S₂, Finset.mem_filter, Finset.mem_Ico] at hi₁ hi₂; omega)
      (fun j hj ↦ ⟨M - j,
        by simp only [S₂, T₂, Finset.mem_filter, Finset.mem_Ico] at hj ⊢; omega,
        by simp only [T₂, Finset.mem_filter, Finset.mem_Ico] at hj; omega⟩)
      (fun i hi ↦ by
        simp only [S₂, Finset.mem_filter, Finset.mem_Ico] at hi
        rw [Nat.sub_sub_self hi.1.2.le, mul_comm])
  have hS₂ : ∑ i ∈ S₂, (1 : ℝ) / ((i : ℝ) ^ p * ((M - i : ℕ) : ℝ) ^ q) ≤
      (2 : ℝ) ^ (p + 1) / (M : ℝ) ^ (min p q) := by
    rw [hS₂_eq, min_comm p q]
    exact sum_inv_pow_half_le hq hM fun j hj ↦ by
      simp only [T₂, Finset.mem_filter, Finset.mem_Ico] at hj; omega
  linarith [show ((2 : ℝ) ^ (p + 1) + (2 : ℝ) ^ (q + 1)) / (M : ℝ) ^ (min p q) =
    (2 : ℝ) ^ (q + 1) / (M : ℝ) ^ (min p q) + (2 : ℝ) ^ (p + 1) / (M : ℝ) ^ (min p q) by ring]

/-- Cubic-cubic convolution bound: `∑_{i=1}^{M-1} 1 / (i^3 * (M - i)^3) ≤ 32 / M^3`. -/
theorem sum_inv_cube_mul_inv_cube_le {M : ℕ} (hM : 2 ≤ M) :
    ∑ i ∈ Finset.Ico 1 M, (1 : ℝ) / ((i : ℝ) ^ 3 * ((M - i : ℕ) : ℝ) ^ 3) ≤ 32 / (M : ℝ) ^ 3 :=
  (sum_inv_pow_mul_inv_pow_le (p := 3) (q := 3) (by omega) (by omega) hM).trans_eq (by norm_num)

/-- Cubic-quadratic convolution bound: `∑_{i=1}^{M-1} 1 / (i^3 * (M - i)^2) ≤ 24 / M^2`. -/
theorem sum_inv_cube_mul_inv_sq_le {M : ℕ} (hM : 2 ≤ M) :
    ∑ i ∈ Finset.Ico 1 M, (1 : ℝ) / ((i : ℝ) ^ 3 * ((M - i : ℕ) : ℝ) ^ 2) ≤ 24 / (M : ℝ) ^ 2 :=
  (sum_inv_pow_mul_inv_pow_le (p := 3) (q := 2) (by omega) (by omega) hM).trans_eq (by norm_num)

/-- Quadratic-cubic convolution bound: `∑_{i=1}^{M-1} 1 / (i^2 * (M - i)^3) ≤ 24 / M^2`. -/
theorem sum_inv_sq_mul_inv_cube_le {M : ℕ} (hM : 2 ≤ M) :
    ∑ i ∈ Finset.Ico 1 M, (1 : ℝ) / ((i : ℝ) ^ 2 * ((M - i : ℕ) : ℝ) ^ 3) ≤ 24 / (M : ℝ) ^ 2 :=
  (sum_inv_pow_mul_inv_pow_le (p := 2) (q := 3) (by omega) (by omega) hM).trans_eq (by norm_num)

/-- Quadratic-quadratic convolution bound: `∑_{i=1}^{M-1} 1 / (i^2 * (M - i)^2) ≤ 16 / M^2`. -/
theorem sum_inv_sq_mul_inv_sq_le {M : ℕ} (hM : 2 ≤ M) :
    ∑ i ∈ Finset.Ico 1 M, (1 : ℝ) / ((i : ℝ) ^ 2 * ((M - i : ℕ) : ℝ) ^ 2) ≤ 16 / (M : ℝ) ^ 2 :=
  (sum_inv_pow_mul_inv_pow_le (p := 2) (q := 2) (by omega) (by omega) hM).trans_eq (by norm_num)

/-- Triple cubic discrete convolution bound: for `M ≥ 3`,
`∑_{i=1}^{M-2} ∑_{j=1}^{M-i-1} 1 / (i^3 * j^3 * (M - i - j)^3) ≤ 1024 / M^3`. -/
theorem sum_triple_inv_cube_le {M : ℕ} (hM : 3 ≤ M) :
    ∑ i ∈ Finset.Ico 1 (M - 1), ∑ j ∈ Finset.Ico 1 (M - i),
      (1 : ℝ) / ((i : ℝ) ^ 3 * (j : ℝ) ^ 3 * ((M - i - j : ℕ) : ℝ) ^ 3) ≤
      1024 / (M : ℝ) ^ 3 := by
  calc ∑ i ∈ Finset.Ico 1 (M - 1), ∑ j ∈ Finset.Ico 1 (M - i),
          (1 : ℝ) / ((i : ℝ) ^ 3 * (j : ℝ) ^ 3 * ((M - i - j : ℕ) : ℝ) ^ 3)
      ≤ 32 * ∑ i ∈ Finset.Ico 1 (M - 1), (1 : ℝ) / ((i : ℝ) ^ 3 * ((M - i : ℕ) : ℝ) ^ 3) := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i hi ↦ ?_
        rw [Finset.mem_Ico] at hi
        rw [Finset.sum_congr rfl fun (j : ℕ) _ ↦ show
          (1 : ℝ) / ((i : ℝ) ^ 3 * (j : ℝ) ^ 3 * ((M - i - j : ℕ) : ℝ) ^ 3) =
            (1 / (i : ℝ) ^ 3) * (1 / ((j : ℝ) ^ 3 * (((M - i) - j : ℕ) : ℝ) ^ 3)) by ring,
          ← Finset.mul_sum]
        calc (1 / (i : ℝ) ^ 3) * ∑ j ∈ Finset.Ico 1 (M - i),
                (1 : ℝ) / ((j : ℝ) ^ 3 * (((M - i) - j : ℕ) : ℝ) ^ 3)
            ≤ (1 / (i : ℝ) ^ 3) * (32 / ((M - i : ℕ) : ℝ) ^ 3) := by
              gcongr; exact sum_inv_cube_mul_inv_cube_le (by omega)
          _ = 32 * ((1 : ℝ) / ((i : ℝ) ^ 3 * ((M - i : ℕ) : ℝ) ^ 3)) := by ring
    _ ≤ 32 * ∑ i ∈ Finset.Ico 1 M, (1 : ℝ) / ((i : ℝ) ^ 3 * ((M - i : ℕ) : ℝ) ^ 3) := by
        gcongr; omega
    _ ≤ 32 * (32 / (M : ℝ) ^ 3) := by gcongr; exact sum_inv_cube_mul_inv_cube_le (by omega)
    _ = 1024 / (M : ℝ) ^ 3 := by ring

/-- The formal power series obtained from `a : ℕ → ℝ` by zeroing its constant term and keeping
`a m` for every `m ≥ 1`. -/
def shiftSeries (a : ℕ → ℝ) : PowerSeries ℝ := PowerSeries.mk fun m ↦ if m = 0 then 0 else a m

theorem shiftSeries_def (a : ℕ → ℝ) :
    shiftSeries a = PowerSeries.mk fun m ↦ if m = 0 then 0 else a m := rfl

theorem coeff_shiftSeries (a : ℕ → ℝ) (m : ℕ) :
    coeff m (shiftSeries a) = if m = 0 then 0 else a m := coeff_mk m _

@[simp, grind =]
theorem coeff_shiftSeries_zero (a : ℕ → ℝ) : coeff 0 (shiftSeries a) = 0 := by
  simp [coeff_shiftSeries]

@[simp, grind =]
theorem constantCoeff_shiftSeries (a : ℕ → ℝ) : constantCoeff (shiftSeries a) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_shiftSeries_zero]

@[simp]
theorem coeff_shiftSeries_of_ne_zero (a : ℕ → ℝ) {m : ℕ} (hm : m ≠ 0) :
    coeff m (shiftSeries a) = a m := by simp [coeff_shiftSeries, hm]

/-- Any coefficient of `(shiftSeries a) ^ r` of degree strictly below `r` vanishes. -/
theorem coeff_pow_shiftSeries_of_lt (a : ℕ → ℝ) {r m : ℕ} (hm : m < r) :
    coeff m ((shiftSeries a) ^ r) = 0 := by
  induction r generalizing m with
  | zero => omega
  | succ r ih =>
    rw [pow_succ, coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    rcases eq_or_ne p.2 0 with hp2 | hp2
    · rw [hp2, coeff_shiftSeries_zero, mul_zero]
    · rw [ih (by omega), zero_mul]

/-- Weighted cubic-decay convolution algebra estimate: if `|a k| ≤ B / k^3` for all `1 ≤ k ≤ M`,
then for every `r ≥ 1` and `1 ≤ m ≤ M`,
`|coeff m ((shiftSeries a) ^ r)| ≤ 32 ^ (r - 1) * B ^ r / m^3`. -/
theorem abs_coeff_pow_le_of_cubic_bound {a : ℕ → ℝ} {B : ℝ} {M r m : ℕ}
    (hB : 0 ≤ B) (ha : ∀ k, 1 ≤ k → k ≤ M → |a k| ≤ B / (k : ℝ) ^ 3)
    (hr : 1 ≤ r) (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    |coeff m ((shiftSeries a) ^ r)| ≤ 32 ^ (r - 1) * B ^ r / (m : ℝ) ^ 3 := by
  induction r generalizing m with
  | zero => omega
  | succ r ih =>
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa [pow_one, coeff_shiftSeries_of_ne_zero a (by omega : m ≠ 0)] using ha m hm1 hmM
    · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
      by_cases hm2 : m < 2
      · rw [coeff_pow_shiftSeries_of_lt a (by omega), abs_zero]; positivity
      · push Not at hm2
        have hmul : coeff m ((shiftSeries a) ^ (r + 1)) =
            ∑ i ∈ Finset.Ico 1 m, coeff i ((shiftSeries a) ^ r) * a (m - i) := by
          rw [pow_succ, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
            (fun i j ↦ coeff i ((shiftSeries a) ^ r) * coeff j (shiftSeries a)),
            Finset.sum_range_succ, Nat.sub_self, coeff_shiftSeries_zero, mul_zero, add_zero,
            show Finset.range m = insert 0 (Finset.Ico 1 m) by
              ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
            Finset.sum_insert (by simp), coeff_pow_shiftSeries_of_lt a (by omega),
            zero_mul, zero_add]
          exact Finset.sum_congr rfl fun i hi ↦ by
            rw [Finset.mem_Ico] at hi; rw [coeff_shiftSeries_of_ne_zero a (by omega)]
        rw [hmul]
        calc |∑ i ∈ Finset.Ico 1 m, coeff i ((shiftSeries a) ^ r) * a (m - i)|
            ≤ (32 ^ (r - 1) * B ^ (r + 1)) *
                ∑ i ∈ Finset.Ico 1 m, (1 : ℝ) / ((i : ℝ) ^ 3 * ((m - i : ℕ) : ℝ) ^ 3) := by
              rw [Finset.mul_sum]
              refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi ↦ ?_)
              rw [Finset.mem_Ico] at hi; rw [abs_mul]
              calc |coeff i ((shiftSeries a) ^ r)| * |a (m - i)|
                  ≤ (32 ^ (r - 1) * B ^ r / (i : ℝ) ^ 3) * (B / ((m - i : ℕ) : ℝ) ^ 3) :=
                    mul_le_mul (ih hr1 hi.1 (by omega)) (ha (m - i) (by omega) (by omega))
                      (abs_nonneg _) (by positivity)
                _ = (32 ^ (r - 1) * B ^ (r + 1)) *
                      ((1 : ℝ) / ((i : ℝ) ^ 3 * ((m - i : ℕ) : ℝ) ^ 3)) := by rw [pow_succ]; ring
          _ ≤ (32 ^ (r - 1) * B ^ (r + 1)) * (32 / (m : ℝ) ^ 3) := by
              gcongr; exact sum_inv_cube_mul_inv_cube_le hm2
          _ = 32 ^ r * B ^ (r + 1) / (m : ℝ) ^ 3 := by
              have h32 : (32 : ℝ) ^ (r - 1) * 32 = 32 ^ r := by
                rw [← pow_succ, Nat.sub_add_cancel hr1]
              rw [← h32]; ring

end InversePowerConvolution

/-! ### 2. Integer-Partition Faà di Bruno Formula for Real Powers -/

section PartitionFaaDiBruno

/-- The finite set of multiplicity vectors `lam : Fin M → ℕ` representing integer partitions of `M`,
i.e., satisfying `∑ k : Fin M, (k.1 + 1) * lam k = M`. -/
def weightedPartitions (M : ℕ) : Finset (Fin M → ℕ) :=
  (Fintype.piFinset fun _ : Fin M ↦ Finset.range (M + 1)).filter fun lam ↦
    ∑ k : Fin M, (k.val + 1) * lam k = M

theorem weightedPartitions_def (M : ℕ) :
    weightedPartitions M = (Fintype.piFinset fun _ : Fin M ↦ Finset.range (M + 1)).filter fun lam ↦
      ∑ k : Fin M, (k.val + 1) * lam k = M := rfl

@[simp, grind =]
theorem mem_weightedPartitions_iff {M : ℕ} {lam : Fin M → ℕ} :
    lam ∈ weightedPartitions M ↔ ∑ k : Fin M, (k.val + 1) * lam k = M := by
  simp only [weightedPartitions, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro h k
  have hk : lam k ≤ (k.val + 1) * lam k := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have hle : (k.val + 1) * lam k ≤ ∑ j : Fin M, (j.val + 1) * lam j :=
    Finset.single_le_sum (f := fun j : Fin M ↦ (j.val + 1) * lam j)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ k)
  omega

/-- The total number of parts `∑ k : Fin M, lam k` of a multiplicity vector `lam : Fin M → ℕ`. -/
def partitionLength {M : ℕ} (lam : Fin M → ℕ) : ℕ := ∑ k : Fin M, lam k

theorem partitionLength_def {M : ℕ} (lam : Fin M → ℕ) :
    partitionLength lam = ∑ k : Fin M, lam k := rfl

/-- Every weighted partition of `M` has total length at most `M`. -/
theorem partitionLength_le_of_mem_weightedPartitions {M : ℕ} {lam : Fin M → ℕ}
    (h : lam ∈ weightedPartitions M) : partitionLength lam ≤ M := by
  rw [mem_weightedPartitions_iff] at h
  calc partitionLength lam = ∑ k : Fin M, lam k := rfl
    _ ≤ ∑ k : Fin M, (k.val + 1) * lam k :=
        Finset.sum_le_sum fun k _ ↦ Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    _ = M := h

/-- For `M ≥ 1`, every weighted partition of `M` has length at least `1`. -/
theorem one_le_partitionLength_of_mem_weightedPartitions {M : ℕ} (hM : 1 ≤ M) {lam : Fin M → ℕ}
    (h : lam ∈ weightedPartitions M) : 1 ≤ partitionLength lam := by
  rw [mem_weightedPartitions_iff] at h
  by_contra hlt
  have h0 : partitionLength lam = 0 := by omega
  rw [partitionLength_def, Finset.sum_eq_zero_iff] at h0
  have : ∑ k : Fin M, (k.val + 1) * lam k = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [h0 k (Finset.mem_univ k), mul_zero]
  omega

/-- The real falling factorial product `∏_{j=0}^{r-1} (θ - j)`. -/
def fallingProd (θ : ℝ) (r : ℕ) : ℝ := ∏ j ∈ Finset.range r, (θ - (j : ℝ))

theorem fallingProd_def (θ : ℝ) (r : ℕ) :
    fallingProd θ r = ∏ j ∈ Finset.range r, (θ - (j : ℝ)) := rfl

@[simp, grind =]
theorem fallingProd_zero (θ : ℝ) : fallingProd θ 0 = 1 := by simp [fallingProd]

@[simp, grind =]
theorem fallingProd_succ (θ : ℝ) (r : ℕ) :
    fallingProd θ (r + 1) = fallingProd θ r * (θ - (r : ℝ)) := by
  simp [fallingProd, Finset.prod_range_succ]

/-- The real falling factorial equals `r! * Ring.choose θ r`. -/
theorem fallingProd_eq_factorial_mul_choose (θ : ℝ) (r : ℕ) :
    fallingProd θ r = (r.factorial : ℝ) * Ring.choose θ r := by
  have hpoch : fallingProd θ r = (descPochhammer ℤ r).smeval θ := by
    induction r with
    | zero => simp [fallingProd]
    | succ r ih =>
      rw [fallingProd_succ, ih, descPochhammer_succ_right, Polynomial.smeval_mul,
        Polynomial.smeval_sub, Polynomial.smeval_X, Polynomial.smeval_natCast, pow_one, pow_zero,
        nsmul_one]
  rw [hpoch, Ring.descPochhammer_eq_factorial_smul_choose, nsmul_eq_mul]

/-- Elementary exponential upper bound on real generalized binomial coefficients:
`|Ring.choose θ r| ≤ (1 + |θ|) ^ r` for all `θ : ℝ` and `r : ℕ`. -/
theorem abs_ring_choose_le (θ : ℝ) (r : ℕ) : |Ring.choose θ r| ≤ (1 + |θ|) ^ r := by
  have hfac_prod : (r.factorial : ℝ) = ∏ j ∈ Finset.range r, ((j : ℝ) + 1) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Nat.factorial_succ, Nat.cast_mul, Finset.prod_range_succ, ← ih]; push_cast; ring
  have hfac_pos : (0 : ℝ) < (r.factorial : ℝ) := by positivity
  rw [← mul_le_mul_iff_right₀ hfac_pos]
  calc (r.factorial : ℝ) * |Ring.choose θ r|
      = ∏ j ∈ Finset.range r, |θ - (j : ℝ)| := by
        rw [← abs_of_pos hfac_pos, ← abs_mul, ← fallingProd_eq_factorial_mul_choose,
          fallingProd_def, Finset.abs_prod]
    _ ≤ ∏ j ∈ Finset.range r, (((j : ℝ) + 1) * (1 + |θ|)) := by
        gcongr with j _
        calc |θ - (j : ℝ)| ≤ |θ| + (j : ℝ) :=
              (abs_sub θ (j : ℝ)).trans_eq (by rw [Nat.abs_cast j])
          _ ≤ ((j : ℝ) + 1) * (1 + |θ|) := by
              nlinarith [abs_nonneg θ, Nat.cast_nonneg (α := ℝ) j]
    _ = (r.factorial : ℝ) * (1 + |θ|) ^ r := by
        rw [Finset.prod_mul_distrib, ← hfac_prod, Finset.prod_const, Finset.card_range]

/-- The degree-`M` Faà di Bruno coefficient for the real power `(∑ a_m x^m)^θ`, defined directly
as `(a 0)^θ` at `M = 0` and as a sum over `weightedPartitions M` for `M ≥ 1`. -/
noncomputable def rpowCoeff (θ : ℝ) (a : ℕ → ℝ) (M : ℕ) : ℝ :=
  if M = 0 then (a 0) ^ θ
  else ∑ lam ∈ weightedPartitions M,
    (fallingProd θ (partitionLength lam) / ∏ k : Fin M, ((lam k).factorial : ℝ)) *
    (a 0) ^ (θ - (partitionLength lam : ℝ)) * ∏ k : Fin M, (a (k.val + 1)) ^ (lam k)

theorem rpowCoeff_def (θ : ℝ) (a : ℕ → ℝ) (M : ℕ) :
    rpowCoeff θ a M = if M = 0 then (a 0) ^ θ
      else ∑ lam ∈ weightedPartitions M,
        (fallingProd θ (partitionLength lam) / ∏ k : Fin M, ((lam k).factorial : ℝ)) *
        (a 0) ^ (θ - (partitionLength lam : ℝ)) * ∏ k : Fin M, (a (k.val + 1)) ^ (lam k) := rfl

@[simp, grind =]
theorem rpowCoeff_zero (θ : ℝ) (a : ℕ → ℝ) : rpowCoeff θ a 0 = (a 0) ^ θ := by simp [rpowCoeff]

theorem rpowCoeff_of_ne_zero (θ : ℝ) (a : ℕ → ℝ) {M : ℕ} (hM : M ≠ 0) :
    rpowCoeff θ a M = ∑ lam ∈ weightedPartitions M,
      (fallingProd θ (partitionLength lam) / ∏ k : Fin M, ((lam k).factorial : ℝ)) *
      (a 0) ^ (θ - (partitionLength lam : ℝ)) * ∏ k : Fin M, (a (k.val + 1)) ^ (lam k) := by
  simp [rpowCoeff, hM]

/-- Degree-`1` Faà di Bruno coefficient: `rpowCoeff θ a 1 = θ * (a 0) ^ (θ - 1) * a 1`. -/
theorem rpowCoeff_one (θ : ℝ) (a : ℕ → ℝ) : rpowCoeff θ a 1 = θ * (a 0) ^ (θ - 1) * a 1 := by
  rw [rpowCoeff_of_ne_zero θ a one_ne_zero]
  have hwp : weightedPartitions 1 = {fun _ : Fin 1 ↦ 1} := by
    ext lam; rw [mem_weightedPartitions_iff, Finset.mem_singleton, Fin.sum_univ_one]
    simp only [Fin.val_zero, zero_add, one_mul]
    exact ⟨fun h ↦ funext fun k ↦ by fin_cases k; exact h, fun h ↦ by rw [h]⟩
  rw [hwp, Finset.sum_singleton]; simp [partitionLength, fallingProd]

/-- Degree-`2` Faà di Bruno coefficient:
`rpowCoeff θ a 2 = θ * (a 0) ^ (θ - 1) * a 2 + (θ * (θ - 1) / 2) * (a 0) ^ (θ - 2) * (a 1) ^ 2`. -/
theorem rpowCoeff_two (θ : ℝ) (a : ℕ → ℝ) :
    rpowCoeff θ a 2 =
      θ * (a 0) ^ (θ - 1) * a 2 + (θ * (θ - 1) / 2) * (a 0) ^ (θ - 2) * (a 1) ^ 2 := by
  rw [rpowCoeff_of_ne_zero θ a (by decide)]
  let lam₁ : Fin 2 → ℕ := ![0, 1]
  let lam₂ : Fin 2 → ℕ := ![2, 0]
  have hne : lam₁ ≠ lam₂ := fun h ↦ by simpa [lam₁, lam₂] using congrFun h 0
  have hwp : weightedPartitions 2 = {lam₁, lam₂} := by
    ext lam
    rw [mem_weightedPartitions_iff, Finset.mem_insert, Finset.mem_singleton, Fin.sum_univ_two]
    simp only [Fin.val_zero, zero_add, one_mul, Fin.val_one]
    refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp [lam₁, lam₂]⟩
    rcases (by omega : (lam 0 = 0 ∧ lam 1 = 1) ∨ (lam 0 = 2 ∧ lam 1 = 0)) with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · left; ext k; fin_cases k <;> simp [lam₁, h0, h1]
    · right; ext k; fin_cases k <;> simp [lam₂, h0, h1]
  rw [hwp, Finset.sum_pair hne,
    show partitionLength lam₁ = 1 by simp [partitionLength, Fin.sum_univ_two, lam₁],
    show partitionLength lam₂ = 2 by simp [partitionLength, Fin.sum_univ_two, lam₂]]
  simp [Fin.prod_univ_two, lam₁, lam₂, fallingProd, Finset.prod_range_succ]

private lemma coeff_pow_eq_of_coeff_eq_le {φ ψ : PowerSeries ℝ} {M : ℕ}
    (h : ∀ m ≤ M, coeff m φ = coeff m ψ) (r : ℕ) :
    ∀ m ≤ M, coeff m (φ ^ r) = coeff m (ψ ^ r) := by
  induction r with
  | zero => intro m _; simp
  | succ r ih =>
    intro m hm; rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp; rw [ih p.1 (by omega), h p.2 (by omega)]

/-- Multinomial expansion of `coeff M ((shiftSeries a) ^ r)` as a sum over weighted partitions of
`M` having total length `r`. -/
theorem coeff_pow_shiftSeries_eq_sum_weightedPartitions (a : ℕ → ℝ) (M r : ℕ) :
    coeff M ((shiftSeries a) ^ r) =
      ∑ lam ∈ (weightedPartitions M).filter (fun lam ↦ partitionLength lam = r),
        (Nat.multinomial Finset.univ lam : ℝ) * ∏ k : Fin M, (a (k.val + 1)) ^ (lam k) := by
  classical
  let P : PowerSeries ℝ := ∑ k : Fin M, C (a (k.val + 1)) * (X : PowerSeries ℝ) ^ (k.val + 1)
  have hP_coeff : ∀ m ≤ M, coeff m (shiftSeries a) = coeff m P := fun m hm ↦ by
    simp only [P, map_sum, coeff_C_mul, coeff_X_pow]
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [coeff_shiftSeries_zero]; exact (Finset.sum_eq_zero fun _ _ ↦ by simp).symm
    · rw [coeff_shiftSeries_of_ne_zero a hm0]
      let k₀ : Fin M := ⟨m - 1, by omega⟩
      symm; rw [Finset.sum_eq_single k₀]
      · have hm_eq : k₀.val + 1 = m := by simp only [k₀]; omega
        simp [hm_eq]
      · intro k _ hk; simp [show m ≠ k.val +
          1 from fun heq ↦ hk (Fin.ext (by simp only [k₀]; omega))]
      · intro h; exact absurd (Finset.mem_univ k₀) h
  rw [coeff_pow_eq_of_coeff_eq_le hP_coeff r M le_rfl]
  simp only [P, Finset.sum_pow_eq_sum_piAntidiag, map_sum]
  have hterm : ∀ lam : Fin M → ℕ,
      coeff M ((Nat.multinomial Finset.univ lam : PowerSeries ℝ) *
        ∏ k : Fin M, (C (a (k.val + 1)) * (X : PowerSeries ℝ) ^ (k.val + 1)) ^ (lam k)) =
      if ∑ k : Fin M, (k.val + 1) * lam k = M then
        (Nat.multinomial Finset.univ lam : ℝ) * ∏ k : Fin M, (a (k.val + 1)) ^ (lam k)
      else 0 := fun lam ↦ by
    have hprod : ∏ k : Fin M, (C (a (k.val + 1)) * (X : PowerSeries ℝ) ^ (k.val + 1)) ^ (lam k) =
        C (∏ k : Fin M, (a (k.val + 1)) ^ (lam k)) *
          (X : PowerSeries ℝ) ^ (∑ k : Fin M, (k.val + 1) * lam k) := by
      simp_rw [mul_pow, Finset.prod_mul_distrib, ← map_pow, ← map_prod, ← pow_mul,
        ← Finset.prod_pow_eq_pow_sum]
    rw [hprod, coeff_natCast_mul, coeff_C_mul, coeff_X_pow]
    by_cases h : ∑ k : Fin M, (k.val + 1) * lam k = M
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hterm, ← Finset.sum_filter]
  congr 1; ext lam
  rw [Finset.mem_filter, Finset.mem_filter, Finset.mem_piAntidiag, mem_weightedPartitions_iff,
    partitionLength_def]
  simp [and_comm]

/-- Multinomial-partition equivalence: for `M ≥ 1`, the partition sum `rpowCoeff θ a M` equals
`∑_{r=1}^M Ring.choose θ r * (a 0)^(θ - r) * coeff M ((shiftSeries a) ^ r)`. -/
theorem rpowCoeff_eq_sum_coeff_pow (θ : ℝ) (a : ℕ → ℝ) {M : ℕ} (hM : 1 ≤ M) :
    rpowCoeff θ a M =
      ∑ r ∈ Finset.Icc 1 M,
        Ring.choose θ r * (a 0) ^ (θ - (r : ℝ)) * coeff M ((shiftSeries a) ^ r) := by
  classical
  rw [rpowCoeff_of_ne_zero θ a (by omega)]
  have hmaps : ∀ lam ∈ weightedPartitions M, partitionLength lam ∈ Finset.Icc 1 M := fun lam h ↦
    Finset.mem_Icc.mpr ⟨one_le_partitionLength_of_mem_weightedPartitions hM h,
      partitionLength_le_of_mem_weightedPartitions h⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [coeff_pow_shiftSeries_eq_sum_weightedPartitions, Finset.mul_sum]
  refine Finset.sum_congr rfl fun lam hlam ↦ ?_
  rw [Finset.mem_filter] at hlam
  have hspec : (∏ k : Fin M, ((lam k).factorial : ℝ)) * (Nat.multinomial Finset.univ lam : ℝ) =
      (r.factorial : ℝ) := by
    have hnat := Nat.multinomial_spec Finset.univ lam
    rw [← partitionLength_def, hlam.2] at hnat; exact_mod_cast hnat
  have hprod_ne : (∏ k : Fin M, ((lam k).factorial : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (lam k))
  have hmult : (Nat.multinomial Finset.univ lam : ℝ) =
      (r.factorial : ℝ) / ∏ k : Fin M, ((lam k).factorial : ℝ) :=
    eq_div_of_mul_eq hprod_ne (by linarith)
  rw [hlam.2, hmult, fallingProd_eq_factorial_mul_choose]; ring

/-! ### 3. Real-Analytic Taylor-Series Bridge -/

/-- If `f : ℝ → ℝ` is real-analytic at `x₀` with `0 < f x₀`, then `fun x ↦ (f x) ^ θ` is
real-analytic at `x₀` for every real exponent `θ : ℝ`. -/
theorem analyticAt_rpow_of_pos {f : ℝ → ℝ} {x₀ θ : ℝ}
    (hf : AnalyticAt ℝ f x₀) (hf0 : 0 < f x₀) :
    AnalyticAt ℝ (fun x ↦ (f x) ^ θ) x₀ := by
  let h : ℝ → ℝ := fun x ↦ (f x - f x₀) / f x₀
  have hh : AnalyticAt ℝ h x₀ := (hf.sub analyticAt_const).div analyticAt_const hf0.ne'
  have hh0 : h x₀ = 0 := by simp [h]
  refine ((analyticAt_const (v := (f x₀) ^ θ)).mul
    ((Real.one_add_rpow_hasFPowerSeriesAt_zero (a := θ)).analyticAt.comp_of_eq hh hh0)).congr ?_
  have hpos : ∀ᶠ x in 𝓝 x₀, 0 < 1 + h x :=
    (continuousAt_const.add hh.continuousAt).eventually (Ioi_mem_nhds (by simp [hh0]))
  filter_upwards [hpos] with x hx
  have hfx : f x = f x₀ * (1 + h x) := by simp only [h]; field_simp [hf0.ne']; ring
  exact (Real.mul_rpow hf0.le hx.le).symm.trans (congrArg (· ^ θ) hfx.symm)

/-- **Real-analytic Faà di Bruno Taylor-series theorem**: if `f : ℝ → ℝ` is analytic at `x₀` with
`0 < f x₀`, then for every `θ : ℝ` and `M : ℕ`, the `M`-th Taylor coefficient of `fun x ↦ (f x) ^ θ`
at `x₀` equals `rpowCoeff θ (fun m ↦ coeff m (TauCeti.taylorSeries f x₀)) M`. -/
theorem coeff_taylorSeries_rpow_eq_rpowCoeff {f : ℝ → ℝ} {x₀ θ : ℝ}
    (hf : AnalyticAt ℝ f x₀) (hf0 : 0 < f x₀) (M : ℕ) :
    coeff M (TauCeti.taylorSeries (fun x ↦ (f x) ^ θ) x₀) =
      rpowCoeff θ (fun m ↦ coeff m (TauCeti.taylorSeries f x₀)) M := by
  set a : ℕ → ℝ := fun m ↦ coeff m (TauCeti.taylorSeries f x₀)
  have ha0 : a 0 = f x₀ := by simp [a, TauCeti.coeff_taylorSeries]
  rcases eq_or_ne M 0 with rfl | hM
  · simp [TauCeti.coeff_taylorSeries, ha0]
  · let h : ℝ → ℝ := fun x ↦ (f x - f x₀) / f x₀
    have hh : AnalyticAt ℝ h x₀ := (hf.sub analyticAt_const).div analyticAt_const hf0.ne'
    have hh0 : h x₀ = 0 := by simp [h]
    obtain ⟨R, hR, -, -, hrem⟩ :=
      (Real.one_add_rpow_hasFPowerSeriesAt_zero (a := θ)).exists_analyticAt_sub_partialSum_eq
        (M + 1)
    let g : ℝ → ℝ := fun y ↦ R y (fun _ ↦ 1)
    have hgh : AnalyticAt ℝ (fun x ↦ g (h x)) x₀ :=
      (((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (M + 1) ↦ ℝ) ℝ (fun _ ↦ 1)).analyticAt
        (R 0)).comp hR).comp_of_eq hh hh0
    have hterm_an (r : ℕ) :
        AnalyticAt ℝ (fun x ↦ ((f x₀) ^ θ * Ring.choose θ r) * (h x) ^ r) x₀ :=
      analyticAt_const.mul (hh.pow r)
    have hrem_an : AnalyticAt ℝ (fun x ↦ (f x₀) ^ θ * ((h x) ^ (M + 1) * g (h x))) x₀ :=
      analyticAt_const.mul ((hh.pow (M + 1)).mul hgh)
    have hev : (fun x ↦ (f x) ^ θ) =ᶠ[𝓝 x₀]
        (∑ r ∈ Finset.range (M + 1), fun x ↦ ((f x₀) ^ θ * Ring.choose θ r) * (h x) ^ r) +
          fun x ↦ (f x₀) ^ θ * ((h x) ^ (M + 1) * g (h x)) := by
      have hpos : ∀ᶠ x in 𝓝 x₀, 0 < 1 + h x :=
        (continuousAt_const.add hh.continuousAt).eventually (Ioi_mem_nhds (by simp [hh0]))
      have htend : Tendsto h (𝓝 x₀) (𝓝 0) := by simpa [hh0] using hh.continuousAt.tendsto
      filter_upwards [hpos, htend.eventually hrem] with x hx hrx
      have hfx : f x = f x₀ * (1 + h x) := by simp only [h]; field_simp [hf0.ne']; ring
      have hpart : (binomialSeries ℝ θ).partialSum (M + 1) (h x - 0) =
          ∑ r ∈ Finset.range (M + 1), Ring.choose θ r * (h x) ^ r := by
        rw [FormalMultilinearSeries.partialSum]
        exact Finset.sum_congr rfl fun r _ ↦ by rw [binomialSeries_apply]; simp [smul_eq_mul]
      have hR_val : R (h x) (fun _ ↦ h x - 0) = (h x) ^ (M + 1) * g (h x) := by
        rw [show (fun _ : Fin (M + 1) ↦ h x - 0) = fun _ ↦ (h x) • (1 : ℝ) from
          funext fun _ ↦ by simp, (R (h x)).map_smul_univ (fun _ ↦ h x) (fun _ ↦ (1 : ℝ))]
        simp [g, smul_eq_mul]
      rw [hpart, hR_val, sub_eq_iff_eq_add'] at hrx
      simp only [Pi.add_apply, Finset.sum_apply]
      rw [hfx, Real.mul_rpow hf0.le hx.le, hrx, mul_add, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun r _ ↦ by ring
    have hts_h : TauCeti.taylorSeries h x₀ = C (f x₀)⁻¹ * shiftSeries a := by
      rw [show h = (f x₀)⁻¹ • (f - fun _ ↦ f x₀) from funext fun x ↦ by simp [h, div_eq_inv_mul],
        TauCeti.taylorSeries_smul, TauCeti.taylorSeries_sub hf analyticAt_const,
        TauCeti.taylorSeries_const]
      ext m; rw [coeff_smul, coeff_C_mul, map_sub, coeff_C, smul_eq_mul]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · simp [a, hm0]
    have hrem_coeff :
        coeff M (TauCeti.taylorSeries (fun x ↦ (f x₀) ^ θ * ((h x) ^ (M + 1) * g (h x))) x₀) =
          0 := by
      rw [show (fun x ↦ (f x₀) ^ θ * ((h x) ^ (M + 1) * g (h x))) =
          (f x₀) ^ θ • ((h ^ (M + 1)) * fun x ↦ g (h x)) from funext fun x ↦ by simp [smul_eq_mul],
        TauCeti.taylorSeries_smul, TauCeti.taylorSeries_mul (hh.pow (M + 1)) hgh,
        TauCeti.taylorSeries_pow hh (M + 1), hts_h, mul_pow, ← map_pow, coeff_smul, mul_assoc,
        coeff_C_mul, coeff_mul]
      have hzero : ∑ p ∈ Finset.antidiagonal M,
          coeff p.1 ((shiftSeries a) ^ (M + 1)) *
            coeff p.2 (TauCeti.taylorSeries (fun x ↦ g (h x)) x₀) = 0 :=
        Finset.sum_eq_zero fun p hp ↦ by
          rw [Finset.mem_antidiagonal] at hp
          rw [coeff_pow_shiftSeries_of_lt a (by omega), zero_mul]
      rw [hzero, mul_zero, smul_zero]
    rw [TauCeti.taylorSeries_congr hev,
      TauCeti.taylorSeries_add (Finset.analyticAt_sum _ fun r _ ↦ hterm_an r) hrem_an,
      TauCeti.taylorSeries_sum _ (fun r _ ↦ hterm_an r), map_add, hrem_coeff, add_zero, map_sum,
      rpowCoeff_eq_sum_coeff_pow θ a (Nat.pos_of_ne_zero hM),
      show Finset.range (M + 1) = insert 0 (Finset.Icc 1 M) by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega,
      Finset.sum_insert (by simp),
      show coeff M (TauCeti.taylorSeries (fun x ↦ ((f x₀) ^ θ * Ring.choose θ 0) * (h x) ^ 0) x₀) =
        0 by simp only [pow_zero, mul_one, TauCeti.taylorSeries_const, coeff_C, hM, ↓reduceIte],
      zero_add]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [show (fun x ↦ ((f x₀) ^ θ * Ring.choose θ r) * (h x) ^ r) =
        ((f x₀) ^ θ * Ring.choose θ r) • (h ^ r) from funext fun x ↦ by simp [smul_eq_mul],
      TauCeti.taylorSeries_smul, TauCeti.taylorSeries_pow hh r, hts_h, mul_pow, ← map_pow,
      coeff_smul, coeff_C_mul, smul_eq_mul, ha0, Real.rpow_sub hf0, Real.rpow_natCast,
      div_eq_mul_inv, inv_pow]
    ring

end PartitionFaaDiBruno

/-! ### 4. Weighted Cubic-Decay Composition Bounds -/

section WeightedCompositionBounds

private lemma abs_coeff_pow_rescaled_le {a : ℕ → ℝ} {L c : ℝ} {M r : ℕ}
    (hL : 0 ≤ L) (hc : 0 < c) (hM : 1 ≤ M) (hr : 1 ≤ r)
    (ha : ∀ m, 1 ≤ m → m ≤ M → |a m| / c ^ m ≤ (L / c) / (m : ℝ) ^ 3) :
    |coeff M ((shiftSeries a) ^ r)| ≤ 32 ^ (r - 1) * L ^ r * (c ^ M / c ^ r) / (M : ℝ) ^ 3 := by
  let b : ℕ → ℝ := fun m ↦ a m / c ^ m
  have hb : ∀ m, 1 ≤ m → m ≤ M → |b m| ≤ (L / c) / (m : ℝ) ^ 3 := fun m hm1 hmM ↦ by
    simpa [b, abs_div, abs_pow, abs_of_pos hc] using ha m hm1 hmM
  have hrescale : shiftSeries b = PowerSeries.rescale c⁻¹ (shiftSeries a) := by
    ext m; rw [coeff_rescale]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · simp [b, hm0, div_eq_inv_mul, inv_pow]
  rw [show coeff M ((shiftSeries a) ^ r) = c ^ M * coeff M ((shiftSeries b) ^ r) by
    rw [hrescale, ← map_pow, coeff_rescale, ← mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hc.ne', one_pow, one_mul], abs_mul, abs_pow, abs_of_pos hc]
  calc c ^ M * |coeff M ((shiftSeries b) ^ r)|
      ≤ c ^ M * (32 ^ (r - 1) * (L / c) ^ r / (M : ℝ) ^ 3) := by
        gcongr; exact abs_coeff_pow_le_of_cubic_bound (by positivity) hb hr hM le_rfl
    _ = 32 ^ (r - 1) * L ^ r * (c ^ M / c ^ r) / (M : ℝ) ^ 3 := by rw [div_pow]; ring

private lemma sum_pow_Icc_two_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (M : ℕ) :
    ∑ r ∈ Finset.Icc 2 M, x ^ r ≤ 2 * x ^ 2 := by
  by_cases hM : M < 2
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hM
    have hshift : ∑ r ∈ Finset.Icc 2 M, (1 / 2 : ℝ) ^ (r - 2) =
        ∑ k ∈ Finset.range (M - 1), (1 / 2 : ℝ) ^ k :=
      Finset.sum_bij (fun r _ ↦ r - 2)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr; rw [Finset.mem_range]; omega)
        (fun r₁ hr₁ r₂ hr₂ h ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
        (fun k hk ↦ ⟨k + 2, by rw [Finset.mem_range] at hk; rw [Finset.mem_Icc]; omega, by omega⟩)
        (fun _ _ ↦ rfl)
    have hsum_half : ∑ k ∈ Finset.range (M - 1), (1 / 2 : ℝ) ^ k ≤ 2 := by
      have hgeom : ∑ k ∈ Finset.range (M - 1), (1 / 2 : ℝ) ^ k =
          2 - 2 * (1 / 2 : ℝ) ^ (M - 1) := by rw [geom_sum_eq (by norm_num)]; ring
      linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (M - 1) by positivity]
    calc ∑ r ∈ Finset.Icc 2 M, x ^ r
        ≤ x ^ 2 * ∑ k ∈ Finset.range (M - 1), (1 / 2 : ℝ) ^ k := by
          rw [← hshift, Finset.mul_sum]; refine Finset.sum_le_sum fun r hr ↦ ?_
          rw [Finset.mem_Icc] at hr
          conv_lhs => rw [show r = 2 + (r - 2) by omega, pow_add]
          gcongr
      _ ≤ x ^ 2 * 2 := by gcongr
      _ = 2 * x ^ 2 := by ring

/-- **Weighted cubic-decay composition bound**: given `θ : ℝ`, `a₀ > 0`, `K ≥ 0`, and `A > 0`,
there exist `C₀ ≥ 1` and `D > 0` (independent of `M`, `β`, `C`, and `a`) such that whenever
`M ≥ 2`, `β ∈ (1, 2)`, `C ≥ C₀`, `a 0 = a₀`, `|a 1| ≤ K`, and
`|a m| ≤ A * C ^ (m - β) / m ^ 3` for all `2 ≤ m ≤ M`, one has
`|rpowCoeff θ a M| ≤ D * (C ^ (M - β) / M ^ 3)`. -/
theorem abs_rpowCoeff_le_of_cubic_weight {θ a₀ K A : ℝ}
    (ha₀ : 0 < a₀) (hK : 0 ≤ K) (hA : 0 < A) :
    ∃ C₀ ≥ (1 : ℝ), ∃ D > (0 : ℝ),
      ∀ {M : ℕ}, 2 ≤ M → ∀ {β : ℝ}, β ∈ Set.Ioo (1 : ℝ) 2 → ∀ {C : ℝ}, C₀ ≤ C →
        ∀ a : ℕ → ℝ, a 0 = a₀ → |a 1| ≤ K →
          (∀ m, 2 ≤ m → m ≤ M → |a m| ≤ A * C ^ ((m : ℝ) - β) / (m : ℝ) ^ 3) →
          |rpowCoeff θ a M| ≤ D * (C ^ ((M : ℝ) - β) / (M : ℝ) ^ 3) := by
  let L : ℝ := K + A
  have hL : 0 < L := add_pos_of_nonneg_of_pos hK hA
  let R : ℝ := 32 * L * (1 + |θ|) / a₀
  have hR : 0 < R := by positivity
  refine ⟨max 1 (2 * R), le_max_left _ _, |θ| * a₀ ^ (θ - 1) * A + a₀ ^ θ * R ^ 2 / 16,
    by linarith [show 0 ≤ |θ| * a₀ ^ (θ - 1) * A by positivity,
      show 0 < a₀ ^ θ * R ^ 2 / 16 by positivity], ?_⟩
  intro M hM β hβ c hc a ha0 ha1 ham
  have hc1 : 1 ≤ c := (le_max_left 1 (2 * R)).trans hc
  have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hRc : R / c ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hcpos (by norm_num : (0 : ℝ) < 2)]
    linarith [(le_max_right 1 (2 * R)).trans hc]
  rw [rpowCoeff_eq_sum_coeff_pow θ a (by omega),
    show Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) by
      ext r; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp), ha0]
  have hterm1 : |Ring.choose θ 1 * a₀ ^ (θ - (1 : ℕ)) * coeff M ((shiftSeries a) ^ 1)| ≤
      (|θ| * a₀ ^ (θ - 1) * A) * (c ^ ((M : ℝ) - β) / (M : ℝ) ^ 3) := by
    rw [Ring.choose_one_right, Nat.cast_one, pow_one,
      coeff_shiftSeries_of_ne_zero a (by omega), abs_mul, abs_mul,
      abs_of_pos (Real.rpow_pos_of_pos ha₀ _)]
    calc |θ| * a₀ ^ (θ - 1) * |a M|
        ≤ |θ| * a₀ ^ (θ - 1) * (A * c ^ ((M : ℝ) - β) / (M : ℝ) ^ 3) := by
          gcongr; exact ham M hM le_rfl
      _ = (|θ| * a₀ ^ (θ - 1) * A) * (c ^ ((M : ℝ) - β) / (M : ℝ) ^ 3) := by ring
  have ha_scaled : ∀ m, 1 ≤ m → m ≤ M → |a m| / c ^ m ≤ (L / c) / (m : ℝ) ^ 3 := fun m hm1 hmM ↦ by
    rcases eq_or_ne m 1 with rfl | hm2
    · simp only [pow_one, Nat.cast_one, one_pow, div_one]
      exact div_le_div_of_nonneg_right (ha1.trans (le_add_of_nonneg_right hA.le)) hcpos.le
    · have hc_beta : c ^ ((m : ℝ) - β) / c ^ m ≤ c⁻¹ := by
        rw [← Real.rpow_natCast c m, ← Real.rpow_sub hcpos,
          show ((m : ℝ) - β) - (m : ℝ) = -β by ring, ← Real.rpow_neg_one c]
        exact Real.rpow_le_rpow_of_exponent_le hc1 (by linarith [hβ.1])
      calc |a m| / c ^ m
          ≤ (A * c ^ ((m : ℝ) - β) / (m : ℝ) ^ 3) / c ^ m :=
            div_le_div_of_nonneg_right (ham m (by omega) hmM) (by positivity)
        _ = A * (c ^ ((m : ℝ) - β) / c ^ m) / (m : ℝ) ^ 3 := by ring
        _ ≤ L * c⁻¹ / (m : ℝ) ^ 3 := by gcongr; exact le_add_of_nonneg_left hK
        _ = (L / c) / (m : ℝ) ^ 3 := by ring
  have hterm_r : ∀ r ∈ Finset.Icc 2 M,
      |Ring.choose θ r * a₀ ^ (θ - (r : ℝ)) * coeff M ((shiftSeries a) ^ r)| ≤
        (a₀ ^ θ / 32) * (c ^ M / (M : ℝ) ^ 3) * (R / c) ^ r := fun r hr ↦ by
    rw [Finset.mem_Icc] at hr
    rw [abs_mul, abs_mul, abs_of_pos (Real.rpow_pos_of_pos ha₀ _)]
    have hcp := abs_coeff_pow_rescaled_le (r := r) hL.le hcpos (by omega) (by omega) ha_scaled
    have h32 : (32 : ℝ) ^ (r - 1) = (32 : ℝ) ^ r / 32 := by
      have : (32 : ℝ) ^ (r - 1) * 32 = 32 ^ r := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
      linarith
    calc |Ring.choose θ r| * a₀ ^ (θ - (r : ℝ)) * |coeff M ((shiftSeries a) ^ r)|
        ≤ (1 + |θ|) ^ r * a₀ ^ (θ - (r : ℝ)) *
            (32 ^ (r - 1) * L ^ r * (c ^ M / c ^ r) / (M : ℝ) ^ 3) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (abs_ring_choose_le θ r)
            (Real.rpow_pos_of_pos ha₀ _).le) hcp (abs_nonneg _) (by positivity)
      _ = (a₀ ^ θ / 32) * (c ^ M / (M : ℝ) ^ 3) * (R / c) ^ r := by
          rw [Real.rpow_sub ha₀, Real.rpow_natCast, h32]; simp only [R]
          rw [div_pow, div_pow, mul_pow, mul_pow]; field_simp [ha₀.ne', hcpos.ne']
  have htail : |∑ r ∈ Finset.Icc 2 M,
      Ring.choose θ r * a₀ ^ (θ - (r : ℝ)) * coeff M ((shiftSeries a) ^ r)| ≤
      (a₀ ^ θ * R ^ 2 / 16) * (c ^ ((M : ℝ) - β) / (M : ℝ) ^ 3) := by
    have hcM : c ^ M / c ^ 2 ≤ c ^ ((M : ℝ) - β) := by
      rw [← Real.rpow_natCast c M, ← Real.rpow_natCast c 2, ← Real.rpow_sub hcpos]
      exact Real.rpow_le_rpow_of_exponent_le hc1 (by push_cast; linarith [hβ.2])
    calc |∑ r ∈ Finset.Icc 2 M,
            Ring.choose θ r * a₀ ^ (θ - (r : ℝ)) * coeff M ((shiftSeries a) ^ r)|
        ≤ (a₀ ^ θ / 32) * (c ^ M / (M : ℝ) ^ 3) * ∑ r ∈ Finset.Icc 2 M, (R / c) ^ r := by
          rw [Finset.mul_sum]
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_r)
      _ ≤ (a₀ ^ θ / 32) * (c ^ M / (M : ℝ) ^ 3) * (2 * (R / c) ^ 2) := by
          gcongr; exact sum_pow_Icc_two_le (by positivity) hRc M
      _ = (a₀ ^ θ * R ^ 2 / 16) * ((c ^ M / c ^ 2) / (M : ℝ) ^ 3) := by rw [div_pow]; ring
      _ ≤ (a₀ ^ θ * R ^ 2 / 16) * (c ^ ((M : ℝ) - β) / (M : ℝ) ^ 3) := by gcongr
  exact (abs_add_le _ _).trans ((add_le_add hterm1 htail).trans_eq (by ring))

/-- Combined cubic-plus-quadratic corollary of `abs_rpowCoeff_le_of_cubic_weight`: under the same
hypotheses, `|rpowCoeff θ a M| ≤ D * (C ^ (M - β) / M ^ 3 + C ^ (M - 2) / M ^ 2)`. -/
theorem abs_rpowCoeff_le_cubic_plus_quad {θ a₀ K A : ℝ}
    (ha₀ : 0 < a₀) (hK : 0 ≤ K) (hA : 0 < A) :
    ∃ C₀ ≥ (1 : ℝ), ∃ D > (0 : ℝ),
      ∀ {M : ℕ}, 2 ≤ M → ∀ {β : ℝ}, β ∈ Set.Ioo (1 : ℝ) 2 → ∀ {C : ℝ}, C₀ ≤ C →
        ∀ a : ℕ → ℝ, a 0 = a₀ → |a 1| ≤ K →
          (∀ m, 2 ≤ m → m ≤ M → |a m| ≤ A * C ^ ((m : ℝ) - β) / (m : ℝ) ^ 3) →
          |rpowCoeff θ a M| ≤
            D * (C ^ ((M : ℝ) - β) / (M : ℝ) ^ 3 + C ^ ((M : ℝ) - 2) / (M : ℝ) ^ 2) := by
  obtain ⟨C₀, hC₀, D, hD, hbound⟩ := abs_rpowCoeff_le_of_cubic_weight (θ := θ) ha₀ hK hA
  refine ⟨C₀, hC₀, D, hD, fun {M} hM {β} hβ {c} hc a ha0 ha1 ham ↦
    (hbound hM hβ hc a ha0 ha1 ham).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by have := lt_of_lt_of_le zero_lt_one (hC₀.trans hc); positivity))
      hD.le)⟩

end WeightedCompositionBounds

/-! ### 5. Concrete Witnesses and Exponent Sharpness -/
section Witnesses

/-- Concrete positive witness: the degree-`2` coefficient of `(1 + x) ^ (1 / 2)` is `-1 / 8`. -/
theorem rpowCoeff_half_one_add_X_two :
    rpowCoeff (1 / 2 : ℝ) (fun m ↦ if m ≤ 1 then 1 else 0) 2 = -(1 / 8) := by
  rw [rpowCoeff_two]; norm_num

/-- Concrete exact-vanishing witness: the degree-`3` coefficient of `(1 + x) ^ 2` vanishes. -/
theorem rpowCoeff_two_one_add_X_three :
    rpowCoeff (2 : ℝ) (fun m ↦ if m ≤ 1 then 1 else 0) 3 = 0 := by
  let a : ℕ → ℝ := fun m ↦ if m ≤ 1 then 1 else 0
  have hshift : shiftSeries a = (X : PowerSeries ℝ) := by
    ext m; rw [coeff_X]; rcases m with _ | _ | m <;> simp [a]
  rw [rpowCoeff_eq_sum_coeff_pow (2 : ℝ) a (by decide), hshift]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [coeff_X_pow]
  split_ifs with h3
  · subst h3
    have hch : Ring.choose (2 : ℝ) 3 = 0 :=
      (mul_eq_zero.mp ((fallingProd_eq_factorial_mul_choose (2 : ℝ) 3).symm.trans
        (by simp [fallingProd, Finset.prod_range_succ]))).resolve_left (by positivity)
    simp [hch]
  · simp

private lemma harmonic_two_pow_ge (k : ℕ) :
    1 + (k : ℝ) / 2 ≤ ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ k), (1 : ℝ) / (i : ℝ) := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    have hsplit : Finset.Icc (1 : ℕ) (2 ^ (k + 1)) =
        Finset.Icc (1 : ℕ) (2 ^ k) ∪ Finset.Ioc (2 ^ k) (2 ^ (k + 1)) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have h2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by omega) (Nat.le_succ k)
      omega
    rw [hsplit, Finset.sum_union (Finset.disjoint_left.mpr fun i h1 h2 ↦ by
      rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega)]
    have htail : (1 : ℝ) / 2 ≤
        ∑ i ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (i : ℝ) := by
      calc (1 : ℝ) / 2
          = ∑ _i ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), (1 / ((2 ^ (k + 1) : ℕ) : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul,
              show (Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1))).card = 2 ^ k by
                rw [Nat.card_Ioc, pow_succ]; omega]
            push_cast [pow_succ]; field_simp
        _ ≤ ∑ i ∈ Finset.Ioc (2 ^ k : ℕ) (2 ^ (k + 1)), (1 : ℝ) / (i : ℝ) :=
            Finset.sum_le_sum fun i hi ↦ by
              rw [Finset.mem_Ioc] at hi
              exact one_div_le_one_div_of_le (by exact_mod_cast lt_of_le_of_lt (Nat.zero_le _) hi.1)
                (by exact_mod_cast hi.2)
    push_cast; linarith

/-- Sharpness of `p, q ≥ 2` in `sum_inv_pow_mul_inv_pow_le`: at `p = q = 1`, the convolution
sum `∑_{i=1}^{M-1} 1 / (i * (M - i))` cannot be bounded by `C / M` uniformly in `M ≥ 2`. -/
theorem not_exists_inv_mul_inv_le_div :
    ¬ ∃ C : ℝ, ∀ M : ℕ, 2 ≤ M →
      ∑ i ∈ Finset.Ico 1 M, (1 : ℝ) / ((i : ℝ) * ((M - i : ℕ) : ℝ)) ≤ C / (M : ℝ) := by
  rintro ⟨c, hc⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * max c 0)
  let M : ℕ := 2 ^ k + 1
  have hM2 : 2 ≤ M := by have : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega); omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  have h1 : (1 + (k : ℝ) / 2) / (M : ℝ) ≤ c / (M : ℝ) :=
    calc (1 + (k : ℝ) / 2) / (M : ℝ) = (1 / (M : ℝ)) * (1 + (k : ℝ) / 2) := by ring
      _ ≤ (1 / (M : ℝ)) * ∑ i ∈ Finset.Icc (1 : ℕ) (2 ^ k), (1 : ℝ) / (i : ℝ) := by
          gcongr; exact harmonic_two_pow_ge k
      _ ≤ ∑ i ∈ Finset.Ico 1 M, (1 : ℝ) / ((i : ℝ) * ((M - i : ℕ) : ℝ)) := by
          rw [show Finset.Ico 1 M = Finset.Icc (1 : ℕ) (2 ^ k) by
            ext i; simp only [Finset.mem_Ico, Finset.mem_Icc, M]; omega, Finset.mul_sum]
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rw [Finset.mem_Icc] at hi
          have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (by omega : 0 < i)
          have hmipos : (0 : ℝ) < ((M - i : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < M - i)
          calc (1 / (M : ℝ)) * (1 / (i : ℝ)) = 1 / ((i : ℝ) * (M : ℝ)) := by ring
            _ ≤ 1 / ((i : ℝ) * ((M - i : ℕ) : ℝ)) :=
                one_div_le_one_div_of_le (mul_pos hipos hmipos)
                  (mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.sub_le M i) hipos.le)
      _ ≤ c / (M : ℝ) := hc M hM2
  linarith [(div_le_div_iff_of_pos_right hMpos).mp h1, le_max_left c 0]

/-- Sharpness counterexample for inverse-power convolution at `p = q = 1`: no constant `C : ℝ`
satisfies `∑_{i=1}^{M-1} 1 / (i * (M - i)) ≤ C / M^2` for all `M ≥ 2`. -/
theorem not_exists_inv_mul_inv_le_div_sq :
    ¬ ∃ C : ℝ, ∀ M : ℕ, 2 ≤ M →
      ∑ i ∈ Finset.Ico 1 M, (1 : ℝ) / ((i : ℝ) * ((M - i : ℕ) : ℝ)) ≤ C / (M : ℝ) ^ 2 := by
  rintro ⟨c, hc⟩
  refine not_exists_inv_mul_inv_le_div ⟨max c 0, fun M hM ↦ ?_⟩
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
  calc ∑ i ∈ Finset.Ico 1 M, (1 : ℝ) / ((i : ℝ) * ((M - i : ℕ) : ℝ))
      ≤ c / (M : ℝ) ^ 2 := hc M hM
    _ ≤ max c 0 / (M : ℝ) ^ 2 := div_le_div_of_nonneg_right (le_max_left c 0) (by positivity)
    _ ≤ max c 0 / (M : ℝ) :=
        div_le_div_of_nonneg_left (le_max_right c 0) (by positivity) (by nlinarith)

end Witnesses

end PowerSeries
