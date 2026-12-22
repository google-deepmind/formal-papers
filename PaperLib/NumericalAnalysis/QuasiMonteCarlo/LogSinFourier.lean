module

public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Finset.Interval

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Log-Sine Fourier Expansions and Finite Product Perturbation Bounds

This module develops fractional-part and Jordan sine lower bounds for the canonical nearest-integer
distance `Real.distInt`, the uniform truncated Fourier expansion of `\log (\sin^{-2}(\pi x))` on
`(0, 1)` with modified harmonic weight `QMC.logSinHarmonicCoeff`, and a general finite product
perturbation bound.

## Main declarations

- `QMC.distInt_eq_min_fract`, `QMC.two_mul_distInt_le_abs_sin_pi`,
  `QMC.one_le_mul_distInt_div_of_not_dvd`, `QMC.two_div_sq_le_sin_pi_div_sq_of_not_dvd`,
  `QMC.one_div_sq_le_sin_pi_div_sq_of_not_dvd`, `QMC.abs_log_inv_sin_pi_div_sq_le_two_mul_log`.
- `QMC.logSinHarmonicCoeff`, `QMC.abs_sum_Icc_cos_two_pi_le`,
  `QMC.abs_two_mul_sum_Icc_cos_div_le`, `QMC.abs_log_inv_sin_sq_sub_sum_cos_le`,
  `QMC.exists_log_inv_sin_sq_eq_sum_cos`, `QMC.sum_Icc_erase_zero_cexp_div_abs`,
  `QMC.sum_Icc_cexp_div_logSinHarmonicCoeff`, `QMC.exists_log_inv_sin_sq_eq_sum_cexp_erase_zero`,
  `QMC.exists_log_inv_sin_sq_eq_sum_cexp_logSinHarmonicCoeff`.
- `QMC.abs_prod_sub_prod_le`, `QMC.exists_prod_eq_prod_add_perturbation`.

## References

* Peter Kritzer, Onyekachi Osisiogu, *On a reduced digit-by-digit component-by-component
  construction of lattice point sets*, arXiv:2211.12237 (2022) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open scoped BigOperators

namespace QMC

/-! ### 1. Nearest-Integer Distance Bridges and Jordan's Inequality -/

/-- Fractional-part representation `Real.distInt x = min (Int.fract x) (1 - Int.fract x)` of the
nearest-integer distance. -/
lemma distInt_eq_min_fract (x : ℝ) : Real.distInt x = min (Int.fract x) (1 - Int.fract x) :=
  (Real.distInt_def x).trans (abs_sub_round_eq_min x)

/-- On `[0, 1)`, `Real.distInt x = min x (1 - x)`. -/
lemma distInt_of_mem_Ico {x : ℝ} (hx : x ∈ Set.Ico 0 1) :
    Real.distInt x = min x (1 - x) := by
  rw [distInt_eq_min_fract, Int.fract_eq_self.mpr hx]

/-- On `[0, 1 / 2]`, `Real.distInt x = x`. -/
lemma distInt_of_mem_Icc_half {x : ℝ} (hx : x ∈ Set.Icc 0 (1 / 2)) :
    Real.distInt x = x := by
  rw [distInt_of_mem_Ico ⟨hx.1, by linarith [hx.2]⟩, min_eq_left (by linarith [hx.2])]

/-- For `x ∈ (0, 1)`, the distance to the nearest integer is strictly positive. -/
lemma distInt_pos_of_mem_Ioo {x : ℝ} (hx : x ∈ Set.Ioo 0 1) : 0 < Real.distInt x := by
  rw [distInt_of_mem_Ico ⟨hx.1.le, hx.2⟩, lt_min_iff]
  exact ⟨hx.1, sub_pos.mpr hx.2⟩

/-- Jordan's inequality in periodic nearest-integer form:
`2 * Real.distInt x ≤ |Real.sin (Real.pi * x)|` for every `x : ℝ`. -/
theorem two_mul_distInt_le_abs_sin_pi (x : ℝ) :
    2 * Real.distInt x ≤ |Real.sin (Real.pi * x)| := by
  set y := Int.fract x
  have hxy : x = y + (⌊x⌋ : ℝ) := (Int.fract_add_floor x).symm
  have hsin : |Real.sin (Real.pi * x)| = |Real.sin (Real.pi * y)| := by
    rw [hxy, mul_add, mul_comm Real.pi (⌊x⌋ : ℝ), Real.sin_add_int_mul_pi, abs_mul]; simp
  rw [hsin, distInt_eq_min_fract]
  have hy0 : 0 ≤ y := Int.fract_nonneg x
  have hy1 : y < 1 := Int.fract_lt_one x
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases le_or_gt y (1 / 2) with hy | hy
  · rw [min_eq_left (by linarith)]
    have hmul := Real.mul_le_sin (x := Real.pi * y) (by positivity) (by nlinarith)
    have hsimp : 2 / Real.pi * (Real.pi * y) = 2 * y := by field_simp [hpi.ne']
    exact (hsimp ▸ hmul).trans (le_abs_self _)
  · rw [min_eq_right (by linarith)]
    have hmul := Real.mul_le_sin (x := Real.pi * (1 - y)) (by nlinarith) (by nlinarith)
    have hsimp : 2 / Real.pi * (Real.pi * (1 - y)) = 2 * (1 - y) := by field_simp [hpi.ne']
    have hsymm : Real.sin (Real.pi * (1 - y)) = Real.sin (Real.pi * y) := by
      rw [mul_sub, mul_one, Real.sin_pi_sub]
    rw [hsimp, hsymm] at hmul
    exact hmul.trans (le_abs_self _)

/-- On `[0, 1]`, `2 * Real.distInt x ≤ Real.sin (Real.pi * x)`. -/
lemma two_mul_distInt_le_sin_pi_of_mem_Icc {x : ℝ} (hx : x ∈ Set.Icc 0 1) :
    2 * Real.distInt x ≤ Real.sin (Real.pi * x) := by
  have hnn : 0 ≤ Real.sin (Real.pi * x) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1)
      (by nlinarith [Real.pi_pos, hx.2])
  simpa [abs_of_nonneg hnn] using two_mul_distInt_le_abs_sin_pi x

/-- Exact formula for `(M : ℝ) * Real.distInt ((k : ℝ) / (M : ℝ))` in terms of `k % (M : ℤ)`. -/
lemma mul_distInt_div_eq_min_emod {M : ℕ} (hM : 0 < M) (k : ℤ) :
    (M : ℝ) * Real.distInt ((k : ℝ) / (M : ℝ)) =
      min (((k % (M : ℤ) : ℤ) : ℝ)) ((M : ℝ) - ((k % (M : ℤ) : ℤ) : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_int : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  set r : ℤ := k % (M : ℤ)
  have hk_decomp : (k : ℝ) / (M : ℝ) = (r : ℝ) / (M : ℝ) + ((k / (M : ℤ) : ℤ) : ℝ) := by
    have hk_cast : (k : ℝ) = (r : ℝ) + (M : ℝ) * ((k / (M : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast (Int.emod_add_mul_ediv k (M : ℤ)).symm
    rw [hk_cast, add_div, mul_div_cancel_left₀ _ hM_pos.ne']
  have hr0 : 0 ≤ (r : ℝ) := by exact_mod_cast Int.emod_nonneg k hM_int.ne'
  have hrM : (r : ℝ) < (M : ℝ) := by exact_mod_cast Int.emod_lt_of_pos k hM_int
  rw [hk_decomp, Real.distInt_add_intCast,
    distInt_of_mem_Ico ⟨div_nonneg hr0 hM_pos.le, (div_lt_one hM_pos).mpr hrM⟩,
    mul_min_of_nonneg _ _ hM_pos.le, mul_div_cancel₀ _ hM_pos.ne', mul_sub, mul_one,
    mul_div_cancel₀ _ hM_pos.ne']

/-- If `0 < M` and `(M : ℤ)` does not divide `k`, then
`1 ≤ (M : ℝ) * Real.distInt ((k : ℝ) / (M : ℝ))`. -/
theorem one_le_mul_distInt_div_of_not_dvd {M : ℕ} (hM : 0 < M) {k : ℤ}
    (hk : ¬ ((M : ℤ) ∣ k)) :
    1 ≤ (M : ℝ) * Real.distInt ((k : ℝ) / (M : ℝ)) := by
  rw [mul_distInt_div_eq_min_emod hM k, le_min_iff]
  have hM_int : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  have hr_ne : k % (M : ℤ) ≠ 0 := fun h ↦ hk (Int.dvd_of_emod_eq_zero h)
  have hr_nonneg : 0 ≤ k % (M : ℤ) := Int.emod_nonneg k hM_int.ne'
  have hr_lt : k % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k hM_int
  exact ⟨by exact_mod_cast (show 1 ≤ k % (M : ℤ) by omega),
    by exact_mod_cast (show 1 ≤ (M : ℤ) - k % (M : ℤ) by omega)⟩

/-- Sharp Jordan rational sine-squared lower bound: if `0 < M` and `¬ ((M : ℤ) ∣ k)`, then
`(2 / (M : ℝ)) ^ 2 ≤ (Real.sin (Real.pi * (k : ℝ) / (M : ℝ))) ^ 2`. -/
theorem two_div_sq_le_sin_pi_div_sq_of_not_dvd {M : ℕ} (hM : 0 < M) {k : ℤ}
    (hk : ¬ ((M : ℤ) ∣ k)) :
    (2 / (M : ℝ)) ^ 2 ≤ (Real.sin (Real.pi * (k : ℝ) / (M : ℝ))) ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hdist : 1 / (M : ℝ) ≤ Real.distInt ((k : ℝ) / (M : ℝ)) := by
    rw [div_le_iff₀ hM_pos, mul_comm]; exact one_le_mul_distInt_div_of_not_dvd hM hk
  have hsin : 2 / (M : ℝ) ≤ |Real.sin (Real.pi * (k : ℝ) / (M : ℝ))| := by
    calc 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) := by ring
      _ ≤ 2 * Real.distInt ((k : ℝ) / (M : ℝ)) := by gcongr
      _ ≤ |Real.sin (Real.pi * ((k : ℝ) / (M : ℝ)))| := two_mul_distInt_le_abs_sin_pi _
      _ = |Real.sin (Real.pi * (k : ℝ) / (M : ℝ))| := by rw [mul_div_assoc]
  rw [← sq_abs (Real.sin _)]
  exact pow_le_pow_left₀ (by positivity) hsin 2

/-- Rational sine-squared lower bound: if `0 < M` and `¬ ((M : ℤ) ∣ k)`, then
`(1 / (M : ℝ)) ^ 2 ≤ (Real.sin (Real.pi * (k : ℝ) / (M : ℝ))) ^ 2`. -/
theorem one_div_sq_le_sin_pi_div_sq_of_not_dvd {M : ℕ} (hM : 0 < M) {k : ℤ}
    (hk : ¬ ((M : ℤ) ∣ k)) :
    (1 / (M : ℝ)) ^ 2 ≤ (Real.sin (Real.pi * (k : ℝ) / (M : ℝ))) ^ 2 := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  exact (pow_le_pow_left₀ (by positivity) (by gcongr; norm_num) 2).trans
    (two_div_sq_le_sin_pi_div_sq_of_not_dvd hM hk)

/-- Uniform upper bound `|log (sin(π k / M) ^ 2)⁻¹| ≤ 2 * log M` when `0 < M` and
`¬ ((M : ℤ) ∣ k)`. -/
theorem abs_log_inv_sin_pi_div_sq_le_two_mul_log {M : ℕ} (hM : 0 < M) {k : ℤ}
    (hk : ¬ ((M : ℤ) ∣ k)) :
    |Real.log ((Real.sin (Real.pi * (k : ℝ) / (M : ℝ))) ^ 2)⁻¹| ≤ 2 * Real.log (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hlb := one_div_sq_le_sin_pi_div_sq_of_not_dvd hM hk
  have hsq_pos : 0 < (Real.sin (Real.pi * (k : ℝ) / (M : ℝ))) ^ 2 :=
    lt_of_lt_of_le (by positivity) hlb
  have hinv_ge : 1 ≤ ((Real.sin (Real.pi * (k : ℝ) / (M : ℝ))) ^ 2)⁻¹ :=
    (one_le_inv₀ hsq_pos).mpr (Real.sin_sq_le_one _)
  have hinv_le : ((Real.sin (Real.pi * (k : ℝ) / (M : ℝ))) ^ 2)⁻¹ ≤ (M : ℝ) ^ 2 := by
    have h1 : ((1 / (M : ℝ)) ^ 2)⁻¹ = (M : ℝ) ^ 2 := by field_simp [hM_pos.ne']
    exact h1 ▸ inv_anti₀ (by positivity) hlb
  rw [abs_of_nonneg (Real.log_nonneg hinv_ge)]
  calc Real.log ((Real.sin (Real.pi * (k : ℝ) / (M : ℝ))) ^ 2)⁻¹
      ≤ Real.log ((M : ℝ) ^ 2) := Real.log_le_log (inv_pos.mpr hsq_pos) hinv_le
    _ = 2 * Real.log (M : ℝ) := by rw [Real.log_pow]; ring

/-! ### 2. Log-Sine Truncated Fourier Expansion -/

/-- Modified harmonic weight `b(ℓ)` equal to `1 / log 4` at `ℓ = 0` and `|ℓ|` for `ℓ ≠ 0`. -/
noncomputable def logSinHarmonicCoeff (ℓ : ℤ) : ℝ :=
  if ℓ = 0 then 1 / Real.log 4 else |(ℓ : ℝ)|

lemma logSinHarmonicCoeff_def (ℓ : ℤ) :
    logSinHarmonicCoeff ℓ = if ℓ = 0 then 1 / Real.log 4 else |(ℓ : ℝ)| := rfl

@[simp, grind =]
lemma logSinHarmonicCoeff_zero : logSinHarmonicCoeff 0 = 1 / Real.log 4 := by
  simp [logSinHarmonicCoeff]

lemma logSinHarmonicCoeff_of_ne_zero {ℓ : ℤ} (hℓ : ℓ ≠ 0) :
    logSinHarmonicCoeff ℓ = |(ℓ : ℝ)| := by
  simp [logSinHarmonicCoeff, hℓ]

@[simp, grind =]
lemma logSinHarmonicCoeff_neg (ℓ : ℤ) :
    logSinHarmonicCoeff (-ℓ) = logSinHarmonicCoeff ℓ := by
  simp [logSinHarmonicCoeff]

/-- The modified harmonic weight `logSinHarmonicCoeff ℓ` is strictly positive for every `ℓ : ℤ`. -/
lemma logSinHarmonicCoeff_pos (ℓ : ℤ) : 0 < logSinHarmonicCoeff ℓ := by
  rw [logSinHarmonicCoeff_def]
  split_ifs with h
  · have hlog4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
    positivity
  · exact abs_pos.mpr (Int.cast_ne_zero.mpr h)

private lemma two_mul_sin_mul_cos_eq_sin_sub (A B : ℝ) :
    2 * Real.sin B * Real.cos A = Real.sin (A + B) - Real.sin (A - B) := by
  rw [Real.sin_add, Real.sin_sub]; ring

private lemma two_mul_sin_mul_sum_Icc_cos_eq (x : ℝ) {N M : ℕ} (hNM : N ≤ M) :
    (2 * Real.sin (Real.pi * x)) *
        (∑ m ∈ Finset.Icc N M, Real.cos (2 * Real.pi * (m : ℝ) * x)) =
      Real.sin ((2 * (M : ℝ) + 1) * Real.pi * x) -
        Real.sin ((2 * (N : ℝ) - 1) * Real.pi * x) := by
  induction M, hNM using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, two_mul_sin_mul_cos_eq_sin_sub]
    congr 1 <;> (congr 1; ring)
  | succ k hNk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hNk), mul_add, ih,
      two_mul_sin_mul_cos_eq_sin_sub]
    have harg1 : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x + Real.pi * x =
        (2 * ((k + 1 : ℕ) : ℝ) + 1) * Real.pi * x := by push_cast; ring
    have harg2 : 2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x - Real.pi * x =
        (2 * (k : ℝ) + 1) * Real.pi * x := by push_cast; ring
    rw [harg1, harg2]; ring

/-- Dirichlet-type cosine tail bound on `(0, 1)`:
`|∑ m ∈ Finset.Icc N M, cos(2π m x)| ≤ 1 / sin(π x)`. -/
theorem abs_sum_Icc_cos_two_pi_le {x : ℝ} (hx : x ∈ Set.Ioo 0 1) (N M : ℕ) :
    |∑ m ∈ Finset.Icc N M, Real.cos (2 * Real.pi * (m : ℝ) * x)| ≤
      1 / Real.sin (Real.pi * x) := by
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  rcases lt_or_ge M N with hlt | hNM
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, abs_zero]; positivity
  · have habs : |(2 * Real.sin (Real.pi * x)) *
        (∑ m ∈ Finset.Icc N M, Real.cos (2 * Real.pi * (m : ℝ) * x))| ≤ 2 := by
      rw [two_mul_sin_mul_sum_Icc_cos_eq x hNM]
      exact (abs_sub _ _).trans
        (by linarith [Real.abs_sin_le_one ((2 * (M : ℝ) + 1) * Real.pi * x),
          Real.abs_sin_le_one ((2 * (N : ℝ) - 1) * Real.pi * x)])
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.sin (Real.pi * x))] at habs
    rw [le_div_iff₀ hsin_pos]; linarith

private lemma sum_Icc_div_by_parts (f : ℕ → ℝ) {N M : ℕ} (hNM : N ≤ M) :
    ∑ ℓ ∈ Finset.Icc N M, f ℓ / (ℓ : ℝ) =
      (∑ ℓ ∈ Finset.Ico N M,
        (∑ m ∈ Finset.Icc N ℓ, f m) * (1 / (ℓ : ℝ) - 1 / ((ℓ + 1 : ℕ) : ℝ))) +
        (∑ m ∈ Finset.Icc N M, f m) / (M : ℝ) := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ k hNk ih =>
    rw [Finset.sum_Icc_succ_top (Nat.le_succ_of_le hNk), ih, Finset.sum_Ico_succ_top hNk,
      Finset.sum_Icc_succ_top (Nat.le_succ_of_le hNk)]
    ring

private lemma sum_Ico_one_div_sub_telescoping {N M : ℕ} (hNM : N ≤ M) :
    (∑ ℓ ∈ Finset.Ico N M, (1 / (ℓ : ℝ) - 1 / ((ℓ + 1 : ℕ) : ℝ))) + 1 / (M : ℝ) =
      1 / (N : ℝ) := by
  induction M, hNM using Nat.le_induction with
  | base => simp
  | succ k hNk ih => rw [Finset.sum_Ico_succ_top hNk]; linarith

/-- Uniform Abel-summation harmonic cosine tail bound on `(0, 1)`: for `1 ≤ N`,
`|2 * ∑ ℓ ∈ Finset.Icc N M, cos(2π ℓ x) / ℓ| ≤ 1 / (N * Real.distInt x)`. -/
theorem abs_two_mul_sum_Icc_cos_div_le {N : ℕ} (hN : 1 ≤ N) (M : ℕ) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 1) :
    |2 * ∑ ℓ ∈ Finset.Icc N M, Real.cos (2 * Real.pi * (ℓ : ℝ) * x) / (ℓ : ℝ)| ≤
      1 / ((N : ℝ) * Real.distInt x) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdist_pos : 0 < Real.distInt x := distInt_pos_of_mem_Ioo hx
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  rcases lt_or_ge M N with hlt | hNM
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, mul_zero, abs_zero]; positivity
  · set f : ℕ → ℝ := fun ℓ ↦ Real.cos (2 * Real.pi * (ℓ : ℝ) * x)
    set B : ℝ := 1 / Real.sin (Real.pi * x)
    have htail : |∑ ℓ ∈ Finset.Icc N M, f ℓ / (ℓ : ℝ)| ≤ B / (N : ℝ) := by
      rw [sum_Icc_div_by_parts f hNM]
      calc |(∑ ℓ ∈ Finset.Ico N M,
              (∑ m ∈ Finset.Icc N ℓ, f m) * (1 / (ℓ : ℝ) - 1 / ((ℓ + 1 : ℕ) : ℝ))) +
              (∑ m ∈ Finset.Icc N M, f m) / (M : ℝ)|
          ≤ (∑ ℓ ∈ Finset.Ico N M,
              |(∑ m ∈ Finset.Icc N ℓ, f m) * (1 / (ℓ : ℝ) - 1 / ((ℓ + 1 : ℕ) : ℝ))|) +
              |∑ m ∈ Finset.Icc N M, f m| / (M : ℝ) := by
            refine (abs_add_le _ _).trans (add_le_add (Finset.abs_sum_le_sum_abs _ _) ?_)
            rw [abs_div, Nat.abs_cast]
        _ ≤ (∑ ℓ ∈ Finset.Ico N M, B * (1 / (ℓ : ℝ) - 1 / ((ℓ + 1 : ℕ) : ℝ))) +
              B / (M : ℝ) := by
            gcongr with ℓ hℓ
            · rw [Finset.mem_Ico] at hℓ
              have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
              have hdiff_nn : 0 ≤ 1 / (ℓ : ℝ) - 1 / ((ℓ + 1 : ℕ) : ℝ) :=
                sub_nonneg.mpr (one_div_le_one_div_of_le hℓ_pos (by exact_mod_cast Nat.le_succ ℓ))
              rw [abs_mul, abs_of_nonneg hdiff_nn]
              exact mul_le_mul_of_nonneg_right (abs_sum_Icc_cos_two_pi_le hx N ℓ) hdiff_nn
            · exact abs_sum_Icc_cos_two_pi_le hx N M
        _ = B * ((∑ ℓ ∈ Finset.Ico N M,
              (1 / (ℓ : ℝ) - 1 / ((ℓ + 1 : ℕ) : ℝ))) + 1 / (M : ℝ)) := by
            rw [← Finset.mul_sum]; ring
        _ = B / (N : ℝ) := by rw [sum_Ico_one_div_sub_telescoping hNM]; ring
    have hjordan := two_mul_distInt_le_sin_pi_of_mem_Icc ⟨hx.1.le, hx.2.le⟩
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc 2 * |∑ ℓ ∈ Finset.Icc N M, f ℓ / (ℓ : ℝ)|
        ≤ 2 * (B / (N : ℝ)) := by gcongr
      _ = 2 / ((N : ℝ) * Real.sin (Real.pi * x)) := by
          simp only [B]; field_simp [hsin_pos.ne', hN_pos.ne']
      _ ≤ 2 / ((N : ℝ) * (2 * Real.distInt x)) := by gcongr
      _ = 1 / ((N : ℝ) * Real.distInt x) := by field_simp [hN_pos.ne', hdist_pos.ne']

private lemma cexp_two_pi_mul_I_eq (θ : ℝ) :
    Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ)) =
      (Real.cos (2 * Real.pi * θ) : ℂ) + (Real.sin (2 * Real.pi * θ) : ℂ) * Complex.I := by
  have h : 2 * Real.pi * Complex.I * (θ : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma norm_one_sub_cexp_two_pi_eq {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    ‖(1 : ℂ) - Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))‖ =
      2 * Real.sin (Real.pi * x) := by
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  rw [cexp_two_pi_mul_I_eq]
  set c := Real.cos (2 * Real.pi * x)
  set s := Real.sin (2 * Real.pi * x)
  have hsq : ‖(1 : ℂ) - ((c : ℂ) + (s : ℂ) * Complex.I)‖ ^ 2 =
      (2 * Real.sin (Real.pi * x)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have hre : ((1 : ℂ) - ((c : ℂ) + (s : ℂ) * Complex.I)).re = 1 - c := by simp [sub_eq_add_neg]
    have him : ((1 : ℂ) - ((c : ℂ) + (s : ℂ) * Complex.I)).im = -s := by simp
    rw [hre, him]
    have hcs := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
    have h2 := Real.cos_two_mul (Real.pi * x)
    have hs := Real.sin_sq_add_cos_sq (Real.pi * x)
    rw [show 2 * (Real.pi * x) = 2 * Real.pi * x by ring] at h2
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq

private lemma re_cexp_two_pi_mul_I (θ : ℝ) :
    (Complex.exp (2 * Real.pi * Complex.I * (θ : ℂ))).re = Real.cos (2 * Real.pi * θ) := by
  simp only [cexp_two_pi_mul_I_eq, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
    Complex.I_re, Complex.ofReal_im, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]

private lemma re_logTaylor_neg_cexp (M : ℕ) (x : ℝ) :
    (Complex.logTaylor (M + 1) (-Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)))).re =
      -∑ ℓ ∈ Finset.Icc 1 M, Real.cos (2 * Real.pi * (ℓ : ℝ) * x) / (ℓ : ℝ) := by
  induction M with
  | zero => simp [Complex.logTaylor_succ, Complex.logTaylor_zero]
  | succ k ih =>
    rw [Complex.logTaylor_succ, Pi.add_apply, Complex.add_re, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
    have hsign : (-1 : ℂ) ^ (k + 2) * (-w) ^ (k + 1) = -(w ^ (k + 1)) := by
      rw [neg_eq_neg_one_mul w, mul_pow, ← mul_assoc, ← pow_add]
      have hodd : Odd ((k + 2) + (k + 1)) := ⟨k + 1, by ring⟩
      rw [hodd.neg_one_pow, neg_one_mul]
    have hw_pow : w ^ (k + 1) =
        Complex.exp (2 * Real.pi * Complex.I * ((((k + 1 : ℕ) : ℝ) * x : ℝ) : ℂ)) := by
      simp only [w, ← Complex.exp_natCast_mul]; congr 1; push_cast; ring
    have hre_term : ((-1 : ℂ) ^ (k + 2) * (-w) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).re =
        -Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) / ((k + 1 : ℕ) : ℝ) := by
      rw [hsign, div_eq_mul_inv, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.neg_re, hw_pow, re_cexp_two_pi_mul_I, ← mul_assoc (2 * Real.pi)]
      ring
    change _ + ((-1 : ℂ) ^ (k + 2) * (-w) ^ (k + 1) / ((k + 1 : ℕ) : ℂ)).re = _
    rw [hre_term]; ring

private lemma abs_log_inv_sin_sq_sub_full_sum_cos_le (M : ℕ) {x : ℝ} (hx : x ∈ Set.Ioo 0 1) :
    |(Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ - Real.log 4) -
        2 * ∑ ℓ ∈ Finset.Icc 1 M, Real.cos (2 * Real.pi * (ℓ : ℝ) * x) / (ℓ : ℝ)| ≤
      2 * (min (1 / 2) (Real.sin (Real.pi * x) ^ 2))⁻¹ / ((M : ℝ) + 1) := by
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  set δ : ℝ := min (1 / 2) (Real.sin (Real.pi * x) ^ 2)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos hsin_pos)
  set w : ℂ := Complex.exp (2 * Real.pi * Complex.I * (x : ℂ))
  set z : ℂ := -w
  have hw_re : w.re = Real.cos (2 * Real.pi * x) := re_cexp_two_pi_mul_I x
  have hre_seg : ∀ t ∈ Set.Icc (0 : ℝ) 1, δ ≤ (1 + (t : ℂ) * z).re := by
    intro t ht
    have h1 : (1 + (t : ℂ) * z).re = 1 - t * w.re := by simp [z, sub_eq_add_neg]
    have h2 := Real.cos_two_mul (Real.pi * x)
    have hs := Real.sin_sq_add_cos_sq (Real.pi * x)
    rw [show 2 * (Real.pi * x) = 2 * Real.pi * x by ring] at h2
    have hcos2 : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by linarith
    have hre_eq : (1 + (t : ℂ) * z).re = (1 - t) + 2 * t * Real.sin (Real.pi * x) ^ 2 := by
      rw [h1, hw_re, hcos2]; ring
    rw [hre_eq]
    rcases le_or_gt t (1 / 2) with hth | hth
    · have := ht.1; linarith [min_le_left (1 / 2) (Real.sin (Real.pi * x) ^ 2),
        mul_nonneg (by positivity : (0 : ℝ) ≤ 2 * t) (sq_nonneg (Real.sin (Real.pi * x)))]
    · linarith [min_le_right (1 / 2) (Real.sin (Real.pi * x) ^ 2),
        sub_nonneg.mpr ht.2, sq_nonneg (Real.sin (Real.pi * x)),
        show Real.sin (Real.pi * x) ^ 2 ≤ 2 * t * Real.sin (Real.pi * x) ^ 2 by
          nlinarith [sq_nonneg (Real.sin (Real.pi * x))]]
  have hslit : ∀ t ∈ Set.Icc (0 : ℝ) 1, 1 + (t : ℂ) * z ∈ Complex.slitPlane :=
    fun t ht ↦ Complex.mem_slitPlane_iff.mpr (Or.inl (lt_of_lt_of_le hδ_pos (hre_seg t ht)))
  let F : ℂ → ℂ := fun ζ ↦ Complex.log (1 + ζ) - Complex.logTaylor (M + 1) ζ
  let F' : ℂ → ℂ := fun ζ ↦ (-ζ) ^ M * (1 + ζ)⁻¹
  have hderiv :
      ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' (0 + (t : ℂ) * z)) (0 + (t : ℂ) * z) := by
    intro t ht; rw [zero_add]; exact Complex.hasDerivAt_log_sub_logTaylor M (hslit t ht)
  have hcont : ContinuousOn (fun t : ℝ ↦ F' (0 + (t : ℂ) * z)) (Set.Icc 0 1) := by
    simp only [zero_add, F']
    exact (Continuous.continuousOn (by fun_prop)).mul
      (ContinuousOn.inv₀ (Continuous.continuousOn (by fun_prop))
        fun t ht ↦ Complex.slitPlane_ne_zero (hslit t ht))
  have hFTC : F z = z * ∫ t in (0 : ℝ)..1, (-((t : ℂ) * z)) ^ M * (1 + (t : ℂ) * z)⁻¹ := by
    convert (intervalIntegral.integral_unitInterval_deriv_eq_sub hcont hderiv).symm using 1
    · simp [F, Complex.logTaylor_at_zero]
    · simp [F', Complex.real_smul]
  have hz_norm : ‖z‖ = 1 := by
    simp only [z, w, norm_neg]
    have hexp : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) =
        Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by push_cast; ring_nf
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  have hF_norm : ‖F z‖ ≤ δ⁻¹ / ((M : ℝ) + 1) := by
    rw [hFTC, norm_mul, hz_norm, one_mul]
    have hint : IntervalIntegrable (fun t : ℝ ↦ t ^ M * δ⁻¹) MeasureTheory.volume 0 1 :=
      (Continuous.intervalIntegrable (by fun_prop) 0 1).mul_const δ⁻¹
    calc ‖∫ t in (0 : ℝ)..1, (-((t : ℂ) * z)) ^ M * (1 + (t : ℂ) * z)⁻¹‖
        ≤ ∫ t in (0 : ℝ)..1, t ^ M * δ⁻¹ := by
          refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ hint
          filter_upwards with t ⟨ht0, ht1⟩
          rw [norm_mul, norm_pow, norm_neg, norm_mul, hz_norm, mul_one,
            Complex.norm_of_nonneg ht0.le, norm_inv]
          gcongr
          exact (hre_seg t ⟨ht0.le, ht1⟩).trans (Complex.re_le_norm _)
      _ = δ⁻¹ / ((M : ℝ) + 1) := by
          rw [intervalIntegral.integral_mul_const, integral_pow]; field_simp; ring
  have hlog_re : -2 * (Complex.log (1 + z)).re =
      Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ - Real.log 4 := by
    have hnorm1z : ‖1 + z‖ = 2 * Real.sin (Real.pi * x) := by
      simpa [z, sub_eq_add_neg] using norm_one_sub_cexp_two_pi_eq hx
    rw [Complex.log_re, hnorm1z, Real.log_inv, Real.log_pow,
      Real.log_mul (by norm_num) hsin_pos.ne', Real.log_four_eq]; ring
  have hF_re : -2 * (F z).re =
      (Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ - Real.log 4) -
        2 * ∑ ℓ ∈ Finset.Icc 1 M, Real.cos (2 * Real.pi * (ℓ : ℝ) * x) / (ℓ : ℝ) := by
    simp only [F, Complex.sub_re]
    have htaylor := re_logTaylor_neg_cexp M x
    simp only [z, w] at htaylor ⊢
    linarith [hlog_re, htaylor]
  rw [← hF_re, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg]
  calc 2 * |(F z).re| ≤ 2 * ‖F z‖ := by gcongr; exact Complex.abs_re_le_norm _
    _ ≤ 2 * (δ⁻¹ / ((M : ℝ) + 1)) := by gcongr
    _ = 2 * δ⁻¹ / ((M : ℝ) + 1) := by ring

/-- Uniform remainder bound for the truncated cosine Fourier series of
`log ((sin(π x)) ^ 2)⁻¹` on `(0, 1)`. -/
theorem abs_log_inv_sin_sq_sub_sum_cos_le {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 1) :
    |Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ -
        (Real.log 4 +
          2 * ∑ ℓ ∈ Finset.Icc 1 (N - 1), Real.cos (2 * Real.pi * (ℓ : ℝ) * x) / (ℓ : ℝ))| ≤
      1 / ((N : ℝ) * Real.distInt x) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set δ : ℝ := min (1 / 2) (Real.sin (Real.pi * x) ^ 2)
  have hsin_pos : 0 < Real.sin (Real.pi * x) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hx.1) (by nlinarith [Real.pi_pos, hx.2])
  have hδ_pos : 0 < δ := lt_min (by norm_num) (sq_pos_of_pos hsin_pos)
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * δ⁻¹ / ε)
  set M : ℕ := max N K
  set c : ℕ → ℝ := fun ℓ ↦ Real.cos (2 * Real.pi * (ℓ : ℝ) * x) / (ℓ : ℝ)
  have hsplit : (∑ ℓ ∈ Finset.Icc 1 M, c ℓ) =
      (∑ ℓ ∈ Finset.Icc 1 (N - 1), c ℓ) + ∑ ℓ ∈ Finset.Icc N M, c ℓ := by
    have hunion : Finset.Icc 1 M = Finset.Icc 1 (N - 1) ∪ Finset.Icc N M := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 (N - 1)) (Finset.Icc N M) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2
      simp only [Finset.mem_Icc] at hm1 hm2; omega
    rw [hunion, Finset.sum_union hdisj]
  have htri : |Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ -
        (Real.log 4 + 2 * ∑ ℓ ∈ Finset.Icc 1 (N - 1), c ℓ)| ≤
      |(Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ - Real.log 4) - 2 * ∑ ℓ ∈ Finset.Icc 1 M, c ℓ| +
        |2 * ∑ ℓ ∈ Finset.Icc N M, c ℓ| := by
    have heq : Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ -
        (Real.log 4 + 2 * ∑ ℓ ∈ Finset.Icc 1 (N - 1), c ℓ) =
        ((Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ - Real.log 4) -
          2 * ∑ ℓ ∈ Finset.Icc 1 M, c ℓ) + (2 * ∑ ℓ ∈ Finset.Icc N M, c ℓ) := by
      rw [hsplit]; ring
    rw [heq]; exact abs_add_le _ _
  have hM_eps : 2 * δ⁻¹ / ((M : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < (M : ℝ) + 1)]
    have hK' : 2 * δ⁻¹ < (K : ℝ) * ε := (div_lt_iff₀ hε).mp hK
    have hKM : (K : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr (le_max_right N K)
    nlinarith
  linarith [abs_log_inv_sin_sq_sub_full_sum_cos_le M hx, abs_two_mul_sum_Icc_cos_div_le hN M hx]

/-- Real cosine truncated Fourier expansion of `log ((sin(π x)) ^ 2)⁻¹` on `(0, 1)` with
uniform remainder `τ / (N * Real.distInt x)` satisfying `|τ| ≤ 1`. -/
theorem exists_log_inv_sin_sq_eq_sum_cos {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 1) :
    ∃ τ : ℝ, |τ| ≤ 1 ∧
      Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ =
        Real.log 4 +
          2 * (∑ ℓ ∈ Finset.Icc 1 (N - 1), Real.cos (2 * Real.pi * (ℓ : ℝ) * x) / (ℓ : ℝ)) +
          τ / ((N : ℝ) * Real.distInt x) := by
  have hprod_pos : 0 < (N : ℝ) * Real.distInt x :=
    mul_pos (Nat.cast_pos.mpr (by omega)) (distInt_pos_of_mem_Ioo hx)
  set R := Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ -
    (Real.log 4 + 2 * ∑ ℓ ∈ Finset.Icc 1 (N - 1),
      Real.cos (2 * Real.pi * (ℓ : ℝ) * x) / (ℓ : ℝ))
  refine ⟨R * ((N : ℝ) * Real.distInt x), ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hprod_pos, ← le_div_iff₀ hprod_pos]
    simpa [R] using abs_log_inv_sin_sq_sub_sum_cos_le hN hx
  · rw [mul_div_cancel_right₀ R hprod_pos.ne']; simp only [R]; ring

private lemma sum_Icc_erase_zero_symm_int {α : Type*} [AddCommMonoid α] (F : ℤ → α) (K : ℕ) :
    ∑ ℓ ∈ (Finset.Icc (-(K : ℤ)) (K : ℤ)).erase 0, F ℓ =
      ∑ m ∈ Finset.Icc (1 : ℕ) K, (F (m : ℤ) + F (-(m : ℤ))) := by
  induction K with
  | zero => simp
  | succ k ih =>
    have hset : (Finset.Icc (-((k + 1 : ℕ) : ℤ)) ((k + 1 : ℕ) : ℤ)).erase 0 =
        insert ((k + 1 : ℕ) : ℤ) (insert (-((k + 1 : ℕ) : ℤ))
          ((Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0)) := by
      ext ℓ; simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_insert]; omega
    have hmem1 : ((k + 1 : ℕ) : ℤ) ∉
        insert (-((k + 1 : ℕ) : ℤ)) ((Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0) := by
      simp only [Finset.mem_insert, Finset.mem_erase, Finset.mem_Icc]; omega
    have hmem2 : (-((k + 1 : ℕ) : ℤ)) ∉ (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0 := by
      simp only [Finset.mem_erase, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert hmem1, Finset.sum_insert hmem2, ih,
      Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1), ← add_assoc, add_comm]

/-- Pairing positive and negative frequencies reduces the punctured symmetric complex exponential
harmonic sum to twice the real cosine harmonic sum. -/
theorem sum_Icc_erase_zero_cexp_div_abs (N : ℕ) (x : ℝ) :
    ∑ ℓ ∈ (Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1)).erase 0,
        Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) / (↑|(ℓ : ℝ)| : ℂ) =
      ((2 * ∑ ℓ ∈ Finset.Icc 1 (N - 1),
        Real.cos (2 * Real.pi * (ℓ : ℝ) * x) / (ℓ : ℝ) : ℝ) : ℂ) := by
  rcases eq_or_ne N 0 with rfl | hN0
  · simp
  · rw [show (N : ℤ) - 1 = ((N - 1 : ℕ) : ℤ) by omega, sum_Icc_erase_zero_symm_int,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hm).1
    have habs_pos : |((m : ℤ) : ℝ)| = (m : ℝ) := by simp [abs_of_pos hm_pos]
    rw [Int.cast_neg (R := ℂ), Int.cast_neg (R := ℝ), abs_neg, habs_pos,
      Int.cast_natCast (R := ℂ), ← add_div]
    have harg1 : 2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ) =
        ((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have harg2 : 2 * Real.pi * Complex.I * -(m : ℂ) * (x : ℂ) =
        (-((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    have hexp_sum : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ) * (x : ℂ)) +
        Complex.exp (2 * Real.pi * Complex.I * -(m : ℂ) * (x : ℂ)) =
        2 * Complex.cos ((2 * Real.pi * (m : ℝ) * x : ℝ) : ℂ) := by
      rw [harg1, harg2, Complex.cos]; ring
    rw [hexp_sum, ← Complex.ofReal_cos]; push_cast; ring

/-- Splitting off the `ℓ = 0` mode rewrites the `logSinHarmonicCoeff` complex exponential sum as
`log 4` plus the punctured `1 / |ℓ|` sum. -/
theorem sum_Icc_cexp_div_logSinHarmonicCoeff {N : ℕ} (hN : 1 ≤ N) (x : ℝ) :
    ∑ ℓ ∈ Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1),
        Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) /
          (logSinHarmonicCoeff ℓ : ℂ) =
      (Real.log 4 : ℂ) +
        ∑ ℓ ∈ (Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1)).erase 0,
          Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) / (↑|(ℓ : ℝ)| : ℂ) := by
  have h0_mem : (0 : ℤ) ∈ Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1) := by
    simp only [Finset.mem_Icc]; omega
  rw [← Finset.add_sum_erase _ _ h0_mem]
  congr 1
  · simp [logSinHarmonicCoeff_zero]
  · refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    rw [logSinHarmonicCoeff_of_ne_zero (Finset.ne_of_mem_erase hℓ)]

/-- Complex exponential truncated Fourier expansion of `log ((sin(π x)) ^ 2)⁻¹` on `(0, 1)`
with punctured frequency set `-(N - 1) .. (N - 1) \ {0}`. -/
theorem exists_log_inv_sin_sq_eq_sum_cexp_erase_zero {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 1) :
    ∃ τ : ℝ, |τ| ≤ 1 ∧
      (Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ : ℂ) =
        (Real.log 4 : ℂ) +
          (∑ ℓ ∈ (Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1)).erase 0,
            Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) / (↑|(ℓ : ℝ)| : ℂ)) +
          (τ / ((N : ℝ) * Real.distInt x) : ℂ) := by
  obtain ⟨τ, hτ, heq⟩ := exists_log_inv_sin_sq_eq_sum_cos hN hx
  refine ⟨τ, hτ, ?_⟩
  rw [sum_Icc_erase_zero_cexp_div_abs, heq]; push_cast; ring

/-- Complex exponential truncated Fourier expansion of `log ((sin(π x)) ^ 2)⁻¹` on `(0, 1)`
in terms of `logSinHarmonicCoeff`. -/
theorem exists_log_inv_sin_sq_eq_sum_cexp_logSinHarmonicCoeff {N : ℕ} (hN : 1 ≤ N) {x : ℝ}
    (hx : x ∈ Set.Ioo 0 1) :
    ∃ τ : ℝ, |τ| ≤ 1 ∧
      (Real.log ((Real.sin (Real.pi * x)) ^ 2)⁻¹ : ℂ) =
        (∑ ℓ ∈ Finset.Icc (-((N : ℤ) - 1)) ((N : ℤ) - 1),
          Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) * (x : ℂ)) /
            (logSinHarmonicCoeff ℓ : ℂ)) +
          (τ / ((N : ℝ) * Real.distInt x) : ℂ) := by
  rw [sum_Icc_cexp_div_logSinHarmonicCoeff hN x]
  exact exists_log_inv_sin_sq_eq_sum_cexp_erase_zero hN hx

/-! ### 3. Finite Product Perturbation Inequality -/

/-- Norm bound for the difference of two finite products under componentwise perturbations
`u_val j = v_val j + r_val j` with `|u_val j| ≤ u_bar j` and `1 ≤ u_bar j`. -/
theorem abs_prod_sub_prod_le {ι : Type*} (u : Finset ι) {u_val v_val u_bar r_val : ι → ℝ}
    (hu_eq : ∀ j ∈ u, u_val j = v_val j + r_val j)
    (hu_le : ∀ j ∈ u, |u_val j| ≤ u_bar j)
    (hu_one : ∀ j ∈ u, 1 ≤ u_bar j) :
    |(∏ j ∈ u, u_val j) - (∏ j ∈ u, v_val j)| ≤
      (∏ j ∈ u, (u_bar j + |r_val j|)) * ∑ j ∈ u, |r_val j| := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
    have hs_sub : ∀ j ∈ s, j ∈ insert a s := fun _ hj ↦ Finset.mem_insert_of_mem hj
    have ih' := ih (fun j hj ↦ hu_eq j (hs_sub j hj))
      (fun j hj ↦ hu_le j (hs_sub j hj)) (fun j hj ↦ hu_one j (hs_sub j hj))
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hva_le : |v_val a| ≤ u_bar a + |r_val a| := by
      have hva_eq : v_val a = u_val a - r_val a := by linarith [hu_eq a ha_mem]
      rw [hva_eq]; exact (abs_sub _ _).trans (add_le_add (hu_le a ha_mem) le_rfl)
    have hprod_u_le : |∏ j ∈ s, u_val j| ≤ ∏ j ∈ s, (u_bar j + |r_val j|) := by
      rw [Finset.abs_prod]
      gcongr with j hj
      exact (hu_le j (hs_sub j hj)).trans (le_add_of_nonneg_right (abs_nonneg _))
    have hprod_bar_nn : 0 ≤ ∏ j ∈ s, (u_bar j + |r_val j|) :=
      Finset.prod_nonneg fun j hj ↦ by linarith [hu_one j (hs_sub j hj), abs_nonneg (r_val j)]
    have hubar_a_one : 1 ≤ u_bar a + |r_val a| := by
      linarith [hu_one a ha_mem, abs_nonneg (r_val a)]
    have hdecomp : u_val a * (∏ j ∈ s, u_val j) - v_val a * (∏ j ∈ s, v_val j) =
        r_val a * (∏ j ∈ s, u_val j) +
          v_val a * ((∏ j ∈ s, u_val j) - (∏ j ∈ s, v_val j)) := by
      rw [hu_eq a ha_mem]; ring
    rw [hdecomp]
    calc |r_val a * (∏ j ∈ s, u_val j) + v_val a * ((∏ j ∈ s, u_val j) - (∏ j ∈ s, v_val j))|
        ≤ |r_val a| * |∏ j ∈ s, u_val j| +
            |v_val a| * |(∏ j ∈ s, u_val j) - (∏ j ∈ s, v_val j)| := by
          simpa only [abs_mul] using abs_add_le
            (r_val a * (∏ j ∈ s, u_val j)) (v_val a * ((∏ j ∈ s, u_val j) - (∏ j ∈ s, v_val j)))
      _ ≤ |r_val a| * (∏ j ∈ s, (u_bar j + |r_val j|)) +
            (u_bar a + |r_val a|) * ((∏ j ∈ s, (u_bar j + |r_val j|)) * ∑ j ∈ s, |r_val j|) := by
          gcongr
      _ ≤ |r_val a| * ((u_bar a + |r_val a|) * ∏ j ∈ s, (u_bar j + |r_val j|)) +
            (u_bar a + |r_val a|) * ((∏ j ∈ s, (u_bar j + |r_val j|)) * ∑ j ∈ s, |r_val j|) := by
          gcongr; exact le_mul_of_one_le_left hprod_bar_nn hubar_a_one
      _ = ((u_bar a + |r_val a|) * ∏ j ∈ s, (u_bar j + |r_val j|)) *
            (|r_val a| + ∑ j ∈ s, |r_val j|) := by ring

/-- Existential remainder form of the finite product perturbation lemma: there exists `θ ∈ [-1, 1]`
such that `∏ u_val = ∏ v_val + θ * (∏ (u_bar + |r_val|)) * ∑ |r_val|`. -/
theorem exists_prod_eq_prod_add_perturbation {ι : Type*} (u : Finset ι)
    {u_val v_val u_bar r_val : ι → ℝ}
    (hu_eq : ∀ j ∈ u, u_val j = v_val j + r_val j)
    (hu_le : ∀ j ∈ u, |u_val j| ≤ u_bar j)
    (hu_one : ∀ j ∈ u, 1 ≤ u_bar j) :
    ∃ θ : ℝ, |θ| ≤ 1 ∧
      ∏ j ∈ u, u_val j =
        (∏ j ∈ u, v_val j) +
          θ * (∏ j ∈ u, (u_bar j + |r_val j|)) * ∑ j ∈ u, |r_val j| := by
  have hbound := abs_prod_sub_prod_le u hu_eq hu_le hu_one
  set B : ℝ := (∏ j ∈ u, (u_bar j + |r_val j|)) * ∑ j ∈ u, |r_val j|
  have hB_nonneg : 0 ≤ B :=
    mul_nonneg (Finset.prod_nonneg fun j hj ↦ by linarith [hu_one j hj, abs_nonneg (r_val j)])
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  rcases eq_or_lt_of_le hB_nonneg with hB0 | hB_pos
  · refine ⟨0, by norm_num, ?_⟩
    linarith [abs_nonpos_iff.mp (hB0 ▸ hbound)]
  · refine ⟨((∏ j ∈ u, u_val j) - (∏ j ∈ u, v_val j)) / B, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hB_pos, div_le_one hB_pos]; exact hbound
    · have hmul : (((∏ j ∈ u, u_val j) - (∏ j ∈ u, v_val j)) / B) *
          (∏ j ∈ u, (u_bar j + |r_val j|)) * ∑ j ∈ u, |r_val j| =
          (((∏ j ∈ u, u_val j) - (∏ j ∈ u, v_val j)) / B) * B := by simp only [B]; ring
      rw [hmul, div_mul_cancel₀ _ hB_pos.ne']; ring

end QMC
