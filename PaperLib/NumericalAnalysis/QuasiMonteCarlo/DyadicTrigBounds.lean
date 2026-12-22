/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.LogSinFourier
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Dyadic Trigonometric, Korobov, and Weighted Product Bounds

This module develops reusable number-theoretic, trigonometric, and infinite-product bounds for
lattice rules and component-by-component digit-by-digit constructions: harmonic sum bounds and
Korobov's reciprocal nearest-integer sum bounds, Chebyshev dyadic sine-product and upper-bit
log-sine averaging identities, dyadic odd-index grouping identities, and Hickernell–Niederreiter
infinite-product and dimension-uniform weighted logarithmic product bounds.

## Main results

- `QMC.sum_Icc_one_div_le_one_add_log`, `QMC.two_mul_sum_Icc_one_div_le_four_mul_log`,
  `QMC.log_four_add_two_mul_sum_Icc_one_div_le_six_mul_log`,
  `QMC.korobov_recip_distInt_sum_le`, `QMC.korobov_recip_distInt_two`,
  `QMC.korobov_recip_distInt_sum_two`, `QMC.korobov_recip_distInt_block_sum_le`: harmonic and
  Korobov reciprocal nearest-integer distance bounds.
- `QMC.prod_range_four_mul_sin_sq_dyadic`, `QMC.sum_range_log_inv_sin_sq_dyadic`,
  `QMC.prod_Icc_four_mul_sin_sq_dyadic`, `QMC.prod_Icc_two_mul_sin_dyadic`,
  `QMC.sum_Icc_log_inv_sin_sq_dyadic`, `QMC.sum_Icc_dyadic_eq_sum_odd`,
  `QMC.sum_Icc_dyadic_block_eq_sum_odd`: Chebyshev dyadic sine products, upper-bit log-sine
  averaging, and dyadic odd-index grouping identities.
- `QMC.one_le_tprod_one_add`, `QMC.prod_one_add_le_tprod`, `QMC.tprod_one_add_le_exp_tsum`,
  `QMC.exists_pos_prod_range_one_add_le`, `QMC.weighted_prod_log_le_rpow`: Hickernell–Niederreiter
  infinite-product and dimension-uniform weighted logarithmic product bounds.

## References

- N. M. Korobov, *Number-Theoretic Methods in Approximate Analysis* (in Russian), Fizmatgiz,
  Moscow, 1963.
- I. H. Sloan and S. Joe, *Lattice Methods for Multiple Integration*, Oxford Science Publications,
  Oxford University Press, New York, 1994, ISBN 0-19-853472-8.
- F. J. Hickernell and H. Niederreiter, "The existence of good extensible rank-1 lattices",
  *J. Complexity* **19** (2003), no. 3, 286–300, doi:10.1016/S0885-064X(03)00005-0.
- J. Dick, F. Y. Kuo, and I. H. Sloan, "High-dimensional integration: the quasi-Monte Carlo way",
  *Acta Numer.* **22** (2013), 133–288, doi:10.1017/S0962492913000044.
* Peter Kritzer, Onyekachi Osisiogu, *On a reduced digit-by-digit component-by-component
  construction of lattice point sets*, arXiv:2211.12237 (2022) (source licensed under CC BY
  4.0).

## Tags

quasi-Monte Carlo, Korobov bound, dyadic sine product, lattice rules, weighted product
-/

public section

open scoped BigOperators

namespace QMC

/-! ### 1. Harmonic Sum Bounds and Korobov's Reciprocal Nearest-Integer Sum Bound -/

/-- Harmonic sum bound over `{1, ..., n}`: `∑ ℓ ∈ Icc 1 n, (1 / ℓ) ≤ 1 + log n`. -/
theorem sum_Icc_one_div_le_one_add_log (n : ℕ) :
    ∑ ℓ ∈ Finset.Icc 1 n, (1 / (ℓ : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  have heq : (harmonic n : ℝ) = ∑ ℓ ∈ Finset.Icc 1 n, (1 / (ℓ : ℝ)) := by
    rw [harmonic_eq_sum_Icc]
    simp only [one_div, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]
  linarith [harmonic_le_one_add_log n]

/-- For every integer `N ≥ 2`, `2 * ∑ ℓ ∈ Icc 1 (N - 1), (1 / ℓ) ≤ 4 * log N`. -/
theorem two_mul_sum_Icc_one_div_le_four_mul_log {N : ℕ} (hN : 2 ≤ N) :
    2 * ∑ ℓ ∈ Finset.Icc 1 (N - 1), (1 / (ℓ : ℝ)) ≤ 4 * Real.log (N : ℝ) := by
  have h1 := sum_Icc_one_div_le_one_add_log (N - 1)
  rcases eq_or_lt_of_le hN with rfl | hN3
  · norm_num; linarith [Real.log_two_gt_d9]
  · have hpos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hle1 : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr (Nat.sub_le N 1)
    have hle3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 3 ≤ N by omega)
    linarith [Real.log_three_gt_d9, Real.log_le_log hpos hle1,
      Real.log_le_log (by norm_num) hle3]

/-- For every integer `N ≥ 2`, `log 4 + 2 * ∑ ℓ ∈ Icc 1 (N - 1), (1 / ℓ) ≤ 6 * log N`. -/
theorem log_four_add_two_mul_sum_Icc_one_div_le_six_mul_log {N : ℕ} (hN : 2 ≤ N) :
    Real.log 4 + 2 * ∑ ℓ ∈ Finset.Icc 1 (N - 1), (1 / (ℓ : ℝ)) ≤ 6 * Real.log (N : ℝ) := by
  have hN' : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [Real.log_four_eq]
  linarith [two_mul_sum_Icc_one_div_le_four_mul_log hN, Real.log_le_log (by norm_num) hN']

private lemma injOn_mul_emod_toNat {M : ℕ} (hM : 0 < M) {z : ℤ} (hz : IsCoprime z (M : ℤ)) :
    Set.InjOn (fun k : ℕ ↦ ((z * (k : ℤ)) % (M : ℤ)).toNat) (Finset.range M) := by
  have hM_int : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  intro a ha b hb heq
  rw [Finset.mem_coe, Finset.mem_range] at ha hb
  have ha_nn := Int.emod_nonneg (z * (a : ℤ)) hM_int.ne'
  have hb_nn := Int.emod_nonneg (z * (b : ℤ)) hM_int.ne'
  have hmod_eq : (z * (a : ℤ)) % (M : ℤ) = (z * (b : ℤ)) % (M : ℤ) := by dsimp at heq; omega
  have hdvd : (M : ℤ) ∣ z * ((a : ℤ) - (b : ℤ)) :=
    mul_sub z (a : ℤ) (b : ℤ) ▸ Int.ModEq.dvd hmod_eq.symm
  rcases hz.symm.dvd_of_dvd_mul_left hdvd with ⟨q, hq⟩
  have hbd1 : -(M : ℤ) < (a : ℤ) - (b : ℤ) := by omega
  have hbd2 : (a : ℤ) - (b : ℤ) < (M : ℤ) := by omega
  have hq0 : q = 0 := by
    rcases lt_trichotomy q 0 with hqn | rfl | hqp
    · have : q ≤ -1 := by omega
      nlinarith
    · rfl
    · have : 1 ≤ q := by omega
      nlinarith
  rw [hq0, mul_zero] at hq; omega

private lemma image_mul_emod_toNat_range {M : ℕ} (hM : 0 < M) {z : ℤ}
    (hz : IsCoprime z (M : ℤ)) :
    Finset.image (fun k : ℕ ↦ ((z * (k : ℤ)) % (M : ℤ)).toNat) (Finset.range M) =
      Finset.range M := by
  have hM_int : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, _, rfl⟩
    rw [Finset.mem_range]
    have hr_nn := Int.emod_nonneg (z * (k : ℤ)) hM_int.ne'
    have hr_lt := Int.emod_lt_of_pos (z * (k : ℤ)) hM_int
    omega
  · rw [Finset.card_image_of_injOn (injOn_mul_emod_toNat hM hz)]

private lemma image_mul_emod_toNat_Icc {M : ℕ} (hM : 2 ≤ M) {z : ℤ}
    (hz : IsCoprime z (M : ℤ)) :
    Finset.image (fun k : ℕ ↦ ((z * (k : ℤ)) % (M : ℤ)).toNat) (Finset.Icc 1 (M - 1)) =
      Finset.Icc 1 (M - 1) := by
  have hM_pos : 0 < M := by omega
  have hM_int : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM_pos
  have hinj : Set.InjOn (fun k : ℕ ↦ ((z * (k : ℤ)) % (M : ℤ)).toNat) (Finset.Icc 1 (M - 1)) :=
    (injOn_mul_emod_toNat hM_pos hz).mono fun k hk ↦ by
      rw [Finset.mem_coe, Finset.mem_Icc] at hk
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro r hr
    rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk ⊢
    have hnot_dvd : ¬ ((M : ℤ) ∣ z * (k : ℤ)) := fun hdvd ↦ by
      have hk_le :=
        Nat.le_of_dvd (by omega) (Int.ofNat_dvd.mp (hz.symm.dvd_of_dvd_mul_left hdvd))
      omega
    have hr_ne : (z * (k : ℤ)) % (M : ℤ) ≠ 0 := fun h0 ↦ hnot_dvd (Int.dvd_of_emod_eq_zero h0)
    have hr_nn := Int.emod_nonneg (z * (k : ℤ)) hM_int.ne'
    have hr_lt := Int.emod_lt_of_pos (z * (k : ℤ)) hM_int
    omega
  · rw [Finset.card_image_of_injOn hinj]

/-- Korobov's reciprocal nearest-integer sum bound: for `1 ≤ M` and `IsCoprime z (M : ℤ)`,
`∑ k ∈ Icc 1 (M - 1), 1 / (M * Real.distInt (z * k / M)) ≤ 2 * (1 + log M)`. -/
theorem korobov_recip_distInt_sum_le {M : ℕ} (hM : 1 ≤ M) {z : ℤ}
    (hz : IsCoprime z (M : ℤ)) :
    ∑ k ∈ Finset.Icc 1 (M - 1),
        (1 / ((M : ℝ) * Real.distInt (((z : ℝ) * (k : ℝ)) / (M : ℝ)))) ≤
      2 * (1 + Real.log (M : ℝ)) := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · simp
  · have hM_pos : 0 < M := by omega
    have hM_int : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hM_pos
    let φ : ℕ → ℕ := fun k ↦ ((z * (k : ℤ)) % (M : ℤ)).toNat
    -- Step 1: Reindex via the modular bijection `k ↦ (z * k) % M` on `{1, ..., M - 1}`.
    have hφ_inj : Set.InjOn φ (Finset.Icc 1 (M - 1)) :=
      (injOn_mul_emod_toNat hM_pos hz).mono fun k hk ↦ by
        rw [Finset.mem_coe, Finset.mem_Icc] at hk
        exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    have hφ_surj : Finset.image φ (Finset.Icc 1 (M - 1)) = Finset.Icc 1 (M - 1) :=
      image_mul_emod_toNat_Icc hM2 hz
    have hreindex :
        ∑ k ∈ Finset.Icc 1 (M - 1),
            (1 / ((M : ℝ) * Real.distInt (((z : ℝ) * (k : ℝ)) / (M : ℝ)))) =
          ∑ r ∈ Finset.Icc 1 (M - 1), (1 / min (r : ℝ) ((M : ℝ) - (r : ℝ))) := by
      have himg := (Finset.sum_image (f := fun r : ℕ ↦ 1 / min (r : ℝ) ((M : ℝ) - (r : ℝ)))
        hφ_inj).symm
      rw [hφ_surj] at himg
      refine Eq.trans ?_ himg
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hcast : (z : ℝ) * (k : ℝ) = ((z * (k : ℤ) : ℤ) : ℝ) := by push_cast; rfl
      have hr_nn := Int.emod_nonneg (z * (k : ℤ)) hM_int.ne'
      have hφ_cast : ((φ k : ℕ) : ℝ) = (((z * (k : ℤ)) % (M : ℤ) : ℤ) : ℝ) := by
        dsimp only [φ]; exact_mod_cast Int.toNat_of_nonneg hr_nn
      rw [hcast, mul_distInt_div_eq_min_emod hM_pos (z * (k : ℤ)), hφ_cast]
    rw [hreindex]
    -- Step 2: Split `1 / min r (M - r) ≤ 1 / r + 1 / (M - r)` and reflect `r ↦ M - r`.
    have hpointwise :
        ∑ r ∈ Finset.Icc 1 (M - 1), (1 / min (r : ℝ) ((M : ℝ) - (r : ℝ))) ≤
          ∑ r ∈ Finset.Icc 1 (M - 1), (1 / (r : ℝ) + 1 / ((M : ℝ) - (r : ℝ))) := by
      refine Finset.sum_le_sum fun r hr ↦ ?_
      rw [Finset.mem_Icc] at hr
      have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr.1
      have hMr_pos : (0 : ℝ) < (M : ℝ) - (r : ℝ) := by
        have : (r : ℝ) < (M : ℝ) := by exact_mod_cast (show r < M by omega)
        linarith
      rcases min_cases (r : ℝ) ((M : ℝ) - (r : ℝ)) with ⟨hm, _⟩ | ⟨hm, _⟩
      · rw [hm]; linarith [one_div_pos.mpr hMr_pos]
      · rw [hm]; linarith [one_div_pos.mpr hr_pos]
    have hreflect :
        ∑ r ∈ Finset.Icc 1 (M - 1), (1 / ((M : ℝ) - (r : ℝ))) =
          ∑ r ∈ Finset.Icc 1 (M - 1), (1 / (r : ℝ)) := by
      refine Finset.sum_bij (fun r _ ↦ M - r)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr ⊢; omega)
        (fun r₁ hr₁ r₂ hr₂ heq ↦ by rw [Finset.mem_Icc] at hr₁ hr₂; omega)
        (fun b hb ↦ ⟨M - b, by rw [Finset.mem_Icc] at hb ⊢; omega,
          by rw [Finset.mem_Icc] at hb; omega⟩)
        (fun r hr ↦ by rw [Finset.mem_Icc] at hr; rw [Nat.cast_sub (by omega : r ≤ M)])
    -- Step 3: Conclude via the harmonic number bound `H_{M - 1} ≤ 1 + log M`.
    have hlog_mono : Real.log ((M - 1 : ℕ) : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by exact_mod_cast (show 0 < M - 1 by omega))
        (by exact_mod_cast Nat.sub_le M 1)
    calc ∑ r ∈ Finset.Icc 1 (M - 1), (1 / min (r : ℝ) ((M : ℝ) - (r : ℝ)))
        ≤ ∑ r ∈ Finset.Icc 1 (M - 1), (1 / (r : ℝ) + 1 / ((M : ℝ) - (r : ℝ))) := hpointwise
      _ = 2 * ∑ r ∈ Finset.Icc 1 (M - 1), (1 / (r : ℝ)) := by
          rw [Finset.sum_add_distrib, hreflect]; ring
      _ ≤ 2 * (1 + Real.log ((M - 1 : ℕ) : ℝ)) := by
          gcongr; exact sum_Icc_one_div_le_one_add_log (M - 1)
      _ ≤ 2 * (1 + Real.log (M : ℝ)) := by gcongr

/-- For odd `z`, `1 / (2 * Real.distInt (z / 2)) = 1`. -/
theorem korobov_recip_distInt_two {z : ℤ} (hz : Odd z) :
    1 / ((2 : ℝ) * Real.distInt ((z : ℝ) / 2)) = 1 := by
  have h := mul_distInt_div_eq_min_emod (M := 2) (by norm_num) z
  have hmod : z % 2 = 1 := Int.odd_iff.mp hz
  simp only [Nat.cast_ofNat, hmod, Int.cast_one] at h
  rw [h]; norm_num

/-- Exact value `1` of Korobov's reciprocal nearest-integer sum at `M = 2` for odd `z`. -/
theorem korobov_recip_distInt_sum_two {z : ℤ} (hz : Odd z) :
    ∑ k ∈ Finset.Icc (1 : ℕ) 1,
      (1 / ((2 : ℝ) * Real.distInt (((z : ℝ) * (k : ℝ)) / 2))) = 1 := by
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, mul_one]
  exact korobov_recip_distInt_two hz

/-- For any block size `B` dividing `M > 0`, the reciprocal nearest-integer sum over the
non-multiple block `{t * B + 1, ..., (t + 1) * B - 1}` is bounded by the full sum over
`{1, ..., M - 1}`. This holds unconditionally under Lean's `1 / 0 = 0` convention; when
`IsCoprime z (M : ℤ)`, every denominator on both sides is strictly positive. -/
theorem korobov_recip_distInt_block_sum_le {B M : ℕ} (hM : 0 < M) (hBM : B ∣ M)
    (t : ℕ) (z : ℤ) :
    ∑ k ∈ Finset.Icc (t * B + 1) ((t + 1) * B - 1),
        (1 / ((M : ℝ) * Real.distInt (((z : ℝ) * (k : ℝ)) / (M : ℝ)))) ≤
      ∑ r ∈ Finset.Icc 1 (M - 1),
        (1 / ((M : ℝ) * Real.distInt (((z : ℝ) * (r : ℝ)) / (M : ℝ)))) := by
  have hB_pos : 0 < B := Nat.pos_of_dvd_of_pos hBM hM
  have hBM_le : B ≤ M := Nat.le_of_dvd hM hBM
  have hM_cast_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have htB : (t + 1) * B = t * B + B := by ring
  set blk := Finset.Icc (t * B + 1) ((t + 1) * B - 1)
  -- Step 1: Show `k ↦ k % M` injects `blk` into `{1, ..., M - 1}`.
  have hmod_mem : ∀ k ∈ blk, k % M ∈ Finset.Icc 1 (M - 1) := by
    intro k hk
    rw [Finset.mem_Icc] at hk ⊢
    have hnot_B : ¬ (B ∣ k) := by
      rintro ⟨q, rfl⟩
      have h1 : B * t < B * q := by linarith [hk.1, mul_comm t B]
      have h2 : B * q < B * (t + 1) := by
        have : B * q ≤ t * B + B - 1 := by rw [← htB]; exact hk.2
        have : B * (t + 1) = t * B + B := by ring
        omega
      have hq1 := Nat.lt_of_mul_lt_mul_left h1
      have hq2 := Nat.lt_of_mul_lt_mul_left h2
      omega
    have hmod_ne : k % M ≠ 0 := fun h0 ↦ hnot_B (dvd_trans hBM (Nat.dvd_of_mod_eq_zero h0))
    have hmod_lt : k % M < M := Nat.mod_lt k hM
    omega
  have hmod_inj : Set.InjOn (· % M) blk := by
    intro k₁ hk₁ k₂ hk₂ heq
    rw [Finset.mem_coe, Finset.mem_Icc] at hk₁ hk₂
    change k₁ ≡ k₂ [MOD M] at heq
    rcases le_or_gt k₁ k₂ with hle | hgt
    · have hdvd : M ∣ k₂ - k₁ := (Nat.modEq_iff_dvd' hle).mp heq
      have h0 : k₂ - k₁ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
    · have hdvd : M ∣ k₁ - k₂ := (Nat.modEq_iff_dvd' hgt.le).mp heq.symm
      have h0 : k₁ - k₂ = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
      omega
  -- Step 2: Use 1-periodicity of `Real.distInt` and nonnegativity of remaining terms.
  have hval_eq : ∀ k ∈ blk,
      Real.distInt (((z : ℝ) * (k : ℝ)) / (M : ℝ)) =
        Real.distInt (((z : ℝ) * ((k % M : ℕ) : ℝ)) / (M : ℝ)) := by
    intro k _
    have hk_div : (k : ℝ) = ((k % M : ℕ) : ℝ) + (M : ℝ) * ((k / M : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mod_add_div k M).symm
    have harg : ((z : ℝ) * (k : ℝ)) / (M : ℝ) =
        ((z : ℝ) * ((k % M : ℕ) : ℝ)) / (M : ℝ) + ((z * (k / M : ℕ) : ℤ) : ℝ) := by
      rw [hk_div, mul_add, add_div, mul_left_comm (z : ℝ) (M : ℝ),
        mul_div_cancel_left₀ _ hM_cast_pos.ne']
      push_cast; rfl
    rw [harg, Real.distInt_add_intCast]
  set f : ℕ → ℝ := fun r ↦ 1 / ((M : ℝ) * Real.distInt (((z : ℝ) * (r : ℝ)) / (M : ℝ)))
  calc ∑ k ∈ blk, f k
      = ∑ k ∈ blk, f (k % M) := Finset.sum_congr rfl fun k hk ↦ by simp only [f, hval_eq k hk]
    _ = ∑ r ∈ Finset.image (· % M) blk, f r := (Finset.sum_image (f := f) hmod_inj).symm
    _ ≤ ∑ r ∈ Finset.Icc 1 (M - 1), f r := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun r _ _ ↦ ?_
        · intro r hr; rcases Finset.mem_image.mp hr with ⟨k, hk, rfl⟩; exact hmod_mem k hk
        · simp only [f]; have := Real.distInt_nonneg (((z : ℝ) * (r : ℝ)) / (M : ℝ)); positivity

/-! ### 2. Dyadic Sine-Product, Bit-Averaging, and Odd-Index Grouping Identities -/

/-- Chebyshev dyadic sine-product identity:
`∏ j ∈ range (2 ^ r), (4 * sin(θ + π j / 2 ^ r) ^ 2) = 4 * sin(2 ^ r * θ) ^ 2`. -/
theorem prod_range_four_mul_sin_sq_dyadic (r : ℕ) :
    ∀ θ : ℝ,
      ∏ j ∈ Finset.range (2 ^ r),
          (4 * (Real.sin (θ + Real.pi * (j : ℝ) / (2 ^ r : ℝ))) ^ 2) =
        4 * (Real.sin ((2 ^ r : ℝ) * θ)) ^ 2 := by
  induction r with
  | zero => intro θ; simp
  | succ r ih =>
    intro θ
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := by ring
    conv_lhs => rw [hpow]
    rw [Finset.prod_range_add, ← Finset.prod_mul_distrib]
    have hpair :
        (∏ j ∈ Finset.range (2 ^ r),
          (4 * (Real.sin (θ + Real.pi * (j : ℝ) / (2 ^ (r + 1) : ℝ))) ^ 2) *
            (4 * (Real.sin (θ + Real.pi * ((2 ^ r + j : ℕ) : ℝ) /
              (2 ^ (r + 1) : ℝ))) ^ 2)) =
        ∏ j ∈ Finset.range (2 ^ r),
          (4 * (Real.sin (2 * θ + Real.pi * (j : ℝ) / (2 ^ r : ℝ))) ^ 2) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      have h2r_ne : (2 ^ r : ℝ) ≠ 0 := by positivity
      have h2r1 : (2 ^ (r + 1) : ℝ) = 2 * (2 ^ r : ℝ) := by ring
      set α : ℝ := θ + Real.pi * (j : ℝ) / (2 * (2 ^ r : ℝ))
      have harg1 : θ + Real.pi * (j : ℝ) / (2 ^ (r + 1) : ℝ) = α := by rw [h2r1]
      have harg2 : θ + Real.pi * ((2 ^ r + j : ℕ) : ℝ) / (2 ^ (r + 1) : ℝ) =
          α + Real.pi / 2 := by
        simp only [α, h2r1]; push_cast; field_simp [h2r_ne]; ring
      have h2α : 2 * α = 2 * θ + Real.pi * (j : ℝ) / (2 ^ r : ℝ) := by
        simp only [α]; field_simp [h2r_ne]
      rw [harg1, harg2, Real.sin_add_pi_div_two, ← h2α, Real.sin_two_mul]; ring
    rw [hpair, ih (2 * θ), show (2 ^ r : ℝ) * (2 * θ) = (2 ^ (r + 1) : ℝ) * θ by ring]

/-- Logarithmic dyadic averaging identity over upper bits `z_bar ∈ range (2 ^ (t - v))` for
`1 ≤ v ≤ t` and odd integers `z_tilde` and `k`. -/
theorem sum_range_log_inv_sin_sq_dyadic {v t : ℕ} (hv : 1 ≤ v) (hvt : v ≤ t)
    {z_tilde k : ℤ} (hz : Odd z_tilde) (hk : Odd k) :
    ∑ z_bar ∈ Finset.range (2 ^ (t - v)),
        Real.log ((Real.sin (Real.pi *
          (((z_tilde : ℝ) + (z_bar : ℝ) * (2 ^ v : ℝ)) * (k : ℝ) / (2 ^ t : ℝ)))) ^ 2)⁻¹ =
      ((2 ^ (t - v) : ℝ) - 1) * Real.log 4 +
        Real.log ((Real.sin (Real.pi * ((z_tilde : ℝ) * (k : ℝ) / (2 ^ v : ℝ)))) ^ 2)⁻¹ := by
  set r : ℕ := t - v
  set R : ℕ := 2 ^ r
  have hR_pos : 0 < R := by positivity
  have hR_int : (0 : ℤ) < (R : ℤ) := Int.natCast_pos.mpr hR_pos
  -- Step 1: Build the modular bijection `φ(z_bar) = (k * z_bar) % R` on `range R`.
  have hk_coprime : IsCoprime k (R : ℤ) := by
    have hk2 : IsCoprime k 2 := by rcases hk with ⟨m, rfl⟩; exact ⟨1, -m, by ring⟩
    exact hk2.pow_right (n := r)
  let φ : ℕ → ℕ := fun z_bar ↦ ((k * (z_bar : ℤ)) % (R : ℤ)).toNat
  have hφ_inj : Set.InjOn φ (Finset.range R) := injOn_mul_emod_toNat hR_pos hk_coprime
  have hφ_surj : Finset.image φ (Finset.range R) = Finset.range R :=
    image_mul_emod_toNat_range hR_pos hk_coprime
  -- Step 2: Reduce arguments mod `π` and apply Chebyshev's dyadic sine-product identity.
  set θ : ℝ := Real.pi * ((z_tilde : ℝ) * (k : ℝ) / (2 ^ t : ℝ))
  have h2t_eq : (2 ^ t : ℝ) = (2 ^ v : ℝ) * (2 ^ r : ℝ) := by
    rw [show t = v + r by omega, pow_add]
  have hR_cast : (R : ℝ) = (2 ^ r : ℝ) := by norm_cast
  set sfn : ℕ → ℝ := fun z_bar ↦ (Real.sin (Real.pi *
    (((z_tilde : ℝ) + (z_bar : ℝ) * (2 ^ v : ℝ)) * (k : ℝ) / (2 ^ t : ℝ)))) ^ 2
  have hterm_eq : ∀ z_bar : ℕ,
      sfn z_bar = (Real.sin (θ + Real.pi * ((φ z_bar : ℕ) : ℝ) / (2 ^ r : ℝ))) ^ 2 := by
    intro z_bar
    set q : ℤ := (k * (z_bar : ℤ)) / (R : ℤ)
    have hr_nn := Int.emod_nonneg (k * (z_bar : ℤ)) hR_int.ne'
    have hdiv_mod : (z_bar : ℝ) * (k : ℝ) =
        ((φ z_bar : ℕ) : ℝ) + (2 ^ r : ℝ) * (q : ℝ) := by
      have hid := (Int.emod_add_mul_ediv (k * (z_bar : ℤ)) (R : ℤ)).symm
      have hφ_c : ((k * (z_bar : ℤ)) % (R : ℤ)) = (φ z_bar : ℤ) := by dsimp only [φ]; omega
      rw [hφ_c] at hid
      have hid_r : (k : ℝ) * (z_bar : ℝ) = ((φ z_bar : ℕ) : ℝ) + (2 ^ r : ℝ) * (q : ℝ) := by
        rw [← hR_cast]; exact_mod_cast hid
      linarith
    have h2v_ne : (2 ^ v : ℝ) ≠ 0 := by positivity
    have h2r_ne : (2 ^ r : ℝ) ≠ 0 := by positivity
    have harg : Real.pi *
        (((z_tilde : ℝ) + (z_bar : ℝ) * (2 ^ v : ℝ)) * (k : ℝ) / (2 ^ t : ℝ)) =
        (θ + Real.pi * ((φ z_bar : ℕ) : ℝ) / (2 ^ r : ℝ)) + (q : ℝ) * Real.pi := by
      simp only [θ, h2t_eq]
      rw [add_mul, show (z_bar : ℝ) * (2 ^ v : ℝ) * (k : ℝ) =
        (2 ^ v : ℝ) * ((z_bar : ℝ) * (k : ℝ)) by ring, hdiv_mod]
      field_simp [h2v_ne, h2r_ne]; ring
    have hq_sq : ((-1 : ℝ) ^ q) ^ 2 = 1 := by
      rcases Int.even_or_odd q with hq | hq <;> simp [hq.neg_one_zpow]
    simp only [sfn]; rw [harg, Real.sin_add_int_mul_pi, mul_pow, hq_sq, one_mul]
  set f : ℕ → ℝ := fun j ↦ 4 * (Real.sin (θ + Real.pi * (j : ℝ) / (2 ^ r : ℝ))) ^ 2
  have hprod : ∏ z_bar ∈ Finset.range R, (4 * sfn z_bar) =
      4 * (Real.sin (Real.pi * ((z_tilde : ℝ) * (k : ℝ) / (2 ^ v : ℝ)))) ^ 2 := by
    calc ∏ z_bar ∈ Finset.range R, (4 * sfn z_bar)
        = ∏ z_bar ∈ Finset.range R, f (φ z_bar) :=
          Finset.prod_congr rfl fun z_bar _ ↦ by simp only [f, hterm_eq z_bar]
      _ = ∏ j ∈ Finset.image φ (Finset.range R), f j := (Finset.prod_image (f := f) hφ_inj).symm
      _ = ∏ j ∈ Finset.range (2 ^ r), f j := by rw [hφ_surj]
      _ = 4 * (Real.sin ((2 ^ r : ℝ) * θ)) ^ 2 := prod_range_four_mul_sin_sq_dyadic r θ
      _ = 4 * (Real.sin (Real.pi * ((z_tilde : ℝ) * (k : ℝ) / (2 ^ v : ℝ)))) ^ 2 := by
          congr 2; simp only [θ, h2t_eq]
          have h2r_ne : (2 ^ r : ℝ) ≠ 0 := by positivity
          have h2v_ne : (2 ^ v : ℝ) ≠ 0 := by positivity
          field_simp [h2r_ne, h2v_ne]
  -- Step 3: Verify strict positivity of every factor and take logarithms.
  have hrhs_pos : 0 < 4 * (Real.sin (Real.pi * ((z_tilde : ℝ) * (k : ℝ) / (2 ^ v : ℝ)))) ^ 2 := by
    have hnot_dvd : ¬ ((2 ^ v : ℤ) ∣ z_tilde * k) := by
      intro hdvd; rcases hz.mul hk with ⟨m, hm⟩
      rcases dvd_trans (dvd_pow_self 2 (by omega : v ≠ 0)) hdvd with ⟨c, hc⟩; omega
    have hlb := one_div_sq_le_sin_pi_div_sq_of_not_dvd (M := 2 ^ v) (by positivity) hnot_dvd
    have hcast : Real.pi * ((z_tilde : ℝ) * (k : ℝ) / (2 ^ v : ℝ)) =
        Real.pi * ((z_tilde * k : ℤ) : ℝ) / ((2 ^ v : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    have hpos_lb : (0 : ℝ) < (1 / ((2 ^ v : ℕ) : ℝ)) ^ 2 := by positivity
    linarith
  have hprod_ne : ∏ z_bar ∈ Finset.range R, (4 * sfn z_bar) ≠ 0 := hprod ▸ hrhs_pos.ne'
  have hfac_pos : ∀ z_bar ∈ Finset.range R, 0 < sfn z_bar := by
    intro z_bar hz_bar
    have hne4 := Finset.prod_ne_zero_iff.mp hprod_ne z_bar hz_bar
    exact lt_of_le_of_ne (sq_nonneg _) (fun h0 ↦ hne4 (by simp [← h0]))
  have hlog_prod := congrArg Real.log hprod
  rw [Real.log_prod (fun z_bar hz_bar ↦ by linarith [hfac_pos z_bar hz_bar]),
    Real.log_mul (by norm_num) (by linarith)] at hlog_prod
  have hcongr : (∑ z_bar ∈ Finset.range R, Real.log (4 * sfn z_bar)) =
      ∑ z_bar ∈ Finset.range R, (Real.log 4 - Real.log (sfn z_bar)⁻¹) :=
    Finset.sum_congr rfl fun z_bar hz_bar ↦ by
      rw [Real.log_mul (by norm_num) (hfac_pos z_bar hz_bar).ne', Real.log_inv]; ring
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    ← neg_neg (Real.log ((Real.sin _) ^ 2)), ← Real.log_inv] at hlog_prod
  simp only [R, r, sfn] at hlog_prod ⊢
  push_cast at hlog_prod ⊢
  linarith

private lemma image_two_mul_Icc_two_pow (m : ℕ) :
    Finset.image (2 * ·) (Finset.Icc (1 : ℕ) (2 ^ m - 1)) =
      (Finset.Icc (1 : ℕ) (2 ^ (m + 1) - 1)).filter (fun k ↦ ¬ Odd k) := by
  have hpow_nat : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
  ext k
  rw [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc, Nat.not_odd_iff_even]
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [Finset.mem_Icc] at hj
    exact ⟨⟨by omega, by omega⟩, ⟨j, by ring⟩⟩
  · rintro ⟨hk, ⟨j, rfl⟩⟩
    exact ⟨j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by ring⟩

/-- Closed-form dyadic sine-squared product:
`∏ k ∈ Icc 1 (2 ^ m - 1), (4 * sin(π k / 2 ^ m) ^ 2) = (2 ^ m) ^ 2`. -/
theorem prod_Icc_four_mul_sin_sq_dyadic (m : ℕ) :
    ∏ k ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
        (4 * (Real.sin (Real.pi * (k : ℝ) / (2 ^ m : ℝ))) ^ 2) =
      ((2 ^ m : ℝ)) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    set S := Finset.Icc (1 : ℕ) (2 ^ (m + 1) - 1)
    set g : ℕ → ℝ := fun k ↦ 4 * (Real.sin (Real.pi * (k : ℝ) / (2 ^ (m + 1) : ℝ))) ^ 2
    change ∏ k ∈ S, g k = _
    rw [(Finset.prod_filter_mul_prod_filter_not S Odd g).symm]
    have hpow_nat : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    have hpow_real : (2 ^ (m + 1) : ℝ) = 2 * (2 ^ m : ℝ) := by ring
    have h2m_ne : (2 ^ m : ℝ) ≠ 0 := by positivity
    -- Step 1: Evaluate the odd-index product via Chebyshev's identity at `θ = π / 2 ^ (m + 1)`.
    have hodd_val : ∏ k ∈ S.filter Odd, g k = 4 := by
      have hbij : ∏ k ∈ S.filter Odd, g k =
          ∏ j ∈ Finset.range (2 ^ m),
            (4 * (Real.sin ((Real.pi / (2 ^ (m + 1) : ℝ)) +
              Real.pi * (j : ℝ) / (2 ^ m : ℝ))) ^ 2) := by
        refine (Finset.prod_bij (fun j _ ↦ 2 * j + 1) ?_ ?_ ?_ ?_).symm
        · intro j hj; rw [Finset.mem_range] at hj
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
        · intro _ _ _ _ heq; omega
        · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
          rcases hk.2 with ⟨j, rfl⟩
          exact ⟨j, Finset.mem_range.mpr (by omega), rfl⟩
        · intro j _; simp only [g]; congr 3; rw [hpow_real]; push_cast; field_simp [h2m_ne]; ring
      rw [hbij, prod_range_four_mul_sin_sq_dyadic m]
      have harg : (2 ^ m : ℝ) * (Real.pi / (2 ^ (m + 1) : ℝ)) = Real.pi / 2 := by
        rw [hpow_real]; field_simp [h2m_ne]
      rw [harg, Real.sin_pi_div_two]; norm_num
    -- Step 2: Reindex the even-index product to level `m` and apply the induction hypothesis.
    have heven_bij : ∏ k ∈ S.filter (fun k ↦ ¬ Odd k), g k =
        ∏ j ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
          (4 * (Real.sin (Real.pi * (j : ℝ) / (2 ^ m : ℝ))) ^ 2) := by
      rw [← image_two_mul_Icc_two_pow m,
        Finset.prod_image (f := g) (fun _ _ _ _ heq ↦ by omega)]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      simp only [g]; congr 3; rw [hpow_real]; push_cast; field_simp [h2m_ne]
    rw [hodd_val, heven_bij, ih]; ring

private lemma sin_pi_div_two_pow_pos {m k : ℕ} (hk : k ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1)) :
    0 < Real.sin (Real.pi * (k : ℝ) / (2 ^ m : ℝ)) := by
  rw [Finset.mem_Icc] at hk
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk.1
  have hk_lt : (k : ℝ) < (2 ^ m : ℝ) := by
    have : k < 2 ^ m := by omega
    exact_mod_cast this
  have h2m_pos : (0 : ℝ) < (2 ^ m : ℝ) := by positivity
  refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
  rw [div_lt_iff₀ h2m_pos]; nlinarith [Real.pi_pos]

/-- Closed-form dyadic sine product:
`∏ k ∈ Icc 1 (2 ^ m - 1), (2 * sin(π k / 2 ^ m)) = 2 ^ m`. -/
theorem prod_Icc_two_mul_sin_dyadic (m : ℕ) :
    ∏ k ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
        (2 * Real.sin (Real.pi * (k : ℝ) / (2 ^ m : ℝ))) =
      (2 ^ m : ℝ) := by
  have hnonneg : 0 ≤ ∏ k ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
      (2 * Real.sin (Real.pi * (k : ℝ) / (2 ^ m : ℝ))) :=
    Finset.prod_nonneg fun k hk ↦ mul_nonneg (by norm_num) (sin_pi_div_two_pow_pos hk).le
  have hsq : (∏ k ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
      (2 * Real.sin (Real.pi * (k : ℝ) / (2 ^ m : ℝ)))) ^ 2 = ((2 ^ m : ℝ)) ^ 2 := by
    rw [← Finset.prod_pow]
    convert prod_Icc_four_mul_sin_sq_dyadic m using 2 with k
    ring
  exact (sq_eq_sq₀ hnonneg (by positivity)).mp hsq

/-- Closed-form dyadic log-sine sum:
`∑ k ∈ Icc 1 (2 ^ m - 1), log ((sin(π k / 2 ^ m)) ^ 2)⁻¹ = (2 ^ m - m - 1) * log 4`. -/
theorem sum_Icc_log_inv_sin_sq_dyadic (m : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
        Real.log ((Real.sin (Real.pi * (k : ℝ) / (2 ^ m : ℝ))) ^ 2)⁻¹ =
      ((2 ^ m : ℝ) - (m : ℝ) - 1) * Real.log 4 := by
  have hfac_pos : ∀ k ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
      0 < (Real.sin (Real.pi * (k : ℝ) / (2 ^ m : ℝ))) ^ 2 :=
    fun k hk ↦ sq_pos_of_pos (sin_pi_div_two_pow_pos hk)
  have hlog_prod := congrArg Real.log (prod_Icc_four_mul_sin_sq_dyadic m)
  rw [Real.log_prod (fun k hk ↦ by linarith [hfac_pos k hk])] at hlog_prod
  have hrhs : Real.log (((2 ^ m : ℝ)) ^ 2) = (m : ℝ) * Real.log 4 := by
    have h4 : ((2 ^ m : ℝ)) ^ 2 = (4 : ℝ) ^ m := by
      rw [← pow_mul, mul_comm m 2, pow_mul]; norm_num
    rw [h4, Real.log_pow]
  have hcongr :
      (∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
        Real.log (4 * (Real.sin (Real.pi * (k : ℝ) / (2 ^ m : ℝ))) ^ 2)) =
      ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ m - 1),
        (Real.log 4 - Real.log ((Real.sin (Real.pi * (k : ℝ) / (2 ^ m : ℝ))) ^ 2)⁻¹) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Real.log_mul (by norm_num) (hfac_pos k hk).ne', Real.log_inv]; ring
  have hcard : ((Finset.Icc (1 : ℕ) (2 ^ m - 1)).card : ℝ) = (2 ^ m : ℝ) - 1 := by
    rw [Nat.card_Icc]
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [show 2 ^ m - 1 + 1 - 1 = 2 ^ m - 1 by omega, Nat.cast_sub h1, Nat.cast_pow,
      Nat.cast_ofNat, Nat.cast_one]
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hcard, hrhs] at hlog_prod
  linarith

/-- Dyadic odd-index grouping identity: grouping `k / 2 ^ p` by 2-adic valuation partitions
`{1, ..., 2 ^ p - 1}` into odd numerators across levels `t ∈ {1, ..., p}`. -/
theorem sum_Icc_dyadic_eq_sum_odd {M : Type*} [AddCommMonoid M] (f : ℝ → M) (p : ℕ) :
    ∑ k ∈ Finset.Icc (1 : ℕ) (2 ^ p - 1), f ((k : ℝ) / (2 ^ p : ℝ)) =
      ∑ t ∈ Finset.Icc (1 : ℕ) p,
        ∑ k ∈ (Finset.Icc (1 : ℕ) (2 ^ t - 1)).filter Odd, f ((k : ℝ) / (2 ^ t : ℝ)) := by
  induction p with
  | zero => simp
  | succ p ih =>
    set S := Finset.Icc (1 : ℕ) (2 ^ (p + 1) - 1)
    rw [← Finset.sum_filter_add_sum_filter_not S Odd, add_comm]
    have hpow_real : (2 ^ (p + 1) : ℝ) = 2 * (2 ^ p : ℝ) := by ring
    have h2p_ne : (2 ^ p : ℝ) ≠ 0 := by positivity
    have heven :
        ∑ k ∈ S.filter (fun k ↦ ¬ Odd k), f ((k : ℝ) / (2 ^ (p + 1) : ℝ)) =
          ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ p - 1), f ((j : ℝ) / (2 ^ p : ℝ)) := by
      rw [← image_two_mul_Icc_two_pow p, Finset.sum_image (fun _ _ _ _ heq ↦ by omega)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1; rw [hpow_real]; push_cast; field_simp [h2p_ne]
    rw [heven, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ p + 1)]

/-- Shifted-block form of the dyadic odd-index grouping identity on
`{ℓ * 2 ^ p + 1, ..., (ℓ + 1) * 2 ^ p - 1}`. -/
theorem sum_Icc_dyadic_block_eq_sum_odd {M : Type*} [AddCommMonoid M] (g : ℝ → M) (ℓ p : ℕ) :
    ∑ k ∈ Finset.Icc (ℓ * 2 ^ p + 1) ((ℓ + 1) * 2 ^ p - 1), g ((k : ℝ) / (2 ^ p : ℝ)) =
      ∑ t ∈ Finset.Icc (1 : ℕ) p,
        ∑ k ∈ (Finset.Icc (ℓ * 2 ^ t + 1) ((ℓ + 1) * 2 ^ t - 1)).filter Odd,
          g ((k : ℝ) / (2 ^ t : ℝ)) := by
  -- Step 1: Translate the shifted block `{ℓ * 2 ^ p + 1, ..., (ℓ + 1) * 2 ^ p - 1}`.
  have hlhs :
      ∑ k ∈ Finset.Icc (ℓ * 2 ^ p + 1) ((ℓ + 1) * 2 ^ p - 1), g ((k : ℝ) / (2 ^ p : ℝ)) =
        ∑ j ∈ Finset.Icc (1 : ℕ) (2 ^ p - 1), g ((ℓ : ℝ) + (j : ℝ) / (2 ^ p : ℝ)) := by
    refine (Finset.sum_bij (fun j _ ↦ ℓ * 2 ^ p + j) ?_ ?_ ?_ ?_).symm
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢
      have : (ℓ + 1) * 2 ^ p = ℓ * 2 ^ p + 2 ^ p := by ring
      omega
    · intro _ _ _ _ heq; omega
    · intro k hk; rw [Finset.mem_Icc] at hk
      have : (ℓ + 1) * 2 ^ p = ℓ * 2 ^ p + 2 ^ p := by ring
      exact ⟨k - ℓ * 2 ^ p, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _; congr 1
      have h2p_ne : (2 ^ p : ℝ) ≠ 0 := by positivity
      push_cast; field_simp [h2p_ne]
  -- Step 2: Apply the unshifted grouping identity to `x ↦ g (ℓ + x)` and shift each level `t` back.
  rw [hlhs, sum_Icc_dyadic_eq_sum_odd (fun x ↦ g ((ℓ : ℝ) + x)) p]
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  rw [Finset.mem_Icc] at ht
  have hpow_even : Even (ℓ * 2 ^ t) := by
    have ht_eq : 2 ^ t = 2 * 2 ^ (t - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel ht.1, pow_succ']
    exact ⟨ℓ * 2 ^ (t - 1), by rw [ht_eq]; ring⟩
  have hblk : (ℓ + 1) * 2 ^ t = ℓ * 2 ^ t + 2 ^ t := by ring
  refine Finset.sum_bij (fun j _ ↦ ℓ * 2 ^ t + j) ?_ ?_ ?_ ?_
  · intro j hj; rw [Finset.mem_filter, Finset.mem_Icc] at hj ⊢
    exact ⟨⟨by omega, by omega⟩, hpow_even.add_odd hj.2⟩
  · intro _ _ _ _ heq; omega
  · intro k hk; rw [Finset.mem_filter, Finset.mem_Icc] at hk
    have hj_odd : Odd (k - ℓ * 2 ^ t) := by
      rcases hpow_even with ⟨a, ha⟩; rcases hk.2 with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
    exact ⟨k - ℓ * 2 ^ t, Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hj_odd⟩, by omega⟩
  · intro j _; congr 1
    have h2t_ne : (2 ^ t : ℝ) ≠ 0 := by positivity
    push_cast; field_simp [h2t_ne]

/-! ### 3. Hickernell–Niederreiter Infinite Product and Weighted Logarithmic Bounds -/

/-- For nonnegative summable weights `a`, the infinite product `∏' j, (1 + a j)` is at least `1`. -/
theorem one_le_tprod_one_add {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha : Summable a) :
    1 ≤ ∏' j, (1 + a j) := by
  have hlog_sum := Real.summable_log_one_add_of_summable ha
  rw [← Real.rexp_tsum_eq_tprod (fun j ↦ by linarith [ha0 j]) hlog_sum]
  exact Real.one_le_exp (tsum_nonneg fun j ↦ Real.log_nonneg (by linarith [ha0 j]))

/-- Every finite subproduct `∏ j ∈ s, (1 + a j)` of nonnegative summable weights is bounded above
by the infinite product `∏' j, (1 + a j)`. -/
theorem prod_one_add_le_tprod {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha : Summable a)
    (s : Finset ℕ) :
    (∏ j ∈ s, (1 + a j)) ≤ ∏' j, (1 + a j) := by
  have hlog_sum := Real.summable_log_one_add_of_summable ha
  rw [← Real.rexp_tsum_eq_tprod (fun j ↦ by linarith [ha0 j]) hlog_sum]
  have hprod_pos : 0 < ∏ j ∈ s, (1 + a j) := Finset.prod_pos fun j _ ↦ by linarith [ha0 j]
  rw [← Real.exp_log hprod_pos, Real.exp_le_exp, Real.log_prod fun j _ ↦ by linarith [ha0 j]]
  exact hlog_sum.sum_le_tsum s fun j _ ↦ Real.log_nonneg (by linarith [ha0 j])

/-- The infinite product `∏' j, (1 + a j)` for nonnegative summable `a` is bounded above by
`exp (∑' j, a j)`. -/
theorem tprod_one_add_le_exp_tsum {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha : Summable a) :
    (∏' j, (1 + a j)) ≤ Real.exp (∑' j, a j) := by
  have hlog_sum := Real.summable_log_one_add_of_summable ha
  rw [← Real.rexp_tsum_eq_tprod (fun j ↦ by linarith [ha0 j]) hlog_sum, Real.exp_le_exp]
  refine hlog_sum.tsum_le_tsum (fun j ↦ ?_) ha
  linarith [Real.log_le_sub_one_of_pos (x := 1 + a j) (by linarith [ha0 j])]

/-- Uniform dimension-independent bound on finite products `∏ j ∈ range d, (1 + a j)` for
nonnegative summable weights `a`. -/
theorem exists_pos_prod_range_one_add_le {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha : Summable a) :
    ∃ C > 0, ∀ d : ℕ, (∏ j ∈ Finset.range d, (1 + a j)) ≤ C :=
  ⟨∏' j, (1 + a j), lt_of_lt_of_le zero_lt_one (one_le_tprod_one_add ha0 ha),
    fun d ↦ prod_one_add_le_tprod ha0 ha (Finset.range d)⟩

private lemma log_le_rpow_div_of_one_le {X p : ℝ} (hX : 1 ≤ X) (hp : 0 < p) :
    Real.log X ≤ X ^ p / p := by
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlog := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hX_pos p)
  rw [Real.log_rpow hX_pos] at hlog
  rw [le_div_iff₀ hp]; linarith

/-- Hickernell–Niederreiter dimension-uniform weighted logarithmic product bound: if `a ≥ 0` is
summable and `0 < δ`, there exists `C > 0` independent of `d` and `X` such that
`∏ j ∈ range d, (1 + a j * log X) ≤ C * X ^ δ` for all `d : ℕ` and `X ≥ 1`. -/
theorem weighted_prod_log_le_rpow {a : ℕ → ℝ} (ha0 : ∀ j, 0 ≤ a j) (ha : Summable a)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C > 0, ∀ (d : ℕ) (X : ℝ), 1 ≤ X →
      (∏ j ∈ Finset.range d, (1 + a j * Real.log X)) ≤ C * X ^ δ := by
  -- Step 1: Choose a cutoff `J ≥ 1` whose tail sum is strictly below `δ / 2`.
  have hev : ∀ᶠ J in Filter.atTop, (∑' j, a j) - (∑ j ∈ Finset.range J, a j) < δ / 2 := by
    have h1 := ha.hasSum.tendsto_sum_nat.eventually
      (Ioi_mem_nhds (by linarith : ∑' j, a j - δ / 2 < ∑' j, a j))
    filter_upwards [h1] with J (hJ : ∑' j, a j - δ / 2 < ∑ j ∈ Finset.range J, a j)
    linarith
  rcases Filter.eventually_atTop.mp hev with ⟨J₀, hJ₀⟩
  set J : ℕ := max 1 J₀
  have hJ_cast_pos : (0 : ℝ) < (J : ℝ) := Nat.cast_pos.mpr (by positivity)
  have htail : (∑' j, a j) - (∑ j ∈ Finset.range J, a j) < δ / 2 := hJ₀ J (le_max_right 1 J₀)
  set p : ℝ := δ / (2 * (J : ℝ))
  have hp_pos : 0 < p := by positivity
  set C : ℝ := ∏ j ∈ Finset.range J, (1 + a j / p)
  refine ⟨C, Finset.prod_pos fun j _ ↦ by have := ha0 j; positivity, fun d X hX ↦ ?_⟩
  have hX_pos : 0 < X := lt_of_lt_of_le zero_lt_one hX
  have hlogX_nn : 0 ≤ Real.log X := Real.log_nonneg hX
  set S₁ := (Finset.range d).filter (· < J)
  set S₂ := (Finset.range d).filter (fun j ↦ ¬ j < J)
  -- Step 2: Bound the head product over `S₁ ⊆ range J` by `C * X ^ (δ / 2)`.
  have hS₁_bound : (∏ j ∈ S₁, (1 + a j * Real.log X)) ≤ C * X ^ (δ / 2) := by
    have hsub : S₁ ⊆ Finset.range J := fun j hj ↦
      Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    have hle_J : (∏ j ∈ S₁, (1 + a j * Real.log X)) ≤
        ∏ j ∈ Finset.range J, (1 + a j * Real.log X) := by
      rw [← Finset.prod_sdiff hsub]
      exact le_mul_of_one_le_left
        (Finset.prod_nonneg fun j _ ↦ by have := mul_nonneg (ha0 j) hlogX_nn; linarith)
        (Finset.prod_induction _ (1 ≤ ·) (fun _ _ ha hb ↦ by nlinarith) le_rfl
          fun j _ ↦ by have := mul_nonneg (ha0 j) hlogX_nn; linarith)
    have h1_Xp : 1 ≤ X ^ p := Real.one_le_rpow hX hp_pos.le
    have hlog_Xp := log_le_rpow_div_of_one_le hX hp_pos
    have hJ_fac : (∏ j ∈ Finset.range J, (1 + a j * Real.log X)) ≤ C * (X ^ p) ^ J := by
      calc ∏ j ∈ Finset.range J, (1 + a j * Real.log X)
          ≤ ∏ j ∈ Finset.range J, ((1 + a j / p) * X ^ p) := by
            gcongr with j _
            · intro i _; have := mul_nonneg (ha0 i) hlogX_nn; linarith
            · have hmul : a j * Real.log X ≤ (a j / p) * X ^ p := by
                calc a j * Real.log X ≤ a j * (X ^ p / p) :=
                      mul_le_mul_of_nonneg_left hlog_Xp (ha0 j)
                  _ = (a j / p) * X ^ p := by ring
              linarith
        _ = C * (X ^ p) ^ J := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hpJ : (X ^ p) ^ J = X ^ (δ / 2) := by
      rw [← Real.rpow_natCast (X ^ p) J, ← Real.rpow_mul hX_pos.le]
      congr 1; simp only [p]; field_simp [hJ_cast_pos.ne']
    exact hle_J.trans (hpJ ▸ hJ_fac)
  -- Step 3: Bound the tail product over `S₂` via `1 + u ≤ exp u` by `X ^ (δ / 2)`.
  have hS₂_bound : (∏ j ∈ S₂, (1 + a j * Real.log X)) ≤ X ^ (δ / 2) := by
    have hdisj : Disjoint (Finset.range J) S₂ :=
      Finset.disjoint_left.mpr fun j hj1 hj2 ↦
        (Finset.mem_filter.mp hj2).2 (Finset.mem_range.mp hj1)
    have hsum_S₂ : ∑ j ∈ S₂, a j ≤ δ / 2 := by
      have hunion := ha.sum_le_tsum (Finset.range J ∪ S₂) fun j _ ↦ ha0 j
      rw [Finset.sum_union hdisj] at hunion; linarith
    calc ∏ j ∈ S₂, (1 + a j * Real.log X)
        ≤ ∏ j ∈ S₂, Real.exp (a j * Real.log X) := by
          gcongr with j _
          · intro i _; have := mul_nonneg (ha0 i) hlogX_nn; linarith
          · linarith [Real.add_one_le_exp (a j * Real.log X)]
      _ = Real.exp ((∑ j ∈ S₂, a j) * Real.log X) := by
          rw [← Real.exp_sum, Finset.sum_mul]
      _ ≤ Real.exp ((δ / 2) * Real.log X) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hsum_S₂ hlogX_nn)
      _ = X ^ (δ / 2) := by rw [Real.rpow_def_of_pos hX_pos, mul_comm]
  -- Step 4: Combine the head and tail bounds.
  rw [(Finset.prod_filter_mul_prod_filter_not (Finset.range d) (· < J) _).symm]
  have hC_pos : 0 < C := Finset.prod_pos fun j _ ↦ by have := ha0 j; positivity
  calc (∏ j ∈ S₁, (1 + a j * Real.log X)) * (∏ j ∈ S₂, (1 + a j * Real.log X))
      ≤ (C * X ^ (δ / 2)) * X ^ (δ / 2) :=
        mul_le_mul hS₁_bound hS₂_bound
          (Finset.prod_nonneg fun j _ ↦ by have := mul_nonneg (ha0 j) hlogX_nn; linarith)
          (by positivity)
    _ = C * X ^ δ := by rw [mul_assoc, ← Real.rpow_add hX_pos, add_halves]

end QMC
