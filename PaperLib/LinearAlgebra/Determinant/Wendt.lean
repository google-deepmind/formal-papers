/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.LinearAlgebra.Matrix.CirculantSpectral
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Wendt's Circulant Determinant and Lehmer's Theorem

For `m : ℕ`, **Wendt's determinant** `Matrix.wendtDet m` is the determinant of the `m × m`
row-circulant integer matrix whose first row has `j`-th entry `(Nat.choose m j : ℤ)`, so that
entry `(i, j)` equals `Nat.choose m ((j - i : Fin m) : ℕ)`.

Applying the spectral factorization of row-circulant determinants
(`Matrix.algebraMap_det_rowCirculant_eq_prod_aeval`) at any primitive `m`-th root of unity `ζ` in
an integral domain `L` and summing the binomial polynomial `∑ k < m, (m.choose k) * z^k` into
`(1 + z)^m - 1` yields the product formula
`((wendtDet m : ℤ) : L) = ∏ j : Fin m, ((1 + ζ ^ (j : ℕ)) ^ m - 1)`
(`Matrix.wendtDet_eq_prod_roots_of_unity`) and its complex specialization
`Matrix.wendtDet_eq_prod_exp`.

Over `ℂ`, a factor `(1 + z)^m - 1` vanishes precisely when both `z` and `1 + z` lie on the unit
circle (for `1 ≤ m`), forcing `z` to be a primitive cube root of unity (`z^2 + z + 1 = 0`) and
`(1 + z)^3 = -1`, whence `(1 + z)^m = 1` holds if and only if `6 ∣ m`. This yields Lehmer's
vanishing criterion `Matrix.wendtDet m = 0 ↔ 6 ∣ m` for all `1 ≤ m`
(`Matrix.wendtDet_eq_zero_iff_six_dvd`), along with low-order evaluations.

## Main declarations

* `Matrix.wendtDet`, `Matrix.wendtDet_def`: definition and unfolding of Wendt's determinant.
* `Matrix.wendtDet_zero`, `Matrix.wendtDet_one`, `Matrix.wendtDet_two`, `Matrix.wendtDet_three`:
  explicit low-order evaluations `1`, `1`, `-3`, `28`.
* `Matrix.wendtDet_eq_prod_roots_of_unity`: product formula over an integral domain with a
  primitive `m`-th root of unity.
* `Matrix.wendtDet_eq_prod_exp`: complex spectral product formula at `exp (2 * π * I / m)`.
* `Matrix.wendtDet_eq_zero_iff_six_dvd`: Lehmer's criterion `wendtDet m = 0 ↔ 6 ∣ m` for `1 ≤ m`.
* `Matrix.wendtDet_six`, `Matrix.wendtDet_four_ne_zero`: vanishing at `m = 6` and nonvanishing
  at `m = 4`.

## References

* Joshua Cooper, Zhibin Du, *Note on the Spectra of Steiner Distance Hypermatrices*,
  arXiv:2403.02287 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace Matrix

/-! ### Definition and low-order evaluations -/

/-- Wendt's `m × m` circulant determinant, defined as the determinant of the row-circulant
integer matrix whose first row has `j`-th entry `(Nat.choose m j : ℤ)`. -/
def wendtDet (m : ℕ) : ℤ :=
  (Matrix.rowCirculant fun j : Fin m ↦ (Nat.choose m (j : ℕ) : ℤ)).det

/-- Definitional unfolding of `Matrix.wendtDet`. -/
theorem wendtDet_def (m : ℕ) :
    wendtDet m = (Matrix.rowCirculant fun j : Fin m ↦ (Nat.choose m (j : ℕ) : ℤ)).det := by
  rfl

/-- The `0 × 0` Wendt determinant equals `1`. -/
@[simp, grind =]
theorem wendtDet_zero : wendtDet 0 = 1 := by
  rw [wendtDet_def, Matrix.det_fin_zero]

/-- The `1 × 1` Wendt determinant equals `1`. -/
@[simp, grind =]
theorem wendtDet_one : wendtDet 1 = 1 := by
  rw [wendtDet_def, Matrix.det_unique]
  simp [rowCirculant_apply]

/-- The `2 × 2` Wendt determinant equals `-3`. -/
theorem wendtDet_two : wendtDet 2 = -3 := by
  rw [wendtDet_def, Matrix.det_fin_two]
  simp only [rowCirculant_apply]
  decide

/-- The `3 × 3` Wendt determinant equals `28`. -/
theorem wendtDet_three : wendtDet 3 = 28 := by
  rw [wendtDet_def, Matrix.det_fin_three]
  simp only [rowCirculant_apply]
  decide

/-! ### Spectral factorization over roots of unity -/

/-- Over any integral domain `L` containing a primitive `m`-th root of unity `ζ` (`1 ≤ m`),
Wendt's determinant factors as `∏ j : Fin m, ((1 + ζ ^ (j : ℕ)) ^ m - 1)`. -/
theorem wendtDet_eq_prod_roots_of_unity {m : ℕ} (hm : 1 ≤ m) {L : Type*} [CommRing L]
    [IsDomain L] {ζ : L} (hζ : IsPrimitiveRoot ζ m) :
    ((wendtDet m : ℤ) : L) = ∏ j : Fin m, ((1 + ζ ^ (j : ℕ)) ^ m - 1) := by
  cases m with
  | zero => simp at hm
  | succ n =>
    let a : Fin (n + 1) → ℤ := fun j ↦ (Nat.choose (n + 1) (j : ℕ) : ℤ)
    have hspec :=
      Matrix.algebraMap_det_rowCirculant_eq_prod_aeval (K := ℤ) (L := L) hζ a
    rw [← wendtDet_def, eq_intCast] at hspec
    rw [hspec]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [aeval_circulantPoly]
    have hz : (ζ ^ (j : ℕ)) ^ (n + 1) = 1 := by
      rw [← pow_mul, mul_comm (j : ℕ) (n + 1), pow_mul, hζ.pow_eq_one, one_pow]
    have hpow : (1 + ζ ^ (j : ℕ)) ^ (n + 1) =
        (∑ k : Fin (n + 1), algebraMap ℤ L (a k) * (ζ ^ (j : ℕ)) ^ (k : ℕ)) + 1 := by
      rw [add_comm (1 : L), add_pow, Finset.sum_range_succ]
      simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one, hz]
      congr 1
      rw [← Fin.sum_univ_eq_sum_range
        (fun k ↦ (ζ ^ (j : ℕ)) ^ k * (Nat.choose (n + 1) k : L))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [a, mul_comm]
    rw [hpow, add_sub_cancel_right]

/-- Complex spectral factorization of Wendt's determinant at `exp (2 * π * I / m)` for `1 ≤ m`. -/
theorem wendtDet_eq_prod_exp {m : ℕ} (hm : 1 ≤ m) :
    (wendtDet m : ℂ) =
      ∏ j : Fin m,
        ((1 + Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ (j : ℕ)) ^ m - 1) :=
  wendtDet_eq_prod_roots_of_unity hm (Complex.isPrimitiveRoot_exp m (by omega))

/-! ### Lehmer's vanishing criterion -/

private lemma exists_one_add_pow_eq_one_of_six_dvd {m : ℕ} (hm : 1 ≤ m)
    {L : Type*} [CommRing L] [IsDomain L] {ζ : L} (hζ : IsPrimitiveRoot ζ m) (h6 : 6 ∣ m) :
    ∃ j : Fin m, (1 + ζ ^ (j : ℕ)) ^ m = 1 := by
  obtain ⟨q, hmq⟩ := h6
  have hq : 1 ≤ q := by omega
  refine ⟨⟨2 * q, by omega⟩, ?_⟩
  set z : L := ζ ^ (2 * q)
  have hz3 : z ^ 3 = 1 := by
    dsimp only [z]
    rw [← pow_mul, show 2 * q * 3 = m by omega, hζ.pow_eq_one]
  have hzne : z ≠ 1 :=
    hζ.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have hquad : z ^ 2 + z + 1 = 0 := by
    have hmul : (z - 1) * (z ^ 2 + z + 1) = 0 := by
      calc (z - 1) * (z ^ 2 + z + 1) = z ^ 3 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hz3
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hzne)
  have h1z : 1 + z = -z ^ 2 := by
    rw [← sub_eq_zero]
    calc 1 + z - (-z ^ 2) = z ^ 2 + z + 1 := by ring
      _ = 0 := hquad
  have hpow6 : (1 + z) ^ 6 = 1 := by
    rw [h1z]
    calc (-z ^ 2) ^ 6 = (z ^ 3) ^ 4 := by ring
      _ = 1 ^ 4 := by rw [hz3]
      _ = 1 := one_pow 4
  calc (1 + ζ ^ (⟨2 * q, by omega⟩ : Fin m).val) ^ m
      = (1 + z) ^ (6 * q) := by simp only [z]; rw [hmq]
    _ = ((1 + z) ^ 6) ^ q := pow_mul (1 + z) 6 q
    _ = 1 ^ q := by rw [hpow6]
    _ = 1 := one_pow q

private lemma complex_cube_root_of_norm_eq_one_and_one_add_pow {m : ℕ} (hm : 1 ≤ m)
    {z : ℂ} (hz_norm : ‖z‖ = 1) (h1z_pow : (1 + z) ^ m = 1) :
    z ^ 2 + z + 1 = 0 ∧ z ^ 3 = 1 ∧ z ≠ 1 := by
  have h1z_norm_pow : ‖1 + z‖ ^ m = 1 := by
    rw [← norm_pow, h1z_pow, norm_one]
  have h1z_norm : ‖1 + z‖ = 1 :=
    (pow_eq_one_iff_of_nonneg (norm_nonneg (1 + z)) (by omega)).mp h1z_norm_pow
  have hnsq_z : z.re * z.re + z.im * z.im = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz_norm, one_pow, Complex.normSq_apply] at h
    exact h
  have hnsq_1z : (1 + z.re) * (1 + z.re) + z.im * z.im = 1 := by
    have h := Complex.normSq_eq_norm_sq (1 + z)
    rw [h1z_norm, one_pow, Complex.normSq_apply] at h
    simpa using h
  have hre : z.re = -1 / 2 := by linarith
  have him : z.im * z.im = 3 / 4 := by nlinarith
  have hquad : z ^ 2 + z + 1 = 0 := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.one_re, Complex.zero_re, sq, Complex.mul_re]
      rw [hre, him]
      norm_num
    · simp only [Complex.add_im, Complex.one_im, Complex.zero_im, sq, Complex.mul_im]
      rw [hre]
      ring
  have hz3 : z ^ 3 = 1 := by
    rw [← sub_eq_zero]
    calc z ^ 3 - 1 = (z - 1) * (z ^ 2 + z + 1) := by ring
      _ = 0 := by rw [hquad, mul_zero]
  have hzne : z ≠ 1 := by
    intro h
    have h1 : z.re = 1 := by rw [h]; simp
    linarith
  exact ⟨hquad, hz3, hzne⟩

private lemma six_dvd_of_one_add_pow_eq_one {m : ℕ} (hm : 1 ≤ m)
    {ζ : ℂ} (hζ : IsPrimitiveRoot ζ m) {j : Fin m} (hj : (1 + ζ ^ (j : ℕ)) ^ m = 1) :
    6 ∣ m := by
  set z : ℂ := ζ ^ (j : ℕ)
  have hz_norm : ‖z‖ = 1 := by
    dsimp only [z]
    rw [norm_pow, hζ.norm'_eq_one (by omega), one_pow]
  obtain ⟨hquad, hz3, hzne⟩ :=
    complex_cube_root_of_norm_eq_one_and_one_add_pow hm hz_norm hj
  have hzm : z ^ m = 1 := by
    dsimp only [z]
    rw [← pow_mul, mul_comm (j : ℕ) m, pow_mul, hζ.pow_eq_one, one_pow]
  have hord_dvd3 : orderOf z ∣ 3 := orderOf_dvd_iff_pow_eq_one.mpr hz3
  have hord_dvdm : orderOf z ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hzm
  have hord_ne1 : orderOf z ≠ 1 := mt orderOf_eq_one_iff.mp hzne
  have hord_eq3 : orderOf z = 3 :=
    ((Nat.dvd_prime Nat.prime_three).mp hord_dvd3).resolve_left hord_ne1
  have h3m : 3 ∣ m := hord_eq3 ▸ hord_dvdm
  obtain ⟨q, hmq⟩ := h3m
  have h1z3 : (1 + z) ^ 3 = -1 := by
    have h1z : 1 + z = -z ^ 2 := by
      rw [← sub_eq_zero]
      calc 1 + z - (-z ^ 2) = z ^ 2 + z + 1 := by ring
        _ = 0 := hquad
    rw [h1z]
    calc (-z ^ 2) ^ 3 = -(z ^ 3) ^ 2 := by ring
      _ = -(1 : ℂ) ^ 2 := by rw [hz3]
      _ = -1 := by norm_num
  have hneg1_pow : (-1 : ℂ) ^ q = 1 := by
    calc (-1 : ℂ) ^ q = ((1 + z) ^ 3) ^ q := by rw [h1z3]
      _ = (1 + z) ^ (3 * q) := (pow_mul (1 + z) 3 q).symm
      _ = (1 + z) ^ m := by rw [hmq]
      _ = 1 := hj
  have hq_even : Even q := by
    rcases Nat.even_or_odd q with hev | hodd
    · exact hev
    · rw [hodd.neg_one_pow] at hneg1_pow
      norm_num at hneg1_pow
  obtain ⟨k, hk⟩ := hq_even
  exact ⟨k, by omega⟩

/-- **Lehmer's theorem**: for every `1 ≤ m`, Wendt's `m × m` circulant determinant vanishes if
and only if `6 ∣ m`. -/
theorem wendtDet_eq_zero_iff_six_dvd {m : ℕ} (hm : 1 ≤ m) : wendtDet m = 0 ↔ 6 ∣ m := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / (m : ℂ))
  have hζ : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  rw [← Int.cast_eq_zero (α := ℂ), wendtDet_eq_prod_exp hm, Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, sub_eq_zero]
  constructor
  · rintro ⟨j, hj⟩
    exact six_dvd_of_one_add_pow_eq_one hm hζ hj
  · exact exists_one_add_pow_eq_one_of_six_dvd hm hζ

/-- Wendt's `6 × 6` circulant determinant vanishes. -/
theorem wendtDet_six : wendtDet 6 = 0 :=
  (wendtDet_eq_zero_iff_six_dvd (by omega)).mpr dvd_rfl

/-- Wendt's `4 × 4` circulant determinant is nonzero. -/
theorem wendtDet_four_ne_zero : wendtDet 4 ≠ 0 :=
  (wendtDet_eq_zero_iff_six_dvd (by omega)).not.mpr (by decide)

end Matrix
