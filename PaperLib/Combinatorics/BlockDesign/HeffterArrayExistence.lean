module

public import PaperLib.Combinatorics.BlockDesign.HeffterArray

import PaperLib.Combinatorics.BlockDesign.HeffterPentadiagonal
import PaperLib.Combinatorics.BlockDesign.HeffterTridiagonal
import PaperLib.Combinatorics.BlockDesign.ShiftableHeffter

/-!
# Existence Spectrum of Square Integer and Shiftable Heffter Arrays

Complete existence spectrum for square integer Heffter arrays $H(n; k)$
(`BlockDesign.IsIntegerHeffterArray`) and shiftable square integer Heffter arrays
(`BlockDesign.IsShiftableHeffterArray`):

1. **Dinitz–Wanless Existence Theorem for Square Integer Heffter Arrays** (Dinitz–Wanless 2017,
   completing Archdeacon–Dinitz–Donovan–Yazıcı 2015):
   - `BlockDesign.exists_isIntegerHeffterArray`: a square integer Heffter array $H(n; k)$ exists
     whenever `3 ≤ k`, `k ≤ n`, and `4 ∣ n * k ∨ (n * k) % 4 = 3`.
   - `BlockDesign.exists_isIntegerHeffterArray_iff`: complete characterization
     `3 ≤ k ∧ k ≤ n ∧ (4 ∣ n * k ∨ (n * k) % 4 = 3)`.
2. **Archdeacon–Dinitz–Donovan–Yazıcı Existence Theorem for Shiftable Heffter Arrays** (2015):
   - `BlockDesign.exists_isShiftableHeffterArray`: a shiftable square integer Heffter array
     $H(n; k)$ exists whenever `4 ≤ k`, `k ≤ n`, `Even k`, and `4 ∣ n * k`.
   - `BlockDesign.exists_isShiftableHeffterArray_iff`: complete characterization
     `(∃ A, IsShiftableHeffterArray n k A) ↔ 4 ≤ k ∧ k ≤ n ∧ Even k ∧ 4 ∣ n * k`.
3. **Degree-`2` Resolvable Space Spectrum, Base Cases, and Hypothesis Sharpness**:
   - `BlockDesign.exists_resolvableSpace_intHalfSet_two_iff` and
     `BlockDesign.exists_shiftable_resolvableSpace_intHalfSet_two_iff`: equivalent parameter spectra
     for degree-`2` zero-sum resolvable `(n * k, k; 2)` spaces on integer half-sets.
   - Base-case witnesses at `(4, 3)` and `(4, 4)` and individual hypothesis-sharpness nonexistence
     theorems at `(3, 3)`, `(4, 2)`, `(3, 4)`, `(4, 3)` (shiftable), and `(7, 6)`.

## Main declarations

- `BlockDesign.exists_isIntegerHeffterArray`: Dinitz–Wanless square integer Heffter array existence
  theorem.
- `BlockDesign.exists_isShiftableHeffterArray`: Archdeacon–Dinitz–Donovan–Yazıcı shiftable square
  integer Heffter array existence theorem.
- `BlockDesign.exists_isIntegerHeffterArray_iff`, `BlockDesign.exists_isShiftableHeffterArray_iff`:
  complete necessary and sufficient parameter characterizations.
- `BlockDesign.exists_resolvableSpace_intHalfSet_two_iff`,
  `BlockDesign.exists_shiftable_resolvableSpace_intHalfSet_two_iff`: equivalent degree-`2` zero-sum
  resolvable space characterizations on integer half-sets.
- `BlockDesign.exists_isIntegerHeffterArray_four_three_and_shiftable_four_four`,
  `BlockDesign.not_exists_isIntegerHeffterArray_three_three`,
  `BlockDesign.not_exists_isIntegerHeffterArray_four_two`,
  `BlockDesign.not_exists_isIntegerHeffterArray_three_four`,
  `BlockDesign.not_exists_isShiftableHeffterArray_four_two`,
  `BlockDesign.not_exists_isShiftableHeffterArray_three_four`,
  `BlockDesign.not_exists_isShiftableHeffterArray_four_three`,
  `BlockDesign.not_exists_isShiftableHeffterArray_seven_six`: base cases and hypothesis-sharpness
  obstructions.

## References

* Marco Buratti, Anita Pasotti, *Shiftable Heffter spaces*, arXiv:2412.15685 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace BlockDesign

/-! ### Section 1: Existence Theorems for Square Integer and Shiftable Heffter Arrays -/

/-- **Existence of Square Integer Heffter Arrays** (J. H. Dinitz and I. M. Wanless, "The existence
of square integer Heffter arrays", *Ars Mathematica Contemporanea* **13** (2017), 81–93,
Theorem 1.1; completing D. S. Archdeacon, J. H. Dinitz, D. M. Donovan, and E. Ş. Yazıcı, "Square
integer Heffter arrays with empty cells", *Designs, Codes and Cryptography* **77** (2015),
409–426): a square integer Heffter array $H(n; k)$ exists whenever `3 ≤ k`, `k ≤ n`, and
`4 ∣ n * k ∨ (n * k) % 4 = 3`. -/
theorem exists_isIntegerHeffterArray {n k : ℕ}
    (hk : 3 ≤ k) (hkn : k ≤ n) (hmod : 4 ∣ n * k ∨ (n * k) % 4 = 3) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsIntegerHeffterArray n k A := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod] at hmod
  have hrem : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  rcases hrem with hk0 | hk1 | hk2 | hk3
  · obtain ⟨A, hA⟩ :=
      exists_isShiftableHeffterArray_of_four_dvd (by omega) hkn (Nat.dvd_of_mod_eq_zero hk0)
    exact ⟨A, hA.isIntegerHeffterArray⟩
  · rw [hk1] at hmod
    exact exists_isIntegerHeffterArray_one_mod_four (by omega) hkn hk1 (by omega)
  · rw [hk2] at hmod
    obtain ⟨A, hA⟩ :=
      exists_isShiftableHeffterArray_even_two_mod_four (by omega) hkn ⟨n / 2, by omega⟩ hk2
    exact ⟨A, hA.isIntegerHeffterArray⟩
  · rw [hk3] at hmod
    exact exists_isIntegerHeffterArray_three_mod_four hk hkn hk3 (by omega)

/-- **Existence of Shiftable Square Integer Heffter Arrays** (D. S. Archdeacon, J. H. Dinitz,
D. M. Donovan, and E. Ş. Yazıcı, "Square integer Heffter arrays with empty cells", *Designs, Codes
and Cryptography* **77** (2015), 409–426, Theorem 1.2; see also J. H. Dinitz and I. M. Wanless,
*Ars Mathematica Contemporanea* **13** (2017), 81–93, Section 1): a shiftable square integer
Heffter array $H(n; k)$ exists whenever `4 ≤ k`, `k ≤ n`, `Even k`, and `4 ∣ n * k`. -/
theorem exists_isShiftableHeffterArray {n k : ℕ}
    (hk : 4 ≤ k) (hkn : k ≤ n) (heven : Even k) (hmod : 4 ∣ n * k) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsShiftableHeffterArray n k A := by
  by_cases hdvd : 4 ∣ k
  · exact exists_isShiftableHeffterArray_of_four_dvd hk hkn hdvd
  · rcases heven with ⟨m, rfl⟩
    have hk2 : (m + m) % 4 = 2 := by omega
    rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, hk2] at hmod
    exact exists_isShiftableHeffterArray_even_two_mod_four (by omega) hkn ⟨n / 2, by omega⟩ hk2

/-! ### Section 2: Necessary and Sufficient Spectrum Characterizations -/

/-- Complete existence characterization for square integer Heffter arrays $H(n; k)$
(Dinitz–Wanless 2017): an $H(n; k)$ exists if and only if `3 ≤ k`, `k ≤ n`, and
`4 ∣ n * k ∨ (n * k) % 4 = 3`. -/
theorem exists_isIntegerHeffterArray_iff (n k : ℕ) :
    (∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsIntegerHeffterArray n k A) ↔
      3 ≤ k ∧ k ≤ n ∧ (4 ∣ n * k ∨ (n * k) % 4 = 3) := by
  refine ⟨?_, fun ⟨hk, hkn, hmod⟩ ↦ exists_isIntegerHeffterArray hk hkn hmod⟩
  rintro ⟨A, hA⟩
  exact ⟨hA.three_le_k, hA.k_le_n, hA.mod_four⟩

/-- Complete existence characterization for shiftable square integer Heffter arrays $H(n; k)$
(Archdeacon–Dinitz–Donovan–Yazıcı 2015): a shiftable $H(n; k)$ exists if and only if `4 ≤ k`,
`k ≤ n`, `Even k`, and `4 ∣ n * k`. -/
theorem exists_isShiftableHeffterArray_iff (n k : ℕ) :
    (∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsShiftableHeffterArray n k A) ↔
      4 ≤ k ∧ k ≤ n ∧ Even k ∧ 4 ∣ n * k := by
  refine ⟨?_, fun ⟨hk, hkn, heven, hmod⟩ ↦ exists_isShiftableHeffterArray hk hkn heven hmod⟩
  rintro ⟨A, hA⟩
  exact ⟨hA.four_le_k, hA.isIntegerHeffterArray.k_le_n, hA.even_k, hA.four_dvd_mul⟩

/-- Complete existence spectrum for degree-`2` zero-sum resolvable `(n * k, k; 2)` spaces on
integer half-sets of `[-n*k, n*k]`. -/
theorem exists_resolvableSpace_intHalfSet_two_iff (n k : ℕ) :
    (∃ (V : Finset ℤ) (classes : Fin 2 → Finset (Finset ℤ)),
      IsIntHalfSet (n * k) V ∧ IsResolvableSpace V (n * k) k 2 classes ∧
        ∀ idx : Fin 2, Finset.IsZeroSumBlocks (classes idx)) ↔
      3 ≤ k ∧ k ≤ n ∧ (4 ∣ n * k ∨ (n * k) % 4 = 3) := by
  rw [← exists_isIntegerHeffterArray_iff_exists_resolvableSpace, exists_isIntegerHeffterArray_iff]

/-- Complete existence spectrum for degree-`2` zero-sum resolvable `(n * k, k; 2)` spaces on
integer half-sets of `[-n*k, n*k]` with even `k` and `k / 2` positive elements per block. -/
theorem exists_shiftable_resolvableSpace_intHalfSet_two_iff (n k : ℕ) :
    (∃ (V : Finset ℤ) (classes : Fin 2 → Finset (Finset ℤ)),
      IsIntHalfSet (n * k) V ∧ IsResolvableSpace V (n * k) k 2 classes ∧
        (∀ idx : Fin 2, Finset.IsZeroSumBlocks (classes idx)) ∧
        Even k ∧ ∀ idx : Fin 2, ∀ B ∈ classes idx, #(B.filter (0 < ·)) = k / 2) ↔
      4 ≤ k ∧ k ≤ n ∧ Even k ∧ 4 ∣ n * k := by
  rw [← exists_isShiftableHeffterArray_iff_exists_resolvableSpace,
    exists_isShiftableHeffterArray_iff]

/-! ### Section 3: Base Cases and Hypothesis-Sharpness Obstructions -/

/-- Base-case existence witness: a square integer Heffter array $H(4; 3)$ and a shiftable square
integer Heffter array $H(4; 4)$ both exist. -/
theorem exists_isIntegerHeffterArray_four_three_and_shiftable_four_four :
    (∃ A : Matrix (Fin 4) (Fin 4) (Option ℤ), IsIntegerHeffterArray 4 3 A) ∧
      (∃ A : Matrix (Fin 4) (Fin 4) (Option ℤ), IsShiftableHeffterArray 4 4 A) :=
  ⟨exists_isIntegerHeffterArray_four_three, exists_isShiftableHeffterArray_four_four⟩

/-- Sharpness of the congruence hypothesis `4 ∣ n * k ∨ (n * k) % 4 = 3` in
`BlockDesign.exists_isIntegerHeffterArray`: at `(n, k) = (3, 3)`, both `3 ≤ k` and `k ≤ n` hold,
yet no square integer Heffter array $H(3; 3)$ exists because `3 * 3 = 9 ≡ 1 (mod 4)`. -/
theorem not_exists_isIntegerHeffterArray_three_three :
    ¬ ∃ A : Matrix (Fin 3) (Fin 3) (Option ℤ), IsIntegerHeffterArray 3 3 A := by
  rintro ⟨A, hA⟩
  have hmod := hA.mod_four
  omega

/-- Sharpness of the lower weight bound `3 ≤ k` in `BlockDesign.exists_isIntegerHeffterArray`: at
`(n, k) = (4, 2)`, both `k ≤ n` and `4 ∣ n * k` hold, yet no square integer Heffter array $H(4; 2)$
exists. -/
theorem not_exists_isIntegerHeffterArray_four_two :
    ¬ ∃ A : Matrix (Fin 4) (Fin 4) (Option ℤ), IsIntegerHeffterArray 4 2 A := by
  rintro ⟨A, hA⟩
  have hk := hA.three_le_k
  omega

/-- Sharpness of the dimension bound `k ≤ n` in `BlockDesign.exists_isIntegerHeffterArray`: at
`(n, k) = (3, 4)`, both `3 ≤ k` and `4 ∣ n * k` hold, yet no square integer Heffter array $H(3; 4)$
exists. -/
theorem not_exists_isIntegerHeffterArray_three_four :
    ¬ ∃ A : Matrix (Fin 3) (Fin 3) (Option ℤ), IsIntegerHeffterArray 3 4 A := by
  rintro ⟨A, hA⟩
  have hkn := hA.k_le_n
  omega

/-- Sharpness of the lower weight bound `4 ≤ k` in `BlockDesign.exists_isShiftableHeffterArray`: at
`(n, k) = (4, 2)`, `k ≤ n`, `Even k`, and `4 ∣ n * k` all hold, yet no shiftable $H(4; 2)$ exists.
-/
theorem not_exists_isShiftableHeffterArray_four_two :
    ¬ ∃ A : Matrix (Fin 4) (Fin 4) (Option ℤ), IsShiftableHeffterArray 4 2 A := by
  rintro ⟨A, hA⟩
  have hk := hA.four_le_k
  omega

/-- Sharpness of the dimension bound `k ≤ n` in `BlockDesign.exists_isShiftableHeffterArray`: at
`(n, k) = (3, 4)`, `4 ≤ k`, `Even k`, and `4 ∣ n * k` all hold, yet no shiftable $H(3; 4)$ exists.
-/
theorem not_exists_isShiftableHeffterArray_three_four :
    ¬ ∃ A : Matrix (Fin 3) (Fin 3) (Option ℤ), IsShiftableHeffterArray 3 4 A := by
  rintro ⟨A, hA⟩
  have hkn := hA.isIntegerHeffterArray.k_le_n
  omega

/-- Sharpness of the parity hypothesis `Even k` in `BlockDesign.exists_isShiftableHeffterArray`: at
`(n, k) = (4, 3)`, `3 ≤ k`, `k ≤ n`, and `4 ∣ n * k` hold (and a non-shiftable $H(4; 3)$ exists),
yet no shiftable $H(4; 3)$ exists. -/
theorem not_exists_isShiftableHeffterArray_four_three :
    ¬ ∃ A : Matrix (Fin 4) (Fin 4) (Option ℤ), IsShiftableHeffterArray 4 3 A := by
  rintro ⟨A, hA⟩
  rcases hA.even_k with ⟨m, hm⟩
  omega

/-- Sharpness of the divisibility hypothesis `4 ∣ n * k` in
`BlockDesign.exists_isShiftableHeffterArray`: at `(n, k) = (7, 6)`, `4 ≤ k`, `k ≤ n`, and `Even k`
all hold, yet no shiftable $H(7; 6)$ exists because `7 * 6 = 42` is not divisible by `4`. -/
theorem not_exists_isShiftableHeffterArray_seven_six :
    ¬ ∃ A : Matrix (Fin 7) (Fin 7) (Option ℤ), IsShiftableHeffterArray 7 6 A := by
  rintro ⟨A, hA⟩
  have hdvd := hA.four_dvd_mul
  omega

end BlockDesign
