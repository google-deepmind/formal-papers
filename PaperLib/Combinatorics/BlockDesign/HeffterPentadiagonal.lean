module

public import PaperLib.Combinatorics.BlockDesign.ShiftableHeffter

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Five-Diagonal Integer Heffter Arrays and the `k ≡ 1 (mod 4)` Spectrum

Explicit five-diagonal constructions of square integer Heffter arrays $H(n; 5)$ for all `n ≥ 7`
with `n % 4 = 0 ∨ n % 4 = 3`, together with `4`-diagonal shiftable superposition across disjoint
empty pairs of consecutive cyclic diagonals covering the entire `k ≡ 1 (mod 4)` existence family
(Dinitz–Wanless 2017, Theorems 3.2, 3.3, 4.2, and 4.3):

1. **Odd Order Base Family (`n = 4q + 3`, `q ≥ 1`)**:
   - `BlockDesign.exists_isIntegerHeffterArray_five_diags_three_mod_four`: constructs an
     `H(4q + 3; 5)` supported on cyclic diagonals `{0, 1, 2q + 1, 2q + 2, 4q + 2}`.
2. **Even Order Base Family (`n = 4q`, `q ≥ 2`)**:
   - `BlockDesign.exists_isIntegerHeffterArray_five_diags_zero_mod_four`: constructs an `H(4q; 5)`
     supported on cyclic diagonals `{0, 1, 2, 2q, 2q + 1}`.
3. **Complete `k ≡ 1 (mod 4)` Family**:
   - `BlockDesign.exists_isIntegerHeffterArray_one_mod_four`: inserts `s` disjoint shiftable
     `H(n; 4)` blocks from `BlockDesign.exists_isShiftableHeffterArray_pair_diags` into the two
     complementary diagonal gaps to construct an `H(n; k)` whenever `5 ≤ k ≤ n`, `k % 4 = 1`, and
     `n % 4 = 0 ∨ n % 4 = 3`.

## Main declarations

- `BlockDesign.exists_isIntegerHeffterArray_five_diags_three_mod_four`: five-diagonal
  `H(4q + 3; 5)` for `q ≥ 1`.
- `BlockDesign.exists_isIntegerHeffterArray_five_diags_zero_mod_four`: five-diagonal `H(4q; 5)`
  for `q ≥ 2`.
- `BlockDesign.exists_isIntegerHeffterArray_one_mod_four`: existence of `H(n; k)` for `5 ≤ k ≤ n`,
  `k % 4 = 1`, and `n % 4 = 0 ∨ n % 4 = 3`.

## References

* Marco Buratti, Anita Pasotti, *Shiftable Heffter spaces*, arXiv:2412.15685 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace BlockDesign

/-! ### Section 1: Five-Diagonal `H(4q + 3; 5)` (`q ≥ 1`) -/

section ThreeModFourOrder

private def pentaOddF0 (q i : ℕ) : ℤ :=
  if i = 0 then (4 * q + 2 : ℤ)
  else if i ≤ 2 * q then -((4 * q + 2 - i : ℤ))
  else if i = 2 * q + 1 then -((4 * q + 3 : ℤ))
  else if i ≤ 4 * q then (4 * q + 2 - i : ℤ)
  else if i = 4 * q + 1 then -((2 * q + 1 : ℤ))
  else 1

private def pentaOddF1 (q i : ℕ) : ℤ :=
  if i = 0 then (20 * q + 13 : ℤ)
  else if i ≤ 2 * q then
    if i % 2 = 1 then (16 * q + 12 - (i - 1) / 2 : ℤ) else (20 * q + 12 - (i - 2) / 2 : ℤ)
  else if i ≤ 4 * q then
    if i % 2 = 1 then (17 * q + 13 + (i - (2 * q + 1)) / 2 : ℤ)
    else (13 * q + 13 + (i - (2 * q + 2)) / 2 : ℤ)
  else if i = 4 * q + 1 then (20 * q + 15 : ℤ)
  else (12 * q + 11 : ℤ)

private def pentaOddF2 (q i : ℕ) : ℤ :=
  if i = 0 then (8 * q + 8 : ℤ)
  else if i ≤ 2 * q then (12 * q + 10 - 2 * i : ℤ)
  else if i = 2 * q + 1 then (8 * q + 7 : ℤ)
  else (2 * i : ℤ)

private def pentaOddF3 (q i : ℕ) : ℤ :=
  if i ≤ 2 * q then -((12 * q + 9 - 2 * i : ℤ))
  else if i = 2 * q + 1 then -((8 * q + 5 : ℤ))
  else if i ≤ 4 * q + 1 then -((2 * i + 1 : ℤ))
  else -((8 * q + 6 : ℤ))

private def pentaOddF4 (q i : ℕ) : ℤ :=
  -(pentaOddF0 q i + pentaOddF1 q i + pentaOddF2 q i + pentaOddF3 q i)

private lemma pentaOddF4_eq {q i : ℕ} (hq : 1 ≤ q) (hi : i < 4 * q + 3) :
    pentaOddF4 q i =
      if i = 0 then -((20 * q + 14 : ℤ))
      else if i = 1 then -((12 * q + 12 : ℤ))
      else if i ≤ 2 * q + 1 then
        if i % 2 = 0 then -((16 * q + 13 + (i - 2) / 2 : ℤ))
        else -((12 * q + 13 + (i - 3) / 2 : ℤ))
      else if i ≤ 4 * q + 1 then
        if i % 2 = 0 then -((15 * q + 12 - (i - (2 * q + 2)) / 2 : ℤ))
        else -((19 * q + 12 - (i - (2 * q + 3)) / 2 : ℤ))
      else -((12 * q + 10 : ℤ)) := by
  have s023 : pentaOddF0 q i + pentaOddF2 q i + pentaOddF3 q i =
      if i = 0 then 1
      else if i ≤ 2 * q then -((4 * q + 1 - i : ℤ))
      else if i = 2 * q + 1 then -((4 * q + 1 : ℤ))
      else if i ≤ 4 * q then (4 * q + 1 - i : ℤ)
      else if i = 4 * q + 1 then -((2 * q + 2 : ℤ))
      else -1 := by
    dsimp only [pentaOddF0, pentaOddF2, pentaOddF3]
    split_ifs <;> omega
  have hdef : pentaOddF4 q i = -(pentaOddF0 q i + pentaOddF2 q i + pentaOddF3 q i +
      pentaOddF1 q i) := by
    dsimp only [pentaOddF4]; ring
  rw [hdef, s023]
  dsimp only [pentaOddF1]
  by_cases h0 : i = 0
  · split_ifs; omega
  · by_cases h1 : i = 1
    · split_ifs <;> omega
    · by_cases hle1 : i ≤ 2 * q
      · by_cases hp : i % 2 = 0 <;> split_ifs <;> omega
      · by_cases hh1 : i = 2 * q + 1
        · split_ifs <;> omega
        · by_cases hle2 : i ≤ 4 * q
          · by_cases hp : i % 2 = 0 <;> split_ifs <;> omega
          · by_cases hn2 : i = 4 * q + 1
            · split_ifs <;> omega
            · split_ifs <;> omega

private lemma pentaOdd_col_sum_low {q j : ℕ} (hq : 1 ≤ q) (hj : j ≤ 2 * q) :
    pentaOddF0 q ((j + (4 * q + 3) - 0) % (4 * q + 3)) +
      pentaOddF1 q ((j + (4 * q + 3) - 1) % (4 * q + 3)) +
      pentaOddF2 q ((j + (4 * q + 3) - (2 * q + 1)) % (4 * q + 3)) +
      pentaOddF3 q ((j + (4 * q + 3) - (2 * q + 2)) % (4 * q + 3)) +
      pentaOddF4 q ((j + (4 * q + 3) - (4 * q + 2)) % (4 * q + 3)) = 0 := by
  have hj_lt : j < 4 * q + 3 := by omega
  rw [show (j + (4 * q + 3) - 0) % (4 * q + 3) = j by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]]
  by_cases hj0 : j = 0
  · subst hj0
    rw [show (0 + (4 * q + 3) - 1) % (4 * q + 3) = 4 * q + 2 by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega),
      show (0 + (4 * q + 3) - (2 * q + 1)) % (4 * q + 3) = 2 * q + 2 by
        rw [show 0 + (4 * q + 3) - (2 * q + 1) = 2 * q + 2 by omega]
        exact Nat.mod_eq_of_lt (by omega),
      show (0 + (4 * q + 3) - (2 * q + 2)) % (4 * q + 3) = 2 * q + 1 by
        rw [show 0 + (4 * q + 3) - (2 * q + 2) = 2 * q + 1 by omega]
        exact Nat.mod_eq_of_lt (by omega),
      show (0 + (4 * q + 3) - (4 * q + 2)) % (4 * q + 3) = 1 by
        rw [show 0 + (4 * q + 3) - (4 * q + 2) = 1 by omega]
        exact Nat.mod_eq_of_lt (by omega)]
    have v0 : pentaOddF0 q 0 = (4 * q + 2 : ℤ) := by
      dsimp only [pentaOddF0]; split_ifs <;> first | contradiction | omega
    have v1 : pentaOddF1 q (4 * q + 2) = (12 * q + 11 : ℤ) := by
      dsimp only [pentaOddF1]; split_ifs <;> first | contradiction | omega
    have v2 : pentaOddF2 q (2 * q + 2) = (4 * q + 4 : ℤ) := by
      dsimp only [pentaOddF2]; split_ifs <;> first | contradiction | omega
    have v3 : pentaOddF3 q (2 * q + 1) = -((8 * q + 5 : ℤ)) := by
      dsimp only [pentaOddF3]; split_ifs <;> first | contradiction | omega
    have v4 : pentaOddF4 q 1 = -((12 * q + 12 : ℤ)) := by
      rw [pentaOddF4_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
    rw [v0, v1, v2, v3, v4]; ring
  · rw [show (j + (4 * q + 3) - 1) % (4 * q + 3) = j - 1 by
        rw [sub_mod_of_lt (by omega) hj_lt]; split_ifs <;> omega,
      show (j + (4 * q + 3) - (4 * q + 2)) % (4 * q + 3) = j + 1 by
        rw [sub_mod_of_lt (by omega) hj_lt]; split_ifs <;> omega]
    by_cases hj1 : j = 1
    · subst hj1
      rw [show (1 + (4 * q + 3) - (2 * q + 1)) % (4 * q + 3) = 2 * q + 3 by
          rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
        show (1 + (4 * q + 3) - (2 * q + 2)) % (4 * q + 3) = 2 * q + 2 by
          rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega]
      have v0 : pentaOddF0 q 1 = -((4 * q + 1 : ℤ)) := by
        dsimp only [pentaOddF0]; split_ifs <;> first | contradiction | omega
      have v1 : pentaOddF1 q 0 = (20 * q + 13 : ℤ) := by
        dsimp only [pentaOddF1]; split_ifs <;> first | contradiction | omega
      have v2 : pentaOddF2 q (2 * q + 3) = (4 * q + 6 : ℤ) := by
        dsimp only [pentaOddF2]; split_ifs <;> first | contradiction | omega
      have v3 : pentaOddF3 q (2 * q + 2) = -((4 * q + 5 : ℤ)) := by
        dsimp only [pentaOddF3]; split_ifs <;> omega
      have v4 : pentaOddF4 q 2 = -((16 * q + 13 : ℤ)) := by
        rw [pentaOddF4_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
      rw [v0, v1, v2, v3, v4]; ring
    · rw [show (j + (4 * q + 3) - (2 * q + 1)) % (4 * q + 3) = j + 2 * q + 2 by
          rw [sub_mod_of_lt (by omega) hj_lt]; split_ifs <;> omega,
        show (j + (4 * q + 3) - (2 * q + 2)) % (4 * q + 3) = j + 2 * q + 1 by
          rw [sub_mod_of_lt (by omega) hj_lt]; split_ifs <;> omega]
      have v0 : pentaOddF0 q j = -((4 * q + 2 - j : ℤ)) := by
        dsimp only [pentaOddF0]; split_ifs; omega
      have v1 : pentaOddF1 q (j - 1) =
          if j % 2 = 0 then (16 * q + 12 - (j - 2) / 2 : ℤ)
          else (20 * q + 12 - (j - 3) / 2 : ℤ) := by
        dsimp only [pentaOddF1]; split_ifs <;> omega
      have v2 : pentaOddF2 q (j + 2 * q + 2) = (2 * j + 4 * q + 4 : ℤ) := by
        dsimp only [pentaOddF2]; split_ifs <;> first | contradiction | omega
      have v3 : pentaOddF3 q (j + 2 * q + 1) = -((2 * j + 4 * q + 3 : ℤ)) := by
        dsimp only [pentaOddF3]; split_ifs <;> omega
      have v4 : pentaOddF4 q (j + 1) =
          if j % 2 = 0 then -((12 * q + 13 + (j - 2) / 2 : ℤ))
          else -((16 * q + 13 + (j - 1) / 2 : ℤ)) := by
        rw [pentaOddF4_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
      rw [v0, v1, v2, v3, v4]; split_ifs <;> omega

private lemma pentaOdd_col_sum_mid {q j : ℕ} (hq : 1 ≤ q)
    (hj_lo : 2 * q + 3 ≤ j) (hj_hi : j ≤ 4 * q) :
    pentaOddF0 q j + pentaOddF1 q (j - 1) +
      pentaOddF2 q ((j + (4 * q + 3) - (2 * q + 1)) % (4 * q + 3)) +
      pentaOddF3 q ((j + (4 * q + 3) - (2 * q + 2)) % (4 * q + 3)) +
      pentaOddF4 q (j + 1) = 0 := by
  have hj : j < 4 * q + 3 := by omega
  rw [show (j + (4 * q + 3) - (2 * q + 1)) % (4 * q + 3) = j - (2 * q + 1) by
      rw [sub_mod_of_lt (by omega) hj]; split_ifs <;> omega,
    show (j + (4 * q + 3) - (2 * q + 2)) % (4 * q + 3) = j - (2 * q + 2) by
      rw [sub_mod_of_lt (by omega) hj]; split_ifs <;> omega]
  have v0 : pentaOddF0 q j = (4 * q + 2 - j : ℤ) := by
    dsimp only [pentaOddF0]; split_ifs <;> omega
  have v1 : pentaOddF1 q (j - 1) =
      if j % 2 = 0 then (17 * q + 13 + (j - 2 * q - 2) / 2 : ℤ)
      else (13 * q + 13 + (j - 2 * q - 3) / 2 : ℤ) := by
    dsimp only [pentaOddF1]; split_ifs <;> omega
  have v2 : pentaOddF2 q (j - (2 * q + 1)) = (16 * q + 12 - 2 * j : ℤ) := by
    dsimp only [pentaOddF2]; split_ifs <;> omega
  have v3 : pentaOddF3 q (j - (2 * q + 2)) = -((16 * q + 13 - 2 * j : ℤ)) := by
    dsimp only [pentaOddF3]; split_ifs <;> omega
  have v4 : pentaOddF4 q (j + 1) =
      if j % 2 = 0 then -((19 * q + 12 - (j - 2 * q - 2) / 2 : ℤ))
      else -((15 * q + 12 - (j - 2 * q - 1) / 2 : ℤ)) := by
    rw [pentaOddF4_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
  rw [v0, v1, v2, v3, v4]; split_ifs <;> omega

private lemma pentaOdd_col_sum_high {q j : ℕ} (hq : 1 ≤ q)
    (hj_gt : 2 * q < j) (hj : j < 4 * q + 3) :
    pentaOddF0 q ((j + (4 * q + 3) - 0) % (4 * q + 3)) +
      pentaOddF1 q ((j + (4 * q + 3) - 1) % (4 * q + 3)) +
      pentaOddF2 q ((j + (4 * q + 3) - (2 * q + 1)) % (4 * q + 3)) +
      pentaOddF3 q ((j + (4 * q + 3) - (2 * q + 2)) % (4 * q + 3)) +
      pentaOddF4 q ((j + (4 * q + 3) - (4 * q + 2)) % (4 * q + 3)) = 0 := by
  rw [show (j + (4 * q + 3) - 0) % (4 * q + 3) = j by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]]
  by_cases hjtop : j = 4 * q + 2
  · subst hjtop
    rw [show (4 * q + 2 + (4 * q + 3) - 1) % (4 * q + 3) = 4 * q + 1 by
        rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
      show (4 * q + 2 + (4 * q + 3) - (2 * q + 1)) % (4 * q + 3) = 2 * q + 1 by
        rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
      show (4 * q + 2 + (4 * q + 3) - (2 * q + 2)) % (4 * q + 3) = 2 * q by
        rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
      show (4 * q + 2 + (4 * q + 3) - (4 * q + 2)) % (4 * q + 3) = 0 by
        rw [show 4 * q + 2 + (4 * q + 3) - (4 * q + 2) = 4 * q + 3 by omega, Nat.mod_self]]
    have v0 : pentaOddF0 q (4 * q + 2) = 1 := by
      dsimp only [pentaOddF0]; split_ifs <;> first | contradiction | omega
    have v1 : pentaOddF1 q (4 * q + 1) = (20 * q + 15 : ℤ) := by
      dsimp only [pentaOddF1]; split_ifs <;> first | contradiction | omega
    have v2 : pentaOddF2 q (2 * q + 1) = (8 * q + 7 : ℤ) := by
      dsimp only [pentaOddF2]; split_ifs <;> first | contradiction | omega
    have v3 : pentaOddF3 q (2 * q) = -((8 * q + 9 : ℤ)) := by
      dsimp only [pentaOddF3]; split_ifs <;> omega
    have v4 : pentaOddF4 q 0 = -((20 * q + 14 : ℤ)) := by
      rw [pentaOddF4_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
    rw [v0, v1, v2, v3, v4]; ring
  · rw [show (j + (4 * q + 3) - 1) % (4 * q + 3) = j - 1 by
        rw [sub_mod_of_lt (by omega) hj]; split_ifs <;> omega,
      show (j + (4 * q + 3) - (4 * q + 2)) % (4 * q + 3) = j + 1 by
        rw [sub_mod_of_lt (by omega) hj]; split_ifs <;> omega]
    by_cases hjh1 : j = 2 * q + 1
    · subst hjh1
      rw [show (2 * q + 1 + (4 * q + 3) - (2 * q + 1)) % (4 * q + 3) = 0 by
          rw [show 2 * q + 1 + (4 * q + 3) - (2 * q + 1) = 4 * q + 3 by omega, Nat.mod_self],
        show (2 * q + 1 + (4 * q + 3) - (2 * q + 2)) % (4 * q + 3) = 4 * q + 2 by
          rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega]
      have v0 : pentaOddF0 q (2 * q + 1) = -((4 * q + 3 : ℤ)) := by
        dsimp only [pentaOddF0]; split_ifs <;> first | contradiction | omega
      have v1 : pentaOddF1 q (2 * q + 1 - 1) = (19 * q + 13 : ℤ) := by
        dsimp only [pentaOddF1]; split_ifs <;> omega
      have v2 : pentaOddF2 q 0 = (8 * q + 8 : ℤ) := by
        dsimp only [pentaOddF2]; split_ifs <;> first | contradiction | omega
      have v3 : pentaOddF3 q (4 * q + 2) = -((8 * q + 6 : ℤ)) := by
        dsimp only [pentaOddF3]; split_ifs <;> omega
      have v4 : pentaOddF4 q (2 * q + 1 + 1) = -((15 * q + 12 : ℤ)) := by
        rw [pentaOddF4_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
      rw [v0, v1, v2, v3, v4]; ring
    · by_cases hjh : j = 2 * q + 2
      · subst hjh
        rw [show (2 * q + 2 + (4 * q + 3) - (2 * q + 1)) % (4 * q + 3) = 1 by
            rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
          show (2 * q + 2 + (4 * q + 3) - (2 * q + 2)) % (4 * q + 3) = 0 by
            rw [show 2 * q + 2 + (4 * q + 3) - (2 * q + 2) = 4 * q + 3 by omega, Nat.mod_self]]
        have v0 : pentaOddF0 q (2 * q + 2) = (2 * q : ℤ) := by
          dsimp only [pentaOddF0]; split_ifs <;> first | contradiction | omega
        have v1 : pentaOddF1 q (2 * q + 2 - 1) = (17 * q + 13 : ℤ) := by
          dsimp only [pentaOddF1]; split_ifs <;> first | contradiction | omega
        have v2 : pentaOddF2 q 1 = (12 * q + 8 : ℤ) := by
          dsimp only [pentaOddF2]; split_ifs <;> first | contradiction | omega
        have v3 : pentaOddF3 q 0 = -((12 * q + 9 : ℤ)) := by
          dsimp only [pentaOddF3]; split_ifs <;> first | contradiction | omega
        have v4 : pentaOddF4 q (2 * q + 2 + 1) = -((19 * q + 12 : ℤ)) := by
          rw [pentaOddF4_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
        rw [v0, v1, v2, v3, v4]; ring
      · by_cases hjn2 : j = 4 * q + 1
        · subst hjn2
          rw [show (4 * q + 1 + (4 * q + 3) - (2 * q + 1)) % (4 * q + 3) = 2 * q by
              rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
            show (4 * q + 1 + (4 * q + 3) - (2 * q + 2)) % (4 * q + 3) = 2 * q - 1 by
              rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega]
          have v0 : pentaOddF0 q (4 * q + 1) = -((2 * q + 1 : ℤ)) := by
            dsimp only [pentaOddF0]; split_ifs <;> first | contradiction | omega
          have v1 : pentaOddF1 q (4 * q + 1 - 1) = (14 * q + 12 : ℤ) := by
            dsimp only [pentaOddF1]; split_ifs <;> omega
          have v2 : pentaOddF2 q (2 * q) = (8 * q + 10 : ℤ) := by
            dsimp only [pentaOddF2]; split_ifs <;> omega
          have v3 : pentaOddF3 q (2 * q - 1) = -((8 * q + 11 : ℤ)) := by
            dsimp only [pentaOddF3]; split_ifs <;> omega
          have v4 : pentaOddF4 q (4 * q + 1 + 1) = -((12 * q + 10 : ℤ)) := by
            rw [pentaOddF4_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
          rw [v0, v1, v2, v3, v4]; ring
        · exact pentaOdd_col_sum_mid hq (by omega) (by omega)

private lemma pentaOdd_surj_le {q w : ℕ} (hq : 1 ≤ q) (hw1 : 1 ≤ w)
    (hw3n : w ≤ 3 * (4 * q + 3)) :
    let f : Fin 5 → ℕ → ℤ :=
      ![pentaOddF0 q, pentaOddF1 q, pentaOddF2 q, pentaOddF3 q, pentaOddF4 q]
    ∃ (c : Fin 5) (i : ℕ), i < 4 * q + 3 ∧ (f c i).natAbs = w := by
  intro f
  let n := 4 * q + 3
  let h := 2 * q + 2
  by_cases hw_n : w ≤ n
  · by_cases h1 : w = 1
    · refine ⟨0, n - 1, by omega, ?_⟩
      change (pentaOddF0 q (n - 1)).natAbs = w
      dsimp only [pentaOddF0]; split_ifs <;> first | contradiction | omega
    · by_cases h2 : w = h - 1
      · refine ⟨0, n - 2, by omega, ?_⟩
        change (pentaOddF0 q (n - 2)).natAbs = w
        dsimp only [pentaOddF0]; split_ifs <;> first | contradiction | omega
      · by_cases h3 : w = n - 1
        · refine ⟨0, 0, by omega, ?_⟩
          change (pentaOddF0 q 0).natAbs = w
          dsimp only [pentaOddF0]; split_ifs <;> first | contradiction | omega
        · by_cases h4 : w = n
          · refine ⟨0, h - 1, by omega, ?_⟩
            change (pentaOddF0 q (h - 1)).natAbs = w
            dsimp only [pentaOddF0]; split_ifs <;> first | contradiction | omega
          · refine ⟨0, n - 1 - w, by omega, ?_⟩
            change (pentaOddF0 q (n - 1 - w)).natAbs = w
            dsimp only [pentaOddF0]; split_ifs <;> omega
  · by_cases h1 : w ≤ 2 * n - 2
    · by_cases hp : w % 2 = 0
      · refine ⟨2, w / 2, by omega, ?_⟩
        change (pentaOddF2 q (w / 2)).natAbs = w
        dsimp only [pentaOddF2]; split_ifs <;> omega
      · refine ⟨3, (w - 1) / 2, by omega, ?_⟩
        change (pentaOddF3 q ((w - 1) / 2)).natAbs = w
        dsimp only [pentaOddF3]; split_ifs <;> omega
    · by_cases h2 : w = 2 * n - 1
      · refine ⟨3, h - 1, by omega, ?_⟩
        change (pentaOddF3 q (h - 1)).natAbs = w
        dsimp only [pentaOddF3]; split_ifs <;> first | contradiction | omega
      · by_cases h3 : w = 2 * n
        · refine ⟨3, n - 1, by omega, ?_⟩
          change (pentaOddF3 q (n - 1)).natAbs = w
          dsimp only [pentaOddF3]; split_ifs <;> omega
        · by_cases h4 : w = 2 * n + 1
          · refine ⟨2, h - 1, by omega, ?_⟩
            change (pentaOddF2 q (h - 1)).natAbs = w
            dsimp only [pentaOddF2]; split_ifs <;> first | contradiction | omega
          · by_cases h5 : w = 2 * n + 2
            · refine ⟨2, 0, by omega, ?_⟩
              change (pentaOddF2 q 0).natAbs = w
              dsimp only [pentaOddF2]; split_ifs <;> first | contradiction | omega
            · by_cases hp : (3 * n - w) % 2 = 0
              · refine ⟨3, (3 * n - w) / 2, by omega, ?_⟩
                change (pentaOddF3 q ((3 * n - w) / 2)).natAbs = w
                dsimp only [pentaOddF3]; split_ifs <;> omega
              · refine ⟨2, (3 * n + 1 - w) / 2, by omega, ?_⟩
                change (pentaOddF2 q ((3 * n + 1 - w) / 2)).natAbs = w
                dsimp only [pentaOddF2]; split_ifs <;> omega

private lemma pentaOdd_surj_top {q w : ℕ} (hq : 1 ≤ q)
    (hw_gt : 4 * (4 * q + 3) < w) (hw5n : w ≤ (4 * q + 3) * 5) :
    let f : Fin 5 → ℕ → ℤ :=
      ![pentaOddF0 q, pentaOddF1 q, pentaOddF2 q, pentaOddF3 q, pentaOddF4 q]
    ∃ (c : Fin 5) (i : ℕ), i < 4 * q + 3 ∧ (f c i).natAbs = w := by
  intro f
  let n := 4 * q + 3
  let h := 2 * q + 2
  by_cases h8 : w ≤ 4 * n + q
  · obtain ⟨i, hi_eq⟩ : ∃ i, i = 2 + 2 * (w - (4 * n + 1)) := ⟨_, rfl⟩
    have hi : i < 4 * q + 3 := by omega
    refine ⟨4, i, hi, ?_⟩
    change (pentaOddF4 q i).natAbs = w
    rw [pentaOddF4_eq hq hi]; split_ifs <;> omega
  · by_cases h9 : w ≤ 4 * n + 2 * q
    · obtain ⟨i, hi_eq⟩ : ∃ i, i = (h - 1) + 2 * (w - (4 * n + q + 1)) := ⟨_, rfl⟩
      have hi : i < 4 * q + 3 := by omega
      refine ⟨1, i, hi, ?_⟩
      change (pentaOddF1 q i).natAbs = w
      dsimp only [pentaOddF1]; split_ifs <;> omega
    · by_cases h10 : w ≤ 5 * n - q - 3
      · obtain ⟨i, hi_eq⟩ : ∃ i, i = (h + 1) + 2 * (5 * n - q - 3 - w) := ⟨_, rfl⟩
        have hi : i < 4 * q + 3 := by omega
        refine ⟨4, i, hi, ?_⟩
        change (pentaOddF4 q i).natAbs = w
        rw [pentaOddF4_eq hq hi]; split_ifs <;> omega
      · by_cases h11 : w ≤ 5 * n - 3
        · obtain ⟨i, hi_eq⟩ : ∃ i, i = 2 + 2 * (5 * n - 3 - w) := ⟨_, rfl⟩
          have hi : i < 4 * q + 3 := by omega
          refine ⟨1, i, hi, ?_⟩
          change (pentaOddF1 q i).natAbs = w
          dsimp only [pentaOddF1]; split_ifs <;> omega
        · by_cases h12 : w = 5 * n - 2
          · refine ⟨1, 0, by omega, ?_⟩
            change (pentaOddF1 q 0).natAbs = w
            dsimp only [pentaOddF1]; omega
          · by_cases h13 : w = 5 * n - 1
            · refine ⟨4, 0, by omega, ?_⟩
              change (pentaOddF4 q 0).natAbs = w
              rw [pentaOddF4_eq hq (by omega)]; omega
            · refine ⟨1, n - 2, by omega, ?_⟩
              change (pentaOddF1 q (n - 2)).natAbs = w
              dsimp only [pentaOddF1]; split_ifs <;> first | contradiction | omega

private lemma pentaOdd_surj_gt {q w : ℕ} (hq : 1 ≤ q)
    (hw_gt : 3 * (4 * q + 3) < w) (hw5n : w ≤ (4 * q + 3) * 5) :
    let f : Fin 5 → ℕ → ℤ :=
      ![pentaOddF0 q, pentaOddF1 q, pentaOddF2 q, pentaOddF3 q, pentaOddF4 q]
    ∃ (c : Fin 5) (i : ℕ), i < 4 * q + 3 ∧ (f c i).natAbs = w := by
  intro f
  let n := 4 * q + 3
  let h := 2 * q + 2
  by_cases h1 : w = 3 * n + 1
  · refine ⟨4, n - 1, by omega, ?_⟩
    change (pentaOddF4 q (n - 1)).natAbs = w
    rw [pentaOddF4_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
  · by_cases h2 : w = 3 * n + 2
    · refine ⟨1, n - 1, by omega, ?_⟩
      change (pentaOddF1 q (n - 1)).natAbs = w
      dsimp only [pentaOddF1]; split_ifs <;> first | contradiction | omega
    · by_cases h3 : w = 3 * n + 3
      · refine ⟨4, 1, by omega, ?_⟩
        change (pentaOddF4 q 1).natAbs = w
        rw [pentaOddF4_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
      · by_cases h4 : w ≤ 3 * n + q + 3
        · obtain ⟨i, hi_eq⟩ : ∃ i, i = 3 + 2 * (w - (3 * n + 4)) := ⟨_, rfl⟩
          have hi : i < 4 * q + 3 := by omega
          refine ⟨4, i, hi, ?_⟩
          change (pentaOddF4 q i).natAbs = w
          rw [pentaOddF4_eq hq hi]; split_ifs <;> omega
        · by_cases h5 : w ≤ 3 * n + 2 * q + 3
          · obtain ⟨i, hi_eq⟩ : ∃ i, i = h + 2 * (w - (3 * n + q + 4)) := ⟨_, rfl⟩
            have hi : i < 4 * q + 3 := by omega
            refine ⟨1, i, hi, ?_⟩
            change (pentaOddF1 q i).natAbs = w
            dsimp only [pentaOddF1]; split_ifs <;> omega
          · by_cases h6 : w ≤ 4 * n - q
            · obtain ⟨i, hi_eq⟩ : ∃ i, i = h + 2 * (4 * n - q - w) := ⟨_, rfl⟩
              have hi : i < 4 * q + 3 := by omega
              refine ⟨4, i, hi, ?_⟩
              change (pentaOddF4 q i).natAbs = w
              rw [pentaOddF4_eq hq hi]; split_ifs <;> omega
            · by_cases h7 : w ≤ 4 * n
              · obtain ⟨i, hi_eq⟩ : ∃ i, i = 1 + 2 * (4 * n - w) := ⟨_, rfl⟩
                have hi : i < 4 * q + 3 := by omega
                refine ⟨1, i, hi, ?_⟩
                change (pentaOddF1 q i).natAbs = w
                dsimp only [pentaOddF1]; split_ifs <;> omega
              · exact pentaOdd_surj_top hq (by omega) hw5n

/-- For every `q ≥ 1`, there exists a square integer Heffter array `H(4q + 3; 5)` supported on
cyclic diagonals `{0, 1, 2q + 1, 2q + 2, 4q + 2}`. -/
theorem exists_isIntegerHeffterArray_five_diags_three_mod_four {q : ℕ} (hq : 1 ≤ q) :
    ∃ A : Matrix (Fin (4 * q + 3)) (Fin (4 * q + 3)) (Option ℤ),
      IsIntegerHeffterArray (4 * q + 3) 5 A ∧
        ∀ i j : Fin (4 * q + 3), (A i j).isSome ↔
          cyclicDiag i j ∈ ({0, 1, 2 * q + 1, 2 * q + 2, 4 * q + 2} : Finset ℕ) := by
  let n := 4 * q + 3
  let d : Fin 5 → ℕ := ![0, 1, 2 * q + 1, 2 * q + 2, 4 * q + 2]
  let f : Fin 5 → ℕ → ℤ :=
    ![pentaOddF0 q, pentaOddF1 q, pentaOddF2 q, pentaOddF3 q, pentaOddF4 q]
  have hd_lt : ∀ c : Fin 5, d c < n := by
    intro c; fin_cases c
    · change 0 < 4 * q + 3; omega
    · change 1 < 4 * q + 3; omega
    · change 2 * q + 1 < 4 * q + 3; omega
    · change 2 * q + 2 < 4 * q + 3; omega
    · change 4 * q + 2 < 4 * q + 3; omega
  have hd_inj : Function.Injective d := by
    intro c₁ c₂ heq; fin_cases c₁ <;> fin_cases c₂ <;> simp [d] at heq ⊢ <;> omega
  refine ⟨cyclicDiagMatrix d f, ?_, fun i j ↦ ?_⟩
  · refine isIntegerHeffterArray_cyclicDiagMatrix (by omega) (by decide) hd_lt hd_inj
      (fun i _hi ↦ ?_) (fun j hj ↦ ?_) (fun c i hi ↦ ?_) (fun w hw1 hw5n ↦ ?_)
    · rw [Fin.sum_univ_five]
      dsimp only [f, pentaOddF4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · rw [Fin.sum_univ_five]
      by_cases hle : j ≤ 2 * q
      · exact pentaOdd_col_sum_low hq hle
      · exact pentaOdd_col_sum_high hq (by omega) hj
    · fin_cases c
      · change 1 ≤ (pentaOddF0 q i).natAbs ∧ (pentaOddF0 q i).natAbs ≤ n * 5
        dsimp only [pentaOddF0]; split_ifs <;> omega
      · change 1 ≤ (pentaOddF1 q i).natAbs ∧ (pentaOddF1 q i).natAbs ≤ n * 5
        dsimp only [pentaOddF1]; split_ifs <;> omega
      · change 1 ≤ (pentaOddF2 q i).natAbs ∧ (pentaOddF2 q i).natAbs ≤ n * 5
        dsimp only [pentaOddF2]; split_ifs <;> omega
      · change 1 ≤ (pentaOddF3 q i).natAbs ∧ (pentaOddF3 q i).natAbs ≤ n * 5
        dsimp only [pentaOddF3]; split_ifs <;> omega
      · change 1 ≤ (pentaOddF4 q i).natAbs ∧ (pentaOddF4 q i).natAbs ≤ n * 5
        rw [pentaOddF4_eq hq hi]; split_ifs <;> omega
    · by_cases hw3n : w ≤ 3 * (4 * q + 3)
      · exact pentaOdd_surj_le hq hw1 hw3n
      · exact pentaOdd_surj_gt hq (by omega) hw5n
  · rw [isSome_cyclicDiagMatrix_iff]
    simp only [mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      fin_cases c
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
    · rintro (hc | hc | hc | hc | hc)
      · exact ⟨0, hc⟩
      · exact ⟨1, hc⟩
      · exact ⟨2, hc⟩
      · exact ⟨3, hc⟩
      · exact ⟨4, hc⟩

end ThreeModFourOrder

/-! ### Section 2: Five-Diagonal `H(4q; 5)` (`q ≥ 2`) -/

section ZeroModFourOrder

private def pentaEvenF1 (q i : ℕ) : ℤ :=
  if i ≤ 2 * q - 2 then -((4 * q - 2 - i : ℤ))
  else if i = 2 * q - 1 then (20 * q - 3 : ℤ)
  else if i ≤ 4 * q - 4 then (4 * q - 2 - i : ℤ)
  else if i = 4 * q - 3 then -((2 * q - 1 : ℤ))
  else if i = 4 * q - 2 then -((8 * q - 4 : ℤ))
  else 1

private def pentaEvenF2 (q i : ℕ) : ℤ :=
  if i ≤ 2 * q - 2 then
    if i % 2 = 0 then (16 * q - 2 - i / 2 : ℤ) else (20 * q - 5 - (i - 1) / 2 : ℤ)
  else if i ≤ 4 * q - 4 then
    if i % 2 = 1 then (17 * q - 1 + (i - (2 * q - 1)) / 2 : ℤ)
    else (13 * q + 1 + (i - 2 * q) / 2 : ℤ)
  else if i = 4 * q - 3 then (20 * q - 2 : ℤ)
  else if i = 4 * q - 2 then -((8 * q : ℤ))
  else (20 * q - 4 : ℤ)

private def pentaEvenF3 (q i : ℕ) : ℤ :=
  if i = 0 then -((12 * q + 1 : ℤ))
  else if i ≤ 2 * q - 2 then (12 * q - 4 - 2 * (i - 1) : ℤ)
  else if i = 2 * q - 1 then -((12 * q : ℤ))
  else if i ≤ 4 * q - 2 then (4 * q - 1 + 2 * (i - 2 * q) : ℤ)
  else -((20 * q - 1 : ℤ))

private def pentaEvenF4 (q i : ℕ) : ℤ :=
  if i ≤ 2 * q - 2 then -((12 * q - 3 - 2 * i : ℤ))
  else if i = 2 * q - 1 then -((8 * q - 2 : ℤ))
  else if i ≤ 4 * q - 3 then -((4 * q + 2 * (i - 2 * q) : ℤ))
  else if i = 4 * q - 2 then (20 * q : ℤ)
  else -((8 * q - 3 : ℤ))

private def pentaEvenF0 (q i : ℕ) : ℤ :=
  -(pentaEvenF1 q i + pentaEvenF2 q i + pentaEvenF3 q i + pentaEvenF4 q i)

private lemma pentaEvenF0_eq {q i : ℕ} (hq : 2 ≤ q) (hi : i < 4 * q) :
    pentaEvenF0 q i =
      if i = 0 then (12 * q - 2 : ℤ)
      else if i ≤ 2 * q - 1 then
        if i % 2 = 1 then -((16 * q - 1 + (i - 1) / 2 : ℤ))
        else -((12 * q + 2 + (i - 2) / 2 : ℤ))
      else if i ≤ 4 * q - 3 then
        if i % 2 = 0 then -((15 * q - 2 - (i - 2 * q) / 2 : ℤ))
        else -((19 * q - 4 - (i - (2 * q + 1)) / 2 : ℤ))
      else if i = 4 * q - 2 then -((12 * q - 1 : ℤ))
      else (8 * q - 1 : ℤ) := by
  have s134 : pentaEvenF1 q i + pentaEvenF3 q i + pentaEvenF4 q i =
      if i = 0 then -((28 * q - 4 : ℤ))
      else if i ≤ 2 * q - 2 then -((4 * q - 3 - i : ℤ))
      else if i = 2 * q - 1 then -1
      else if i ≤ 4 * q - 4 then (4 * q - 3 - i : ℤ)
      else if i = 4 * q - 3 then -((2 * q : ℤ))
      else if i = 4 * q - 2 then (20 * q - 1 : ℤ)
      else -((28 * q - 5 : ℤ)) := by
    dsimp only [pentaEvenF1, pentaEvenF3, pentaEvenF4]
    split_ifs <;> omega
  have hdef : pentaEvenF0 q i = -(pentaEvenF1 q i + pentaEvenF3 q i + pentaEvenF4 q i +
      pentaEvenF2 q i) := by
    dsimp only [pentaEvenF0]; ring
  rw [hdef, s134]
  dsimp only [pentaEvenF2]
  by_cases h0 : i = 0
  · split_ifs <;> omega
  · by_cases hle1 : i ≤ 2 * q - 2
    · by_cases hp : i % 2 = 1 <;> split_ifs <;> omega
    · by_cases hh1 : i = 2 * q - 1
      · split_ifs <;> omega
      · by_cases hle2 : i ≤ 4 * q - 4
        · by_cases hp : i % 2 = 0 <;> split_ifs <;> omega
        · by_cases hn3 : i = 4 * q - 3
          · split_ifs <;> omega
          · by_cases hn2 : i = 4 * q - 2
            · split_ifs <;> omega
            · split_ifs <;> omega

private lemma pentaEven_col_sum_low {q j : ℕ} (hq : 2 ≤ q) (hj : j ≤ 2 * q - 2) :
    pentaEvenF0 q ((j + 4 * q - 0) % (4 * q)) +
      pentaEvenF1 q ((j + 4 * q - 1) % (4 * q)) +
      pentaEvenF2 q ((j + 4 * q - 2) % (4 * q)) +
      pentaEvenF3 q ((j + 4 * q - 2 * q) % (4 * q)) +
      pentaEvenF4 q ((j + 4 * q - (2 * q + 1)) % (4 * q)) = 0 := by
  have hj_lt : j < 4 * q := by omega
  rw [show (j + 4 * q - 0) % (4 * q) = j by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj_lt]]
  by_cases hj0 : j = 0
  · subst hj0
    rw [show (0 + 4 * q - 1) % (4 * q) = 4 * q - 1 by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega),
      show (0 + 4 * q - 2) % (4 * q) = 4 * q - 2 by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega),
      show (0 + 4 * q - 2 * q) % (4 * q) = 2 * q by
        rw [show 0 + 4 * q - 2 * q = 2 * q by omega]; exact Nat.mod_eq_of_lt (by omega),
      show (0 + 4 * q - (2 * q + 1)) % (4 * q) = 2 * q - 1 by
        rw [show 0 + 4 * q - (2 * q + 1) = 2 * q - 1 by omega]; exact Nat.mod_eq_of_lt (by omega)]
    have v0 : pentaEvenF0 q 0 = (12 * q - 2 : ℤ) := by
      rw [pentaEvenF0_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
    have v1 : pentaEvenF1 q (4 * q - 1) = 1 := by
      dsimp only [pentaEvenF1]; split_ifs <;> omega
    have v2 : pentaEvenF2 q (4 * q - 2) = -((8 * q : ℤ)) := by
      dsimp only [pentaEvenF2]; split_ifs <;> first | contradiction | omega
    have v3 : pentaEvenF3 q (2 * q) = (4 * q - 1 : ℤ) := by
      dsimp only [pentaEvenF3]; split_ifs <;> omega
    have v4 : pentaEvenF4 q (2 * q - 1) = -((8 * q - 2 : ℤ)) := by
      dsimp only [pentaEvenF4]; split_ifs <;> first | contradiction | omega
    rw [v0, v1, v2, v3, v4]; ring
  · by_cases hj1 : j = 1
    · subst hj1
      rw [show (1 + 4 * q - 1) % (4 * q) = 0 by
          rw [show 1 + 4 * q - 1 = 4 * q by omega, Nat.mod_self],
        show (1 + 4 * q - 2) % (4 * q) = 4 * q - 1 by
          rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
        show (1 + 4 * q - 2 * q) % (4 * q) = 2 * q + 1 by
          rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
        show (1 + 4 * q - (2 * q + 1)) % (4 * q) = 2 * q by
          rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega]
      have v0 : pentaEvenF0 q 1 = -((16 * q - 1 : ℤ)) := by
        rw [pentaEvenF0_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
      have v1 : pentaEvenF1 q 0 = -((4 * q - 2 : ℤ)) := by
        dsimp only [pentaEvenF1]; split_ifs <;> omega
      have v2 : pentaEvenF2 q (4 * q - 1) = (20 * q - 4 : ℤ) := by
        dsimp only [pentaEvenF2]; split_ifs <;> omega
      have v3 : pentaEvenF3 q (2 * q + 1) = (4 * q + 1 : ℤ) := by
        dsimp only [pentaEvenF3]; split_ifs <;> first | contradiction | omega
      have v4 : pentaEvenF4 q (2 * q) = -((4 * q : ℤ)) := by
        dsimp only [pentaEvenF4]; split_ifs <;> omega
      rw [v0, v1, v2, v3, v4]; ring
    · rw [show (j + 4 * q - 1) % (4 * q) = j - 1 by
          rw [sub_mod_of_lt (by omega) hj_lt]; split_ifs <;> omega,
        show (j + 4 * q - 2) % (4 * q) = j - 2 by
          rw [sub_mod_of_lt (by omega) hj_lt]; split_ifs <;> omega,
        show (j + 4 * q - 2 * q) % (4 * q) = j + 2 * q by
          rw [sub_mod_of_lt (by omega) hj_lt]; split_ifs <;> omega,
        show (j + 4 * q - (2 * q + 1)) % (4 * q) = j + 2 * q - 1 by
          rw [sub_mod_of_lt (by omega) hj_lt]; split_ifs <;> omega]
      have v0 : pentaEvenF0 q j =
          if j % 2 = 1 then -((16 * q - 1 + (j - 1) / 2 : ℤ))
          else -((12 * q + 2 + (j - 2) / 2 : ℤ)) := by
        rw [pentaEvenF0_eq hq hj_lt]; split_ifs <;> omega
      have v1 : pentaEvenF1 q (j - 1) = -((4 * q - 1 - j : ℤ)) := by
        dsimp only [pentaEvenF1]; split_ifs <;> omega
      have v2 : pentaEvenF2 q (j - 2) =
          if j % 2 = 0 then (16 * q - 2 - (j - 2) / 2 : ℤ)
          else (20 * q - 5 - (j - 3) / 2 : ℤ) := by
        dsimp only [pentaEvenF2]; split_ifs <;> omega
      have v3 : pentaEvenF3 q (j + 2 * q) = (4 * q - 1 + 2 * j : ℤ) := by
        dsimp only [pentaEvenF3]; split_ifs <;> omega
      have v4 : pentaEvenF4 q (j + 2 * q - 1) = -((4 * q + 2 * (j - 1) : ℤ)) := by
        dsimp only [pentaEvenF4]; split_ifs <;> omega
      rw [v0, v1, v2, v3, v4]; split_ifs <;> omega

private lemma pentaEven_col_sum_mid {q j : ℕ} (hq : 2 ≤ q)
    (hj_lo : 2 * q + 2 ≤ j) (hj_hi : j ≤ 4 * q - 3) :
    pentaEvenF0 q j + pentaEvenF1 q (j - 1) + pentaEvenF2 q (j - 2) +
      pentaEvenF3 q ((j + 4 * q - 2 * q) % (4 * q)) +
      pentaEvenF4 q ((j + 4 * q - (2 * q + 1)) % (4 * q)) = 0 := by
  have hj : j < 4 * q := by omega
  rw [show (j + 4 * q - 2 * q) % (4 * q) = j - 2 * q by
      rw [sub_mod_of_lt (by omega) hj]; split_ifs <;> omega,
    show (j + 4 * q - (2 * q + 1)) % (4 * q) = j - (2 * q + 1) by
      rw [sub_mod_of_lt (by omega) hj]; split_ifs <;> omega]
  have v0 : pentaEvenF0 q j =
      if j % 2 = 0 then -((15 * q - 2 - (j - 2 * q) / 2 : ℤ))
      else -((19 * q - 4 - (j - 2 * q - 1) / 2 : ℤ)) := by
    rw [pentaEvenF0_eq hq hj]; split_ifs <;> omega
  have v1 : pentaEvenF1 q (j - 1) = (4 * q - 1 - j : ℤ) := by
    dsimp only [pentaEvenF1]; split_ifs <;> omega
  have v2 : pentaEvenF2 q (j - 2) =
      if j % 2 = 1 then (17 * q - 1 + (j - 2 * q - 1) / 2 : ℤ)
      else (13 * q + 1 + (j - 2 * q - 2) / 2 : ℤ) := by
    dsimp only [pentaEvenF2]; split_ifs <;> omega
  have v3 : pentaEvenF3 q (j - 2 * q) = (16 * q - 2 - 2 * j : ℤ) := by
    dsimp only [pentaEvenF3]; split_ifs <;> omega
  have v4 : pentaEvenF4 q (j - (2 * q + 1)) = -((16 * q - 1 - 2 * j : ℤ)) := by
    dsimp only [pentaEvenF4]; split_ifs <;> omega
  rw [v0, v1, v2, v3, v4]; split_ifs <;> omega

private lemma pentaEven_col_sum_high {q j : ℕ} (hq : 2 ≤ q)
    (hj_gt : 2 * q - 2 < j) (hj : j < 4 * q) :
    pentaEvenF0 q ((j + 4 * q - 0) % (4 * q)) +
      pentaEvenF1 q ((j + 4 * q - 1) % (4 * q)) +
      pentaEvenF2 q ((j + 4 * q - 2) % (4 * q)) +
      pentaEvenF3 q ((j + 4 * q - 2 * q) % (4 * q)) +
      pentaEvenF4 q ((j + 4 * q - (2 * q + 1)) % (4 * q)) = 0 := by
  rw [show (j + 4 * q - 0) % (4 * q) = j by
      rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj],
    show (j + 4 * q - 1) % (4 * q) = j - 1 by
      rw [sub_mod_of_lt (by omega) hj]; split_ifs <;> omega,
    show (j + 4 * q - 2) % (4 * q) = j - 2 by
      rw [sub_mod_of_lt (by omega) hj]; split_ifs <;> omega]
  by_cases hjh1 : j = 2 * q - 1
  · subst hjh1
    rw [show (2 * q - 1 + 4 * q - 2 * q) % (4 * q) = 4 * q - 1 by
        rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
      show (2 * q - 1 + 4 * q - (2 * q + 1)) % (4 * q) = 4 * q - 2 by
        rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega]
    have v0 : pentaEvenF0 q (2 * q - 1) = -((17 * q - 2 : ℤ)) := by
      rw [pentaEvenF0_eq hq (by omega)]; split_ifs <;> omega
    have v1 : pentaEvenF1 q (2 * q - 1 - 1) = -((2 * q : ℤ)) := by
      dsimp only [pentaEvenF1]; split_ifs <;> omega
    have v2 : pentaEvenF2 q (2 * q - 1 - 2) = (19 * q - 3 : ℤ) := by
      dsimp only [pentaEvenF2]; split_ifs <;> omega
    have v3 : pentaEvenF3 q (4 * q - 1) = -((20 * q - 1 : ℤ)) := by
      dsimp only [pentaEvenF3]; split_ifs <;> omega
    have v4 : pentaEvenF4 q (4 * q - 2) = (20 * q : ℤ) := by
      dsimp only [pentaEvenF4]; split_ifs <;> first | contradiction | omega
    rw [v0, v1, v2, v3, v4]; ring
  · by_cases hjh : j = 2 * q
    · subst hjh
      rw [show (2 * q + 4 * q - 2 * q) % (4 * q) = 0 by
          rw [show 2 * q + 4 * q - 2 * q = 4 * q by omega, Nat.mod_self],
        show (2 * q + 4 * q - (2 * q + 1)) % (4 * q) = 4 * q - 1 by
          rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega]
      have v0 : pentaEvenF0 q (2 * q) = -((15 * q - 2 : ℤ)) := by
        rw [pentaEvenF0_eq hq (by omega)]; split_ifs <;> omega
      have v1 : pentaEvenF1 q (2 * q - 1) = (20 * q - 3 : ℤ) := by
        dsimp only [pentaEvenF1]; split_ifs <;> first | contradiction | omega
      have v2 : pentaEvenF2 q (2 * q - 2) = (15 * q - 1 : ℤ) := by
        dsimp only [pentaEvenF2]; split_ifs <;> omega
      have v3 : pentaEvenF3 q 0 = -((12 * q + 1 : ℤ)) := by
        dsimp only [pentaEvenF3]; split_ifs <;> first | contradiction | omega
      have v4 : pentaEvenF4 q (4 * q - 1) = -((8 * q - 3 : ℤ)) := by
        dsimp only [pentaEvenF4]; split_ifs <;> omega
      rw [v0, v1, v2, v3, v4]; ring
    · by_cases hjhp1 : j = 2 * q + 1
      · subst hjhp1
        rw [show (2 * q + 1 + 4 * q - 2 * q) % (4 * q) = 1 by
            rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
          show (2 * q + 1 + 4 * q - (2 * q + 1)) % (4 * q) = 0 by
            rw [show 2 * q + 1 + 4 * q - (2 * q + 1) = 4 * q by omega, Nat.mod_self]]
        have v0 : pentaEvenF0 q (2 * q + 1) = -((19 * q - 4 : ℤ)) := by
          rw [pentaEvenF0_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
        have v1 : pentaEvenF1 q (2 * q + 1 - 1) = (2 * q - 2 : ℤ) := by
          dsimp only [pentaEvenF1]; split_ifs <;> omega
        have v2 : pentaEvenF2 q (2 * q + 1 - 2) = (17 * q - 1 : ℤ) := by
          dsimp only [pentaEvenF2]; split_ifs <;> omega
        have v3 : pentaEvenF3 q 1 = (12 * q - 4 : ℤ) := by
          dsimp only [pentaEvenF3]; split_ifs <;> first | contradiction | omega
        have v4 : pentaEvenF4 q 0 = -((12 * q - 3 : ℤ)) := by
          dsimp only [pentaEvenF4]; split_ifs <;> omega
        rw [v0, v1, v2, v3, v4]; ring
      · by_cases hjn2 : j = 4 * q - 2
        · subst hjn2
          rw [show (4 * q - 2 + 4 * q - 2 * q) % (4 * q) = 2 * q - 2 by
              rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
            show (4 * q - 2 + 4 * q - (2 * q + 1)) % (4 * q) = 2 * q - 3 by
              rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega]
          have v0 : pentaEvenF0 q (4 * q - 2) = -((12 * q - 1 : ℤ)) := by
            rw [pentaEvenF0_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
          have v1 : pentaEvenF1 q (4 * q - 2 - 1) = -((2 * q - 1 : ℤ)) := by
            dsimp only [pentaEvenF1]; split_ifs <;> first | contradiction | omega
          have v2 : pentaEvenF2 q (4 * q - 2 - 2) = (14 * q - 1 : ℤ) := by
            dsimp only [pentaEvenF2]; split_ifs <;> omega
          have v3 : pentaEvenF3 q (2 * q - 2) = (8 * q + 2 : ℤ) := by
            dsimp only [pentaEvenF3]; split_ifs <;> omega
          have v4 : pentaEvenF4 q (2 * q - 3) = -((8 * q + 3 : ℤ)) := by
            dsimp only [pentaEvenF4]; split_ifs <;> omega
          rw [v0, v1, v2, v3, v4]; ring
        · by_cases hjn1 : j = 4 * q - 1
          · subst hjn1
            rw [show (4 * q - 1 + 4 * q - 2 * q) % (4 * q) = 2 * q - 1 by
                rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
              show (4 * q - 1 + 4 * q - (2 * q + 1)) % (4 * q) = 2 * q - 2 by
                rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega]
            have v0 : pentaEvenF0 q (4 * q - 1) = (8 * q - 1 : ℤ) := by
              rw [pentaEvenF0_eq hq (by omega)]; split_ifs <;> omega
            have v1 : pentaEvenF1 q (4 * q - 1 - 1) = -((8 * q - 4 : ℤ)) := by
              dsimp only [pentaEvenF1]; split_ifs <;> first | contradiction | omega
            have v2 : pentaEvenF2 q (4 * q - 1 - 2) = (20 * q - 2 : ℤ) := by
              dsimp only [pentaEvenF2]; split_ifs <;> first | contradiction | omega
            have v3 : pentaEvenF3 q (2 * q - 1) = -((12 * q : ℤ)) := by
              dsimp only [pentaEvenF3]; split_ifs <;> first | contradiction | omega
            have v4 : pentaEvenF4 q (2 * q - 2) = -((8 * q + 1 : ℤ)) := by
              dsimp only [pentaEvenF4]; split_ifs <;> omega
            rw [v0, v1, v2, v3, v4]; ring
          · exact pentaEven_col_sum_mid hq (by omega) (by omega)

private lemma pentaEven_surj_le {q w : ℕ} (hq : 2 ≤ q) (hw1 : 1 ≤ w)
    (hw3n : w ≤ 3 * (4 * q) + 1) :
    let f : Fin 5 → ℕ → ℤ :=
      ![pentaEvenF0 q, pentaEvenF1 q, pentaEvenF2 q, pentaEvenF3 q, pentaEvenF4 q]
    ∃ (c : Fin 5) (i : ℕ), i < 4 * q ∧ (f c i).natAbs = w := by
  intro f
  let n := 4 * q
  let h := 2 * q
  by_cases hw_n2 : w ≤ n - 2
  · by_cases h1 : w = 1
    · refine ⟨1, n - 1, by omega, ?_⟩
      change (pentaEvenF1 q (n - 1)).natAbs = w
      dsimp only [pentaEvenF1]; split_ifs <;> omega
    · by_cases h2 : w = h - 1
      · refine ⟨1, n - 3, by omega, ?_⟩
        change (pentaEvenF1 q (n - 3)).natAbs = w
        dsimp only [pentaEvenF1]; split_ifs <;> first | contradiction | omega
      · refine ⟨1, n - 2 - w, by omega, ?_⟩
        change (pentaEvenF1 q (n - 2 - w)).natAbs = w
        dsimp only [pentaEvenF1]; split_ifs <;> omega
  · by_cases h1 : w ≤ 2 * n - 5
    · by_cases hp : w % 2 = 1
      · obtain ⟨i, hi_eq⟩ : ∃ i, i = h + (w - (n - 1)) / 2 := ⟨_, rfl⟩
        refine ⟨3, i, by omega, ?_⟩
        change (pentaEvenF3 q i).natAbs = w
        dsimp only [pentaEvenF3]; split_ifs <;> omega
      · obtain ⟨i, hi_eq⟩ : ∃ i, i = h + (w - n) / 2 := ⟨_, rfl⟩
        refine ⟨4, i, by omega, ?_⟩
        change (pentaEvenF4 q i).natAbs = w
        dsimp only [pentaEvenF4]; split_ifs <;> omega
    · by_cases h2 : w = 2 * n - 4
      · refine ⟨1, n - 2, by omega, ?_⟩
        change (pentaEvenF1 q (n - 2)).natAbs = w
        dsimp only [pentaEvenF1]; split_ifs <;> first | contradiction | omega
      · by_cases h3 : w = 2 * n - 3
        · refine ⟨4, n - 1, by omega, ?_⟩
          change (pentaEvenF4 q (n - 1)).natAbs = w
          dsimp only [pentaEvenF4]; split_ifs <;> omega
        · by_cases h4 : w = 2 * n - 2
          · refine ⟨4, h - 1, by omega, ?_⟩
            change (pentaEvenF4 q (h - 1)).natAbs = w
            dsimp only [pentaEvenF4]; split_ifs <;> first | contradiction | omega
          · by_cases h5 : w = 2 * n - 1
            · refine ⟨0, n - 1, by omega, ?_⟩
              change (pentaEvenF0 q (n - 1)).natAbs = w
              rw [pentaEvenF0_eq hq (by omega)]; split_ifs <;> omega
            · by_cases h6 : w = 2 * n
              · refine ⟨2, n - 2, by omega, ?_⟩
                change (pentaEvenF2 q (n - 2)).natAbs = w
                dsimp only [pentaEvenF2]; split_ifs <;> first | contradiction | omega
              · by_cases h7 : w ≤ 3 * n - 3
                · by_cases hp : w % 2 = 1
                  · obtain ⟨i, hi_eq⟩ : ∃ i, i = (3 * n - 3 - w) / 2 := ⟨_, rfl⟩
                    refine ⟨4, i, by omega, ?_⟩
                    change (pentaEvenF4 q i).natAbs = w
                    dsimp only [pentaEvenF4]; split_ifs <;> omega
                  · obtain ⟨i, hi_eq⟩ : ∃ i, i = 1 + (3 * n - 4 - w) / 2 := ⟨_, rfl⟩
                    refine ⟨3, i, by omega, ?_⟩
                    change (pentaEvenF3 q i).natAbs = w
                    dsimp only [pentaEvenF3]; split_ifs <;> omega
                · by_cases h8 : w = 3 * n - 2
                  · refine ⟨0, 0, by omega, ?_⟩
                    change (pentaEvenF0 q 0).natAbs = w
                    rw [pentaEvenF0_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
                  · by_cases h9 : w = 3 * n - 1
                    · refine ⟨0, n - 2, by omega, ?_⟩
                      change (pentaEvenF0 q (n - 2)).natAbs = w
                      rw [pentaEvenF0_eq hq (by omega)]; split_ifs <;> first | contradiction | omega
                    · by_cases h10 : w = 3 * n
                      · refine ⟨3, h - 1, by omega, ?_⟩
                        change (pentaEvenF3 q (h - 1)).natAbs = w
                        dsimp only [pentaEvenF3]; split_ifs <;> first | contradiction | omega
                      · refine ⟨3, 0, by omega, ?_⟩
                        change (pentaEvenF3 q 0).natAbs = w
                        dsimp only [pentaEvenF3]; split_ifs <;> first | contradiction | omega

private lemma pentaEven_surj_gt {q w : ℕ} (hq : 2 ≤ q)
    (hw_gt : 3 * (4 * q) + 1 < w) (hw5n : w ≤ 4 * q * 5) :
    let f : Fin 5 → ℕ → ℤ :=
      ![pentaEvenF0 q, pentaEvenF1 q, pentaEvenF2 q, pentaEvenF3 q, pentaEvenF4 q]
    ∃ (c : Fin 5) (i : ℕ), i < 4 * q ∧ (f c i).natAbs = w := by
  intro f
  let n := 4 * q
  let h := 2 * q
  by_cases h1 : w ≤ 3 * n + q
  · obtain ⟨i, hi_eq⟩ : ∃ i, i = 2 + 2 * (w - (3 * n + 2)) := ⟨_, rfl⟩
    have hi : i < 4 * q := by omega
    refine ⟨0, i, hi, ?_⟩
    change (pentaEvenF0 q i).natAbs = w
    rw [pentaEvenF0_eq hq hi]; split_ifs <;> omega
  · by_cases h2 : w ≤ 3 * n + 2 * q - 1
    · obtain ⟨i, hi_eq⟩ : ∃ i, i = h + 2 * (w - (3 * n + q + 1)) := ⟨_, rfl⟩
      have hi : i < 4 * q := by omega
      refine ⟨2, i, hi, ?_⟩
      change (pentaEvenF2 q i).natAbs = w
      dsimp only [pentaEvenF2]; split_ifs <;> omega
    · by_cases h3 : w ≤ 4 * n - q - 2
      · obtain ⟨i, hi_eq⟩ : ∃ i, i = h + 2 * (4 * n - q - 2 - w) := ⟨_, rfl⟩
        have hi : i < 4 * q := by omega
        refine ⟨0, i, hi, ?_⟩
        change (pentaEvenF0 q i).natAbs = w
        rw [pentaEvenF0_eq hq hi]; split_ifs <;> omega
      · by_cases h4 : w ≤ 4 * n - 2
        · obtain ⟨i, hi_eq⟩ : ∃ i, i = 2 * (4 * n - 2 - w) := ⟨_, rfl⟩
          have hi : i < 4 * q := by omega
          refine ⟨2, i, hi, ?_⟩
          change (pentaEvenF2 q i).natAbs = w
          dsimp only [pentaEvenF2]; split_ifs <;> omega
        · by_cases h5 : w ≤ 4 * n + q - 2
          · obtain ⟨i, hi_eq⟩ : ∃ i, i = 1 + 2 * (w - (4 * n - 1)) := ⟨_, rfl⟩
            have hi : i < 4 * q := by omega
            refine ⟨0, i, hi, ?_⟩
            change (pentaEvenF0 q i).natAbs = w
            rw [pentaEvenF0_eq hq hi]; split_ifs <;> omega
          · by_cases h6 : w ≤ 4 * n + 2 * q - 3
            · obtain ⟨i, hi_eq⟩ : ∃ i, i = (h - 1) + 2 * (w - (4 * n + q - 1)) := ⟨_, rfl⟩
              have hi : i < 4 * q := by omega
              refine ⟨2, i, hi, ?_⟩
              change (pentaEvenF2 q i).natAbs = w
              dsimp only [pentaEvenF2]; split_ifs <;> omega
            · by_cases h7 : w ≤ 5 * n - q - 4
              · obtain ⟨i, hi_eq⟩ : ∃ i, i = (h + 1) + 2 * (5 * n - q - 4 - w) := ⟨_, rfl⟩
                have hi : i < 4 * q := by omega
                refine ⟨0, i, hi, ?_⟩
                change (pentaEvenF0 q i).natAbs = w
                rw [pentaEvenF0_eq hq hi]; split_ifs <;> omega
              · by_cases h8 : w ≤ 5 * n - 5
                · obtain ⟨i, hi_eq⟩ : ∃ i, i = 1 + 2 * (5 * n - 5 - w) := ⟨_, rfl⟩
                  have hi : i < 4 * q := by omega
                  refine ⟨2, i, hi, ?_⟩
                  change (pentaEvenF2 q i).natAbs = w
                  dsimp only [pentaEvenF2]; split_ifs <;> omega
                · by_cases h9 : w = 5 * n - 4
                  · refine ⟨2, n - 1, by omega, ?_⟩
                    change (pentaEvenF2 q (n - 1)).natAbs = w
                    dsimp only [pentaEvenF2]; split_ifs <;> omega
                  · by_cases h10 : w = 5 * n - 3
                    · refine ⟨1, h - 1, by omega, ?_⟩
                      change (pentaEvenF1 q (h - 1)).natAbs = w
                      dsimp only [pentaEvenF1]; split_ifs <;> first | contradiction | omega
                    · by_cases h11 : w = 5 * n - 2
                      · refine ⟨2, n - 3, by omega, ?_⟩
                        change (pentaEvenF2 q (n - 3)).natAbs = w
                        dsimp only [pentaEvenF2]; split_ifs <;> first | contradiction | omega
                      · by_cases h12 : w = 5 * n - 1
                        · refine ⟨3, n - 1, by omega, ?_⟩
                          change (pentaEvenF3 q (n - 1)).natAbs = w
                          dsimp only [pentaEvenF3]; split_ifs <;> omega
                        · refine ⟨4, n - 2, by omega, ?_⟩
                          change (pentaEvenF4 q (n - 2)).natAbs = w
                          dsimp only [pentaEvenF4]; split_ifs <;> first | contradiction | omega

/-- For every `q ≥ 2`, there exists a square integer Heffter array `H(4q; 5)` supported on cyclic
diagonals `{0, 1, 2, 2q, 2q + 1}`. -/
theorem exists_isIntegerHeffterArray_five_diags_zero_mod_four {q : ℕ} (hq : 2 ≤ q) :
    ∃ A : Matrix (Fin (4 * q)) (Fin (4 * q)) (Option ℤ),
      IsIntegerHeffterArray (4 * q) 5 A ∧
        ∀ i j : Fin (4 * q), (A i j).isSome ↔
          cyclicDiag i j ∈ ({0, 1, 2, 2 * q, 2 * q + 1} : Finset ℕ) := by
  let n := 4 * q
  let d : Fin 5 → ℕ := ![0, 1, 2, 2 * q, 2 * q + 1]
  let f : Fin 5 → ℕ → ℤ :=
    ![pentaEvenF0 q, pentaEvenF1 q, pentaEvenF2 q, pentaEvenF3 q, pentaEvenF4 q]
  have hd_lt : ∀ c : Fin 5, d c < n := by
    intro c; fin_cases c
    · change 0 < 4 * q; omega
    · change 1 < 4 * q; omega
    · change 2 < 4 * q; omega
    · change 2 * q < 4 * q; omega
    · change 2 * q + 1 < 4 * q; omega
  have hd_inj : Function.Injective d := by
    intro c₁ c₂ heq; fin_cases c₁ <;> fin_cases c₂ <;> simp [d] at heq ⊢ <;> omega
  refine ⟨cyclicDiagMatrix d f, ?_, fun i j ↦ ?_⟩
  · refine isIntegerHeffterArray_cyclicDiagMatrix (by omega) (by decide) hd_lt hd_inj
      (fun i _hi ↦ ?_) (fun j hj ↦ ?_) (fun c i hi ↦ ?_) (fun w hw1 hw5n ↦ ?_)
    · rw [Fin.sum_univ_five]
      dsimp only [f, pentaEvenF0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · rw [Fin.sum_univ_five]
      by_cases hle : j ≤ 2 * q - 2
      · exact pentaEven_col_sum_low hq hle
      · exact pentaEven_col_sum_high hq (by omega) hj
    · fin_cases c
      · change 1 ≤ (pentaEvenF0 q i).natAbs ∧ (pentaEvenF0 q i).natAbs ≤ n * 5
        rw [pentaEvenF0_eq hq hi]; split_ifs <;> omega
      · change 1 ≤ (pentaEvenF1 q i).natAbs ∧ (pentaEvenF1 q i).natAbs ≤ n * 5
        dsimp only [pentaEvenF1]; split_ifs <;> omega
      · change 1 ≤ (pentaEvenF2 q i).natAbs ∧ (pentaEvenF2 q i).natAbs ≤ n * 5
        dsimp only [pentaEvenF2]; split_ifs <;> omega
      · change 1 ≤ (pentaEvenF3 q i).natAbs ∧ (pentaEvenF3 q i).natAbs ≤ n * 5
        dsimp only [pentaEvenF3]; split_ifs <;> omega
      · change 1 ≤ (pentaEvenF4 q i).natAbs ∧ (pentaEvenF4 q i).natAbs ≤ n * 5
        dsimp only [pentaEvenF4]; split_ifs <;> omega
    · by_cases hw3n : w ≤ 3 * (4 * q) + 1
      · exact pentaEven_surj_le hq hw1 hw3n
      · exact pentaEven_surj_gt hq (by omega) hw5n
  · rw [isSome_cyclicDiagMatrix_iff]
    simp only [mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      fin_cases c
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr (Or.inl hc))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hc)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hc)))
    · rintro (hc | hc | hc | hc | hc)
      · exact ⟨0, hc⟩
      · exact ⟨1, hc⟩
      · exact ⟨2, hc⟩
      · exact ⟨3, hc⟩
      · exact ⟨4, hc⟩

end ZeroModFourOrder

/-! ### Section 3: Complete `k ≡ 1 (mod 4)` Existence Family -/

section OneModFourFamily

private lemma exists_five_add_four_mul_three_mod_four (q : ℕ) (hq : 1 ≤ q) :
    ∀ s : ℕ, s + 1 ≤ q →
      ∃ A : Matrix (Fin (4 * q + 3)) (Fin (4 * q + 3)) (Option ℤ),
        IsIntegerHeffterArray (4 * q + 3) (5 + 4 * s) A ∧
          ∀ i j : Fin (4 * q + 3), (A i j).isSome ↔
            (cyclicDiag i j < 2 + 2 * s ∨
              (2 * q + 1 ≤ cyclicDiag i j ∧ cyclicDiag i j < 2 * q + 3 + 2 * s) ∨
              cyclicDiag i j = 4 * q + 2)
  | 0, _ => by
    obtain ⟨A, hA, hsupp⟩ := exists_isIntegerHeffterArray_five_diags_three_mod_four hq
    refine ⟨A, by simpa using hA, fun i j ↦ ?_⟩
    rw [hsupp i j]
    simp only [mem_insert, mem_singleton]
    omega
  | s + 1, hsq => by
    obtain ⟨A, hA, hsuppA⟩ := exists_five_add_four_mul_three_mod_four q hq s (by omega)
    let a := 2 + 2 * s
    let b := 2 * q + 3 + 2 * s
    obtain ⟨B, hB, hsuppB⟩ := exists_isShiftableHeffterArray_pair_diags
      (n := 4 * q + 3) (a := a) (b := b) (by omega) (by omega) (by omega)
    have hdisj : ∀ i j : Fin (4 * q + 3), ¬ ((A i j).isSome ∧ (B i j).isSome) := by
      intro i j ⟨h₁, h₂⟩
      rw [hsuppA i j] at h₁
      rw [hsuppB i j] at h₂
      simp only [mem_insert, mem_singleton] at h₂
      omega
    obtain ⟨hC, hsuppC⟩ := hA.superimpose_shiftable hB hdisj
    have hadd : (5 + 4 * s) + 4 = 5 + 4 * (s + 1) := by ring
    refine ⟨heffterSuperimpose ((4 * q + 3) * (5 + 4 * s)) A B, hadd ▸ hC, fun i j ↦ ?_⟩
    rw [hsuppC i j, hsuppA i j, hsuppB i j]
    simp only [mem_insert, mem_singleton]
    omega

private lemma exists_five_add_four_mul_zero_mod_four (q : ℕ) (hq : 2 ≤ q) :
    ∀ s : ℕ, s + 2 ≤ q →
      ∃ A : Matrix (Fin (4 * q)) (Fin (4 * q)) (Option ℤ),
        IsIntegerHeffterArray (4 * q) (5 + 4 * s) A ∧
          ∀ i j : Fin (4 * q), (A i j).isSome ↔
            (cyclicDiag i j < 3 + 2 * s ∨
              (2 * q ≤ cyclicDiag i j ∧ cyclicDiag i j < 2 * q + 2 + 2 * s))
  | 0, _ => by
    obtain ⟨A, hA, hsupp⟩ := exists_isIntegerHeffterArray_five_diags_zero_mod_four hq
    refine ⟨A, by simpa using hA, fun i j ↦ ?_⟩
    rw [hsupp i j]
    simp only [mem_insert, mem_singleton]
    omega
  | s + 1, hsq => by
    obtain ⟨A, hA, hsuppA⟩ := exists_five_add_four_mul_zero_mod_four q hq s (by omega)
    let a := 3 + 2 * s
    let b := 2 * q + 2 + 2 * s
    obtain ⟨B, hB, hsuppB⟩ := exists_isShiftableHeffterArray_pair_diags
      (n := 4 * q) (a := a) (b := b) (by omega) (by omega) (by omega)
    have hdisj : ∀ i j : Fin (4 * q), ¬ ((A i j).isSome ∧ (B i j).isSome) := by
      intro i j ⟨h₁, h₂⟩
      rw [hsuppA i j] at h₁
      rw [hsuppB i j] at h₂
      simp only [mem_insert, mem_singleton] at h₂
      omega
    obtain ⟨hC, hsuppC⟩ := hA.superimpose_shiftable hB hdisj
    have hadd : (5 + 4 * s) + 4 = 5 + 4 * (s + 1) := by ring
    refine ⟨heffterSuperimpose ((4 * q) * (5 + 4 * s)) A B, hadd ▸ hC, fun i j ↦ ?_⟩
    rw [hsuppC i j, hsuppA i j, hsuppB i j]
    simp only [mem_insert, mem_singleton]
    omega

/-- Every pair `(n, k)` with `5 ≤ k ≤ n`, `k % 4 = 1`, and `n % 4 = 0 ∨ n % 4 = 3` admits a
square integer Heffter array `H(n; k)`. -/
theorem exists_isIntegerHeffterArray_one_mod_four {n k : ℕ}
    (hk : 5 ≤ k) (hkn : k ≤ n) (hk_mod : k % 4 = 1) (hn_mod : n % 4 = 0 ∨ n % 4 = 3) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsIntegerHeffterArray n k A := by
  let s := (k - 5) / 4
  have hk_eq : k = 5 + 4 * s := by omega
  rw [hk_eq]
  rcases hn_mod with h0 | h3
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = 4 * q := ⟨n / 4, by omega⟩
    obtain ⟨A, hA, -⟩ := exists_five_add_four_mul_zero_mod_four q (by omega) s (by omega)
    exact ⟨A, hA⟩
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = 4 * q + 3 := ⟨n / 4, by omega⟩
    obtain ⟨A, hA, -⟩ := exists_five_add_four_mul_three_mod_four q (by omega) s (by omega)
    exact ⟨A, hA⟩

end OneModFourFamily

end BlockDesign
