module

public import PaperLib.Combinatorics.BlockDesign.ShiftableHeffter

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cyclically Tridiagonal Integer Heffter Arrays and the `k ≡ 3 (mod 4)` Spectrum

Explicit cyclically tridiagonal constructions of square integer Heffter arrays $H(n; 3)$ for all
`n ≥ 4` with `n % 4 = 0 ∨ n % 4 = 1`, together with `4`-diagonal shiftable superposition covering
the entire `k ≡ 3 (mod 4)` existence family (Archdeacon–Dinitz–Donovan–Yazıcı 2015, Section 3):

1. **Odd Order Base Family (`n = 4m + 1`, `m ≥ 1`)**:
   - `BlockDesign.exists_isIntegerHeffterArray_three_diags_odd`: constructs an `H(4m + 1; 3)`
     supported on cyclic diagonals `{0, 1, 4m}`.
2. **Even Order Base Family (`n = 4m`, `m ≥ 2`)**:
   - `BlockDesign.exists_isIntegerHeffterArray_three_diags_even`: constructs an `H(4m; 3)`
     supported on cyclic diagonals `{0, 1, 4m - 1}`.
3. **Complete `k ≡ 3 (mod 4)` Family**:
   - `BlockDesign.exists_isIntegerHeffterArray_three_mod_four`: combines `(4, 3)` from
     `HeffterArray` with the cyclically tridiagonal `H(n; 3)` base arrays and `q` disjoint copies
     of `BlockDesign.exists_isShiftableHeffterArray_pair_diags` on `{2, …, 1 + 4q}` to construct an
     `H(n; k)` whenever `3 ≤ k ≤ n`, `k % 4 = 3`, and `n % 4 = 0 ∨ n % 4 = 1`.

## Main declarations

- `BlockDesign.exists_isIntegerHeffterArray_three_diags_odd`: cyclically tridiagonal `H(4m + 1; 3)`
  for `m ≥ 1`.
- `BlockDesign.exists_isIntegerHeffterArray_three_diags_even`: cyclically tridiagonal `H(4m; 3)`
  for `m ≥ 2`.
- `BlockDesign.exists_isIntegerHeffterArray_three_mod_four`: existence of `H(n; k)` for `3 ≤ k ≤ n`,
  `k % 4 = 3`, and `n % 4 = 0 ∨ n % 4 = 1`.

## References

* Marco Buratti, Anita Pasotti, *Shiftable Heffter spaces*, arXiv:2412.15685 (2024) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace BlockDesign

/-! ### Section 1: Cyclically Tridiagonal `H(4m + 1; 3)` (`m ≥ 1`) -/

section OddOrderTridiagonal

private def triOddF1 (m i : ℕ) : ℤ :=
  if i < 2 * m then
    if i % 2 = 0 then (8 * m + 2 - i / 2 : ℤ) else (12 * m + 2 - i / 2 : ℤ)
  else if i = 2 * m then
    (9 * m + 3 : ℤ)
  else if i < 4 * m then
    if i % 2 = 1 then (5 * m + 3 + (i - 2 * m - 1) / 2 : ℤ)
    else (9 * m + 4 + (i - 2 * m - 2) / 2 : ℤ)
  else
    (12 * m + 3 : ℤ)

private def triOddF2 (m i : ℕ) : ℤ :=
  if i ≤ 2 * m ∧ i % 2 = 0 then
    -((4 * m + 2 + i / 2 : ℤ))
  else if i < 2 * m then
    -((8 * m + 3 + i / 2 : ℤ))
  else if i % 2 = 1 then
    -((7 * m + 2 - (i - 2 * m - 1) / 2 : ℤ))
  else
    -((11 * m + 2 - (i - 2 * m - 2) / 2 : ℤ))

private def triOddF0 (m i : ℕ) : ℤ :=
  -(triOddF1 m i + triOddF2 m i)

private lemma triOddF0_eq {m i : ℕ} (hm : 1 ≤ m) (hi : i < 4 * m + 1) :
    triOddF0 m i =
      if i < 2 * m then -((4 * m - i : ℤ))
      else if i = 2 * m then -((4 * m + 1 : ℤ))
      else if i < 4 * m then (4 * m - i : ℤ)
      else -((2 * m : ℤ)) := by
  dsimp only [triOddF0, triOddF1, triOddF2]
  by_cases h1 : i < 2 * m
  · by_cases hp : i % 2 = 0 <;> split_ifs <;> omega
  · by_cases h2 : i = 2 * m
    · split_ifs <;> omega
    · by_cases h3 : i < 4 * m
      · by_cases hp : i % 2 = 1 <;> split_ifs <;> omega
      · split_ifs <;> omega

private lemma triOdd_col_sum {m j : ℕ} (hm : 1 ≤ m) (hj : j < 4 * m + 1) :
    triOddF0 m ((j + (4 * m + 1) - 0) % (4 * m + 1)) +
      triOddF1 m ((j + (4 * m + 1) - 1) % (4 * m + 1)) +
      triOddF2 m ((j + (4 * m + 1) - 4 * m) % (4 * m + 1)) = 0 := by
  rw [show (j + (4 * m + 1) - 0) % (4 * m + 1) = j by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]]
  by_cases hj0 : j = 0
  · subst hj0
    rw [show (0 + (4 * m + 1) - 1) % (4 * m + 1) = 4 * m by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega),
      show (0 + (4 * m + 1) - 4 * m) % (4 * m + 1) = 1 by
        rw [show 0 + (4 * m + 1) - 4 * m = 1 by omega]; exact Nat.mod_eq_of_lt (by omega)]
    have v0 : triOddF0 m 0 = -(4 * (m : ℤ)) := by
      rw [triOddF0_eq hm (by omega)]; split_ifs <;> omega
    have v1 : triOddF1 m (4 * m) = 12 * (m : ℤ) + 3 := by
      dsimp only [triOddF1]; split_ifs <;> omega
    have v2 : triOddF2 m 1 = -(8 * (m : ℤ) + 3) := by
      simp [triOddF2]; omega
    rw [v0, v1, v2]; ring
  · by_cases hjtop : j = 4 * m
    · subst hjtop
      rw [show (4 * m + (4 * m + 1) - 1) % (4 * m + 1) = 4 * m - 1 by
          rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
        show (4 * m + (4 * m + 1) - 4 * m) % (4 * m + 1) = 0 by
          rw [show 4 * m + (4 * m + 1) - 4 * m = 4 * m + 1 by omega, Nat.mod_self]]
      have v0 : triOddF0 m (4 * m) = -(2 * (m : ℤ)) := by
        rw [triOddF0_eq hm (by omega)]; split_ifs <;> omega
      have v1 : triOddF1 m (4 * m - 1) = 6 * (m : ℤ) + 2 := by
        dsimp only [triOddF1]; split_ifs <;> omega
      have v2 : triOddF2 m 0 = -(4 * (m : ℤ) + 2) := by
        dsimp only [triOddF2]; split_ifs <;> omega
      rw [v0, v1, v2]; ring
    · rw [show (j + (4 * m + 1) - 1) % (4 * m + 1) = j - 1 by
          rw [sub_mod_of_lt (by omega) hj]; split_ifs <;> omega,
        show (j + (4 * m + 1) - 4 * m) % (4 * m + 1) = j + 1 by
          rw [sub_mod_of_lt (by omega) hj]; split_ifs <;> omega]
      by_cases hlt : j < 2 * m
      · have v0 : triOddF0 m j = -((4 * m - j : ℤ)) := by
          rw [triOddF0_eq hm hj]; split_ifs; omega
        have v1 : triOddF1 m (j - 1) =
            if j % 2 = 1 then (8 * m + 2 - (j - 1) / 2 : ℤ)
            else (12 * m + 2 - (j - 1) / 2 : ℤ) := by
          dsimp only [triOddF1]; split_ifs <;> omega
        have v2 : triOddF2 m (j + 1) =
            if j % 2 = 1 then -((4 * m + 2 + (j + 1) / 2 : ℤ))
            else -((8 * m + 3 + (j + 1) / 2 : ℤ)) := by
          dsimp only [triOddF2]; split_ifs <;> omega
        rw [v0, v1, v2]; split_ifs <;> omega
      · by_cases hj2m : j = 2 * m
        · subst hj2m
          have v0 : triOddF0 m (2 * m) = -(4 * (m : ℤ) + 1) := by
            rw [triOddF0_eq hm hj]; split_ifs <;> omega
          have v1 : triOddF1 m (2 * m - 1) = 11 * (m : ℤ) + 3 := by
            dsimp only [triOddF1]; split_ifs <;> omega
          have v2 : triOddF2 m (2 * m + 1) = -(7 * (m : ℤ) + 2) := by
            dsimp only [triOddF2]; split_ifs <;> omega
          rw [v0, v1, v2]; ring
        · by_cases hj2mp1 : j = 2 * m + 1
          · subst hj2mp1
            have v0 : triOddF0 m (2 * m + 1) = 2 * (m : ℤ) - 1 := by
              rw [triOddF0_eq hm hj]; split_ifs <;> omega
            have v1 : triOddF1 m (2 * m + 1 - 1) = 9 * (m : ℤ) + 3 := by
              dsimp only [triOddF1]; split_ifs <;> omega
            have v2 : triOddF2 m (2 * m + 1 + 1) = -(11 * (m : ℤ) + 2) := by
              dsimp only [triOddF2]; split_ifs <;> omega
            rw [v0, v1, v2]; ring
          · have v0 : triOddF0 m j = (4 * m - j : ℤ) := by
              rw [triOddF0_eq hm hj]; split_ifs <;> omega
            have v1 : triOddF1 m (j - 1) =
                if j % 2 = 0 then (5 * m + 3 + (j - 2 * m - 2) / 2 : ℤ)
                else (9 * m + 4 + (j - 2 * m - 3) / 2 : ℤ) := by
              dsimp only [triOddF1]; split_ifs <;> omega
            have v2 : triOddF2 m (j + 1) =
                if j % 2 = 0 then -((7 * m + 2 - (j - 2 * m) / 2 : ℤ))
                else -((11 * m + 2 - (j - 2 * m - 1) / 2 : ℤ)) := by
              dsimp only [triOddF2]; split_ifs <;> omega
            rw [v0, v1, v2]; split_ifs <;> omega

/-- For every `m ≥ 1`, there exists a square integer Heffter array `H(4m + 1; 3)` supported on
cyclic diagonals `{0, 1, 4m}`. -/
theorem exists_isIntegerHeffterArray_three_diags_odd {m : ℕ} (hm : 1 ≤ m) :
    ∃ A : Matrix (Fin (4 * m + 1)) (Fin (4 * m + 1)) (Option ℤ),
      IsIntegerHeffterArray (4 * m + 1) 3 A ∧
        ∀ i j : Fin (4 * m + 1), (A i j).isSome ↔
          cyclicDiag i j ∈ ({0, 1, 4 * m} : Finset ℕ) := by
  let n := 4 * m + 1
  let d : Fin 3 → ℕ := ![0, 1, 4 * m]
  let f : Fin 3 → ℕ → ℤ := ![triOddF0 m, triOddF1 m, triOddF2 m]
  have hd_lt : ∀ c : Fin 3, d c < n := by
    intro c; fin_cases c
    · change 0 < 4 * m + 1; omega
    · change 1 < 4 * m + 1; omega
    · change 4 * m < 4 * m + 1; omega
  have hd_inj : Function.Injective d := by
    intro c₁ c₂ heq; fin_cases c₁ <;> fin_cases c₂ <;> simp [d] at heq ⊢ <;> omega
  refine ⟨cyclicDiagMatrix d f, ?_, fun i j ↦ ?_⟩
  · refine isIntegerHeffterArray_cyclicDiagMatrix (by omega) (by decide) hd_lt hd_inj
      (fun i _hi ↦ ?_) (fun j hj ↦ ?_) (fun c i hi ↦ ?_) (fun w hw1 hw3n ↦ ?_)
    · rw [Fin.sum_univ_three]
      dsimp only [f, triOddF0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · rw [Fin.sum_univ_three]
      exact triOdd_col_sum hm hj
    · fin_cases c
      · change 1 ≤ (triOddF0 m i).natAbs ∧ (triOddF0 m i).natAbs ≤ n * 3
        rw [triOddF0_eq hm hi]
        split_ifs <;> dsimp [n] <;> omega
      · change 1 ≤ (triOddF1 m i).natAbs ∧ (triOddF1 m i).natAbs ≤ n * 3
        dsimp only [triOddF1, n]
        split_ifs <;> omega
      · change 1 ≤ (triOddF2 m i).natAbs ∧ (triOddF2 m i).natAbs ≤ n * 3
        dsimp only [triOddF2, n]
        split_ifs <;> omega
    · by_cases hw : w ≤ 2 * m - 1
      · refine ⟨0, 4 * m - w, by omega, ?_⟩
        change (triOddF0 m (4 * m - w)).natAbs = w
        rw [triOddF0_eq hm (by omega)]
        split_ifs <;> omega
      · by_cases hw2 : w = 2 * m
        · refine ⟨0, 4 * m, by omega, ?_⟩
          change (triOddF0 m (4 * m)).natAbs = w
          rw [triOddF0_eq hm (by omega)]
          split_ifs <;> omega
        · by_cases hw3 : w ≤ 4 * m
          · refine ⟨0, 4 * m - w, by omega, ?_⟩
            change (triOddF0 m (4 * m - w)).natAbs = w
            rw [triOddF0_eq hm (by omega)]
            split_ifs <;> omega
          · by_cases hw4 : w = 4 * m + 1
            · refine ⟨0, 2 * m, by omega, ?_⟩
              change (triOddF0 m (2 * m)).natAbs = w
              rw [triOddF0_eq hm (by omega)]
              split_ifs <;> omega
            · by_cases hw5 : w ≤ 5 * m + 2
              · let i := 2 * (w - (4 * m + 2))
                refine ⟨2, i, by dsimp [i, n]; omega, ?_⟩
                change (triOddF2 m i).natAbs = w
                dsimp only [triOddF2, i]
                split_ifs <;> omega
              · by_cases hw6 : w ≤ 6 * m + 2
                · let i := 2 * m + 1 + 2 * (w - (5 * m + 3))
                  refine ⟨1, i, by dsimp [i, n]; omega, ?_⟩
                  change (triOddF1 m i).natAbs = w
                  dsimp only [triOddF1, i]
                  split_ifs <;> omega
                · by_cases hw7 : w ≤ 7 * m + 2
                  · let i := 2 * m + 1 + 2 * (7 * m + 2 - w)
                    refine ⟨2, i, by dsimp [i, n]; omega, ?_⟩
                    change (triOddF2 m i).natAbs = w
                    dsimp only [triOddF2, i]
                    split_ifs <;> omega
                  · by_cases hw8 : w ≤ 8 * m + 2
                    · let i := 2 * (8 * m + 2 - w)
                      refine ⟨1, i, by dsimp [i, n]; omega, ?_⟩
                      change (triOddF1 m i).natAbs = w
                      dsimp only [triOddF1, i]
                      split_ifs <;> omega
                    · by_cases hw9 : w ≤ 9 * m + 2
                      · let i := 1 + 2 * (w - (8 * m + 3))
                        refine ⟨2, i, by dsimp [i, n]; omega, ?_⟩
                        change (triOddF2 m i).natAbs = w
                        dsimp only [triOddF2, i]
                        split_ifs <;> omega
                      · by_cases hw10 : w = 9 * m + 3
                        · refine ⟨1, 2 * m, by omega, ?_⟩
                          change (triOddF1 m (2 * m)).natAbs = w
                          dsimp only [triOddF1]
                          split_ifs <;> omega
                        · by_cases hw11 : w ≤ 10 * m + 2
                          · let i := 2 * m + 2 + 2 * (w - (9 * m + 4))
                            refine ⟨1, i, by dsimp [i, n]; omega, ?_⟩
                            change (triOddF1 m i).natAbs = w
                            dsimp only [triOddF1, i]
                            split_ifs <;> omega
                          · by_cases hw12 : w ≤ 11 * m + 2
                            · let i := 2 * m + 2 + 2 * (11 * m + 2 - w)
                              refine ⟨2, i, by dsimp [i, n]; omega, ?_⟩
                              change (triOddF2 m i).natAbs = w
                              dsimp only [triOddF2, i]
                              split_ifs <;> omega
                            · by_cases hw13 : w ≤ 12 * m + 2
                              · let i := 1 + 2 * (12 * m + 2 - w)
                                refine ⟨1, i, by dsimp [i, n]; omega, ?_⟩
                                change (triOddF1 m i).natAbs = w
                                dsimp only [triOddF1, i]
                                split_ifs <;> omega
                              · have hweq : w = 12 * m + 3 := by omega
                                refine ⟨1, 4 * m, by omega, ?_⟩
                                change (triOddF1 m (4 * m)).natAbs = w
                                dsimp only [triOddF1]
                                split_ifs <;> omega
  · rw [isSome_cyclicDiagMatrix_iff]
    simp only [mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      fin_cases c
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)
    · rintro (h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩

end OddOrderTridiagonal

/-! ### Section 2: Cyclically Tridiagonal `H(4m; 3)` (`m ≥ 2`) -/

section EvenOrderTridiagonal

private def triEvenF1 (m i : ℕ) : ℤ :=
  if i < 2 * m - 1 then
    if i % 2 = 0 then (8 * m - i / 2 : ℤ) else (12 * m - 1 - i / 2 : ℤ)
  else if i < 4 * m - 1 then
    if i % 2 = 1 then (5 * m + 1 + (i - (2 * m - 1)) / 2 : ℤ)
    else (9 * m + 1 + (i - 2 * m) / 2 : ℤ)
  else
    (4 * m + 1 : ℤ)

private def triEvenF2 (m i : ℕ) : ℤ :=
  if i = 0 then
    -((12 * m : ℤ))
  else if i < 2 * m then
    if i % 2 = 0 then -((4 * m + 1 + i / 2 : ℤ)) else -((8 * m + 1 + i / 2 : ℤ))
  else if i < 4 * m - 1 then
    if i % 2 = 0 then -((11 * m - (i - 2 * m) / 2 : ℤ))
    else -((7 * m - (i - 2 * m - 1) / 2 : ℤ))
  else
    -((6 * m + 1 : ℤ))

private def triEvenF0 (m i : ℕ) : ℤ :=
  -(triEvenF1 m i + triEvenF2 m i)

private lemma triEvenF0_eq {m i : ℕ} (hm : 2 ≤ m) (hi : i < 4 * m) :
    triEvenF0 m i =
      if i = 0 then (4 * m : ℤ)
      else if i < 2 * m - 1 then -((4 * m - 1 - i : ℤ))
      else if i = 2 * m - 1 then (4 * m - 1 : ℤ)
      else if i < 4 * m - 1 then (4 * m - 1 - i : ℤ)
      else (2 * m : ℤ) := by
  dsimp only [triEvenF0, triEvenF1, triEvenF2]
  by_cases h0 : i = 0
  · split_ifs <;> omega
  · by_cases h1 : i < 2 * m - 1
    · by_cases hp : i % 2 = 0 <;> split_ifs <;> omega
    · by_cases h2 : i = 2 * m - 1
      · split_ifs <;> omega
      · by_cases h3 : i < 4 * m - 1
        · by_cases hp : i % 2 = 0 <;> split_ifs <;> omega
        · split_ifs <;> omega

private lemma triEven_col_sum {m j : ℕ} (hm : 2 ≤ m) (hj : j < 4 * m) :
    triEvenF0 m ((j + 4 * m - 0) % (4 * m)) +
      triEvenF1 m ((j + 4 * m - 1) % (4 * m)) +
      triEvenF2 m ((j + 4 * m - (4 * m - 1)) % (4 * m)) = 0 := by
  rw [show (j + 4 * m - 0) % (4 * m) = j by
    rw [Nat.sub_zero, Nat.add_mod_right, Nat.mod_eq_of_lt hj]]
  by_cases hj0 : j = 0
  · subst hj0
    rw [show (0 + 4 * m - 1) % (4 * m) = 4 * m - 1 by
        rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega),
      show (0 + 4 * m - (4 * m - 1)) % (4 * m) = 1 by
        rw [show 0 + 4 * m - (4 * m - 1) = 1 by omega]; exact Nat.mod_eq_of_lt (by omega)]
    have v0 : triEvenF0 m 0 = 4 * (m : ℤ) := by
      rw [triEvenF0_eq hm (by omega)]; split_ifs <;> omega
    have v1 : triEvenF1 m (4 * m - 1) = 4 * (m : ℤ) + 1 := by
      dsimp only [triEvenF1]; split_ifs <;> omega
    have v2 : triEvenF2 m 1 = -(8 * (m : ℤ) + 1) := by
      dsimp only [triEvenF2]; split_ifs <;> first | contradiction | omega
    rw [v0, v1, v2]; ring
  · by_cases hjtop : j = 4 * m - 1
    · subst hjtop
      rw [show (4 * m - 1 + 4 * m - 1) % (4 * m) = 4 * m - 2 by
          rw [sub_mod_of_lt (by omega) (by omega)]; split_ifs <;> omega,
        show (4 * m - 1 + 4 * m - (4 * m - 1)) % (4 * m) = 0 by
          rw [show 4 * m - 1 + 4 * m - (4 * m - 1) = 4 * m by omega, Nat.mod_self]]
      have v0 : triEvenF0 m (4 * m - 1) = 2 * (m : ℤ) := by
        rw [triEvenF0_eq hm (by omega)]; split_ifs <;> omega
      have v1 : triEvenF1 m (4 * m - 2) = 10 * (m : ℤ) := by
        dsimp only [triEvenF1]; split_ifs <;> omega
      have v2 : triEvenF2 m 0 = -(12 * (m : ℤ)) := by
        dsimp only [triEvenF2]; split_ifs <;> omega
      rw [v0, v1, v2]; ring
    · rw [show (j + 4 * m - 1) % (4 * m) = j - 1 by
          rw [sub_mod_of_lt (by omega) hj]; split_ifs <;> omega,
        show (j + 4 * m - (4 * m - 1)) % (4 * m) = j + 1 by
          rw [sub_mod_of_lt (by omega) hj]; split_ifs <;> omega]
      by_cases hlt : j < 2 * m - 1
      · have v0 : triEvenF0 m j = -((4 * m - 1 - j : ℤ)) := by
          rw [triEvenF0_eq hm hj]; split_ifs; omega
        have v1 : triEvenF1 m (j - 1) =
            if j % 2 = 1 then (8 * m - (j - 1) / 2 : ℤ)
            else (12 * m - 1 - (j - 1) / 2 : ℤ) := by
          dsimp only [triEvenF1]; split_ifs <;> omega
        have v2 : triEvenF2 m (j + 1) =
            if j % 2 = 1 then -((4 * m + 1 + (j + 1) / 2 : ℤ))
            else -((8 * m + 1 + (j + 1) / 2 : ℤ)) := by
          dsimp only [triEvenF2]; split_ifs <;> first | contradiction | omega
        rw [v0, v1, v2]; split_ifs <;> omega
      · by_cases hj2m1 : j = 2 * m - 1
        · subst hj2m1
          have v0 : triEvenF0 m (2 * m - 1) = 4 * (m : ℤ) - 1 := by
            rw [triEvenF0_eq hm hj]; split_ifs <;> omega
          have v1 : triEvenF1 m (2 * m - 1 - 1) = 7 * (m : ℤ) + 1 := by
            dsimp only [triEvenF1]; split_ifs <;> omega
          have v2 : triEvenF2 m (2 * m - 1 + 1) = -(11 * (m : ℤ)) := by
            dsimp only [triEvenF2]; split_ifs <;> first | contradiction | omega
          rw [v0, v1, v2]; ring
        · by_cases hjtop2 : j = 4 * m - 2
          · subst hjtop2
            have v0 : triEvenF0 m (4 * m - 2) = 1 := by
              rw [triEvenF0_eq hm hj]; split_ifs <;> omega
            have v1 : triEvenF1 m (4 * m - 2 - 1) = 6 * (m : ℤ) := by
              dsimp only [triEvenF1]; split_ifs <;> omega
            have v2 : triEvenF2 m (4 * m - 2 + 1) = -(6 * (m : ℤ) + 1) := by
              dsimp only [triEvenF2]; split_ifs <;> first | contradiction | omega
            rw [v0, v1, v2]; ring
          · have v0 : triEvenF0 m j = (4 * m - 1 - j : ℤ) := by
              rw [triEvenF0_eq hm hj]; split_ifs <;> omega
            have v1 : triEvenF1 m (j - 1) =
                if j % 2 = 0 then (5 * m + 1 + (j - 2 * m) / 2 : ℤ)
                else (9 * m + 1 + (j - 1 - 2 * m) / 2 : ℤ) := by
              dsimp only [triEvenF1]; split_ifs <;> omega
            have v2 : triEvenF2 m (j + 1) =
                if j % 2 = 0 then -((7 * m - (j - 2 * m) / 2 : ℤ))
                else -((11 * m - (j + 1 - 2 * m) / 2 : ℤ)) := by
              dsimp only [triEvenF2]; split_ifs <;> first | contradiction | omega
            rw [v0, v1, v2]; split_ifs <;> omega

/-- For every `m ≥ 2`, there exists a square integer Heffter array `H(4m; 3)` supported on cyclic
diagonals `{0, 1, 4m - 1}`. -/
theorem exists_isIntegerHeffterArray_three_diags_even {m : ℕ} (hm : 2 ≤ m) :
    ∃ A : Matrix (Fin (4 * m)) (Fin (4 * m)) (Option ℤ),
      IsIntegerHeffterArray (4 * m) 3 A ∧
        ∀ i j : Fin (4 * m), (A i j).isSome ↔
          cyclicDiag i j ∈ ({0, 1, 4 * m - 1} : Finset ℕ) := by
  let n := 4 * m
  let d : Fin 3 → ℕ := ![0, 1, 4 * m - 1]
  let f : Fin 3 → ℕ → ℤ := ![triEvenF0 m, triEvenF1 m, triEvenF2 m]
  have hd_lt : ∀ c : Fin 3, d c < n := by
    intro c; fin_cases c
    · change 0 < 4 * m; omega
    · change 1 < 4 * m; omega
    · change 4 * m - 1 < 4 * m; omega
  have hd_inj : Function.Injective d := by
    intro c₁ c₂ heq; fin_cases c₁ <;> fin_cases c₂ <;> simp [d] at heq ⊢ <;> omega
  refine ⟨cyclicDiagMatrix d f, ?_, fun i j ↦ ?_⟩
  · refine isIntegerHeffterArray_cyclicDiagMatrix (by omega) (by decide) hd_lt hd_inj
      (fun i _hi ↦ ?_) (fun j hj ↦ ?_) (fun c i hi ↦ ?_) (fun w hw1 hw3n ↦ ?_)
    · rw [Fin.sum_univ_three]
      dsimp only [f, triEvenF0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring
    · rw [Fin.sum_univ_three]
      exact triEven_col_sum hm hj
    · fin_cases c
      · change 1 ≤ (triEvenF0 m i).natAbs ∧ (triEvenF0 m i).natAbs ≤ n * 3
        rw [triEvenF0_eq hm hi]
        split_ifs <;> dsimp [n] <;> omega
      · change 1 ≤ (triEvenF1 m i).natAbs ∧ (triEvenF1 m i).natAbs ≤ n * 3
        dsimp only [triEvenF1, n]
        split_ifs <;> omega
      · change 1 ≤ (triEvenF2 m i).natAbs ∧ (triEvenF2 m i).natAbs ≤ n * 3
        dsimp only [triEvenF2, n]
        split_ifs <;> omega
    · by_cases hw : w ≤ 2 * m - 1
      · refine ⟨0, 4 * m - 1 - w, by omega, ?_⟩
        change (triEvenF0 m (4 * m - 1 - w)).natAbs = w
        rw [triEvenF0_eq hm (by omega)]
        split_ifs <;> omega
      · by_cases hw2 : w = 2 * m
        · refine ⟨0, 4 * m - 1, by omega, ?_⟩
          change (triEvenF0 m (4 * m - 1)).natAbs = w
          rw [triEvenF0_eq hm (by omega)]
          split_ifs <;> omega
        · by_cases hw3 : w ≤ 4 * m - 2
          · refine ⟨0, 4 * m - 1 - w, by omega, ?_⟩
            change (triEvenF0 m (4 * m - 1 - w)).natAbs = w
            rw [triEvenF0_eq hm (by omega)]
            split_ifs <;> omega
          · by_cases hw4 : w = 4 * m - 1
            · refine ⟨0, 2 * m - 1, by omega, ?_⟩
              change (triEvenF0 m (2 * m - 1)).natAbs = w
              rw [triEvenF0_eq hm (by omega)]
              split_ifs <;> omega
            · by_cases hw5 : w = 4 * m
              · refine ⟨0, 0, by omega, ?_⟩
                change (triEvenF0 m 0).natAbs = w
                rw [triEvenF0_eq hm (by omega)]
                split_ifs <;> omega
              · by_cases hw6 : w = 4 * m + 1
                · refine ⟨1, 4 * m - 1, by omega, ?_⟩
                  change (triEvenF1 m (4 * m - 1)).natAbs = w
                  dsimp only [triEvenF1]
                  split_ifs <;> omega
                · by_cases hw7 : w ≤ 5 * m
                  · let i := 2 * (w - (4 * m + 1))
                    refine ⟨2, i, by dsimp [i, n]; omega, ?_⟩
                    change (triEvenF2 m i).natAbs = w
                    dsimp only [triEvenF2, i]
                    split_ifs <;> omega
                  · by_cases hw8 : w ≤ 6 * m
                    · let i := 2 * m - 1 + 2 * (w - (5 * m + 1))
                      refine ⟨1, i, by dsimp [i, n]; omega, ?_⟩
                      change (triEvenF1 m i).natAbs = w
                      dsimp only [triEvenF1, i]
                      split_ifs <;> omega
                    · by_cases hw9 : w = 6 * m + 1
                      · refine ⟨2, 4 * m - 1, by omega, ?_⟩
                        change (triEvenF2 m (4 * m - 1)).natAbs = w
                        dsimp only [triEvenF2]
                        split_ifs <;> omega
                      · by_cases hw10 : w ≤ 7 * m
                        · let i := 2 * m + 1 + 2 * (7 * m - w)
                          refine ⟨2, i, by dsimp [i, n]; omega, ?_⟩
                          change (triEvenF2 m i).natAbs = w
                          dsimp only [triEvenF2, i]
                          split_ifs <;> omega
                        · by_cases hw11 : w ≤ 8 * m
                          · let i := 2 * (8 * m - w)
                            refine ⟨1, i, by dsimp [i, n]; omega, ?_⟩
                            change (triEvenF1 m i).natAbs = w
                            dsimp only [triEvenF1, i]
                            split_ifs <;> omega
                          · by_cases hw12 : w ≤ 9 * m
                            · let i := 1 + 2 * (w - (8 * m + 1))
                              refine ⟨2, i, by dsimp [i, n]; omega, ?_⟩
                              change (triEvenF2 m i).natAbs = w
                              dsimp only [triEvenF2, i]
                              split_ifs <;> omega
                            · by_cases hw13 : w ≤ 10 * m
                              · let i := 2 * m + 2 * (w - (9 * m + 1))
                                refine ⟨1, i, by dsimp [i, n]; omega, ?_⟩
                                change (triEvenF1 m i).natAbs = w
                                dsimp only [triEvenF1, i]
                                split_ifs <;> omega
                              · by_cases hw14 : w ≤ 11 * m
                                · let i := 2 * m + 2 * (11 * m - w)
                                  refine ⟨2, i, by dsimp [i, n]; omega, ?_⟩
                                  change (triEvenF2 m i).natAbs = w
                                  dsimp only [triEvenF2, i]
                                  split_ifs <;> omega
                                · by_cases hw15 : w ≤ 12 * m - 1
                                  · let i := 1 + 2 * (12 * m - 1 - w)
                                    refine ⟨1, i, by dsimp [i, n]; omega, ?_⟩
                                    change (triEvenF1 m i).natAbs = w
                                    dsimp only [triEvenF1, i]
                                    split_ifs <;> omega
                                  · have hweq : w = 12 * m := by omega
                                    refine ⟨2, 0, by omega, ?_⟩
                                    change (triEvenF2 m 0).natAbs = w
                                    dsimp only [triEvenF2]
                                    split_ifs <;> omega
  · rw [isSome_cyclicDiagMatrix_iff]
    simp only [mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩
      fin_cases c
      · exact Or.inl hc
      · exact Or.inr (Or.inl hc)
      · exact Or.inr (Or.inr hc)
    · rintro (h | h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩

end EvenOrderTridiagonal

/-! ### Section 3: Complete `k ≡ 3 (mod 4)` Existence Family -/

section ThreeModFourFamily

private lemma exists_three_diags_of_five_le {n : ℕ} (hn : 5 ≤ n)
    (hmod : n % 4 = 0 ∨ n % 4 = 1) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ),
      IsIntegerHeffterArray n 3 A ∧
        ∀ i j : Fin n, (A i j).isSome ↔
          cyclicDiag i j ∈ ({0, 1, n - 1} : Finset ℕ) := by
  rcases hmod with h0 | h1
  · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, n = 4 * m := ⟨n / 4, by omega⟩
    subst hm_eq
    exact exists_isIntegerHeffterArray_three_diags_even (by omega)
  · obtain ⟨m, hm_eq⟩ : ∃ m : ℕ, n = 4 * m + 1 := ⟨n / 4, by omega⟩
    subst hm_eq
    simpa using exists_isIntegerHeffterArray_three_diags_odd (by omega)

private lemma exists_three_add_four_mul (n : ℕ) (hn : 5 ≤ n)
    (hmod : n % 4 = 0 ∨ n % 4 = 1) :
    ∀ q : ℕ, 3 + 4 * q ≤ n →
      ∃ A : Matrix (Fin n) (Fin n) (Option ℤ),
        IsIntegerHeffterArray n (3 + 4 * q) A ∧
          ∀ i j : Fin n, (A i j).isSome ↔
            (cyclicDiag i j < 2 + 4 * q ∨ cyclicDiag i j = n - 1)
  | 0, _ => by
    obtain ⟨A, hA, hsupp⟩ := exists_three_diags_of_five_le hn hmod
    refine ⟨A, by simpa using hA, fun i j ↦ ?_⟩
    rw [hsupp i j]
    simp only [mem_insert, mem_singleton]
    omega
  | q + 1, hqn => by
    obtain ⟨A, hA, hsuppA⟩ := exists_three_add_four_mul n hn hmod q (by omega)
    let a := 2 + 4 * q
    obtain ⟨B, hB, hsuppB⟩ := exists_isShiftableHeffterArray_pair_diags
      (n := n) (a := a) (b := a + 2) (by omega) (by omega) (by omega)
    have hdisj : ∀ i j : Fin n, ¬ ((A i j).isSome ∧ (B i j).isSome) := by
      intro i j ⟨h₁, h₂⟩
      rw [hsuppA i j] at h₁
      rw [hsuppB i j] at h₂
      simp only [mem_insert, mem_singleton] at h₂
      omega
    obtain ⟨hC, hsuppC⟩ := hA.superimpose_shiftable hB hdisj
    have hadd : (3 + 4 * q) + 4 = 3 + 4 * (q + 1) := by ring
    refine ⟨heffterSuperimpose (n * (3 + 4 * q)) A B, hadd ▸ hC, fun i j ↦ ?_⟩
    rw [hsuppC i j, hsuppA i j, hsuppB i j]
    simp only [mem_insert, mem_singleton]
    omega

/-- Every pair `(n, k)` with `3 ≤ k ≤ n`, `k % 4 = 3`, and `n % 4 = 0 ∨ n % 4 = 1` admits a
square integer Heffter array `H(n; k)`. -/
theorem exists_isIntegerHeffterArray_three_mod_four {n k : ℕ}
    (hk : 3 ≤ k) (hkn : k ≤ n) (hk_mod : k % 4 = 3) (hn_mod : n % 4 = 0 ∨ n % 4 = 1) :
    ∃ A : Matrix (Fin n) (Fin n) (Option ℤ), IsIntegerHeffterArray n k A := by
  by_cases hn4 : n = 4
  · have hk3 : k = 3 := by omega
    subst hn4 hk3
    exact exists_isIntegerHeffterArray_four_three
  · have hn5 : 5 ≤ n := by omega
    let q := (k - 3) / 4
    have hk_eq : k = 3 + 4 * q := by omega
    rw [hk_eq]
    obtain ⟨A, hA, -⟩ := exists_three_add_four_mul n hn5 hn_mod q (by omega)
    exact ⟨A, hA⟩

end ThreeModFourFamily

end BlockDesign
