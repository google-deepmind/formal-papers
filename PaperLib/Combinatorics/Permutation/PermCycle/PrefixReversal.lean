module

public import Mathlib.Data.Fin.Rev
public import Mathlib.GroupTheory.Perm.Fin

/-!
# Prefix Reversals on Finite Symmetric Groups

This module defines the prefix-reversal involution `PaperLib.Equiv.Perm.prefixRevPerm` on
`Perm (Fin n)` reversing the initial segment `[0, m]` via `i ↦ m - i` while fixing every index
strictly above `m`, and establishes its basic evaluation, involution, symmetry, and boundary
identities.

## Main declarations

- `PaperLib.Equiv.Perm.prefixRevPerm`, `PaperLib.Equiv.Perm.prefixRevPerm_def`: permutation on
  `Fin n` reversing `[0, m]` and fixing `(m, n)`.
- `PaperLib.Equiv.Perm.prefixRevPerm_apply_of_le`, `PaperLib.Equiv.Perm.val_prefixRevPerm_of_le`,
  `PaperLib.Equiv.Perm.prefixRevPerm_apply_of_gt`, `PaperLib.Equiv.Perm.prefixRevPerm_val_eq`,
  `PaperLib.Equiv.Perm.prefixRevPerm_self`, `PaperLib.Equiv.Perm.prefixRevPerm_apply_zero`:
  pointwise evaluation identities.
- `PaperLib.Equiv.Perm.prefixRevPerm_involutive`, `PaperLib.Equiv.Perm.prefixRevPerm_symm`,
  `PaperLib.Equiv.Perm.prefixRevPerm_mul_self`, `PaperLib.Equiv.Perm.prefixRevPerm_sq`,
  `PaperLib.Equiv.Perm.prefixRevPerm_zero`, `PaperLib.Equiv.Perm.prefixRevPerm_last`: involutivity
  and boundary identities (`prefixRevPerm 0 = 1`, `prefixRevPerm (Fin.last n) = Fin.revPerm`).

## References

- M. Bóna, *Combinatorics of Permutations*, CRC Press, 2022 (DOI: `10.1201/9780429274107`).
- W. H. Gates and C. H. Papadimitriou, *Bounds for sorting by prefix reversal*, Discrete
  Mathematics, 1979 (DOI: `10.1016/0012-365x(79)90068-2`).
- R. P. Stanley, *Enumerative Combinatorics*, Cambridge Studies in Advanced Mathematics, Cambridge
  University Press, 1997 (DOI: `10.1017/cbo9780511805967`).
* Jonathan Parlett, *Fixed Point Homing Shuffles*, arXiv:2410.22548 (2025) (source licensed
  under CC BY 4.0).
-/

public section

open Equiv Function

namespace PaperLib.Equiv.Perm

/-- `prefixRevPerm m` is the involution on `Fin n` reversing the prefix `[0, m]` via
`i ↦ m - i` for `i ≤ m` and fixing all `i > m`. -/
@[expose] def prefixRevPerm {n : ℕ} (m : Fin n) : Perm (Fin n) where
  toFun i := if i ≤ m then ⟨m.val - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ else i
  invFun i := if i ≤ m then ⟨m.val - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ else i
  left_inv i := by
    dsimp only
    split_ifs with hi hle
    · ext; have := Fin.le_iff_val_le_val.mp hi; dsimp; omega
    · exact absurd (Fin.le_iff_val_le_val.mpr (Nat.sub_le _ _)) hle
    · rfl
  right_inv i := by
    dsimp only
    split_ifs with hi hle
    · ext; have := Fin.le_iff_val_le_val.mp hi; dsimp; omega
    · exact absurd (Fin.le_iff_val_le_val.mpr (Nat.sub_le _ _)) hle
    · rfl

/-- Definitional unfolding of `prefixRevPerm`. -/
theorem prefixRevPerm_def {n : ℕ} (m i : Fin n) :
    prefixRevPerm m i =
      if i ≤ m then ⟨m.val - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ else i := rfl

/-- Evaluation of `prefixRevPerm m` on an index `i ≤ m`. -/
theorem prefixRevPerm_apply_of_le {n : ℕ} {m i : Fin n} (hi : i ≤ m) :
    prefixRevPerm m i = ⟨m.val - i.val, Nat.lt_of_le_of_lt (Nat.sub_le _ _) m.isLt⟩ := by
  dsimp [prefixRevPerm]
  rw [ite_eq_left hi]

/-- Coordinate value of `prefixRevPerm m i` when `i ≤ m`. -/
@[simp, grind =] theorem val_prefixRevPerm_of_le {n : ℕ} {m i : Fin n} (hi : i ≤ m) :
    (prefixRevPerm m i).val = m.val - i.val := by
  rw [prefixRevPerm_apply_of_le hi]

/-- `prefixRevPerm m` fixes every index strictly greater than `m`. -/
@[simp, grind =] theorem prefixRevPerm_apply_of_gt {n : ℕ} {m i : Fin n} (hi : m < i) :
    prefixRevPerm m i = i := by
  dsimp [prefixRevPerm]
  rw [ite_eq_right hi.not_ge]

/-- Unified coordinate formula for `prefixRevPerm m`. -/
theorem prefixRevPerm_val_eq {n : ℕ} (m i : Fin n) :
    (prefixRevPerm m i).val = if i ≤ m then m.val - i.val else i.val := by
  by_cases hi : i ≤ m
  · rw [ite_eq_left hi, val_prefixRevPerm_of_le hi]
  · rw [ite_eq_right hi, prefixRevPerm_apply_of_gt (lt_of_not_ge hi)]

/-- `prefixRevPerm m` sends `m` to `0`. -/
@[simp] theorem prefixRevPerm_self {n : ℕ} [NeZero n] (m : Fin n) :
    prefixRevPerm m m = 0 := by
  ext
  simp [val_prefixRevPerm_of_le le_rfl]

/-- `prefixRevPerm m` sends `0` to `m`. -/
@[simp] theorem prefixRevPerm_apply_zero {n : ℕ} [NeZero n] (m : Fin n) :
    prefixRevPerm m 0 = m := by
  ext
  simp [val_prefixRevPerm_of_le (Fin.zero_le m)]

/-- Every prefix reversal `prefixRevPerm m` is an involution on `Fin n`. -/
theorem prefixRevPerm_involutive {n : ℕ} (m : Fin n) : Involutive (prefixRevPerm m) :=
  (prefixRevPerm m).left_inv

/-- Each prefix reversal equals its own group inverse. -/
@[simp] theorem prefixRevPerm_symm {n : ℕ} (m : Fin n) :
    (prefixRevPerm m).symm = prefixRevPerm m := rfl

/-- Left multiplication of `prefixRevPerm m` by itself equals `1`. -/
@[simp] theorem prefixRevPerm_mul_self {n : ℕ} (m : Fin n) :
    prefixRevPerm m * prefixRevPerm m = 1 :=
  Perm.ext (prefixRevPerm_involutive m)

/-- Every prefix reversal has order dividing `2`. -/
@[simp] theorem prefixRevPerm_sq {n : ℕ} (m : Fin n) : prefixRevPerm m ^ 2 = 1 := by
  rw [sq, prefixRevPerm_mul_self]

/-- Reversing the singleton prefix `[0, 0]` is the identity permutation. -/
@[simp] theorem prefixRevPerm_zero {n : ℕ} [NeZero n] : prefixRevPerm (0 : Fin n) = 1 := by
  ext i
  rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hi
  · simp
  · simp [prefixRevPerm_apply_of_gt hi]

/-- Reversing the full prefix `[0, n]` in `Fin (n + 1)` coincides with `Fin.revPerm`. -/
@[simp] theorem prefixRevPerm_last (n : ℕ) :
    prefixRevPerm (Fin.last n) = Fin.revPerm := by
  ext i
  rw [val_prefixRevPerm_of_le (Fin.le_last i), Fin.revPerm_apply, Fin.val_rev, Fin.val_last]
  omega

end PaperLib.Equiv.Perm
