module

public import Mathlib.Algebra.Order.Interval.Finset.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Binomial

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Ring
import TauCeti.Data.Nat.Choose.Basic

/-!
# Integer-Lower-Index Binomial Coefficients and Falling-Factorial Sums

This module defines polynomial-convention binomial coefficients `Combinatorics.zChoose r k` for an
arbitrary upper argument `r` in a binomial ring and an arbitrary integer lower argument `k : ℤ`,
together with global Pascal and absorption identities, ring trinomial revision, and the
one-dimensional falling-factorial weighted binomial sum.

## Main declarations

- `Combinatorics.zChoose`, `Combinatorics.zChoose_def`: binomial coefficient $\binom{r}{k}$ for
  `r : R` and `k : ℤ`, vanishing for `k < 0` and coinciding with `Ring.choose r k.toNat` for
  `0 ≤ k`.
- `Combinatorics.zChoose_natCast_right`, `Combinatorics.zChoose_of_neg`,
  `Combinatorics.zChoose_of_nonneg`, `Combinatorics.zChoose_negSucc`,
  `Combinatorics.zChoose_natCast`, `Combinatorics.zChoose_zero_right`,
  `Combinatorics.zChoose_one_right`, `Combinatorics.zChoose_zero_left`,
  `Combinatorics.zChoose_succ_succ`, `Combinatorics.map_zChoose`,
  `Combinatorics.zChoose_add_sum_range`: boundary values, homomorphism preservation, global Pascal
  recurrence, and diagonal telescoping.
- `Combinatorics.intCast_mul_zChoose`, `Combinatorics.intCast_mul_sub_one_mul_zChoose`,
  `Combinatorics.intCast_mul_sub_one_mul_sub_two_mul_zChoose`: unconditional one-, two-, and
  three-step absorption identities holding for all `r : R` and `k : ℤ`.
- `Combinatorics.nat_choose_mul_choose_eq_zChoose`: unconditional ring trinomial revision for
  natural arguments with integer-shifted lower index.
- `Combinatorics.sum_Iic_descFactorial_mul_choose`: one-dimensional falling-factorial weighted
  binomial sum $\sum_{j = 0}^d (j)_{(m)} \binom{d}{j} = (d)_{(m)} 2^{d - m}$.

## References

* M. J. Kronenburg, *Some Generalized Multi-sum Chu-Vandermonde Identities*, arXiv:2111.11864
  (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace Combinatorics

section ZChoose

variable {R : Type*} [AddCommGroupWithOne R] [Pow R ℕ] [BinomialRing R]

/-- Polynomial-convention binomial coefficient $\binom{r}{k}$ for an element `r` of an additive
abelian group with `1` equipped with binomial operations (in particular any binomial ring) and an
arbitrary integer lower index `k : ℤ`. It equals `Ring.choose r k.toNat` when `0 ≤ k` and `0` when
`k < 0`. -/
@[expose] def zChoose (r : R) (k : ℤ) : R :=
  if 0 ≤ k then Ring.choose r k.toNat else 0

/-- Definitional unfolding of `Combinatorics.zChoose`. -/
theorem zChoose_def (r : R) (k : ℤ) :
    zChoose r k = if 0 ≤ k then Ring.choose r k.toNat else 0 := by rfl

/-- At a nonnegative integer lower index `(k : ℤ)`, `Combinatorics.zChoose` coincides with
`Ring.choose r k`. -/
@[simp, grind =]
theorem zChoose_natCast_right (r : R) (k : ℕ) : zChoose r (k : ℤ) = Ring.choose r k := by
  simp [zChoose]

/-- At a negative integer lower index `k < 0`, `Combinatorics.zChoose r k` vanishes. -/
@[simp, grind =]
theorem zChoose_of_neg (r : R) {k : ℤ} (hk : k < 0) : zChoose r k = 0 := by
  simp [zChoose, not_le.mpr hk]

/-- For nonnegative integer lower indices `0 ≤ k`, `Combinatorics.zChoose r k` agrees with
`Ring.choose r k.toNat`. -/
theorem zChoose_of_nonneg (r : R) {k : ℤ} (hk : 0 ≤ k) :
    zChoose r k = Ring.choose r k.toNat := by
  simp [zChoose, hk]

/-- At a negative integer lower index `Int.negSucc n`, `Combinatorics.zChoose r (Int.negSucc n)`
vanishes. -/
@[grind =]
theorem zChoose_negSucc (r : R) (n : ℕ) : zChoose r (Int.negSucc n) = 0 := by
  simp [zChoose]

end ZChoose

section ZChooseRing

variable {R : Type*} [NonAssocRing R] [Pow R ℕ] [BinomialRing R]

/-- Compatibility of `Combinatorics.zChoose` with `Nat.choose` on natural-number arguments. -/
@[grind =]
theorem zChoose_natCast [NatPowAssoc R] (a b : ℕ) :
    zChoose (a : R) (b : ℤ) = (a.choose b : R) := by
  rw [zChoose_natCast_right, Ring.choose_natCast]

/-- Evaluation of `Combinatorics.zChoose` at lower index `0`. -/
@[simp, grind =]
theorem zChoose_zero_right [NatPowAssoc R] (r : R) : zChoose r 0 = 1 := by
  rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl, zChoose_natCast_right, Ring.choose_zero_right]

/-- Evaluation of `Combinatorics.zChoose` at lower index `1`. -/
@[simp, grind =]
theorem zChoose_one_right [NatPowAssoc R] (r : R) : zChoose r 1 = r := by
  rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, zChoose_natCast_right, Ring.choose_one_right]

/-- Evaluation of `Combinatorics.zChoose` at upper argument `0` across all `k : ℤ`. -/
theorem zChoose_zero_left [NatPowAssoc R] (k : ℤ) :
    zChoose (0 : R) k = if k = 0 then 1 else 0 := by
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · simp [hk, hk.ne]
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = ((m + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    rw [zChoose_natCast_right, Ring.choose_zero_succ]
    simp only [Nat.cast_add, Nat.cast_one]
    split_ifs <;> [omega; rfl]

/-- Global Pascal recurrence for `Combinatorics.zChoose` across all `r : R` and `k : ℤ`. -/
theorem zChoose_succ_succ [NatPowAssoc R] (r : R) (k : ℤ) :
    zChoose (r + 1) (k + 1) = zChoose r k + zChoose r (k + 1) := by
  rcases lt_trichotomy k (-1) with hk | rfl | hk
  · have hk0 : k < 0 := by omega
    have hk1 : k + 1 < 0 := by omega
    rw [zChoose_of_neg (r + 1) hk1, zChoose_of_neg r hk0, zChoose_of_neg r hk1, add_zero]
  · simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℕ) := ⟨k.toNat, by omega⟩
    exact_mod_cast Ring.choose_succ_succ r m

end ZChooseRing

section RingHom

/-- Ring homomorphisms between binomial rings preserve `Combinatorics.zChoose`. -/
theorem map_zChoose {R S F : Type*} [Ring R] [Ring S] [BinomialRing R] [BinomialRing S]
    [FunLike F R S] [RingHomClass F R S] (f : F) (r : R) (k : ℤ) :
    f (zChoose r k) = zChoose (f r) k := by
  by_cases hk : 0 ≤ k
  · rw [zChoose_of_nonneg r hk, zChoose_of_nonneg (f r) hk, Ring.map_choose]
  · have hneg : k < 0 := not_le.mp hk
    simp [zChoose_of_neg _ hneg]

end RingHom

section Absorption

variable {R : Type*} [CommRing R] [BinomialRing R]

/-- Unconditional diagonal Pascal telescoping sum for `Combinatorics.zChoose`. -/
theorem zChoose_add_sum_range (r : R) (k : ℤ) (N : ℕ) :
    zChoose r (k - 1) + ∑ j ∈ Finset.range N, zChoose (r + (j : R)) (k + (j : ℤ)) =
      zChoose (r + (N : R)) (k + (N : ℤ) - 1) := by
  induction N with
  | zero =>
    simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    have harg : k + (N : ℤ) - 1 = (k + (N : ℤ)) - 1 := by ring
    rw [harg]
    have hpas :
        zChoose (r + (N : R)) ((k + (N : ℤ)) - 1) + zChoose (r + (N : R)) (k + (N : ℤ)) =
          zChoose ((r + (N : R)) + 1) (k + (N : ℤ)) := by
      simpa [sub_add_cancel] using (zChoose_succ_succ (r + (N : R)) ((k + (N : ℤ)) - 1)).symm
    rw [hpas]
    congr 1 <;> push_cast <;> ring

/-- Unconditional one-step absorption identity: $k \binom{r}{k} = r \binom{r - 1}{k - 1}$ for all
`r : R` and `k : ℤ`. -/
theorem intCast_mul_zChoose (r : R) (k : ℤ) :
    (k : R) * zChoose r k = r * zChoose (r - 1) (k - 1) := by
  rcases le_or_gt k 0 with hk | hk
  · rcases eq_or_lt_of_le hk with rfl | hklt
    · simp
    · have hk1 : k - 1 < 0 := by omega
      simp [hklt, hk1]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = ((m + 1 : ℕ) : ℤ) := ⟨(k - 1).toNat, by omega⟩
    have hsmul := Ring.choose_smul_choose r (Nat.succ_pos m)
    rw [nsmul_eq_mul, Ring.choose_one_right] at hsmul
    rw [show m.succ.choose (Nat.succ 0) = m.succ from Nat.choose_one_right m.succ,
      show m.succ - Nat.succ 0 = m by omega] at hsmul
    rw [zChoose_natCast_right]
    have hksub : ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) := by omega
    rw [hksub, zChoose_natCast_right]
    exact_mod_cast hsmul

/-- Unconditional two-step absorption identity:
$k(k - 1)\binom{r}{k} = r(r - 1)\binom{r - 2}{k - 2}$ for all `r : R` and `k : ℤ`. -/
theorem intCast_mul_sub_one_mul_zChoose (r : R) (k : ℤ) :
    (k : R) * ((k : R) - 1) * zChoose r k = r * (r - 1) * zChoose (r - 2) (k - 2) := by
  have h1 := intCast_mul_zChoose r k
  have h2 := intCast_mul_zChoose (r - 1) (k - 1)
  have hsub_r : r - 1 - 1 = r - 2 := by ring
  have hsub_k : ((k - 1 : ℤ) : R) = (k : R) - 1 := by push_cast; ring
  have hsub_k2 : k - 1 - 1 = k - 2 := by omega
  rw [hsub_r, hsub_k, hsub_k2] at h2
  calc
    (k : R) * ((k : R) - 1) * zChoose r k
      = ((k : R) - 1) * ((k : R) * zChoose r k) := by ring
    _ = r * (((k : R) - 1) * zChoose (r - 1) (k - 1)) := by rw [h1]; ring
    _ = r * ((r - 1) * zChoose (r - 2) (k - 2)) := by rw [h2]
    _ = r * (r - 1) * zChoose (r - 2) (k - 2) := by ring

/-- Unconditional three-step absorption identity:
$k(k - 1)(k - 2)\binom{r}{k} = r(r - 1)(r - 2)\binom{r - 3}{k - 3}$ for all `r : R` and `k : ℤ`.
-/
theorem intCast_mul_sub_one_mul_sub_two_mul_zChoose (r : R) (k : ℤ) :
    (k : R) * ((k : R) - 1) * ((k : R) - 2) * zChoose r k =
      r * (r - 1) * (r - 2) * zChoose (r - 3) (k - 3) := by
  have h1 := intCast_mul_sub_one_mul_zChoose r k
  have h2 := intCast_mul_zChoose (r - 2) (k - 2)
  have hsub_r : r - 2 - 1 = r - 3 := by ring
  have hsub_k : ((k - 2 : ℤ) : R) = (k : R) - 2 := by push_cast; ring
  have hsub_k2 : k - 2 - 1 = k - 3 := by omega
  rw [hsub_r, hsub_k, hsub_k2] at h2
  calc
    (k : R) * ((k : R) - 1) * ((k : R) - 2) * zChoose r k
      = ((k : R) - 2) * ((k : R) * ((k : R) - 1) * zChoose r k) := by ring
    _ = r * (r - 1) * (((k : R) - 2) * zChoose (r - 2) (k - 2)) := by rw [h1]; ring
    _ = r * (r - 1) * ((r - 2) * zChoose (r - 3) (k - 3)) := by rw [h2]
    _ = r * (r - 1) * (r - 2) * zChoose (r - 3) (k - 3) := by ring

/-- Ring trinomial revision into `Combinatorics.zChoose` holding unconditionally for all
`a k c : ℕ`. -/
theorem nat_choose_mul_choose_eq_zChoose (a k c : ℕ) :
    (a.choose k : R) * (k.choose c : R) =
      (a.choose c : R) * zChoose ((a : R) - (c : R)) ((k : ℤ) - (c : ℤ)) := by
  rcases le_or_gt c k with hck | hck
  · have hsub_k : ((k : ℤ) - (c : ℤ)) = ((k - c : ℕ) : ℤ) := by omega
    rw [hsub_k, zChoose_natCast_right]
    rcases le_or_gt c a with hca | hca
    · have hsub_a : (a : R) - (c : R) = ((a - c : ℕ) : R) := by
        rw [← Nat.cast_sub hca]
      rw [hsub_a, Ring.choose_natCast, ← Nat.cast_mul, ← Nat.cast_mul, Nat.choose_mul hck]
    · rw [Nat.choose_eq_zero_of_lt hca, Nat.cast_zero, zero_mul,
        Nat.choose_eq_zero_of_lt (lt_of_lt_of_le hca hck), Nat.cast_zero, zero_mul]
  · have hneg : (k : ℤ) - (c : ℤ) < 0 := by omega
    rw [Nat.choose_eq_zero_of_lt hck, Nat.cast_zero, mul_zero, zChoose_of_neg _ hneg, mul_zero]

end Absorption

section FallingFactorialSum

variable {R : Type*} [Field R] [CharZero R]

/-- Falling-factorial weighted binomial sum over `Finset.Iic d`:
$\sum_{j=0}^d (j)_{(m)} \binom{d}{j} = (d)_{(m)} 2^{(d : \mathbb{Z}) - m}$ in any
characteristic-zero field, holding for all `d m : ℕ` (including `d < m`). -/
theorem sum_Iic_descFactorial_mul_choose (d m : ℕ) :
    ∑ j ∈ Finset.Iic d, ((j.descFactorial m * d.choose j : ℕ) : R) =
      (d.descFactorial m : R) * (2 : R) ^ ((d : ℤ) - (m : ℤ)) := by
  rcases lt_or_ge d m with hdm | hdm
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hdm, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    have hjle : j ≤ d := Finset.mem_Iic.mp hj
    rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_le_of_lt hjle hdm), zero_mul, Nat.cast_zero]
  · have hsub : Finset.Icc m d ⊆ Finset.Iic d := fun j hj ↦
      Finset.mem_Iic.mpr (Finset.mem_Icc.mp hj).2
    have hvan : ∀ j ∈ Finset.Iic d, j ∉ Finset.Icc m d →
        ((j.descFactorial m * d.choose j : ℕ) : R) = 0 := by
      intro j hj hnj
      have hjle : j ≤ d := Finset.mem_Iic.mp hj
      have hjlt : j < m := by
        by_contra hge
        exact hnj (Finset.mem_Icc.mpr ⟨not_lt.mp hge, hjle⟩)
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr hjlt, zero_mul, Nat.cast_zero]
    rw [← Finset.sum_subset hsub hvan]
    have hbij :
        (∑ j ∈ Finset.Icc m d, ((j.descFactorial m * d.choose j : ℕ) : R)) =
          ∑ u ∈ Finset.range (d - m + 1),
            (d.descFactorial m : R) * ((d - m).choose u : R) := by
      refine Finset.sum_nbij' (fun j ↦ j - m) (fun u ↦ m + u) ?_ ?_ ?_ ?_ ?_
      · intro j hj
        obtain ⟨_, hjd⟩ := Finset.mem_Icc.mp hj
        exact Finset.mem_range.mpr (by omega)
      · intro u hu
        have hud := Finset.mem_range.mp hu
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      · intro j hj
        have hmj := (Finset.mem_Icc.mp hj).1
        omega
      · intro u _
        omega
      · intro j hj
        have hmj := (Finset.mem_Icc.mp hj).1
        have hmul := Nat.descFactorial_mul_choose hmj d
        have hcast : ((j.descFactorial m * d.choose j : ℕ) : R) =
            (d.descFactorial m : R) * ((d - m).choose (j - m) : R) := by
          exact_mod_cast hmul
        exact hcast
    rw [hbij, ← Finset.mul_sum]
    have hpow : (∑ u ∈ Finset.range (d - m + 1), ((d - m).choose u : R)) =
        (2 : R) ^ ((d : ℤ) - (m : ℤ)) := by
      have hnat : (∑ u ∈ Finset.range (d - m + 1), (d - m).choose u) = 2 ^ (d - m) :=
        Nat.sum_range_choose (d - m)
      have hcast : (∑ u ∈ Finset.range (d - m + 1), ((d - m).choose u : R)) =
          ((2 ^ (d - m) : ℕ) : R) := by
        exact_mod_cast hnat
      rw [hcast, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast (2 : R) (d - m)]
      congr 1
      omega
    rw [hpow]

end FallingFactorialSum

end Combinatorics
