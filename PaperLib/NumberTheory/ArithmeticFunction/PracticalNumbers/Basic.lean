/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ArithmeticFunction.Zumkeller

/-!
# Practical Numbers: Definition and Basic Divisibility Obstructions

Foundational definition, characterizations, computable decidability, parity obstruction, doubling
closure, and small positive and negative witnesses for practical numbers
(`PaperLib.Nat.IsPractical`), built on `Nat.SubsetSum` from
`PaperLib.NumberTheory.ArithmeticFunction.Zumkeller`.

## Main declarations

- `PaperLib.Nat.IsPractical`, `PaperLib.Nat.isPractical_def`, `PaperLib.Nat.isPractical_iff`,
  `PaperLib.Nat.isPractical_iff_forall_lt`, `PaperLib.Nat.instDecidablePredIsPractical`:
  definition, characterizations, and computable decidability of practical numbers.
- `PaperLib.Nat.IsPractical.pos`, `PaperLib.Nat.IsPractical.ne_zero`,
  `PaperLib.Nat.not_isPractical_zero`, `PaperLib.Nat.isPractical_one`,
  `PaperLib.Nat.isPractical_two`: positivity and base cases `0`, `1`, `2`.
- `PaperLib.Nat.IsPractical.two_dvd_of_one_lt`, `PaperLib.Nat.IsPractical.even_of_one_lt`,
  `PaperLib.Nat.not_isPractical_of_odd_of_one_lt`:
  parity obstruction showing every practical number `> 1` is even.
- `PaperLib.Nat.IsPractical.two_mul`, `PaperLib.Nat.IsPractical.mul_two`,
  `PaperLib.Nat.IsPractical.two_pow`, `PaperLib.Nat.IsPractical.mul_two_pow`:
  closure under doubling and multiplication by powers of `2`.
- `PaperLib.Nat.isPractical_four`, `PaperLib.Nat.isPractical_six`,
  `PaperLib.Nat.isPractical_eight`, `PaperLib.Nat.isPractical_twelve`,
  `PaperLib.Nat.not_isPractical_three`, `PaperLib.Nat.not_isPractical_five`,
  `PaperLib.Nat.not_isPractical_seven`, `PaperLib.Nat.not_isPractical_nine`,
  `PaperLib.Nat.not_isPractical_ten`: concrete small practical and non-practical witnesses.

## References

* Elchin Hasanalizade, *Remark on a paper by Wu*, arXiv:2206.10354 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open Finset
open _root_.Nat (SubsetSum subsetSum_iff subsetSum_zero one_mem_divisors pos_of_mem_divisors
  dvd_of_mem_divisors mem_divisors)

/-! ### Definition and Basic API -/

section Basic

/-- A natural number `n` is *practical* if `0 < n` and every positive integer `m < n` is a
subset sum of the positive divisors of `n`. -/
@[expose]
def IsPractical (n : ℕ) : Prop :=
  0 < n ∧ ∀ m : ℕ, 0 < m → m < n → SubsetSum n.divisors m

/-- Definitional equality for `PaperLib.Nat.IsPractical`. -/
theorem isPractical_def (n : ℕ) :
    IsPractical n = (0 < n ∧ ∀ m : ℕ, 0 < m → m < n → SubsetSum n.divisors m) := rfl

/-- Characterization of `PaperLib.Nat.IsPractical` in terms of `Nat.SubsetSum`. -/
@[grind =]
theorem isPractical_iff {n : ℕ} :
    IsPractical n ↔ 0 < n ∧ ∀ m : ℕ, 0 < m → m < n → SubsetSum n.divisors m := Iff.rfl

/-- A natural number `n` is practical if and only if `0 < n` and every natural number `m < n`
(including `0`) is a subset sum of `n.divisors`. -/
theorem isPractical_iff_forall_lt {n : ℕ} :
    IsPractical n ↔ 0 < n ∧ ∀ m < n, SubsetSum n.divisors m := by
  rw [isPractical_iff]
  refine and_congr_right fun _ ↦ ⟨fun h m hm ↦ ?_, fun h m _ hm ↦ h m hm⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · exact subsetSum_zero n.divisors
  · exact h m hmpos hm

/-- Computable decidability of `PaperLib.Nat.IsPractical` via `Finset.Ioo 0 n` and
`n.divisors.powerset`. -/
instance instDecidablePredIsPractical : DecidablePred IsPractical := fun n ↦
  have hdec : Decidable (∀ m ∈ Finset.Ioo 0 n, ∃ S ∈ n.divisors.powerset, ∑ d ∈ S, d = m) :=
    @Finset.decidableDforallFinset _ (Finset.Ioo 0 n) _ fun _ _ ↦ inferInstance
  decidable_of_iff
    (0 < n ∧ ∀ m ∈ Finset.Ioo 0 n, ∃ S ∈ n.divisors.powerset, ∑ d ∈ S, d = m)
    (by simp [isPractical_iff, subsetSum_iff])

/-- Every practical number is positive. -/
theorem IsPractical.pos {n : ℕ} (h : IsPractical n) : 0 < n := h.1

/-- Every practical number is nonzero. -/
theorem IsPractical.ne_zero {n : ℕ} (h : IsPractical n) : n ≠ 0 := h.pos.ne'

/-- `0` is not a practical number. -/
@[simp, grind .]
theorem not_isPractical_zero : ¬ IsPractical 0 := fun h ↦ lt_irrefl 0 h.pos

/-- `1` is a practical number. -/
@[simp, grind .]
theorem isPractical_one : IsPractical 1 :=
  ⟨by omega, fun _ hm hlt ↦ by omega⟩

/-- `2` is a practical number. -/
@[simp, grind .]
theorem isPractical_two : IsPractical 2 := by
  refine isPractical_iff.mpr ⟨by omega, fun m hm hlt ↦ ?_⟩
  obtain rfl : m = 1 := by omega
  exact subsetSum_iff.mpr ⟨{1}, singleton_subset_iff.mpr (one_mem_divisors.mpr (by omega)), by simp⟩

end Basic

/-! ### Parity Obstruction -/

section Parity

/-- Every practical number `n > 1` is divisible by `2`. -/
theorem IsPractical.two_dvd_of_one_lt {n : ℕ} (hn : 1 < n) (h : IsPractical n) : 2 ∣ n := by
  by_contra hndvd
  have hn_gt : 2 < n := by
    rcases Nat.lt_trichotomy n 2 with hlt | rfl | hgt
    · omega
    · exact absurd dvd_rfl hndvd
    · exact hgt
  rcases subsetSum_iff.mp ((isPractical_iff.mp h).2 2 (by omega) hn_gt) with ⟨S, hS, hsum⟩
  have hsub : S ⊆ {1} := fun d hd ↦ by
    have hle : d ≤ 2 := hsum ▸ single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hd
    have hdpos : 0 < d := pos_of_mem_divisors (hS hd)
    have hdvd : d ∣ n := dvd_of_mem_divisors (hS hd)
    rcases (by omega : d = 1 ∨ d = 2) with rfl | rfl
    · exact mem_singleton_self 1
    · exact absurd hdvd hndvd
  have hsum_le : ∑ d ∈ S, d ≤ ∑ d ∈ ({1} : Finset ℕ), d := sum_le_sum_of_subset hsub
  simp only [sum_singleton] at hsum_le
  omega

/-- Every practical number `n > 1` is even. -/
theorem IsPractical.even_of_one_lt {n : ℕ} (hn : 1 < n) (h : IsPractical n) : Even n :=
  even_iff_two_dvd.mpr (h.two_dvd_of_one_lt hn)

/-- No odd number `n > 1` is practical. -/
theorem not_isPractical_of_odd_of_one_lt {n : ℕ} (hn : 1 < n) (hodd : Odd n) :
    ¬ IsPractical n :=
  fun h ↦ (Nat.not_even_iff_odd.mpr hodd) (h.even_of_one_lt hn)

end Parity

/-! ### Doubling and Powers of Two -/

section Doubling

/-- If `n` is practical, then `2 * n` is practical. -/
theorem IsPractical.two_mul {n : ℕ} (h : IsPractical n) : IsPractical (2 * n) := by
  have hnpos : 0 < n := h.pos
  have h2npos : 0 < 2 * n := by omega
  refine isPractical_iff.mpr ⟨h2npos, fun m hmpos hmlt ↦ ?_⟩
  by_cases hmhalf : m / 2 = 0
  · obtain rfl : m = 1 := by omega
    exact subsetSum_iff.mpr
      ⟨{1}, singleton_subset_iff.mpr (one_mem_divisors.mpr h2npos.ne'), sum_singleton _ _⟩
  · have hqpos : 0 < m / 2 := Nat.pos_of_ne_zero hmhalf
    have hqlt : m / 2 < n := by omega
    rcases subsetSum_iff.mp ((isPractical_iff.mp h).2 (m / 2) hqpos hqlt) with ⟨S, hS, hSsum⟩
    let S' : Finset ℕ := S.image (2 * ·)
    have hS'_sub : S' ⊆ (2 * n).divisors := fun x hx ↦ by
      rcases mem_image.mp hx with ⟨d, hd, rfl⟩
      exact mem_divisors.mpr ⟨Nat.mul_dvd_mul_left 2 (dvd_of_mem_divisors (hS hd)), h2npos.ne'⟩
    have hinj : Set.InjOn (2 * ·) (S : Set ℕ) :=
      fun _ _ _ _ heq ↦ Nat.eq_of_mul_eq_mul_left (by omega) heq
    have hS'_sum : ∑ x ∈ S', x = 2 * (m / 2) := by
      rw [sum_image hinj, ← mul_sum, hSsum]
    have h1_notMem : 1 ∉ S' := fun h1 ↦ by
      rcases mem_image.mp h1 with ⟨d, _, heq⟩
      omega
    by_cases hmod : m % 2 = 0
    · exact subsetSum_iff.mpr ⟨S', hS'_sub, by omega⟩
    · refine subsetSum_iff.mpr ⟨insert 1 S', ?_, ?_⟩
      · exact insert_subset_iff.mpr ⟨one_mem_divisors.mpr h2npos.ne', hS'_sub⟩
      · rw [sum_insert h1_notMem, hS'_sum]
        omega

/-- If `n` is practical, then `n * 2` is practical. -/
theorem IsPractical.mul_two {n : ℕ} (h : IsPractical n) : IsPractical (n * 2) := by
  rw [mul_comm]
  exact h.two_mul

/-- Every power of `2` is a practical number. -/
theorem IsPractical.two_pow (a : ℕ) : IsPractical (2 ^ a) := by
  induction a with
  | zero => rw [pow_zero]; exact isPractical_one
  | succ a ih => rw [pow_succ]; exact ih.mul_two

/-- If `n` is practical, then `n * 2 ^ a` is practical for every `a`. -/
theorem IsPractical.mul_two_pow {n : ℕ} (h : IsPractical n) (a : ℕ) :
    IsPractical (n * 2 ^ a) := by
  induction a with
  | zero => rw [pow_zero, mul_one]; exact h
  | succ a ih => rw [pow_succ, ← mul_assoc]; exact ih.mul_two

end Doubling

/-! ### Concrete Witnesses -/

section Witnesses

/-- `4` is a practical number. -/
theorem isPractical_four : IsPractical 4 :=
  show IsPractical (2 * 2) from isPractical_two.two_mul

/-- `6` is a practical number. -/
theorem isPractical_six : IsPractical 6 := by decide

/-- `8` is a practical number. -/
theorem isPractical_eight : IsPractical 8 :=
  show IsPractical (2 * 4) from isPractical_four.two_mul

/-- `12` is a practical number. -/
theorem isPractical_twelve : IsPractical 12 :=
  show IsPractical (2 * 6) from isPractical_six.two_mul

/-- `3` is not a practical number. -/
theorem not_isPractical_three : ¬ IsPractical 3 :=
  not_isPractical_of_odd_of_one_lt (by omega) ⟨1, by omega⟩

/-- `5` is not a practical number. -/
theorem not_isPractical_five : ¬ IsPractical 5 :=
  not_isPractical_of_odd_of_one_lt (by omega) ⟨2, by omega⟩

/-- `7` is not a practical number. -/
theorem not_isPractical_seven : ¬ IsPractical 7 :=
  not_isPractical_of_odd_of_one_lt (by omega) ⟨3, by omega⟩

/-- `9` is not a practical number. -/
theorem not_isPractical_nine : ¬ IsPractical 9 :=
  not_isPractical_of_odd_of_one_lt (by omega) ⟨4, by omega⟩

/-- `10` is not a practical number (since `4` is not a subset sum of `10.divisors`). -/
theorem not_isPractical_ten : ¬ IsPractical 10 := by
  intro h
  rcases subsetSum_iff.mp ((isPractical_iff.mp h).2 4 (by omega) (by omega)) with ⟨S, hS, hsum⟩
  have hsub : S ⊆ {1, 2} := fun d hd ↦ by
    have hle : d ≤ 4 := hsum ▸ single_le_sum (f := id) (fun _ _ ↦ Nat.zero_le _) hd
    have hdpos : 0 < d := pos_of_mem_divisors (hS hd)
    have hdvd : d ∣ 10 := dvd_of_mem_divisors (hS hd)
    rcases (by omega : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4) with rfl | rfl | rfl | rfl
    · simp
    · simp
    · exact absurd (Nat.dvd_iff_mod_eq_zero.mp hdvd) (by omega)
    · exact absurd (Nat.dvd_iff_mod_eq_zero.mp hdvd) (by omega)
  have hsum_le : ∑ d ∈ S, d ≤ ∑ d ∈ ({1, 2} : Finset ℕ), d := sum_le_sum_of_subset hsub
  simp only [sum_pair (by omega : (1 : ℕ) ≠ 2)] at hsum_le
  omega

end Witnesses

end PaperLib.Nat
