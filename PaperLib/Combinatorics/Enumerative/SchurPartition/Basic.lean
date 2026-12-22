module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic

import TauCeti.Combinatorics.Enumerative.Partition.Basic

/-!
# Schur Partitions, Weighted Bounded Refinements, and Odd Partitions with Multiplicity at Most Two

Combinatorial foundations (under standard Lean axioms) of Schur's 1926 partition theorem and
Andrews' weighted bounded refinement directly on Mathlib's canonical `Nat.Partition n`.

A partition `p : n.Partition` is a **Schur partition** (`PaperLib.Nat.Partition.IsSchur`) if its
parts are pairwise distinct, any two distinct parts differ by at least `3`, and no two consecutive
multiples of `3` both occur as parts. Following Alladi and Andrews, each Schur partition carries
the even-weighted length `schurWeight p = p.parts.card + (p.parts.filter Even).card` counting odd
parts with weight `1` and even parts with weight `2`. Filtering by weight `m` and part bound `N : ℤ`
gives `schurWeighted m n` (`\mathcal{D}(m, n)`) and `schurWeightedBounded N m n`
(`\mathcal{D}_N(m, n)`) with counts `schurWeightedBoundedCount N m n` (`D_N(m, n)`). On the dual
side, `PaperLib.Nat.Partition.IsOddAtMostTwice` characterizes partitions of `n` into odd parts
occurring at most twice (`oddAtMostTwice n`, `\mathcal{C}(n)`), refined by part count `m`
(`oddAtMostTwiceOfCard m n`, `C(m, n)`).

## Main definitions

- `PaperLib.Nat.Partition.dvdIndicator`, `PaperLib.Nat.Partition.IsSchur`,
  `PaperLib.Nat.Partition.instDecidableIsSchur`, `PaperLib.Nat.Partition.schurPartitions`,
  `PaperLib.Nat.Partition.schurWeight`, `PaperLib.Nat.Partition.schurWeighted`,
  `PaperLib.Nat.Partition.schurWeightedBounded`,
  `PaperLib.Nat.Partition.schurWeightedBoundedCount`
- `PaperLib.Nat.Partition.IsOddAtMostTwice`,
  `PaperLib.Nat.Partition.instDecidableIsOddAtMostTwice`, `PaperLib.Nat.Partition.oddAtMostTwice`,
  `PaperLib.Nat.Partition.oddAtMostTwiceOfCard`
- `PaperLib.Nat.Partition.schurWeightedBoundedWithMaxEquiv`,
  `PaperLib.Nat.Partition.oddAtMostTwicePeelEquiv`
- `PaperLib.Nat.Partition.sixThree`, `PaperLib.Nat.Partition.threeThreeThree`,
  `PaperLib.Nat.Partition.nineThree`

## Main results

- `PaperLib.Nat.Partition.isSchur_iff_sort`, `PaperLib.Nat.Partition.IsSchur.of_le`,
  `PaperLib.Nat.Partition.schurWeight_le`, `PaperLib.Nat.Partition.schurWeight_mod_two`,
  `PaperLib.Nat.Partition.card_parts_mod_two_of_isOddAtMostTwice`
- `PaperLib.Nat.Partition.schurWeightedBounded_of_nonpos`,
  `PaperLib.Nat.Partition.schurWeightedBoundedCount_of_nonpos`,
  `PaperLib.Nat.Partition.schurWeightedBoundedCount_one_left`,
  `PaperLib.Nat.Partition.schurWeightedBounded_mono`,
  `PaperLib.Nat.Partition.schurWeightedBoundedCount_mono`,
  `PaperLib.Nat.Partition.schurWeightedBounded_eq_schurWeighted`,
  `PaperLib.Nat.Partition.schurWeightedBoundedCount_eq_card_schurWeighted`,
  `PaperLib.Nat.Partition.schurWeightedBoundedCount_eq_zero_of_two_mul_lt`,
  `PaperLib.Nat.Partition.schurWeightedBoundedCount_eq_zero_of_two_mul_toNat_lt`,
  `PaperLib.Nat.Partition.schurWeightedBoundedCount_eq_zero_of_sum_Icc_lt`,
  `PaperLib.Nat.Partition.schurWeightedBoundedCount_eq_zero_of_sq_lt`,
  `PaperLib.Nat.Partition.card_schurPartitions_eq_sum_schurWeighted`,
  `PaperLib.Nat.Partition.card_oddAtMostTwice_eq_sum_oddAtMostTwiceOfCard`
- `PaperLib.Nat.Partition.schurWeightedBoundedCount_rec`,
  `PaperLib.Nat.Partition.card_oddAtMostTwiceOfCard_rec`,
  `PaperLib.Nat.Partition.exists_gap_three_not_isSchur_nine`,
  `PaperLib.Nat.Partition.card_oddAtMostTwice_nine`,
  `PaperLib.Nat.Partition.card_schurPartitions_nine`,
  `PaperLib.Nat.Partition.card_oddAtMostTwice_eleven`,
  `PaperLib.Nat.Partition.card_schurPartitions_eleven`

## References

- G. E. Andrews, *A new generalization of Schur's second partition theorem*, Acta Arith. **14**
  (1968), 429–434, `doi:10.4064/aa-14-4-429-434`.
- G. E. Andrews, *The Theory of Partitions*, Cambridge University Press, 1984,
  `doi:10.1017/cbo9780511608650`.
- K. Alladi and B. Gordon, *Generalizations of Schur's partition theorem*, Manuscripta Math. **79**
  (1993), 113–126, `doi:10.1007/bf02568332`.
- R. P. Stanley, *Enumerative Combinatorics, Vol. 1*, Cambridge University Press, 1997,
  `doi:10.1017/cbo9780511805967`.
- I. Pak, *Partition bijections, a survey*, Ramanujan J. **12** (2006), 5–75,
  `doi:10.1007/s11139-006-9576-1`.
* Yazan Alamoudi, *On a nonnegativity conjecture of Andrews*, arXiv:2508.10871 (2025) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat.Partition

open _root_.Nat.Partition

/-! ### Section 1: Definitions & Decidability -/

/-- Divisibility indicator `\chi_k(N) \in \{0, 1\}`, equal to `1` if `(k : ℤ) ∣ N` else `0`. -/
@[expose] def dvdIndicator (k : ℕ) (N : ℤ) : ℕ :=
  if (k : ℤ) ∣ N then 1 else 0

/-- Definitional expansion of `PaperLib.Nat.Partition.dvdIndicator`. -/
theorem dvdIndicator_def (k : ℕ) (N : ℤ) :
    dvdIndicator k N = if (k : ℤ) ∣ N then 1 else 0 := rfl

/-- `dvdIndicator k N = 1` when `(k : ℤ) ∣ N`. -/
@[simp, grind =]
theorem dvdIndicator_of_dvd {k : ℕ} {N : ℤ} (h : (k : ℤ) ∣ N) : dvdIndicator k N = 1 := by
  simp [dvdIndicator_def, h]

/-- `dvdIndicator k N = 0` when `¬ (k : ℤ) ∣ N`. -/
@[simp, grind =]
theorem dvdIndicator_of_not_dvd {k : ℕ} {N : ℤ} (h : ¬ (k : ℤ) ∣ N) : dvdIndicator k N = 0 := by
  simp [dvdIndicator_def, h]

/-- `PaperLib.Nat.Partition.dvdIndicator` takes values at most `1`. -/
theorem dvdIndicator_le_one (k : ℕ) (N : ℤ) : dvdIndicator k N ≤ 1 := by
  rw [dvdIndicator_def]; split_ifs <;> omega

/-- `dvdIndicator k N = 1` if and only if `(k : ℤ) ∣ N`. -/
@[grind =]
theorem dvdIndicator_eq_one_iff {k : ℕ} {N : ℤ} : dvdIndicator k N = 1 ↔ (k : ℤ) ∣ N := by
  rw [dvdIndicator_def]; split_ifs with h <;> simp [h]

/-- `dvdIndicator k N = 0` if and only if `¬ (k : ℤ) ∣ N`. -/
@[grind =]
theorem dvdIndicator_eq_zero_iff {k : ℕ} {N : ℤ} : dvdIndicator k N = 0 ↔ ¬ (k : ℤ) ∣ N := by
  rw [dvdIndicator_def]; split_ifs with h <;> simp [h]

/-- At `N = 0`, `dvdIndicator k 0 = 1` for every `k : ℕ`. -/
theorem dvdIndicator_zero_right (k : ℕ) : dvdIndicator k 0 = 1 :=
  dvdIndicator_of_dvd (dvd_zero (k : ℤ))

/-- At `k = 1`, `dvdIndicator 1 N = 1` for every `N : ℤ`. -/
theorem dvdIndicator_one_left (N : ℤ) : dvdIndicator 1 N = 1 :=
  dvdIndicator_of_dvd (by simp)

/-- On natural numbers cast to `ℤ`, `dvdIndicator k (n : ℤ)` reduces to `k ∣ n` in `ℕ`. -/
theorem dvdIndicator_natCast (k n : ℕ) :
    dvdIndicator k (n : ℤ) = if k ∣ n then 1 else 0 := by
  simp [dvdIndicator_def, Int.ofNat_dvd]

/-- Periodicity of `dvdIndicator k` under adding integer multiples of `k`. -/
theorem dvdIndicator_add_mul_self (k : ℕ) (N m : ℤ) :
    dvdIndicator k (N + m * (k : ℤ)) = dvdIndicator k N := by
  simp only [dvdIndicator_def, dvd_add_left (dvd_mul_left (k : ℤ) m)]

/-- Periodicity of `dvdIndicator k` under subtracting integer multiples of `k`. -/
theorem dvdIndicator_sub_mul_self (k : ℕ) (N m : ℤ) :
    dvdIndicator k (N - m * (k : ℤ)) = dvdIndicator k N := by
  rw [sub_eq_add_neg, ← neg_mul, dvdIndicator_add_mul_self]

/-- Parity specialization: `dvdIndicator 2 N = 1` for even `N : ℤ`. -/
theorem dvdIndicator_two_of_even {N : ℤ} (h : Even N) : dvdIndicator 2 N = 1 := by
  obtain ⟨q, rfl⟩ := h; exact dvdIndicator_of_dvd ⟨q, by omega⟩

/-- Parity specialization: `dvdIndicator 2 N = 0` for odd `N : ℤ`. -/
theorem dvdIndicator_two_of_odd {N : ℤ} (h : Odd N) : dvdIndicator 2 N = 0 := by
  obtain ⟨q, rfl⟩ := h; apply dvdIndicator_of_not_dvd; rintro ⟨c, hc⟩; omega

/-- Parity characterization: `dvdIndicator 2 N = 1` iff `N % 2 = 0`. -/
theorem dvdIndicator_two_eq_one_iff {N : ℤ} : dvdIndicator 2 N = 1 ↔ N % 2 = 0 := by
  rw [dvdIndicator_eq_one_iff, Nat.cast_ofNat, Int.dvd_iff_emod_eq_zero]

/-- Parity characterization: `dvdIndicator 2 N = 0` iff `N % 2 = 1`. -/
theorem dvdIndicator_two_eq_zero_iff {N : ℤ} : dvdIndicator 2 N = 0 ↔ N % 2 = 1 := by
  rw [dvdIndicator_eq_zero_iff, Nat.cast_ofNat, Int.dvd_iff_emod_eq_zero]; omega

/-- Natural-cast parity specialization: `dvdIndicator 2 (a : ℤ)` equals `1` if `Even a` else `0`. -/
theorem dvdIndicator_two_natCast (a : ℕ) :
    dvdIndicator 2 (a : ℤ) = if Even a then 1 else 0 := by
  simp [dvdIndicator_natCast, even_iff_two_dvd]

/-- Mod-`3` characterization: `dvdIndicator 3 N = 1` iff `N % 3 = 0`. -/
theorem dvdIndicator_three_eq_one_iff {N : ℤ} : dvdIndicator 3 N = 1 ↔ N % 3 = 0 := by
  rw [dvdIndicator_eq_one_iff, Nat.cast_ofNat, Int.dvd_iff_emod_eq_zero]

/-- Mod-`3` characterization: `dvdIndicator 3 N = 0` iff `N % 3 ≠ 0`. -/
theorem dvdIndicator_three_eq_zero_iff {N : ℤ} : dvdIndicator 3 N = 0 ↔ N % 3 ≠ 0 := by
  rw [dvdIndicator_eq_zero_iff, Nat.cast_ofNat, Int.dvd_iff_emod_eq_zero]

/-- Mod-`3` evaluation on `3 * q + r` when `¬ (3 : ℤ) ∣ r` gives `0`. -/
theorem dvdIndicator_three_mul_add_of_not_dvd (q : ℤ) {r : ℤ} (hr : ¬ (3 : ℤ) ∣ r) :
    dvdIndicator 3 (3 * q + r) = 0 :=
  dvdIndicator_of_not_dvd fun h ↦ hr ((dvd_add_right (dvd_mul_right 3 q)).mp h)

/-- A partition `p` of `n` is a **Schur partition** if its parts are pairwise distinct, any two
distinct parts differ by at least `3`, and no two consecutive multiples of `3` both occur. -/
@[expose] def IsSchur {n : ℕ} (p : n.Partition) : Prop :=
  p.parts.Nodup ∧
    (∀ a ∈ p.parts, ∀ b ∈ p.parts, a < b → a + 3 ≤ b) ∧
    ∀ k : ℕ, ¬ (3 * k ∈ p.parts ∧ 3 * (k + 1) ∈ p.parts)

/-- Definitional characterization of `PaperLib.Nat.Partition.IsSchur`. -/
theorem IsSchur_def {n : ℕ} (p : n.Partition) :
    IsSchur p ↔
      p.parts.Nodup ∧
        (∀ a ∈ p.parts, ∀ b ∈ p.parts, a < b → a + 3 ≤ b) ∧
        ∀ k : ℕ, ¬ (3 * k ∈ p.parts ∧ 3 * (k + 1) ∈ p.parts) := Iff.rfl

/-- Logical equivalence unfolding `PaperLib.Nat.Partition.IsSchur`. -/
@[grind =]
theorem isSchur_iff {n : ℕ} {p : n.Partition} :
    IsSchur p ↔
      p.parts.Nodup ∧
        (∀ a ∈ p.parts, ∀ b ∈ p.parts, a < b → a + 3 ≤ b) ∧
        ∀ k : ℕ, ¬ (3 * k ∈ p.parts ∧ 3 * (k + 1) ∈ p.parts) := Iff.rfl

/-- Decidability of `PaperLib.Nat.Partition.IsSchur`, bounding `k` by `k < n` via
`3 * (k + 1) ≤ n`. -/
instance instDecidableIsSchur {n : ℕ} (p : n.Partition) : Decidable (IsSchur p) :=
  decidable_of_iff
    (p.parts.Nodup ∧
      (∀ a ∈ p.parts, ∀ b ∈ p.parts, a < b → a + 3 ≤ b) ∧
      ∀ k ∈ Finset.range n, ¬ (3 * k ∈ p.parts ∧ 3 * (k + 1) ∈ p.parts))
    ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k ⟨hk0, hk1⟩ ↦ by
      have hle : 3 * (k + 1) ≤ n := le_of_mem_parts hk1
      exact h3 k (Finset.mem_range.mpr (by omega)) ⟨hk0, hk1⟩⟩,
     fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun k _ ↦ h3 k⟩⟩

/-- The empty partition of `0` is a Schur partition. -/
theorem isSchur_zero : IsSchur (default : (0 : ℕ).Partition) := by simp [isSchur_iff]

/-- The finite set `\mathcal{S}(n)` of Schur partitions of `n`. -/
@[expose] def schurPartitions (n : ℕ) : Finset n.Partition := Finset.univ.filter IsSchur

/-- Definitional expansion of `PaperLib.Nat.Partition.schurPartitions`. -/
theorem schurPartitions_def (n : ℕ) : schurPartitions n = Finset.univ.filter IsSchur := rfl

/-- Membership in `schurPartitions n` is equivalent to `IsSchur`. -/
@[simp, grind =]
theorem mem_schurPartitions {n : ℕ} {p : n.Partition} :
    p ∈ schurPartitions n ↔ IsSchur p := by simp [schurPartitions_def]

/-- At `n = 0`, `schurPartitions 0` consists solely of the empty partition `default`. -/
@[simp]
theorem schurPartitions_zero : schurPartitions 0 = {default} := by
  ext p; simp [Subsingleton.elim p default, isSchur_iff]

/-- Alladi--Andrews even-weighted length of `p`: `p.parts.card + (p.parts.filter Even).card`. -/
@[expose] def schurWeight {n : ℕ} (p : n.Partition) : ℕ :=
  p.parts.card + (p.parts.filter Even).card

/-- Definitional expansion of `PaperLib.Nat.Partition.schurWeight`. -/
theorem schurWeight_def {n : ℕ} (p : n.Partition) :
    schurWeight p = p.parts.card + (p.parts.filter Even).card := rfl

/-- The empty partition of `0` has `schurWeight = 0`. -/
@[simp]
theorem schurWeight_zero : schurWeight (default : (0 : ℕ).Partition) = 0 := by
  simp [schurWeight_def]

/-- Every partition of a positive integer `n > 0` has strictly positive `schurWeight`. -/
theorem schurWeight_pos_of_pos {n : ℕ} (hn : 0 < n) (p : n.Partition) : 0 < schurWeight p := by
  rw [schurWeight_def]
  have hne : p.parts ≠ 0 := fun h0 ↦ by
    have hs := p.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
  have hcard : 0 < p.parts.card := Multiset.card_pos.mpr hne; omega

/-- The Schur weight of `p` is at most twice its number of parts. -/
theorem schurWeight_le_two_mul_card {n : ℕ} (p : n.Partition) :
    schurWeight p ≤ 2 * p.parts.card := by
  rw [schurWeight_def]; have := Multiset.card_le_card (Multiset.filter_le Even p.parts); omega

/-- The Schur weight of any partition `p` of `n` is at most `2 * n`. -/
theorem schurWeight_le_two_mul {n : ℕ} (p : n.Partition) : schurWeight p ≤ 2 * n := by
  have h1 := schurWeight_le_two_mul_card p; have h2 := p.card_parts_le; omega

/-- The finite set `\mathcal{D}(m, n)` of Schur partitions of `n` of weight `m`. -/
@[expose] def schurWeighted (m n : ℕ) : Finset n.Partition :=
  (schurPartitions n).filter (fun p ↦ schurWeight p = m)

/-- Definitional expansion of `PaperLib.Nat.Partition.schurWeighted`. -/
theorem schurWeighted_def (m n : ℕ) :
    schurWeighted m n = (schurPartitions n).filter (fun p ↦ schurWeight p = m) := rfl

/-- Membership in `schurWeighted m n` means `IsSchur p` and `schurWeight p = m`. -/
@[simp, grind =]
theorem mem_schurWeighted {m n : ℕ} {p : n.Partition} :
    p ∈ schurWeighted m n ↔ IsSchur p ∧ schurWeight p = m := by
  rw [schurWeighted_def, Finset.mem_filter, mem_schurPartitions]

/-- The finite set `\mathcal{D}_N(m, n)` of Schur partitions of `n` of weight `m` with parts
`≤ N`. -/
@[expose] def schurWeightedBounded (N : ℤ) (m n : ℕ) : Finset n.Partition :=
  (schurWeighted m n).filter (fun p ↦ ∀ a ∈ p.parts, (a : ℤ) ≤ N)

/-- Definitional expansion of `PaperLib.Nat.Partition.schurWeightedBounded`. -/
theorem schurWeightedBounded_def (N : ℤ) (m n : ℕ) :
    schurWeightedBounded N m n =
      (schurWeighted m n).filter (fun p : n.Partition ↦ ∀ a ∈ p.parts, (a : ℤ) ≤ N) := rfl

/-- Membership characterization for `schurWeightedBounded N m n`. -/
@[simp, grind =]
theorem mem_schurWeightedBounded {N : ℤ} {m n : ℕ} {p : n.Partition} :
    p ∈ schurWeightedBounded N m n ↔
      IsSchur p ∧ schurWeight p = m ∧ ∀ a ∈ p.parts, (a : ℤ) ≤ N := by
  rw [schurWeightedBounded_def, Finset.mem_filter, mem_schurWeighted, and_assoc]

/-- The counting function `D_N(m, n) = |\mathcal{D}_N(m, n)|` of bounded weighted Schur
partitions. -/
@[expose] def schurWeightedBoundedCount (N : ℤ) (m n : ℕ) : ℕ :=
  (schurWeightedBounded N m n).card

/-- Definitional expansion of `PaperLib.Nat.Partition.schurWeightedBoundedCount`. -/
theorem schurWeightedBoundedCount_def (N : ℤ) (m n : ℕ) :
    schurWeightedBoundedCount N m n = (schurWeightedBounded N m n).card := rfl

/-- A partition `p` of `n` belongs to `\mathcal{C}(n)` (`IsOddAtMostTwice`) if every part is odd
and occurs with multiplicity at most `2`. -/
@[expose] def IsOddAtMostTwice {n : ℕ} (p : n.Partition) : Prop :=
  (∀ a ∈ p.parts, Odd a) ∧ ∀ a ∈ p.parts, p.parts.count a ≤ 2

/-- Definitional characterization of `PaperLib.Nat.Partition.IsOddAtMostTwice`. -/
theorem IsOddAtMostTwice_def {n : ℕ} (p : n.Partition) :
    IsOddAtMostTwice p ↔ (∀ a ∈ p.parts, Odd a) ∧ ∀ a ∈ p.parts, p.parts.count a ≤ 2 := Iff.rfl

/-- Logical equivalence unfolding `PaperLib.Nat.Partition.IsOddAtMostTwice`. -/
@[grind =]
theorem isOddAtMostTwice_iff {n : ℕ} {p : n.Partition} :
    IsOddAtMostTwice p ↔ (∀ a ∈ p.parts, Odd a) ∧ ∀ a ∈ p.parts, p.parts.count a ≤ 2 := Iff.rfl

/-- Decidability of `PaperLib.Nat.Partition.IsOddAtMostTwice`. -/
instance instDecidableIsOddAtMostTwice {n : ℕ} (p : n.Partition) :
    Decidable (IsOddAtMostTwice p) :=
  decidable_of_iff ((∀ a ∈ p.parts, a % 2 = 1) ∧ ∀ a ∈ p.parts, p.parts.count a ≤ 2)
    (by simp only [isOddAtMostTwice_iff, Nat.odd_iff])

/-- The empty partition of `0` satisfies `IsOddAtMostTwice`. -/
theorem isOddAtMostTwice_zero : IsOddAtMostTwice (default : (0 : ℕ).Partition) := by
  simp [isOddAtMostTwice_iff]

/-- The finite set `\mathcal{C}(n)` of partitions of `n` into odd parts occurring at most twice. -/
@[expose] def oddAtMostTwice (n : ℕ) : Finset n.Partition := Finset.univ.filter IsOddAtMostTwice

/-- Definitional expansion of `PaperLib.Nat.Partition.oddAtMostTwice`. -/
theorem oddAtMostTwice_def (n : ℕ) : oddAtMostTwice n = Finset.univ.filter IsOddAtMostTwice := rfl

/-- Membership in `oddAtMostTwice n` is equivalent to `IsOddAtMostTwice`. -/
@[simp, grind =]
theorem mem_oddAtMostTwice {n : ℕ} {p : n.Partition} :
    p ∈ oddAtMostTwice n ↔ IsOddAtMostTwice p := by simp [oddAtMostTwice_def]

/-- At `n = 0`, `oddAtMostTwice 0` consists solely of `default`. -/
@[simp]
theorem oddAtMostTwice_zero : oddAtMostTwice 0 = {default} := by
  ext p; simp [Subsingleton.elim p default, isOddAtMostTwice_iff]

/-- The finite set `C(m, n)` of partitions of `n` into `m` odd parts occurring at most twice. -/
@[expose] def oddAtMostTwiceOfCard (m n : ℕ) : Finset n.Partition :=
  (oddAtMostTwice n).filter (fun p ↦ p.parts.card = m)

/-- Definitional expansion of `PaperLib.Nat.Partition.oddAtMostTwiceOfCard`. -/
theorem oddAtMostTwiceOfCard_def (m n : ℕ) :
    oddAtMostTwiceOfCard m n = (oddAtMostTwice n).filter (fun p ↦ p.parts.card = m) := rfl

/-- Membership in `oddAtMostTwiceOfCard m n` means `IsOddAtMostTwice p` and `p.parts.card = m`. -/
@[simp, grind =]
theorem mem_oddAtMostTwiceOfCard {m n : ℕ} {p : n.Partition} :
    p ∈ oddAtMostTwiceOfCard m n ↔ IsOddAtMostTwice p ∧ p.parts.card = m := by
  rw [oddAtMostTwiceOfCard_def, Finset.mem_filter, mem_oddAtMostTwice]

/-! ### Sorted-Gap Characterization, Hereditary Closure & Parity Invariance -/

/-- Hereditary closure: any submultiset partition `q` of a Schur partition `p` is Schur. -/
theorem IsSchur.of_le {m n : ℕ} {q : m.Partition} {p : n.Partition}
    (hp : IsSchur p) (hle : q.parts ≤ p.parts) : IsSchur q := by
  obtain ⟨hnodup, hgap, hno3⟩ := isSchur_iff.mp hp
  have hsub : ∀ x ∈ q.parts, x ∈ p.parts := fun _ hx ↦ Multiset.mem_of_le hle hx
  exact ⟨Multiset.nodup_iff_count_le_one.mpr fun a ↦
      (Multiset.count_le_of_le a hle).trans (Multiset.nodup_iff_count_le_one.mp hnodup a),
    fun a ha b hb hab ↦ hgap a (hsub a ha) b (hsub b hb) hab,
    fun k ⟨hk0, hk1⟩ ↦ hno3 k ⟨hsub _ hk0, hsub _ hk1⟩⟩

private theorem list_step_three_le {l : List ℕ}
    (hstep : ∀ (i : ℕ) (hi : i + 1 < l.length), l[i + 1] + 3 ≤ l[i]) :
    ∀ (i j : ℕ) (_hij : i < j) (hj : j < l.length), l[j] + 3 * (j - i) ≤ l[i] := by
  intro i j
  induction j with
  | zero => intro hij; omega
  | succ j ih =>
    intro hij hj
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hij) with rfl | hij'
    · have h := hstep i hj; omega
    · have h1 := ih hij' (by omega)
      have h2 := hstep j hj
      omega

/-- Sorted-gap characterization of `IsSchur`: `p` is Schur iff adjacent decreasingly sorted parts
differ by at least `3`, and by at least `6` whenever both are divisible by `3`. -/
theorem isSchur_iff_sort {n : ℕ} (p : n.Partition) :
    IsSchur p ↔
      ∀ (i : ℕ) (hi : i + 1 < (p.parts.sort (· ≥ ·)).length),
        (p.parts.sort (· ≥ ·))[i + 1] + 3 ≤ (p.parts.sort (· ≥ ·))[i] ∧
          (3 ∣ (p.parts.sort (· ≥ ·))[i] → 3 ∣ (p.parts.sort (· ≥ ·))[i + 1] →
            (p.parts.sort (· ≥ ·))[i + 1] + 6 ≤ (p.parts.sort (· ≥ ·))[i]) := by
  have hsort_eq : (p.parts.sort (· ≥ ·) : Multiset ℕ) = p.parts :=
    Multiset.sort_eq p.parts (· ≥ ·)
  have hpw : (p.parts.sort (· ≥ ·)).Pairwise (· ≥ ·) := Multiset.pairwise_sort p.parts (· ≥ ·)
  constructor
  · rintro ⟨hnodup, hgap, hno3⟩ i hi
    have hl_nodup : (p.parts.sort (· ≥ ·)).Nodup := Multiset.coe_nodup.mp (hsort_eq.symm ▸ hnodup)
    have hge := List.pairwise_iff_getElem.mp hpw i (i + 1) (by omega) hi (by omega)
    have hne : (p.parts.sort (· ≥ ·))[i + 1] ≠ (p.parts.sort (· ≥ ·))[i] := fun heq ↦ by
      have := (hl_nodup.getElem_inj_iff (i := i + 1) (j := i)).mp heq; omega
    have hmem_i : (p.parts.sort (· ≥ ·))[i] ∈ p.parts :=
      (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
    have hmem_i1 : (p.parts.sort (· ≥ ·))[i + 1] ∈ p.parts :=
      (Multiset.mem_sort (· ≥ ·)).mp (List.getElem_mem _)
    have hgap_i := hgap _ hmem_i1 _ hmem_i (by omega)
    refine ⟨hgap_i, fun hd0 hd1 ↦ ?_⟩
    obtain ⟨c0, hc0⟩ := hd0; obtain ⟨c1, hc1⟩ := hd1
    by_contra hlt6
    have hk0 : (p.parts.sort (· ≥ ·))[i] = 3 * (c1 + 1) := by omega
    exact hno3 c1 ⟨hc1 ▸ hmem_i1, hk0 ▸ hmem_i⟩
  · intro hadj
    have hdist := list_step_three_le (l := p.parts.sort (· ≥ ·)) fun i hi ↦ (hadj i hi).1
    have hl_nodup : (p.parts.sort (· ≥ ·)).Nodup :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ by
        have := hdist i j hij hj; omega
    refine ⟨hsort_eq ▸ Multiset.coe_nodup.mpr hl_nodup, ?_, ?_⟩
    · intro a ha b hb hab
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≥ ·)).mpr ha)
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≥ ·)).mpr hb)
      have hij : i < j := by
        by_contra hle
        rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with rfl | hji
        · omega
        · have := hdist j i hji hi; omega
      have := hdist i j hij hj; omega
    · rintro k ⟨hk0, hk1⟩
      obtain ⟨j, hj, hlj⟩ := List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≥ ·)).mpr hk0)
      obtain ⟨i, hi, hli⟩ := List.mem_iff_getElem.mp ((Multiset.mem_sort (· ≥ ·)).mpr hk1)
      have hij : i < j := by
        by_contra hle
        rcases eq_or_lt_of_le (Nat.not_lt.mp hle) with rfl | hji
        · omega
        · have := hdist j i hji hi; omega
      have hd := hdist i j hij hj
      have hj_eq : j = i + 1 := by omega
      subst hj_eq
      have h6 := (hadj i hj).2 ⟨k + 1, hli⟩ ⟨k, hlj⟩; omega

private theorem multiset_weight_le_and_mod_two :
    ∀ {s : Multiset ℕ}, (∀ a ∈ s, 0 < a) →
      s.card + (s.filter Even).card ≤ s.sum ∧
        (s.card + (s.filter Even).card) % 2 = s.sum % 2 := by
  intro s; induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    intro hpos
    have hapos : 0 < a := hpos a (Multiset.mem_cons_self a s)
    obtain ⟨hle, hmod⟩ := ih (fun b hb ↦ hpos b (Multiset.mem_cons_of_mem hb))
    by_cases hev : Even a
    · obtain ⟨k, rfl⟩ := hev
      rw [Multiset.card_cons, Multiset.filter_cons_of_pos _ ⟨k, rfl⟩, Multiset.card_cons,
        Multiset.sum_cons]; omega
    · have hodd : a % 2 = 1 := by rw [Nat.even_iff] at hev; omega
      rw [Multiset.card_cons, Multiset.filter_cons_of_neg _ hev, Multiset.sum_cons]; omega

/-- Sharp linear bound: every partition `p` of `n` satisfies `schurWeight p ≤ n`. -/
theorem schurWeight_le {n : ℕ} (p : n.Partition) : schurWeight p ≤ n := by
  have h := (multiset_weight_le_and_mod_two fun _ ha ↦ p.parts_pos ha).1
  rwa [p.parts_sum, ← schurWeight_def] at h

/-- Parity invariance: every partition `p` of `n` satisfies `schurWeight p % 2 = n % 2`. -/
theorem schurWeight_mod_two {n : ℕ} (p : n.Partition) : schurWeight p % 2 = n % 2 := by
  have h := (multiset_weight_le_and_mod_two fun _ ha ↦ p.parts_pos ha).2
  rwa [p.parts_sum, ← schurWeight_def] at h

private theorem multiset_odd_card_mod_two :
    ∀ {s : Multiset ℕ}, (∀ a ∈ s, Odd a) → s.card % 2 = s.sum % 2 := by
  intro s; induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    intro hodd
    obtain ⟨k, rfl⟩ := hodd a (Multiset.mem_cons_self a s)
    have ih' := ih (fun b hb ↦ hodd b (Multiset.mem_cons_of_mem hb))
    rw [Multiset.card_cons, Multiset.sum_cons]; omega

/-- Parity invariance on `\mathcal{C}(n)`: every `p ∈ \mathcal{C}(n)` satisfies
`p.parts.card % 2 = n % 2`. -/
theorem card_parts_mod_two_of_isOddAtMostTwice {n : ℕ} {p : n.Partition}
    (hp : IsOddAtMostTwice p) : p.parts.card % 2 = n % 2 := by
  have h := multiset_odd_card_mod_two (isOddAtMostTwice_iff.mp hp).1
  rwa [p.parts_sum] at h

/-- `\mathcal{D}(m, n) = ∅` whenever `n < m`. -/
theorem schurWeighted_eq_empty_of_lt {m n : ℕ} (h : n < m) : schurWeighted m n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp; have hw := (mem_schurWeighted.mp hp).2; have hle := schurWeight_le p; omega

/-- `\mathcal{D}(m, n) = ∅` whenever `m % 2 ≠ n % 2`. -/
theorem schurWeighted_eq_empty_of_mod_two_ne {m n : ℕ} (h : m % 2 ≠ n % 2) :
    schurWeighted m n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp; exact h ((mem_schurWeighted.mp hp).2 ▸ schurWeight_mod_two p)

/-- `C(m, n) = ∅` whenever `n < m`. -/
theorem oddAtMostTwiceOfCard_eq_empty_of_lt {m n : ℕ} (h : n < m) :
    oddAtMostTwiceOfCard m n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp; have hc := (mem_oddAtMostTwiceOfCard.mp hp).2; have hle := p.card_parts_le; omega

/-- `C(m, n) = ∅` whenever `m % 2 ≠ n % 2`. -/
theorem oddAtMostTwiceOfCard_eq_empty_of_mod_two_ne {m n : ℕ} (h : m % 2 ≠ n % 2) :
    oddAtMostTwiceOfCard m n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp; obtain ⟨ho, hc⟩ := mem_oddAtMostTwiceOfCard.mp hp
  exact h (hc ▸ card_parts_mod_two_of_isOddAtMostTwice ho)

/-! ### Section 2: Basic Bounds, Nonpositivity Collapse & Stabilization -/

/-- For every `N : ℤ`, `\mathcal{D}_N(0, 0) = {default}`. -/
@[simp]
theorem schurWeightedBounded_zero_zero (N : ℤ) : schurWeightedBounded N 0 0 = {default} := by
  ext p; rw [Subsingleton.elim p default]; simp [isSchur_iff]

/-- For every `N : ℤ`, `D_N(0, 0) = 1`. -/
@[simp]
theorem schurWeightedBoundedCount_zero_zero (N : ℤ) : schurWeightedBoundedCount N 0 0 = 1 := by
  rw [schurWeightedBoundedCount_def, schurWeightedBounded_zero_zero, Finset.card_singleton]

/-- For `n > 0`, `\mathcal{D}_N(0, n) = ∅`. -/
theorem schurWeightedBounded_zero_left_of_pos (N : ℤ) {n : ℕ} (hn : 0 < n) :
    schurWeightedBounded N 0 n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp; have hw := (mem_schurWeightedBounded.mp hp).2.1
  have hpos := schurWeight_pos_of_pos hn p; omega

/-- For `n > 0`, `D_N(0, n) = 0`. -/
theorem schurWeightedBoundedCount_zero_left_of_pos (N : ℤ) {n : ℕ} (hn : 0 < n) :
    schurWeightedBoundedCount N 0 n = 0 := by
  rw [schurWeightedBoundedCount_def, schurWeightedBounded_zero_left_of_pos N hn, Finset.card_empty]

/-- For `m > 0`, `\mathcal{D}_N(m, 0) = ∅`. -/
theorem schurWeightedBounded_zero_right_of_pos (N : ℤ) {m : ℕ} (hm : 0 < m) :
    schurWeightedBounded N m 0 = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp; rw [Subsingleton.elim p default] at hp
  have hw := (mem_schurWeightedBounded.mp hp).2.1; rw [schurWeight_zero] at hw; omega

/-- For `m > 0`, `D_N(m, 0) = 0`. -/
theorem schurWeightedBoundedCount_zero_right_of_pos (N : ℤ) {m : ℕ} (hm : 0 < m) :
    schurWeightedBoundedCount N m 0 = 0 := by
  rw [schurWeightedBoundedCount_def, schurWeightedBounded_zero_right_of_pos N hm,
    Finset.card_empty]

/-- At `(m, n) = (0, 0)`, `\mathcal{D}(0, 0) = {default}`. -/
@[simp]
theorem schurWeighted_zero_zero : schurWeighted 0 0 = {default} := by
  ext p; rw [Subsingleton.elim p default]; simp [isSchur_iff]

/-- Nonpositivity collapse of `\mathcal{D}_N(m, n)` for `N ≤ 0`. -/
theorem schurWeightedBounded_of_nonpos {N : ℤ} (hN : N ≤ 0) (m n : ℕ) :
    schurWeightedBounded N m n = if m = 0 ∧ n = 0 then Finset.univ else ∅ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp only [and_self, ↓reduceIte, schurWeightedBounded_zero_zero]
      ext p; simp [Subsingleton.elim p default]
    · simp only [hm.ne', false_and, ↓reduceIte]
      exact schurWeightedBounded_zero_right_of_pos N hm
  · simp only [hn.ne', and_false, ↓reduceIte, Finset.eq_empty_iff_forall_notMem]
    intro p hp
    have hne : p.parts ≠ 0 := fun h0 ↦ by
      have hs := p.parts_sum; rw [h0, Multiset.sum_zero] at hs; omega
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
    have := p.parts_pos ha; have := (mem_schurWeightedBounded.mp hp).2.2 a ha; omega

/-- Nonpositivity collapse of `D_N(m, n)` for `N ≤ 0`. -/
theorem schurWeightedBoundedCount_of_nonpos {N : ℤ} (hN : N ≤ 0) (m n : ℕ) :
    schurWeightedBoundedCount N m n = if m = 0 ∧ n = 0 then 1 else 0 := by
  rw [schurWeightedBoundedCount_def, schurWeightedBounded_of_nonpos hN]
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; exact Finset.card_univ.trans Fintype.card_unique
  · exact Finset.card_empty

/-- Exact weight-`1` evaluation: `D_N(1, n) = 1` if `n` is odd and `(n : ℤ) ≤ N`, else `0`. -/
theorem schurWeightedBoundedCount_one_left (N : ℤ) (n : ℕ) :
    schurWeightedBoundedCount N 1 n = if Odd n ∧ (n : ℤ) ≤ N then 1 else 0 := by
  rw [schurWeightedBoundedCount_def]
  split_ifs with h
  · rcases h with ⟨hodd, hle⟩
    have hn0 : n ≠ 0 := by rintro rfl; simp at hodd
    have hset : schurWeightedBounded N 1 n = {indiscrete n} := by
      ext p; simp only [mem_schurWeightedBounded, Finset.mem_singleton]
      constructor
      · rintro ⟨_, hw, _⟩
        rw [schurWeight_def] at hw
        have hle_f := Multiset.card_le_card (Multiset.filter_le Even p.parts)
        obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp (by omega : p.parts.card = 1)
        have hasum : a = n := by
          have hs := p.parts_sum; rw [ha, Multiset.sum_singleton] at hs; exact hs
        exact _root_.Nat.Partition.ext (by rw [ha, hasum, indiscrete_parts hn0])
      · rintro rfl
        have hnotEven : ¬ Even n := Nat.not_even_iff_odd.mpr hodd
        refine ⟨?_, ?_, ?_⟩
        · rw [isSchur_iff, indiscrete_parts hn0]
          refine ⟨Multiset.nodup_singleton n, fun a ha b hb hab ↦ ?_, fun k ⟨hk1, hk2⟩ ↦ ?_⟩
          · rw [Multiset.mem_singleton] at ha hb; omega
          · rw [Multiset.mem_singleton] at hk1 hk2; omega
        · rw [schurWeight_def, indiscrete_parts hn0, Multiset.card_singleton,
            Multiset.filter_singleton]
          split_ifs; rfl
        · intro a ha; rw [indiscrete_parts hn0, Multiset.mem_singleton] at ha; rwa [ha]
    rw [hset, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro p hp; apply h
    obtain ⟨_, hw, hbound⟩ := mem_schurWeightedBounded.mp hp
    rw [schurWeight_def] at hw
    have hle_f := Multiset.card_le_card (Multiset.filter_le Even p.parts)
    have hcard : p.parts.card = 1 ∧ (p.parts.filter Even).card = 0 := by omega
    obtain ⟨a, ha⟩ := Multiset.card_eq_one.mp hcard.1
    have hasum : a = n := by
      have hs := p.parts_sum; rw [ha, Multiset.sum_singleton] at hs; exact hs
    subst hasum
    have hmem : a ∈ p.parts := by rw [ha]; exact Multiset.mem_singleton_self a
    have hnotEven : ¬ Even a := fun hev ↦ by
      have hfilt : (p.parts.filter Even).card = 1 := by
        rw [ha, Multiset.filter_singleton]; split_ifs; rfl
      omega
    exact ⟨Nat.not_even_iff_odd.mp hnotEven, hbound a hmem⟩

/-- Monotonicity of `\mathcal{D}_N(m, n)` in the upper part bound `N`. -/
theorem schurWeightedBounded_mono {N N' : ℤ} (hNN' : N ≤ N') (m n : ℕ) :
    schurWeightedBounded N m n ⊆ schurWeightedBounded N' m n := by
  intro p hp; obtain ⟨hs, hw, hb⟩ := mem_schurWeightedBounded.mp hp
  exact mem_schurWeightedBounded.mpr ⟨hs, hw, fun a ha ↦ (hb a ha).trans hNN'⟩

/-- Monotonicity of `D_N(m, n)` in the upper part bound `N`. -/
theorem schurWeightedBoundedCount_mono {N N' : ℤ} (hNN' : N ≤ N') (m n : ℕ) :
    schurWeightedBoundedCount N m n ≤ schurWeightedBoundedCount N' m n :=
  Finset.card_le_card (schurWeightedBounded_mono hNN' m n)

/-- Every bounded weighted Schur partition belongs to `schurWeighted m n`. -/
theorem schurWeightedBounded_subset_schurWeighted (N : ℤ) (m n : ℕ) :
    schurWeightedBounded N m n ⊆ schurWeighted m n := Finset.filter_subset _ _

/-- Stabilization: for `(n : ℤ) ≤ N`, `\mathcal{D}_N(m, n) = \mathcal{D}(m, n)`. -/
theorem schurWeightedBounded_eq_schurWeighted {N : ℤ} {m n : ℕ} (hN : (n : ℤ) ≤ N) :
    schurWeightedBounded N m n = schurWeighted m n := by
  rw [schurWeightedBounded_def, Finset.filter_eq_self]
  exact fun p _ a ha ↦ (Int.ofNat_le.mpr (le_of_mem_parts ha)).trans hN

/-- Stabilization of counts: for `(n : ℤ) ≤ N`, `D_N(m, n) = |\mathcal{D}(m, n)|`. -/
theorem schurWeightedBoundedCount_eq_card_schurWeighted {N : ℤ} {m n : ℕ} (hN : (n : ℤ) ≤ N) :
    schurWeightedBoundedCount N m n = (schurWeighted m n).card := by
  rw [schurWeightedBoundedCount_def, schurWeightedBounded_eq_schurWeighted hN]

/-- Weight support bound: `\mathcal{D}(m, n) = ∅` whenever `2 * n < m`. -/
theorem schurWeighted_eq_empty_of_two_mul_lt {m n : ℕ} (h : 2 * n < m) :
    schurWeighted m n = ∅ := schurWeighted_eq_empty_of_lt (by omega)

/-- Bounded weight support bound: `\mathcal{D}_N(m, n) = ∅` whenever `2 * n < m`. -/
theorem schurWeightedBounded_eq_empty_of_two_mul_lt (N : ℤ) {m n : ℕ} (h : 2 * n < m) :
    schurWeightedBounded N m n = ∅ := by
  rw [schurWeightedBounded_def, schurWeighted_eq_empty_of_two_mul_lt h, Finset.filter_empty]

/-- Bounded count vanishes whenever `2 * n < m`. -/
theorem schurWeightedBoundedCount_eq_zero_of_two_mul_lt (N : ℤ) {m n : ℕ} (h : 2 * n < m) :
    schurWeightedBoundedCount N m n = 0 := by
  rw [schurWeightedBoundedCount_def, schurWeightedBounded_eq_empty_of_two_mul_lt N h,
    Finset.card_empty]

private theorem toFinset_parts_subset_Icc_toNat {N : ℤ} {m n : ℕ} {p : n.Partition}
    (hN : 0 ≤ N) (hp : p ∈ schurWeightedBounded N m n) :
    p.parts.toFinset ⊆ Finset.Icc 1 N.toNat := by
  intro a ha; rw [Multiset.mem_toFinset] at ha
  have hpos : 1 ≤ a := p.parts_pos ha
  have hle : (a : ℤ) ≤ N := (mem_schurWeightedBounded.mp hp).2.2 a ha
  have hN' : (N.toNat : ℤ) = N := Int.toNat_of_nonneg hN
  exact Finset.mem_Icc.mpr ⟨hpos, by omega⟩

/-- For `0 ≤ N`, any `p ∈ schurWeightedBounded N m n` has at most `N.toNat` parts. -/
theorem card_parts_le_toNat_of_mem_schurWeightedBounded {N : ℤ} {m n : ℕ} {p : n.Partition}
    (hN : 0 ≤ N) (hp : p ∈ schurWeightedBounded N m n) : p.parts.card ≤ N.toNat := by
  have hnodup : p.parts.Nodup := (isSchur_iff.mp (mem_schurWeightedBounded.mp hp).1).1
  have hcard := Finset.card_le_card (toFinset_parts_subset_Icc_toNat hN hp)
  rw [Multiset.toFinset_card_of_nodup hnodup, Nat.card_Icc] at hcard; omega

/-- For `0 ≤ N`, any `p ∈ schurWeightedBounded N m n` satisfies `m ≤ 2 * N.toNat`. -/
theorem le_two_mul_toNat_of_mem_schurWeightedBounded {N : ℤ} {m n : ℕ} {p : n.Partition}
    (hN : 0 ≤ N) (hp : p ∈ schurWeightedBounded N m n) : m ≤ 2 * N.toNat := by
  have hw := (mem_schurWeightedBounded.mp hp).2.1
  have h1 := schurWeight_le_two_mul_card p
  have h2 := card_parts_le_toNat_of_mem_schurWeightedBounded hN hp; omega

/-- For `0 ≤ N` and `2 * N.toNat < m`, `\mathcal{D}_N(m, n) = ∅`. -/
theorem schurWeightedBounded_eq_empty_of_two_mul_toNat_lt {N : ℤ} {m n : ℕ}
    (hN : 0 ≤ N) (hm : 2 * N.toNat < m) : schurWeightedBounded N m n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp; have := le_two_mul_toNat_of_mem_schurWeightedBounded hN hp; omega

/-- For `0 ≤ N` and `2 * N.toNat < m`, `D_N(m, n) = 0`. -/
theorem schurWeightedBoundedCount_eq_zero_of_two_mul_toNat_lt {N : ℤ} {m n : ℕ}
    (hN : 0 ≤ N) (hm : 2 * N.toNat < m) : schurWeightedBoundedCount N m n = 0 := by
  rw [schurWeightedBoundedCount_def, schurWeightedBounded_eq_empty_of_two_mul_toNat_lt hN hm,
    Finset.card_empty]

/-- For `0 ≤ N`, any `p ∈ schurWeightedBounded N m n` satisfies
`n ≤ ∑ i ∈ Finset.Icc 1 N.toNat, i`. -/
theorem le_sum_Icc_of_mem_schurWeightedBounded {N : ℤ} {m n : ℕ} {p : n.Partition}
    (hN : 0 ≤ N) (hp : p ∈ schurWeightedBounded N m n) :
    n ≤ ∑ i ∈ Finset.Icc 1 N.toNat, i := by
  have hnodup : p.parts.Nodup := (isSchur_iff.mp (mem_schurWeightedBounded.mp hp).1).1
  have hsum : ∑ i ∈ p.parts.toFinset, i = n := by
    change (p.parts.toFinset.val.map id).sum = n
    rw [Multiset.map_id, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup, p.parts_sum]
  rw [← hsum]; exact Finset.sum_le_sum_of_subset (toFinset_parts_subset_Icc_toNat hN hp)

/-- For `0 ≤ N` and `∑ i ∈ Finset.Icc 1 N.toNat, i < n`, `\mathcal{D}_N(m, n) = ∅`. -/
theorem schurWeightedBounded_eq_empty_of_sum_Icc_lt {N : ℤ} {m n : ℕ}
    (hN : 0 ≤ N) (hn : ∑ i ∈ Finset.Icc 1 N.toNat, i < n) : schurWeightedBounded N m n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp; have := le_sum_Icc_of_mem_schurWeightedBounded hN hp; omega

/-- For `0 ≤ N` and `∑ i ∈ Finset.Icc 1 N.toNat, i < n`, `D_N(m, n) = 0`. -/
theorem schurWeightedBoundedCount_eq_zero_of_sum_Icc_lt {N : ℤ} {m n : ℕ}
    (hN : 0 ≤ N) (hn : ∑ i ∈ Finset.Icc 1 N.toNat, i < n) :
    schurWeightedBoundedCount N m n = 0 := by
  rw [schurWeightedBoundedCount_def, schurWeightedBounded_eq_empty_of_sum_Icc_lt hN hn,
    Finset.card_empty]

/-- For `0 ≤ N`, any `p ∈ schurWeightedBounded N m n` satisfies `n ≤ N.toNat ^ 2`. -/
theorem le_sq_toNat_of_mem_schurWeightedBounded {N : ℤ} {m n : ℕ} {p : n.Partition}
    (hN : 0 ≤ N) (hp : p ∈ schurWeightedBounded N m n) : n ≤ N.toNat ^ 2 := by
  have h1 := le_sum_Icc_of_mem_schurWeightedBounded hN hp
  have h2 : ∑ i ∈ Finset.Icc 1 N.toNat, i ≤ ∑ _i ∈ Finset.Icc 1 N.toNat, N.toNat :=
    Finset.sum_le_sum fun i hi ↦ (Finset.mem_Icc.mp hi).2
  rw [Finset.sum_const, Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel, ← sq] at h2
  exact h1.trans h2

/-- For `0 ≤ N` and `N.toNat ^ 2 < n`, `\mathcal{D}_N(m, n) = ∅`. -/
theorem schurWeightedBounded_eq_empty_of_sq_lt {N : ℤ} {m n : ℕ}
    (hN : 0 ≤ N) (hn : N.toNat ^ 2 < n) : schurWeightedBounded N m n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp; have := le_sq_toNat_of_mem_schurWeightedBounded hN hp; omega

/-- For `0 ≤ N` and `N.toNat ^ 2 < n`, `D_N(m, n) = 0`. -/
theorem schurWeightedBoundedCount_eq_zero_of_sq_lt {N : ℤ} {m n : ℕ}
    (hN : 0 ≤ N) (hn : N.toNat ^ 2 < n) : schurWeightedBoundedCount N m n = 0 := by
  rw [schurWeightedBoundedCount_def, schurWeightedBounded_eq_empty_of_sq_lt hN hn,
    Finset.card_empty]

/-- Fiber decomposition of `schurPartitions n` by `schurWeight ∈ {0, …, 2n}`. -/
theorem card_schurPartitions_eq_sum_schurWeighted (n : ℕ) :
    (schurPartitions n).card = ∑ m ∈ Finset.range (2 * n + 1), (schurWeighted m n).card := by
  apply Finset.card_eq_sum_card_fiberwise
  intro p _; rw [Finset.mem_coe, Finset.mem_range]; have := schurWeight_le_two_mul p; omega

/-- Fiber decomposition of `oddAtMostTwice n` by `parts.card ∈ {0, …, n}`. -/
theorem card_oddAtMostTwice_eq_sum_oddAtMostTwiceOfCard (n : ℕ) :
    (oddAtMostTwice n).card = ∑ m ∈ Finset.range (n + 1), (oddAtMostTwiceOfCard m n).card := by
  apply Finset.card_eq_sum_card_fiberwise
  intro p _; rw [Finset.mem_coe, Finset.mem_range]; dsimp only; have := p.card_parts_le; omega

/-! ### Section 3: Largest-Part Removal Bijection & Count Recurrence -/

private theorem schurWeight_cons {n a : ℕ} (p : n.Partition) (q : (n - a).Partition)
    (hpq : p.parts = a ::ₘ q.parts) :
    schurWeight p = schurWeight q + (1 + dvdIndicator 2 (a : ℤ)) := by
  rw [schurWeight_def, schurWeight_def, hpq, Multiset.card_cons, dvdIndicator_two_natCast]
  by_cases hev : Even a
  · simp only [hev, ↓reduceIte, Multiset.filter_cons_of_pos _ hev, Multiset.card_cons]; omega
  · simp only [hev, ↓reduceIte, Multiset.filter_cons_of_neg _ hev]; omega

/-- For `1 ≤ N`, the Schur partitions in `\mathcal{D}_N(m, n)` not containing `N.toNat` as a part
are precisely `\mathcal{D}_{N - 1}(m, n)`. -/
theorem schurWeightedBounded_filter_notMem {N : ℤ} (hN : 1 ≤ N) (m n : ℕ) :
    (schurWeightedBounded N m n).filter (fun p ↦ N.toNat ∉ p.parts) =
      schurWeightedBounded (N - 1) m n := by
  have hcast : (N.toNat : ℤ) = N := Int.toNat_of_nonneg (by omega)
  ext p; simp only [Finset.mem_filter, mem_schurWeightedBounded]
  constructor
  · rintro ⟨⟨hs, hw, hb⟩, hnot⟩
    refine ⟨hs, hw, fun a ha ↦ ?_⟩
    have hle := hb a ha
    have hneZ : (a : ℤ) ≠ N := by
      intro hZ
      have heq : a = N.toNat := by omega
      rw [heq] at ha
      exact hnot ha
    omega
  · rintro ⟨hs, hw, hb⟩
    refine ⟨⟨hs, hw, fun a ha ↦ by have := hb a ha; omega⟩, fun hmem ↦ ?_⟩
    have := hb N.toNat hmem; omega

/-- For `1 ≤ N`, if `¬ (1 + dvdIndicator 2 N ≤ m ∧ N.toNat ≤ n)`, no partition in
`\mathcal{D}_N(m, n)` can contain `N.toNat` as a part. -/
theorem schurWeightedBounded_filter_mem_eq_empty_of_not {N : ℤ} (hN : 1 ≤ N) {m n : ℕ}
    (hnot : ¬ (1 + dvdIndicator 2 N ≤ m ∧ N.toNat ≤ n)) :
    (schurWeightedBounded N m n).filter (fun p ↦ N.toNat ∈ p.parts) = ∅ := by
  have hcast : (N.toNat : ℤ) = N := Int.toNat_of_nonneg (by omega)
  rw [Finset.eq_empty_iff_forall_notMem]
  intro p hp; rw [Finset.mem_filter, mem_schurWeightedBounded] at hp
  rcases hp with ⟨⟨_, hw, _⟩, hmem⟩
  have hle_n : N.toNat ≤ n := le_of_mem_parts hmem
  let q : (n - N.toNat).Partition := partitionWithPartEquiv (by omega) hle_n ⟨p, hmem⟩
  have hpq : p.parts = N.toNat ::ₘ q.parts := by
    dsimp [q]; rw [partitionWithPartEquiv_apply_parts, Multiset.cons_erase hmem]
  have hwt := schurWeight_cons p q hpq; rw [hcast, hw] at hwt
  exact hnot ⟨by omega, hle_n⟩

private theorem erase_max_mem_schurWeightedBounded {N : ℤ} {m n : ℕ}
    (hN : 1 ≤ N) (p : n.Partition)
    (hp : p ∈ schurWeightedBounded N m n) (hmem : N.toNat ∈ p.parts) :
    let hle_n : N.toNat ≤ n := le_of_mem_parts hmem
    let q := partitionWithPartEquiv (a := N.toNat) (by omega) hle_n ⟨p, hmem⟩
    q ∈ schurWeightedBounded (N - 3 - (dvdIndicator 3 N : ℤ))
      (m - (1 + dvdIndicator 2 N)) (n - N.toNat) := by
  intro hle_n q
  have hcast : (N.toNat : ℤ) = N := Int.toNat_of_nonneg (by omega)
  obtain ⟨hschur, hw, hb⟩ := mem_schurWeightedBounded.mp hp
  obtain ⟨hnodup, hgap, hno3⟩ := isSchur_iff.mp hschur
  have hq_parts : q.parts = p.parts.erase N.toNat :=
    partitionWithPartEquiv_apply_parts (by omega) hle_n ⟨p, hmem⟩
  have hpq : p.parts = N.toNat ::ₘ q.parts := by rw [hq_parts, Multiset.cons_erase hmem]
  have hnotMem_q : N.toNat ∉ q.parts := (Multiset.nodup_cons.mp (hpq ▸ hnodup)).1
  have hle_parts : q.parts ≤ p.parts := hq_parts ▸ Multiset.erase_le N.toNat p.parts
  rw [mem_schurWeightedBounded]
  refine ⟨hschur.of_le hle_parts, ?_, ?_⟩
  · have hwt := schurWeight_cons p q hpq; rw [hcast, hw] at hwt; omega
  · intro a ha
    have hap : a ∈ p.parts := Multiset.mem_of_le hle_parts ha
    have hale : (a : ℤ) ≤ N := hb a hap
    have hane : a ≠ N.toNat := fun heq ↦ hnotMem_q (heq ▸ ha)
    have hgap3 : a + 3 ≤ N.toNat := hgap a hap N.toNat hmem (by omega)
    by_cases hdvd : (3 : ℤ) ∣ N
    · rw [dvdIndicator_of_dvd hdvd]
      have hmod3 : N.toNat % 3 = 0 := Nat.mod_eq_zero_of_dvd (Int.ofNat_dvd.mp (hcast.symm ▸ hdvd))
      have hane3 : a + 3 ≠ N.toNat := fun heq3 ↦ by
        have hk0 : a = 3 * (N.toNat / 3 - 1) := by omega
        have hk1 : N.toNat = 3 * (N.toNat / 3 - 1 + 1) := by omega
        exact hno3 (N.toNat / 3 - 1) ⟨hk0 ▸ hap, hk1 ▸ hmem⟩
      omega
    · rw [dvdIndicator_of_not_dvd hdvd]; omega

private theorem cons_max_mem_schurWeightedBounded {N : ℤ} {m n : ℕ}
    (hN : 1 ≤ N) (hm : 1 + dvdIndicator 2 N ≤ m) (hn : N.toNat ≤ n)
    (q : (n - N.toNat).Partition)
    (hq : q ∈ schurWeightedBounded (N - 3 - (dvdIndicator 3 N : ℤ))
      (m - (1 + dvdIndicator 2 N)) (n - N.toNat)) :
    ((partitionWithPartEquiv (a := N.toNat) (by omega) hn).symm q).val ∈
      schurWeightedBounded N m n := by
  have hcast : (N.toNat : ℤ) = N := Int.toNat_of_nonneg (by omega)
  let p := ((partitionWithPartEquiv (a := N.toNat) (by omega) hn).symm q).val
  have hp_parts : p.parts = N.toNat ::ₘ q.parts :=
    partitionWithPartEquiv_symm_apply_parts (by omega) hn q
  obtain ⟨hschur_q, hw_q, hb_q⟩ := mem_schurWeightedBounded.mp hq
  obtain ⟨hnodup_q, hgap_q, hno3_q⟩ := isSchur_iff.mp hschur_q
  have hle_minus3 : ∀ a ∈ q.parts, a + 3 ≤ N.toNat := fun a ha ↦ by have := hb_q a ha; omega
  have hnotMem_q : N.toNat ∉ q.parts := fun hm' ↦ by have := hle_minus3 N.toNat hm'; omega
  change p ∈ schurWeightedBounded N m n
  rw [mem_schurWeightedBounded, isSchur_iff]
  refine ⟨⟨by rw [hp_parts, Multiset.nodup_cons]; exact ⟨hnotMem_q, hnodup_q⟩, ?_, ?_⟩, ?_, ?_⟩
  · intro a ha b hb' hab
    rw [hp_parts, Multiset.mem_cons] at ha hb'
    rcases ha with rfl | ha <;> rcases hb' with rfl | hb'
    · omega
    · have := hle_minus3 b hb'; omega
    · exact hle_minus3 a ha
    · exact hgap_q a ha b hb' hab
  · intro k ⟨hk0, hk1⟩
    rw [hp_parts, Multiset.mem_cons] at hk0 hk1
    rcases hk0 with hk0 | hk0 <;> rcases hk1 with hk1 | hk1
    · omega
    · have := hle_minus3 (3 * (k + 1)) hk1; omega
    · have hdvd : (3 : ℤ) ∣ N := hcast ▸ Int.ofNat_dvd.mpr ⟨k + 1, hk1.symm⟩
      have hb_k := hb_q (3 * k) hk0; rw [dvdIndicator_of_dvd hdvd] at hb_k; omega
    · exact hno3_q k ⟨hk0, hk1⟩
  · have hwt := schurWeight_cons p q hp_parts; rw [hcast, hw_q] at hwt; omega
  · intro a ha; rw [hp_parts, Multiset.mem_cons] at ha
    rcases ha with rfl | ha
    · omega
    · have := hb_q a ha; omega

/-- Largest-part removal bijection for `1 ≤ N`, `1 + dvdIndicator 2 N ≤ m`, and `N.toNat ≤ n`. -/
def schurWeightedBoundedWithMaxEquiv {N : ℤ} {m n : ℕ}
    (hN : 1 ≤ N) (hm : 1 + dvdIndicator 2 N ≤ m) (hn : N.toNat ≤ n) :
    {p : n.Partition // p ∈ schurWeightedBounded N m n ∧ N.toNat ∈ p.parts} ≃
      {q : (n - N.toNat).Partition //
        q ∈ schurWeightedBounded (N - 3 - (dvdIndicator 3 N : ℤ))
          (m - (1 + dvdIndicator 2 N)) (n - N.toNat)} where
  toFun p :=
    ⟨partitionWithPartEquiv (by omega) hn ⟨p.val, p.property.2⟩,
      erase_max_mem_schurWeightedBounded hN p.val p.property.1 p.property.2⟩
  invFun q :=
    ⟨((partitionWithPartEquiv (by omega) hn).symm q.val).val,
      ⟨cons_max_mem_schurWeightedBounded hN hm hn q.val q.property,
        ((partitionWithPartEquiv (by omega) hn).symm q.val).property⟩⟩
  left_inv p := by apply Subtype.ext; apply _root_.Nat.Partition.ext; simp
  right_inv q := Subtype.ext <| (partitionWithPartEquiv (by omega) hn).right_inv q.val

/-- Forward parts formula for `schurWeightedBoundedWithMaxEquiv`: erases `N.toNat`. -/
@[simp]
theorem schurWeightedBoundedWithMaxEquiv_apply_parts {N : ℤ} {m n : ℕ}
    (hN : 1 ≤ N) (hm : 1 + dvdIndicator 2 N ≤ m) (hn : N.toNat ≤ n)
    (p : {p : n.Partition // p ∈ schurWeightedBounded N m n ∧ N.toNat ∈ p.parts}) :
    (schurWeightedBoundedWithMaxEquiv hN hm hn p).val.parts = p.val.parts.erase N.toNat :=
  partitionWithPartEquiv_apply_parts (by omega) hn ⟨p.val, p.property.2⟩

/-- Inverse parts formula for `schurWeightedBoundedWithMaxEquiv`: adjoins `N.toNat`. -/
@[simp]
theorem schurWeightedBoundedWithMaxEquiv_symm_apply_parts {N : ℤ} {m n : ℕ}
    (hN : 1 ≤ N) (hm : 1 + dvdIndicator 2 N ≤ m) (hn : N.toNat ≤ n)
    (q : {q : (n - N.toNat).Partition //
      q ∈ schurWeightedBounded (N - 3 - (dvdIndicator 3 N : ℤ))
        (m - (1 + dvdIndicator 2 N)) (n - N.toNat)}) :
    ((schurWeightedBoundedWithMaxEquiv hN hm hn).symm q).val.parts = N.toNat ::ₘ q.val.parts :=
  partitionWithPartEquiv_symm_apply_parts (by omega) hn q.val

/-- Cardinality of the `N.toNat ∈ p.parts` fiber inside `schurWeightedBounded N m n` (`1 ≤ N`). -/
theorem card_schurWeightedBounded_filter_mem {N : ℤ} (hN : 1 ≤ N) (m n : ℕ) :
    ((schurWeightedBounded N m n).filter (fun p ↦ N.toNat ∈ p.parts)).card =
      if 1 + dvdIndicator 2 N ≤ m ∧ N.toNat ≤ n then
        schurWeightedBoundedCount (N - 3 - (dvdIndicator 3 N : ℤ))
          (m - (1 + dvdIndicator 2 N)) (n - N.toNat)
      else 0 := by
  split_ifs with h
  · rcases h with ⟨hm, hn⟩
    rw [schurWeightedBoundedCount_def, ← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr <|
      (Equiv.subtypeEquivRight fun p ↦ Finset.mem_filter).trans
        (schurWeightedBoundedWithMaxEquiv hN hm hn)
  · rw [schurWeightedBounded_filter_mem_eq_empty_of_not hN h, Finset.card_empty]

/-- Exact three-parameter recurrence for `D_N(m, n)` (`1 ≤ N`). -/
theorem schurWeightedBoundedCount_rec {N : ℤ} (hN : 1 ≤ N) (m n : ℕ) :
    schurWeightedBoundedCount N m n =
      schurWeightedBoundedCount (N - 1) m n +
        if 1 + dvdIndicator 2 N ≤ m ∧ N.toNat ≤ n then
          schurWeightedBoundedCount (N - 3 - (dvdIndicator 3 N : ℤ))
            (m - (1 + dvdIndicator 2 N)) (n - N.toNat)
        else 0 := by
  rw [schurWeightedBoundedCount_def,
    ← Finset.card_filter_add_card_filter_not (fun p : n.Partition ↦ N.toNat ∈ p.parts),
    add_comm, schurWeightedBounded_filter_notMem hN, ← schurWeightedBoundedCount_def,
    card_schurWeightedBounded_filter_mem hN]

/-! ### Section 4: Smallest-Odd-Part Peeling Bijection & Count Recurrence -/

/-- At `(m, n) = (0, 0)`, `C(0, 0) = {default}`. -/
@[simp]
theorem oddAtMostTwiceOfCard_zero_zero : oddAtMostTwiceOfCard 0 0 = {default} := by
  ext p; rw [Subsingleton.elim p default]; simp [isOddAtMostTwice_iff]

/-- There is a unique partition in `C(0, 0)`, namely the empty partition of `0`. -/
theorem card_oddAtMostTwiceOfCard_zero_zero : (oddAtMostTwiceOfCard 0 0).card = 1 := by
  rw [oddAtMostTwiceOfCard_zero_zero, Finset.card_singleton]

/-- For `n > 0`, no partition of `n` has `0` parts, so `C(0, n) = ∅`. -/
theorem oddAtMostTwiceOfCard_zero_left {n : ℕ} (hn : 0 < n) :
    oddAtMostTwiceOfCard 0 n = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  have hempty : p.parts = 0 := Multiset.card_eq_zero.mp (mem_oddAtMostTwiceOfCard.mp hp).2
  have hs := p.parts_sum; rw [hempty, Multiset.sum_zero] at hs; omega

/-- For `n > 0`, `|C(0, n)| = 0`. -/
theorem card_oddAtMostTwiceOfCard_zero_left {n : ℕ} (hn : 0 < n) :
    (oddAtMostTwiceOfCard 0 n).card = 0 := by
  rw [oddAtMostTwiceOfCard_zero_left hn, Finset.card_empty]

/-- For `m > 0`, `C(m, 0) = ∅`. -/
theorem oddAtMostTwiceOfCard_zero_right {m : ℕ} (hm : 0 < m) :
    oddAtMostTwiceOfCard m 0 = ∅ := oddAtMostTwiceOfCard_eq_empty_of_lt hm

/-- For `m > 0`, `|C(m, 0)| = 0`. -/
theorem card_oddAtMostTwiceOfCard_zero_right {m : ℕ} (hm : 0 < m) :
    (oddAtMostTwiceOfCard m 0).card = 0 := by
  rw [oddAtMostTwiceOfCard_zero_right hm, Finset.card_empty]

private def peelOnes (s : Multiset ℕ) : Multiset ℕ := (s.filter (· ≠ 1)).map (· - 2)

private def unpeelOnes (r : ℕ) (t : Multiset ℕ) : Multiset ℕ :=
  Multiset.replicate r 1 + t.map (· + 2)

private theorem filter_eq_one_eq_replicate (s : Multiset ℕ) :
    s.filter (· = 1) = Multiset.replicate (s.count 1) 1 := by
  ext a; rw [Multiset.count_filter, Multiset.count_replicate]
  split_ifs with h1 h2 <;> simp_all

private theorem unpeelOnes_peelOnes {s : Multiset ℕ} (hodd : ∀ a ∈ s, Odd a) :
    unpeelOnes (s.count 1) (peelOnes s) = s := by
  dsimp [unpeelOnes, peelOnes]; rw [Multiset.map_map]
  have hmap : Multiset.map ((· + 2) ∘ (· - 2)) (s.filter (· ≠ 1)) = s.filter (· ≠ 1) := by
    conv_rhs => rw [← Multiset.map_id (s.filter (· ≠ 1))]
    refine Multiset.map_congr rfl fun a ha ↦ ?_
    obtain ⟨has, hne1⟩ := Multiset.mem_filter.mp ha
    obtain ⟨k, rfl⟩ := hodd a has; dsimp; omega
  rw [hmap, ← filter_eq_one_eq_replicate, Multiset.filter_add_not (· = 1) s]

private theorem peelOnes_unpeelOnes (r : ℕ) (t : Multiset ℕ) :
    peelOnes (unpeelOnes r t) = t := by
  dsimp [peelOnes, unpeelOnes]; rw [Multiset.filter_add]
  have hrep : (Multiset.replicate r 1).filter (· ≠ 1) = 0 :=
    Multiset.filter_eq_nil.mpr fun a ha hne ↦ hne (Multiset.mem_replicate.mp ha).2
  have hmap1 : (t.map (· + 2)).filter (· ≠ 1) = t.map (· + 2) :=
    Multiset.filter_eq_self.mpr fun a ha ↦ by obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; omega
  rw [hrep, zero_add, hmap1, Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id t]
  exact Multiset.map_congr rfl fun b _ ↦ by dsimp; omega

private theorem count_one_unpeelOnes (r : ℕ) (t : Multiset ℕ) :
    (unpeelOnes r t).count 1 = r := by
  dsimp [unpeelOnes]; rw [Multiset.count_add, Multiset.count_replicate_self]
  have h0 : (t.map (· + 2)).count 1 = 0 :=
    Multiset.count_eq_zero.mpr fun h ↦ by obtain ⟨b, _, hb⟩ := Multiset.mem_map.mp h; omega
  omega

private theorem count_add_two_unpeelOnes (r : ℕ) (t : Multiset ℕ) (b : ℕ) :
    (unpeelOnes r t).count (b + 2) = t.count b := by
  dsimp [unpeelOnes]; rw [Multiset.count_add]
  have hrep : (Multiset.replicate r 1).count (b + 2) = 0 := by
    rw [Multiset.count_replicate]; split_ifs <;> omega
  have hmap : (t.map (· + 2)).count (b + 2) = t.count b :=
    Multiset.count_map_eq_count' (· + 2) t (fun _ _ h ↦ by dsimp at h; omega) b
  omega

private theorem card_unpeelOnes (r : ℕ) (t : Multiset ℕ) :
    (unpeelOnes r t).card = r + t.card := by
  dsimp [unpeelOnes]; rw [Multiset.card_add, Multiset.card_replicate, Multiset.card_map]

private theorem sum_unpeelOnes (r : ℕ) (t : Multiset ℕ) :
    (unpeelOnes r t).sum = r + t.sum + 2 * t.card := by
  dsimp [unpeelOnes]
  have hmap : (t.map (fun b ↦ b + 2)).sum = t.sum + 2 * t.card := by
    induction t using Multiset.induction with
    | empty => simp
    | cons b t ih => simp [ih]; omega
  rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one, hmap]; omega

/-- If `¬ (r ≤ m ∧ 2 * m - r ≤ n)`, no partition in `oddAtMostTwiceOfCard m n` can contain `1`
with multiplicity `r`. -/
theorem oddAtMostTwiceOfCard_filter_count_one_eq_empty_of_not {r m n : ℕ}
    (hnot : ¬ (r ≤ m ∧ 2 * m - r ≤ n)) :
    (oddAtMostTwiceOfCard m n).filter (fun p ↦ p.parts.count 1 = r) = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
  rw [Finset.mem_filter, mem_oddAtMostTwiceOfCard] at hp
  rcases hp with ⟨⟨hodd_p, hcard_p⟩, hcnt⟩
  have hunpeel := unpeelOnes_peelOnes (isOddAtMostTwice_iff.mp hodd_p).1
  have hcard := card_unpeelOnes (p.parts.count 1) (peelOnes p.parts)
  have hsum := sum_unpeelOnes (p.parts.count 1) (peelOnes p.parts)
  rw [hunpeel, hcnt, hcard_p] at hcard; rw [hunpeel, hcnt, p.parts_sum] at hsum
  exact hnot ⟨by omega, by omega⟩

private def peelPartition {r m n : ℕ} (p : n.Partition) (hp : p ∈ oddAtMostTwiceOfCard m n)
    (hsum : (peelOnes p.parts).sum = n + r - 2 * m) : (n + r - 2 * m).Partition where
  parts := peelOnes p.parts
  parts_pos {a} ha := by
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
    obtain ⟨hbs, hne1⟩ := Multiset.mem_filter.mp hb
    obtain ⟨k, rfl⟩ := (isOddAtMostTwice_iff.mp (mem_oddAtMostTwiceOfCard.mp hp).1).1 b hbs; omega
  parts_sum := hsum

private def unpeelPartition {r n : ℕ} (qparts : Multiset ℕ)
    (hsum : (unpeelOnes r qparts).sum = n) : n.Partition where
  parts := unpeelOnes r qparts
  parts_pos {a} ha := by
    rcases Multiset.mem_add.mp ha with ha | ha
    · rw [Multiset.mem_replicate] at ha; omega
    · obtain ⟨b, _, rfl⟩ := Multiset.mem_map.mp ha; omega
  parts_sum := hsum

/-- Smallest-odd-part peeling bijection for `r ≤ 2`, `r ≤ m`, and `2 * m - r ≤ n`. -/
def oddAtMostTwicePeelEquiv {r m n : ℕ}
    (hr : r ≤ 2) (hrm : r ≤ m) (hn : 2 * m - r ≤ n) :
    {p : n.Partition // p ∈ oddAtMostTwiceOfCard m n ∧ p.parts.count 1 = r} ≃
      {q : (n + r - 2 * m).Partition // q ∈ oddAtMostTwiceOfCard (m - r) (n + r - 2 * m)} where
  toFun p := by
    have hp := p.property.1; have hcnt := p.property.2
    obtain ⟨hodd_p, hcard_p⟩ := mem_oddAtMostTwiceOfCard.mp hp
    obtain ⟨hodd, hle2⟩ := isOddAtMostTwice_iff.mp hodd_p
    have hunpeel := unpeelOnes_peelOnes hodd
    have hcard_eq : r + (peelOnes p.val.parts).card = m := by
      have hc := card_unpeelOnes (p.val.parts.count 1) (peelOnes p.val.parts)
      rw [hunpeel, hcnt, hcard_p] at hc
      exact hc.symm
    have hsum : (peelOnes p.val.parts).sum = n + r - 2 * m := by
      have hs := sum_unpeelOnes (p.val.parts.count 1) (peelOnes p.val.parts)
      rw [hunpeel, hcnt, p.val.parts_sum] at hs; omega
    refine ⟨peelPartition p.val hp hsum, ?_⟩
    rw [mem_oddAtMostTwiceOfCard, isOddAtMostTwice_iff]
    refine ⟨⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩, by change (peelOnes p.val.parts).card = m - r; omega⟩
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
      obtain ⟨hbs, hne1⟩ := Multiset.mem_filter.mp hb
      obtain ⟨k, rfl⟩ := hodd b hbs; exact ⟨k - 1, by omega⟩
    · change (peelOnes p.val.parts).count a ≤ 2
      have hc := count_add_two_unpeelOnes (p.val.parts.count 1) (peelOnes p.val.parts) a
      rw [hunpeel] at hc; rw [← hc]
      have hmem_add : a + 2 ∈ p.val.parts := by
        rw [← hunpeel]; exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map.mpr ⟨a, ha, rfl⟩))
      exact hle2 (a + 2) hmem_add
  invFun q := by
    obtain ⟨hodd_q, hcard_q⟩ := mem_oddAtMostTwiceOfCard.mp q.property
    obtain ⟨hodd, hle2⟩ := isOddAtMostTwice_iff.mp hodd_q
    have hsum : (unpeelOnes r q.val.parts).sum = n := by
      rw [sum_unpeelOnes, q.val.parts_sum, hcard_q]; omega
    refine ⟨unpeelPartition q.val.parts hsum, ?_, count_one_unpeelOnes r q.val.parts⟩
    rw [mem_oddAtMostTwiceOfCard, isOddAtMostTwice_iff]
    refine ⟨⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩, ?_⟩
    · rcases Multiset.mem_add.mp ha with ha | ha
      · rw [(Multiset.mem_replicate.mp ha).2]; exact odd_one
      · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        obtain ⟨k, rfl⟩ := hodd b hb; exact ⟨k + 1, by omega⟩
    · rcases Multiset.mem_add.mp ha with ha | ha
      · rw [(Multiset.mem_replicate.mp ha).2]; change (unpeelOnes r q.val.parts).count 1 ≤ 2
        rw [count_one_unpeelOnes]; exact hr
      · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp ha
        change (unpeelOnes r q.val.parts).count (b + 2) ≤ 2
        rw [count_add_two_unpeelOnes]; exact hle2 b hb
    · change (unpeelOnes r q.val.parts).card = m; rw [card_unpeelOnes, hcard_q]; omega
  left_inv p := by
    apply Subtype.ext; apply _root_.Nat.Partition.ext
    dsimp [peelPartition, unpeelPartition]
    have hp_eq :=
      unpeelOnes_peelOnes (isOddAtMostTwice_iff.mp (mem_oddAtMostTwiceOfCard.mp p.property.1).1).1
    rw [p.property.2] at hp_eq; exact hp_eq
  right_inv q := by
    apply Subtype.ext; apply _root_.Nat.Partition.ext
    dsimp [peelPartition, unpeelPartition]
    exact peelOnes_unpeelOnes r q.val.parts

/-- Forward parts formula for `oddAtMostTwicePeelEquiv`: drops `1`s and subtracts `2`. -/
@[simp]
theorem oddAtMostTwicePeelEquiv_apply_parts {r m n : ℕ}
    (hr : r ≤ 2) (hrm : r ≤ m) (hn : 2 * m - r ≤ n)
    (p : {p : n.Partition // p ∈ oddAtMostTwiceOfCard m n ∧ p.parts.count 1 = r}) :
    (oddAtMostTwicePeelEquiv hr hrm hn p).val.parts =
      (p.val.parts.filter (· ≠ 1)).map (· - 2) := by
  simp [oddAtMostTwicePeelEquiv, peelPartition, peelOnes]

/-- Inverse parts formula for `oddAtMostTwicePeelEquiv`: adds `2` to parts and adjoins `r` ones. -/
@[simp]
theorem oddAtMostTwicePeelEquiv_symm_apply_parts {r m n : ℕ}
    (hr : r ≤ 2) (hrm : r ≤ m) (hn : 2 * m - r ≤ n)
    (q : {q : (n + r - 2 * m).Partition // q ∈ oddAtMostTwiceOfCard (m - r) (n + r - 2 * m)}) :
    ((oddAtMostTwicePeelEquiv hr hrm hn).symm q).val.parts =
      Multiset.replicate r 1 + q.val.parts.map (· + 2) := by
  simp [oddAtMostTwicePeelEquiv, unpeelPartition, unpeelOnes]

/-- Cardinality of the `p.parts.count 1 = r` fiber inside `C(m, n)` for `r ≤ 2`. -/
theorem card_oddAtMostTwiceOfCard_filter_count_one {r : ℕ} (hr : r ≤ 2) (m n : ℕ) :
    ((oddAtMostTwiceOfCard m n).filter (fun p ↦ p.parts.count 1 = r)).card =
      if r ≤ m ∧ 2 * m - r ≤ n then
        (oddAtMostTwiceOfCard (m - r) (n + r - 2 * m)).card
      else 0 := by
  split_ifs with h
  · rcases h with ⟨hrm, hn⟩
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr <|
      (Equiv.subtypeEquivRight fun p ↦ Finset.mem_filter).trans
        (oddAtMostTwicePeelEquiv hr hrm hn)
  · rw [oddAtMostTwiceOfCard_filter_count_one_eq_empty_of_not h, Finset.card_empty]

/-- Exact two-parameter peeling recurrence for `|C(m, n)|` (`1 ≤ m`). -/
theorem card_oddAtMostTwiceOfCard_rec {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    (oddAtMostTwiceOfCard m n).card =
      (if 2 * m ≤ n then (oddAtMostTwiceOfCard m (n - 2 * m)).card else 0) +
        (if 2 * m - 1 ≤ n then (oddAtMostTwiceOfCard (m - 1) (n + 1 - 2 * m)).card else 0) +
        (if 2 ≤ m ∧ 2 * m - 2 ≤ n then
          (oddAtMostTwiceOfCard (m - 2) (n + 2 - 2 * m)).card else 0) := by
  have hfib : (oddAtMostTwiceOfCard m n).card =
      ∑ r ∈ ({0, 1, 2} : Finset ℕ),
        ((oddAtMostTwiceOfCard m n).filter (fun p ↦ p.parts.count 1 = r)).card := by
    apply Finset.card_eq_sum_card_fiberwise
    intro p hp
    have hle2 : p.parts.count 1 ≤ 2 := by
      by_cases hmem : (1 : ℕ) ∈ p.parts
      · exact (isOddAtMostTwice_iff.mp (mem_oddAtMostTwiceOfCard.mp hp).1).2 1 hmem
      · rw [Multiset.count_eq_zero.mpr hmem]; omega
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
    dsimp only; omega
  rw [hfib, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
    ← add_assoc,
    card_oddAtMostTwiceOfCard_filter_count_one (r := 0) (by decide),
    card_oddAtMostTwiceOfCard_filter_count_one (r := 1) (by decide),
    card_oddAtMostTwiceOfCard_filter_count_one (r := 2) (by decide)]
  simp only [Nat.zero_le, true_and, Nat.sub_zero, Nat.add_zero, hm]

/-! ### Concrete Sharpness Witnesses and Small-Value Table Evaluations -/

/-- The partition `[6, 3]` of `9`, whose parts are distinct and differ by `3` yet violate the
consecutive-multiples-of-`3` condition (`3 * 1 ∈ parts ∧ 3 * 2 ∈ parts`). -/
@[expose] def sixThree : (9 : ℕ).Partition := ofSums 9 (↑([6, 3] : List ℕ)) rfl

/-- Definitional expansion of `PaperLib.Nat.Partition.sixThree`. -/
theorem sixThree_def : sixThree = ofSums 9 (↑([6, 3] : List ℕ)) rfl := rfl

/-- The parts multiset of `sixThree` is `[6, 3]`. -/
@[simp]
theorem sixThree_parts : sixThree.parts = (↑([6, 3] : List ℕ) : Multiset ℕ) := by decide

/-- The parts `[6, 3]` of `sixThree` are pairwise distinct. -/
theorem nodup_parts_sixThree : sixThree.parts.Nodup := by rw [sixThree_parts]; decide

/-- Distinct parts of `sixThree` differ by at least `3` (`3 + 3 ≤ 6`). -/
theorem gap_three_sixThree :
    ∀ a ∈ sixThree.parts, ∀ b ∈ sixThree.parts, a < b → a + 3 ≤ b := by
  rw [sixThree_parts]; decide

/-- `sixThree` is **not** a Schur partition because `3 * 1 = 3` and `3 * 2 = 6` both appear. -/
theorem not_isSchur_sixThree : ¬ IsSchur sixThree := by
  rw [isSchur_iff, sixThree_parts]; rintro ⟨_, _, hno3⟩; exact hno3 1 ⟨by decide, by decide⟩

/-- Sharpness of the consecutive-multiples-of-`3` clause in `IsSchur` at `n = 9`. -/
theorem exists_gap_three_not_isSchur_nine :
    ∃ p : (9 : ℕ).Partition,
      p.parts.Nodup ∧ (∀ a ∈ p.parts, ∀ b ∈ p.parts, a < b → a + 3 ≤ b) ∧ ¬ IsSchur p :=
  ⟨sixThree, nodup_parts_sixThree, gap_three_sixThree, not_isSchur_sixThree⟩

/-- The partition `[3, 3, 3]` of `9` into odd parts, excluded from `\mathcal{C}(9)` by multiplicity
`3 > 2`. -/
@[expose] def threeThreeThree : (9 : ℕ).Partition := ofSums 9 (↑([3, 3, 3] : List ℕ)) rfl

/-- Definitional expansion of `PaperLib.Nat.Partition.threeThreeThree`. -/
theorem threeThreeThree_def : threeThreeThree = ofSums 9 (↑([3, 3, 3] : List ℕ)) rfl := rfl

/-- The parts multiset of `threeThreeThree` is `[3, 3, 3]`. -/
@[simp]
theorem threeThreeThree_parts :
    threeThreeThree.parts = (↑([3, 3, 3] : List ℕ) : Multiset ℕ) := by decide

/-- `threeThreeThree` has all odd parts yet violates `IsOddAtMostTwice` (`count 3 = 3 > 2`). -/
theorem not_isOddAtMostTwice_threeThreeThree : ¬ IsOddAtMostTwice threeThreeThree := by
  rw [isOddAtMostTwice_iff, threeThreeThree_parts]
  rintro ⟨_, hle2⟩; exact absurd (hle2 3 (by decide)) (by decide)

/-- The partition `[9, 3]` of `12`, admitted into `\mathcal{D}(2, 12)` because `3` and `9` are
non-consecutive multiples of `3`. -/
@[expose] def nineThree : (12 : ℕ).Partition := ofSums 12 (↑([9, 3] : List ℕ)) rfl

/-- Definitional expansion of `PaperLib.Nat.Partition.nineThree`. -/
theorem nineThree_def : nineThree = ofSums 12 (↑([9, 3] : List ℕ)) rfl := rfl

/-- The parts multiset of `nineThree` is `[9, 3]`. -/
@[simp]
theorem nineThree_parts : nineThree.parts = (↑([9, 3] : List ℕ) : Multiset ℕ) := by decide

/-- `nineThree = [9, 3]` belongs to `schurWeighted 2 12`. -/
theorem mem_schurWeighted_nineThree : nineThree ∈ schurWeighted 2 12 := by
  rw [mem_schurWeighted, isSchur_iff, schurWeight_def, nineThree_parts]
  refine ⟨⟨by decide, by decide, fun k ⟨hk0, hk1⟩ ↦ ?_⟩, by decide⟩
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false] at hk0 hk1; omega

private def schurBoundedFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | _ + 1, 0, m, n => if m = 0 ∧ n = 0 then 1 else 0
  | fuel + 1, k + 1, m, n =>
    let w := 1 + if 2 ∣ (k + 1) then 1 else 0
    schurBoundedFuel fuel k m n +
      if w ≤ m ∧ k + 1 ≤ n then
        let shift := 3 + if 3 ∣ (k + 1) then 1 else 0
        schurBoundedFuel fuel (k + 1 - shift) (m - w) (n - (k + 1))
      else 0

private theorem schurWeightedBoundedCount_eq_fuel :
    ∀ (fuel k m n : ℕ), k < fuel →
      schurWeightedBoundedCount (k : ℤ) m n = schurBoundedFuel fuel k m n
  | 0, _, _, _, hk => absurd hk (Nat.not_lt_zero _)
  | _ + 1, 0, m, n, _ => by
    simpa [schurBoundedFuel] using schurWeightedBoundedCount_of_nonpos (le_refl 0) m n
  | fuel + 1, k + 1, m, n, hk => by
    have hk' : k < fuel := by omega
    have hrec := schurWeightedBoundedCount_rec (N := ((k + 1 : ℕ) : ℤ)) (by omega) m n
    have htoNat : (((k + 1 : ℕ) : ℤ)).toNat = k + 1 := rfl
    have hsub1 : ((k + 1 : ℕ) : ℤ) - 1 = (k : ℤ) := by omega
    rw [hrec, hsub1, htoNat, dvdIndicator_natCast 2 (k + 1), dvdIndicator_natCast 3 (k + 1),
      schurWeightedBoundedCount_eq_fuel fuel k m n hk']
    dsimp only [schurBoundedFuel]
    congr 1
    have hbranch :
        schurWeightedBoundedCount
            (((k + 1 : ℕ) : ℤ) - 3 - ((if 3 ∣ (k + 1) then 1 else 0 : ℕ) : ℤ))
            (m - (1 + if 2 ∣ (k + 1) then 1 else 0)) (n - (k + 1)) =
          schurBoundedFuel fuel (k + 1 - (3 + if 3 ∣ (k + 1) then 1 else 0))
            (m - (1 + if 2 ∣ (k + 1) then 1 else 0)) (n - (k + 1)) := by
      set s := if 3 ∣ (k + 1) then 1 else 0
      by_cases hle : 3 + s ≤ k + 1
      · have harg : ((k + 1 : ℕ) : ℤ) - 3 - (s : ℤ) = ((k + 1 - (3 + s) : ℕ) : ℤ) := by omega
        rw [harg]; exact schurWeightedBoundedCount_eq_fuel fuel _ _ _ (by omega)
      · have hnonpos : ((k + 1 : ℕ) : ℤ) - 3 - (s : ℤ) ≤ 0 := by omega
        have hsub0 : k + 1 - (3 + s) = 0 := by omega
        rw [hsub0, schurWeightedBoundedCount_of_nonpos hnonpos]
        cases fuel with
        | zero => omega
        | succ _ => rfl
    rw [hbranch]

private def oddPeelFuel : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | _ + 1, 0, n => if n = 0 then 1 else 0
  | fuel + 1, m + 1, n =>
    (if 2 * (m + 1) ≤ n then oddPeelFuel fuel (m + 1) (n - 2 * (m + 1)) else 0) +
      (if 2 * (m + 1) - 1 ≤ n then oddPeelFuel fuel m (n + 1 - 2 * (m + 1)) else 0) +
      (if 2 ≤ m + 1 ∧ 2 * (m + 1) - 2 ≤ n then
        oddPeelFuel fuel (m - 1) (n + 2 - 2 * (m + 1)) else 0)

private theorem card_oddAtMostTwiceOfCard_eq_fuel :
    ∀ (fuel m n : ℕ), m + n < fuel →
      (oddAtMostTwiceOfCard m n).card = oddPeelFuel fuel m n
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | _ + 1, 0, n, _ => by
    dsimp only [oddPeelFuel]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · simp [hn.ne', card_oddAtMostTwiceOfCard_zero_left hn]
  | fuel + 1, m + 1, n, h => by
    rw [card_oddAtMostTwiceOfCard_rec (by omega : 1 ≤ m + 1) n]
    dsimp only [oddPeelFuel]
    have t1 : (if 2 * (m + 1) ≤ n then (oddAtMostTwiceOfCard (m + 1) (n - 2 * (m + 1))).card
        else 0) =
        if 2 * (m + 1) ≤ n then oddPeelFuel fuel (m + 1) (n - 2 * (m + 1)) else 0 := by
      split_ifs with h1
      · exact card_oddAtMostTwiceOfCard_eq_fuel fuel _ _ (by omega)
      · rfl
    have t2 : (if 2 * (m + 1) - 1 ≤ n then
          (oddAtMostTwiceOfCard (m + 1 - 1) (n + 1 - 2 * (m + 1))).card else 0) =
        if 2 * (m + 1) - 1 ≤ n then oddPeelFuel fuel m (n + 1 - 2 * (m + 1)) else 0 := by
      split_ifs with h2
      · exact card_oddAtMostTwiceOfCard_eq_fuel fuel _ _ (by omega)
      · rfl
    have t3 : (if 2 ≤ m + 1 ∧ 2 * (m + 1) - 2 ≤ n then
          (oddAtMostTwiceOfCard (m + 1 - 2) (n + 2 - 2 * (m + 1))).card else 0) =
        if 2 ≤ m + 1 ∧ 2 * (m + 1) - 2 ≤ n then
          oddPeelFuel fuel (m - 1) (n + 2 - 2 * (m + 1)) else 0 := by
      split_ifs with h3
      · have hmsub : m + 1 - 2 = m - 1 := by omega
        rw [hmsub]; exact card_oddAtMostTwiceOfCard_eq_fuel fuel _ _ (by omega)
      · rfl
    rw [t1, t2, t3]

private theorem card_schurWeighted_eq_fuel (m n : ℕ) :
    (schurWeighted m n).card = schurBoundedFuel (n + 2) n m n := by
  rw [← schurWeightedBoundedCount_eq_card_schurWeighted (le_refl (n : ℤ)),
    schurWeightedBoundedCount_eq_fuel (n + 2) n m n (by omega)]

private theorem card_oddAtMostTwiceOfCard_eq_fuel_self (m n : ℕ) :
    (oddAtMostTwiceOfCard m n).card = oddPeelFuel (m + n + 1) m n :=
  card_oddAtMostTwiceOfCard_eq_fuel (m + n + 1) m n (Nat.lt_succ_self _)

/-- Exact evaluation `|C(3, 9)| = 2` (`{[7, 1, 1], [5, 3, 1]}`). -/
theorem card_oddAtMostTwiceOfCard_three_nine : (oddAtMostTwiceOfCard 3 9).card = 2 := by
  rw [card_oddAtMostTwiceOfCard_eq_fuel_self]; decide

/-- Exact evaluation `|\mathcal{D}(3, 9)| = 2` (`{[8, 1], [7, 2]}`). -/
theorem card_schurWeighted_three_nine : (schurWeighted 3 9).card = 2 := by
  rw [card_schurWeighted_eq_fuel]; decide

/-- Exact evaluation `|\mathcal{C}(9)| = 3` (`{[9], [7, 1, 1], [5, 3, 1]}`). -/
theorem card_oddAtMostTwice_nine : (oddAtMostTwice 9).card = 3 := by
  rw [card_oddAtMostTwice_eq_sum_oddAtMostTwiceOfCard]
  simp only [card_oddAtMostTwiceOfCard_eq_fuel_self]; decide

/-- Exact evaluation `|\mathcal{S}(9)| = 3` (`{[9], [8, 1], [7, 2]}`). -/
theorem card_schurPartitions_nine : (schurPartitions 9).card = 3 := by
  rw [card_schurPartitions_eq_sum_schurWeighted]
  simp only [card_schurWeighted_eq_fuel]; decide

/-- Exact evaluation `|\mathcal{C}(11)| = 5`
(`{[11], [9, 1, 1], [7, 3, 1], [5, 5, 1], [5, 3, 3]}`). -/
theorem card_oddAtMostTwice_eleven : (oddAtMostTwice 11).card = 5 := by
  rw [card_oddAtMostTwice_eq_sum_oddAtMostTwiceOfCard]
  simp only [card_oddAtMostTwiceOfCard_eq_fuel_self]; decide

/-- Exact evaluation `|\mathcal{S}(11)| = 5` (`{[11], [10, 1], [9, 2], [8, 3], [7, 4]}`). -/
theorem card_schurPartitions_eleven : (schurPartitions 11).card = 5 := by
  rw [card_schurPartitions_eq_sum_schurWeighted]
  simp only [card_schurWeighted_eq_fuel]; decide

/-- Exact evaluation `|C(2, 12)| = 3` (`{[11, 1], [9, 3], [7, 5]}`). -/
theorem card_oddAtMostTwiceOfCard_two_twelve : (oddAtMostTwiceOfCard 2 12).card = 3 := by
  rw [card_oddAtMostTwiceOfCard_eq_fuel_self]; decide

/-- Exact evaluation `|\mathcal{D}(2, 12)| = 3` (`{[12], [11, 1], [9, 3]}`). -/
theorem card_schurWeighted_two_twelve : (schurWeighted 2 12).card = 3 := by
  rw [card_schurWeighted_eq_fuel]; decide

end PaperLib.Nat.Partition
