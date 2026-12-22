module

public import PaperLib.Combinatorics.Enumerative.SchurPartition.Basic
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

import PaperLib.Combinatorics.Enumerative.SchurPartition.AlladiSchur

/-!
# Glaisher's Ternary Bijection and Schur's Modulo-6 Partition Theorem

Formalization (under standard Lean axioms) of Glaisher's base-`3` multiplicity bijection between
partitions into parts congruent to `1` or `5` modulo `6`
(`PaperLib.Nat.Partition.modSixOneOrFive`, `\mathcal{P}_{\pm 1 \bmod 6}`) and partitions into odd
parts occurring with multiplicity at most `2` (`PaperLib.Nat.Partition.oddAtMostTwice`,
`\mathcal{C}`), together with Schur's 1926 modulo-`6` partition theorem directly on Mathlib's
canonical `Nat.Partition n`.

Every positive odd integer `b` factors uniquely as `3 ^ e * c` with `e : ℕ` and `c` odd and
coprime to `3`, equivalently `c % 6 = 1 ∨ c % 6 = 5` (`PaperLib.Nat.Partition.oddThreePowEquiv`,
`PaperLib.Nat.Partition.existsUnique_three_pow_mul_of_odd`). Given `p ∈ modSixOneOrFive n`,
expanding each part multiplicity `p.parts.count c` in base `3` assigns to each odd part
`3 ^ e * c` the ternary digit `(p.parts.count c / 3 ^ e) % 3 ∈ {0, 1, 2}`, defining the explicit
bijection `PaperLib.Nat.Partition.glaisherTernaryEquiv n`. Its inverse contracts each odd part
`3 ^ e * c` back into `3 ^ e` copies of `c`, assigning to `c` the multiplicity
`∑ e ∈ Finset.range n, q.parts.count (3 ^ e * c) * 3 ^ e`. Combining this equivalence with
`PaperLib.Nat.Partition.card_oddAtMostTwice_eq_card_schurPartitions` yields Schur's modulo-`6`
theorem `(modSixOneOrFive n).card = (schurPartitions n).card`.

## Main definitions

- `PaperLib.Nat.Partition.IsModSixOneOrFive`,
  `PaperLib.Nat.Partition.instDecidableIsModSixOneOrFive`,
  `PaperLib.Nat.Partition.modSixOneOrFive`
- `PaperLib.Nat.Partition.oddThreePowEquiv`, `PaperLib.Nat.Partition.glaisherTernaryEquiv`
- `PaperLib.Nat.Partition.fiveFourOnes`, `PaperLib.Nat.Partition.fiveThreeOne`

## Main results

- `PaperLib.Nat.Partition.mod_six_eq_one_or_five_iff_odd_and_not_dvd_three`,
  `PaperLib.Nat.Partition.isModSixOneOrFive_iff_odd_and_not_dvd_three`,
  `PaperLib.Nat.Partition.IsModSixOneOrFive.of_le`,
  `PaperLib.Nat.Partition.modSixOneOrFive_eq_restricted`,
  `PaperLib.Nat.Partition.oddAtMostTwice_eq_odds_inter_countRestricted`
- `PaperLib.Nat.Partition.existsUnique_three_pow_mul_of_odd`
- `PaperLib.Nat.Partition.count_parts_glaisherTernaryEquiv_three_pow_mul`,
  `PaperLib.Nat.Partition.count_parts_glaisherTernaryEquiv_three_pow`,
  `PaperLib.Nat.Partition.count_parts_glaisherTernaryEquiv_of_modSix`,
  `PaperLib.Nat.Partition.count_parts_glaisherTernaryEquiv_of_even`,
  `PaperLib.Nat.Partition.count_parts_glaisherTernaryEquiv_symm`,
  `PaperLib.Nat.Partition.count_parts_glaisherTernaryEquiv_symm_of_modSix`,
  `PaperLib.Nat.Partition.count_parts_glaisherTernaryEquiv_symm_of_not_modSix`,
  `PaperLib.Nat.Partition.count_parts_glaisherTernaryEquiv_symm_eq_sum_range`,
  `PaperLib.Nat.Partition.glaisherTernaryEquiv_eq_self_iff`
- `PaperLib.Nat.Partition.card_modSixOneOrFive_eq_card_oddAtMostTwice`,
  `PaperLib.Nat.Partition.card_modSixOneOrFive_eq_card_schurPartitions`
- `PaperLib.Nat.Partition.glaisherTernaryEquiv_ones_three_pow`,
  `PaperLib.Nat.Partition.glaisherTernaryEquiv_ones_nine`,
  `PaperLib.Nat.Partition.glaisherTernaryEquiv_fiveFourOnes`,
  `PaperLib.Nat.Partition.glaisherTernaryEquiv_ones_twelve`,
  `PaperLib.Nat.Partition.card_modSixOneOrFive_nine`,
  `PaperLib.Nat.Partition.card_modSixOneOrFive_eleven`,
  `PaperLib.Nat.Partition.card_oddAtMostTwice_twelve`,
  `PaperLib.Nat.Partition.card_schurPartitions_twelve`,
  `PaperLib.Nat.Partition.card_modSixOneOrFive_twelve`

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

/-! ### Section 1: Modulo-6 Partition Predicate, Finset, and Mathlib Bridges -/

/-- A partition `p` of `n` belongs to `\mathcal{P}_{\pm 1 \bmod 6}(n)` (`IsModSixOneOrFive`) if
every part of `p` is congruent to `1` or `5` modulo `6`. -/
@[expose] def IsModSixOneOrFive {n : ℕ} (p : n.Partition) : Prop :=
  ∀ c ∈ p.parts, c % 6 = 1 ∨ c % 6 = 5

/-- Definitional characterization of `PaperLib.Nat.Partition.IsModSixOneOrFive`. -/
theorem IsModSixOneOrFive_def {n : ℕ} (p : n.Partition) :
    IsModSixOneOrFive p ↔ ∀ c ∈ p.parts, c % 6 = 1 ∨ c % 6 = 5 := Iff.rfl

/-- Logical equivalence unfolding `PaperLib.Nat.Partition.IsModSixOneOrFive`. -/
@[grind =]
theorem isModSixOneOrFive_iff {n : ℕ} {p : n.Partition} :
    IsModSixOneOrFive p ↔ ∀ c ∈ p.parts, c % 6 = 1 ∨ c % 6 = 5 := Iff.rfl

/-- Decidability of `PaperLib.Nat.Partition.IsModSixOneOrFive`. -/
instance instDecidableIsModSixOneOrFive {n : ℕ} (p : n.Partition) :
    Decidable (IsModSixOneOrFive p) :=
  decidable_of_iff (∀ c ∈ p.parts, c % 6 = 1 ∨ c % 6 = 5) Iff.rfl

/-- The empty partition of `0` satisfies `IsModSixOneOrFive`. -/
theorem isModSixOneOrFive_zero : IsModSixOneOrFive (default : (0 : ℕ).Partition) := by
  simp [isModSixOneOrFive_iff]

/-- Arithmetic characterization: a natural number `c` satisfies `c % 6 = 1 ∨ c % 6 = 5` if and only
if `c` is odd and not divisible by `3`. -/
theorem mod_six_eq_one_or_five_iff_odd_and_not_dvd_three {c : ℕ} :
    c % 6 = 1 ∨ c % 6 = 5 ↔ Odd c ∧ ¬ 3 ∣ c := by
  rw [Nat.odd_iff, Nat.dvd_iff_mod_eq_zero]
  omega

/-- Characterization of `IsModSixOneOrFive` via oddness and non-divisibility by `3`: a partition
`p` satisfies `IsModSixOneOrFive p` if and only if every part `c ∈ p.parts` is odd and not
divisible by `3`. -/
theorem isModSixOneOrFive_iff_odd_and_not_dvd_three {n : ℕ} {p : n.Partition} :
    IsModSixOneOrFive p ↔ ∀ c ∈ p.parts, Odd c ∧ ¬ 3 ∣ c := by
  simp only [isModSixOneOrFive_iff, mod_six_eq_one_or_five_iff_odd_and_not_dvd_three]

/-- Hereditary closure: any submultiset partition `q` of a partition `p` satisfying
`IsModSixOneOrFive` also satisfies `IsModSixOneOrFive`. -/
theorem IsModSixOneOrFive.of_le {m n : ℕ} {q : m.Partition} {p : n.Partition}
    (hp : IsModSixOneOrFive p) (hle : q.parts ≤ p.parts) : IsModSixOneOrFive q :=
  fun c hc ↦ hp c (Multiset.mem_of_le hle hc)

/-- The finite set `\mathcal{P}_{\pm 1 \bmod 6}(n)` of partitions of `n` into parts congruent to
`1` or `5` modulo `6`. -/
@[expose] def modSixOneOrFive (n : ℕ) : Finset n.Partition :=
  Finset.univ.filter IsModSixOneOrFive

/-- Definitional expansion of `PaperLib.Nat.Partition.modSixOneOrFive`. -/
theorem modSixOneOrFive_def (n : ℕ) :
    modSixOneOrFive n = Finset.univ.filter IsModSixOneOrFive := rfl

/-- Membership in `modSixOneOrFive n` is equivalent to `IsModSixOneOrFive`. -/
@[simp, grind =]
theorem mem_modSixOneOrFive {n : ℕ} {p : n.Partition} :
    p ∈ modSixOneOrFive n ↔ IsModSixOneOrFive p := by simp [modSixOneOrFive_def]

/-- At `n = 0`, `modSixOneOrFive 0` consists solely of the empty partition `default`. -/
@[simp]
theorem modSixOneOrFive_zero : modSixOneOrFive 0 = {default} := by
  ext p; simp [Subsingleton.elim p default, isModSixOneOrFive_iff]

/-- Bridge identifying `modSixOneOrFive n` with Mathlib's `Nat.Partition.restricted`. -/
theorem modSixOneOrFive_eq_restricted (n : ℕ) :
    modSixOneOrFive n = restricted n (fun c ↦ c % 6 = 1 ∨ c % 6 = 5) := rfl

/-- Bridge identifying `oddAtMostTwice n` with `odds n ∩ countRestricted n 3`. -/
theorem oddAtMostTwice_eq_odds_inter_countRestricted (n : ℕ) :
    oddAtMostTwice n = odds n ∩ countRestricted n 3 := by
  ext p
  simp only [mem_oddAtMostTwice, isOddAtMostTwice_iff, Finset.mem_inter, odds, restricted,
    countRestricted, Finset.mem_filter, Finset.mem_univ, true_and, Nat.not_even_iff_odd]
  exact and_congr_right' <| forall₂_congr fun _ _ ↦ Nat.lt_succ_iff.symm

/-! ### Section 2: Unique 3-adic Factorization of Odd Integers & Ternary Digit Helpers -/

private def threeVal (b : ℕ) : ℕ :=
  if h : 0 < b ∧ 3 ∣ b then threeVal (b / 3) + 1 else 0
termination_by b
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private def threeCompl (b : ℕ) : ℕ :=
  if h : 0 < b ∧ 3 ∣ b then threeCompl (b / 3) else b
termination_by b
decreasing_by exact Nat.div_lt_self h.1 (by decide)

private theorem threePow_mul_threeCompl (b : ℕ) : 3 ^ threeVal b * threeCompl b = b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rw [threeVal, threeCompl]
    split_ifs with h
    · rw [pow_succ', mul_assoc, ih (b / 3) (Nat.div_lt_self h.1 (by decide))]
      exact Nat.mul_div_cancel' h.2
    · simp

private theorem not_dvd_three_threeCompl {b : ℕ} (hb : 0 < b) : ¬ 3 ∣ threeCompl b := by
  induction b using Nat.strong_induction_on with
  | ind b ih =>
    rw [threeCompl]
    split_ifs with h
    · have _hle : 3 ≤ b := Nat.le_of_dvd hb h.2
      exact ih (b / 3) (Nat.div_lt_self hb (by decide)) (by omega)
    · exact fun hd ↦ h ⟨hb, hd⟩

private theorem odd_threeCompl_of_odd {b : ℕ} (hb : Odd b) : Odd (threeCompl b) :=
  (Nat.odd_mul.mp ((threePow_mul_threeCompl b).symm ▸ hb)).2

private theorem odd_pos {b : ℕ} (hb : Odd b) : 0 < b := by
  obtain ⟨_, rfl⟩ := hb; omega

private theorem modSix_threeCompl_of_odd {b : ℕ} (hb : Odd b) :
    threeCompl b % 6 = 1 ∨ threeCompl b % 6 = 5 :=
  mod_six_eq_one_or_five_iff_odd_and_not_dvd_three.mpr
    ⟨odd_threeCompl_of_odd hb, not_dvd_three_threeCompl (odd_pos hb)⟩

private theorem threeVal_and_threeCompl_three_pow_mul {c : ℕ} (hc0 : 0 < c) (hc3 : ¬ 3 ∣ c)
    (e : ℕ) : threeVal (3 ^ e * c) = e ∧ threeCompl (3 ^ e * c) = c := by
  induction e with
  | zero =>
    simp only [pow_zero, one_mul]
    rw [threeVal, threeCompl]
    split_ifs with h
    · exact absurd h.2 hc3
    · exact ⟨rfl, rfl⟩
  | succ e ih =>
    rw [pow_succ', mul_assoc, threeVal, threeCompl]
    have hpos : 0 < 3 * (3 ^ e * c) :=
      Nat.mul_pos (by decide) (Nat.mul_pos (Nat.pow_pos (by decide)) hc0)
    split_ifs with h
    · rw [Nat.mul_div_right _ (by decide), ih.1, ih.2]; exact ⟨rfl, rfl⟩
    · exact absurd ⟨hpos, dvd_mul_right 3 _⟩ h

private theorem threeVal_three_pow_mul {c : ℕ} (hc0 : 0 < c) (hc3 : ¬ 3 ∣ c) (e : ℕ) :
    threeVal (3 ^ e * c) = e := (threeVal_and_threeCompl_three_pow_mul hc0 hc3 e).1

private theorem threeCompl_three_pow_mul {c : ℕ} (hc0 : 0 < c) (hc3 : ¬ 3 ∣ c) (e : ℕ) :
    threeCompl (3 ^ e * c) = c := (threeVal_and_threeCompl_three_pow_mul hc0 hc3 e).2

private theorem pos_and_not_dvd_three_of_modSix {c : ℕ} (hc : c % 6 = 1 ∨ c % 6 = 5) :
    0 < c ∧ ¬ 3 ∣ c := by
  have ⟨hodd, h3⟩ := mod_six_eq_one_or_five_iff_odd_and_not_dvd_three.mp hc
  exact ⟨odd_pos hodd, h3⟩

/-- Canonical `3`-adic factorization equivalence `(c, e) ↦ 3 ^ e * c` between pairs `(c, e)` with
`c % 6 = 1 ∨ c % 6 = 5` and `e : ℕ` and positive odd integers `{b : ℕ // Odd b}`. -/
def oddThreePowEquiv : {c : ℕ // c % 6 = 1 ∨ c % 6 = 5} × ℕ ≃ {b : ℕ // Odd b} where
  toFun x := ⟨3 ^ x.2 * x.1.val, Odd.mul (Odd.pow (by decide))
    (mod_six_eq_one_or_five_iff_odd_and_not_dvd_three.mp x.1.property).1⟩
  invFun b := (⟨threeCompl b.val, modSix_threeCompl_of_odd b.property⟩, threeVal b.val)
  left_inv x := by
    rcases x with ⟨⟨c, hc⟩, e⟩
    obtain ⟨hc0, hc3⟩ := pos_and_not_dvd_three_of_modSix hc
    ext <;> dsimp
    · exact threeCompl_three_pow_mul hc0 hc3 e
    · exact threeVal_three_pow_mul hc0 hc3 e
  right_inv b := Subtype.ext (threePow_mul_threeCompl b.val)

/-- Forward evaluation of `PaperLib.Nat.Partition.oddThreePowEquiv`: `(c, e) ↦ 3 ^ e * c`. -/
@[simp, grind =]
theorem oddThreePowEquiv_apply_coe (x : {c : ℕ // c % 6 = 1 ∨ c % 6 = 5} × ℕ) :
    (oddThreePowEquiv x : ℕ) = 3 ^ x.2 * x.1.val := by simp [oddThreePowEquiv]

/-- Unique `3`-adic factorization of odd integers: every odd natural number `b` factors uniquely as
`b = 3 ^ e * c` with `Odd c` and `¬ 3 ∣ c`. -/
theorem existsUnique_three_pow_mul_of_odd {b : ℕ} (hb : Odd b) :
    ∃! p : ℕ × ℕ, Odd p.2 ∧ ¬ 3 ∣ p.2 ∧ b = 3 ^ p.1 * p.2 := by
  refine ⟨(threeVal b, threeCompl b), ⟨odd_threeCompl_of_odd hb,
    not_dvd_three_threeCompl (odd_pos hb), (threePow_mul_threeCompl b).symm⟩, ?_⟩
  rintro ⟨e, c⟩ ⟨hodd, h3, rfl⟩
  ext <;> dsimp
  · exact (threeVal_three_pow_mul (odd_pos hodd) h3 e).symm
  · exact (threeCompl_three_pow_mul (odd_pos hodd) h3 e).symm

private def ternaryDigits (m : ℕ) : Multiset ℕ :=
  if h : m = 0 then 0
  else Multiset.replicate (m % 3) 1 + (ternaryDigits (m / 3)).map (3 * ·)
termination_by m
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

private theorem multiset_sum_map_mul_left (k : ℕ) (s : Multiset ℕ) :
    (s.map (k * ·)).sum = k * s.sum := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih, mul_add]

private theorem multiset_sum_map_mul_right (k : ℕ) (s : Multiset ℕ) :
    (s.map (· * k)).sum = s.sum * k := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih => simp [ih, add_mul]

private theorem mem_ternaryDigits_exists_pow {m x : ℕ} (hx : x ∈ ternaryDigits m) :
    ∃ e : ℕ, x = 3 ^ e := by
  induction m using Nat.strong_induction_on generalizing x with
  | ind m ih =>
    rw [ternaryDigits] at hx
    split_ifs at hx with hm
    · simp at hx
    · rcases Multiset.mem_add.mp hx with hx | hx
      · exact ⟨0, (Multiset.mem_replicate.mp hx).2⟩
      · obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hx
        obtain ⟨e, rfl⟩ := ih (m / 3) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide)) hy
        exact ⟨e + 1, by rw [pow_succ']⟩

private theorem sum_ternaryDigits (m : ℕ) : (ternaryDigits m).sum = m := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rw [ternaryDigits]
    split_ifs with hm
    · subst hm; simp
    · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one,
        multiset_sum_map_mul_left,
        ih (m / 3) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide))]
      omega

private theorem count_ternaryDigits_pow (m e : ℕ) :
    (ternaryDigits m).count (3 ^ e) = (m / 3 ^ e) % 3 := by
  induction m using Nat.strong_induction_on generalizing e with
  | ind m ih =>
    rw [ternaryDigits]
    split_ifs with hm
    · subst hm; simp
    · rw [Multiset.count_add]
      cases e with
      | zero =>
        simp only [pow_zero, Nat.div_one, Multiset.count_replicate_self]
        have h0 : ((ternaryDigits (m / 3)).map (3 * ·)).count 1 = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ by
            obtain ⟨y, _, hy⟩ := Multiset.mem_map.mp hmem; omega
        omega
      | succ e =>
        rw [pow_succ']
        have hrep : (Multiset.replicate (m % 3) 1).count (3 * 3 ^ e) = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦ by
            have _hpow : 0 < 3 ^ e := Nat.pow_pos (by decide)
            have heq := (Multiset.mem_replicate.mp hmem).2
            omega
        have hmap : ((ternaryDigits (m / 3)).map (3 * ·)).count (3 * 3 ^ e) =
            (ternaryDigits (m / 3)).count (3 ^ e) :=
          Multiset.count_map_eq_count' (3 * ·) _ (fun _ _ h ↦ by dsimp at h; omega) (3 ^ e)
        rw [hrep, zero_add, hmap,
          ih (m / 3) (Nat.div_lt_self (Nat.pos_of_ne_zero hm) (by decide)) e,
          Nat.div_div_eq_div_mul, mul_comm 3 (3 ^ e), mul_comm (3 ^ e) 3]

private theorem sum_ternary_digits_eq_self :
    ∀ {K m : ℕ}, m < 3 ^ K → ∑ e ∈ Finset.range K, ((m / 3 ^ e) % 3) * 3 ^ e = m
  | 0, m, hm => by
    have hm0 : m = 0 := by simpa using hm
    subst hm0; simp
  | K + 1, m, hm => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one, pow_succ']
    have hpull :
        ∑ k ∈ Finset.range K, (m / (3 * 3 ^ k) % 3) * (3 * 3 ^ k) =
          3 * ∑ k ∈ Finset.range K, ((m / 3 / 3 ^ k) % 3) * 3 ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.div_div_eq_div_mul, mul_comm 3 (3 ^ k), mul_comm (3 ^ k) 3, mul_left_comm]
    have hlt : m / 3 < 3 ^ K := by
      rw [pow_succ'] at hm; omega
    rw [hpull, sum_ternary_digits_eq_self hlt]
    omega

private theorem ternary_digit_of_sum_lt_three :
    ∀ {K : ℕ} {d : ℕ → ℕ}, (∀ k < K, d k < 3) → ∀ {e : ℕ}, e < K →
      ((∑ k ∈ Finset.range K, d k * 3 ^ k) / 3 ^ e) % 3 = d e
  | 0, _, _, _, he => absurd he (Nat.not_lt_zero _)
  | K + 1, d, hd, e, he => by
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, pow_succ']
    have hpull :
        ∑ k ∈ Finset.range K, d (k + 1) * (3 * 3 ^ k) =
          3 * ∑ k ∈ Finset.range K, d (k + 1) * 3 ^ k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ mul_left_comm (d (k + 1)) 3 (3 ^ k)
    rw [hpull]
    set S := ∑ k ∈ Finset.range K, d (k + 1) * 3 ^ k
    have hd0 : d 0 < 3 := hd 0 (Nat.zero_lt_succ K)
    cases e with
    | zero =>
      simp only [pow_zero, Nat.div_one]
      omega
    | succ e =>
      have hdiv : (3 * S + d 0) / 3 ^ (e + 1) = S / 3 ^ e := by
        rw [pow_succ', ← Nat.div_div_eq_div_mul,
          show (3 * S + d 0) / 3 = S by omega]
      rw [hdiv]
      exact ternary_digit_of_sum_lt_three (d := fun k ↦ d (k + 1))
        (fun k hk ↦ hd (k + 1) (Nat.succ_lt_succ hk)) (Nat.lt_of_succ_lt_succ he)

/-! ### Section 3: Explicit Glaisher Ternary Bijection & Multiplicity API -/

private def glaisherForwardMultiset (s : Multiset ℕ) : Multiset ℕ :=
  s.toFinset.val.bind fun c ↦ (ternaryDigits (s.count c)).map (· * c)

private theorem sum_glaisherForwardMultiset (s : Multiset ℕ) :
    (glaisherForwardMultiset s).sum = s.sum := by
  dsimp [glaisherForwardMultiset]
  rw [Multiset.sum_bind]
  change (∑ c ∈ s.toFinset, ((ternaryDigits (s.count c)).map (· * c)).sum) = s.sum
  have hterm :
      (∑ c ∈ s.toFinset, ((ternaryDigits (s.count c)).map (· * c)).sum) =
        ∑ c ∈ s.toFinset, s.count c • c :=
    Finset.sum_congr rfl fun c _ ↦ by
      rw [multiset_sum_map_mul_right, sum_ternaryDigits, smul_eq_mul]
  rw [hterm, Finset.sum_multiset_count]

private theorem odd_of_mem_glaisherForwardMultiset {s : Multiset ℕ}
    (hs : ∀ c ∈ s, c % 6 = 1 ∨ c % 6 = 5) {b : ℕ} (hb : b ∈ glaisherForwardMultiset s) :
    Odd b := by
  dsimp [glaisherForwardMultiset] at hb
  obtain ⟨c, hc, hbc⟩ := Multiset.mem_bind.mp hb
  rw [Multiset.mem_dedup] at hc
  obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hbc
  obtain ⟨e, rfl⟩ := mem_ternaryDigits_exists_pow hx
  exact Odd.mul (Odd.pow (by decide))
    (mod_six_eq_one_or_five_iff_odd_and_not_dvd_three.mp (hs c hc)).1

private theorem count_glaisherForwardMultiset_three_pow_mul {s : Multiset ℕ}
    (hs : ∀ x ∈ s, x % 6 = 1 ∨ x % 6 = 5) {c : ℕ}
    (hc : c % 6 = 1 ∨ c % 6 = 5) (e : ℕ) :
    (glaisherForwardMultiset s).count (3 ^ e * c) = (s.count c / 3 ^ e) % 3 := by
  obtain ⟨hc0, hc3⟩ := pos_and_not_dvd_three_of_modSix hc
  dsimp [glaisherForwardMultiset]
  rw [Multiset.count_bind]
  change (∑ x ∈ s.toFinset, ((ternaryDigits (s.count x)).map (· * x)).count (3 ^ e * c)) =
    (s.count c / 3 ^ e) % 3
  have hother : ∀ x ∈ s.toFinset, x ≠ c →
      ((ternaryDigits (s.count x)).map (· * x)).count (3 ^ e * c) = 0 := by
    intro x hx hne
    rw [Multiset.mem_toFinset] at hx
    obtain ⟨hx0, hx3⟩ := pos_and_not_dvd_three_of_modSix (hs x hx)
    refine Multiset.count_eq_zero.mpr fun hmem ↦ hne ?_
    obtain ⟨y, hy, hyx⟩ := Multiset.mem_map.mp hmem
    obtain ⟨e', rfl⟩ := mem_ternaryDigits_exists_pow hy
    have hcompl := congr_arg threeCompl hyx
    rwa [threeCompl_three_pow_mul hx0 hx3 e', threeCompl_three_pow_mul hc0 hc3 e] at hcompl
  by_cases hcs : c ∈ s.toFinset
  · rw [Finset.sum_eq_single c hother (fun hnot ↦ absurd hcs hnot),
      Multiset.count_map_eq_count' (· * c) _ (fun _ _ h ↦ Nat.eq_of_mul_eq_mul_right hc0 h)
        (3 ^ e),
      count_ternaryDigits_pow]
  · rw [Finset.sum_eq_zero fun x hx ↦ hother x hx (fun heq ↦ hcs (heq ▸ hx)),
      Multiset.count_eq_zero.mpr (Multiset.mem_toFinset.not.mp hcs)]
    simp

private def glaisherInverseMultiset (t : Multiset ℕ) : Multiset ℕ :=
  t.bind fun b ↦ Multiset.replicate (3 ^ threeVal b) (threeCompl b)

private theorem sum_glaisherInverseMultiset (t : Multiset ℕ) :
    (glaisherInverseMultiset t).sum = t.sum := by
  dsimp [glaisherInverseMultiset]
  induction t using Multiset.induction with
  | empty => simp
  | cons b t ih =>
    rw [Multiset.cons_bind, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul,
      threePow_mul_threeCompl, ih, Multiset.sum_cons]

private theorem modSix_of_mem_glaisherInverseMultiset {t : Multiset ℕ}
    (ht : ∀ b ∈ t, Odd b) {c : ℕ} (hc : c ∈ glaisherInverseMultiset t) :
    c % 6 = 1 ∨ c % 6 = 5 := by
  dsimp [glaisherInverseMultiset] at hc
  obtain ⟨b, hb, hcb⟩ := Multiset.mem_bind.mp hc
  rw [(Multiset.mem_replicate.mp hcb).2]
  exact modSix_threeCompl_of_odd (ht b hb)

private theorem lt_three_pow_mul_of_le {n K e c : ℕ} (hnK : n < 3 ^ K) (hKe : K ≤ e)
    (hc0 : 0 < c) : n < 3 ^ e * c :=
  lt_of_lt_of_le hnK
    ((Nat.pow_le_pow_right (by decide) hKe).trans (Nat.le_mul_of_pos_right _ hc0))

private theorem count_glaisherInverseMultiset_of_modSix {n : ℕ} {t : Multiset ℕ}
    (ht_pos : ∀ b ∈ t, 0 < b) (ht_le : ∀ b ∈ t, b ≤ n)
    {c : ℕ} (hc : c % 6 = 1 ∨ c % 6 = 5) :
    (glaisherInverseMultiset t).count c =
      ∑ e ∈ Finset.range n, t.count (3 ^ e * c) * 3 ^ e := by
  obtain ⟨hc0, hc3⟩ := pos_and_not_dvd_three_of_modSix hc
  dsimp [glaisherInverseMultiset]
  induction t using Multiset.induction with
  | empty => simp
  | cons b t ih =>
    have _hb0 : 0 < b := ht_pos b (Multiset.mem_cons_self b t)
    have hbn : b ≤ n := ht_le b (Multiset.mem_cons_self b t)
    have iht := ih (fun x hx ↦ ht_pos x (Multiset.mem_cons_of_mem hx))
      (fun x hx ↦ ht_le x (Multiset.mem_cons_of_mem hx))
    rw [Multiset.cons_bind, Multiset.count_add, iht]
    have hsplit :
        ∑ e ∈ Finset.range n, (b ::ₘ t).count (3 ^ e * c) * 3 ^ e =
          (∑ e ∈ Finset.range n, (if 3 ^ e * c = b then 3 ^ e else 0)) +
            ∑ e ∈ Finset.range n, t.count (3 ^ e * c) * 3 ^ e := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [Multiset.count_cons]
      split_ifs with heq
      · rw [add_mul, one_mul, add_comm]
      · simp
    rw [hsplit]
    congr 1
    by_cases hcb : c = threeCompl b
    · rw [Multiset.count_replicate]
      simp only [hcb.symm, ↓reduceIte]
      have hbfac : b = 3 ^ threeVal b * c := by rw [hcb, threePow_mul_threeCompl]
      have hval_lt : threeVal b < n := by
        by_contra hge
        have hgt := lt_three_pow_mul_of_le (Nat.lt_pow_self (by decide)) (Nat.not_lt.mp hge) hc0
        omega
      rw [Finset.sum_eq_single (threeVal b)]
      · simp [hbfac.symm]
      · intro e _ hne
        split_ifs with heq
        · exfalso; apply hne
          have hv := congr_arg threeVal heq
          rwa [threeVal_three_pow_mul hc0 hc3 e] at hv
        · rfl
      · exact fun hnot ↦ absurd (Finset.mem_range.mpr hval_lt) hnot
    · rw [Multiset.count_replicate]
      simp only [Ne.symm hcb, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      split_ifs with heq
      · exfalso; apply hcb
        have hcpl := congr_arg threeCompl heq
        rwa [threeCompl_three_pow_mul hc0 hc3 e] at hcpl
      · rfl

private def glaisherForwardPartition {n : ℕ}
    (p : {p : n.Partition // p ∈ modSixOneOrFive n}) :
    {q : n.Partition // q ∈ oddAtMostTwice n} := by
  have hp := mem_modSixOneOrFive.mp p.property
  have hodd : ∀ b ∈ glaisherForwardMultiset p.val.parts, Odd b :=
    fun _ hb ↦ odd_of_mem_glaisherForwardMultiset hp hb
  refine ⟨⟨glaisherForwardMultiset p.val.parts, fun hb ↦ odd_pos (hodd _ hb),
    (sum_glaisherForwardMultiset p.val.parts).trans p.val.parts_sum⟩, ?_⟩
  rw [mem_oddAtMostTwice, isOddAtMostTwice_iff]
  refine ⟨hodd, fun b hb ↦ ?_⟩
  have hb_odd : Odd b := hodd b hb
  have hbfac : b = 3 ^ threeVal b * threeCompl b := (threePow_mul_threeCompl b).symm
  rw [hbfac,
    count_glaisherForwardMultiset_three_pow_mul hp (modSix_threeCompl_of_odd hb_odd) (threeVal b)]
  omega

private def glaisherInversePartition {n : ℕ}
    (q : {q : n.Partition // q ∈ oddAtMostTwice n}) :
    {p : n.Partition // p ∈ modSixOneOrFive n} := by
  have hq_odd : ∀ b ∈ q.val.parts, Odd b :=
    (isOddAtMostTwice_iff.mp (mem_oddAtMostTwice.mp q.property)).1
  have hmod : ∀ c ∈ glaisherInverseMultiset q.val.parts, c % 6 = 1 ∨ c % 6 = 5 :=
    fun _ hc ↦ modSix_of_mem_glaisherInverseMultiset hq_odd hc
  refine ⟨⟨glaisherInverseMultiset q.val.parts,
    fun hc ↦ (pos_and_not_dvd_three_of_modSix (hmod _ hc)).1,
    (sum_glaisherInverseMultiset q.val.parts).trans q.val.parts_sum⟩, ?_⟩
  rwa [mem_modSixOneOrFive, isModSixOneOrFive_iff]

/-- **Glaisher's ternary bijection**: expanding part multiplicities in base `3` establishes a
canonical bijection between partitions `p ∈ modSixOneOrFive n` (parts congruent to `1` or `5`
modulo `6`) and partitions `q ∈ oddAtMostTwice n` (odd parts with multiplicity at most `2`). -/
def glaisherTernaryEquiv (n : ℕ) :
    {p : n.Partition // p ∈ modSixOneOrFive n} ≃ {p : n.Partition // p ∈ oddAtMostTwice n} where
  toFun := glaisherForwardPartition
  invFun := glaisherInversePartition
  left_inv p := by
    apply Subtype.ext; apply _root_.Nat.Partition.ext; ext c
    have hp := mem_modSixOneOrFive.mp p.property
    let q := glaisherForwardPartition p
    have hq_odd := (isOddAtMostTwice_iff.mp (mem_oddAtMostTwice.mp q.property)).1
    change (glaisherInverseMultiset q.val.parts).count c = p.val.parts.count c
    by_cases hc : c % 6 = 1 ∨ c % 6 = 5
    · rw [count_glaisherInverseMultiset_of_modSix (fun _ hb ↦ q.val.parts_pos hb)
        (fun _ hb ↦ le_of_mem_parts hb) hc]
      have hterms :
          ∑ e ∈ Finset.range n, q.val.parts.count (3 ^ e * c) * 3 ^ e =
            ∑ e ∈ Finset.range n, ((p.val.parts.count c / 3 ^ e) % 3) * 3 ^ e :=
        Finset.sum_congr rfl fun e _ ↦ by
          change (glaisherForwardMultiset p.val.parts).count (3 ^ e * c) * 3 ^ e = _
          rw [count_glaisherForwardMultiset_three_pow_mul hp hc e]
      have hlt : p.val.parts.count c < 3 ^ n :=
        lt_of_le_of_lt ((Multiset.count_le_card c p.val.parts).trans p.val.card_parts_le)
          (Nat.lt_pow_self (by decide))
      rw [hterms, sum_ternary_digits_eq_self hlt]
    · rw [Multiset.count_eq_zero.mpr fun hmem ↦
          hc (modSix_of_mem_glaisherInverseMultiset hq_odd hmem),
        Multiset.count_eq_zero.mpr fun hmem ↦ hc (hp c hmem)]
  right_inv q := by
    apply Subtype.ext; apply _root_.Nat.Partition.ext; ext b
    obtain ⟨hq_odd, hq_le2⟩ := isOddAtMostTwice_iff.mp (mem_oddAtMostTwice.mp q.property)
    let p := glaisherInversePartition q
    have hp := mem_modSixOneOrFive.mp p.property
    change (glaisherForwardMultiset p.val.parts).count b = q.val.parts.count b
    by_cases hev : Even b
    · rw [Multiset.count_eq_zero.mpr fun hmem ↦
          (Nat.not_even_iff_odd.mpr (odd_of_mem_glaisherForwardMultiset hp hmem)) hev,
        Multiset.count_eq_zero.mpr fun hmem ↦ (Nat.not_even_iff_odd.mpr (hq_odd b hmem)) hev]
    · have hb_odd : Odd b := Nat.not_even_iff_odd.mp hev
      set e := threeVal b
      set c := threeCompl b
      have hc : c % 6 = 1 ∨ c % 6 = 5 := modSix_threeCompl_of_odd hb_odd
      obtain ⟨hc0, _⟩ := pos_and_not_dvd_three_of_modSix hc
      have hbfac : b = 3 ^ e * c := (threePow_mul_threeCompl b).symm
      by_cases hen : e < n
      · rw [hbfac, count_glaisherForwardMultiset_three_pow_mul hp hc e]
        have hp_cnt : p.val.parts.count c =
            ∑ k ∈ Finset.range n, q.val.parts.count (3 ^ k * c) * 3 ^ k :=
          count_glaisherInverseMultiset_of_modSix (fun _ hx ↦ q.val.parts_pos hx)
            (fun _ hx ↦ le_of_mem_parts hx) hc
        rw [hp_cnt]
        refine ternary_digit_of_sum_lt_three (fun k _ ↦ ?_) hen
        by_cases hmem : 3 ^ k * c ∈ q.val.parts
        · exact Nat.lt_succ_of_le (hq_le2 _ hmem)
        · rw [Multiset.count_eq_zero.mpr hmem]; decide
      · have hgt : n < b :=
          hbfac ▸ lt_three_pow_mul_of_le (Nat.lt_pow_self (by decide)) (Nat.not_lt.mp hen) hc0
        have h0_lhs : (glaisherForwardMultiset p.val.parts).count b = 0 :=
          Multiset.count_eq_zero.mpr fun hmem ↦
            not_lt_of_ge (le_of_mem_parts (p := (glaisherForwardPartition p).val) hmem) hgt
        rw [h0_lhs, Multiset.count_eq_zero.mpr fun hmem ↦ not_lt_of_ge (le_of_mem_parts hmem) hgt]

/-- At `n = 0`, `glaisherTernaryEquiv 0` sends the unique empty partition to `default`. -/
@[simp]
theorem glaisherTernaryEquiv_zero (p : {p : (0 : ℕ).Partition // p ∈ modSixOneOrFive 0}) :
    (glaisherTernaryEquiv 0 p).val = default := Subsingleton.elim _ _

/-- At `n = 0`, `(glaisherTernaryEquiv 0).symm` sends the unique empty partition to `default`. -/
@[simp]
theorem glaisherTernaryEquiv_zero_symm (q : {p : (0 : ℕ).Partition // p ∈ oddAtMostTwice 0}) :
    ((glaisherTernaryEquiv 0).symm q).val = default := Subsingleton.elim _ _

/-- Forward multiplicity formula for `glaisherTernaryEquiv`: at `3 ^ e * c` with
`c % 6 = 1 ∨ c % 6 = 5`, the multiplicity in `(glaisherTernaryEquiv n p).1` is the `e`-th ternary
digit `(p.1.parts.count c / 3 ^ e) % 3`. -/
@[simp, grind =]
theorem count_parts_glaisherTernaryEquiv_three_pow_mul {n : ℕ}
    (p : {p : n.Partition // p ∈ modSixOneOrFive n}) {c : ℕ}
    (hc : c % 6 = 1 ∨ c % 6 = 5) (e : ℕ) :
    (glaisherTernaryEquiv n p).val.parts.count (3 ^ e * c) =
      (p.val.parts.count c / 3 ^ e) % 3 :=
  count_glaisherForwardMultiset_three_pow_mul (mem_modSixOneOrFive.mp p.property) hc e

/-- Forward multiplicity formula at pure powers of `3`: the multiplicity of `3 ^ e` in
`(glaisherTernaryEquiv n p).1` is `(p.1.parts.count 1 / 3 ^ e) % 3`. -/
@[simp, grind =]
theorem count_parts_glaisherTernaryEquiv_three_pow {n : ℕ}
    (p : {p : n.Partition // p ∈ modSixOneOrFive n}) (e : ℕ) :
    (glaisherTernaryEquiv n p).val.parts.count (3 ^ e) =
      (p.val.parts.count 1 / 3 ^ e) % 3 := by
  simpa using count_parts_glaisherTernaryEquiv_three_pow_mul p (c := 1) (by decide) e

/-- Forward multiplicity formula at `e = 0`: for `c % 6 = 1 ∨ c % 6 = 5`, the multiplicity of `c`
in `(glaisherTernaryEquiv n p).1` is `p.1.parts.count c % 3`. -/
theorem count_parts_glaisherTernaryEquiv_of_modSix {n : ℕ}
    (p : {p : n.Partition // p ∈ modSixOneOrFive n}) {c : ℕ}
    (hc : c % 6 = 1 ∨ c % 6 = 5) :
    (glaisherTernaryEquiv n p).val.parts.count c = p.val.parts.count c % 3 := by
  simpa using count_parts_glaisherTernaryEquiv_three_pow_mul p hc 0

/-- Forward multiplicity formula at even parts: every even integer `b` has multiplicity `0` in
`(glaisherTernaryEquiv n p).1`. -/
@[simp, grind =]
theorem count_parts_glaisherTernaryEquiv_of_even {n : ℕ}
    (p : {p : n.Partition // p ∈ modSixOneOrFive n}) {b : ℕ} (hb : Even b) :
    (glaisherTernaryEquiv n p).val.parts.count b = 0 := by
  have hodd := (isOddAtMostTwice_iff.mp (mem_oddAtMostTwice.mp
      (glaisherTernaryEquiv n p).property)).1
  exact Multiset.count_eq_zero.mpr fun hmem ↦ (Nat.not_even_iff_odd.mpr (hodd b hmem)) hb

/-- Inverse multiplicity formula for `(glaisherTernaryEquiv n).symm`: each `c` with
`c % 6 = 1 ∨ c % 6 = 5` receives multiplicity
`∑ e ∈ Finset.range n, q.1.parts.count (3 ^ e * c) * 3 ^ e`, and all other integers receive `0`. -/
@[simp, grind =]
theorem count_parts_glaisherTernaryEquiv_symm {n : ℕ}
    (q : {p : n.Partition // p ∈ oddAtMostTwice n}) (c : ℕ) :
    ((glaisherTernaryEquiv n).symm q).val.parts.count c =
      if c % 6 = 1 ∨ c % 6 = 5 then
        ∑ e ∈ Finset.range n, q.val.parts.count (3 ^ e * c) * 3 ^ e
      else 0 := by
  split_ifs with hc
  · exact count_glaisherInverseMultiset_of_modSix (fun _ hx ↦ q.val.parts_pos hx)
      (fun _ hx ↦ le_of_mem_parts hx) hc
  · have hmod := mem_modSixOneOrFive.mp ((glaisherTernaryEquiv n).symm q).property
    exact Multiset.count_eq_zero.mpr fun hmem ↦ hc (hmod c hmem)

/-- Inverse multiplicity formula on parts congruent to `1` or `5` modulo `6`. -/
theorem count_parts_glaisherTernaryEquiv_symm_of_modSix {n : ℕ}
    (q : {p : n.Partition // p ∈ oddAtMostTwice n}) {c : ℕ} (hc : c % 6 = 1 ∨ c % 6 = 5) :
    ((glaisherTernaryEquiv n).symm q).val.parts.count c =
      ∑ e ∈ Finset.range n, q.val.parts.count (3 ^ e * c) * 3 ^ e := by simp [hc]

/-- Inverse multiplicity formula outside `{1, 5} mod 6`. -/
theorem count_parts_glaisherTernaryEquiv_symm_of_not_modSix {n : ℕ}
    (q : {p : n.Partition // p ∈ oddAtMostTwice n}) {c : ℕ} (hc : ¬ (c % 6 = 1 ∨ c % 6 = 5)) :
    ((glaisherTernaryEquiv n).symm q).val.parts.count c = 0 := by simp [hc]

/-- Truncated range formula for `(glaisherTernaryEquiv n).symm`: whenever `n < 3 ^ K` and
`c % 6 = 1 ∨ c % 6 = 5`, summing over `Finset.range K` captures all nonzero base-`3` digits. -/
theorem count_parts_glaisherTernaryEquiv_symm_eq_sum_range {n K : ℕ} (hK : n < 3 ^ K)
    (q : {p : n.Partition // p ∈ oddAtMostTwice n}) {c : ℕ} (hc : c % 6 = 1 ∨ c % 6 = 5) :
    ((glaisherTernaryEquiv n).symm q).val.parts.count c =
      ∑ e ∈ Finset.range K, q.val.parts.count (3 ^ e * c) * 3 ^ e := by
  rw [count_parts_glaisherTernaryEquiv_symm_of_modSix q hc]
  obtain ⟨hc0, _⟩ := pos_and_not_dvd_three_of_modSix hc
  have hzero : ∀ {M e : ℕ}, n < 3 ^ M → M ≤ e → q.val.parts.count (3 ^ e * c) * 3 ^ e = 0 :=
    fun hM he ↦ by
      rw [Multiset.count_eq_zero.mpr (fun hmem ↦
        not_lt_of_ge (le_of_mem_parts hmem) (lt_three_pow_mul_of_le hM he hc0)), zero_mul]
  rcases le_total K n with hKn | hnK
  · exact (Finset.sum_subset (Finset.range_mono hKn) fun _ _ heK ↦
      hzero hK (Nat.not_lt.mp (Finset.mem_range.not.mp heK))).symm
  · exact Finset.sum_subset (Finset.range_mono hnK) fun _ _ hen ↦
      hzero (Nat.lt_pow_self (by decide)) (Nat.not_lt.mp (Finset.mem_range.not.mp hen))

/-- Fixed-point characterization: `glaisherTernaryEquiv n` fixes `p ∈ modSixOneOrFive n` if and
only if every part of `p.1` already occurs with multiplicity at most `2`. -/
theorem glaisherTernaryEquiv_eq_self_iff {n : ℕ}
    (p : {p : n.Partition // p ∈ modSixOneOrFive n}) :
    (glaisherTernaryEquiv n p).val = p.val ↔ ∀ c ∈ p.val.parts, p.val.parts.count c ≤ 2 := by
  constructor
  · intro heq
    have hq := (isOddAtMostTwice_iff.mp (mem_oddAtMostTwice.mp
        (glaisherTernaryEquiv n p).property)).2
    rwa [heq] at hq
  · intro hle2
    have hp := mem_modSixOneOrFive.mp p.property
    have hodd : ∀ c ∈ p.val.parts, Odd c :=
      fun c hc ↦ (mod_six_eq_one_or_five_iff_odd_and_not_dvd_three.mp (hp c hc)).1
    have hp_mem : p.val ∈ oddAtMostTwice n :=
      mem_oddAtMostTwice.mpr (isOddAtMostTwice_iff.mpr ⟨hodd, hle2⟩)
    suffices p = (glaisherTernaryEquiv n).symm ⟨p.val, hp_mem⟩ by
      have h := congr_arg (glaisherTernaryEquiv n) this
      rw [Equiv.apply_symm_apply] at h
      exact congr_arg Subtype.val h
    apply Subtype.ext; apply _root_.Nat.Partition.ext; ext c
    by_cases hc : c % 6 = 1 ∨ c % 6 = 5
    · rw [count_parts_glaisherTernaryEquiv_symm_of_modSix ⟨p.val, hp_mem⟩ hc]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro e _ he0
          have hdiv3 : 3 ∣ 3 ^ e * c :=
            dvd_mul_of_dvd_left (dvd_pow_self 3 he0) c
          have hnot : 3 ^ e * c ∉ p.val.parts := fun hmem ↦
            (mod_six_eq_one_or_five_iff_odd_and_not_dvd_three.mp (hp _ hmem)).2 hdiv3
          rw [Multiset.count_eq_zero.mpr hnot, zero_mul]
        · exact fun h0 ↦ absurd (Finset.mem_range.mpr hn) h0
    · rw [count_parts_glaisherTernaryEquiv_symm_of_not_modSix ⟨p.val, hp_mem⟩ hc]
      exact Multiset.count_eq_zero.mpr fun hmem ↦ hc (hp c hmem)

/-! ### Section 4: Schur's Modulo-6 Partition Theorem -/

/-- **Glaisher's ternary partition identity**: for every `n : ℕ`, the number of partitions of `n`
into parts congruent to `1` or `5` modulo `6` equals the number of partitions of `n` into odd parts
occurring at most twice. -/
theorem card_modSixOneOrFive_eq_card_oddAtMostTwice (n : ℕ) :
    (modSixOneOrFive n).card = (oddAtMostTwice n).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (glaisherTernaryEquiv n)

/-- **Schur's 1926 Partition Theorem (modulo-`6` formulation)**: for every `n : ℕ`, the number of
partitions of `n` into parts congruent to `1` or `5` modulo `6` equals the number of Schur
partitions of `n` (partitions into distinct parts with pairwise difference at least `3` and no two
consecutive multiples of `3`). -/
theorem card_modSixOneOrFive_eq_card_schurPartitions (n : ℕ) :
    (modSixOneOrFive n).card = (schurPartitions n).card :=
  (card_modSixOneOrFive_eq_card_oddAtMostTwice n).trans
    (card_oddAtMostTwice_eq_card_schurPartitions n)

/-! ### Section 5: Non-Vacuity Witnesses & Concrete Benchmark Evaluations (`n = 9, 11, 12`) -/

/-- Every all-ones partition `TauCeti.Nat.Partition.ones n` (`1^n`) satisfies
`IsModSixOneOrFive`. -/
theorem isModSixOneOrFive_ones (n : ℕ) :
    IsModSixOneOrFive (TauCeti.Nat.Partition.ones n) := by
  rw [isModSixOneOrFive_iff, TauCeti.Nat.Partition.ones_parts]
  intro c hc
  rw [(Multiset.mem_replicate.mp hc).2]
  decide

/-- Every all-ones partition `TauCeti.Nat.Partition.ones n` belongs to `modSixOneOrFive n`. -/
theorem mem_modSixOneOrFive_ones (n : ℕ) :
    TauCeti.Nat.Partition.ones n ∈ modSixOneOrFive n :=
  mem_modSixOneOrFive.mpr (isModSixOneOrFive_ones n)

/-- Iterated base-`3` carry family: for every `k : ℕ`, `glaisherTernaryEquiv (3 ^ k)` collapses the
`3 ^ k`-part partition `1^{3^k}` into the single-part partition `indiscrete (3 ^ k) = [3 ^ k]`. -/
theorem glaisherTernaryEquiv_ones_three_pow (k : ℕ) :
    (glaisherTernaryEquiv (3 ^ k)
      ⟨TauCeti.Nat.Partition.ones (3 ^ k), mem_modSixOneOrFive_ones (3 ^ k)⟩).val =
      indiscrete (3 ^ k) := by
  have hk0 : 3 ^ k ≠ 0 := pow_ne_zero k (by decide)
  suffices hsymm :
      (glaisherTernaryEquiv (3 ^ k)).symm
        ⟨indiscrete (3 ^ k), by
          rw [mem_oddAtMostTwice, isOddAtMostTwice_iff, indiscrete_parts hk0]
          refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
          · rw [Multiset.mem_singleton.mp ha]; exact Odd.pow (by decide)
          · rw [Multiset.mem_singleton.mp ha, Multiset.count_singleton_self]; decide⟩ =
      ⟨TauCeti.Nat.Partition.ones (3 ^ k), mem_modSixOneOrFive_ones (3 ^ k)⟩ by
    have h := congr_arg (glaisherTernaryEquiv (3 ^ k)) hsymm
    rw [Equiv.apply_symm_apply] at h
    exact congr_arg Subtype.val h.symm
  apply Subtype.ext; apply _root_.Nat.Partition.ext; ext c
  rw [count_parts_glaisherTernaryEquiv_symm, TauCeti.Nat.Partition.ones_parts,
    Multiset.count_replicate]
  split_ifs with hc hc1 hc1
  · subst hc1
    rw [Finset.sum_eq_single k]
    · rw [mul_one, indiscrete_parts hk0, Multiset.count_singleton_self, one_mul]
    · intro e _ hek
      rw [mul_one, indiscrete_parts hk0, Multiset.count_singleton]
      split_ifs with heq
      · exact absurd (Nat.pow_right_injective (by decide) heq) hek
      · simp
    · exact fun hnot ↦ absurd (Finset.mem_range.mpr (Nat.lt_pow_self (by decide))) hnot
  · refine Finset.sum_eq_zero fun e _ ↦ ?_
    obtain ⟨hc0, hc3⟩ := pos_and_not_dvd_three_of_modSix hc
    rw [indiscrete_parts hk0, Multiset.count_singleton]
    split_ifs with heq
    · exfalso
      have hcpl := congr_arg threeCompl heq.symm
      rw [threeCompl_three_pow_mul hc0 hc3 e,
        show 3 ^ k = 3 ^ k * 1 from (mul_one _).symm,
        threeCompl_three_pow_mul (by decide) (by decide) k] at hcpl
      exact hc1 hcpl
    · simp
  · subst hc1; exfalso; exact hc (by decide)
  · rfl

/-- Explicit base-`3` carry benchmark at `n = 9`: nine `1`s (`1^9`) map under
`glaisherTernaryEquiv 9` to `[9]` (`indiscrete 9`). -/
theorem glaisherTernaryEquiv_ones_nine :
    (glaisherTernaryEquiv 9
      ⟨TauCeti.Nat.Partition.ones 9, mem_modSixOneOrFive_ones 9⟩).val =
      indiscrete 9 :=
  glaisherTernaryEquiv_ones_three_pow 2

/-- The partition `[5, 1, 1, 1, 1]` of `9` in `modSixOneOrFive 9`, mixing both residue classes
`5 ≡ 5 (mod 6)` and `1 ≡ 1 (mod 6)` with repeated multiplicity `4 = 1 * 3 + 1`. -/
@[expose] def fiveFourOnes : (9 : ℕ).Partition := ofSums 9 (↑([5, 1, 1, 1, 1] : List ℕ)) rfl

/-- Definitional expansion of `PaperLib.Nat.Partition.fiveFourOnes`. -/
theorem fiveFourOnes_def : fiveFourOnes = ofSums 9 (↑([5, 1, 1, 1, 1] : List ℕ)) rfl := rfl

/-- The parts multiset of `fiveFourOnes` is `[5, 1, 1, 1, 1]`. -/
@[simp]
theorem fiveFourOnes_parts :
    fiveFourOnes.parts = (↑([5, 1, 1, 1, 1] : List ℕ) : Multiset ℕ) := by decide

/-- `fiveFourOnes` belongs to `modSixOneOrFive 9`. -/
theorem mem_modSixOneOrFive_fiveFourOnes : fiveFourOnes ∈ modSixOneOrFive 9 := by
  rw [mem_modSixOneOrFive, isModSixOneOrFive_iff, fiveFourOnes_parts]; decide

/-- The partition `[5, 3, 1]` of `9` in `oddAtMostTwice 9`. -/
@[expose] def fiveThreeOne : (9 : ℕ).Partition := ofSums 9 (↑([5, 3, 1] : List ℕ)) rfl

/-- Definitional expansion of `PaperLib.Nat.Partition.fiveThreeOne`. -/
theorem fiveThreeOne_def : fiveThreeOne = ofSums 9 (↑([5, 3, 1] : List ℕ)) rfl := rfl

/-- The parts multiset of `fiveThreeOne` is `[5, 3, 1]`. -/
@[simp]
theorem fiveThreeOne_parts :
    fiveThreeOne.parts = (↑([5, 3, 1] : List ℕ) : Multiset ℕ) := by decide

/-- `fiveThreeOne` belongs to `oddAtMostTwice 9`. -/
theorem mem_oddAtMostTwice_fiveThreeOne : fiveThreeOne ∈ oddAtMostTwice 9 := by
  rw [mem_oddAtMostTwice, isOddAtMostTwice_iff, fiveThreeOne_parts]; decide

private theorem glaisherTernaryEquiv_eq_of_symm_counts {n K : ℕ} (hK : n < 3 ^ K)
    (p : {p : n.Partition // p ∈ modSixOneOrFive n})
    (q : {q : n.Partition // q ∈ oddAtMostTwice n})
    (hcnt : ∀ c : ℕ, (c % 6 = 1 ∨ c % 6 = 5) → c ≤ n →
      ∑ e ∈ Finset.range K, q.val.parts.count (3 ^ e * c) * 3 ^ e = p.val.parts.count c) :
    (glaisherTernaryEquiv n p).val = q.val := by
  suffices hsymm : (glaisherTernaryEquiv n).symm q = p by
    have h := congr_arg (glaisherTernaryEquiv n) hsymm
    rw [Equiv.apply_symm_apply] at h
    exact (congr_arg Subtype.val h).symm
  apply Subtype.ext; apply _root_.Nat.Partition.ext; ext c
  by_cases hc : c % 6 = 1 ∨ c % 6 = 5
  · by_cases hcn : c ≤ n
    · rw [count_parts_glaisherTernaryEquiv_symm_eq_sum_range hK q hc, hcnt c hc hcn]
    · rw [Multiset.count_eq_zero.mpr fun hmem ↦ hcn (le_of_mem_parts hmem),
        Multiset.count_eq_zero.mpr fun hmem ↦ hcn (le_of_mem_parts hmem)]
  · rw [count_parts_glaisherTernaryEquiv_symm_of_not_modSix q hc,
      Multiset.count_eq_zero.mpr fun hmem ↦ hc (mem_modSixOneOrFive.mp p.property c hmem)]

/-- Mixed-residue base-`3` carry benchmark at `n = 9`: `glaisherTernaryEquiv 9` maps
`[5, 1, 1, 1, 1]` to `[5, 3, 1]`. -/
theorem glaisherTernaryEquiv_fiveFourOnes :
    (glaisherTernaryEquiv 9 ⟨fiveFourOnes, mem_modSixOneOrFive_fiveFourOnes⟩).val =
      fiveThreeOne := by
  refine glaisherTernaryEquiv_eq_of_symm_counts (K := 3) (by decide)
    ⟨fiveFourOnes, mem_modSixOneOrFive_fiveFourOnes⟩
    ⟨fiveThreeOne, mem_oddAtMostTwice_fiveThreeOne⟩ fun c hc hc9 ↦ ?_
  have hc_cases : c = 1 ∨ c = 5 ∨ c = 7 := by omega
  rcases hc_cases with rfl | rfl | rfl <;>
    · rw [fiveThreeOne_parts, fiveFourOnes_parts]; decide

/-- Multi-digit base-`3` carry benchmark at `n = 12`: twelve `1`s (`12 = 1 * 3^2 + 1 * 3^1`) map
under `glaisherTernaryEquiv 12` to `nineThree = [9, 3]`. -/
theorem glaisherTernaryEquiv_ones_twelve :
    (glaisherTernaryEquiv 12
      ⟨TauCeti.Nat.Partition.ones 12, mem_modSixOneOrFive_ones 12⟩).val =
      nineThree := by
  have h93_mem : nineThree ∈ oddAtMostTwice 12 := by
    rw [mem_oddAtMostTwice, isOddAtMostTwice_iff, nineThree_parts]; decide
  refine glaisherTernaryEquiv_eq_of_symm_counts (K := 3) (by decide)
    ⟨TauCeti.Nat.Partition.ones 12, mem_modSixOneOrFive_ones 12⟩ ⟨nineThree, h93_mem⟩
    fun c hc hc12 ↦ ?_
  have hc_cases : c = 1 ∨ c = 5 ∨ c = 7 ∨ c = 11 := by omega
  rcases hc_cases with rfl | rfl | rfl | rfl <;>
    · rw [nineThree_parts, TauCeti.Nat.Partition.ones_parts]; decide

/-- Exact evaluation `|\mathcal{P}_{\pm 1 \bmod 6}(9)| = 3`
(`{[7, 1, 1], [5, 1, 1, 1, 1], [1^9]}`). -/
theorem card_modSixOneOrFive_nine : (modSixOneOrFive 9).card = 3 := by
  rw [card_modSixOneOrFive_eq_card_oddAtMostTwice, card_oddAtMostTwice_nine]

/-- Exact evaluation `|\mathcal{P}_{\pm 1 \bmod 6}(11)| = 5`. -/
theorem card_modSixOneOrFive_eleven : (modSixOneOrFive 11).card = 5 := by
  rw [card_modSixOneOrFive_eq_card_oddAtMostTwice, card_oddAtMostTwice_eleven]

private def cCard (m n : ℕ) : ℕ := (oddAtMostTwiceOfCard m n).card

private theorem cCard_rec {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    cCard m n =
      (if 2 * m ≤ n then cCard m (n - 2 * m) else 0) +
        (if 2 * m - 1 ≤ n then cCard (m - 1) (n + 1 - 2 * m) else 0) +
        (if 2 ≤ m ∧ 2 * m - 2 ≤ n then cCard (m - 2) (n + 2 - 2 * m) else 0) :=
  card_oddAtMostTwiceOfCard_rec hm n

private theorem cCard_zero_zero : cCard 0 0 = 1 := card_oddAtMostTwiceOfCard_zero_zero

private theorem cCard_zero_left {n : ℕ} (hn : 0 < n) : cCard 0 n = 0 :=
  card_oddAtMostTwiceOfCard_zero_left hn

private theorem cCard_eq_zero_of_lt {m n : ℕ} (h : n < m) : cCard m n = 0 := by
  dsimp [cCard]; rw [oddAtMostTwiceOfCard_eq_empty_of_lt h, Finset.card_empty]

private theorem cCard_one_odd (k : ℕ) : cCard 1 (2 * k + 1) = 1 := by
  induction k with
  | zero => rw [cCard_rec (by decide) 1]; simp [cCard_zero_zero]
  | succ k ih =>
    rw [cCard_rec (by decide) (2 * (k + 1) + 1)]
    have h0 := cCard_zero_left (by omega : 0 < 2 * k + 2)
    split_ifs <;>
      first
      | omega
      | (rw [show 2 * (k + 1) + 1 - 2 * 1 = 2 * k + 1 by omega, show 1 - 1 = 0 from rfl,
          show 2 * (k + 1) + 1 + 1 - 2 * 1 = 2 * k + 2 by omega, ih, h0])

private theorem card_oddAtMostTwiceOfCard_four_twelve :
    (oddAtMostTwiceOfCard 4 12).card = 3 := by
  change cCard 4 12 = 3
  have h44 : cCard 4 4 = 0 := by rw [cCard_rec (by decide) 4]; simp
  have h35 : cCard 3 5 = 1 := by
    rw [cCard_rec (by decide) 5]
    simpa [cCard_eq_zero_of_lt (by decide : 0 < 2)] using cCard_one_odd 0
  have h22 : cCard 2 2 = 1 := by rw [cCard_rec (by decide) 2]; simp [cCard_zero_zero]
  have h26 : cCard 2 6 = 2 := by
    rw [cCard_rec (by decide) 6]
    simp [h22, cCard_one_odd 1, cCard_zero_left (by decide : 0 < 4)]
  rw [cCard_rec (by decide) 12]
  simp [h44, h35, h26]

/-- Exact evaluation `|\mathcal{C}(12)| = 6`
(`{[11, 1], [9, 3], [7, 5], [7, 3, 1, 1], [5, 5, 1, 1], [5, 3, 3, 1]}`). -/
theorem card_oddAtMostTwice_twelve : (oddAtMostTwice 12).card = 6 := by
  rw [card_oddAtMostTwice_eq_sum_oddAtMostTwiceOfCard]
  have heach : ∀ m ∈ Finset.range (12 + 1),
      (oddAtMostTwiceOfCard m 12).card = if m = 2 ∨ m = 4 then 3 else 0 := by
    intro m hm
    rw [Finset.mem_range] at hm
    have hcases : m = 0 ∨ m % 2 = 1 ∨ m = 2 ∨ m = 4 ∨ m = 6 ∨ 8 ≤ m := by omega
    rcases hcases with rfl | hodd | rfl | rfl | rfl | hbig
    · simpa using card_oddAtMostTwiceOfCard_zero_left (by omega)
    · have hne2 : m ≠ 2 := by omega
      have hne4 : m ≠ 4 := by omega
      simp [hne2, hne4, oddAtMostTwiceOfCard_eq_empty_of_mod_two_ne (by omega : m % 2 ≠ 12 % 2)]
    · simpa using card_oddAtMostTwiceOfCard_two_twelve
    · simpa using card_oddAtMostTwiceOfCard_four_twelve
    · change cCard 6 12 = _
      rw [cCard_rec (by omega) 12]
      simp [cCard_eq_zero_of_lt (by omega : 0 < 6), cCard_eq_zero_of_lt (by omega : 1 < 5),
        cCard_eq_zero_of_lt (by omega : 2 < 4)]
    · have hne2 : m ≠ 2 := by omega
      have hne4 : m ≠ 4 := by omega
      have h1 : ¬ 2 * m ≤ 12 := by omega
      have h2 : ¬ 2 * m - 1 ≤ 12 := by omega
      have h3 : ¬ 2 * m ≤ 14 := by omega
      change cCard m 12 = _
      rw [cCard_rec (by omega) 12]
      simp [hne2, hne4, h1, h2, h3]
  rw [Finset.sum_congr rfl heach]
  decide

/-- Exact evaluation `|\mathcal{S}(12)| = 6`
(`{[12], [11, 1], [10, 2], [9, 3], [8, 4], [7, 4, 1]}`). -/
theorem card_schurPartitions_twelve : (schurPartitions 12).card = 6 := by
  rw [← card_oddAtMostTwice_eq_card_schurPartitions, card_oddAtMostTwice_twelve]

/-- Exact evaluation `|\mathcal{P}_{\pm 1 \bmod 6}(12)| = 6`
(`{[11, 1], [7, 5], [7, 1^5], [5, 5, 1, 1], [5, 1^7], [1^{12}]}`). -/
theorem card_modSixOneOrFive_twelve : (modSixOneOrFive 12).card = 6 := by
  rw [card_modSixOneOrFive_eq_card_oddAtMostTwice, card_oddAtMostTwice_twelve]

end PaperLib.Nat.Partition
