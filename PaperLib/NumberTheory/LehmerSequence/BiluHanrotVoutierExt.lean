module

public import PaperLib.Meta.Megatheorem
public import PaperLib.NumberTheory.LehmerSequence.RegularLucas

import Mathlib.RingTheory.Int.Basic
import PaperLib.NumberTheory.LehmerSequence.BiluHanrotVoutier

/-!
# Bilu–Hanrot–Voutier Primitive Divisor Theorem and Defective Lucas Classification

This module establishes under standard Lean axioms the complete elementary classifications of
$n$-defective $\Delta$-regular Lucas sequences at $n \in \{1, 2, 3, 4, 6\}$, verifies all $23$
sporadic defective triples at $n \in \{5, 7, 8, 10, 12, 13, 18, 30\}$ together with
hypothesis-sharpness counterexamples for $\Delta \ne 0$ and non-degeneracy, and derives the
Bilu–Hanrot–Voutier / Abouzaid defective Lucas classification
(`LucasSequence.biluHanrotVoutier_defective`) along with its primitive-divisor existence and full
parameter-table corollaries from the unified Lehmer-pair megatheorem
`LehmerSequence.biluHanrotVoutier_ge_five`.

## Main declarations

* `LucasSequence.IsSporadicDefective`, `LucasSequence.IsDefectiveTableParam`: the $23$ sporadic
  defective Lucas triples ($n \in \{5, 7, 8, 10, 12, 13, 18, 30\}$, $P > 0$) and the complete
  $n \ge 2$ defective Lucas parameter table.
* `LucasSequence.isDefective_one`, `LucasSequence.IsDeltaRegular.isDefective_two_iff`,
  `LucasSequence.IsDeltaRegular.isDefective_three_iff`,
  `LucasSequence.IsDeltaRegular.isDefective_four_iff`,
  `LucasSequence.IsDeltaRegular.isDefective_six_iff`,
  `LucasSequence.isDeltaRegular_and_isDefective_of_isSporadicDefective`,
  `LucasSequence.isRegular_two_one`, `LucasSequence.isDefective_two_one_two_pow`,
  `LucasSequence.isDefective_one_one_six_mul_add_one`: theorems proved under standard Lean axioms
  covering $n \in \{1, 2, 3, 4, 6\}$, all sporadic triples, and sharpness of $\Delta \ne 0$ and
  non-degeneracy.
* `LucasSequence.biluHanrotVoutier_defective`,
  `LucasSequence.IsDeltaRegular.not_isDefective_of_gt_thirty`,
  `LucasSequence.IsDeltaRegular.exists_isLucasPrimitiveDivisor_of_gt_thirty`,
  `LucasSequence.IsDeltaRegular.isDefective_iff_tableParam`: `@[megatheorem_corollary]`
  consequences of `LehmerSequence.biluHanrotVoutier_ge_five`.

## References

* Joaquim Cera Da Conceição, *Multinomial Catalan Numbers and Lucas Analogues*, arXiv:2410.04857
  (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LucasSequence

section DefectiveParameterTable

/-- The $23$ sporadic defective Lucas triples $(n, P, Q)$ with $P > 0$ and
$n \in \{5, 7, 8, 10, 12, 13, 18, 30\}$ from Bilu–Hanrot–Voutier (2001), Abouzaid (2006), and
Ballot (2018), Table 1. -/
def IsSporadicDefective (n : ℕ) (P Q : ℤ) : Prop :=
  (n = 5 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 3) ∨ (P = 1 ∧ Q = 4) ∨
    (P = 2 ∧ Q = 11) ∨ (P = 12 ∧ Q = 55) ∨ (P = 12 ∧ Q = 377))) ∨
  (n = 7 ∧ ((P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 5))) ∨
  (n = 8 ∧ ((P = 1 ∧ Q = 2) ∨ (P = 2 ∧ Q = 7))) ∨
  (n = 10 ∧ ((P = 2 ∧ Q = 3) ∨ (P = 5 ∧ Q = 7) ∨ (P = 5 ∧ Q = 18))) ∨
  (n = 12 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 3) ∨ (P = 1 ∧ Q = 4) ∨
    (P = 1 ∧ Q = 5) ∨ (P = 2 ∧ Q = 15))) ∨
  (n = 13 ∧ P = 1 ∧ Q = 2) ∨
  (n = 18 ∧ P = 1 ∧ Q = 2) ∨
  (n = 30 ∧ P = 1 ∧ Q = 2)

lemma isSporadicDefective_def (n : ℕ) (P Q : ℤ) :
    IsSporadicDefective n P Q =
      ((n = 5 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 3) ∨ (P = 1 ∧ Q = 4) ∨
        (P = 2 ∧ Q = 11) ∨ (P = 12 ∧ Q = 55) ∨ (P = 12 ∧ Q = 377))) ∨
      (n = 7 ∧ ((P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 5))) ∨
      (n = 8 ∧ ((P = 1 ∧ Q = 2) ∨ (P = 2 ∧ Q = 7))) ∨
      (n = 10 ∧ ((P = 2 ∧ Q = 3) ∨ (P = 5 ∧ Q = 7) ∨ (P = 5 ∧ Q = 18))) ∨
      (n = 12 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 3) ∨ (P = 1 ∧ Q = 4) ∨
        (P = 1 ∧ Q = 5) ∨ (P = 2 ∧ Q = 15))) ∨
      (n = 13 ∧ P = 1 ∧ Q = 2) ∨
      (n = 18 ∧ P = 1 ∧ Q = 2) ∨
      (n = 30 ∧ P = 1 ∧ Q = 2)) := rfl

@[grind =]
theorem isSporadicDefective_iff {n : ℕ} {P Q : ℤ} :
    IsSporadicDefective n P Q ↔
      (n = 5 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 3) ∨ (P = 1 ∧ Q = 4) ∨
        (P = 2 ∧ Q = 11) ∨ (P = 12 ∧ Q = 55) ∨ (P = 12 ∧ Q = 377))) ∨
      (n = 7 ∧ ((P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 5))) ∨
      (n = 8 ∧ ((P = 1 ∧ Q = 2) ∨ (P = 2 ∧ Q = 7))) ∨
      (n = 10 ∧ ((P = 2 ∧ Q = 3) ∨ (P = 5 ∧ Q = 7) ∨ (P = 5 ∧ Q = 18))) ∨
      (n = 12 ∧ ((P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 3) ∨ (P = 1 ∧ Q = 4) ∨
        (P = 1 ∧ Q = 5) ∨ (P = 2 ∧ Q = 15))) ∨
      (n = 13 ∧ P = 1 ∧ Q = 2) ∨
      (n = 18 ∧ P = 1 ∧ Q = 2) ∨
      (n = 30 ∧ P = 1 ∧ Q = 2) :=
  Iff.rfl

@[simp, grind =]
theorem isSporadicDefective_five {P Q : ℤ} :
    IsSporadicDefective 5 P Q ↔
      (P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 3) ∨ (P = 1 ∧ Q = 4) ∨
        (P = 2 ∧ Q = 11) ∨ (P = 12 ∧ Q = 55) ∨ (P = 12 ∧ Q = 377) := by
  simp [isSporadicDefective_iff]

@[simp, grind =]
theorem isSporadicDefective_seven {P Q : ℤ} :
    IsSporadicDefective 7 P Q ↔ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 5) := by
  simp [isSporadicDefective_iff]

@[simp, grind =]
theorem isSporadicDefective_eight {P Q : ℤ} :
    IsSporadicDefective 8 P Q ↔ (P = 1 ∧ Q = 2) ∨ (P = 2 ∧ Q = 7) := by
  simp [isSporadicDefective_iff]

@[simp, grind =]
theorem isSporadicDefective_ten {P Q : ℤ} :
    IsSporadicDefective 10 P Q ↔
      (P = 2 ∧ Q = 3) ∨ (P = 5 ∧ Q = 7) ∨ (P = 5 ∧ Q = 18) := by
  simp [isSporadicDefective_iff]

@[simp, grind =]
theorem isSporadicDefective_twelve {P Q : ℤ} :
    IsSporadicDefective 12 P Q ↔
      (P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 1 ∧ Q = 3) ∨ (P = 1 ∧ Q = 4) ∨
        (P = 1 ∧ Q = 5) ∨ (P = 2 ∧ Q = 15) := by
  simp [isSporadicDefective_iff]

@[simp, grind =]
theorem isSporadicDefective_thirteen {P Q : ℤ} :
    IsSporadicDefective 13 P Q ↔ P = 1 ∧ Q = 2 := by
  simp [isSporadicDefective_iff]

@[simp, grind =]
theorem isSporadicDefective_eighteen {P Q : ℤ} :
    IsSporadicDefective 18 P Q ↔ P = 1 ∧ Q = 2 := by
  simp [isSporadicDefective_iff]

@[simp, grind =]
theorem isSporadicDefective_thirty {P Q : ℤ} :
    IsSporadicDefective 30 P Q ↔ P = 1 ∧ Q = 2 := by
  simp [isSporadicDefective_iff]

/-- Complete defective Lucas parameter table predicate for $n \ge 2$ and $P > 0$ (Bilu, Hanrot,
and Voutier, *J. Reine Angew. Math.* **539** (2001), 75–122; Abouzaid, *J. Théor. Nombres
Bordeaux* **18** (2006), 299–313; Ballot, *J. Integer Sequences* **21** (2018), Article 18.6.5,
Table 1). -/
def IsDefectiveTableParam (n : ℕ) (P Q : ℤ) : Prop :=
  (n = 2 ∧ ((P = 1 ∧ Q ≠ 1) ∨
    ∃ i : ℕ, 1 ≤ i ∧ P = (2 : ℤ) ^ i ∧ ¬ (2 : ℤ) ∣ Q ∧ ¬ (Q = 1 ∧ i = 1))) ∨
  (n = 3 ∧ ((Q = P ^ 2 + 1 ∨ Q = P ^ 2 - 1) ∨
    (¬ (3 : ℤ) ∣ P ∧ ∃ i : ℕ, Q = P ^ 2 + (3 : ℤ) ^ i ∨ Q = P ^ 2 - (3 : ℤ) ^ i))) ∨
  (n = 4 ∧ ((1 < P ∧ ¬ (2 : ℤ) ∣ P ∧ (2 * Q = P ^ 2 + 1 ∨ 2 * Q = P ^ 2 - 1)) ∨
    ∃ i : ℕ, 1 ≤ i ∧ P = 2 * (i : ℤ) ∧
      (Q = 2 * (i : ℤ) ^ 2 + 1 ∨ Q = 2 * (i : ℤ) ^ 2 - 1))) ∨
  (n = 6 ∧ ((4 ≤ P ∧ ¬ (3 : ℤ) ∣ P ∧ 3 * Q = P ^ 2 - 1) ∨
    ((3 : ℤ) ∣ P ∧ (3 * Q = P ^ 2 + 3 ∨ 3 * Q = P ^ 2 - 3)) ∨
    ((P % 6 = 1 ∨ P % 6 = 5) ∧
      ∃ i : ℕ, 1 ≤ i ∧ 3 * Q = P ^ 2 - (-2 : ℤ) ^ i ∧ ¬ (P = 1 ∧ i = 1)) ∨
    (P % 6 = 3 ∧
      ∃ i : ℕ, 1 ≤ i ∧
        (3 * Q = P ^ 2 + 3 * (2 : ℤ) ^ i ∨ 3 * Q = P ^ 2 - 3 * (2 : ℤ) ^ i)))) ∨
  (5 ≤ n ∧ n ≠ 6 ∧ IsSporadicDefective n P Q)

lemma isDefectiveTableParam_def (n : ℕ) (P Q : ℤ) :
    IsDefectiveTableParam n P Q =
      ((n = 2 ∧ ((P = 1 ∧ Q ≠ 1) ∨
        ∃ i : ℕ, 1 ≤ i ∧ P = (2 : ℤ) ^ i ∧ ¬ (2 : ℤ) ∣ Q ∧ ¬ (Q = 1 ∧ i = 1))) ∨
      (n = 3 ∧ ((Q = P ^ 2 + 1 ∨ Q = P ^ 2 - 1) ∨
        (¬ (3 : ℤ) ∣ P ∧ ∃ i : ℕ, Q = P ^ 2 + (3 : ℤ) ^ i ∨ Q = P ^ 2 - (3 : ℤ) ^ i))) ∨
      (n = 4 ∧ ((1 < P ∧ ¬ (2 : ℤ) ∣ P ∧ (2 * Q = P ^ 2 + 1 ∨ 2 * Q = P ^ 2 - 1)) ∨
        ∃ i : ℕ, 1 ≤ i ∧ P = 2 * (i : ℤ) ∧
          (Q = 2 * (i : ℤ) ^ 2 + 1 ∨ Q = 2 * (i : ℤ) ^ 2 - 1))) ∨
      (n = 6 ∧ ((4 ≤ P ∧ ¬ (3 : ℤ) ∣ P ∧ 3 * Q = P ^ 2 - 1) ∨
        ((3 : ℤ) ∣ P ∧ (3 * Q = P ^ 2 + 3 ∨ 3 * Q = P ^ 2 - 3)) ∨
        ((P % 6 = 1 ∨ P % 6 = 5) ∧
          ∃ i : ℕ, 1 ≤ i ∧ 3 * Q = P ^ 2 - (-2 : ℤ) ^ i ∧ ¬ (P = 1 ∧ i = 1)) ∨
        (P % 6 = 3 ∧
          ∃ i : ℕ, 1 ≤ i ∧
            (3 * Q = P ^ 2 + 3 * (2 : ℤ) ^ i ∨ 3 * Q = P ^ 2 - 3 * (2 : ℤ) ^ i)))) ∨
      (5 ≤ n ∧ n ≠ 6 ∧ IsSporadicDefective n P Q)) := rfl

@[grind =]
theorem isDefectiveTableParam_iff {n : ℕ} {P Q : ℤ} :
    IsDefectiveTableParam n P Q ↔
      (n = 2 ∧ ((P = 1 ∧ Q ≠ 1) ∨
        ∃ i : ℕ, 1 ≤ i ∧ P = (2 : ℤ) ^ i ∧ ¬ (2 : ℤ) ∣ Q ∧ ¬ (Q = 1 ∧ i = 1))) ∨
      (n = 3 ∧ ((Q = P ^ 2 + 1 ∨ Q = P ^ 2 - 1) ∨
        (¬ (3 : ℤ) ∣ P ∧ ∃ i : ℕ, Q = P ^ 2 + (3 : ℤ) ^ i ∨ Q = P ^ 2 - (3 : ℤ) ^ i))) ∨
      (n = 4 ∧ ((1 < P ∧ ¬ (2 : ℤ) ∣ P ∧ (2 * Q = P ^ 2 + 1 ∨ 2 * Q = P ^ 2 - 1)) ∨
        ∃ i : ℕ, 1 ≤ i ∧ P = 2 * (i : ℤ) ∧
          (Q = 2 * (i : ℤ) ^ 2 + 1 ∨ Q = 2 * (i : ℤ) ^ 2 - 1))) ∨
      (n = 6 ∧ ((4 ≤ P ∧ ¬ (3 : ℤ) ∣ P ∧ 3 * Q = P ^ 2 - 1) ∨
        ((3 : ℤ) ∣ P ∧ (3 * Q = P ^ 2 + 3 ∨ 3 * Q = P ^ 2 - 3)) ∨
        ((P % 6 = 1 ∨ P % 6 = 5) ∧
          ∃ i : ℕ, 1 ≤ i ∧ 3 * Q = P ^ 2 - (-2 : ℤ) ^ i ∧ ¬ (P = 1 ∧ i = 1)) ∨
        (P % 6 = 3 ∧
          ∃ i : ℕ, 1 ≤ i ∧
            (3 * Q = P ^ 2 + 3 * (2 : ℤ) ^ i ∨ 3 * Q = P ^ 2 - 3 * (2 : ℤ) ^ i)))) ∨
      (5 ≤ n ∧ n ≠ 6 ∧ IsSporadicDefective n P Q) :=
  Iff.rfl

@[simp, grind =]
theorem isDefectiveTableParam_two {P Q : ℤ} :
    IsDefectiveTableParam 2 P Q ↔
      (P = 1 ∧ Q ≠ 1) ∨
        ∃ i : ℕ, 1 ≤ i ∧ P = (2 : ℤ) ^ i ∧ ¬ (2 : ℤ) ∣ Q ∧ ¬ (Q = 1 ∧ i = 1) := by
  simp [isDefectiveTableParam_iff]

@[simp, grind =]
theorem isDefectiveTableParam_three {P Q : ℤ} :
    IsDefectiveTableParam 3 P Q ↔
      (Q = P ^ 2 + 1 ∨ Q = P ^ 2 - 1) ∨
        (¬ (3 : ℤ) ∣ P ∧ ∃ i : ℕ, Q = P ^ 2 + (3 : ℤ) ^ i ∨ Q = P ^ 2 - (3 : ℤ) ^ i) := by
  simp [isDefectiveTableParam_iff]

@[simp, grind =]
theorem isDefectiveTableParam_four {P Q : ℤ} :
    IsDefectiveTableParam 4 P Q ↔
      (1 < P ∧ ¬ (2 : ℤ) ∣ P ∧ (2 * Q = P ^ 2 + 1 ∨ 2 * Q = P ^ 2 - 1)) ∨
        ∃ i : ℕ, 1 ≤ i ∧ P = 2 * (i : ℤ) ∧
          (Q = 2 * (i : ℤ) ^ 2 + 1 ∨ Q = 2 * (i : ℤ) ^ 2 - 1) := by
  simp [isDefectiveTableParam_iff]

@[simp, grind =]
theorem isDefectiveTableParam_six {P Q : ℤ} :
    IsDefectiveTableParam 6 P Q ↔
      (4 ≤ P ∧ ¬ (3 : ℤ) ∣ P ∧ 3 * Q = P ^ 2 - 1) ∨
        ((3 : ℤ) ∣ P ∧ (3 * Q = P ^ 2 + 3 ∨ 3 * Q = P ^ 2 - 3)) ∨
        ((P % 6 = 1 ∨ P % 6 = 5) ∧
          ∃ i : ℕ, 1 ≤ i ∧ 3 * Q = P ^ 2 - (-2 : ℤ) ^ i ∧ ¬ (P = 1 ∧ i = 1)) ∨
        (P % 6 = 3 ∧
          ∃ i : ℕ, 1 ≤ i ∧
            (3 * Q = P ^ 2 + 3 * (2 : ℤ) ^ i ∨ 3 * Q = P ^ 2 - 3 * (2 : ℤ) ^ i)) := by
  simp [isDefectiveTableParam_iff]

/-- For $n \ge 5$ with $n \ne 6$, `IsDefectiveTableParam n P Q` reduces to
`IsSporadicDefective n P Q`. -/
theorem isDefectiveTableParam_of_ge_five {n : ℕ} {P Q : ℤ} (hn5 : 5 ≤ n) (hn6 : n ≠ 6) :
    IsDefectiveTableParam n P Q ↔ IsSporadicDefective n P Q := by
  rw [isDefectiveTableParam_iff]
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  have h4 : n ≠ 4 := by omega
  simp [h2, h3, h4, hn5, hn6]

end DefectiveParameterTable

section ElementaryClassificationsAndWitnesses

private lemma eq_prime_pow_of_forall_prime_dvd {q : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p = q) : ∃ i : ℕ, m = q ^ i := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hgt
    · exact ⟨0, rfl⟩
    · have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
      have hq : m.minFac = q := h m.minFac hp hdvd
      rw [hq] at hp hdvd
      obtain ⟨k, rfl⟩ := hdvd
      have hk_pos : 1 ≤ k := by
        rcases Nat.eq_zero_or_pos k with rfl | hk
        · simp at hgt
        · exact hk
      have hk_lt : k < q * k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk_pos
      obtain ⟨i, rfl⟩ := ih k hk_lt hk_pos fun p hp' hpk ↦ h p hp' (dvd_mul_of_dvd_right hpk q)
      exact ⟨i + 1, by rw [pow_succ']⟩

private lemma eq_two_pow_mul_three_pow_of_forall_prime_dvd (m : ℕ) (hm : 1 ≤ m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3) : ∃ i j : ℕ, m = 2 ^ i * 3 ^ j := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases eq_or_lt_of_le hm with rfl | hgt
    · exact ⟨0, 0, rfl⟩
    · have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
      have hdvd : m.minFac ∣ m := Nat.minFac_dvd m
      rcases h m.minFac hp hdvd with h2 | h3
      · rw [h2] at hdvd; obtain ⟨k, rfl⟩ := hdvd
        obtain ⟨i, j, rfl⟩ := ih k (by omega) (by omega) fun p hp' hpk ↦
          h p hp' (dvd_mul_of_dvd_right hpk 2)
        exact ⟨i + 1, j, by ring⟩
      · rw [h3] at hdvd; obtain ⟨k, rfl⟩ := hdvd
        obtain ⟨i, j, rfl⟩ := ih k (by omega) (by omega) fun p hp' hpk ↦
          h p hp' (dvd_mul_of_dvd_right hpk 3)
        exact ⟨i, j + 1, by ring⟩

private lemma prime_not_dvd_one_int {ℓ : ℕ} (hℓ : ℓ.Prime) : ¬ (ℓ : ℤ) ∣ 1 := fun h ↦
  hℓ.not_dvd_one (Int.natCast_dvd_natCast.mp h)

private lemma nat_dvd_natAbs_of_int_dvd {p : ℕ} {x : ℤ} (h : (p : ℤ) ∣ x) : p ∣ x.natAbs :=
  Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)

private lemma int_dvd_of_nat_dvd_natAbs {p : ℕ} {x : ℤ} (h : p ∣ x.natAbs) : (p : ℤ) ∣ x :=
  Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h)

private lemma not_dvd_both_of_isCoprime {P Q : ℤ} (hcop : IsCoprime P Q) {p : ℕ} (hp : p.Prime)
    (hP : (p : ℤ) ∣ P) (hQ : (p : ℤ) ∣ Q) : False :=
  prime_not_dvd_one_int hp (hcop.isUnit_of_dvd' hP hQ).dvd

private lemma prime_ne_of_dvd_prime_pow {ℓ q i : ℕ} (hℓ : ℓ.Prime) (hq : q.Prime) (hne : ℓ ≠ q)
    (hd : (ℓ : ℤ) ∣ (q : ℤ) ^ i) : False := by
  have hq' : ℓ ∣ q := hℓ.dvd_of_dvd_pow (n := i) (by
    simpa [Int.natAbs_pow] using nat_dvd_natAbs_of_int_dvd hd)
  exact hne ((Nat.dvd_prime hq).mp hq' |>.resolve_left hℓ.ne_one)

/-- Every integer Lucas parameter pair $(P, Q)$ is $1$-defective since $L_1(P, Q) = 1$. -/
theorem isDefective_one (P Q : ℤ) : IsDefective P Q 1 := by
  rintro ⟨ℓ, hℓ, hdvd, -⟩
  rw [lucasSeqInt_one] at hdvd; exact prime_not_dvd_one_int hℓ hdvd

/-- Complete characterization of $2$-defective $\Delta$-regular Lucas sequences ($P > 0$). -/
theorem IsDeltaRegular.isDefective_two_iff {P Q : ℤ} (hU : IsDeltaRegular P Q)
    (hP : 0 < P) : IsDefective P Q 2 ↔ IsDefectiveTableParam 2 P Q := by
  rw [isDefectiveTableParam_two]
  have hcop := hU.1.2
  have hprim2 : ∀ ℓ : ℕ, IsLucasPrimitiveDivisor P Q 2 ℓ ↔
      ℓ.Prime ∧ (ℓ : ℤ) ∣ P ∧ ℓ ≠ 2 := by
    intro ℓ; rw [isLucasPrimitiveDivisor_iff, lucasSeqInt_two]
    refine ⟨fun ⟨hℓ, hℓP, hdisc, _⟩ ↦ ⟨hℓ, hℓP, ?_⟩, fun ⟨hℓ, hℓP, hne2⟩ ↦ ⟨hℓ, hℓP, ?_, ?_⟩⟩
    · rintro rfl; obtain ⟨c, rfl⟩ := hℓP; exact hdisc ⟨2 * c ^ 2 - 2 * Q, by ring⟩
    · intro hdisc
      have h4Q : (ℓ : ℤ) ∣ (2 : ℤ) ^ 2 * Q := by
        have h := dvd_sub (dvd_pow hℓP two_ne_zero) hdisc; rwa [sub_sub_cancel] at h
      rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h4Q with h4 | hℓQ
      · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_two hne2 h4
      · exact not_dvd_both_of_isCoprime hcop hℓ hℓP hℓQ
    · intro k hk hlt; rw [show k = 1 by omega, lucasSeqInt_one]; exact prime_not_dvd_one_int hℓ
  rw [isDefective_iff]; simp only [hprim2]
  refine ⟨fun hdef ↦ ?_, fun htab ⟨ℓ, hℓ, hℓP, hne2⟩ ↦ ?_⟩
  · obtain ⟨i, hi⟩ := eq_prime_pow_of_forall_prime_dvd P.natAbs (by omega) fun p hp hpP ↦ by
      by_contra hne; exact hdef ⟨p, hp, int_dvd_of_nat_dvd_natAbs hpP, hne⟩
    have hP_eq : P = (2 : ℤ) ^ i := by
      rw [← Int.natAbs_of_nonneg hP.le, hi]; push_cast; rfl
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · refine Or.inl ⟨by simpa using hP_eq, ?_⟩
      rintro rfl; have hL3 := hU.1.1.2.2 3 (by omega)
      rw [hP_eq, pow_zero, lucasSeqInt_three] at hL3; norm_num at hL3
    · refine Or.inr ⟨i, hi_pos, hP_eq, fun h2Q ↦ not_dvd_both_of_isCoprime hcop Nat.prime_two
        (hP_eq ▸ dvd_pow_self 2 (by omega)) h2Q, ?_⟩
      rintro ⟨rfl, rfl⟩; apply hU.2; rw [hP_eq]; norm_num
  · rcases htab with ⟨rfl, _⟩ | ⟨i, _, rfl, _, _⟩
    · exact prime_not_dvd_one_int hℓ hℓP
    · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_two hne2 hℓP

/-- Complete characterization of $3$-defective $\Delta$-regular Lucas sequences. -/
theorem IsDeltaRegular.isDefective_three_iff {P Q : ℤ} (hU : IsDeltaRegular P Q) :
    IsDefective P Q 3 ↔ IsDefectiveTableParam 3 P Q := by
  rw [isDefectiveTableParam_three]
  have hcop := hU.1.2
  have hprim3 : ∀ ℓ : ℕ, IsLucasPrimitiveDivisor P Q 3 ℓ ↔
      ℓ.Prime ∧ (ℓ : ℤ) ∣ (P ^ 2 - Q) ∧ ℓ ≠ 3 := by
    intro ℓ; rw [isLucasPrimitiveDivisor_iff, lucasSeqInt_three]
    refine ⟨fun ⟨hℓ, hd, hdisc, _⟩ ↦ ⟨hℓ, hd, ?_⟩, fun ⟨hℓ, hd, hne3⟩ ↦ ⟨hℓ, hd, ?_, ?_⟩⟩
    · rintro rfl; apply hdisc
      have h := dvd_sub hd (dvd_mul_right 3 Q)
      rwa [show P ^ 2 - Q - 3 * Q = P ^ 2 - 4 * Q by ring] at h
    · intro hdisc
      have h3Q : (ℓ : ℤ) ∣ (3 : ℤ) ^ 1 * Q := by
        have h := dvd_sub hd hdisc
        rwa [show P ^ 2 - Q - (P ^ 2 - 4 * Q) = (3 : ℤ) ^ 1 * Q by ring] at h
      rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h3Q with h3 | hℓQ
      · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_three hne3 h3
      · have hℓP2 : (ℓ : ℤ) ∣ P ^ 2 := by have h := dvd_add hd hℓQ; rwa [sub_add_cancel] at h
        exact not_dvd_both_of_isCoprime hcop hℓ
          ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow hℓP2) hℓQ
    · intro k hk hlt; interval_cases k
      · rw [lucasSeqInt_one]; exact prime_not_dvd_one_int hℓ
      · rw [lucasSeqInt_two]; intro hℓP
        have hℓQ : (ℓ : ℤ) ∣ Q := by
          have h := dvd_sub (dvd_pow hℓP two_ne_zero) hd; rwa [sub_sub_cancel] at h
        exact not_dvd_both_of_isCoprime hcop hℓ hℓP hℓQ
  rw [isDefective_iff]; simp only [hprim3]
  refine ⟨fun hdef ↦ ?_, fun htab ⟨ℓ, hℓ, hd, hne3⟩ ↦ ?_⟩
  · have hL3_ne : P ^ 2 - Q ≠ 0 := by rw [← lucasSeqInt_three]; exact hU.1.1.2.2 3 (by omega)
    obtain ⟨i, hi⟩ := eq_prime_pow_of_forall_prime_dvd (P ^ 2 - Q).natAbs
      (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hL3_ne)) fun p hp hpd ↦ by
        by_contra hne; exact hdef ⟨p, hp, int_dvd_of_nat_dvd_natAbs hpd, hne⟩
    have hnat_eq : ((P ^ 2 - Q).natAbs : ℤ) = (3 : ℤ) ^ i := by rw [hi]; push_cast; rfl
    rcases Int.natAbs_eq (P ^ 2 - Q) with hpos | hneg <;> rw [hnat_eq] at * <;>
        rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · exact Or.inl (Or.inr (by linarith))
    · refine Or.inr ⟨fun h3P ↦ ?_, i, Or.inr (by linarith)⟩
      have h3Q : (3 : ℤ) ∣ Q := by
        have h := dvd_sub (dvd_pow h3P two_ne_zero) (hpos.symm ▸ dvd_pow_self 3 (by omega))
        rwa [sub_sub_cancel] at h
      exact not_dvd_both_of_isCoprime hcop Nat.prime_three h3P h3Q
    · exact Or.inl (Or.inl (by linarith))
    · refine Or.inr ⟨fun h3P ↦ ?_, i, Or.inl (by linarith)⟩
      have h3Q : (3 : ℤ) ∣ Q := by
        have h := dvd_add (dvd_pow h3P two_ne_zero) (dvd_pow_self 3 (by omega : i ≠ 0))
        rwa [show P ^ 2 + (3 : ℤ) ^ i = Q by linarith] at h
      exact not_dvd_both_of_isCoprime hcop Nat.prime_three h3P h3Q
  · have hpow : ∃ i : ℕ, P ^ 2 - Q = (3 : ℤ) ^ i ∨ P ^ 2 - Q = -((3 : ℤ) ^ i) := by
      rcases htab with (h1 | h1) | ⟨_, i, h1 | h1⟩
      · exact ⟨0, Or.inr (by linarith)⟩
      · exact ⟨0, Or.inl (by linarith)⟩
      · exact ⟨i, Or.inr (by linarith)⟩
      · exact ⟨i, Or.inl (by linarith)⟩
    obtain ⟨i, hi | hi⟩ := hpow
    · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_three hne3 (hi ▸ hd)
    · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_three hne3 (dvd_neg.mp (hi ▸ hd))

/-- Complete characterization of $4$-defective $\Delta$-regular Lucas sequences ($P > 0$). -/
theorem IsDeltaRegular.isDefective_four_iff {P Q : ℤ} (hU : IsDeltaRegular P Q)
    (hP : 0 < P) : IsDefective P Q 4 ↔ IsDefectiveTableParam 4 P Q := by
  rw [isDefectiveTableParam_four]
  have hcop := hU.1.2
  have hprim4 : ∀ ℓ : ℕ, IsLucasPrimitiveDivisor P Q 4 ℓ ↔
      ℓ.Prime ∧ (ℓ : ℤ) ∣ (P ^ 2 - 2 * Q) ∧ ℓ ≠ 2 := by
    intro ℓ; rw [isLucasPrimitiveDivisor_iff, lucasSeqInt_four]
    refine ⟨fun ⟨hℓ, hd, _, hk⟩ ↦ ?_, fun ⟨hℓ, hd, hne2⟩ ↦ ?_⟩
    · have hnotP : ¬ (ℓ : ℤ) ∣ P := by simpa [lucasSeqInt_two] using hk 2 (by omega) (by omega)
      have hd' := ((Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hd).resolve_left hnotP
      refine ⟨hℓ, hd', ?_⟩; rintro rfl
      have h2P2 : (2 : ℤ) ∣ P ^ 2 := by
        have h := dvd_add hd' (dvd_mul_right 2 Q); rwa [sub_add_cancel] at h
      exact hnotP ((Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2P2)
    · have hnotP : ¬ (ℓ : ℤ) ∣ P := fun hℓP ↦ by
        have h2Q : (ℓ : ℤ) ∣ (2 : ℤ) ^ 1 * Q := by
          rw [pow_one]; have h := dvd_sub (dvd_pow hℓP two_ne_zero) hd; rwa [sub_sub_cancel] at h
        rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h2Q with h2 | hℓQ
        · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_two hne2 h2
        · exact not_dvd_both_of_isCoprime hcop hℓ hℓP hℓQ
      have hnotQ : ¬ (ℓ : ℤ) ∣ Q := fun hℓQ ↦ by
        have hP2 : (ℓ : ℤ) ∣ P ^ 2 := by
          have h := dvd_add hd (dvd_mul_of_dvd_right hℓQ 2); rwa [sub_add_cancel] at h
        exact hnotP ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow hP2)
      refine ⟨hℓ, dvd_mul_of_dvd_right hd P, fun hdisc ↦ ?_, fun k hk hlt ↦ ?_⟩
      · have h2Q : (ℓ : ℤ) ∣ (2 : ℤ) ^ 1 * Q := by
          have h := dvd_sub hd hdisc
          rwa [show P ^ 2 - 2 * Q - (P ^ 2 - 4 * Q) = (2 : ℤ) ^ 1 * Q by ring] at h
        rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h2Q with h2 | hℓQ
        · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_two hne2 h2
        · exact hnotQ hℓQ
      · interval_cases k
        · rw [lucasSeqInt_one]; exact prime_not_dvd_one_int hℓ
        · rw [lucasSeqInt_two]; exact hnotP
        · rw [lucasSeqInt_three]; intro h3
          have h := dvd_sub h3 hd
          exact hnotQ (by rwa [show P ^ 2 - Q - (P ^ 2 - 2 * Q) = Q by ring] at h)
  rw [isDefective_iff]; simp only [hprim4]
  refine ⟨fun hdef ↦ ?_, fun htab ⟨ℓ, hℓ, hd, hne2⟩ ↦ ?_⟩
  · have hL4_ne : P * (P ^ 2 - 2 * Q) ≠ 0 := by
      rw [← lucasSeqInt_four]; exact hU.1.1.2.2 4 (by omega)
    have hd_ne : P ^ 2 - 2 * Q ≠ 0 := right_ne_zero_of_mul hL4_ne
    obtain ⟨k, hk⟩ := eq_prime_pow_of_forall_prime_dvd (P ^ 2 - 2 * Q).natAbs
      (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hd_ne)) fun p hp hpd ↦ by
        by_contra hne; exact hdef ⟨p, hp, int_dvd_of_nat_dvd_natAbs hpd, hne⟩
    have hnat_eq : ((P ^ 2 - 2 * Q).natAbs : ℤ) = (2 : ℤ) ^ k := by rw [hk]; push_cast; rfl
    by_cases h2P : (2 : ℤ) ∣ P
    · right
      obtain ⟨c, rfl⟩ := h2P
      have hc_pos : 0 < c := by omega
      have hc_eq : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc_pos.le
      refine ⟨c.natAbs, by omega, by omega, ?_⟩
      have h2Q : ¬ (2 : ℤ) ∣ Q := fun h2Q' ↦
        not_dvd_both_of_isCoprime hcop Nat.prime_two ⟨c, rfl⟩ h2Q'
      have hk1 : k = 1 := by
        rcases k with _ | _ | k
        · exfalso
          have h1 : (2 : ℤ) ∣ ((2 * c) ^ 2 - 2 * Q).natAbs :=
            Int.dvd_natAbs.mpr ⟨2 * c ^ 2 - Q, by ring⟩
          rw [hnat_eq, pow_zero] at h1; exact prime_not_dvd_one_int Nat.prime_two h1
        · rfl
        · exfalso; apply h2Q
          have h4' : (4 : ℤ) ∣ (2 : ℤ) ^ (k + 2) := ⟨(2 : ℤ) ^ k, by ring⟩
          obtain ⟨m, hm⟩ := Int.dvd_natAbs.mp (hnat_eq ▸ h4')
          have hm' : 2 * Q = 4 * (c ^ 2 - m) := by linear_combination -hm
          exact ⟨c ^ 2 - m, by omega⟩
      rw [hk1, pow_one] at hnat_eq; rw [hc_eq]
      rcases Int.natAbs_eq ((2 * c) ^ 2 - 2 * Q) with hpos | hneg
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
    · left
      have hk0 : k = 0 := by
        rcases Nat.eq_zero_or_pos k with rfl | hk_pos
        · rfl
        · exfalso; apply h2P
          have h2d : (2 : ℤ) ∣ P ^ 2 - 2 * Q :=
            Int.dvd_natAbs.mp (hnat_eq ▸ dvd_pow_self 2 (by omega))
          have h2P2 : (2 : ℤ) ∣ P ^ 2 := by
            have h := dvd_add h2d (dvd_mul_right 2 Q); rwa [sub_add_cancel] at h
          exact (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_of_dvd_pow h2P2
      rw [hk0, pow_zero] at hnat_eq
      have hP_gt1 : 1 < P := by
        by_contra hle1
        obtain rfl : P = 1 := by omega
        rcases Int.natAbs_eq ((1 : ℤ) ^ 2 - 2 * Q) with hpos | hneg
        · rw [hnat_eq] at hpos; exact hU.1.1.2.1 (by omega)
        · rw [hnat_eq] at hneg
          have hL3 := hU.1.1.2.2 3 (by omega)
          rw [show Q = 1 by omega, lucasSeqInt_three] at hL3; norm_num at hL3
      refine ⟨hP_gt1, h2P, ?_⟩
      rcases Int.natAbs_eq (P ^ 2 - 2 * Q) with hpos | hneg
      · exact Or.inr (by linarith)
      · exact Or.inl (by linarith)
  · rcases htab with ⟨_, _, h1 | h1⟩ | ⟨i, _, rfl, h1 | h1⟩
    · exact prime_not_dvd_one_int hℓ (dvd_neg.mp (by rwa [show P ^ 2 - 2 * Q = -1 by linarith]
        at hd))
    · exact prime_not_dvd_one_int hℓ (by rwa [show P ^ 2 - 2 * Q = 1 by linarith] at hd)
    · have h : (2 * (i : ℤ)) ^ 2 - 2 * Q = -((2 : ℤ) ^ 1) := by linear_combination -2 * h1
      exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_two hne2 (dvd_neg.mp (h ▸ hd))
    · have h : (2 * (i : ℤ)) ^ 2 - 2 * Q = (2 : ℤ) ^ 1 := by linear_combination -2 * h1
      exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_two hne2 (h ▸ hd)

/-- Complete characterization of $6$-defective $\Delta$-regular Lucas sequences ($P > 0$). -/
theorem IsDeltaRegular.isDefective_six_iff {P Q : ℤ} (hU : IsDeltaRegular P Q)
    (hP : 0 < P) : IsDefective P Q 6 ↔ IsDefectiveTableParam 6 P Q := by
  rw [isDefectiveTableParam_six]
  have hcop := hU.1.2
  have hprim6 : ∀ ℓ : ℕ, IsLucasPrimitiveDivisor P Q 6 ℓ ↔
      ℓ.Prime ∧ (ℓ : ℤ) ∣ (P ^ 2 - 3 * Q) ∧ ℓ ≠ 2 ∧ ℓ ≠ 3 := by
    intro ℓ; rw [isLucasPrimitiveDivisor_iff, lucasSeqInt_six]
    refine ⟨fun ⟨hℓ, hd, _, hk⟩ ↦ ?_, fun ⟨hℓ, hd, hne2, hne3⟩ ↦ ?_⟩
    · have hnotL2 := hk 2 (by omega) (by omega)
      have hnotL3 := hk 3 (by omega) (by omega)
      have hnot23 : ¬ (ℓ : ℤ) ∣ lucasSeqInt P Q 2 * lucasSeqInt P Q 3 := fun h23 ↦
        ((Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h23).elim hnotL2 hnotL3
      have hd' := ((Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hd).resolve_left hnot23
      refine ⟨hℓ, hd', ?_, ?_⟩
      · rintro rfl; apply hnotL3; rw [lucasSeqInt_three]
        have h := dvd_add hd' (dvd_mul_right 2 Q)
        rwa [show P ^ 2 - 3 * Q + 2 * Q = P ^ 2 - Q by ring] at h
      · rintro rfl; apply hnotL2; rw [lucasSeqInt_two]
        have h3P2 : (3 : ℤ) ∣ P ^ 2 := by
          have h := dvd_add hd' (dvd_mul_right 3 Q); rwa [sub_add_cancel] at h
        exact (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow h3P2
    · have hnotQ : ¬ (ℓ : ℤ) ∣ Q := fun hℓQ ↦ by
        have hP2 : (ℓ : ℤ) ∣ P ^ 2 := by
          have h := dvd_add hd (dvd_mul_of_dvd_right hℓQ 3); rwa [sub_add_cancel] at h
        exact not_dvd_both_of_isCoprime hcop hℓ
          ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow hP2) hℓQ
      have hnotP : ¬ (ℓ : ℤ) ∣ P := fun hℓP ↦ by
        have h3Q : (ℓ : ℤ) ∣ (3 : ℤ) ^ 1 * Q := by
          rw [pow_one]; have h := dvd_sub (dvd_pow hℓP two_ne_zero) hd; rwa [sub_sub_cancel] at h
        rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h3Q with h3 | hℓQ
        · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_three hne3 h3
        · exact hnotQ hℓQ
      refine ⟨hℓ, dvd_mul_of_dvd_right hd _, fun hdisc ↦ ?_, fun k hk hlt ↦ ?_⟩
      · have h := dvd_sub hd hdisc
        exact hnotQ (by rwa [show P ^ 2 - 3 * Q - (P ^ 2 - 4 * Q) = Q by ring] at h)
      · interval_cases k
        · rw [lucasSeqInt_one]; exact prime_not_dvd_one_int hℓ
        · rw [lucasSeqInt_two]; exact hnotP
        · rw [lucasSeqInt_three]; intro h3
          have h2Q : (ℓ : ℤ) ∣ (2 : ℤ) ^ 1 * Q := by
            have h := dvd_sub h3 hd
            rwa [show P ^ 2 - Q - (P ^ 2 - 3 * Q) = (2 : ℤ) ^ 1 * Q by ring] at h
          rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h2Q with h2 | hℓQ
          · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_two hne2 h2
          · exact hnotQ hℓQ
        · rw [lucasSeqInt_four]; intro h4
          rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd h4 with hℓP | h4'
          · exact hnotP hℓP
          · have h := dvd_sub h4' hd
            exact hnotQ (by rwa [show P ^ 2 - 2 * Q - (P ^ 2 - 3 * Q) = Q by ring] at h)
        · rw [lucasSeqInt_five]; intro h5
          have hQ2 : (ℓ : ℤ) ∣ Q ^ 2 := by
            have h := dvd_sub h5 (dvd_mul_of_dvd_right hd (P ^ 2))
            rwa [show P ^ 4 - 3 * P ^ 2 * Q + Q ^ 2 - P ^ 2 * (P ^ 2 - 3 * Q) = Q ^ 2 by ring] at h
          exact hnotQ ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow hQ2)
  rw [isDefective_iff]; simp only [hprim6]
  refine ⟨fun hdef ↦ ?_, fun htab ⟨ℓ, hℓ, hd, hne2, hne3⟩ ↦ ?_⟩
  · have hL6_ne := hU.1.1.2.2 6 (by omega); rw [lucasSeqInt_six] at hL6_ne
    have hd_ne : P ^ 2 - 3 * Q ≠ 0 := right_ne_zero_of_mul hL6_ne
    obtain ⟨i, j, hij⟩ := eq_two_pow_mul_three_pow_of_forall_prime_dvd (P ^ 2 - 3 * Q).natAbs
      (Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hd_ne)) fun p hp hpd ↦ by
        by_contra! hne; exact hdef ⟨p, hp, int_dvd_of_nat_dvd_natAbs hpd, hne.1, hne.2⟩
    have hnat_eq : ((P ^ 2 - 3 * Q).natAbs : ℤ) = (2 : ℤ) ^ i * (3 : ℤ) ^ j := by
      rw [hij]; push_cast; rfl
    by_cases h3P : (3 : ℤ) ∣ P
    · obtain ⟨c, rfl⟩ := h3P
      have h3Q : ¬ (3 : ℤ) ∣ Q := fun h3Q' ↦
        not_dvd_both_of_isCoprime hcop Nat.prime_three ⟨c, rfl⟩ h3Q'
      have hj1 : j = 1 := by
        rcases j with _ | _ | j
        · exfalso
          have h3d : (3 : ℤ) ∣ (2 : ℤ) ^ i := by
            simpa [hnat_eq] using
              Int.dvd_natAbs.mpr (⟨3 * c ^ 2 - Q, by ring⟩ : (3 : ℤ) ∣ (3 * c) ^ 2 - 3 * Q)
          exact prime_ne_of_dvd_prime_pow Nat.prime_three Nat.prime_two (by decide) h3d
        · rfl
        · exfalso; apply h3Q
          have h9' : (9 : ℤ) ∣ (2 : ℤ) ^ i * (3 : ℤ) ^ (j + 2) :=
            ⟨(2 : ℤ) ^ i * (3 : ℤ) ^ j, by ring⟩
          obtain ⟨m, hm⟩ := Int.dvd_natAbs.mp (hnat_eq ▸ h9')
          have hm' : 3 * Q = 9 * (c ^ 2 - m) := by linear_combination -hm
          exact ⟨3 * (c ^ 2 - m), by omega⟩
      rw [hj1, pow_one] at hnat_eq
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · right; left; rw [pow_zero, one_mul] at hnat_eq
        refine ⟨⟨c, rfl⟩, ?_⟩
        rcases Int.natAbs_eq ((3 * c) ^ 2 - 3 * Q) with hpos | hneg
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      · right; right; right
        have h2notP : ¬ (2 : ℤ) ∣ (3 * c) := fun h2P ↦ by
          have h2d : (2 : ℤ) ∣ ((3 * c) ^ 2 - 3 * Q) :=
            Int.dvd_natAbs.mp (hnat_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self 2 (by omega)) 3)
          have h2_3Q : (2 : ℤ) ∣ 3 * Q := by
            have h := dvd_sub (dvd_pow h2P two_ne_zero) h2d; rwa [sub_sub_cancel] at h
          rcases (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd h2_3Q with h23 | h2Q
          · norm_num at h23
          · exact not_dvd_both_of_isCoprime hcop Nat.prime_two h2P h2Q
        refine ⟨by omega, i, hi_pos, ?_⟩
        rcases Int.natAbs_eq ((3 * c) ^ 2 - 3 * Q) with hpos | hneg
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
    · have hj0 : j = 0 := by
        rcases Nat.eq_zero_or_pos j with rfl | hj_pos
        · rfl
        · exfalso; apply h3P
          have h3d : (3 : ℤ) ∣ P ^ 2 - 3 * Q :=
            Int.dvd_natAbs.mp (hnat_eq ▸ dvd_mul_of_dvd_right (dvd_pow_self 3 (by omega)) _)
          have h3P2 : (3 : ℤ) ∣ P ^ 2 := by
            have h := dvd_add h3d (dvd_mul_right 3 Q); rwa [sub_add_cancel] at h
          exact (Nat.prime_iff_prime_int.mp Nat.prime_three).dvd_of_dvd_pow h3P2
      rw [hj0, pow_zero, mul_one] at hnat_eq
      have hd_mod3 : (P ^ 2 - 3 * Q) % 3 = 1 := by
        have hsub : (P ^ 2 - 3 * Q) % 3 = (P ^ 2) % 3 := by omega
        rw [hsub, sq, Int.mul_emod]
        rcases (by omega : P % 3 = 1 ∨ P % 3 = 2) with hr | hr <;> · rw [hr]; norm_num
      have hneg2_mod3 : ∀ m : ℕ, ((-2 : ℤ) ^ m) % 3 = 1 := fun m ↦ by
        induction m with
        | zero => norm_num
        | succ m ih => rw [pow_succ, Int.mul_emod, ih]; norm_num
      have hd_eq_neg2 : P ^ 2 - 3 * Q = (-2 : ℤ) ^ i := by
        have hsign : (2 : ℤ) ^ i = (-2 : ℤ) ^ i ∨ (2 : ℤ) ^ i = -((-2 : ℤ) ^ i) := by
          rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · left; rw [show k + k = 2 * k by omega, pow_mul, pow_mul]; norm_num
          · right; rw [pow_succ, pow_succ, pow_mul, pow_mul]; norm_num
        have hpm : P ^ 2 - 3 * Q = (-2 : ℤ) ^ i ∨ P ^ 2 - 3 * Q = -((-2 : ℤ) ^ i) := by
          rcases Int.natAbs_eq (P ^ 2 - 3 * Q) with hpos | hneg <;>
            rcases hsign with hs | hs <;> [left; right; right; left] <;> linarith
        rcases hpm with h1 | h2
        · exact h1
        · exfalso; have hm := hneg2_mod3 i; omega
      rcases Nat.eq_zero_or_pos i with rfl | hi_pos
      · left; rw [pow_zero] at hd_eq_neg2
        have hP_ge4 : 4 ≤ P := by
          by_contra hlt4; interval_cases P
          · exact hU.1.1.2.1 (by omega)
          · apply hU.2; rw [show Q = 1 by omega]; norm_num
          · exact h3P ⟨1, rfl⟩
        exact ⟨hP_ge4, h3P, by linarith⟩
      · right; right; left
        have h2notP : ¬ (2 : ℤ) ∣ P := fun h2P ↦ by
          have h2i : (2 : ℤ) ∣ (-2 : ℤ) ^ i := dvd_pow (dvd_neg.mpr dvd_rfl) (by omega)
          have h2_3Q : (2 : ℤ) ∣ 3 * Q := by
            have h := dvd_sub (dvd_pow h2P two_ne_zero) (hd_eq_neg2.symm ▸ h2i)
            rwa [sub_sub_cancel] at h
          rcases (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd h2_3Q with h23 | h2Q
          · norm_num at h23
          · exact not_dvd_both_of_isCoprime hcop Nat.prime_two h2P h2Q
        refine ⟨by omega, i, hi_pos, by linarith, ?_⟩
        rintro ⟨rfl, rfl⟩
        have hL3 := hU.1.1.2.2 3 (by omega)
        rw [show Q = 1 by linarith, lucasSeqInt_three] at hL3; norm_num at hL3
  · have hsmooth : ∃ i j : ℕ,
        P ^ 2 - 3 * Q = (2 : ℤ) ^ i * (3 : ℤ) ^ j ∨
          P ^ 2 - 3 * Q = -((2 : ℤ) ^ i * (3 : ℤ) ^ j) := by
      rcases htab with ⟨_, _, h1⟩ | ⟨_, h1 | h1⟩ | ⟨_, i, _, h1, _⟩ | ⟨_, i, _, h1 | h1⟩
      · exact ⟨0, 0, Or.inl (by linarith)⟩
      · exact ⟨0, 1, Or.inr (by linarith)⟩
      · exact ⟨0, 1, Or.inl (by linarith)⟩
      · rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · have hs : (-2 : ℤ) ^ (k + k) = (2 : ℤ) ^ (k + k) := by
            rw [show k + k = 2 * k by omega, pow_mul, pow_mul]; norm_num
          exact ⟨k + k, 0, Or.inl (by linarith)⟩
        · have hs : (-2 : ℤ) ^ (2 * k + 1) = -((2 : ℤ) ^ (2 * k + 1)) := by
            rw [pow_succ, pow_succ, pow_mul, pow_mul]; norm_num
          exact ⟨2 * k + 1, 0, Or.inr (by linarith)⟩
      · exact ⟨i, 1, Or.inr (by linarith)⟩
      · exact ⟨i, 1, Or.inl (by linarith)⟩
    obtain ⟨i, j, hpos | hneg⟩ := hsmooth
    · rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd (hpos ▸ hd) with h2 | h3
      · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_two hne2 h2
      · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_three hne3 h3
    · rcases (Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd (dvd_neg.mp (hneg ▸ hd)) with h2 | h3
      · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_two hne2 h2
      · exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_three hne3 h3

private def AllPrimeDivisorsNonPrimitive (P Q : ℤ) (n : ℕ) (M : ℤ) : Prop :=
  ∀ ℓ : ℕ, ℓ.Prime → (ℓ : ℤ) ∣ M →
    (ℓ : ℤ) ∣ (P ^ 2 - 4 * Q) ∨ ∃ k : ℕ, 1 ≤ k ∧ k < n ∧ (ℓ : ℤ) ∣ lucasSeqInt P Q k

private lemma isDefective_of_allPrime (P Q : ℤ) (n : ℕ) (M : ℤ)
    (heq : lucasSeqInt P Q n = M) (h : AllPrimeDivisorsNonPrimitive P Q n M) :
    IsDefective P Q n := by
  rintro ⟨ℓ, hℓ, hdvd, hdisc, hk⟩
  rcases h ℓ hℓ (heq ▸ hdvd) with hd | ⟨k, hk1, hkn, hkd⟩
  · exact hdisc hd
  · exact hk k hk1 hkn hkd

private lemma allPrime_unit (P Q : ℤ) (n : ℕ) {M : ℤ} (h : M = 1 ∨ M = -1) :
    AllPrimeDivisorsNonPrimitive P Q n M := fun _ hℓ hd ↦ by
  rcases h with rfl | rfl
  · exact False.elim (prime_not_dvd_one_int hℓ hd)
  · exact False.elim (prime_not_dvd_one_int hℓ (dvd_neg.mp hd))

private lemma allPrime_disc {P Q : ℤ} (n : ℕ) {M : ℤ} (h : M ∣ P ^ 2 - 4 * Q) :
    AllPrimeDivisorsNonPrimitive P Q n M :=
  fun _ _ hd ↦ Or.inl (dvd_trans hd h)

private lemma allPrime_earlier {P Q : ℤ} {n : ℕ} (k : ℕ) {M : ℤ} (hk1 : 1 ≤ k) (hkn : k < n)
    (h : M ∣ lucasSeqInt P Q k) : AllPrimeDivisorsNonPrimitive P Q n M :=
  fun _ _ hd ↦ Or.inr ⟨k, hk1, hkn, dvd_trans hd h⟩

private lemma allPrime_mul {P Q : ℤ} {n : ℕ} {A B : ℤ}
    (hA : AllPrimeDivisorsNonPrimitive P Q n A) (hB : AllPrimeDivisorsNonPrimitive P Q n B) :
    AllPrimeDivisorsNonPrimitive P Q n (A * B) := fun ℓ hℓ hd ↦
  ((Nat.prime_iff_prime_int.mp hℓ).dvd_or_dvd hd).elim (hA ℓ hℓ) (hB ℓ hℓ)

private lemma allPrime_pow {P Q : ℤ} {n : ℕ} {A : ℤ} (e : ℕ)
    (hA : AllPrimeDivisorsNonPrimitive P Q n A) :
    AllPrimeDivisorsNonPrimitive P Q n (A ^ e) := fun ℓ hℓ hd ↦
  hA ℓ hℓ ((Nat.prime_iff_prime_int.mp hℓ).dvd_of_dvd_pow hd)

private lemma allPrime_neg {P Q : ℤ} {n : ℕ} {A : ℤ}
    (hA : AllPrimeDivisorsNonPrimitive P Q n A) :
    AllPrimeDivisorsNonPrimitive P Q n (-A) := fun ℓ hℓ hd ↦
  hA ℓ hℓ (dvd_neg.mp hd)

private lemma isDeltaRegular_sporadic {P Q : ℤ} (hP : P ≠ 0)
    (hcop : Nat.Coprime P.natAbs Q.natAbs) (hQ : 1 < Q.natAbs) : IsDeltaRegular P Q :=
  isDeltaRegular_of_one_lt_natAbs_Q hP (Int.isCoprime_iff_nat_coprime.mpr hcop) hQ

/-- Verification under standard Lean axioms that all $23$ sporadic triples $(n, P, Q)$ satisfy
`IsDeltaRegular P Q` and `IsDefective P Q n`. -/
theorem isDeltaRegular_and_isDefective_of_isSporadicDefective {n : ℕ} {P Q : ℤ}
    (h : IsSporadicDefective n P Q) : IsDeltaRegular P Q ∧ IsDefective P Q n := by
  have hfib : IsDeltaRegular 1 (-1) := isDeltaRegular_fib
  have h12 : IsDeltaRegular 1 2 := isDeltaRegular_sporadic (by decide) (by decide) (by decide)
  rcases h with ⟨rfl, h5⟩ | ⟨rfl, h7⟩ | ⟨rfl, h8⟩ | ⟨rfl, h10⟩ | ⟨rfl, h12s⟩ |
      ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hfib, isDefective_of_allPrime 1 (-1) 5 5 rfl (allPrime_disc 5 (by decide))⟩
    · exact ⟨h12, isDefective_of_allPrime 1 2 5 (-1) rfl (allPrime_unit 1 2 5 (Or.inr rfl))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 1 3 5 1 rfl (allPrime_unit 1 3 5 (Or.inl rfl))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 1 4 5 5 rfl (allPrime_disc 5 (by decide))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 2 11 5 5 rfl (allPrime_disc 5 (by decide))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 12 55 5 1 rfl (allPrime_unit 12 55 5 (Or.inl rfl))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by norm_num) (by decide),
        isDefective_of_allPrime 12 377 5 1 rfl (allPrime_unit 12 377 5 (Or.inl rfl))⟩
  · rcases h7 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h12, isDefective_of_allPrime 1 2 7 7 rfl (allPrime_disc 7 (by decide))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 1 5 7 1 rfl (allPrime_unit 1 5 7 (Or.inl rfl))⟩
  · rcases h8 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨h12, isDefective_of_allPrime 1 2 8 (-3) rfl
        (allPrime_earlier 4 (by omega) (by omega) (by decide))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 2 7 8 (-((2 : ℤ) ^ 3 * 5)) rfl
          (allPrime_neg (allPrime_mul (allPrime_pow 3 (allPrime_disc 8 (by decide)))
            (allPrime_earlier 4 (by omega) (by omega) (by decide))))⟩
  · rcases h10 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 2 3 10 (-(2 * 11)) rfl
          (allPrime_neg (allPrime_mul (allPrime_disc 10 (by decide))
            (allPrime_earlier 5 (by omega) (by omega) (by decide))))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 5 7 10 (-((5 : ℤ) ^ 2 * 149)) rfl
          (allPrime_neg (allPrime_mul
            (allPrime_pow 2 (allPrime_earlier 2 (by omega) (by omega) (by decide)))
            (allPrime_earlier 5 (by omega) (by omega) (by decide))))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 5 18 10 ((5 : ℤ) ^ 2 * 401) rfl
          (allPrime_mul (allPrime_pow 2 (allPrime_earlier 2 (by omega) (by omega) (by decide)))
            (allPrime_earlier 5 (by omega) (by omega)
              (show (401 : ℤ) ∣ -401 from ⟨-1, rfl⟩)))⟩
  · rcases h12s with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hfib, isDefective_of_allPrime 1 (-1) 12 ((2 : ℤ) ^ 4 * (3 : ℤ) ^ 2) rfl
        (allPrime_mul (allPrime_pow 4 (allPrime_earlier 3 (by omega) (by omega) (by decide)))
          (allPrime_pow 2 (allPrime_earlier 4 (by omega) (by omega) (by decide))))⟩
    · exact ⟨h12, isDefective_of_allPrime 1 2 12 ((3 : ℤ) ^ 2 * 5) rfl
        (allPrime_mul (allPrime_pow 2 (allPrime_earlier 4 (by omega) (by omega) (by decide)))
          (allPrime_earlier 6 (by omega) (by omega) (by decide)))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 1 3 12 ((2 : ℤ) ^ 5 * 5) rfl
          (allPrime_mul (allPrime_pow 5 (allPrime_earlier 3 (by omega) (by omega) (by decide)))
            (allPrime_earlier 4 (by omega) (by omega) (by decide)))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 1 4 12 (-(3 * (7 * 11))) rfl
          (allPrime_neg (allPrime_mul (allPrime_disc 12 (by decide))
            (allPrime_mul (allPrime_earlier 4 (by omega) (by omega) (by decide))
              (allPrime_earlier 6 (by omega) (by omega) (by decide)))))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 1 5 12 (-((2 : ℤ) ^ 4 * ((3 : ℤ) ^ 3 * 7))) rfl
          (allPrime_neg (allPrime_mul
            (allPrime_pow 4 (allPrime_earlier 3 (by omega) (by omega) (by decide)))
            (allPrime_mul (allPrime_pow 3 (allPrime_earlier 4 (by omega) (by omega) (by decide)))
              (allPrime_earlier 6 (by omega) (by omega) (by decide)))))⟩
    · exact ⟨isDeltaRegular_sporadic (by decide) (by decide) (by decide),
        isDefective_of_allPrime 2 15 12 (-((2 : ℤ) ^ 2 * (11 * (13 * 41)))) rfl
          (allPrime_neg (allPrime_mul (allPrime_pow 2 (allPrime_disc 12 (by decide)))
            (allPrime_mul (allPrime_earlier 3 (by omega) (by omega) (by decide))
              (allPrime_mul (allPrime_earlier 4 (by omega) (by omega) (by decide))
                (allPrime_earlier 6 (by omega) (by omega)
                  (show (41 : ℤ) ∣ 902 from ⟨22, rfl⟩))))))⟩
  · exact ⟨h12, isDefective_of_allPrime 1 2 13 (-1) rfl (allPrime_unit 1 2 13 (Or.inr rfl))⟩
  · have h18 : lucasSeqInt 1 2 18 = 5 * 17 := by
      have hadd := lucasSeqInt_add_one 1 2 8 9
      have h8 : lucasSeqInt 1 2 8 = -3 := rfl
      have h9 : lucasSeqInt 1 2 9 = -17 := rfl
      have h10 : lucasSeqInt 1 2 10 = -11 := rfl
      change lucasSeqInt 1 2 18 = lucasSeqInt 1 2 9 * lucasSeqInt 1 2 10 -
        2 * lucasSeqInt 1 2 8 * lucasSeqInt 1 2 9 at hadd
      rw [h8, h9, h10] at hadd; linarith
    exact ⟨h12, isDefective_of_allPrime 1 2 18 (5 * 17) h18
      (allPrime_mul (allPrime_earlier 6 (by omega) (by omega) (by decide))
        (allPrime_earlier 9 (by omega) (by omega) (by decide)))⟩
  · have h14 : lucasSeqInt 1 2 14 = -91 := rfl
    have h15 : lucasSeqInt 1 2 15 = -89 := rfl
    have h16 : lucasSeqInt 1 2 16 = 93 := rfl
    have h30 : lucasSeqInt 1 2 30 = -((5 : ℤ) ^ 2 * (11 * 89)) := by
      have hadd := lucasSeqInt_add_one 1 2 14 15
      change lucasSeqInt 1 2 30 = lucasSeqInt 1 2 15 * lucasSeqInt 1 2 16 -
        2 * lucasSeqInt 1 2 14 * lucasSeqInt 1 2 15 at hadd
      rw [h14, h15, h16] at hadd; linarith
    exact ⟨h12, isDefective_of_allPrime 1 2 30 (-((5 : ℤ) ^ 2 * (11 * 89))) h30
      (allPrime_neg (allPrime_mul
        (allPrime_pow 2 (allPrime_earlier 6 (by omega) (by omega) (by decide)))
        (allPrime_mul (allPrime_earlier 10 (by omega) (by omega) (by decide))
          (allPrime_earlier 15 (by omega) (by omega) (by rw [h15]; exact ⟨-1, rfl⟩)))))⟩

private lemma lucasSeqInt_two_one (n : ℕ) : lucasSeqInt 2 1 n = (n : ℤ) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih0 ih1 => rw [lucasSeqInt_add_two, ih1, ih0]; push_cast; ring

/-- Hypothesis-sharpness witness for $\Delta \ne 0$: $(P, Q) = (2, 1)$ satisfies
`IsRegular 2 1` while having discriminant $2^2 - 4 \cdot 1 = 0$. -/
theorem isRegular_two_one : IsRegular 2 1 :=
  ⟨⟨by decide, by decide, fun n hn ↦ by rw [lucasSeqInt_two_one]; omega⟩,
    Int.isCoprime_iff_nat_coprime.mpr (by decide)⟩

/-- Hypothesis-sharpness counterexample for $\Delta \ne 0$: the regular Lucas sequence $(2, 1)$ is
$2^k$-defective for every $k \ge 1$. -/
theorem isDefective_two_one_two_pow {k : ℕ} (hk : 1 ≤ k) :
    IsDefective 2 1 (2 ^ k) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rintro ⟨ℓ, hℓ, hdvd, hdisc, _⟩
  rw [lucasSeqInt_two_one, Nat.cast_pow, Nat.cast_ofNat] at hdvd
  have hne : ℓ ≠ 2 := by rintro rfl; exact hdisc (by decide)
  exact prime_ne_of_dvd_prime_pow hℓ Nat.prime_two hne hdvd

private lemma lucasSeqInt_one_one_six_mul_add_one (k : ℕ) :
    lucasSeqInt 1 1 (6 * k + 1) = 1 ∧ lucasSeqInt 1 1 (6 * k + 2) = 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 : lucasSeqInt 1 1 (6 * k + 3) = 0 := by
      rw [show 6 * k + 3 = (6 * k + 1) + 2 from rfl, lucasSeqInt_add_two, ih.2, ih.1]; norm_num
    have h4 : lucasSeqInt 1 1 (6 * k + 4) = -1 := by
      rw [show 6 * k + 4 = (6 * k + 2) + 2 from rfl, lucasSeqInt_add_two, h3, ih.2]; norm_num
    have h5 : lucasSeqInt 1 1 (6 * k + 5) = -1 := by
      rw [show 6 * k + 5 = (6 * k + 3) + 2 from rfl, lucasSeqInt_add_two, h4, h3]; norm_num
    have h6 : lucasSeqInt 1 1 (6 * k + 6) = 0 := by
      rw [show 6 * k + 6 = (6 * k + 4) + 2 from rfl, lucasSeqInt_add_two, h5, h4]; norm_num
    have h7 : lucasSeqInt 1 1 (6 * k + 7) = 1 := by
      rw [show 6 * k + 7 = (6 * k + 5) + 2 from rfl, lucasSeqInt_add_two, h6, h5]; norm_num
    have h8 : lucasSeqInt 1 1 (6 * k + 8) = 1 := by
      rw [show 6 * k + 8 = (6 * k + 6) + 2 from rfl, lucasSeqInt_add_two, h7, h6]; norm_num
    exact ⟨by simpa [show 6 * (k + 1) + 1 = 6 * k + 7 by omega] using h7,
      by simpa [show 6 * (k + 1) + 2 = 6 * k + 8 by omega] using h8⟩

/-- Hypothesis-sharpness counterexample for non-degeneracy: $(P, Q) = (1, 1)$ has coprime nonzero
parameters and discriminant $-3 \ne 0$, is degenerate ($L_3(1, 1) = 0$), and is
$(6 k + 1)$-defective for every $k \in \mathbb{N}$. -/
theorem isDefective_one_one_six_mul_add_one (k : ℕ) :
    IsDefective 1 1 (6 * k + 1) := by
  rintro ⟨ℓ, hℓ, hdvd, -⟩
  rw [(lucasSeqInt_one_one_six_mul_add_one k).1] at hdvd
  exact prime_not_dvd_one_int hℓ hdvd

end ElementaryClassificationsAndWitnesses

section BiluHanrotVoutierMegatheorem

/-- **Bilu–Hanrot–Voutier and Abouzaid Defective Lucas Theorem** (Y. Bilu, G. Hanrot, and
P. M. Voutier, *Existence of primitive divisors of Lucas and Lehmer numbers*, J. Reine Angew. Math.
**539** (2001), 75–122, Theorem 1.4 and Table 1; M. Abouzaid, *Les nombres de Lucas et Lehmer sans
diviseur primitif*, J. Théor. Nombres Bordeaux **18** (2006), 299–313, Theorem 1.1; C. Ballot,
*Lucasnomial Fuss-Catalan numbers and related divisibility questions*, J. Integer Sequences **21**
(2018), Article 18.6.5, Table 1): for every $\Delta$-regular Lucas sequence $(P, Q)$ and every
index $n \ge 5$ with $n \ne 6$, if $(P, Q)$ is $n$-defective, then $(n, |P|, Q)$ is one of the $23$
sporadic defective Lucas triples in `IsSporadicDefective`. -/
@[megatheorem_corollary]
theorem biluHanrotVoutier_defective {P Q : ℤ} {n : ℕ} (hU : IsDeltaRegular P Q)
    (hn5 : 5 ≤ n) (hn6 : n ≠ 6) (hdef : IsDefective P Q n) :
    IsSporadicDefective n (P.natAbs : ℤ) Q := by
  obtain ⟨γ, δ, hLP⟩ := isDeltaRegular_iff_exists_isLucasPair.mp hU
  obtain ⟨ζ, η, _, hL⟩ := @IsLucasPair.exists_isLehmerPair γ δ P Q hLP
  have hP_ne : P ≠ 0 := hLP.P_ne_zero
  have hP2_pos : 0 < P ^ 2 := by positivity
  have hsq : IsSquare (P ^ 2) := ⟨P, sq P⟩
  have hnatAbs_eq : ∀ {m : ℕ}, P ^ 2 = (m : ℤ) ^ 2 → (P.natAbs : ℤ) = (m : ℤ) := by
    intro m hm
    have hnat : P.natAbs ^ 2 = m ^ 2 := by
      have hsq' : ((P.natAbs ^ 2 : ℕ) : ℤ) = ((m ^ 2 : ℕ) : ℤ) := by
        simpa [Int.natAbs_sq] using hm
      exact_mod_cast hsq'
    have heq : P.natAbs = m := Nat.pow_left_injective (by decide : 2 ≠ 0) hnat
    exact_mod_cast heq
  have hno : ¬ ∃ p : ℕ, LehmerSequence.IsLehmerPrimitiveDivisor (P ^ 2) Q n p := fun ⟨p, hp⟩ ↦
    hdef ⟨p, hp.toIsLucasPrimitiveDivisor⟩
  have hbhv := (@LehmerSequence.biluHanrotVoutier_ge_five ζ η (P ^ 2) Q hL n hn5 hn6).resolve_right
    hno
  simp only [hP2_pos, ↓reduceIte] at hbhv
  rcases hbhv with hmem | ⟨rfl, h5⟩ | ⟨rfl, h8⟩ | ⟨rfl, h10⟩ | ⟨rfl, h12⟩
  · have hall : ∀ t ∈ LehmerSequence.bhvSporadicLehmerTriplesGeSeven,
        t.2.1 ≤ 22 ∧
          ((∃ m ∈ Finset.range 5, (m : ℤ) ^ 2 = t.2.1) →
            t = (7, 1, 2) ∨ t = (7, 1, 5) ∨ t = (13, 1, 2) ∨
              t = (18, 1, 2) ∨ t = (30, 1, 2)) := by decide
    obtain ⟨hle22, hcases⟩ := hall (n, P ^ 2, Q) hmem
    have hlt5 : P.natAbs < 5 := by
      have hsq_le : ((P.natAbs ^ 2 : ℕ) : ℤ) ≤ 22 := by simpa [Int.natAbs_sq] using hle22
      have hnat_le : P.natAbs ^ 2 ≤ 22 := by exact_mod_cast hsq_le
      nlinarith
    have hmem_sq : ∃ m ∈ Finset.range 5, (m : ℤ) ^ 2 = P ^ 2 :=
      ⟨P.natAbs, Finset.mem_range.mpr hlt5, by simp⟩
    rcases hcases hmem_sq with h | h | h | h | h <;>
      simp only [Prod.mk.injEq] at h <;>
      obtain ⟨rfl, hP2, rfl⟩ := h
    · have h1 := hnatAbs_eq (m := 1) (by simpa using hP2)
      rw [h1]; exact isSporadicDefective_seven.mpr (Or.inl ⟨rfl, rfl⟩)
    · have h1 := hnatAbs_eq (m := 1) (by simpa using hP2)
      rw [h1]; exact isSporadicDefective_seven.mpr (Or.inr ⟨rfl, rfl⟩)
    · have h1 := hnatAbs_eq (m := 1) (by simpa using hP2)
      rw [h1]; exact isSporadicDefective_thirteen.mpr ⟨rfl, rfl⟩
    · have h1 := hnatAbs_eq (m := 1) (by simpa using hP2)
      rw [h1]; exact isSporadicDefective_eighteen.mpr ⟨rfl, rfl⟩
    · have h1 := hnatAbs_eq (m := 1) (by simpa using hP2)
      rw [h1]; exact isSporadicDefective_thirty.mpr ⟨rfl, rfl⟩
  · rcases h5 with ⟨_, hcases⟩ | ⟨hnsq, _⟩
    · rw [isSporadicDefective_five]
      rcases hcases with ⟨hP2, rfl⟩ | ⟨hP2, rfl⟩ | ⟨hP2, rfl⟩ | ⟨hP2, rfl⟩ |
          ⟨hP2, rfl⟩ | ⟨hP2, rfl⟩ | ⟨hP2, rfl⟩
      · have h1 := hnatAbs_eq (m := 1) (by norm_num [hP2]); simp [h1]
      · have h1 := hnatAbs_eq (m := 1) (by norm_num [hP2]); simp [h1]
      · have h1 := hnatAbs_eq (m := 1) (by norm_num [hP2]); simp [h1]
      · have h1 := hnatAbs_eq (m := 1) (by norm_num [hP2]); simp [h1]
      · have h2 := hnatAbs_eq (m := 2) (by norm_num [hP2]); simp [h2]
      · have h12 := hnatAbs_eq (m := 12) (by norm_num [hP2]); simp [h12]
      · have h12 := hnatAbs_eq (m := 12) (by norm_num [hP2]); simp [h12]
    · exact absurd hsq hnsq
  · rcases h8 with ⟨_, hcases⟩ | ⟨hnsq, _⟩
    · rw [isSporadicDefective_eight]
      rcases hcases with ⟨hP2, rfl⟩ | ⟨hP2, rfl⟩
      · have h1 := hnatAbs_eq (m := 1) (by norm_num [hP2]); simp [h1]
      · have h2 := hnatAbs_eq (m := 2) (by norm_num [hP2]); simp [h2]
    · exact absurd hsq hnsq
  · rcases h10 with ⟨_, hcases⟩ | ⟨hnsq, _⟩
    · rw [isSporadicDefective_ten]
      rcases hcases with ⟨hP2, rfl⟩ | ⟨hP2, rfl⟩ | ⟨hP2, rfl⟩
      · have h2 := hnatAbs_eq (m := 2) (by norm_num [hP2]); simp [h2]
      · have h5 := hnatAbs_eq (m := 5) (by norm_num [hP2]); simp [h5]
      · have h5 := hnatAbs_eq (m := 5) (by norm_num [hP2]); simp [h5]
    · exact absurd hsq hnsq
  · rcases h12 with ⟨_, hcases⟩ | ⟨hnsq, _⟩
    · rw [isSporadicDefective_twelve]
      rcases hcases with ⟨hP2, rfl⟩ | ⟨hP2, rfl⟩ | ⟨hP2, rfl⟩ | ⟨hP2, rfl⟩ |
          ⟨hP2, rfl⟩ | ⟨hP2, rfl⟩
      · have h1 := hnatAbs_eq (m := 1) (by norm_num [hP2]); simp [h1]
      · have h1 := hnatAbs_eq (m := 1) (by norm_num [hP2]); simp [h1]
      · have h1 := hnatAbs_eq (m := 1) (by norm_num [hP2]); simp [h1]
      · have h1 := hnatAbs_eq (m := 1) (by norm_num [hP2]); simp [h1]
      · have h1 := hnatAbs_eq (m := 1) (by norm_num [hP2]); simp [h1]
      · have h2 := hnatAbs_eq (m := 2) (by norm_num [hP2]); simp [h2]
    · exact absurd hsq hnsq

/-- For every $\Delta$-regular Lucas sequence $(P, Q)$ and every index $n > 30$, $(P, Q)$ is not
$n$-defective. -/
@[megatheorem_corollary]
theorem IsDeltaRegular.not_isDefective_of_gt_thirty {P Q : ℤ}
    (hU : IsDeltaRegular P Q) {n : ℕ} (hn : 30 < n) : ¬ IsDefective P Q n := by
  intro hdef
  have hspor := biluHanrotVoutier_defective hU (by omega) (by omega) hdef
  rcases hspor with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ |
      ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

/-- **Bilu–Hanrot–Voutier Primitive Divisor Theorem for Lucas Sequences**: for every
$\Delta$-regular Lucas sequence $(P, Q)$ and every index $n > 30$, $L_n(P, Q)$ admits at least one
primitive prime divisor $\ell$. -/
@[megatheorem_corollary]
theorem IsDeltaRegular.exists_isLucasPrimitiveDivisor_of_gt_thirty {P Q : ℤ}
    (hU : IsDeltaRegular P Q) {n : ℕ} (hn : 30 < n) :
    ∃ ℓ : ℕ, IsLucasPrimitiveDivisor P Q n ℓ := by
  by_contra hno
  exact hU.not_isDefective_of_gt_thirty hn hno

/-- Complete classification of $n$-defective $\Delta$-regular Lucas sequences with $P > 0$ for all
indices $n \ge 2$. -/
@[megatheorem_corollary]
theorem IsDeltaRegular.isDefective_iff_tableParam {P Q : ℤ}
    (hU : IsDeltaRegular P Q) (hP : 0 < P) {n : ℕ} (hn : 2 ≤ n) :
    IsDefective P Q n ↔ IsDefectiveTableParam n P Q := by
  by_cases hn6_lt : n ≤ 6
  · interval_cases n
    · exact hU.isDefective_two_iff hP
    · exact hU.isDefective_three_iff
    · exact hU.isDefective_four_iff hP
    · rw [isDefectiveTableParam_of_ge_five (by omega) (by omega)]
      refine ⟨fun hdef ↦ ?_,
        fun hspor ↦ (isDeltaRegular_and_isDefective_of_isSporadicDefective hspor).2⟩
      have hspor := biluHanrotVoutier_defective hU (by omega) (by omega) hdef
      rwa [Int.natAbs_of_nonneg hP.le] at hspor
    · exact hU.isDefective_six_iff hP
  · rw [isDefectiveTableParam_of_ge_five (by omega) (by omega)]
    refine ⟨fun hdef ↦ ?_,
      fun hspor ↦ (isDeltaRegular_and_isDefective_of_isSporadicDefective hspor).2⟩
    have hspor := biluHanrotVoutier_defective hU (by omega) (by omega) hdef
    rwa [Int.natAbs_of_nonneg hP.le] at hspor

end BiluHanrotVoutierMegatheorem

end LucasSequence
