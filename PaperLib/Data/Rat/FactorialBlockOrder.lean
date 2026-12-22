module

public import PaperLib.Data.Rat.FactorialDigits

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Data.Finsupp.Order
import Mathlib.Order.SuccPred.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Carry-Free Addition, Support Isolation, and the Strict Two-Sided Block Order

This module develops carry-free rational addition and bounded `ℕ`-linear combinations on canonical
two-sided alternating factorial digits (`PaperLib.Data.Rat.FactorialDigits`), establishes
quantitative upward and downward support-isolation bounds controlled by factorials and reciprocal
factorials, and constructs the strict two-sided block partial order `Rat.factorialPrec` on `ℚ`
together with its finite block-sum preservation laws.

## Main declarations

- `Rat.isFactorialDigits_sum_of_le`, `Rat.isFactorialDigits_nsmul_of_le`: closure of
  `Rat.IsFactorialDigits` under coordinatewise-bounded finite sums and `ℕ`-multiples.
- `Rat.factorialDigits_add_of_le`, `Rat.factorialDigits_add_of_disjoint`,
  `Rat.factorialDigits_sum_of_le`, `Rat.factorialDigits_sum_of_pairwiseDisjoint`,
  `Rat.factorialDigits_natCast_mul_add_natCast_mul`: binary, finite-sum, and unit-digit linear
  carry-free digit formulas and support-domain union/invariance laws.
- `Rat.forall_mem_factorialDomPos_intCast_iff_factorial_dvd`,
  `Rat.abs_lt_one_div_factorial_of_factorialDom`,
  `Rat.factorialDomPos_eq_empty_and_lt_neg_of_abs_le`,
  `Rat.factorialDomPos_eq_empty_and_lt_neg_natCast_mul`: upward factorial divisibility and
  downward reciprocal-factorial support-isolation bounds.
- `Rat.factorialPrec`, `Rat.instIsStrictOrderFactorialPrec`,
  `Rat.disjoint_factorialDom_of_factorialPrec`,
  `Rat.min'_factorialDomNeg_sum_of_factorialPrec`,
  `Rat.factorialPrec_sum_of_max'_lt_min'`, `Rat.factorialPrec_of_lt_of_succ`: strict two-sided
  block partial order on `ℚ`, concrete witnesses, and binary/finite block-sum preservation.
-/

public section

open Finset

namespace Rat

/-! ### Support of Finite Sums and Digit-Bound Closure -/

private lemma support_finsetSum_eq_biUnion {ι : Type*} (s : Finset ι) (d : ι → ℤ →₀ ℕ) :
    (∑ i ∈ s, d i).support = s.biUnion fun i ↦ (d i).support := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.biUnion_insert, Finsupp.support_add_eq_union, ih]

/-- Finite sum $\sum_{i \in s} d_i$ satisfies `Rat.IsFactorialDigits` when $\sum d_i(t) \le |t|$. -/
lemma isFactorialDigits_sum_of_le {ι : Type*} {s : Finset ι} {d : ι → ℤ →₀ ℕ}
    (hle : ∀ t : ℤ, (∑ i ∈ s, d i t) ≤ t.natAbs) : IsFactorialDigits (∑ i ∈ s, d i) := by
  rw [isFactorialDigits_iff]
  intro t; rw [sum_apply]; exact hle t

/-- Scalar multiple $p \bullet d$ satisfies `Rat.IsFactorialDigits` when $p \cdot d(t) \le |t|$. -/
lemma isFactorialDigits_nsmul_of_le {p : ℕ} {d : ℤ →₀ ℕ}
    (hle : ∀ t : ℤ, p * d t ≤ t.natAbs) : IsFactorialDigits (p • d) := by
  rw [isFactorialDigits_iff]
  intro t; simpa using hle t

/-! ### Carry-Free Digit Additivity and Linear Combinations -/

/-- Binary carry-free addition of canonical factorial digits when
$d_{q_1}(t) + d_{q_2}(t) \le |t|$. -/
theorem factorialDigits_add_of_le {q₁ q₂ : ℚ}
    (hle : ∀ t : ℤ, q₁.factorialDigits t + q₂.factorialDigits t ≤ t.natAbs) :
    (q₁ + q₂).factorialDigits = q₁.factorialDigits + q₂.factorialDigits :=
  factorialDigits_of_isFactorialDigits (isFactorialDigits_add_of_le hle) (by
    rw [factorialDigitsEval_add, factorialDigitsEval_factorialDigits,
      factorialDigitsEval_factorialDigits])

/-- Full support union when $d_{q_1}(t) + d_{q_2}(t) \le |t|$ for all $t \in \mathbb{Z}$. -/
theorem factorialDom_add_of_le {q₁ q₂ : ℚ}
    (hle : ∀ t : ℤ, q₁.factorialDigits t + q₂.factorialDigits t ≤ t.natAbs) :
    (q₁ + q₂).factorialDom = q₁.factorialDom ∪ q₂.factorialDom := by
  rw [factorialDom_def, factorialDom_def, factorialDom_def, factorialDigits_add_of_le hle,
    Finsupp.support_add_eq_union]

/-- Negative support union when $d_{q_1}(t) + d_{q_2}(t) \le |t|$ for all $t \in \mathbb{Z}$. -/
theorem factorialDomNeg_add_of_le {q₁ q₂ : ℚ}
    (hle : ∀ t : ℤ, q₁.factorialDigits t + q₂.factorialDigits t ≤ t.natAbs) :
    (q₁ + q₂).factorialDomNeg = q₁.factorialDomNeg ∪ q₂.factorialDomNeg := by
  rw [factorialDomNeg_def, factorialDomNeg_def, factorialDomNeg_def, factorialDom_add_of_le hle,
    Finset.filter_union]

/-- Positive support union when $d_{q_1}(t) + d_{q_2}(t) \le |t|$ for all $t \in \mathbb{Z}$. -/
theorem factorialDomPos_add_of_le {q₁ q₂ : ℚ}
    (hle : ∀ t : ℤ, q₁.factorialDigits t + q₂.factorialDigits t ≤ t.natAbs) :
    (q₁ + q₂).factorialDomPos = q₁.factorialDomPos ∪ q₂.factorialDomPos := by
  rw [factorialDomPos_def, factorialDomPos_def, factorialDomPos_def, factorialDom_add_of_le hle,
    Finset.filter_union]

/-- Disjoint-support rationals add without carries on canonical factorial digits. -/
theorem factorialDigits_add_of_disjoint {q₁ q₂ : ℚ}
    (hd : Disjoint q₁.factorialDom q₂.factorialDom) :
    (q₁ + q₂).factorialDigits = q₁.factorialDigits + q₂.factorialDigits :=
  factorialDigits_of_isFactorialDigits (isFactorialDigits_add_of_disjoint
    (isFactorialDigits_factorialDigits q₁) (isFactorialDigits_factorialDigits q₂)
    (by rwa [← factorialDom_def, ← factorialDom_def])) (by
      rw [factorialDigitsEval_add, factorialDigitsEval_factorialDigits,
        factorialDigitsEval_factorialDigits])

/-- Disjoint-support rationals have union full factorial support on their sum. -/
theorem factorialDom_add_of_disjoint {q₁ q₂ : ℚ}
    (hd : Disjoint q₁.factorialDom q₂.factorialDom) :
    (q₁ + q₂).factorialDom = q₁.factorialDom ∪ q₂.factorialDom := by
  rw [factorialDom_def, factorialDom_def, factorialDom_def, factorialDigits_add_of_disjoint hd,
    Finsupp.support_add_eq_union]

/-- Disjoint-support rationals have union negative factorial support on their sum. -/
theorem factorialDomNeg_add_of_disjoint {q₁ q₂ : ℚ}
    (hd : Disjoint q₁.factorialDom q₂.factorialDom) :
    (q₁ + q₂).factorialDomNeg = q₁.factorialDomNeg ∪ q₂.factorialDomNeg := by
  rw [factorialDomNeg_def, factorialDomNeg_def, factorialDomNeg_def,
    factorialDom_add_of_disjoint hd, Finset.filter_union]

/-- Disjoint-support rationals have union positive factorial support on their sum. -/
theorem factorialDomPos_add_of_disjoint {q₁ q₂ : ℚ}
    (hd : Disjoint q₁.factorialDom q₂.factorialDom) :
    (q₁ + q₂).factorialDomPos = q₁.factorialDomPos ∪ q₂.factorialDomPos := by
  rw [factorialDomPos_def, factorialDomPos_def, factorialDomPos_def,
    factorialDom_add_of_disjoint hd, Finset.filter_union]

/-- Adding $\gamma$ with $\mathrm{dom}^-(\gamma) = \emptyset$ leaves $\mathrm{dom}^-$ unchanged. -/
theorem factorialDomNeg_add_of_factorialDomNeg_eq_empty {β γ : ℚ}
    (hγ : γ.factorialDomNeg = ∅) : (β + γ).factorialDomNeg = β.factorialDomNeg := by
  have hγz := eq_factorialDigitsEvalInt_of_factorialDomNeg_eq_empty hγ
  have hdiff : factorialDigitsEvalNeg (β + γ).factorialDigits -
      factorialDigitsEvalNeg β.factorialDigits =
      ((factorialDigitsEvalInt γ.factorialDigits + factorialDigitsEvalInt β.factorialDigits -
        factorialDigitsEvalInt (β + γ).factorialDigits : ℤ) : ℚ) := by
    have h1 := factorialDigitsEval_factorialDigits (β + γ)
    have h2 := factorialDigitsEval_factorialDigits β
    rw [factorialDigitsEval_eq_neg_add_pos, ← cast_factorialDigitsEvalInt] at h1 h2
    push_cast; linarith
  have hneg := eq_neg_of_factorialDigitsEvalNeg_sub_eq_intCast
    (isFactorialDigits_factorialDigits (β + γ)) (isFactorialDigits_factorialDigits β) hdiff
  ext t; simp only [mem_factorialDomNeg, mem_factorialDom]
  refine ⟨fun ⟨hne, hlt⟩ ↦ ⟨?_, hlt⟩, fun ⟨hne, hlt⟩ ↦ ⟨?_, hlt⟩⟩ <;>
  · obtain ⟨s, rfl⟩ : ∃ s : ℕ, t = -(s : ℤ) := ⟨t.natAbs, by omega⟩
    have hs := hneg s (by omega); omega

/-- If $\mathrm{dom}^+(\beta) = \emptyset$ and $\mathrm{dom}^-(\gamma) = \emptyset$, then
$\mathrm{dom}^+(\beta + \gamma) = \mathrm{dom}^+(\gamma)$. -/
theorem factorialDomPos_add_of_eq_empty {β γ : ℚ}
    (hβ : β.factorialDomPos = ∅) (hγ : γ.factorialDomNeg = ∅) :
    (β + γ).factorialDomPos = γ.factorialDomPos := by
  have hdisj : Disjoint β.factorialDom γ.factorialDom := by
    rw [factorialDom_eq_union β, factorialDom_eq_union γ, hβ, hγ, union_empty, empty_union]
    exact Finset.disjoint_left.mpr fun t h1 h2 ↦ by
      rw [mem_factorialDomNeg] at h1; rw [mem_factorialDomPos] at h2; omega
  rw [factorialDomPos_add_of_disjoint hdisj, hβ, empty_union]

/-- Finite-sum carry-free digit additivity under $\sum_{i \in s} d_{f(i)}(t) \le |t|$. -/
theorem factorialDigits_sum_of_le {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hle : ∀ t : ℤ, (∑ i ∈ s, (f i).factorialDigits t) ≤ t.natAbs) :
    (∑ i ∈ s, f i).factorialDigits = ∑ i ∈ s, (f i).factorialDigits :=
  factorialDigits_of_isFactorialDigits (isFactorialDigits_sum_of_le hle) (by
    rw [factorialDigitsEval_sum]
    exact Finset.sum_congr rfl fun i _ ↦ factorialDigitsEval_factorialDigits (f i))

/-- Full support equals the biUnion of supports when $\sum_{i \in s} d_{f(i)}(t) \le |t|$. -/
theorem factorialDom_sum_of_le {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hle : ∀ t : ℤ, (∑ i ∈ s, (f i).factorialDigits t) ≤ t.natAbs) :
    (∑ i ∈ s, f i).factorialDom = s.biUnion fun i ↦ (f i).factorialDom := by
  rw [factorialDom_def, factorialDigits_sum_of_le hle, support_finsetSum_eq_biUnion]
  exact Finset.biUnion_congr rfl fun i _ ↦ (factorialDom_def (f i)).symm

/-- Negative support equals the biUnion of negative supports when
$\sum_{i \in s} d_{f(i)}(t) \le |t|$. -/
theorem factorialDomNeg_sum_of_le {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hle : ∀ t : ℤ, (∑ i ∈ s, (f i).factorialDigits t) ≤ t.natAbs) :
    (∑ i ∈ s, f i).factorialDomNeg = s.biUnion fun i ↦ (f i).factorialDomNeg := by
  classical
  ext t; simp only [mem_factorialDomNeg, factorialDom_sum_of_le hle, Finset.mem_biUnion]
  exact ⟨fun ⟨⟨i, hi, hti⟩, hlt⟩ ↦ ⟨i, hi, hti, hlt⟩, fun ⟨i, hi, hti, hlt⟩ ↦ ⟨⟨i, hi, hti⟩, hlt⟩⟩

/-- Positive support equals the biUnion of positive supports when
$\sum_{i \in s} d_{f(i)}(t) \le |t|$. -/
theorem factorialDomPos_sum_of_le {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hle : ∀ t : ℤ, (∑ i ∈ s, (f i).factorialDigits t) ≤ t.natAbs) :
    (∑ i ∈ s, f i).factorialDomPos = s.biUnion fun i ↦ (f i).factorialDomPos := by
  classical
  ext t; simp only [mem_factorialDomPos, factorialDom_sum_of_le hle, Finset.mem_biUnion]
  exact ⟨fun ⟨⟨i, hi, hti⟩, hgt⟩ ↦ ⟨i, hi, hti, hgt⟩, fun ⟨i, hi, hti, hgt⟩ ↦ ⟨⟨i, hi, hti⟩, hgt⟩⟩

private lemma sum_digits_le_of_pairwiseDisjoint {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hd : (s : Set ι).PairwiseDisjoint fun i ↦ (f i).factorialDom) (t : ℤ) :
    (∑ i ∈ s, (f i).factorialDigits t) ≤ t.natAbs := by
  classical
  by_cases hex : ∃ i ∈ s, t ∈ (f i).factorialDom
  · rcases hex with ⟨i₀, hi₀, ht₀⟩
    rw [Finset.sum_eq_single i₀]
    · exact factorialDigits_le_natAbs (f i₀) t
    · intro j hj hji
      have hnot : t ∉ (f j).factorialDom :=
        Finset.disjoint_left.mp (hd hi₀ hj hji.symm) ht₀
      rwa [mem_factorialDom, not_not] at hnot
    · intro hnot; exact absurd hi₀ hnot
  · push Not at hex
    rw [Finset.sum_eq_zero fun i hi ↦ by have := hex i hi; rwa [mem_factorialDom, not_not] at this]
    exact Nat.zero_le _

/-- Pairwise disjoint factorial supports yield carry-free finite sums on canonical digits. -/
theorem factorialDigits_sum_of_pairwiseDisjoint {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hd : (s : Set ι).PairwiseDisjoint fun i ↦ (f i).factorialDom) :
    (∑ i ∈ s, f i).factorialDigits = ∑ i ∈ s, (f i).factorialDigits :=
  factorialDigits_sum_of_le (sum_digits_le_of_pairwiseDisjoint hd)

/-- Pairwise disjoint factorial supports yield biUnion full factorial support on finite sums. -/
theorem factorialDom_sum_of_pairwiseDisjoint {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hd : (s : Set ι).PairwiseDisjoint fun i ↦ (f i).factorialDom) :
    (∑ i ∈ s, f i).factorialDom = s.biUnion fun i ↦ (f i).factorialDom :=
  factorialDom_sum_of_le (sum_digits_le_of_pairwiseDisjoint hd)

/-- Pairwise disjoint factorial supports yield biUnion negative factorial support on sums. -/
theorem factorialDomNeg_sum_of_pairwiseDisjoint {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hd : (s : Set ι).PairwiseDisjoint fun i ↦ (f i).factorialDom) :
    (∑ i ∈ s, f i).factorialDomNeg = s.biUnion fun i ↦ (f i).factorialDomNeg :=
  factorialDomNeg_sum_of_le (sum_digits_le_of_pairwiseDisjoint hd)

/-- Pairwise disjoint factorial supports yield biUnion positive factorial support on sums. -/
theorem factorialDomPos_sum_of_pairwiseDisjoint {ι : Type*} {s : Finset ι} {f : ι → ℚ}
    (hd : (s : Set ι).PairwiseDisjoint fun i ↦ (f i).factorialDom) :
    (∑ i ∈ s, f i).factorialDomPos = s.biUnion fun i ↦ (f i).factorialDomPos :=
  factorialDomPos_sum_of_le (sum_digits_le_of_pairwiseDisjoint hd)

/-- If $\beta, \gamma$ have disjoint supports in $|t| \ge k$ and digits $\le 1$, then
`(p • β + q • γ).factorialDigits = p • β.factorialDigits + q • γ.factorialDigits` ($p, q \le k$). -/
theorem factorialDigits_nsmul_add_nsmul {β γ : ℚ} {k p q : ℕ}
    (hd : Disjoint β.factorialDom γ.factorialDom)
    (hβ : ∀ t : ℤ, β.factorialDigits t ≤ 1) (hγ : ∀ t : ℤ, γ.factorialDigits t ≤ 1)
    (hk : ∀ t ∈ β.factorialDom ∪ γ.factorialDom, k ≤ t.natAbs) (hp : p ≤ k) (hq : q ≤ k) :
    (p • β + q • γ).factorialDigits = p • β.factorialDigits + q • γ.factorialDigits := by
  refine factorialDigits_of_isFactorialDigits (isFactorialDigits_add_of_le fun t ↦ ?_) ?_
  · simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    by_cases htβ : t ∈ β.factorialDom
    · have hγ0 : γ.factorialDigits t = 0 := by
        have := Finset.disjoint_left.mp hd htβ; rwa [mem_factorialDom, not_not] at this
      rw [hγ0, mul_zero, add_zero]
      exact (Nat.mul_le_mul hp (hβ t)).trans (by simpa using hk t (mem_union_left _ htβ))
    · have hβ0 : β.factorialDigits t = 0 := by rwa [mem_factorialDom, not_not] at htβ
      rw [hβ0, mul_zero, zero_add]
      by_cases htγ : t ∈ γ.factorialDom
      · exact (Nat.mul_le_mul hq (hγ t)).trans (by simpa using hk t (mem_union_right _ htγ))
      · have hγ0 : γ.factorialDigits t = 0 := by rwa [mem_factorialDom, not_not] at htγ
        simp [hγ0]
  · rw [factorialDigitsEval_add, factorialDigitsEval_nsmul, factorialDigitsEval_nsmul,
      factorialDigitsEval_factorialDigits, factorialDigitsEval_factorialDigits,
      nsmul_eq_mul, nsmul_eq_mul]

/-- If $\beta, \gamma$ have disjoint supports in $|t| \ge k$ and digits $\le 1$, then
$d_{p\beta + q\gamma} = p \bullet d_\beta + q \bullet d_\gamma$ for $p, q \le k$. -/
theorem factorialDigits_natCast_mul_add_natCast_mul {β γ : ℚ} {k p q : ℕ}
    (hd : Disjoint β.factorialDom γ.factorialDom)
    (hβ : ∀ t : ℤ, β.factorialDigits t ≤ 1) (hγ : ∀ t : ℤ, γ.factorialDigits t ≤ 1)
    (hk : ∀ t ∈ β.factorialDom ∪ γ.factorialDom, k ≤ t.natAbs) (hp : p ≤ k) (hq : q ≤ k) :
    ((p : ℚ) * β + (q : ℚ) * γ).factorialDigits =
      p • β.factorialDigits + q • γ.factorialDigits := by
  simpa only [nsmul_eq_mul] using factorialDigits_nsmul_add_nsmul hd hβ hγ hk hp hq

/-! ### Upward Divisibility and Downward Reciprocal-Factorial Support Isolation -/

/-- For $z \in \mathbb{Z}$ and $M \in \mathbb{N}$, $\mathrm{dom}^+(z) \subseteq [M, \infty)$ iff
$M! \mid z$ in $\mathbb{Z}$. -/
theorem forall_mem_factorialDomPos_intCast_iff_factorial_dvd (z : ℤ) (M : ℕ) :
    (∀ t ∈ (z : ℚ).factorialDomPos, (M : ℤ) ≤ t) ↔ (M.factorial : ℤ) ∣ z := by
  conv_rhs => rw [← factorialDigitsEvalInt_intCast z]
  rw [factorial_dvd_factorialDigitsEvalInt_iff (isFactorialDigits_factorialDigits (z : ℚ)) M]
  refine ⟨fun h r hr1 hrM ↦ ?_, fun h t ht ↦ ?_⟩
  · by_contra hne
    have hmem : (r : ℤ) ∈ (z : ℚ).factorialDomPos :=
      mem_factorialDomPos.mpr ⟨mem_factorialDom.mpr hne, by omega⟩
    have := h (r : ℤ) hmem; omega
  · rw [mem_factorialDomPos, mem_factorialDom] at ht
    obtain ⟨r, rfl⟩ : ∃ r : ℕ, t = (r : ℤ) := ⟨t.natAbs, by omega⟩
    by_contra hlt
    exact ht.1 (h r (by omega) (by omega))

/-- If $\mathrm{dom}^-(\gamma) = \emptyset$, then $\mathrm{dom}^-(q \gamma) = \emptyset$ for all
$q \in \mathbb{N}$. -/
theorem factorialDomNeg_natCast_mul_eq_empty {γ : ℚ} (hγ : γ.factorialDomNeg = ∅) (q : ℕ) :
    ((q : ℚ) * γ).factorialDomNeg = ∅ := by
  rw [← eq_factorialDigitsEvalInt_of_factorialDomNeg_eq_empty hγ, ← Int.cast_natCast q,
    ← Int.cast_mul]
  exact factorialDomNeg_intCast _

/-- If $\mathrm{dom}^-(\gamma) = \emptyset$ and $\mathrm{dom}^+(\gamma) \subseteq [M, \infty)$,
then $\mathrm{dom}^+(q \gamma) \subseteq [M, \infty)$ for all $q \in \mathbb{N}$. -/
theorem forall_mem_factorialDomPos_natCast_mul {γ : ℚ} {M : ℕ}
    (hγ_neg : γ.factorialDomNeg = ∅) (hγ_pos : ∀ t ∈ γ.factorialDomPos, (M : ℤ) ≤ t) (q : ℕ) :
    ∀ t ∈ ((q : ℚ) * γ).factorialDomPos, (M : ℤ) ≤ t := by
  set z := factorialDigitsEvalInt γ.factorialDigits
  have hz : (z : ℚ) = γ := eq_factorialDigitsEvalInt_of_factorialDomNeg_eq_empty hγ_neg
  rw [← hz] at hγ_pos ⊢
  have hdvd : (M.factorial : ℤ) ∣ z :=
    (forall_mem_factorialDomPos_intCast_iff_factorial_dvd z M).mp hγ_pos
  rw [← Int.cast_natCast q, ← Int.cast_mul]
  exact (forall_mem_factorialDomPos_intCast_iff_factorial_dvd ((q : ℤ) * z) M).mpr
    (dvd_mul_of_dvd_right hdvd _)

/-- If $\mathrm{dom}^+(\beta) = \emptyset$ and $\mathrm{dom}^-(\beta) \subseteq (-\infty, -N]$,
then $|\beta| < 1 / N!$. -/
theorem abs_lt_one_div_factorial_of_factorialDom {β : ℚ} {N : ℕ}
    (hpos : β.factorialDomPos = ∅) (hneg : ∀ t ∈ β.factorialDomNeg, t ≤ -(N : ℤ)) :
    |β| < 1 / (N.factorial : ℚ) := by
  have hβ_eq : β = factorialDigitsEvalNeg β.factorialDigits := by
    conv_lhs => rw [← factorialDigitsEval_factorialDigits β]
    rw [factorialDigitsEval_eq_neg_add_pos, ← cast_factorialDigitsEvalInt,
      factorialDigitsEvalInt_factorialDigits_eq_zero_iff.mpr hpos, Int.cast_zero, add_zero]
  rw [hβ_eq]
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using abs_factorialDigitsEvalNeg_lt_one (isFactorialDigits_factorialDigits β)
  · set K₀ := max N (factorialSupportBound β.factorialDigits)
    rw [factorialDigitsEvalNeg_eq_sum_Icc_of_factorialSupportBound_le (le_max_right N _),
      (Finset.sum_subset (Icc_subset_Icc_left hN) fun s hs hnot ↦ by
        simp only [mem_Icc] at hs hnot
        have hz : β.factorialDigits (-(s : ℤ)) = 0 := by_contra fun hne ↦ by
          have := hneg (-(s : ℤ)) (mem_factorialDomNeg.mpr ⟨mem_factorialDom.mpr hne, by omega⟩)
          omega
        simp [hz]).symm]
    have h1 := (Finset.abs_sum_le_sum_abs _ (Icc N K₀)).trans (Finset.sum_le_sum fun s _ ↦
      abs_neg_term_le_div_factorial (factorialDigits_neg_natCast_le β s))
    have hN_le : N ≤ K₀ + 1 := by
      have := le_max_left N (factorialSupportBound β.factorialDigits); omega
    rw [sum_Icc_div_factorial_succ hN_le] at h1
    linarith [show (0 : ℚ) < 1 / ((K₀ + 1).factorial : ℚ) by positivity]

/-- If $|x| \le 1 / (M + 3)!$, then $\mathrm{dom}^+(x) = \emptyset$. -/
theorem factorialDomPos_eq_empty_of_abs_le_one_div_factorial {x : ℚ} {M : ℕ}
    (hx : |x| ≤ 1 / ((M + 3).factorial : ℚ)) : x.factorialDomPos = ∅ := by
  have hfac6 : (6 : ℚ) ≤ ((M + 3).factorial : ℚ) := by
    exact_mod_cast (show Nat.factorial 3 ≤ (M + 3).factorial from Nat.factorial_le (by omega))
  have hx6 : |x| ≤ (1 / 6 : ℚ) := hx.trans (one_div_le_one_div_of_le (by norm_num) hfac6)
  have hx_bounds := abs_le.mp hx6
  have heval := factorialDigitsEval_factorialDigits x
  rw [factorialDigitsEval_eq_neg_add_pos, ← cast_factorialDigitsEvalInt] at heval
  have hneg_lo := neg_two_div_three_lt_factorialDigitsEvalNeg (isFactorialDigits_factorialDigits x)
  have hneg_hi := factorialDigitsEvalNeg_lt_one_div_two (isFactorialDigits_factorialDigits x)
  have hz_lo : (-1 : ℚ) < (factorialDigitsEvalInt x.factorialDigits : ℚ) := by linarith
  have hz_hi : (factorialDigitsEvalInt x.factorialDigits : ℚ) < (1 : ℚ) := by linarith
  have hz_lo' : (-1 : ℤ) < factorialDigitsEvalInt x.factorialDigits := by exact_mod_cast hz_lo
  have hz_hi' : factorialDigitsEvalInt x.factorialDigits < 1 := by exact_mod_cast hz_hi
  exact factorialDigitsEvalInt_factorialDigits_eq_zero_iff.mp (by omega)

/-- If $|x| \le 1 / (M + 3)!$, then every $t \in \mathrm{dom}^-(x)$ satisfies $t < -M$. -/
theorem lt_neg_of_mem_factorialDomNeg_of_abs_le {x : ℚ} {M : ℕ}
    (hx : |x| ≤ 1 / ((M + 3).factorial : ℚ)) :
    ∀ t ∈ x.factorialDomNeg, t < -(M : ℤ) := by
  have hpos := factorialDomPos_eq_empty_of_abs_le_one_div_factorial hx
  have hx_eq : x = factorialDigitsEvalNeg x.factorialDigits := by
    conv_lhs => rw [← factorialDigitsEval_factorialDigits x]
    rw [factorialDigitsEval_eq_neg_add_pos, ← cast_factorialDigitsEvalInt,
      factorialDigitsEvalInt_factorialDigits_eq_zero_iff.mpr hpos, Int.cast_zero, add_zero]
  by_contra hbad; push Not at hbad
  have hne : ∃ s : ℕ, 1 ≤ s ∧ s ≤ M ∧ x.factorialDigits (-(s : ℤ)) ≠ 0 := by
    rcases hbad with ⟨t₀, ht₀, hge⟩
    rw [mem_factorialDomNeg, mem_factorialDom] at ht₀
    have ht₀_eq : -((t₀.natAbs : ℕ) : ℤ) = t₀ := by omega
    exact ⟨t₀.natAbs, by omega, by omega, by rw [ht₀_eq]; exact ht₀.1⟩
  classical
  let s₀ := Nat.find hne
  obtain ⟨hs₀1, hs₀M, hs₀ne⟩ : 1 ≤ s₀ ∧ s₀ ≤ M ∧ x.factorialDigits (-(s₀ : ℤ)) ≠ 0 :=
    Nat.find_spec hne
  set K₁ := max (s₀ + 3) (factorialSupportBound x.factorialDigits)
  have hK₁_s : s₀ + 3 ≤ K₁ := le_max_left _ _
  have hsum := hx_eq.trans
    (factorialDigitsEvalNeg_eq_sum_Icc_of_factorialSupportBound_le (S := K₁) (le_max_right _ _))
  rw [(Finset.sum_subset (Icc_subset_Icc_left hs₀1) fun s hs hnot ↦ by
      simp only [mem_Icc] at hs hnot
      have hz : x.factorialDigits (-(s : ℤ)) = 0 :=
        by_contra fun hnz ↦ Nat.find_min hne (by omega) ⟨hs.1, by omega, hnz⟩
      simp [hz]).symm,
    (Finset.insert_Icc_add_one_left_eq_Icc (by omega : s₀ ≤ K₁)).symm,
    Finset.sum_insert (by simp),
    (Finset.insert_Icc_add_one_left_eq_Icc (by omega : s₀ + 1 ≤ K₁)).symm,
    Finset.sum_insert (by simp),
    (Finset.insert_Icc_add_one_left_eq_Icc (by omega : s₀ + 1 + 1 ≤ K₁)).symm,
    Finset.sum_insert (by simp)] at hsum
  simp only [Nat.add_assoc] at hsum
  have hsq : (-1 : ℚ) ^ s₀ * (-1 : ℚ) ^ s₀ = 1 := by rw [← pow_add, Even.neg_one_pow ⟨s₀, rfl⟩]
  have hmul := congr_arg ((-1 : ℚ) ^ s₀ * ·) hsum
  rw [mul_add, mul_add, mul_add] at hmul
  have ht0 : 1 / ((s₀ + 1).factorial : ℚ) ≤
      (-1 : ℚ) ^ s₀ * ((x.factorialDigits (-(s₀ : ℤ)) : ℚ) *
        ((-1 : ℚ) ^ s₀ / ((s₀ + 1).factorial : ℚ))) := by
    have hd1 : (1 : ℚ) ≤ (x.factorialDigits (-(s₀ : ℤ)) : ℚ) := by
      exact_mod_cast Nat.pos_of_ne_zero hs₀ne
    have hf0 : (0 : ℚ) < ((s₀ + 1).factorial : ℚ) := by positivity
    have heq : (-1 : ℚ) ^ s₀ * ((x.factorialDigits (-(s₀ : ℤ)) : ℚ) *
        ((-1 : ℚ) ^ s₀ / ((s₀ + 1).factorial : ℚ))) =
        (x.factorialDigits (-(s₀ : ℤ)) : ℚ) / ((s₀ + 1).factorial : ℚ) := by
      calc (-1 : ℚ) ^ s₀ * ((x.factorialDigits (-(s₀ : ℤ)) : ℚ) *
            ((-1 : ℚ) ^ s₀ / ((s₀ + 1).factorial : ℚ)))
          = ((-1 : ℚ) ^ s₀ * (-1 : ℚ) ^ s₀) *
              ((x.factorialDigits (-(s₀ : ℤ)) : ℚ) / ((s₀ + 1).factorial : ℚ)) := by ring
        _ = (x.factorialDigits (-(s₀ : ℤ)) : ℚ) / ((s₀ + 1).factorial : ℚ) := by rw [hsq, one_mul]
    rw [heq]; exact div_le_div_of_nonneg_right hd1 hf0.le
  have ht1 : -(1 / ((s₀ + 1).factorial : ℚ) - 1 / ((s₀ + 2).factorial : ℚ)) ≤
      (-1 : ℚ) ^ s₀ * ((x.factorialDigits (-((s₀ + 1 : ℕ) : ℤ)) : ℚ) *
        ((-1 : ℚ) ^ (s₀ + 1) / ((s₀ + 1 + 1).factorial : ℚ))) := by
    rw [← div_factorial_succ_eq_sub (s₀ + 1)]
    have hd_le : (x.factorialDigits (-((s₀ + 1 : ℕ) : ℤ)) : ℚ) ≤ ((s₀ + 1 : ℕ) : ℚ) := by
      exact_mod_cast factorialDigits_neg_natCast_le x (s₀ + 1)
    have hf0 : (0 : ℚ) < ((s₀ + 1 + 1).factorial : ℚ) := by positivity
    have heq : (-1 : ℚ) ^ s₀ * ((x.factorialDigits (-((s₀ + 1 : ℕ) : ℤ)) : ℚ) *
        ((-1 : ℚ) ^ (s₀ + 1) / ((s₀ + 1 + 1).factorial : ℚ))) =
        -((x.factorialDigits (-((s₀ + 1 : ℕ) : ℤ)) : ℚ) / ((s₀ + 1 + 1).factorial : ℚ)) := by
      rw [pow_succ (-1 : ℚ) s₀]
      calc (-1 : ℚ) ^ s₀ * ((x.factorialDigits (-((s₀ + 1 : ℕ) : ℤ)) : ℚ) *
            ((-1 : ℚ) ^ s₀ * -1 / ((s₀ + 1 + 1).factorial : ℚ)))
          = -(((-1 : ℚ) ^ s₀ * (-1 : ℚ) ^ s₀) *
              ((x.factorialDigits (-((s₀ + 1 : ℕ) : ℤ)) : ℚ) /
                ((s₀ + 1 + 1).factorial : ℚ))) := by ring
        _ = -((x.factorialDigits (-((s₀ + 1 : ℕ) : ℤ)) : ℚ) / ((s₀ + 1 + 1).factorial : ℚ)) := by
            rw [hsq, one_mul]
    rw [heq]; exact neg_le_neg (div_le_div_of_nonneg_right hd_le hf0.le)
  have ht2 : (0 : ℚ) ≤
      (-1 : ℚ) ^ s₀ * ((x.factorialDigits (-((s₀ + 2 : ℕ) : ℤ)) : ℚ) *
        ((-1 : ℚ) ^ (s₀ + 2) / ((s₀ + 2 + 1).factorial : ℚ))) := by
    have heq : (-1 : ℚ) ^ s₀ * ((x.factorialDigits (-((s₀ + 2 : ℕ) : ℤ)) : ℚ) *
        ((-1 : ℚ) ^ (s₀ + 2) / ((s₀ + 2 + 1).factorial : ℚ))) =
        (x.factorialDigits (-((s₀ + 2 : ℕ) : ℤ)) : ℚ) / ((s₀ + 2 + 1).factorial : ℚ) := by
      rw [pow_add (-1 : ℚ) s₀ 2, show (-1 : ℚ) ^ 2 = 1 by norm_num, mul_one]
      calc (-1 : ℚ) ^ s₀ * ((x.factorialDigits (-((s₀ + 2 : ℕ) : ℤ)) : ℚ) *
            ((-1 : ℚ) ^ s₀ / ((s₀ + 2 + 1).factorial : ℚ)))
          = ((-1 : ℚ) ^ s₀ * (-1 : ℚ) ^ s₀) *
              ((x.factorialDigits (-((s₀ + 2 : ℕ) : ℤ)) : ℚ) /
                ((s₀ + 2 + 1).factorial : ℚ)) := by ring
        _ = (x.factorialDigits (-((s₀ + 2 : ℕ) : ℤ)) : ℚ) / ((s₀ + 2 + 1).factorial : ℚ) := by
            rw [hsq, one_mul]
    rw [heq]; positivity
  have htail : -(1 / ((s₀ + 3).factorial : ℚ) - 1 / ((K₁ + 1).factorial : ℚ)) ≤
      (-1 : ℚ) ^ s₀ * ∑ s ∈ Icc (s₀ + 3) K₁,
        (x.factorialDigits (-(s : ℤ)) : ℚ) * ((-1 : ℚ) ^ s / ((s + 1).factorial : ℚ)) := by
    refine neg_le_of_abs_le ?_
    rw [abs_mul, abs_neg_one_pow, one_mul]
    have h1 := (Finset.abs_sum_le_sum_abs _ (Icc (s₀ + 3) K₁)).trans (Finset.sum_le_sum fun s _ ↦
      abs_neg_term_le_div_factorial (factorialDigits_neg_natCast_le x s))
    rwa [sum_Icc_div_factorial_succ (by omega : s₀ + 3 ≤ K₁ + 1)] at h1
  have hstep : 1 / ((s₀ + 3).factorial : ℚ) <
      1 / ((s₀ + 2).factorial : ℚ) - 1 / ((s₀ + 3).factorial : ℚ) := by
    rw [← div_factorial_succ_eq_sub (s₀ + 2)]
    exact div_lt_div_of_pos_right (by exact_mod_cast (by omega : 1 < s₀ + 2)) (by positivity)
  have hmono : 1 / ((M + 3).factorial : ℚ) ≤ 1 / ((s₀ + 3).factorial : ℚ) :=
    one_div_le_one_div_of_le (by positivity)
      (by exact_mod_cast Nat.factorial_le (by omega : s₀ + 3 ≤ M + 3))
  have hub : (-1 : ℚ) ^ s₀ * x ≤ 1 / ((M + 3).factorial : ℚ) := by
    refine (le_abs_self _).trans ?_
    rwa [abs_mul, abs_neg_one_pow, one_mul]
  linarith [show (0 : ℚ) < 1 / ((K₁ + 1).factorial : ℚ) by positivity]

/-- Combined downward support-isolation theorem: if $|x| \le 1 / (M + 3)!$, then
$\mathrm{dom}^+(x) = \emptyset$ and every $t \in \mathrm{dom}^-(x)$ satisfies $t < -M$. -/
theorem factorialDomPos_eq_empty_and_lt_neg_of_abs_le {x : ℚ} {M : ℕ}
    (hx : |x| ≤ 1 / ((M + 3).factorial : ℚ)) :
    x.factorialDomPos = ∅ ∧ ∀ t ∈ x.factorialDomNeg, t < -(M : ℤ) :=
  ⟨factorialDomPos_eq_empty_of_abs_le_one_div_factorial hx,
    lt_neg_of_mem_factorialDomNeg_of_abs_le hx⟩

/-- Multiple fractional isolation: if $\mathrm{dom}^+(\beta) = \emptyset$ and
$\mathrm{dom}^-(\beta) \subseteq (-\infty, -(M + k + 3)]$, then for every $p \le k$,
$\mathrm{dom}^+(p\beta) = \emptyset$ and every $t \in \mathrm{dom}^-(p\beta)$ satisfies $t < -M$. -/
theorem factorialDomPos_eq_empty_and_lt_neg_natCast_mul {β : ℚ} {M k p : ℕ}
    (hpos : β.factorialDomPos = ∅)
    (hneg : ∀ t ∈ β.factorialDomNeg, t ≤ -((M + k + 3 : ℕ) : ℤ)) (hp : p ≤ k) :
    ((p : ℚ) * β).factorialDomPos = ∅ ∧ ∀ t ∈ ((p : ℚ) * β).factorialDomNeg, t < -(M : ℤ) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp_pos
  · simp
  · have hβ_lt := abs_lt_one_div_factorial_of_factorialDom hpos hneg
    have hfac_ineq : (k : ℚ) * ((M + 3).factorial : ℚ) ≤ ((M + k + 3).factorial : ℚ) := by
      have hnat : k * (M + 3).factorial ≤ (M + k + 3).factorial := by
        have hstep : M + k + 3 = (M + k + 2) + 1 := by omega
        rw [hstep, Nat.factorial_succ]
        exact Nat.mul_le_mul (by omega : k ≤ M + k + 2 + 1)
          (Nat.factorial_le (by omega : M + 3 ≤ M + k + 2))
      exact_mod_cast hnat
    have habs : |(p : ℚ) * β| ≤ 1 / ((M + 3).factorial : ℚ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
      have h1 : (p : ℚ) * |β| ≤ (k : ℚ) * (1 / ((M + k + 3).factorial : ℚ)) :=
        mul_le_mul (by exact_mod_cast hp) hβ_lt.le (abs_nonneg β) (Nat.cast_nonneg k)
      refine h1.trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      exact hfac_ineq
    exact factorialDomPos_eq_empty_and_lt_neg_of_abs_le habs

/-! ### Strict Two-Sided Block Order on `ℚ` and Concrete Witnesses -/

/-- Strict two-sided block partial order $q_1 \prec q_2$ on $\mathbb{Q}$: all four support sets
$\mathrm{dom}^-(q_1)$, $\mathrm{dom}^+(q_1)$, $\mathrm{dom}^-(q_2)$, $\mathrm{dom}^+(q_2)$ are
nonempty and $\max \mathrm{dom}^-(q_2) < \min \mathrm{dom}^-(q_1) < \max \mathrm{dom}^+(q_1) <
\min \mathrm{dom}^+(q_2)$. -/
def factorialPrec (q₁ q₂ : ℚ) : Prop :=
  ∃ (hn₁ : q₁.factorialDomNeg.Nonempty) (hp₁ : q₁.factorialDomPos.Nonempty)
    (hn₂ : q₂.factorialDomNeg.Nonempty) (hp₂ : q₂.factorialDomPos.Nonempty),
    q₂.factorialDomNeg.max' hn₂ < q₁.factorialDomNeg.min' hn₁ ∧
      q₁.factorialDomNeg.min' hn₁ < q₁.factorialDomPos.max' hp₁ ∧
      q₁.factorialDomPos.max' hp₁ < q₂.factorialDomPos.min' hp₂

/-- Explicit existential definition of `Rat.factorialPrec`. -/
lemma factorialPrec_def (q₁ q₂ : ℚ) :
    factorialPrec q₁ q₂ =
      ∃ (hn₁ : q₁.factorialDomNeg.Nonempty) (hp₁ : q₁.factorialDomPos.Nonempty)
        (hn₂ : q₂.factorialDomNeg.Nonempty) (hp₂ : q₂.factorialDomPos.Nonempty),
        q₂.factorialDomNeg.max' hn₂ < q₁.factorialDomNeg.min' hn₁ ∧
          q₁.factorialDomNeg.min' hn₁ < q₁.factorialDomPos.max' hp₁ ∧
          q₁.factorialDomPos.max' hp₁ < q₂.factorialDomPos.min' hp₂ := by rfl

/-- Three-link extremal characterization of `Rat.factorialPrec`. -/
lemma factorialPrec_iff_max'_lt_min' {q₁ q₂ : ℚ} :
    factorialPrec q₁ q₂ ↔
      ∃ (hn₁ : q₁.factorialDomNeg.Nonempty) (hp₁ : q₁.factorialDomPos.Nonempty)
        (hn₂ : q₂.factorialDomNeg.Nonempty) (hp₂ : q₂.factorialDomPos.Nonempty),
        q₂.factorialDomNeg.max' hn₂ < q₁.factorialDomNeg.min' hn₁ ∧
          q₁.factorialDomNeg.min' hn₁ < q₁.factorialDomPos.max' hp₁ ∧
          q₁.factorialDomPos.max' hp₁ < q₂.factorialDomPos.min' hp₂ := Iff.rfl

/-- Elementwise characterization of `Rat.factorialPrec`. -/
@[grind =] theorem factorialPrec_iff {q₁ q₂ : ℚ} :
    factorialPrec q₁ q₂ ↔
      q₁.factorialDomNeg.Nonempty ∧ q₁.factorialDomPos.Nonempty ∧
        q₂.factorialDomNeg.Nonempty ∧ q₂.factorialDomPos.Nonempty ∧
        (∀ a ∈ q₂.factorialDomNeg, ∀ b ∈ q₁.factorialDomNeg, a < b) ∧
        (∀ a ∈ q₁.factorialDomPos, ∀ b ∈ q₂.factorialDomPos, a < b) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨hn₁, hp₁, hn₂, hp₂, hneg, _, hpos⟩
    rw [Finset.max'_lt_iff] at hneg hpos
    exact ⟨hn₁, hp₁, hn₂, hp₂,
      fun a ha b hb ↦ (hneg a ha).trans_le (Finset.min'_le _ b hb),
      fun a ha b hb ↦ (hpos a ha).trans_le (Finset.min'_le _ b hb)⟩
  · rintro ⟨hn₁, hp₁, hn₂, hp₂, hneg, hpos⟩
    have hmid : q₁.factorialDomNeg.min' hn₁ < q₁.factorialDomPos.max' hp₁ := by
      have h1 := (mem_factorialDomNeg.mp (Finset.min'_mem _ hn₁)).2
      have h2 := (mem_factorialDomPos.mp (Finset.max'_mem _ hp₁)).2
      omega
    refine ⟨hn₁, hp₁, hn₂, hp₂, ?_, hmid, ?_⟩
    · rw [Finset.max'_lt_iff]; intro a ha; rw [Finset.lt_min'_iff]; exact hneg a ha
    · rw [Finset.max'_lt_iff]; intro a ha; rw [Finset.lt_min'_iff]; exact hpos a ha

private lemma factorialDigits_symm_pair {k : ℕ} (hk : 1 ≤ k) :
    (factorialBasis (-(k : ℤ)) + factorialBasis (k : ℤ)).factorialDigits =
      Finsupp.single (-(k : ℤ)) 1 + Finsupp.single (k : ℤ) 1 := by
  refine factorialDigits_of_isFactorialDigits (isFactorialDigits_add_of_le fun t ↦ ?_) ?_
  · by_cases h1 : t = -(k : ℤ)
    · subst h1; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega)]; omega
    · by_cases h2 : t = (k : ℤ)
      · subst h2; rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same]; omega
      · simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2]
  · simp [factorialDigitsEval_add, factorialDigitsEval_single]

private lemma factorialDomNeg_symm_pair {k : ℕ} (hk : 1 ≤ k) :
    (factorialBasis (-(k : ℤ)) + factorialBasis (k : ℤ)).factorialDomNeg = {-(k : ℤ)} := by
  ext t; simp only [mem_factorialDomNeg, mem_factorialDom, factorialDigits_symm_pair hk,
    FunLike.coe_add, Pi.add_apply, mem_singleton]
  by_cases h1 : t = -(k : ℤ)
  · subst h1; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega)]; omega
  · by_cases h2 : t = (k : ℤ)
    · subst h2; rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, h1]

private lemma factorialDomPos_symm_pair {k : ℕ} (hk : 1 ≤ k) :
    (factorialBasis (-(k : ℤ)) + factorialBasis (k : ℤ)).factorialDomPos = {(k : ℤ)} := by
  ext t; simp only [mem_factorialDomPos, mem_factorialDom, factorialDigits_symm_pair hk,
    FunLike.coe_add, Pi.add_apply, mem_singleton]
  by_cases h1 : t = -(k : ℤ)
  · subst h1; rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega)]; omega
  · by_cases h2 : t = (k : ℤ)
    · subst h2; rw [Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_same]; omega
    · simp [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, h2]

private lemma one_div_two_eq_symm_pair :
    (1 / 2 : ℚ) = factorialBasis (-((1 : ℕ) : ℤ)) + factorialBasis ((1 : ℕ) : ℤ) := by
  rw [factorialBasis_neg_natCast_of_pos (le_refl 1), factorialBasis_natCast_of_pos (le_refl 1)]
  norm_num

private lemma neg_eleven_div_six_eq_symm_pair :
    (-11 / 6 : ℚ) = factorialBasis (-((2 : ℕ) : ℤ)) + factorialBasis ((2 : ℕ) : ℤ) := by
  rw [factorialBasis_neg_natCast_of_pos (by omega), factorialBasis_natCast_of_pos (by omega)]
  norm_num [Nat.factorial]

/-- The negative factorial support of $1 / 2 = b_{-1} + b_1$ is $\{-1\}$. -/
lemma factorialDomNeg_one_div_two : (1 / 2 : ℚ).factorialDomNeg = {-1} := by
  rw [one_div_two_eq_symm_pair]; simpa using factorialDomNeg_symm_pair (le_refl 1)

/-- The positive factorial support of $1 / 2 = b_{-1} + b_1$ is $\{1\}$. -/
lemma factorialDomPos_one_div_two : (1 / 2 : ℚ).factorialDomPos = {1} := by
  rw [one_div_two_eq_symm_pair]; simpa using factorialDomPos_symm_pair (le_refl 1)

/-- The negative factorial support of $-11 / 6 = b_{-2} + b_2$ is $\{-2\}$. -/
lemma factorialDomNeg_neg_eleven_div_six : (-11 / 6 : ℚ).factorialDomNeg = {-2} := by
  rw [neg_eleven_div_six_eq_symm_pair]; simpa using factorialDomNeg_symm_pair (by omega : 1 ≤ 2)

/-- The positive factorial support of $-11 / 6 = b_{-2} + b_2$ is $\{2\}$. -/
lemma factorialDomPos_neg_eleven_div_six : (-11 / 6 : ℚ).factorialDomPos = {2} := by
  rw [neg_eleven_div_six_eq_symm_pair]; simpa using factorialDomPos_symm_pair (by omega : 1 ≤ 2)

/-- Concrete witness $(1 / 2) \prec (-11 / 6)$ for `Rat.factorialPrec`. -/
theorem factorialPrec_one_div_two_neg_eleven_div_six : factorialPrec (1 / 2) (-11 / 6) := by
  rw [factorialPrec_iff, factorialDomNeg_one_div_two, factorialDomPos_one_div_two,
    factorialDomNeg_neg_eleven_div_six, factorialDomPos_neg_eleven_div_six]
  simp

/-- Non-vacuity witness: there exist $q_1, q_2 \in \mathbb{Q}$ with $q_1 \prec q_2$. -/
theorem exists_factorialPrec : ∃ q₁ q₂ : ℚ, factorialPrec q₁ q₂ :=
  ⟨1 / 2, -11 / 6, factorialPrec_one_div_two_neg_eleven_div_six⟩

/-- Concrete non-tautology witness $(-11 / 6) \not\prec (1 / 2)$. -/
theorem not_factorialPrec_neg_eleven_div_six_one_div_two :
    ¬ factorialPrec (-11 / 6) (1 / 2) := by
  rw [factorialPrec_iff, factorialDomNeg_one_div_two, factorialDomNeg_neg_eleven_div_six]
  simp

/-- For every $q \in \mathbb{Q}$, $0 \not\prec q$. -/
@[simp, grind .] lemma not_factorialPrec_zero_left (q : ℚ) : ¬ factorialPrec 0 q := by
  simp [factorialPrec_iff]

/-- For every $q \in \mathbb{Q}$, $q \not\prec 0$. -/
@[simp, grind .] lemma not_factorialPrec_zero_right (q : ℚ) : ¬ factorialPrec q 0 := by
  simp [factorialPrec_iff]

/-- Non-tautology witness: there exist $q_1, q_2 \in \mathbb{Q}$ with $q_1 \not\prec q_2$. -/
theorem exists_not_factorialPrec : ∃ q₁ q₂ : ℚ, ¬ factorialPrec q₁ q₂ :=
  ⟨-11 / 6, 1 / 2, not_factorialPrec_neg_eleven_div_six_one_div_two⟩

/-! ### Strict Partial Order, Disjointness, and Block-Sum Preservation -/

/-- The relation `Rat.factorialPrec` is irreflexive on $\mathbb{Q}$. -/
theorem factorialPrec_irrefl (q : ℚ) : ¬ factorialPrec q q := by
  rw [factorialPrec_iff]
  rintro ⟨⟨a, ha⟩, _, _, _, hneg, _⟩
  exact lt_irrefl a (hneg a ha a ha)

/-- The relation `Rat.factorialPrec` is transitive on $\mathbb{Q}$. -/
theorem factorialPrec_trans {q₁ q₂ q₃ : ℚ}
    (h₁₂ : factorialPrec q₁ q₂) (h₂₃ : factorialPrec q₂ q₃) : factorialPrec q₁ q₃ := by
  rw [factorialPrec_iff] at h₁₂ h₂₃ ⊢
  rcases h₁₂ with ⟨hn₁, hp₁, ⟨c_neg, hc_neg⟩, ⟨c_pos, hc_pos⟩, hneg₁₂, hpos₁₂⟩
  rcases h₂₃ with ⟨_, _, hn₃, hp₃, hneg₂₃, hpos₂₃⟩
  exact ⟨hn₁, hp₁, hn₃, hp₃,
    fun a ha b hb ↦ (hneg₂₃ a ha c_neg hc_neg).trans (hneg₁₂ c_neg hc_neg b hb),
    fun a ha b hb ↦ (hpos₁₂ a ha c_pos hc_pos).trans (hpos₂₃ c_pos hc_pos b hb)⟩

/-- `Std.Irrefl` instance for `Rat.factorialPrec`. -/
instance instIrreflFactorialPrec : Std.Irrefl factorialPrec := ⟨factorialPrec_irrefl⟩

/-- `IsTrans` instance for `Rat.factorialPrec` on $\mathbb{Q}$. -/
instance instIsTransFactorialPrec : IsTrans ℚ factorialPrec :=
  ⟨fun _ _ _ ↦ factorialPrec_trans⟩

/-- The relation `Rat.factorialPrec` is asymmetric on $\mathbb{Q}$. -/
theorem factorialPrec_asymm {q₁ q₂ : ℚ} (h : factorialPrec q₁ q₂) : ¬ factorialPrec q₂ q₁ :=
  asymm h

/-- `IsStrictOrder` instance for `Rat.factorialPrec` on $\mathbb{Q}$. -/
instance instIsStrictOrderFactorialPrec : IsStrictOrder ℚ factorialPrec where

/-- Whenever $q_1 \prec q_2$, the full supports $\mathrm{dom}(q_1)$ and $\mathrm{dom}(q_2)$ are
disjoint. -/
theorem disjoint_factorialDom_of_factorialPrec {q₁ q₂ : ℚ} (h : factorialPrec q₁ q₂) :
    Disjoint q₁.factorialDom q₂.factorialDom := by
  rw [factorialPrec_iff] at h
  rcases h with ⟨_, _, _, _, hneg, hpos⟩
  rw [factorialDom_eq_union q₁, factorialDom_eq_union q₂]
  refine Finset.disjoint_left.mpr fun t ht₁ ht₂ ↦ ?_
  simp only [mem_union] at ht₁ ht₂
  rcases ht₁ with h1 | h1 <;> rcases ht₂ with h2 | h2
  · exact lt_irrefl t (hneg t h2 t h1)
  · rw [mem_factorialDomNeg] at h1; rw [mem_factorialDomPos] at h2; omega
  · rw [mem_factorialDomPos] at h1; rw [mem_factorialDomNeg] at h2; omega
  · exact lt_irrefl t (hpos t h1 t h2)

/-- If $q_1 \prec q_2$, then $\mathrm{dom}^-(q_1 + q_2)$ is nonempty. -/
theorem factorialDomNeg_add_nonempty_of_factorialPrec {q₁ q₂ : ℚ} (h : factorialPrec q₁ q₂) :
    (q₁ + q₂).factorialDomNeg.Nonempty := by
  rw [factorialDomNeg_add_of_disjoint (disjoint_factorialDom_of_factorialPrec h)]
  exact (factorialPrec_iff.mp h).1.mono subset_union_left

/-- If $q_1 \prec q_2$, then $\mathrm{dom}^+(q_1 + q_2)$ is nonempty. -/
theorem factorialDomPos_add_nonempty_of_factorialPrec {q₁ q₂ : ℚ} (h : factorialPrec q₁ q₂) :
    (q₁ + q₂).factorialDomPos.Nonempty := by
  rw [factorialDomPos_add_of_disjoint (disjoint_factorialDom_of_factorialPrec h)]
  exact (factorialPrec_iff.mp h).2.1.mono subset_union_left

/-- If $q_1 \prec q_2$, then $\min \mathrm{dom}^-(q_1 + q_2) = \min \mathrm{dom}^-(q_2)$. -/
theorem min'_factorialDomNeg_add_of_factorialPrec {q₁ q₂ : ℚ} (h : factorialPrec q₁ q₂)
    (hn : (q₁ + q₂).factorialDomNeg.Nonempty) (hn₂ : q₂.factorialDomNeg.Nonempty) :
    (q₁ + q₂).factorialDomNeg.min' hn = q₂.factorialDomNeg.min' hn₂ := by
  rcases factorialPrec_iff_max'_lt_min'.mp h with ⟨hn₁, _, _, _, hlt, _, _⟩
  simp_rw [factorialDomNeg_add_of_disjoint (disjoint_factorialDom_of_factorialPrec h)]
  exact (Finset.min'_union hn₁ hn₂).trans (min_eq_right
    ((Finset.min'_le _ _ (Finset.max'_mem _ hn₂)).trans_lt hlt).le)

/-- If $q_1 \prec q_2$, then $\max \mathrm{dom}^-(q_1 + q_2) = \max \mathrm{dom}^-(q_1)$. -/
theorem max'_factorialDomNeg_add_of_factorialPrec {q₁ q₂ : ℚ} (h : factorialPrec q₁ q₂)
    (hn : (q₁ + q₂).factorialDomNeg.Nonempty) (hn₁ : q₁.factorialDomNeg.Nonempty) :
    (q₁ + q₂).factorialDomNeg.max' hn = q₁.factorialDomNeg.max' hn₁ := by
  rcases factorialPrec_iff_max'_lt_min'.mp h with ⟨_, _, hn₂, _, hlt, _, _⟩
  simp_rw [factorialDomNeg_add_of_disjoint (disjoint_factorialDom_of_factorialPrec h)]
  exact (Finset.max'_union hn₁ hn₂).trans (max_eq_left
    (hlt.trans_le (Finset.le_max' _ _ (Finset.min'_mem _ hn₁))).le)

/-- If $q_1 \prec q_2$, then $\min \mathrm{dom}^+(q_1 + q_2) = \min \mathrm{dom}^+(q_1)$. -/
theorem min'_factorialDomPos_add_of_factorialPrec {q₁ q₂ : ℚ} (h : factorialPrec q₁ q₂)
    (hp : (q₁ + q₂).factorialDomPos.Nonempty) (hp₁ : q₁.factorialDomPos.Nonempty) :
    (q₁ + q₂).factorialDomPos.min' hp = q₁.factorialDomPos.min' hp₁ := by
  rcases factorialPrec_iff_max'_lt_min'.mp h with ⟨_, _, _, hp₂, _, _, hlt⟩
  simp_rw [factorialDomPos_add_of_disjoint (disjoint_factorialDom_of_factorialPrec h)]
  exact (Finset.min'_union hp₁ hp₂).trans (min_eq_left
    ((Finset.min'_le _ _ (Finset.max'_mem _ hp₁)).trans_lt hlt).le)

/-- If $q_1 \prec q_2$, then $\max \mathrm{dom}^+(q_1 + q_2) = \max \mathrm{dom}^+(q_2)$. -/
theorem max'_factorialDomPos_add_of_factorialPrec {q₁ q₂ : ℚ} (h : factorialPrec q₁ q₂)
    (hp : (q₁ + q₂).factorialDomPos.Nonempty) (hp₂ : q₂.factorialDomPos.Nonempty) :
    (q₁ + q₂).factorialDomPos.max' hp = q₂.factorialDomPos.max' hp₂ := by
  rcases factorialPrec_iff_max'_lt_min'.mp h with ⟨_, hp₁, _, _, _, _, hlt⟩
  simp_rw [factorialDomPos_add_of_disjoint (disjoint_factorialDom_of_factorialPrec h)]
  exact (Finset.max'_union hp₁ hp₂).trans (max_eq_right
    (hlt.trans_le (Finset.le_max' _ _ (Finset.min'_mem _ hp₂))).le)

/-- If $q_0 \prec q_1$ and $q_1 \prec q_2$, then $q_0 \prec q_1 + q_2$. -/
theorem factorialPrec_add_right {q₀ q₁ q₂ : ℚ}
    (h₀₁ : factorialPrec q₀ q₁) (h₁₂ : factorialPrec q₁ q₂) : factorialPrec q₀ (q₁ + q₂) := by
  have h₀₂ := factorialPrec_trans h₀₁ h₁₂
  have hd := disjoint_factorialDom_of_factorialPrec h₁₂
  rw [factorialPrec_iff] at h₀₁ h₀₂ ⊢
  refine ⟨h₀₁.1, h₀₁.2.1, factorialDomNeg_add_nonempty_of_factorialPrec h₁₂,
    factorialDomPos_add_nonempty_of_factorialPrec h₁₂, ?_, ?_⟩
  · intro a ha b hb
    rw [factorialDomNeg_add_of_disjoint hd, mem_union] at ha
    exact ha.elim (fun ha₁ ↦ h₀₁.2.2.2.2.1 a ha₁ b hb) (fun ha₂ ↦ h₀₂.2.2.2.2.1 a ha₂ b hb)
  · intro a ha b hb
    rw [factorialDomPos_add_of_disjoint hd, mem_union] at hb
    exact hb.elim (fun hb₁ ↦ h₀₁.2.2.2.2.2 a ha b hb₁) (fun hb₂ ↦ h₀₂.2.2.2.2.2 a ha b hb₂)

/-- If $q_1 \prec q_2$ and $q_2 \prec q_3$, then $q_1 + q_2 \prec q_3$. -/
theorem factorialPrec_add_left {q₁ q₂ q₃ : ℚ}
    (h₁₂ : factorialPrec q₁ q₂) (h₂₃ : factorialPrec q₂ q₃) : factorialPrec (q₁ + q₂) q₃ := by
  have h₁₃ := factorialPrec_trans h₁₂ h₂₃
  have hd := disjoint_factorialDom_of_factorialPrec h₁₂
  rw [factorialPrec_iff] at h₁₃ h₂₃ ⊢
  refine ⟨factorialDomNeg_add_nonempty_of_factorialPrec h₁₂,
    factorialDomPos_add_nonempty_of_factorialPrec h₁₂, h₂₃.2.2.1, h₂₃.2.2.2.1, ?_, ?_⟩
  · intro a ha b hb
    rw [factorialDomNeg_add_of_disjoint hd, mem_union] at hb
    exact hb.elim (fun hb₁ ↦ h₁₃.2.2.2.2.1 a ha b hb₁) (fun hb₂ ↦ h₂₃.2.2.2.2.1 a ha b hb₂)
  · intro a ha b hb
    rw [factorialDomPos_add_of_disjoint hd, mem_union] at ha
    exact ha.elim (fun ha₁ ↦ h₁₃.2.2.2.2.2 a ha₁ b hb) (fun ha₂ ↦ h₂₃.2.2.2.2.2 a ha₂ b hb)

section LinearOrderedSums

variable {ι : Type*} [LinearOrder ι]
private lemma pairwiseDisjoint_of_factorialPrec {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, ∀ j ∈ s, i < j → factorialPrec (f i) (f j)) :
    (s : Set ι).PairwiseDisjoint fun i ↦ (f i).factorialDom := by
  intro i hi j hj hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact disjoint_factorialDom_of_factorialPrec (hf i hi j hj hlt)
  · exact (disjoint_factorialDom_of_factorialPrec (hf j hj i hi hgt)).symm

/-- Nonemptiness of $\mathrm{dom}^-\!\left(\sum_{i \in s} f(i)\right)$ for a strictly ordered
finite block family whenever some $i_0 \in s$ has nonempty $\mathrm{dom}^-(f(i_0))$. -/
theorem factorialDomNeg_sum_nonempty_of_factorialPrec {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, ∀ j ∈ s, i < j → factorialPrec (f i) (f j))
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hn : (f i₀).factorialDomNeg.Nonempty) :
    (∑ i ∈ s, f i).factorialDomNeg.Nonempty := by
  rw [factorialDomNeg_sum_of_pairwiseDisjoint (pairwiseDisjoint_of_factorialPrec hf)]
  rcases hn with ⟨t, ht⟩
  exact ⟨t, Finset.mem_biUnion.mpr ⟨i₀, hi₀, ht⟩⟩

/-- Nonemptiness of $\mathrm{dom}^+\!\left(\sum_{i \in s} f(i)\right)$ for a strictly ordered
finite block family whenever some $i_0 \in s$ has nonempty $\mathrm{dom}^+(f(i_0))$. -/
theorem factorialDomPos_sum_nonempty_of_factorialPrec {s : Finset ι} {f : ι → ℚ}
    (hf : ∀ i ∈ s, ∀ j ∈ s, i < j → factorialPrec (f i) (f j))
    {i₀ : ι} (hi₀ : i₀ ∈ s) (hp : (f i₀).factorialDomPos.Nonempty) :
    (∑ i ∈ s, f i).factorialDomPos.Nonempty := by
  rw [factorialDomPos_sum_of_pairwiseDisjoint (pairwiseDisjoint_of_factorialPrec hf)]
  rcases hp with ⟨t, ht⟩
  exact ⟨t, Finset.mem_biUnion.mpr ⟨i₀, hi₀, ht⟩⟩

/-- For nonempty $s$ with $f$ strictly `Rat.factorialPrec`-monotone on $s$ and nonempty
$\mathrm{dom}^-(f(\max s))$,
$\min \mathrm{dom}^-(\sum_{i \in s} f(i)) = \min \mathrm{dom}^-(f(\max s))$. -/
theorem min'_factorialDomNeg_sum_of_factorialPrec {s : Finset ι} (hs : s.Nonempty) {f : ι → ℚ}
    (hf : ∀ i ∈ s, ∀ j ∈ s, i < j → factorialPrec (f i) (f j))
    (hn_max : (f (s.max' hs)).factorialDomNeg.Nonempty)
    (hn_sum : (∑ i ∈ s, f i).factorialDomNeg.Nonempty) :
    (∑ i ∈ s, f i).factorialDomNeg.min' hn_sum = (f (s.max' hs)).factorialDomNeg.min' hn_max := by
  have hdom := factorialDomNeg_sum_of_pairwiseDisjoint (pairwiseDisjoint_of_factorialPrec hf)
  refine le_antisymm ?_ (Finset.le_min' _ _ _ fun t ht ↦ ?_)
  · exact Finset.min'_le _ _
      (hdom ▸ Finset.mem_biUnion.mpr ⟨s.max' hs, Finset.max'_mem s hs, Finset.min'_mem _ hn_max⟩)
  · rw [hdom, Finset.mem_biUnion] at ht
    rcases ht with ⟨i, hi, hti⟩
    rcases eq_or_lt_of_le (Finset.le_max' s i hi) with heq | hlt
    · exact Finset.min'_le _ t (heq ▸ hti)
    · have hprec := factorialPrec_iff.mp (hf i hi (s.max' hs) (Finset.max'_mem s hs) hlt)
      exact (hprec.2.2.2.2.1 _ (Finset.min'_mem _ hn_max) t hti).le

/-- For nonempty $s$ with $f$ strictly `Rat.factorialPrec`-monotone on $s$ and nonempty
$\mathrm{dom}^-(f(\min s))$,
$\max \mathrm{dom}^-(\sum_{i \in s} f(i)) = \max \mathrm{dom}^-(f(\min s))$. -/
theorem max'_factorialDomNeg_sum_of_factorialPrec {s : Finset ι} (hs : s.Nonempty) {f : ι → ℚ}
    (hf : ∀ i ∈ s, ∀ j ∈ s, i < j → factorialPrec (f i) (f j))
    (hn_min : (f (s.min' hs)).factorialDomNeg.Nonempty)
    (hn_sum : (∑ i ∈ s, f i).factorialDomNeg.Nonempty) :
    (∑ i ∈ s, f i).factorialDomNeg.max' hn_sum = (f (s.min' hs)).factorialDomNeg.max' hn_min := by
  have hdom := factorialDomNeg_sum_of_pairwiseDisjoint (pairwiseDisjoint_of_factorialPrec hf)
  refine le_antisymm (Finset.max'_le _ _ _ fun t ht ↦ ?_) ?_
  · rw [hdom, Finset.mem_biUnion] at ht
    rcases ht with ⟨i, hi, hti⟩
    rcases eq_or_lt_of_le (Finset.min'_le s i hi) with hmin_eq | hlt
    · exact Finset.le_max' _ t (hmin_eq.symm ▸ hti)
    · have hprec := factorialPrec_iff.mp (hf (s.min' hs) (Finset.min'_mem s hs) i hi hlt)
      exact (hprec.2.2.2.2.1 t hti _ (Finset.max'_mem _ hn_min)).le
  · exact Finset.le_max' _ _
      (hdom ▸ Finset.mem_biUnion.mpr ⟨s.min' hs, Finset.min'_mem s hs, Finset.max'_mem _ hn_min⟩)

/-- For nonempty $s$ with $f$ strictly `Rat.factorialPrec`-monotone on $s$ and nonempty
$\mathrm{dom}^+(f(\min s))$,
$\min \mathrm{dom}^+(\sum_{i \in s} f(i)) = \min \mathrm{dom}^+(f(\min s))$. -/
theorem min'_factorialDomPos_sum_of_factorialPrec {s : Finset ι} (hs : s.Nonempty) {f : ι → ℚ}
    (hf : ∀ i ∈ s, ∀ j ∈ s, i < j → factorialPrec (f i) (f j))
    (hp_min : (f (s.min' hs)).factorialDomPos.Nonempty)
    (hp_sum : (∑ i ∈ s, f i).factorialDomPos.Nonempty) :
    (∑ i ∈ s, f i).factorialDomPos.min' hp_sum = (f (s.min' hs)).factorialDomPos.min' hp_min := by
  have hdom := factorialDomPos_sum_of_pairwiseDisjoint (pairwiseDisjoint_of_factorialPrec hf)
  refine le_antisymm ?_ (Finset.le_min' _ _ _ fun t ht ↦ ?_)
  · exact Finset.min'_le _ _
      (hdom ▸ Finset.mem_biUnion.mpr ⟨s.min' hs, Finset.min'_mem s hs, Finset.min'_mem _ hp_min⟩)
  · rw [hdom, Finset.mem_biUnion] at ht
    rcases ht with ⟨i, hi, hti⟩
    rcases eq_or_lt_of_le (Finset.min'_le s i hi) with hmin_eq | hlt
    · exact Finset.min'_le _ t (hmin_eq.symm ▸ hti)
    · have hprec := factorialPrec_iff.mp (hf (s.min' hs) (Finset.min'_mem s hs) i hi hlt)
      exact (hprec.2.2.2.2.2 _ (Finset.min'_mem _ hp_min) t hti).le

/-- For nonempty $s$ with $f$ strictly `Rat.factorialPrec`-monotone on $s$ and nonempty
$\mathrm{dom}^+(f(\max s))$,
$\max \mathrm{dom}^+(\sum_{i \in s} f(i)) = \max \mathrm{dom}^+(f(\max s))$. -/
theorem max'_factorialDomPos_sum_of_factorialPrec {s : Finset ι} (hs : s.Nonempty) {f : ι → ℚ}
    (hf : ∀ i ∈ s, ∀ j ∈ s, i < j → factorialPrec (f i) (f j))
    (hp_max : (f (s.max' hs)).factorialDomPos.Nonempty)
    (hp_sum : (∑ i ∈ s, f i).factorialDomPos.Nonempty) :
    (∑ i ∈ s, f i).factorialDomPos.max' hp_sum = (f (s.max' hs)).factorialDomPos.max' hp_max := by
  have hdom := factorialDomPos_sum_of_pairwiseDisjoint (pairwiseDisjoint_of_factorialPrec hf)
  refine le_antisymm (Finset.max'_le _ _ _ fun t ht ↦ ?_) ?_
  · rw [hdom, Finset.mem_biUnion] at ht
    rcases ht with ⟨i, hi, hti⟩
    rcases eq_or_lt_of_le (Finset.le_max' s i hi) with heq | hlt
    · exact Finset.le_max' _ t (heq ▸ hti)
    · have hprec := factorialPrec_iff.mp (hf i hi (s.max' hs) (Finset.max'_mem s hs) hlt)
      exact (hprec.2.2.2.2.2 t hti _ (Finset.max'_mem _ hp_max)).le
  · exact Finset.le_max' _ _
      (hdom ▸ Finset.mem_biUnion.mpr ⟨s.max' hs, Finset.max'_mem s hs, Finset.max'_mem _ hp_max⟩)

/-- Block-to-block comparison: if $\max s_1 < \min s_2$ and $f$ is strictly `Rat.factorialPrec`
monotone on $s_1 \cup s_2$, then $\sum_{i \in s_1} f(i) \prec \sum_{j \in s_2} f(j)$. -/
theorem factorialPrec_sum_of_max'_lt_min' {s₁ s₂ : Finset ι}
    (hs₁ : s₁.Nonempty) (hs₂ : s₂.Nonempty) (hlt : s₁.max' hs₁ < s₂.min' hs₂) {f : ι → ℚ}
    (hf : ∀ i ∈ s₁ ∪ s₂, ∀ j ∈ s₁ ∪ s₂, i < j → factorialPrec (f i) (f j)) :
    factorialPrec (∑ i ∈ s₁, f i) (∑ j ∈ s₂, f j) := by
  have hf₁ : ∀ i ∈ s₁, ∀ j ∈ s₁, i < j → factorialPrec (f i) (f j) :=
    fun i hi j hj h ↦ hf i (mem_union_left _ hi) j (mem_union_left _ hj) h
  have hf₂ : ∀ i ∈ s₂, ∀ j ∈ s₂, i < j → factorialPrec (f i) (f j) :=
    fun i hi j hj h ↦ hf i (mem_union_right _ hi) j (mem_union_right _ hj) h
  have hmid_prec := hf (s₁.max' hs₁) (mem_union_left _ (Finset.max'_mem s₁ hs₁))
    (s₂.min' hs₂) (mem_union_right _ (Finset.min'_mem s₂ hs₂)) hlt
  rcases factorialPrec_iff_max'_lt_min'.mp hmid_prec with
    ⟨hn₁_max, hp₁_max, hn₂_min, hp₂_min, hneg_lt, _, hpos_lt⟩
  have hn₁ := factorialDomNeg_sum_nonempty_of_factorialPrec hf₁ (Finset.max'_mem s₁ hs₁) hn₁_max
  have hp₁ := factorialDomPos_sum_nonempty_of_factorialPrec hf₁ (Finset.max'_mem s₁ hs₁) hp₁_max
  have hn₂ := factorialDomNeg_sum_nonempty_of_factorialPrec hf₂ (Finset.min'_mem s₂ hs₂) hn₂_min
  have hp₂ := factorialDomPos_sum_nonempty_of_factorialPrec hf₂ (Finset.min'_mem s₂ hs₂) hp₂_min
  refine factorialPrec_iff_max'_lt_min'.mpr ⟨hn₁, hp₁, hn₂, hp₂, ?_, ?_, ?_⟩
  · rwa [max'_factorialDomNeg_sum_of_factorialPrec hs₂ hf₂ hn₂_min hn₂,
      min'_factorialDomNeg_sum_of_factorialPrec hs₁ hf₁ hn₁_max hn₁]
  · have h1 := (mem_factorialDomNeg.mp (Finset.min'_mem _ hn₁)).2
    have h2 := (mem_factorialDomPos.mp (Finset.max'_mem _ hp₁)).2
    omega
  · rwa [max'_factorialDomPos_sum_of_factorialPrec hs₁ hf₁ hp₁_max hp₁,
      min'_factorialDomPos_sum_of_factorialPrec hs₂ hf₂ hp₂_min hp₂]

end LinearOrderedSums

/-- One-step criterion on $\mathbb{N}$: if $f(n) \prec f(n + 1)$ for all $n \in \mathbb{N}$, then
$f(i) \prec f(j)$ whenever $i < j$. -/
theorem factorialPrec_of_lt_of_succ {f : ℕ → ℚ}
    (hf : ∀ n : ℕ, factorialPrec (f n) (f (n + 1))) {i j : ℕ} (hij : i < j) :
    factorialPrec (f i) (f j) :=
  Nat.rel_of_forall_rel_succ_of_lt factorialPrec hf hij

end Rat

end
