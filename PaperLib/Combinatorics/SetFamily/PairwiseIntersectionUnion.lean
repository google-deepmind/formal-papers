module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Union
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cauchy–Bunyakovsky–Schwarz and Second-Order Bonferroni Set-Union Lower Bounds

This module develops incidence double counting, Cauchy–Bunyakovsky–Schwarz union lower bounds,
and second-order Bonferroni (linear inclusion–exclusion) union lower bounds for arbitrary finite
indexed families `A : ι → Finset α` over `s : Finset ι`:

1. **Incidence double-counting identities**: for the element multiplicity
   `d(x) := (s.filter (fun i ↦ x ∈ A i)).card`, the first moment sums to `∑ i ∈ s, (A i).card`,
   the second moment sums to `∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).card`, the falling factorial moment
   `d(x) * (d(x) - 1)` sums to `∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card`, and under
   `[LinearOrder ι]` this off-diagonal sum equals
   `2 * ∑ i ∈ s, ∑ j ∈ s.filter (· < i), (A i ∩ A j).card`.
2. **Cauchy–Bunyakovsky–Schwarz union bounds and equality rigidity**:
   `(∑ i ∈ s, (A i).card) ^ 2 ≤ (s.biUnion A).card * ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).card` in `ℕ`
   and `ℝ`, with equality iff `x ↦ (s.filter (fun i ↦ x ∈ A i)).card` is constant on
   `s.biUnion A`. When `∀ i ∈ s, a ≤ (A i).card` and pairwise intersections satisfy
   `(A i ∩ A j).card ≤ b` (`i ≠ j`), this yields the chain of sharp quotient lower bounds:
   `S ^ 2 / (S + (n ^ 2 - n) * b)`, `n * a ^ 2 / (a + (n - 1) * b)`,
   `n * a ^ 2 / (a + n * b)`, and `(a ^ 2 / b) * (1 - a / (n * b))` — holding for all real
   `0 ≤ a` and `0 < b` without requiring `b ≤ a`.
3. **Second-order Bonferroni bounds and equality rigidity**: the pointwise inequality
   `2 * d ≤ 2 + d * (d - 1)` (`1 ≤ d`) gives the order-free `ℕ` and `ℝ` lower bounds
   `2 * ∑ i ∈ s, (A i).card ≤ 2 * (s.biUnion A).card + ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card`
   (exact iff every element of `s.biUnion A` lies in at most two sets `A i`), the ordered
   `[LinearOrder ι]` forms in `ℕ`, `ℤ`, and `ℝ`, and the uniform pairwise-intersection corollaries
   involving `s.card.choose 2`.
4. **Sharpness, equality, and non-vacuity witnesses**: triangle family achieving simultaneous
   equality in Cauchy–Schwarz and second-order Bonferroni, a pairwise-distinct family with `a < b`
   (`a = 1, b = 2`), disjoint-family (`b = 0`) equality characterizations, a sharpness
   counterexample showing `0 ≤ a` cannot be dropped, and a triple-intersection strict witness.

## Main declarations

- `Finset.sum_card_filter_mem_biUnion`, `Finset.sum_sq_card_filter_mem_biUnion`,
  `Finset.sum_sum_card_inter_eq_sum_add_sum_erase`, `Finset.sum_card_filter_mul_pred_mem_biUnion`,
  `Finset.sum_sum_erase_card_inter_eq_two_mul_sum_lt`: incidence double-counting identities.
- `Finset.sq_sum_card_le_card_biUnion_mul_sum_inter_nat`,
  `Finset.sq_sum_card_eq_card_biUnion_mul_sum_inter_iff`,
  `Finset.sq_sum_card_le_card_biUnion_mul_sum_inter`,
  `Finset.sq_sum_card_le_card_biUnion_mul_add`: product-form Cauchy–Schwarz union bounds and
  exact equality characterization.
- `Finset.le_card_biUnion_of_inter_card_le_sum`, `Finset.le_card_biUnion_of_inter_card_le_div`,
  `Finset.le_card_biUnion_of_inter_card_le_div_mul`,
  `Finset.le_card_biUnion_of_inter_card_le_real`, `Finset.le_card_biUnion_of_inter_card_le`,
  `Finset.le_card_biUnion_fin_of_inter_card_le`: quotient-form Cauchy–Schwarz union lower bounds
  (without assuming `b ≤ a`).
- `Finset.two_mul_sum_card_le_two_mul_card_biUnion_add_sum_erase`,
  `Finset.two_mul_sum_card_eq_two_mul_card_biUnion_add_sum_erase_iff`,
  `Finset.sum_card_sub_half_sum_inter_erase_le_card_biUnion`,
  `Finset.sum_card_le_card_biUnion_add_sum_inter_lt`,
  `Finset.sum_card_sub_sum_inter_lt_le_card_biUnion`,
  `Finset.sum_card_sub_sum_inter_lt_le_card_biUnion_real`,
  `Finset.sum_card_le_card_biUnion_add_choose_two_mul`,
  `Finset.sum_card_sub_choose_two_mul_le_card_biUnion`,
  `Finset.card_mul_sub_choose_two_mul_le_card_biUnion`: second-order Bonferroni lower bounds and
  equality characterization.
- `Finset.card_biUnion_eq_sum_card_of_inter_card_eq_zero`,
  `Finset.cauchy_schwarz_union_eq_witness_triangle`,
  `Finset.le_card_biUnion_of_inter_card_le_lt_witness`, `Finset.disjoint_family_union_eq_witness`,
  `Finset.le_card_biUnion_of_inter_card_le_real_not_neg_witness`,
  `Finset.bonferroni_union_strict_witness_triple`: disjoint-family equality, sharpness, and
  non-vacuity witnesses.

## References

* A. Grebennikov, A. Sagdeev, A. Semchankau, A. Vasilevskii, *On the sequence $n! \bmod p$*,
  arXiv:2204.01153 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### Incidence double-counting identities -/

section DoubleCounting

variable {ι α : Type*} [DecidableEq α]

/-- First-moment incidence double-counting identity: summing element multiplicities
`(s.filter (fun i ↦ x ∈ A i)).card` over the union `s.biUnion A` equals `∑ i ∈ s, (A i).card`. -/
theorem sum_card_filter_mem_biUnion (s : Finset ι) (A : ι → Finset α) :
    ∑ x ∈ s.biUnion A, (s.filter (fun i ↦ x ∈ A i)).card = ∑ i ∈ s, (A i).card := by
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← card_filter]
  congr 1; ext x
  simp only [mem_filter, and_iff_right_iff_imp]
  exact fun hx ↦ mem_biUnion.mpr ⟨i, hi, hx⟩

/-- Second-moment incidence double-counting identity: summing squared element multiplicities
`(s.filter (fun i ↦ x ∈ A i)).card ^ 2` over the union `s.biUnion A` equals the double sum of
pairwise intersection cardinalities `∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).card`. -/
theorem sum_sq_card_filter_mem_biUnion (s : Finset ι) (A : ι → Finset α) :
    ∑ x ∈ s.biUnion A, (s.filter (fun i ↦ x ∈ A i)).card ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).card := by
  have hsq : ∀ x : α, (s.filter (fun i ↦ x ∈ A i)).card ^ 2 =
      ∑ i ∈ s, ∑ j ∈ s, if x ∈ A i ∩ A j then 1 else 0 := fun x ↦ by
    rw [sq, card_filter, sum_mul_sum]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    by_cases hxi : x ∈ A i <;> by_cases hxj : x ∈ A j <;> simp [hxi, hxj]
  simp_rw [hsq]
  rw [sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [← card_filter]
  congr 1; ext x
  simp only [mem_filter, mem_inter, and_iff_right_iff_imp]
  exact fun hx ↦ mem_biUnion.mpr ⟨i, hi, hx.1⟩

/-- Diagonal/off-diagonal decomposition of the double sum of pairwise intersection cardinalities. -/
theorem sum_sum_card_inter_eq_sum_add_sum_erase [DecidableEq ι]
    (s : Finset ι) (A : ι → Finset α) :
    ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).card =
      ∑ i ∈ s, (A i).card + ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card := by
  rw [← sum_add_distrib]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [← add_sum_erase s (fun j ↦ (A i ∩ A j).card) hi, inter_self]

/-- Falling-factorial incidence identity: summing `d(x) * (d(x) - 1)` over `x ∈ s.biUnion A`,
where `d(x) = (s.filter (fun i ↦ x ∈ A i)).card`, equals the off-diagonal pairwise intersection
sum `∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card`. -/
theorem sum_card_filter_mul_pred_mem_biUnion [DecidableEq ι]
    (s : Finset ι) (A : ι → Finset α) :
    ∑ x ∈ s.biUnion A,
        (s.filter (fun i ↦ x ∈ A i)).card * ((s.filter (fun i ↦ x ∈ A i)).card - 1) =
      ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card := by
  have hadd :
      ∑ x ∈ s.biUnion A,
          (s.filter (fun i ↦ x ∈ A i)).card * ((s.filter (fun i ↦ x ∈ A i)).card - 1) +
        ∑ x ∈ s.biUnion A, (s.filter (fun i ↦ x ∈ A i)).card =
      ∑ x ∈ s.biUnion A, (s.filter (fun i ↦ x ∈ A i)).card ^ 2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun x _ ↦ ?_
    rcases (s.filter (fun i ↦ x ∈ A i)).card with _ | k
    · simp
    · simp only [Nat.add_sub_cancel, sq]; ring
  rw [sum_card_filter_mem_biUnion, sum_sq_card_filter_mem_biUnion,
    sum_sum_card_inter_eq_sum_add_sum_erase] at hadd
  omega

/-- Symmetry of off-diagonal pairwise intersections under a linear order on the index set:
the off-diagonal sum over `j ∈ s.erase i` equals twice the strictly lower-triangular sum over
`j ∈ s.filter (· < i)`. -/
theorem sum_sum_erase_card_inter_eq_two_mul_sum_lt [LinearOrder ι]
    (s : Finset ι) (A : ι → Finset α) :
    ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card =
      2 * ∑ i ∈ s, ∑ j ∈ s.filter (· < i), (A i ∩ A j).card := by
  have hsplit : ∀ i ∈ s,
      ∑ j ∈ s.erase i, (A i ∩ A j).card =
        ∑ j ∈ s.filter (· < i), (A i ∩ A j).card +
          ∑ j ∈ s.filter (i < ·), (A i ∩ A j).card := fun i _ ↦ by
    have hdisj : Disjoint (s.filter (· < i)) (s.filter (i < ·)) :=
      disjoint_left.mpr fun j hj1 hj2 ↦
        lt_asymm (mem_filter.mp hj1).2 (mem_filter.mp hj2).2
    have hunion : s.filter (· < i) ∪ s.filter (i < ·) = s.erase i := by
      ext j; simp only [mem_union, mem_filter, mem_erase]
      exact ⟨by rintro (⟨hjs, hji⟩ | ⟨hjs, hij⟩); exacts [⟨hji.ne, hjs⟩, ⟨hij.ne', hjs⟩],
        fun ⟨hne, hjs⟩ ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ .inl ⟨hjs, h⟩) (fun h ↦ .inr ⟨hjs, h⟩)⟩
    rw [← hunion, sum_union hdisj]
  have hsymm :
      ∑ i ∈ s, ∑ j ∈ s.filter (i < ·), (A i ∩ A j).card =
        ∑ i ∈ s, ∑ j ∈ s.filter (· < i), (A i ∩ A j).card := by
    simp_rw [sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ ?_
    rw [inter_comm]
  rw [sum_congr rfl hsplit, sum_add_distrib, hsymm, two_mul]

end DoubleCounting

/-! ### Cauchy–Bunyakovsky–Schwarz union lower bounds -/

section CauchySchwarz

variable {ι α : Type*} [DecidableEq α]

/-- Natural-number Cauchy–Bunyakovsky–Schwarz union bound:
`(∑ i ∈ s, (A i).card) ^ 2 ≤ (s.biUnion A).card * ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).card`. -/
theorem sq_sum_card_le_card_biUnion_mul_sum_inter_nat (s : Finset ι) (A : ι → Finset α) :
    (∑ i ∈ s, (A i).card) ^ 2 ≤
      (s.biUnion A).card * ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).card := by
  rw [← sum_card_filter_mem_biUnion s A, ← sum_sq_card_filter_mem_biUnion s A]
  exact sq_sum_le_card_mul_sum_sq

/-- Exact equality characterization in the Cauchy–Bunyakovsky–Schwarz union bound:
equality holds if and only if every element of `s.biUnion A` has the same multiplicity
`(s.filter (fun i ↦ x ∈ A i)).card`. -/
theorem sq_sum_card_eq_card_biUnion_mul_sum_inter_iff (s : Finset ι) (A : ι → Finset α) :
    (∑ i ∈ s, (A i).card) ^ 2 =
        (s.biUnion A).card * ∑ i ∈ s, ∑ j ∈ s, (A i ∩ A j).card ↔
      ∀ x ∈ s.biUnion A, ∀ y ∈ s.biUnion A,
        (s.filter (fun i ↦ x ∈ A i)).card = (s.filter (fun i ↦ y ∈ A i)).card := by
  set U : Finset α := s.biUnion A
  let f : α → ℕ := fun x ↦ (s.filter (fun i ↦ x ∈ A i)).card
  rw [← sum_card_filter_mem_biUnion s A, ← sum_sq_card_filter_mem_biUnion s A]
  have hlagrange :
      ∑ x ∈ U, ∑ y ∈ U, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        2 * ((U.card : ℤ) * (∑ x ∈ U, (f x : ℤ) ^ 2) - (∑ x ∈ U, (f x : ℤ)) ^ 2) := by
    have hexp : ∀ x y : α, ((f x : ℤ) - (f y : ℤ)) ^ 2 =
        (f x : ℤ) ^ 2 + (f y : ℤ) ^ 2 - 2 * ((f x : ℤ) * (f y : ℤ)) := fun _ _ ↦ by ring
    simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    rw [← mul_sum, ← sum_mul, ← sq]
    ring
  constructor
  · intro heq x hx y hy
    have hzero : ∑ a ∈ U, ∑ b ∈ U, ((f a : ℤ) - (f b : ℤ)) ^ 2 = 0 := by
      have hcast : (∑ a ∈ U, (f a : ℤ)) ^ 2 = (U.card : ℤ) * ∑ a ∈ U, (f a : ℤ) ^ 2 := by
        exact_mod_cast heq
      linarith
    have hx0 := (sum_eq_zero_iff_of_nonneg fun _ _ ↦
      sum_nonneg fun _ _ ↦ sq_nonneg _).mp hzero x hx
    have hxy := (sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hx0 y hy
    exact Int.ofNat.inj (sub_eq_zero.mp (sq_eq_zero_iff.mp hxy))
  · intro hconst
    have hzero : ∑ a ∈ U, ∑ b ∈ U, ((f a : ℤ) - (f b : ℤ)) ^ 2 = 0 :=
      sum_eq_zero fun a ha ↦ sum_eq_zero fun b hb ↦ by
        have hab : f a = f b := hconst a ha b hb
        rw [hab, sub_self, zero_pow two_ne_zero]
    have hcast : (∑ a ∈ U, (f a : ℤ)) ^ 2 = (U.card : ℤ) * ∑ a ∈ U, (f a : ℤ) ^ 2 := by linarith
    exact_mod_cast hcast

/-- Real-valued Cauchy–Bunyakovsky–Schwarz union bound:
`(∑ i ∈ s, |A i|) ^ 2 ≤ |⋃ i ∈ s, A i| * ∑ i ∈ s, ∑ j ∈ s, |A i ∩ A j|`. -/
theorem sq_sum_card_le_card_biUnion_mul_sum_inter (s : Finset ι) (A : ι → Finset α) :
    (∑ i ∈ s, ((A i).card : ℝ)) ^ 2 ≤
      (s.biUnion A).card * ∑ i ∈ s, ∑ j ∈ s, ((A i ∩ A j).card : ℝ) := by
  exact_mod_cast sq_sum_card_le_card_biUnion_mul_sum_inter_nat s A

private lemma card_sq_sub_card_mul_nonneg {s : Finset ι} {A : ι → Finset α} {b : ℝ}
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ b) :
    0 ≤ ((s.card : ℝ) ^ 2 - (s.card : ℝ)) * b := by
  by_cases hlt : s.card < 2
  · have hcases : s.card = 0 ∨ s.card = 1 := by omega
    rcases hcases with h0 | h1
    · simp [h0]
    · simp [h1]
  · obtain ⟨i, hi, j, hj, hne⟩ := one_lt_card.mp (show 1 < s.card by omega)
    have hb : 0 ≤ b := le_trans (Nat.cast_nonneg _) (hinter i hi j hj hne)
    have hcoef : (0 : ℝ) ≤ (s.card : ℝ) ^ 2 - (s.card : ℝ) := by
      have : (2 : ℝ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
      nlinarith
    exact mul_nonneg hcoef hb

private lemma sum_sum_card_inter_le_add {s : Finset ι} {A : ι → Finset α} {b : ℝ}
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ b) :
    ∑ i ∈ s, ∑ j ∈ s, ((A i ∩ A j).card : ℝ) ≤
      ∑ i ∈ s, ((A i).card : ℝ) + ((s.card : ℝ) ^ 2 - (s.card : ℝ)) * b := by
  classical
  have hsplit :
      ∑ i ∈ s, ∑ j ∈ s, ((A i ∩ A j).card : ℝ) =
        ∑ i ∈ s, ((A i).card : ℝ) + ∑ i ∈ s, ∑ j ∈ s.erase i, ((A i ∩ A j).card : ℝ) := by
    exact_mod_cast sum_sum_card_inter_eq_sum_add_sum_erase s A
  rw [hsplit]
  gcongr
  have hbound :
      ∑ i ∈ s, ∑ j ∈ s.erase i, ((A i ∩ A j).card : ℝ) ≤ ∑ i ∈ s, ∑ _j ∈ s.erase i, b :=
    sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦
      hinter i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
  refine hbound.trans_eq ?_
  simp only [sum_const, nsmul_eq_mul, ← sum_mul]
  congr 1
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hcard : ∀ i ∈ s, ((s.erase i).card : ℝ) = (s.card : ℝ) - 1 := fun i hi ↦ by
      rw [card_erase_of_mem hi, Nat.cast_sub (card_pos.mpr hs), Nat.cast_one]
    rw [sum_congr rfl hcard, sum_const, nsmul_eq_mul]; ring

/-- Multiplicative Cauchy–Schwarz union bound under an upper bound `b` on pairwise intersections:
`(∑ i ∈ s, |A i|) ^ 2 ≤ |⋃ i ∈ s, A i| * ((∑ i ∈ s, |A i|) + (|s| ^ 2 - |s|) * b)`.
This division-free form requires no positivity hypothesis on `b` or `∑ i ∈ s, |A i|`. -/
theorem sq_sum_card_le_card_biUnion_mul_add {s : Finset ι} {A : ι → Finset α} {b : ℝ}
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ b) :
    (∑ i ∈ s, ((A i).card : ℝ)) ^ 2 ≤
      (s.biUnion A).card *
        (∑ i ∈ s, ((A i).card : ℝ) + ((s.card : ℝ) ^ 2 - (s.card : ℝ)) * b) :=
  (sq_sum_card_le_card_biUnion_mul_sum_inter s A).trans
    (mul_le_mul_of_nonneg_left (sum_sum_card_inter_le_add hinter) (Nat.cast_nonneg _))

/-- Exact sum-level quotient form of the Cauchy–Schwarz union bound:
if `0 < S := ∑ i ∈ s, |A i|` and `|A i ∩ A j| ≤ b` for all distinct `i, j ∈ s`, then
`S ^ 2 / (S + (|s| ^ 2 - |s|) * b) ≤ |⋃ i ∈ s, A i|`.
The strict positivity `0 < S` ensures the denominator is strictly positive. -/
theorem le_card_biUnion_of_inter_card_le_sum {s : Finset ι} {A : ι → Finset α} {b : ℝ}
    (hS : 0 < ∑ i ∈ s, ((A i).card : ℝ))
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ b) :
    (∑ i ∈ s, ((A i).card : ℝ)) ^ 2 /
        (∑ i ∈ s, ((A i).card : ℝ) + ((s.card : ℝ) ^ 2 - (s.card : ℝ)) * b) ≤
      (s.biUnion A).card := by
  have hdenom : 0 < ∑ i ∈ s, ((A i).card : ℝ) + ((s.card : ℝ) ^ 2 - (s.card : ℝ)) * b :=
    add_pos_of_pos_of_nonneg hS (card_sq_sub_card_mul_nonneg hinter)
  rw [div_le_iff₀ hdenom]
  exact sq_sum_card_le_card_biUnion_mul_add hinter

/-- Intermediate quotient form of the Cauchy–Schwarz union bound:
for nonempty `s`, `0 < a`, `a ≤ |A i|` for all `i ∈ s`, and `|A i ∩ A j| ≤ b` for distinct
`i, j ∈ s`, we have `(|s| * a ^ 2) / (a + (|s| - 1) * b) ≤ |⋃ i ∈ s, A i|`. -/
theorem le_card_biUnion_of_inter_card_le_div {s : Finset ι} {A : ι → Finset α} {a b : ℝ}
    (hs : s.Nonempty) (ha : 0 < a)
    (hcard : ∀ i ∈ s, a ≤ (A i).card)
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ b) :
    ((s.card : ℝ) * a ^ 2) / (a + ((s.card : ℝ) - 1) * b) ≤ (s.biUnion A).card := by
  set n : ℝ := (s.card : ℝ)
  set S : ℝ := ∑ i ∈ s, ((A i).card : ℝ)
  set c : ℝ := (n ^ 2 - n) * b
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hc : 0 ≤ c := card_sq_sub_card_mul_nonneg hinter
  have hna_pos : 0 < n * a := mul_pos hn ha
  have hna_le_S : n * a ≤ S := by
    calc
      n * a = ∑ _i ∈ s, a := by rw [sum_const, nsmul_eq_mul]
      _ ≤ S := sum_le_sum hcard
  have hS_pos : 0 < S := lt_of_lt_of_le hna_pos hna_le_S
  have hd1 : 0 < n * a + c := add_pos_of_pos_of_nonneg hna_pos hc
  have hd2 : 0 < S + c := add_pos_of_pos_of_nonneg hS_pos hc
  have hdenom_eq : n * a + c = n * (a + (n - 1) * b) := by dsimp [c]; ring
  have hd3 : 0 < a + (n - 1) * b :=
    (pos_iff_pos_of_mul_pos (hdenom_eq ▸ hd1)).mp hn
  have hfrac_eq : (n * a ^ 2) / (a + (n - 1) * b) = (n * a) ^ 2 / (n * a + c) := by
    rw [hdenom_eq]; field_simp [hn.ne', hd3.ne']
  have hmono : (n * a) ^ 2 / (n * a + c) ≤ S ^ 2 / (S + c) := by
    rw [div_le_div_iff₀ hd1 hd2]
    have hfac : 0 ≤ (S - n * a) * (S * (n * a) + c * (S + n * a)) :=
      mul_nonneg (sub_nonneg.mpr hna_le_S)
        (add_nonneg (mul_nonneg hS_pos.le hna_pos.le)
          (mul_nonneg hc (add_nonneg hS_pos.le hna_pos.le)))
    linarith
  exact (hfrac_eq.le.trans hmono).trans (le_card_biUnion_of_inter_card_le_sum hS_pos hinter)

/-- Weakened quotient form replacing `(|s| - 1) * b` by `|s| * b`:
for `0 < a`, `0 ≤ b`, `a ≤ |A i|` for all `i ∈ s`, and `|A i ∩ A j| ≤ b` for distinct
`i, j ∈ s`, we have `(|s| * a ^ 2) / (a + |s| * b) ≤ |⋃ i ∈ s, A i|`. -/
theorem le_card_biUnion_of_inter_card_le_div_mul {s : Finset ι} {A : ι → Finset α} {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b)
    (hcard : ∀ i ∈ s, a ≤ (A i).card)
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ b) :
    ((s.card : ℝ) * a ^ 2) / (a + (s.card : ℝ) * b) ≤ (s.biUnion A).card := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · have hn : (1 : ℝ) ≤ s.card := by exact_mod_cast Nat.succ_le_of_lt (card_pos.mpr hs)
    have hd1 : 0 < a + ((s.card : ℝ) - 1) * b := by nlinarith
    have hstep : ((s.card : ℝ) * a ^ 2) / (a + (s.card : ℝ) * b) ≤
        ((s.card : ℝ) * a ^ 2) / (a + ((s.card : ℝ) - 1) * b) :=
      div_le_div_of_nonneg_left (by positivity) hd1 (by linarith)
    exact hstep.trans (le_card_biUnion_of_inter_card_le_div hs ha hcard hinter)

/-- Real-parameter Cauchy–Bunyakovsky–Schwarz union lower bound:
for nonempty `s`, `0 ≤ a`, `0 < b`, `a ≤ |A i|` for all `i ∈ s`, and `|A i ∩ A j| ≤ b` for
distinct `i, j ∈ s`, `(a ^ 2 / b) * (1 - a / (|s| * b)) ≤ |⋃ i ∈ s, A i|`.
No assumption `b ≤ a` is needed. -/
theorem le_card_biUnion_of_inter_card_le_real {s : Finset ι} {A : ι → Finset α} {a b : ℝ}
    (hs : s.Nonempty) (ha : 0 ≤ a) (hb : 0 < b)
    (hcard : ∀ i ∈ s, a ≤ (A i).card)
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ b) :
    (a ^ 2 / b) * (1 - a / ((s.card : ℝ) * b)) ≤ (s.biUnion A).card := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · have hn : 0 < (s.card : ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
    have hdiv := le_card_biUnion_of_inter_card_le_div_mul ha_pos hb.le hcard hinter
    have hnb : 0 < (s.card : ℝ) * b := mul_pos hn hb
    have hanb : 0 < a + (s.card : ℝ) * b := add_pos ha_pos hnb
    have hdiff :
        ((s.card : ℝ) * a ^ 2) / (a + (s.card : ℝ) * b) -
            (a ^ 2 / b) * (1 - a / ((s.card : ℝ) * b)) =
          a ^ 4 / ((s.card : ℝ) * b ^ 2 * (a + (s.card : ℝ) * b)) := by
      field_simp [hb.ne', hn.ne', hanb.ne']; ring
    have hnonneg : 0 ≤ a ^ 4 / ((s.card : ℝ) * b ^ 2 * (a + (s.card : ℝ) * b)) := by positivity
    linarith

/-- Natural-number parameter form of the Cauchy–Bunyakovsky–Schwarz union lower bound:
for nonempty `s`, `0 < b`, `a ≤ (A i).card` for all `i ∈ s`, and `(A i ∩ A j).card ≤ b` for
distinct `i, j ∈ s`,
`((a : ℝ) ^ 2 / (b : ℝ)) * (1 - (a : ℝ) / ((s.card : ℝ) * (b : ℝ))) ≤ (s.biUnion A).card`.
No assumption `b ≤ a` (nor `0 < a`) is required. -/
theorem le_card_biUnion_of_inter_card_le {s : Finset ι} {A : ι → Finset α} {a b : ℕ}
    (hs : s.Nonempty) (hb : 0 < b)
    (hcard : ∀ i ∈ s, a ≤ (A i).card)
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ A j).card ≤ b) :
    ((a : ℝ) ^ 2 / (b : ℝ)) * (1 - (a : ℝ) / ((s.card : ℝ) * (b : ℝ))) ≤
      (s.biUnion A).card :=
  le_card_biUnion_of_inter_card_le_real hs (Nat.cast_nonneg a) (Nat.cast_pos.mpr hb)
    (fun i hi ↦ by exact_mod_cast hcard i hi)
    (fun i hi j hj hne ↦ by exact_mod_cast hinter i hi j hj hne)

/-- `Fin n`-indexed specialization of `Finset.le_card_biUnion_of_inter_card_le`. -/
theorem le_card_biUnion_fin_of_inter_card_le {n a b : ℕ} (hn : 0 < n) (hb : 0 < b)
    (A : Fin n → Finset α)
    (hcard : ∀ i, a ≤ (A i).card)
    (hinter : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ b) :
    ((a : ℝ) ^ 2 / (b : ℝ)) * (1 - (a : ℝ) / ((n : ℝ) * (b : ℝ))) ≤
      (univ.biUnion A).card := by
  have hs : (univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, mem_univ _⟩
  simpa only [card_univ, Fintype.card_fin] using
    le_card_biUnion_of_inter_card_le hs hb
      (fun i _ ↦ hcard i) (fun i _ j _ hne ↦ hinter i j hne)

end CauchySchwarz

/-! ### Second-order Bonferroni lower bounds -/

section Bonferroni

variable {ι α : Type*} [DecidableEq α]

private lemma bonferroni_pointwise_le (s : Finset ι) (A : ι → Finset α) :
    ∀ x ∈ s.biUnion A,
      2 * (s.filter (fun i ↦ x ∈ A i)).card ≤
        2 + (s.filter (fun i ↦ x ∈ A i)).card * ((s.filter (fun i ↦ x ∈ A i)).card - 1) := by
  intro x hx
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
  have hpos : 0 < (s.filter (fun j ↦ x ∈ A j)).card :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hxi⟩⟩
  rcases hdeg : (s.filter (fun j ↦ x ∈ A j)).card with _ | k
  · omega
  · simp only [Nat.add_sub_cancel]
    have hk : k ≤ k * k := Nat.le_mul_self k
    have hmul : (k + 1) * k = k * k + k := by ring
    omega

private lemma bonferroni_rhs_eq [DecidableEq ι] (s : Finset ι) (A : ι → Finset α) :
    2 * (s.biUnion A).card + ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card =
      ∑ x ∈ s.biUnion A,
        (2 + (s.filter (fun i ↦ x ∈ A i)).card * ((s.filter (fun i ↦ x ∈ A i)).card - 1)) := by
  rw [← sum_card_filter_mul_pred_mem_biUnion s A, sum_add_distrib, sum_const, smul_eq_mul,
    mul_comm]

/-- Natural-number symmetric second-order Bonferroni inequality (without any order on `ι`):
`2 * ∑ i ∈ s, (A i).card ≤ 2 * (s.biUnion A).card + ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card`. -/
theorem two_mul_sum_card_le_two_mul_card_biUnion_add_sum_erase [DecidableEq ι]
    (s : Finset ι) (A : ι → Finset α) :
    2 * ∑ i ∈ s, (A i).card ≤
      2 * (s.biUnion A).card + ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card := by
  rw [← sum_card_filter_mem_biUnion s A, mul_sum, bonferroni_rhs_eq s A]
  exact sum_le_sum (bonferroni_pointwise_le s A)

/-- Exact equality characterization for the second-order Bonferroni inequality:
equality holds if and only if every element of `s.biUnion A` belongs to at most two sets `A i`
(i.e. all triple intersections of distinct members are empty). -/
theorem two_mul_sum_card_eq_two_mul_card_biUnion_add_sum_erase_iff [DecidableEq ι]
    (s : Finset ι) (A : ι → Finset α) :
    2 * ∑ i ∈ s, (A i).card =
        2 * (s.biUnion A).card + ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card ↔
      ∀ x ∈ s.biUnion A, (s.filter (fun i ↦ x ∈ A i)).card ≤ 2 := by
  rw [← sum_card_filter_mem_biUnion s A, mul_sum, bonferroni_rhs_eq s A,
    sum_eq_sum_iff_of_le (bonferroni_pointwise_le s A)]
  refine forall₂_congr fun x hx ↦ ?_
  obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
  have hpos : 0 < (s.filter (fun j ↦ x ∈ A j)).card :=
    card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hxi⟩⟩
  rcases hdeg : (s.filter (fun j ↦ x ∈ A j)).card with _ | _ | _ | k
  · omega
  · simp
  · simp
  · simp only [Nat.add_sub_cancel]
    exact ⟨fun h ↦ by nlinarith, fun h ↦ by omega⟩

/-- Order-free real-valued second-order Bonferroni lower bound:
`∑ i ∈ s, |A i| - (1 / 2) * ∑ i ∈ s, ∑ j ∈ s.erase i, |A i ∩ A j| ≤ |⋃ i ∈ s, A i|`. -/
theorem sum_card_sub_half_sum_inter_erase_le_card_biUnion [DecidableEq ι]
    (s : Finset ι) (A : ι → Finset α) :
    ∑ i ∈ s, ((A i).card : ℝ) -
        (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s.erase i, ((A i ∩ A j).card : ℝ) ≤
      (s.biUnion A).card := by
  have h : 2 * ∑ i ∈ s, ((A i).card : ℝ) ≤
      2 * ((s.biUnion A).card : ℝ) + ∑ i ∈ s, ∑ j ∈ s.erase i, ((A i ∩ A j).card : ℝ) := by
    exact_mod_cast two_mul_sum_card_le_two_mul_card_biUnion_add_sum_erase s A
  linarith

/-- Natural-number ordered second-order Bonferroni inequality for `[LinearOrder ι]`:
`∑ i ∈ s, (A i).card ≤ (s.biUnion A).card + ∑ i ∈ s, ∑ j ∈ s.filter (· < i), (A i ∩ A j).card`. -/
theorem sum_card_le_card_biUnion_add_sum_inter_lt [LinearOrder ι]
    (s : Finset ι) (A : ι → Finset α) :
    ∑ i ∈ s, (A i).card ≤
      (s.biUnion A).card + ∑ i ∈ s, ∑ j ∈ s.filter (· < i), (A i ∩ A j).card := by
  have h := two_mul_sum_card_le_two_mul_card_biUnion_add_sum_erase s A
  rw [sum_sum_erase_card_inter_eq_two_mul_sum_lt] at h
  omega

/-- Integer-valued ordered second-order Bonferroni lower bound for `[LinearOrder ι]`:
`∑ i ∈ s, |A i| - ∑ i ∈ s, ∑ j ∈ s.filter (· < i), |A i ∩ A j| ≤ |⋃ i ∈ s, A i|`. -/
theorem sum_card_sub_sum_inter_lt_le_card_biUnion [LinearOrder ι]
    (s : Finset ι) (A : ι → Finset α) :
    (∑ i ∈ s, ((A i).card : ℤ)) -
        ∑ i ∈ s, ∑ j ∈ s.filter (· < i), ((A i ∩ A j).card : ℤ) ≤
      (s.biUnion A).card := by
  have h : ∑ i ∈ s, ((A i).card : ℤ) ≤
      ((s.biUnion A).card : ℤ) + ∑ i ∈ s, ∑ j ∈ s.filter (· < i), ((A i ∩ A j).card : ℤ) := by
    exact_mod_cast sum_card_le_card_biUnion_add_sum_inter_lt s A
  linarith

/-- Real-valued ordered second-order Bonferroni lower bound for `[LinearOrder ι]`:
`∑ i ∈ s, |A i| - ∑ i ∈ s, ∑ j ∈ s.filter (· < i), |A i ∩ A j| ≤ |⋃ i ∈ s, A i|`. -/
theorem sum_card_sub_sum_inter_lt_le_card_biUnion_real [LinearOrder ι]
    (s : Finset ι) (A : ι → Finset α) :
    (∑ i ∈ s, ((A i).card : ℝ)) -
        ∑ i ∈ s, ∑ j ∈ s.filter (· < i), ((A i ∩ A j).card : ℝ) ≤
      (s.biUnion A).card := by
  have h : ∑ i ∈ s, ((A i).card : ℝ) ≤
      ((s.biUnion A).card : ℝ) + ∑ i ∈ s, ∑ j ∈ s.filter (· < i), ((A i ∩ A j).card : ℝ) := by
    exact_mod_cast sum_card_le_card_biUnion_add_sum_inter_lt s A
  linarith

/-- Natural-number pairwise-bounded second-order Bonferroni inequality (without any order on `ι`):
if `(A i ∩ A j).card ≤ b` for all distinct `i, j ∈ s`, then
`∑ i ∈ s, (A i).card ≤ (s.biUnion A).card + s.card.choose 2 * b`. -/
theorem sum_card_le_card_biUnion_add_choose_two_mul {s : Finset ι} {A : ι → Finset α} {b : ℕ}
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ A j).card ≤ b) :
    ∑ i ∈ s, (A i).card ≤ (s.biUnion A).card + s.card.choose 2 * b := by
  classical
  have h := two_mul_sum_card_le_two_mul_card_biUnion_add_sum_erase s A
  have hbound : ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card ≤ s.card * (s.card - 1) * b := by
    calc
      ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card
          ≤ ∑ i ∈ s, ∑ _j ∈ s.erase i, b :=
            sum_le_sum fun i hi ↦ sum_le_sum fun j hj ↦
              hinter i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm
      _ = (∑ i ∈ s, (s.erase i).card) * b := by simp only [sum_const, smul_eq_mul, sum_mul]
      _ = s.card * (s.card - 1) * b := by
            rw [sum_congr rfl fun i hi ↦ card_erase_of_mem hi, sum_const, smul_eq_mul]
  have htwo_choose : 2 * s.card.choose 2 = s.card * (s.card - 1) := by
    rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self s.card).two_dvd]
  have hbound' : ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card ≤ 2 * (s.card.choose 2 * b) := by
    rw [← mul_assoc, htwo_choose]
    exact hbound
  omega

/-- Real-valued pairwise-bounded second-order Bonferroni lower bound (without any order on `ι`):
if `|A i ∩ A j| ≤ b` for all distinct `i, j ∈ s`, then
`∑ i ∈ s, |A i| - (|s| * (|s| - 1) / 2) * b ≤ |⋃ i ∈ s, A i|`. -/
theorem sum_card_sub_choose_two_mul_le_card_biUnion {s : Finset ι} {A : ι → Finset α} {b : ℝ}
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ b) :
    ∑ i ∈ s, ((A i).card : ℝ) - ((s.card : ℝ) * ((s.card : ℝ) - 1) / 2) * b ≤
      (s.biUnion A).card := by
  classical
  have hbonf := sum_card_sub_half_sum_inter_erase_le_card_biUnion s A
  have hsum := sum_sum_card_inter_le_add hinter
  have hsplit :
      ∑ i ∈ s, ∑ j ∈ s, ((A i ∩ A j).card : ℝ) =
        ∑ i ∈ s, ((A i).card : ℝ) + ∑ i ∈ s, ∑ j ∈ s.erase i, ((A i ∩ A j).card : ℝ) := by
    exact_mod_cast sum_sum_card_inter_eq_sum_add_sum_erase s A
  linarith

/-- Uniform real-valued pairwise-bounded second-order Bonferroni lower bound:
if `a ≤ |A i|` for all `i ∈ s` and `|A i ∩ A j| ≤ b` for all distinct `i, j ∈ s`, then
`|s| * a - (|s| * (|s| - 1) / 2) * b ≤ |⋃ i ∈ s, A i|`. -/
theorem card_mul_sub_choose_two_mul_le_card_biUnion {s : Finset ι} {A : ι → Finset α} {a b : ℝ}
    (hcard : ∀ i ∈ s, a ≤ (A i).card)
    (hinter : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ b) :
    (s.card : ℝ) * a - ((s.card : ℝ) * ((s.card : ℝ) - 1) / 2) * b ≤
      (s.biUnion A).card := by
  have hna : (s.card : ℝ) * a ≤ ∑ i ∈ s, ((A i).card : ℝ) :=
    (by rw [sum_const, nsmul_eq_mul] : (s.card : ℝ) * a = ∑ _i ∈ s, a).le.trans
      (sum_le_sum hcard)
  linarith [sum_card_sub_choose_two_mul_le_card_biUnion hinter]

end Bonferroni

/-! ### Disjoint-family equality, sharpness, and non-vacuity witnesses -/

section SharpnessWitnesses

variable {ι α : Type*} [DecidableEq α]

/-- Disjoint-family equality (`b = 0`): if every pair of distinct members has intersection
cardinality `0`, then `(s.biUnion A).card = ∑ i ∈ s, (A i).card`, matching both the
Cauchy–Schwarz bound at `b = 0` and the second-order Bonferroni bound. -/
theorem card_biUnion_eq_sum_card_of_inter_card_eq_zero {s : Finset ι} {A : ι → Finset α}
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → (A i ∩ A j).card = 0) :
    (s.biUnion A).card = ∑ i ∈ s, (A i).card :=
  le_antisymm card_biUnion_le <| by
    simpa only [mul_zero, add_zero] using
      sum_card_le_card_biUnion_add_choose_two_mul (b := 0)
        fun i hi j hj hne ↦ (hdisj i hi j hj hne).le

/-- Simultaneous sharpness witness for both the Cauchy–Schwarz and second-order Bonferroni bounds:
the triangle family `A 0 = {0, 1}`, `A 1 = {1, 2}`, `A 2 = {2, 0}` on `Fin 3` has `(A i).card = 2`,
pairwise intersection size `1`, union size `3`, constant element multiplicity `2`, and achieves
exact equality in the Cauchy–Schwarz product bound (`6 ^ 2 = 3 * 12`), the Cauchy–Schwarz quotient
bound (`3 * 2 ^ 2 / (2 + (3 - 1) * 1) = 3`), and the second-order Bonferroni bound (`6 - 3 = 3`). -/
theorem cauchy_schwarz_union_eq_witness_triangle :
    let A : Fin 3 → Finset ℕ := fun i ↦ match i with | 0 => {0, 1} | 1 => {1, 2} | 2 => {2, 0}
    (∀ i, (A i).card = 2) ∧
      (∀ i j, i ≠ j → (A i ∩ A j).card = 1) ∧
      (univ.biUnion A).card = 3 ∧
      (∑ i, (A i).card) ^ 2 = (univ.biUnion A).card * ∑ i, ∑ j, (A i ∩ A j).card ∧
      (((univ : Finset (Fin 3)).card : ℝ) * (2 : ℝ) ^ 2) /
          (2 + (((univ : Finset (Fin 3)).card : ℝ) - 1) * 1) =
        ((univ.biUnion A).card : ℝ) ∧
      (∑ i, ((A i).card : ℤ)) -
          ∑ i, ∑ j ∈ univ.filter (· < i), ((A i ∩ A j).card : ℤ) =
        ((univ.biUnion A).card : ℤ) := by
  intro A
  have hunion : (univ.biUnion A).card = 3 := by decide
  refine ⟨by decide, by decide, hunion, by decide, ?_, by decide⟩
  rw [hunion, card_univ, Fintype.card_fin]
  norm_num

/-- Non-vacuity witness for the strict generalization `a < b`: the pairwise-distinct family
`A 0 = {0}`, `A 1 = {1, 2, 3}`, `A 2 = {1, 2, 4}` has exact minimum size `a = 1`, exact maximum
pairwise intersection size `b = 2` (`1 < 2`), union size `5`, and satisfies the generalized
Cauchy–Schwarz lower bound `(1 ^ 2 / 2) * (1 - 1 / (3 * 2)) = 5 / 12 ≤ 5`. -/
theorem le_card_biUnion_of_inter_card_le_lt_witness :
    let A : Fin 3 → Finset ℕ := fun i ↦
      match i with | 0 => {0} | 1 => {1, 2, 3} | 2 => {1, 2, 4}
    Function.Injective A ∧
      (1 : ℕ) < 2 ∧
      (∀ i, 1 ≤ (A i).card) ∧
      (∃ i, (A i).card = 1) ∧
      (∀ i j, i ≠ j → (A i ∩ A j).card ≤ 2) ∧
      (∃ i j, i ≠ j ∧ (A i ∩ A j).card = 2) ∧
      (univ.biUnion A).card = 5 ∧
      ((1 : ℝ) ^ 2 / 2) * (1 - 1 / (3 * 2)) ≤ (univ.biUnion A).card := by
  intro A
  have hmin : ∀ i, 1 ≤ (A i).card := by decide
  have hmax : ∀ i j, i ≠ j → (A i ∩ A j).card ≤ 2 := by decide
  refine ⟨by decide, by decide, hmin, ⟨0, by decide⟩, hmax, ⟨1, 2, by decide, by decide⟩,
    by decide, ?_⟩
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    le_card_biUnion_fin_of_inter_card_le (n := 3) (a := 1) (b := 2) (by decide) (by decide) A
      hmin hmax

/-- Disjoint-family equality witness (`b = 0`): the singleton family `A i = {i.val}` on `Fin 3`
has zero pairwise intersections and achieves exact equality `(univ.biUnion A).card = ∑ i, |A i|`
together with equality in the `b = 0` Cauchy–Schwarz quotient bound. -/
theorem disjoint_family_union_eq_witness :
    let A : Fin 3 → Finset ℕ := fun i ↦ {i.val}
    (∀ i j, i ≠ j → (A i ∩ A j).card = 0) ∧
      (univ.biUnion A).card = ∑ i, (A i).card ∧
      (∑ i, ((A i).card : ℝ)) ^ 2 /
          (∑ i, ((A i).card : ℝ) +
            (((univ : Finset (Fin 3)).card : ℝ) ^ 2 - (univ : Finset (Fin 3)).card) * 0) =
        ((univ.biUnion A).card : ℝ) := by
  intro A
  have hdisj : ∀ i j, i ≠ j → (A i ∩ A j).card = 0 := by decide
  have heq : (univ.biUnion A).card = ∑ i, (A i).card :=
    card_biUnion_eq_sum_card_of_inter_card_eq_zero fun i _ j _ hne ↦ hdisj i j hne
  refine ⟨hdisj, heq, ?_⟩
  have hsum : (∑ i, ((A i).card : ℝ)) = 3 := by
    exact_mod_cast (show ∑ i, (A i).card = 3 by decide)
  have hunion : (univ.biUnion A).card = 3 := by rw [heq]; decide
  rw [hsum, hunion]; norm_num

/-- Hypothesis sharpness witness showing `0 ≤ a` cannot be dropped in
`Finset.le_card_biUnion_of_inter_card_le_real`: for `s = {0}`, `A 0 = ∅`, `a = -1`, `b = 1`,
all other hypotheses hold yet `(a ^ 2 / b) * (1 - a / (|s| * b)) = 2 > 0 = |⋃ i ∈ s, A i|`. -/
theorem le_card_biUnion_of_inter_card_le_real_not_neg_witness :
    let s : Finset ℕ := {0}
    let A : ℕ → Finset ℕ := fun _ ↦ ∅
    let a : ℝ := -1
    let b : ℝ := 1
    s.Nonempty ∧
      0 < b ∧
      (∀ i ∈ s, a ≤ (A i).card) ∧
      (∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((A i ∩ A j).card : ℝ) ≤ b) ∧
      ((s.biUnion A).card : ℝ) < (a ^ 2 / b) * (1 - a / ((s.card : ℝ) * b)) := by
  intro s A a b
  refine ⟨⟨0, mem_singleton_self 0⟩, by norm_num [b], ?_, ?_, ?_⟩
  · intro i _
    have h0 : (0 : ℝ) ≤ (A i).card := Nat.cast_nonneg _
    norm_num [a]
    linarith
  · intro i hi j hj hne
    simp only [s, mem_singleton] at hi hj
    exact absurd (hi.trans hj.symm) hne
  · have h1 : (s.biUnion A).card = 0 := by decide
    have h2 : s.card = 1 := by decide
    rw [h1, h2]
    norm_num [a, b]

/-- Strict-inequality witness for triple intersection: the pairwise-distinct family
`A 0 = {0, 1}`, `A 1 = {0, 2}`, `A 2 = {0, 3}` shares the element `0` with multiplicity `3 > 2`,
causing strict inequality in both the second-order Bonferroni bound (`6 - 3 = 3 < 4`) and the
Cauchy–Schwarz product bound (`6 ^ 2 = 36 < 4 * 12 = 48`). -/
theorem bonferroni_union_strict_witness_triple :
    let A : Fin 3 → Finset ℕ := fun i ↦
      match i with | 0 => {0, 1} | 1 => {0, 2} | 2 => {0, 3}
    Function.Injective A ∧
      ((univ : Finset (Fin 3)).filter (fun i ↦ 0 ∈ A i)).card = 3 ∧
      (univ.biUnion A).card = 4 ∧
      (∑ i, ((A i).card : ℤ)) -
          ∑ i, ∑ j ∈ univ.filter (· < i), ((A i ∩ A j).card : ℤ) <
        ((univ.biUnion A).card : ℤ) ∧
      (∑ i, (A i).card) ^ 2 <
        (univ.biUnion A).card * ∑ i, ∑ j, (A i ∩ A j).card := by
  decide

end SharpnessWitnesses

end Finset
