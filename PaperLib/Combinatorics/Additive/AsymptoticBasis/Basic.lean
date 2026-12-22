module

public import PaperLib.Combinatorics.Additive.AdditiveComplement
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
# Asymptotic Bases, Minimal Bases, Maximal Nonbases, and Interval Sumsets

This module develops foundational additive-number-theoretic infrastructure on `Set ℕ` for
asymptotic bases of order `h`, asymptotic nonbases, minimal asymptotic bases, maximal asymptotic
nonbases, sumset truncation, and interval sumset covering:

1. **Asymptotic bases and nonbases (`Set.IsAsymptoticBasisOfOrder`,
   `Set.IsAsymptoticNonbasisOfOrder`)**: eventual and cofinal characterizations in terms of
   Mathlib's pointwise `h`-fold sumset `h • A`, upward/downward monotonicity, the order-two bridge
   to `Set.IsAdditiveComplement A A`, and finite-set obstructions
   (`Set.Finite.not_isAsymptoticBasisOfOrder`).
2. **Minimal asymptotic bases and maximal asymptotic nonbases (`Set.IsMinAsymptoticBasisOfOrder`,
   `Set.IsMaxAsymptoticNonbasisOfOrder`)**: unfolding lemmas, projections, and non-minimal /
   non-maximal witnesses (`Set.univ`, `{n : ℕ | Even n}`).
3. **Tuple decomposition, truncation, and interval sumset covering**: `Fin h`-sum characterization
   (`Set.mem_nsmul_iff_fin`), prefix truncation (`Set.mem_nsmul_iff_inter_Iic`), discrete interval
   sumset formulas (`Set.Icc_add_Icc_nat`, `Set.nsmul_Icc_nat`), the general interval sumset
   covering lemma (`Set.Icc_add_mul_subset_nsmul`, `Set.Icc_subset_nsmul_of_zero_mem`), and
   sharpness counterexample `Set.not_Icc_add_mul_subset_nsmul_of_gt`.

## Main declarations

* `Set.IsAsymptoticBasisOfOrder`, `Set.isAsymptoticBasisOfOrder_def`,
  `Set.isAsymptoticBasisOfOrder_iff`, `Set.IsAsymptoticBasisOfOrder.mono`,
  `Set.isAsymptoticBasisOfOrder_two_iff_isAdditiveComplement`,
  `Set.isAsymptoticBasisOfOrder_univ`, `Set.not_isAsymptoticBasisOfOrder_zero_order`,
  `Set.not_isAsymptoticBasisOfOrder_empty`, `Set.Finite.not_isAsymptoticBasisOfOrder`,
  `Set.IsAsymptoticBasisOfOrder.infinite`.
* `Set.IsAsymptoticNonbasisOfOrder`, `Set.isAsymptoticNonbasisOfOrder_def`,
  `Set.isAsymptoticNonbasisOfOrder_iff`, `Set.isAsymptoticNonbasisOfOrder_iff_frequently`,
  `Set.IsAsymptoticNonbasisOfOrder.mono`.
* `Set.IsMinAsymptoticBasisOfOrder`, `Set.isMinAsymptoticBasisOfOrder_def`,
  `Set.isMinAsymptoticBasisOfOrder_iff`,
  `Set.IsMinAsymptoticBasisOfOrder.isAsymptoticBasisOfOrder`,
  `Set.IsMinAsymptoticBasisOfOrder.not_isAsymptoticBasisOfOrder_diff_singleton`,
  `Set.IsMaxAsymptoticNonbasisOfOrder`, `Set.isMaxAsymptoticNonbasisOfOrder_def`,
  `Set.isMaxAsymptoticNonbasisOfOrder_iff`,
  `Set.IsMaxAsymptoticNonbasisOfOrder.isAsymptoticNonbasisOfOrder`,
  `Set.IsMaxAsymptoticNonbasisOfOrder.isAsymptoticBasisOfOrder_insert`.
* `Set.mem_nsmul_iff_fin`, `Set.sum_fin_mem_nsmul`, `Set.mem_nsmul_iff_inter_Iic`,
  `Finset.card_filter_lt_lt_card`, `Finset.orderEmbOfFin_card_filter_lt`,
  `Set.Icc_add_Icc_nat`, `Set.nsmul_Icc_nat`, `Set.Icc_add_mul_subset_nsmul`,
  `Set.Icc_subset_nsmul_of_zero_mem`, `Set.not_isMinAsymptoticBasisOfOrder_univ`,
  `Set.isAsymptoticNonbasisOfOrder_even_two`, `Set.isMaxAsymptoticNonbasisOfOrder_even_two`,
  `Set.not_isMaxAsymptoticNonbasisOfOrder_four_mul_two`,
  `Set.not_Icc_add_mul_subset_nsmul_of_gt`.

## References

* Shi-Qiang Chen, *On a problem of Nathanson related to minimal asymptotic bases and maximal
  asymptotic nonbases*, arXiv:2609.07361 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter
open scoped Pointwise

namespace Set

/-! ### 1. Asymptotic bases, nonbases, minimality, and maximality -/

section Definitions

/-- A subset `A ⊆ ℕ` is an *asymptotic basis of order `h`* if every sufficiently large natural
number belongs to the `h`-fold pointwise sumset `h • A`. -/
def IsAsymptoticBasisOfOrder (h : ℕ) (A : Set ℕ) : Prop :=
  ∀ᶠ n in atTop, n ∈ h • A

/-- Definitional unfolding of `Set.IsAsymptoticBasisOfOrder`. -/
theorem isAsymptoticBasisOfOrder_def (h : ℕ) (A : Set ℕ) :
    A.IsAsymptoticBasisOfOrder h = ∀ᶠ n in atTop, n ∈ h • A := rfl

/-- Explicit threshold characterization of `Set.IsAsymptoticBasisOfOrder`. -/
theorem isAsymptoticBasisOfOrder_iff {h : ℕ} {A : Set ℕ} :
    A.IsAsymptoticBasisOfOrder h ↔ ∃ N : ℕ, ∀ n ≥ N, n ∈ h • A :=
  eventually_atTop

/-- Upward monotonicity of `Set.IsAsymptoticBasisOfOrder`. -/
theorem IsAsymptoticBasisOfOrder.mono {h : ℕ} {A B : Set ℕ} (hAB : A ⊆ B)
    (hA : A.IsAsymptoticBasisOfOrder h) : B.IsAsymptoticBasisOfOrder h := by
  rw [isAsymptoticBasisOfOrder_iff] at hA ⊢
  obtain ⟨N, hN⟩ := hA
  exact ⟨N, fun n hn ↦ Set.nsmul_subset_nsmul_left hAB (hN n hn)⟩

/-- For order `2`, being an asymptotic basis coincides with `(A, A)` being an asymptotic additive
complement (`Set.IsAdditiveComplement`). -/
@[simp, grind =]
theorem isAsymptoticBasisOfOrder_two_iff_isAdditiveComplement (A : Set ℕ) :
    A.IsAsymptoticBasisOfOrder 2 ↔ A.IsAdditiveComplement A := by
  rw [isAsymptoticBasisOfOrder_def, isAdditiveComplement_def, two_nsmul]

/-- `A ⊆ ℕ` is an *asymptotic nonbasis of order `h`* if it is not an asymptotic basis of order
`h`. -/
def IsAsymptoticNonbasisOfOrder (h : ℕ) (B : Set ℕ) : Prop :=
  ¬ B.IsAsymptoticBasisOfOrder h

/-- Definitional unfolding of `Set.IsAsymptoticNonbasisOfOrder`. -/
theorem isAsymptoticNonbasisOfOrder_def (h : ℕ) (B : Set ℕ) :
    B.IsAsymptoticNonbasisOfOrder h = ¬ B.IsAsymptoticBasisOfOrder h := rfl

/-- Explicit cofinal threshold characterization of `Set.IsAsymptoticNonbasisOfOrder`. -/
@[simp, grind =]
theorem isAsymptoticNonbasisOfOrder_iff {h : ℕ} {B : Set ℕ} :
    B.IsAsymptoticNonbasisOfOrder h ↔ ∀ N : ℕ, ∃ n ≥ N, n ∉ h • B := by
  simp [isAsymptoticNonbasisOfOrder_def, isAsymptoticBasisOfOrder_iff]

/-- Filter-frequency characterization of `Set.IsAsymptoticNonbasisOfOrder`. -/
theorem isAsymptoticNonbasisOfOrder_iff_frequently {h : ℕ} {B : Set ℕ} :
    B.IsAsymptoticNonbasisOfOrder h ↔ ∃ᶠ n in atTop, n ∉ h • B := by
  rw [isAsymptoticNonbasisOfOrder_iff, frequently_atTop]

/-- Downward monotonicity of `Set.IsAsymptoticNonbasisOfOrder`. -/
theorem IsAsymptoticNonbasisOfOrder.mono {h : ℕ} {A B : Set ℕ} (hAB : A ⊆ B)
    (hB : B.IsAsymptoticNonbasisOfOrder h) : A.IsAsymptoticNonbasisOfOrder h :=
  fun hA ↦ hB (hA.mono hAB)

/-- `A ⊆ ℕ` is a *minimal asymptotic basis of order `h`* if `A` is an asymptotic basis of order
`h` and removing any element `a ∈ A` yields an asymptotic nonbasis of order `h`. -/
def IsMinAsymptoticBasisOfOrder (h : ℕ) (A : Set ℕ) : Prop :=
  A.IsAsymptoticBasisOfOrder h ∧ ∀ a ∈ A, (A \ {a}).IsAsymptoticNonbasisOfOrder h

/-- Definitional unfolding of `Set.IsMinAsymptoticBasisOfOrder`. -/
theorem isMinAsymptoticBasisOfOrder_def (h : ℕ) (A : Set ℕ) :
    A.IsMinAsymptoticBasisOfOrder h =
      (A.IsAsymptoticBasisOfOrder h ∧ ∀ a ∈ A, (A \ {a}).IsAsymptoticNonbasisOfOrder h) := rfl

/-- Characterization of `Set.IsMinAsymptoticBasisOfOrder`. -/
@[simp, grind =]
theorem isMinAsymptoticBasisOfOrder_iff {h : ℕ} {A : Set ℕ} :
    A.IsMinAsymptoticBasisOfOrder h ↔
      A.IsAsymptoticBasisOfOrder h ∧ ∀ a ∈ A, ¬ (A \ {a}).IsAsymptoticBasisOfOrder h := Iff.rfl

/-- A minimal asymptotic basis of order `h` is an asymptotic basis of order `h`. -/
theorem IsMinAsymptoticBasisOfOrder.isAsymptoticBasisOfOrder {h : ℕ} {A : Set ℕ}
    (hA : A.IsMinAsymptoticBasisOfOrder h) : A.IsAsymptoticBasisOfOrder h := hA.1

/-- Removing any element from a minimal asymptotic basis of order `h` destroys the basis
property. -/
theorem IsMinAsymptoticBasisOfOrder.not_isAsymptoticBasisOfOrder_diff_singleton {h : ℕ}
    {A : Set ℕ} (hA : A.IsMinAsymptoticBasisOfOrder h) {a : ℕ} (ha : a ∈ A) :
    ¬ (A \ {a}).IsAsymptoticBasisOfOrder h := hA.2 a ha

/-- `B ⊆ ℕ` is a *maximal asymptotic nonbasis of order `h`* if `B` is an asymptotic nonbasis of
order `h` and adjoining any `b ∉ B` yields an asymptotic basis of order `h`. -/
def IsMaxAsymptoticNonbasisOfOrder (h : ℕ) (B : Set ℕ) : Prop :=
  B.IsAsymptoticNonbasisOfOrder h ∧ ∀ b ∉ B, (insert b B).IsAsymptoticBasisOfOrder h

/-- Definitional unfolding of `Set.IsMaxAsymptoticNonbasisOfOrder`. -/
theorem isMaxAsymptoticNonbasisOfOrder_def (h : ℕ) (B : Set ℕ) :
    B.IsMaxAsymptoticNonbasisOfOrder h =
      (B.IsAsymptoticNonbasisOfOrder h ∧ ∀ b ∉ B, (insert b B).IsAsymptoticBasisOfOrder h) := rfl

/-- Characterization of `Set.IsMaxAsymptoticNonbasisOfOrder`. -/
@[simp, grind =]
theorem isMaxAsymptoticNonbasisOfOrder_iff {h : ℕ} {B : Set ℕ} :
    B.IsMaxAsymptoticNonbasisOfOrder h ↔
      ¬ B.IsAsymptoticBasisOfOrder h ∧ ∀ b ∉ B, (insert b B).IsAsymptoticBasisOfOrder h := Iff.rfl

/-- A maximal asymptotic nonbasis of order `h` is an asymptotic nonbasis of order `h`. -/
theorem IsMaxAsymptoticNonbasisOfOrder.isAsymptoticNonbasisOfOrder {h : ℕ} {B : Set ℕ}
    (hB : B.IsMaxAsymptoticNonbasisOfOrder h) : B.IsAsymptoticNonbasisOfOrder h := hB.1

/-- Adjoining any missing element to a maximal asymptotic nonbasis of order `h` produces an
asymptotic basis of order `h`. -/
theorem IsMaxAsymptoticNonbasisOfOrder.isAsymptoticBasisOfOrder_insert {h : ℕ} {B : Set ℕ}
    (hB : B.IsMaxAsymptoticNonbasisOfOrder h) {b : ℕ} (hb : b ∉ B) :
    (insert b B).IsAsymptoticBasisOfOrder h := hB.2 b hb

end Definitions

/-! ### 2. Tuple decomposition, truncation, and obstructions -/

section SumsetTools

/-- Characterization of membership in `h • A` via `Fin h`-tuples of summands in `A`. -/
theorem mem_nsmul_iff_fin {M : Type*} [AddCommMonoid M] {h : ℕ} {A : Set M} {x : M} :
    x ∈ h • A ↔ ∃ a : Fin h → M, (∀ i, a i ∈ A) ∧ ∑ i, a i = x := by
  induction h generalizing x with
  | zero =>
    rw [zero_nsmul, Set.mem_zero]
    constructor
    · rintro rfl
      exact ⟨Fin.elim0, fun i ↦ i.elim0, rfl⟩
    · rintro ⟨a, _, rfl⟩
      simp
  | succ h ih =>
    rw [succ_nsmul, Set.mem_add]
    constructor
    · rintro ⟨y, hy, b, hb, rfl⟩
      obtain ⟨a, ha, rfl⟩ := ih.mp hy
      refine ⟨Fin.snoc a b, fun i ↦ ?_, ?_⟩
      · refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [Fin.snoc_last] using hb
        · simpa [Fin.snoc_castSucc] using ha j
      · simp [Fin.sum_univ_castSucc]
    · rintro ⟨a, ha, rfl⟩
      refine ⟨∑ i : Fin h, a i.castSucc, ih.mpr ⟨fun i ↦ a i.castSucc, fun i ↦ ha _, rfl⟩,
        a (Fin.last h), ha _, ?_⟩
      simp [Fin.sum_univ_castSucc]

/-- Any `Fin h`-tuple of elements in `A` has sum in `h • A`. -/
theorem sum_fin_mem_nsmul {M : Type*} [AddCommMonoid M] {h : ℕ} {A : Set M} {a : Fin h → M}
    (ha : ∀ i, a i ∈ A) : (∑ i, a i) ∈ h • A :=
  mem_nsmul_iff_fin.mpr ⟨a, ha, rfl⟩

/-- Prefix truncation for `h • A` in `ℕ`: membership of `n ≤ N` in `h • A` depends only on
`A ∩ Set.Iic N`. -/
theorem mem_nsmul_iff_inter_Iic {h n N : ℕ} (hnN : n ≤ N) (A : Set ℕ) :
    n ∈ h • A ↔ n ∈ h • (A ∩ Set.Iic N) := by
  constructor
  · intro hn
    obtain ⟨a, ha, hasum⟩ := mem_nsmul_iff_fin.mp hn
    refine mem_nsmul_iff_fin.mpr ⟨a, fun i ↦ ⟨ha i, ?_⟩, hasum⟩
    have hi_le : a i ≤ ∑ j, a j :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    exact Set.mem_Iic.mpr (hasum ▸ hi_le |>.trans hnN)
  · exact fun hn ↦ Set.nsmul_subset_nsmul_left Set.inter_subset_left hn

/-- Every natural number lies in `h • Set.univ` when `1 ≤ h`. -/
theorem isAsymptoticBasisOfOrder_univ {h : ℕ} (hh : 1 ≤ h) :
    (Set.univ : Set ℕ).IsAsymptoticBasisOfOrder h := by
  rw [isAsymptoticBasisOfOrder_iff]
  refine ⟨0, fun n _ ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
  rw [succ_nsmul]
  simpa [zero_add] using Set.add_mem_add (Set.zero_mem_nsmul (Set.mem_univ (0 : ℕ)))
    (Set.mem_univ n)

/-- No subset of `ℕ` is an asymptotic basis of order `0`. -/
@[simp]
theorem not_isAsymptoticBasisOfOrder_zero_order (A : Set ℕ) :
    ¬ A.IsAsymptoticBasisOfOrder 0 := by
  rw [isAsymptoticBasisOfOrder_iff]
  rintro ⟨N, hN⟩
  have h1 : N + 1 ∈ (0 : ℕ) • A := hN (N + 1) (Nat.le_succ N)
  rw [zero_nsmul, Set.mem_zero] at h1
  omega

/-- The empty set is not an asymptotic basis of any order `h`. -/
@[simp]
theorem not_isAsymptoticBasisOfOrder_empty (h : ℕ) :
    ¬ (∅ : Set ℕ).IsAsymptoticBasisOfOrder h := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact not_isAsymptoticBasisOfOrder_zero_order ∅
  · rw [isAsymptoticBasisOfOrder_iff]
    rintro ⟨N, hN⟩
    have h0 := hN N le_rfl
    rw [Set.nsmul_empty (by omega)] at h0
    exact h0

/-- A finite subset of `ℕ` cannot be an asymptotic basis of any order `h`. -/
theorem Finite.not_isAsymptoticBasisOfOrder {h : ℕ} {A : Set ℕ} (hA : A.Finite) :
    ¬ A.IsAsymptoticBasisOfOrder h := by
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · exact not_isAsymptoticBasisOfOrder_zero_order A
  · rcases A.eq_empty_or_nonempty with rfl | hAne
    · exact not_isAsymptoticBasisOfOrder_empty h
    · obtain ⟨M, hM⟩ := hA.bddAbove
      rw [isAsymptoticBasisOfOrder_iff]
      rintro ⟨N, hN⟩
      obtain ⟨a, ha, hasum⟩ := mem_nsmul_iff_fin.mp (hN (max N (h * M + 1)) (le_max_left _ _))
      have hsum_le : ∑ i : Fin h, a i ≤ ∑ _ : Fin h, M :=
        Finset.sum_le_sum fun i _ ↦ hM (ha i)
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_le
      omega

/-- Every asymptotic basis of order `h` is infinite. -/
theorem IsAsymptoticBasisOfOrder.infinite {h : ℕ} {A : Set ℕ}
    (hA : A.IsAsymptoticBasisOfOrder h) : A.Infinite :=
  fun hfin ↦ hfin.not_isAsymptoticBasisOfOrder hA

end SumsetTools

end Set

namespace Finset

/-- For any `a ∈ F : Finset ℕ`, strictly smaller elements of `F` form a proper subset of `F`. -/
theorem card_filter_lt_lt_card {F : Finset ℕ} {a : ℕ} (ha : a ∈ F) :
    (F.filter (· < a)).card < F.card := by
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub ↦ ?_⟩
  have hmem := hsub ha
  simp only [Finset.mem_filter, lt_self_iff_false, and_false] at hmem

/-- Selecting the element of a `Finset ℕ` at index `#(F.filter (· < a))` via `Finset.orderEmbOfFin`
recovers `a`. -/
theorem orderEmbOfFin_card_filter_lt {F : Finset ℕ} {a : ℕ} (ha : a ∈ F) :
    F.orderEmbOfFin rfl ⟨(F.filter (· < a)).card, card_filter_lt_lt_card ha⟩ = a := by
  have hmem : a ∈ Set.range (F.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact ha
  obtain ⟨m, hm⟩ := hmem
  have hcard : (F.filter (· < a)).card = (m : ℕ) := by
    have hfilt : F.filter (· < a) = (Finset.univ.filter (· < m)).image (F.orderEmbOfFin rfl) := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hxF, hxa⟩
        have hxrange : x ∈ Set.range (F.orderEmbOfFin rfl) := by
          rw [Finset.range_orderEmbOfFin]
          exact hxF
        obtain ⟨j, rfl⟩ := hxrange
        refine ⟨j, ?_, rfl⟩
        rw [← hm] at hxa
        exact (F.orderEmbOfFin rfl).lt_iff_lt.mp hxa
      · rintro ⟨j, hjm, rfl⟩
        refine ⟨Finset.orderEmbOfFin_mem F rfl j, ?_⟩
        rw [← hm]
        exact (F.orderEmbOfFin rfl).lt_iff_lt.mpr hjm
    rw [hfilt, Finset.card_image_of_injective _ (F.orderEmbOfFin rfl).injective]
    have hlt : Finset.univ.filter (· < m) = Finset.Iio m := by
      ext j
      simp
    rw [hlt, Fin.card_Iio]
  have hfin : (⟨(F.filter (· < a)).card, card_filter_lt_lt_card ha⟩ : Fin F.card) = m :=
    Fin.ext hcard
  rw [hfin, hm]

end Finset

namespace Set

/-! ### 3. Interval sumset covering -/

section IntervalSumset

/-- Sumset of two nonempty intervals `Set.Icc a b` and `Set.Icc c d` in `ℕ`. -/
theorem Icc_add_Icc_nat {a b c d : ℕ} (hab : a ≤ b) (hcd : c ≤ d) :
    Set.Icc a b + Set.Icc c d = Set.Icc (a + c) (b + d) := by
  ext z
  simp only [Set.mem_add, Set.mem_Icc]
  constructor
  · rintro ⟨x, ⟨hax, hxb⟩, y, ⟨hcy, hyd⟩, rfl⟩
    omega
  · rintro ⟨hac, hbd⟩
    by_cases hbc : z ≤ b + c
    · exact ⟨z - c, ⟨by omega, by omega⟩, c, ⟨le_rfl, hcd⟩, by omega⟩
    · exact ⟨b, ⟨hab, le_rfl⟩, z - b, ⟨by omega, by omega⟩, by omega⟩

/-- `m`-fold sumset of a nonempty interval `Set.Icc a b` in `ℕ`. -/
theorem nsmul_Icc_nat {a b : ℕ} (hab : a ≤ b) (m : ℕ) :
    m • Set.Icc a b = Set.Icc (m * a) (m * b) := by
  induction m with
  | zero =>
    rw [zero_nsmul, zero_mul, zero_mul]
    ext x
    simp
  | succ k ih =>
    rw [succ_nsmul, ih, Icc_add_Icc_nat (Nat.mul_le_mul_left k hab) hab,
      add_mul, add_mul, one_mul, one_mul]

/-- **Interval sumset covering**: if `u ≤ v`, `p ∈ S`, `Set.Icc u v ⊆ S`, and
`2 * u ≤ v + p + 1`, then for every `m ≥ 2`, `Set.Icc (u + (m - 1) * p) (m * v) ⊆ m • S`. -/
theorem Icc_add_mul_subset_nsmul {S : Set ℕ} {p u v m : ℕ} (huv : u ≤ v)
    (hp : p ∈ S) (hIcc : Set.Icc u v ⊆ S) (hv : 2 * u ≤ v + p + 1) (hm : 2 ≤ m) :
    Set.Icc (u + (m - 1) * p) (m * v) ⊆ m • S := by
  have hIr : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      Set.Icc (r * u + (m - r) * p) (r * v + (m - r) * p) ⊆ m • S := by
    intro r hr1 hrm
    have hsub : r • Set.Icc u v + (m - r) • ({p} : Set ℕ) ⊆ m • S := by
      have hm_eq : r + (m - r) = m := Nat.add_sub_cancel' hrm
      calc r • Set.Icc u v + (m - r) • ({p} : Set ℕ)
          ⊆ r • S + (m - r) • S := Set.add_subset_add (Set.nsmul_subset_nsmul_left hIcc)
            (Set.nsmul_subset_nsmul_left (Set.singleton_subset_iff.mpr hp))
        _ = (r + (m - r)) • S := (add_nsmul S r (m - r)).symm
        _ = m • S := by rw [hm_eq]
    rw [nsmul_Icc_nat huv r, Set.nsmul_singleton, smul_eq_mul,
      ← Set.Icc_self ((m - r) * p), Icc_add_Icc_nat (Nat.mul_le_mul_left r huv) le_rfl] at hsub
    exact hsub
  have hprefix : ∀ r : ℕ, 1 ≤ r → r ≤ m →
      Set.Icc (u + (m - 1) * p) (r * v + (m - r) * p) ⊆ m • S := by
    intro r hr1
    induction r, hr1 using Nat.le_induction with
    | base =>
      intro h1m
      simpa using hIr 1 le_rfl h1m
    | succ k hk ih =>
      intro hk1m n hn
      have hkm : k ≤ m := Nat.le_of_succ_le hk1m
      by_cases hnk : n ≤ k * v + (m - k) * p
      · exact ih hkm ⟨hn.1, hnk⟩
      · refine hIr (k + 1) (Nat.succ_le_succ (Nat.zero_le k)) hk1m ⟨?_, hn.2⟩
        have hk_gap : (k + 1) * u + (m - (k + 1)) * p ≤ k * v + (m - k) * p + 1 := by
          obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
          have hmk_eq : m - (j + 1) = (m - (j + 2)) + 1 := by omega
          have h_prev : j * u ≤ j * v := Nat.mul_le_mul_left j huv
          rw [hmk_eq]
          nlinarith
        omega
  simpa using hprefix m (by omega) le_rfl

/-- Zero-shift specialization of `Set.Icc_add_mul_subset_nsmul`: if `u ≤ v`, `0 ∈ S`,
`Set.Icc u v ⊆ S`, and `2 * u ≤ v + 1`, then `Set.Icc u (m * v) ⊆ m • S` for every `m ≥ 2`. -/
theorem Icc_subset_nsmul_of_zero_mem {S : Set ℕ} {u v m : ℕ} (huv : u ≤ v)
    (h0 : 0 ∈ S) (hIcc : Set.Icc u v ⊆ S) (hv : 2 * u ≤ v + 1) (hm : 2 ≤ m) :
    Set.Icc u (m * v) ⊆ m • S := by
  simpa using Icc_add_mul_subset_nsmul huv h0 hIcc (by omega) hm

end IntervalSumset

/-! ### 4. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- `Set.univ` is an asymptotic basis of order `h` for `h ≥ 2`, yet it is not minimal (removing
`0` still leaves an asymptotic basis of order `h`). -/
theorem not_isMinAsymptoticBasisOfOrder_univ {h : ℕ} (hh : 2 ≤ h) :
    (Set.univ : Set ℕ).IsAsymptoticBasisOfOrder h ∧
      ¬ (Set.univ : Set ℕ).IsMinAsymptoticBasisOfOrder h := by
  refine ⟨isAsymptoticBasisOfOrder_univ (by omega), fun hmin ↦ ?_⟩
  apply hmin.not_isAsymptoticBasisOfOrder_diff_singleton (Set.mem_univ 0)
  rw [isAsymptoticBasisOfOrder_iff]
  refine ⟨h, fun n hn ↦ ?_⟩
  have hsub : Set.Ici 1 ⊆ (Set.univ : Set ℕ) \ {0} := fun x hx ↦ by
    have hx1 : 1 ≤ x := hx
    exact ⟨trivial, Set.notMem_singleton_iff.mpr (by omega)⟩
  refine Set.nsmul_subset_nsmul_left hsub ?_
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hh
  subst hk
  refine mem_nsmul_iff_fin.mpr ⟨Fin.cons (n - (k + 1)) (fun _ ↦ 1), fun i ↦ ?_, ?_⟩
  · refine Fin.cases ?_ (fun _ ↦ by simp) i
    simp only [Fin.cons_zero, Set.mem_Ici]
    omega
  · simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega

/-- The set of even natural numbers is an asymptotic nonbasis of order `2`. -/
theorem isAsymptoticNonbasisOfOrder_even_two :
    {n : ℕ | Even n}.IsAsymptoticNonbasisOfOrder 2 := by
  rw [isAsymptoticNonbasisOfOrder_iff]
  intro N
  refine ⟨2 * N + 1, by omega, fun hmem ↦ ?_⟩
  rw [two_nsmul, Set.mem_add] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := hmem
  have heven : Even (2 * N + 1) := hab ▸ ha.add hb
  exact Nat.not_even_bit1 N heven

/-- The set of even natural numbers is a maximal asymptotic nonbasis of order `2`. -/
theorem isMaxAsymptoticNonbasisOfOrder_even_two :
    {n : ℕ | Even n}.IsMaxAsymptoticNonbasisOfOrder 2 := by
  refine ⟨isAsymptoticNonbasisOfOrder_even_two, fun b hb ↦ ?_⟩
  rw [isAsymptoticBasisOfOrder_iff]
  refine ⟨b, fun n hn ↦ ?_⟩
  rw [two_nsmul, Set.mem_add]
  rcases Nat.even_or_odd n with he | ho
  · exact ⟨0, Set.mem_insert_of_mem b (Set.mem_ofPred.mpr Even.zero), n,
      Set.mem_insert_of_mem b (Set.mem_ofPred.mpr he), zero_add n⟩
  · have hb_odd : Odd b := Nat.not_even_iff_odd.mp hb
    have hnb : Even (n - b) := by
      rcases ho with ⟨k, rfl⟩
      rcases hb_odd with ⟨m, rfl⟩
      refine ⟨k - m, ?_⟩
      omega
    exact ⟨b, Set.mem_insert b _, n - b, Set.mem_insert_of_mem b (Set.mem_ofPred.mpr hnb),
      Nat.add_sub_cancel' hn⟩

/-- The set `4 * ℕ` is an asymptotic nonbasis of order `2` that is not maximal (adjoining `2`
still leaves all sums even). -/
theorem not_isMaxAsymptoticNonbasisOfOrder_four_mul_two :
    {n : ℕ | 4 ∣ n}.IsAsymptoticNonbasisOfOrder 2 ∧
      ¬ {n : ℕ | 4 ∣ n}.IsMaxAsymptoticNonbasisOfOrder 2 := by
  have hsub : {n : ℕ | 4 ∣ n} ⊆ {n : ℕ | Even n} := fun n ⟨k, hk⟩ ↦ ⟨2 * k, by omega⟩
  refine ⟨IsAsymptoticNonbasisOfOrder.mono hsub isAsymptoticNonbasisOfOrder_even_two,
    fun hmax ↦ ?_⟩
  have h2not : (2 : ℕ) ∉ {n : ℕ | 4 ∣ n} := by decide
  have hsub2 : insert (2 : ℕ) {n : ℕ | 4 ∣ n} ⊆ {n : ℕ | Even n} := by
    rintro x (rfl | hx)
    · exact ⟨1, rfl⟩
    · exact hsub hx
  exact IsAsymptoticNonbasisOfOrder.mono hsub2 isAsymptoticNonbasisOfOrder_even_two
    (hmax.isAsymptoticBasisOfOrder_insert h2not)

/-- Sharpness of `Set.Icc_add_mul_subset_nsmul`: for `p = 0`, `u = 3`, `v = 4`, `S = {0, 3, 4}`,
and `m = 2`, we have `v + p + 1 = 5 < 6 = 2 * u` and `5 ∉ 2 • S`. -/
theorem not_Icc_add_mul_subset_nsmul_of_gt :
    let S : Set ℕ := {0, 3, 4}
    (0 : ℕ) ∈ S ∧ Set.Icc 3 4 ⊆ S ∧ ¬ Set.Icc 3 8 ⊆ 2 • S := by
  refine ⟨by simp, fun x hx ↦ ?_, fun hsub ↦ ?_⟩
  · simp only [Set.mem_Icc] at hx
    have hcases : x = 3 ∨ x = 4 := by omega
    rcases hcases with rfl | rfl <;> simp
  · have h5 : (5 : ℕ) ∈ (2 : ℕ) • ({0, 3, 4} : Set ℕ) := hsub ⟨by omega, by omega⟩
    rw [two_nsmul, Set.mem_add] at h5
    rcases h5 with ⟨a, ha, b, hb, hab⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    omega

end Witnesses

end Set
