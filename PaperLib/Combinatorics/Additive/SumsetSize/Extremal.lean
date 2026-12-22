module

public import PaperLib.Combinatorics.Additive.SumsetSize.Basic
public import Mathlib.Data.ZMod.Defs

import Mathlib.Algebra.Group.Action.Pointwise.Finset
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Extremal Values and Small-Parameter Evaluations of Sumset-Size Sets

This module establishes the extremal values and exact small-parameter evaluations of
`Finset.nsmulSumsetSizeSet`:
1. **Base-`g` uniqueness and extremals**: `Finset.eq_of_sum_range_mul_pow_lt`,
   `Finset.card_nsmul_geom_pow_nat`, `Finset.isLeast_sumsetSizeSet_int`,
   `Finset.isGreatest_sumsetSizeSet_int`, `Finset.isLeast_sumsetSizeSet_real`, and
   `Finset.isGreatest_sumsetSizeSet_real`.
2. **Small-parameter characterizations**: exact formulas for `h ∈ {0, 1}` and `k ∈ {0, 1, 2}`,
   bounded-interval realization `Finset.exists_two_nsmul_subset_range_pow`, the twofold interval
   theorem `Finset.sumsetSizeSet_int_two_left`, and the threefold 3-element classification
   `Finset.sumsetSizeSet_int_three_three` (`{7, 9, 10}`).
3. **Boundary sharpness**: torsion witness `ZMod.two_mem_sumsetSizeSet_two` and empty-set witness
   `Finset.zero_mem_sumsetSizeSet_int_zero`.

## Main declarations

* `Finset.eq_of_sum_range_mul_pow_lt`, `Finset.card_nsmul_geom_pow_nat`.
* `Finset.isLeast_sumsetSizeSet_int`, `Finset.isGreatest_sumsetSizeSet_int`,
  `Finset.isLeast_sumsetSizeSet_real`, `Finset.isGreatest_sumsetSizeSet_real`.
* `Finset.sumsetSizeSet_zero_left`, `Finset.sumsetSizeSet_one_left`,
  `Finset.sumsetSizeSet_zero_right`, `Finset.sumsetSizeSet_one_right`,
  `Finset.sumsetSizeSet_two_right_of_linearOrder`, `Finset.sumsetSizeSet_int_two_right`.
* `Finset.exists_two_nsmul_subset_range_pow`, `Finset.sumsetSizeSet_int_two_left`,
  `Finset.sumsetSizeSet_int_three_three`.
* `ZMod.two_mem_sumsetSizeSet_two`, `Finset.zero_mem_sumsetSizeSet_int_zero`.

## References

* Melvyn B. Nathanson, *Compression and complexity for sumset sizes in additive number theory*,
  arXiv:2505.20998 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Pointwise

namespace Finset

section Extremals

private lemma nsmul_range_nat_eq {h k : ℕ} (hk : 1 ≤ k) :
    h • Finset.range k = Finset.range (h * (k - 1) + 1) := by
  induction h with
  | zero => simp [Finset.range_one]; rfl
  | succ m ih =>
    rw [succ_nsmul, ih]; ext z; simp only [mem_add, mem_range]
    refine ⟨by rintro ⟨x, hx, y, hy, rfl⟩; rw [Nat.add_one_mul]; omega, fun hz ↦ ?_⟩
    by_cases hz_lo : z < m * (k - 1) + 1
    · exact ⟨z, hz_lo, 0, hk, by omega⟩
    · refine ⟨m * (k - 1), by omega, z - m * (k - 1), ?_, by omega⟩
      rw [Nat.add_one_mul] at hz; omega

private lemma card_nsmul_range_nat {h k : ℕ} (hk : 1 ≤ k) :
    #(h • Finset.range k) = h * k - h + 1 := by
  rw [nsmul_range_nat_eq hk, card_range, Nat.mul_sub_left_distrib, mul_one]

/-- Uniqueness of base-`g` expansions `∑ i < k, c i * g ^ i` with digits `< g`. -/
theorem eq_of_sum_range_mul_pow_lt {g : ℕ} (hg : 0 < g) {k : ℕ} {c c' : ℕ → ℕ}
    (hc : ∀ i < k, c i < g) (hc' : ∀ i < k, c' i < g)
    (hsum : ∑ i ∈ Finset.range k, c i * g ^ i = ∑ i ∈ Finset.range k, c' i * g ^ i) :
    ∀ i < k, c i = c' i := by
  induction k generalizing c c' with
  | zero => intro i hi; exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at hsum
    have hsplit (d : ℕ → ℕ) : ∑ i ∈ Finset.range k, d (i + 1) * g ^ (i + 1) =
        g * ∑ i ∈ Finset.range k, d (i + 1) * g ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [pow_succ', mul_left_comm]
    rw [hsplit c, hsplit c', pow_zero, mul_one] at hsum
    have h0 : c 0 = c' 0 := by
      simpa [Nat.mul_add_mod, Nat.mod_eq_of_lt (hc 0 (Nat.zero_lt_succ k)),
        Nat.mod_eq_of_lt (hc' 0 (Nat.zero_lt_succ k))] using congr_arg (· % g) hsum
    have hih := ih (fun i hi ↦ hc (i + 1) (Nat.succ_lt_succ hi))
      (fun i hi ↦ hc' (i + 1) (Nat.succ_lt_succ hi)) (Nat.mul_left_cancel hg (by omega))
    intro i hi; rcases i with _ | j; exacts [h0, hih j (Nat.lt_of_succ_lt_succ hi)]

/-- Geometric progression `{(h + 2)^i | i < k}` achieves stars-and-bars maximum cardinality. -/
theorem card_nsmul_geom_pow_nat (h k : ℕ) :
    #(h • ((Finset.range k).image fun i ↦ (h + 2) ^ i)) = (k + h - 1).choose h := by
  let g : ℕ := h + 2
  let p : ℕ → ℕ := fun i ↦ g ^ i
  have hp_inj : Function.Injective p := Nat.pow_right_injective (by omega : 2 ≤ g)
  let A : Finset ℕ := (Finset.range k).image p
  rw [← image_finsuppAntidiag_sum_eq_nsmul A h, Finset.card_image_of_injOn,
    card_finsuppAntidiag_nat_eq_choose, Finset.card_image_of_injective _ hp_inj, Finset.card_range]
  intro f₁ hf₁ f₂ hf₂ heq
  rw [mem_coe, mem_finsuppAntidiag] at hf₁ hf₂
  have hrew (f : ℕ →₀ ℕ) : ∑ x ∈ A, f x • x = ∑ i ∈ Finset.range k, f (p i) * g ^ i := by
    rw [Finset.sum_image (fun i _ j _ hij ↦ hp_inj hij)]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [p]
  have hlt (f : ℕ →₀ ℕ) (hf : ∑ x ∈ A, f x = h) (i : ℕ) (hi : i < k) : f (p i) < g := by
    have := Finset.single_le_sum (f := (f : ℕ → ℕ)) (fun _ _ ↦ Nat.zero_le _)
      (mem_image_of_mem p (mem_range.mpr hi))
    dsimp [A] at hf
    omega
  have hcoeff := eq_of_sum_range_mul_pow_lt (by omega : 0 < g) (hlt f₁ hf₁.1) (hlt f₂ hf₂.1)
    ((hrew f₁).symm.trans (heq.trans (hrew f₂)))
  ext x
  by_cases hx : x ∈ A
  · obtain ⟨i, hi, rfl⟩ := mem_image.mp hx; exact hcoeff i (mem_range.mp hi)
  · rw [Finsupp.notMem_support_iff.mp (fun hm ↦ hx (hf₁.2 hm)),
      Finsupp.notMem_support_iff.mp (fun hm ↦ hx (hf₂.2 hm))]

/-- Minimum element of `Finset.nsmulSumsetSizeSet ℤ h k` for `1 ≤ k`. -/
theorem isLeast_sumsetSizeSet_int {h k : ℕ} (hk : 1 ≤ k) :
    IsLeast (nsmulSumsetSizeSet ℤ h k) (h * k - h + 1) := by
  refine ⟨?_, fun t ht ↦ (sumsetSizeSet_subset_Icc_of_linearOrder ℤ hk ht).1⟩
  rw [← sumsetSizeSet_nat_eq_int]
  simpa [card_nsmul_range_nat hk] using card_nsmul_mem_sumsetSizeSet h (Finset.range k)

/-- Maximum element of `Finset.nsmulSumsetSizeSet ℤ h k`. -/
theorem isGreatest_sumsetSizeSet_int (h k : ℕ) :
    IsGreatest (nsmulSumsetSizeSet ℤ h k) ((k + h - 1).choose h) := by
  refine ⟨?_, fun t ht ↦ sumsetSizeSet_subset_Iic ℤ h k ht⟩
  rw [← sumsetSizeSet_nat_eq_int]
  have hcard : #((Finset.range k).image fun i ↦ (h + 2) ^ i) = k := by
    rw [Finset.card_image_of_injective _ (Nat.pow_right_injective (by omega)), Finset.card_range]
  simpa [hcard, card_nsmul_geom_pow_nat] using
    card_nsmul_mem_sumsetSizeSet h ((Finset.range k).image fun i ↦ (h + 2) ^ i)

/-- Minimum element of `Finset.nsmulSumsetSizeSet ℝ h k` for `1 ≤ k`. -/
theorem isLeast_sumsetSizeSet_real {h k : ℕ} (hk : 1 ≤ k) :
    IsLeast (nsmulSumsetSizeSet ℝ h k) (h * k - h + 1) :=
  ⟨sumsetSizeSet_int_subset_real h k (isLeast_sumsetSizeSet_int hk).1,
    fun _ ht ↦ (sumsetSizeSet_subset_Icc_of_linearOrder ℝ hk ht).1⟩

/-- Maximum element of `Finset.nsmulSumsetSizeSet ℝ h k`. -/
theorem isGreatest_sumsetSizeSet_real (h k : ℕ) :
    IsGreatest (nsmulSumsetSizeSet ℝ h k) ((k + h - 1).choose h) :=
  ⟨sumsetSizeSet_int_subset_real h k (isGreatest_sumsetSizeSet_int h k).1,
    fun _ ht ↦ sumsetSizeSet_subset_Iic ℝ h k ht⟩

end Extremals

section SmallParameters

@[simp] theorem sumsetSizeSet_zero_left (X : Type*) [AddCommMonoid X] [Infinite X] (k : ℕ) :
    nsmulSumsetSizeSet X 0 k = {1} := by
  classical
  ext t
  simp only [mem_nsmulSumsetSizeSet_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, _, h⟩ ↦ by simpa using h.symm, fun h ↦
    let ⟨A, hA⟩ := Infinite.exists_subset_card_eq X k; ⟨A, hA, by simp [h]⟩⟩

@[simp] theorem sumsetSizeSet_one_left (X : Type*) [AddCommMonoid X] [Infinite X] (k : ℕ) :
    nsmulSumsetSizeSet X 1 k = {k} := by
  classical
  ext t
  simp only [mem_nsmulSumsetSizeSet_iff, Set.mem_singleton_iff, one_nsmul]
  exact ⟨fun ⟨_, h1, h2⟩ ↦ h2.symm.trans h1, fun h ↦
    let ⟨A, hA⟩ := Infinite.exists_subset_card_eq X k; ⟨A, hA, hA.trans h.symm⟩⟩

@[simp] theorem sumsetSizeSet_zero_right (X : Type*) [AddCommMonoid X] (h : ℕ) :
    nsmulSumsetSizeSet X h 0 = if h = 0 then {1} else {0} := by
  classical
  ext t
  rw [mem_nsmulSumsetSizeSet_iff]
  simp only [card_eq_zero]
  rcases Nat.eq_zero_or_pos h with rfl | hh
  · simp [eq_comm]
  · simp [Nat.ne_of_gt hh, nsmul_empty, eq_comm]

@[simp] theorem sumsetSizeSet_one_right (X : Type*) [AddCommMonoid X] (h : ℕ) :
    nsmulSumsetSizeSet X h 1 = {1} := by
  classical
  ext t
  simp only [mem_nsmulSumsetSizeSet_iff, Set.mem_singleton_iff]
  exact ⟨by rintro ⟨A, hA, rfl⟩; obtain ⟨a, rfl⟩ := card_eq_one.mp hA; simp,
    fun ht ↦ ⟨{0}, card_singleton 0, by simp [ht]⟩⟩

/-- Every `2`-element set in a nontrivial linearly ordered cancellative monoid satisfies
`#(h • A) = h + 1`. -/
theorem sumsetSizeSet_two_right_of_linearOrder (X : Type*) [AddCommMonoid X] [LinearOrder X]
    [IsOrderedCancelAddMonoid X] [Nontrivial X] (h : ℕ) : nsmulSumsetSizeSet X h 2 = {h + 1} := by
  have hch : (2 + h - 1).choose h = h + 1 := by
    rw [show 2 + h - 1 = h + 1 by omega, Nat.choose_succ_self_right]
  ext t
  simp only [mem_nsmulSumsetSizeSet_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    have hle := (card_nsmul_le_choose_add_sub_one h A).trans_eq (by rw [hA, hch])
    have hge := le_card_nsmul_of_linearOrder (Finset.card_pos.mp (by rw [hA]; omega)) h
    rw [hA, mul_comm h 2, Nat.two_mul, Nat.add_sub_cancel] at hge
    exact le_antisymm hle hge
  · rintro rfl
    obtain ⟨x, y, hxy⟩ := exists_pair_ne X
    have hcard : #({x, y} : Finset X) = 2 := Finset.card_pair hxy
    have hle :=
      (card_nsmul_le_choose_add_sub_one h ({x, y} : Finset X)).trans_eq (by rw [hcard, hch])
    have hge := le_card_nsmul_of_linearOrder
      (⟨x, mem_insert_self _ _⟩ : ({x, y} : Finset X).Nonempty) h
    rw [hcard, mul_comm h 2, Nat.two_mul, Nat.add_sub_cancel] at hge
    exact ⟨{x, y}, hcard, le_antisymm hle hge⟩

@[simp] theorem sumsetSizeSet_int_two_right (h : ℕ) : nsmulSumsetSizeSet ℤ h 2 = {h + 1} :=
  sumsetSizeSet_two_right_of_linearOrder ℤ h

private lemma card_two_nsmul_range_insert_nat {k d : ℕ} (hk : 2 ≤ k) (hd1 : 1 ≤ d)
    (hdk : d ≤ k - 1) : #(2 • insert (k + d : ℕ) (Finset.range k)) = 2 * k + d + 1 := by
  have h2_eq : 2 • insert (k + d : ℕ) (Finset.range k) =
      insert (2 * (k + d)) (Finset.range (2 * k + d)) := by
    ext z
    simp only [two_nsmul, mem_add, mem_insert, mem_range]
    constructor
    · rintro ⟨x, rfl | hx, y, rfl | hy, rfl⟩ <;> [exact Or.inl (by omega);
        exact Or.inr (by omega); exact Or.inr (by omega); exact Or.inr (by omega)]
    · rintro (rfl | hz)
      · exact ⟨k + d, Or.inl rfl, k + d, Or.inl rfl, by omega⟩
      · by_cases hz1 : z < k
        · exact ⟨z, Or.inr hz1, 0, Or.inr (by omega), by omega⟩
        · by_cases hz2 : z < 2 * k - 1
          · exact ⟨k - 1, Or.inr (by omega), z - (k - 1), Or.inr (by omega), by omega⟩
          · exact ⟨k + d, Or.inl rfl, z - (k + d), Or.inr (by omega), by omega⟩
  rw [h2_eq, card_insert_of_notMem (by simp; omega), card_range]

private lemma card_two_nsmul_insert_large_nat {A : Finset ℕ} {b : ℕ}
    (hb : ∀ x ∈ A, 2 * x < b) : #(2 • insert b A) = #(2 • A) + #A + 1 := by
  have hdecomp : 2 • insert b A = (2 • A) ∪ (b +ᵥ A) ∪ {2 * b} := by
    ext z
    simp only [two_nsmul, mem_union, mem_add, mem_insert, mem_vadd_finset, vadd_eq_add,
      mem_singleton]
    exact ⟨by rintro ⟨x, rfl | hx, y, rfl | hy, rfl⟩ <;>
        [exact Or.inr (by omega); exact Or.inl (Or.inr ⟨y, hy, rfl⟩);
         exact Or.inl (Or.inr ⟨x, hx, by omega⟩); exact Or.inl (Or.inl ⟨x, hx, y, hy, rfl⟩)],
      by rintro ((⟨x, hx, y, hy, rfl⟩ | ⟨x, hx, rfl⟩) | rfl) <;>
        [exact ⟨x, Or.inr hx, y, Or.inr hy, rfl⟩; exact ⟨b, Or.inl rfl, x, Or.inr hx, rfl⟩;
         exact ⟨b, Or.inl rfl, b, Or.inl rfl, by omega⟩]⟩
  have hdisj1 : Disjoint (2 • A) (b +ᵥ A) := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
    rw [two_nsmul, mem_add] at hz1; rw [mem_vadd_finset] at hz2
    obtain ⟨x, hx, y, hy, rfl⟩ := hz1; obtain ⟨w, _, hzw⟩ := hz2
    have := hb x hx; have := hb y hy; simp only [vadd_eq_add] at hzw; omega
  have hdisj2 : Disjoint ((2 • A) ∪ (b +ᵥ A)) {2 * b} := Finset.disjoint_right.mpr fun z hz ↦ by
    rw [mem_singleton.mp hz, mem_union]
    rintro (hz1 | hz2)
    · rw [two_nsmul, mem_add] at hz1; obtain ⟨x, hx, y, hy, _⟩ := hz1
      have := hb x hx; have := hb y hy; omega
    · rw [mem_vadd_finset] at hz2; obtain ⟨x, hx, hxb⟩ := hz2
      have := hb x hx; simp only [vadd_eq_add] at hxb; omega
  rw [hdecomp, card_union_of_disjoint hdisj2, card_union_of_disjoint hdisj1,
    card_vadd_finset, card_singleton]

/-- Bounded-interval realization for twofold integer sumsets inside `[0, 2^k - 1]`. -/
theorem exists_two_nsmul_subset_range_pow {k : ℕ} (hk : 1 ≤ k) {t : ℕ}
    (ht : t ∈ Set.Icc (2 * k - 1) ((k + 1).choose 2)) :
    ∃ A : Finset ℕ, A ⊆ Finset.range (2 ^ k) ∧ #A = k ∧ #(2 • A) = t := by
  induction k, hk using Nat.le_induction generalizing t with
  | base =>
    rw [Set.mem_Icc] at ht
    have hch : (1 + 1).choose 2 = 1 := by decide
    have ht1 : t = 1 := by omega
    subst ht1
    exact ⟨{0}, by simp [Finset.singleton_subset_iff], rfl, by simp⟩
  | succ m hm ih =>
    rw [Set.mem_Icc] at ht
    have hch_succ : (m + 1 + 1).choose 2 = (m + 1).choose 2 + (m + 1) := by
      rw [Nat.choose_succ_succ (m + 1) 1, Nat.choose_one_right, add_comm]
    have hpow_gt : 2 * m < 2 ^ (m + 1) := by
      have h1 : m < 2 ^ m := Nat.lt_two_pow_self
      rw [Nat.pow_succ']
      omega
    have hm1_lt : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    by_cases hsmall : t ≤ 3 * m
    · by_cases hmin : t = 2 * (m + 1) - 1
      · subst hmin
        refine ⟨Finset.range (m + 1), Finset.range_mono hm1_lt.le, card_range _, ?_⟩
        rw [card_nsmul_range_nat (by omega)]
        omega
      · let d : ℕ := t - (2 * m + 1)
        have hdm : 2 ≤ m := by omega
        have hd1 : 1 ≤ d := by omega
        have hdk : d ≤ m - 1 := by omega
        refine ⟨insert (m + d) (Finset.range m), fun x hx ↦ ?_,
          by rw [card_insert_of_notMem (by simp), card_range], ?_⟩
        · rw [mem_insert, mem_range] at hx
          rcases hx with rfl | hx <;> rw [mem_range] <;> omega
        · rw [card_two_nsmul_range_insert_nat hdm hd1 hdk]
          omega
    · have ht_lo : 2 * m - 1 ≤ t - (m + 1) := by omega
      have ht_hi : t - (m + 1) ≤ (m + 1).choose 2 := by rw [hch_succ] at ht; omega
      obtain ⟨A, hA_rng, hA_card, hA_sum⟩ := ih ⟨ht_lo, ht_hi⟩
      let b : ℕ := 2 * (A.sup id) + 1
      have hb : ∀ x ∈ A, 2 * x < b := fun x hx ↦ by
        have := Finset.le_sup (f := id) hx
        dsimp [id] at this
        omega
      have hsup_lt : A.sup id < 2 ^ m :=
        (Finset.sup_lt_iff (Nat.pow_pos (by omega : 0 < 2))).mpr fun x hx ↦
          mem_range.mp (hA_rng hx)
      refine ⟨insert b A, fun x hx ↦ ?_,
        by rw [card_insert_of_notMem (fun hm' ↦ by have := hb b hm'; omega), hA_card], ?_⟩
      · rw [mem_insert] at hx
        rcases hx with rfl | hx
        · rw [mem_range]; dsimp [b]; rw [Nat.pow_succ']; omega
        · exact mem_range.mpr ((mem_range.mp (hA_rng hx)).trans_le
            (Nat.pow_le_pow_right (by omega) (Nat.le_succ m)))
      · rw [card_two_nsmul_insert_large_nat hb, hA_sum, hA_card]
        omega

/-- Exact characterization `Finset.nsmulSumsetSizeSet ℤ 2 k =
Set.Icc (2 * k - 1) ((k + 1).choose 2)` for `1 ≤ k`. -/
theorem sumsetSizeSet_int_two_left {k : ℕ} (hk : 1 ≤ k) :
    nsmulSumsetSizeSet ℤ 2 k = Set.Icc (2 * k - 1) ((k + 1).choose 2) := by
  rw [← sumsetSizeSet_nat_eq_int]
  apply Set.Subset.antisymm
  · simpa [show 2 * k - 2 + 1 = 2 * k - 1 by omega, show k + 2 - 1 = k + 1 by omega] using
      sumsetSizeSet_subset_Icc_of_linearOrder ℕ hk (h := 2)
  · intro t ht
    obtain ⟨A, _, hcard, hsum⟩ := exists_two_nsmul_subset_range_pow hk ht
    exact mem_nsmulSumsetSizeSet_iff.mpr ⟨A, hcard, hsum⟩

/-- Cardinality classification of `3 • {0, u, v}` for integers `0 < u < v`. -/
theorem card_three_nsmul_zero_pair {u v : ℤ} (hu : 0 < u) (huv : u < v) :
    let S7 : Finset ℤ := {0, u, 2 * u, u + v, 2 * v, u + 2 * v, 3 * v}
    #((3 : ℕ) • ({0, u, v} : Finset ℤ)) =
      if v = 2 * u then 7 else if 3 * u ∈ insert (2 * u + v) (insert v S7) then 9 else 10 := by
  intro S7
  have hS7_card : #S7 = 7 := by
    have h1 : (0 : ℤ) ∉ ({u, 2 * u, u + v, 2 * v, u + 2 * v, 3 * v} : Finset ℤ) := by
      simp only [mem_insert, mem_singleton]; omega
    have h2 : u ∉ ({2 * u, u + v, 2 * v, u + 2 * v, 3 * v} : Finset ℤ) := by
      simp only [mem_insert, mem_singleton]; omega
    have h3 : 2 * u ∉ ({u + v, 2 * v, u + 2 * v, 3 * v} : Finset ℤ) := by
      simp only [mem_insert, mem_singleton]; omega
    have h4 : u + v ∉ ({2 * v, u + 2 * v, 3 * v} : Finset ℤ) := by
      simp only [mem_insert, mem_singleton]; omega
    have h5 : 2 * v ∉ ({u + 2 * v, 3 * v} : Finset ℤ) := by
      simp only [mem_insert, mem_singleton]; omega
    have h6 : u + 2 * v ∉ ({3 * v} : Finset ℤ) := by
      simp only [mem_singleton]; omega
    simp only [S7, card_insert_of_notMem h1, card_insert_of_notMem h2, card_insert_of_notMem h3,
      card_insert_of_notMem h4, card_insert_of_notMem h5, card_insert_of_notMem h6, card_singleton]
  have h3_eq : (3 : ℕ) • ({0, u, v} : Finset ℤ) =
      insert (3 * u) (insert (2 * u + v) (insert v S7)) := by
    rw [show (3 : ℕ) = 1 + (1 + 1) from rfl, add_nsmul, add_nsmul, one_nsmul]
    ext w
    simp only [S7, mem_add, mem_insert, mem_singleton]
    constructor
    · rintro ⟨x, rfl | rfl | rfl, y, ⟨y', rfl | rfl | rfl, z, rfl | rfl | rfl, rfl⟩, rfl⟩ <;>
        omega
    · rintro (hw | hw | hw | hw | hw | hw | hw | hw | hw | hw) <;> rw [hw]
      · exact ⟨u, Or.inr (Or.inl rfl), 2 * u, ⟨u, Or.inr (Or.inl rfl), u, Or.inr (Or.inl rfl),
          by omega⟩, by omega⟩
      · exact ⟨u, Or.inr (Or.inl rfl), u + v, ⟨u, Or.inr (Or.inl rfl), v, Or.inr (Or.inr rfl),
          rfl⟩, by omega⟩
      · exact ⟨0, Or.inl rfl, v, ⟨0, Or.inl rfl, v, Or.inr (Or.inr rfl), by omega⟩, by omega⟩
      · exact ⟨0, Or.inl rfl, 0, ⟨0, Or.inl rfl, 0, Or.inl rfl, by omega⟩, by omega⟩
      · exact ⟨0, Or.inl rfl, u, ⟨0, Or.inl rfl, u, Or.inr (Or.inl rfl), by omega⟩, by omega⟩
      · exact ⟨0, Or.inl rfl, 2 * u, ⟨u, Or.inr (Or.inl rfl), u, Or.inr (Or.inl rfl),
          by omega⟩, by omega⟩
      · exact ⟨0, Or.inl rfl, u + v, ⟨u, Or.inr (Or.inl rfl), v, Or.inr (Or.inr rfl), rfl⟩,
          by omega⟩
      · exact ⟨0, Or.inl rfl, 2 * v, ⟨v, Or.inr (Or.inr rfl), v, Or.inr (Or.inr rfl),
          by omega⟩, by omega⟩
      · exact ⟨u, Or.inr (Or.inl rfl), 2 * v, ⟨v, Or.inr (Or.inr rfl), v, Or.inr (Or.inr rfl),
          by omega⟩, by omega⟩
      · exact ⟨v, Or.inr (Or.inr rfl), 2 * v, ⟨v, Or.inr (Or.inr rfl), v, Or.inr (Or.inr rfl),
          by omega⟩, by omega⟩
  rw [h3_eq]
  split_ifs with hv h3u
  · rw [show insert (3 * u) (insert (2 * u + v) (insert v S7)) = S7 by
      have hv_mem : v ∈ S7 := by
        simp only [S7, mem_insert, mem_singleton]; exact Or.inr (Or.inr (Or.inl hv))
      have h2uv_mem : 2 * u + v ∈ S7 := by
        simp only [S7, mem_insert, mem_singleton]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
      have h3u_mem : 3 * u ∈ S7 := by
        simp only [S7, mem_insert, mem_singleton]
        exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      rw [insert_eq_of_mem hv_mem, insert_eq_of_mem h2uv_mem, insert_eq_of_mem h3u_mem]]
    exact hS7_card
  · have hv_not : v ∉ S7 := by simp only [S7, mem_insert, mem_singleton]; omega
    have h2uv_not : 2 * u + v ∉ insert v S7 := by simp only [S7, mem_insert, mem_singleton]; omega
    rw [card_insert_of_mem h3u, card_insert_of_notMem h2uv_not, card_insert_of_notMem hv_not,
      hS7_card]
  · have hv_not : v ∉ S7 := by simp only [S7, mem_insert, mem_singleton]; omega
    have h2uv_not : 2 * u + v ∉ insert v S7 := by simp only [S7, mem_insert, mem_singleton]; omega
    rw [card_insert_of_notMem h3u, card_insert_of_notMem h2uv_not, card_insert_of_notMem hv_not,
      hS7_card]

/-- Exact characterization `Finset.nsmulSumsetSizeSet ℤ 3 3 = {7, 9, 10}`. -/
theorem sumsetSizeSet_int_three_three : nsmulSumsetSizeSet ℤ 3 3 = {7, 9, 10} := by
  ext t
  simp only [mem_nsmulSumsetSizeSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨A, hA, rfl⟩
    let a := A.orderEmbOfFin hA
    have hA_eq : A = {a 0, a 1, a 2} := by
      ext x
      rw [← image_orderEmbOfFin_univ A hA]
      simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
      exact ⟨fun ⟨i, hi⟩ ↦ by
        fin_cases i
        · exact Or.inl hi.symm
        · exact Or.inr (Or.inl hi.symm)
        · exact Or.inr (Or.inr hi.symm), by
        rintro (rfl | rfl | rfl); exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]⟩
    let u : ℤ := a 1 - a 0
    let v : ℤ := a 2 - a 0
    have hu : 0 < u := sub_pos.mpr (a.strictMono (by decide : (0 : Fin 3) < 1))
    have huv : u < v := sub_lt_sub_right (a.strictMono (by decide : (1 : Fin 3) < 2)) (a 0)
    have hshift : (-a 0) +ᵥ A = {0, u, v} := by
      rw [hA_eq, vadd_finset_insert, vadd_finset_insert, vadd_finset_singleton]
      simp [u, v, sub_eq_neg_add]
    rw [← card_nsmul_vadd_finset 3 (-a 0) A, hshift, card_three_nsmul_zero_pair hu huv]
    split_ifs <;> simp
  · rintro (rfl | rfl | rfl)
    · refine ⟨{0, 1, 2}, by decide, ?_⟩
      simpa using card_three_nsmul_zero_pair (u := 1) (v := 2) (by omega) (by omega)
    · refine ⟨{0, 1, 3}, by decide, ?_⟩
      simpa using card_three_nsmul_zero_pair (u := 1) (v := 3) (by omega) (by omega)
    · refine ⟨{0, 1, 4}, by decide, ?_⟩
      simpa using card_three_nsmul_zero_pair (u := 1) (v := 4) (by omega) (by omega)

/-- Sharpness witness for nonemptiness (`1 ≤ k`) in the linear-order lower bound
`h * k - h + 1 ≤ t`: `0 ∈ nsmulSumsetSizeSet ℤ 2 0`. -/
theorem zero_mem_sumsetSizeSet_int_zero : 0 ∈ nsmulSumsetSizeSet ℤ 2 0 := by simp

end SmallParameters

end Finset

namespace ZMod

/-- Sharpness witness for torsion-freeness or linear ordering in
`Finset.sumsetSizeSet_two_right_of_linearOrder`: `2 ∈ Finset.nsmulSumsetSizeSet (ZMod 2) 2 2` while
`3` is outside. -/
theorem two_mem_sumsetSizeSet_two :
    2 ∈ Finset.nsmulSumsetSizeSet (ZMod 2) 2 2 ∧ 3 ∉ Finset.nsmulSumsetSizeSet (ZMod 2) 2 2 := by
  refine ⟨Finset.mem_nsmulSumsetSizeSet_iff.mpr ⟨Finset.univ, by decide, by decide⟩, fun h ↦ ?_⟩
  rw [Finset.mem_nsmulSumsetSizeSet_iff] at h
  obtain ⟨A, _, hsum⟩ := h
  have := (Finset.card_le_univ (2 • A)).trans_eq (by decide : #(Finset.univ : Finset (ZMod 2)) = 2)
  omega

end ZMod
