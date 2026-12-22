/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Finset.Powerset

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Canonical
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Tactic.Ring

/-!
# Iterated Symmetric Difference and Alternating Inclusion–Exclusion

This module develops the iterated symmetric difference `Finset.symmDiffFold` of an indexed family
of finite sets, together with its parity characterization, set-algebraic identities, and
alternating inclusion–exclusion cardinality formula.

## Main declarations

- `Finset.symmDiffFold`, `Finset.symmDiffFold_def`, `Finset.symmDiffFold_empty`,
  `Finset.symmDiffFold_insert`, `Finset.symmDiffFold_singleton`, `Finset.symmDiffFold_erase`,
  `Finset.symmDiffFold_image`, `Finset.symmDiffFold_congr`: definition and basic recursion,
  reindexing, and congruence laws.
- `Finset.symmDiff_eq_union_of_disjoint`, `Finset.symmDiff_eq_sdiff_of_subset`: simplifications of
  binary symmetric difference under disjointness and inclusion.
- `Finset.mem_symmDiffFold_iff_odd`, `Finset.symmDiffFold_subset_biUnion`,
  `Finset.symmDiffFold_eq_biUnion_of_pairwiseDisjoint`, `Finset.inter_symmDiffFold`: parity
  membership, union containment, pairwise-disjoint collapse, and intersection distributivity.
- `Finset.card_symmDiffFold_eq`, `Finset.card_symmDiffFold_eq_inf'`,
  `Finset.card_symmDiffFold_fin_eq`: alternating inclusion–exclusion cardinality formulas.

## References

* Mohit Daga, *Edge-Cuts and Rooted Spanning Trees*, arXiv:2210.13320 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace Finset

/-- Iterated symmetric difference `⨁ i ∈ S, f i` of a family of finite sets indexed by `S`. -/
@[expose]
def symmDiffFold {ι α : Type*} [DecidableEq α] (S : Finset ι) (f : ι → Finset α) :
    Finset α :=
  have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
  Finset.fold symmDiff ∅ f S

/-- Definitional expansion of `symmDiffFold`. -/
theorem symmDiffFold_def {ι α : Type*} [DecidableEq α] (S : Finset ι)
    (f : ι → Finset α) :
    symmDiffFold S f =
      (have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
      have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
      Finset.fold symmDiff ∅ f S) := rfl

@[simp]
theorem symmDiffFold_empty {ι α : Type*} [DecidableEq α] (f : ι → Finset α) :
    symmDiffFold (∅ : Finset ι) f = ∅ := by
  have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
  exact Finset.fold_empty

@[simp]
theorem symmDiffFold_insert {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {i : ι} {S : Finset ι} (hi : i ∉ S) (f : ι → Finset α) :
    symmDiffFold (insert i S) f = symmDiff (f i) (symmDiffFold S f) := by
  have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
  exact Finset.fold_insert hi

@[simp]
theorem symmDiffFold_singleton {ι α : Type*} [DecidableEq α]
    (i : ι) (f : ι → Finset α) :
    symmDiffFold ({i} : Finset ι) f = f i := by
  classical
  change symmDiffFold (insert i ∅) f = f i
  rw [symmDiffFold_insert (notMem_empty i), symmDiffFold_empty]
  simp

/-- Extracting a single term `i ∈ S` from `symmDiffFold S f`. -/
theorem symmDiffFold_erase {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {i : ι} {S : Finset ι} (hi : i ∈ S) (f : ι → Finset α) :
    symmDiffFold S f = symmDiff (f i) (symmDiffFold (S.erase i) f) := by
  rw [← symmDiffFold_insert (notMem_erase i S), insert_erase hi]

/-- Reindexing `symmDiffFold` along an injective map on `S`. -/
theorem symmDiffFold_image {ι₁ ι₂ α : Type*} [DecidableEq ι₂] [DecidableEq α]
    {S : Finset ι₁} {g : ι₁ → ι₂} (hg : (S : Set ι₁).InjOn g)
    (f : ι₂ → Finset α) :
    symmDiffFold (S.image g) f = symmDiffFold S (fun i ↦ f (g i)) := by
  have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
  exact Finset.fold_image hg

/-- Congruence for `symmDiffFold` when the index sets and summands agree on `S₁`. -/
theorem symmDiffFold_congr {ι α : Type*} [DecidableEq α]
    {S₁ S₂ : Finset ι} (hS : S₁ = S₂) {f₁ f₂ : ι → Finset α}
    (hf : ∀ i ∈ S₁, f₁ i = f₂ i) :
    symmDiffFold S₁ f₁ = symmDiffFold S₂ f₂ := by
  subst hS
  have : Std.Commutative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_comm⟩
  have : Std.Associative (symmDiff : Finset α → Finset α → Finset α) := ⟨symmDiff_assoc⟩
  exact Finset.fold_congr hf

/-- Disjointness simplification for binary symmetric difference. -/
theorem symmDiff_eq_union_of_disjoint {α : Type*} [DecidableEq α] {A₁ A₂ : Finset α}
    (h : A₁ ∩ A₂ = ∅) : symmDiff A₁ A₂ = A₁ ∪ A₂ :=
  (Finset.disjoint_iff_inter_eq_empty.mpr h).symmDiff_eq_sup

/-- Subset simplification for binary symmetric difference. -/
theorem symmDiff_eq_sdiff_of_subset {α : Type*} [DecidableEq α] {A₁ A₂ : Finset α}
    (h : A₂ ⊆ A₁) : symmDiff A₁ A₂ = A₁ \ A₂ :=
  symmDiff_of_ge h

/-- Membership in `symmDiffFold S f` holds if and only if the element belongs to an odd number
of sets `f i` (`i ∈ S`). -/
theorem mem_symmDiffFold_iff_odd {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (f : ι → Finset α) (a : α) :
    a ∈ symmDiffFold S f ↔ Odd (S.filter fun i ↦ a ∈ f i).card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [symmDiffFold_insert hi, Finset.mem_symmDiff, ih, Finset.filter_insert]
    by_cases ha : a ∈ f i
    · have hnot : i ∉ S.filter fun j ↦ a ∈ f j :=
        fun hmem ↦ hi (Finset.mem_filter.mp hmem).1
      simp only [ha, ↓reduceIte, Finset.card_insert_of_notMem hnot, Nat.odd_add_one]
      tauto
    · simp only [ha, ↓reduceIte]
      tauto

/-- Every element of `symmDiffFold S f` belongs to `S.biUnion f`. -/
theorem symmDiffFold_subset_biUnion {ι α : Type*} [DecidableEq α]
    (S : Finset ι) (f : ι → Finset α) :
    symmDiffFold S f ⊆ S.biUnion f := by
  intro a ha
  have hpos : 0 < (S.filter fun i ↦ a ∈ f i).card :=
    Odd.pos ((mem_symmDiffFold_iff_odd S f a).mp ha)
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter] at hi
  exact Finset.mem_biUnion.mpr ⟨i, hi.1, hi.2⟩

/-- When the sets `f i` (`i ∈ S`) are pairwise disjoint, `symmDiffFold S f` equals `S.biUnion f`. -/
theorem symmDiffFold_eq_biUnion_of_pairwiseDisjoint {ι α : Type*} [DecidableEq α]
    {S : Finset ι} {f : ι → Finset α} (hdisj : (S : Set ι).PairwiseDisjoint f) :
    symmDiffFold S f = S.biUnion f := by
  classical
  ext a
  rw [mem_symmDiffFold_iff_odd, Finset.mem_biUnion]
  constructor
  · intro hodd
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hodd.pos
    rw [Finset.mem_filter] at hi
    exact ⟨i, hi.1, hi.2⟩
  · rintro ⟨i, hiS, hai⟩
    have hsub : (S.filter fun j ↦ a ∈ f j) = {i} := by
      ext j
      rw [Finset.mem_filter, Finset.mem_singleton]
      refine ⟨fun ⟨hjS, haj⟩ ↦ ?_, ?_⟩
      · by_contra hne
        exact Finset.disjoint_left.mp (hdisj hjS hiS hne) haj hai
      · rintro rfl
        exact ⟨hiS, hai⟩
    rw [hsub, Finset.card_singleton]
    exact odd_one

/-- Binary intersection distributes over `symmDiffFold`. -/
theorem inter_symmDiffFold {ι α : Type*} [DecidableEq α]
    (E : Finset α) (S : Finset ι) (f : ι → Finset α) :
    E ∩ symmDiffFold S f = symmDiffFold S (fun i ↦ E ∩ f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [symmDiffFold_insert hi, symmDiffFold_insert hi, ← ih]
    ext a
    simp only [Finset.mem_inter, Finset.mem_symmDiff]
    tauto

private noncomputable def indZ (P : Prop) : ℤ := by
  classical exact if P then 1 else 0

private lemma indZ_eq_one {P : Prop} (h : P) : indZ P = 1 := by
  classical simp [indZ, h]

private lemma indZ_eq_zero {P : Prop} (h : ¬P) : indZ P = 0 := by
  classical simp [indZ, h]

private lemma indZ_symmDiff {α : Type*} [DecidableEq α] (a : α) (X Y : Finset α) :
    (1 - 2 * indZ (a ∈ symmDiff X Y)) = (1 - 2 * indZ (a ∈ X)) * (1 - 2 * indZ (a ∈ Y)) := by
  by_cases hx : a ∈ X <;> by_cases hy : a ∈ Y <;>
    simp [indZ_eq_one, indZ_eq_zero, Finset.mem_symmDiff, hx, hy]

private lemma prod_one_sub_two_indZ {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (A : ι → Finset α) (a : α) :
    1 - 2 * indZ (a ∈ symmDiffFold I A) = ∏ i ∈ I, (1 - 2 * indZ (a ∈ A i)) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [symmDiffFold_empty, Finset.prod_empty, indZ_eq_zero (notMem_empty a)]
    ring
  | @insert i I hi ih =>
    rw [symmDiffFold_insert hi, Finset.prod_insert hi, indZ_symmDiff, ih]

private lemma prod_neg_two_indZ {ι α : Type*}
    (S : Finset ι) (A : ι → Finset α) (a : α) :
    ∏ i ∈ S, (-2 : ℤ) * indZ (a ∈ A i) =
      (-2 : ℤ) ^ S.card * indZ (∀ i ∈ S, a ∈ A i) := by
  rw [Finset.prod_mul_distrib, Finset.prod_const]
  congr 1
  by_cases h : ∀ i ∈ S, a ∈ A i
  · rw [indZ_eq_one h]
    exact Finset.prod_eq_one fun i hi ↦ indZ_eq_one (h i hi)
  · rw [indZ_eq_zero h]
    push Not at h
    obtain ⟨i, hi, hai⟩ := h
    exact Finset.prod_eq_zero hi (indZ_eq_zero hai)

private lemma indZ_symmDiffFold_eq_sum {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (A : ι → Finset α) (a : α) :
    indZ (a ∈ symmDiffFold I A) =
      ∑ l ∈ Finset.Icc 1 I.card,
        (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
          ∑ S ∈ I.powersetCard l, indZ (∀ i ∈ S, a ∈ A i) := by
  classical
  have hprod : 1 - 2 * indZ (a ∈ symmDiffFold I A) =
      ∑ S ∈ I.powerset, (-2 : ℤ) ^ S.card * indZ (∀ i ∈ S, a ∈ A i) := by
    rw [prod_one_sub_two_indZ]
    have hsub : ∀ i ∈ I, (1 : ℤ) - 2 * indZ (a ∈ A i) = 1 + (-2 : ℤ) * indZ (a ∈ A i) :=
      fun _ _ ↦ by ring
    rw [Finset.prod_congr rfl hsub, Finset.prod_one_add]
    exact Finset.sum_congr rfl fun S _ ↦ prod_neg_two_indZ S A a
  have hfib : (∑ S ∈ I.powerset, (-2 : ℤ) ^ S.card * indZ (∀ i ∈ S, a ∈ A i)) =
      ∑ l ∈ Finset.range (I.card + 1),
        ∑ S ∈ I.powersetCard l, (-2 : ℤ) ^ S.card * indZ (∀ i ∈ S, a ∈ A i) := by
    have h := (Finset.sum_fiberwise_of_maps_to
      (g := Finset.card) (t := Finset.range (I.card + 1)) (s := I.powerset)
      (fun S hS ↦ Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_card (Finset.mem_powerset.mp hS))))
      (fun S ↦ (-2 : ℤ) ^ S.card * indZ (∀ i ∈ S, a ∈ A i))).symm
    refine h.trans (Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr ?_ fun _ _ ↦ rfl)
    ext S
    simp [Finset.mem_powersetCard]
  rw [hfib, Finset.sum_range_succ'] at hprod
  have hzero : (∑ S ∈ I.powersetCard 0, (-2 : ℤ) ^ S.card * indZ (∀ i ∈ S, a ∈ A i)) = 1 := by
    rw [Finset.powersetCard_zero, Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul,
      indZ_eq_one (fun _ h ↦ (notMem_empty _ h).elim)]
  rw [hzero] at hprod
  have hIcc : Finset.range I.card = (Finset.Icc 1 I.card).image (fun l ↦ l - 1) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_image, Finset.mem_Icc]
    exact ⟨fun hm ↦ ⟨m + 1, ⟨by omega, by omega⟩, by omega⟩,
      fun ⟨l, ⟨hl1, hl2⟩, hml⟩ ↦ by omega⟩
  have hinj : ((Finset.Icc 1 I.card : Finset ℕ) : Set ℕ).InjOn (fun l ↦ l - 1) := by
    intro l₁ hl₁ l₂ hl₂ h
    dsimp only at h
    rw [Finset.mem_coe, Finset.mem_Icc] at hl₁ hl₂
    omega
  rw [hIcc, Finset.sum_image hinj] at hprod
  have hterm : ∀ l ∈ Finset.Icc 1 I.card,
      (∑ S ∈ I.powersetCard (l - 1 + 1),
        (-2 : ℤ) ^ S.card * indZ (∀ i ∈ S, a ∈ A i)) =
      (-2 : ℤ) * ((-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
        ∑ S ∈ I.powersetCard l, indZ (∀ i ∈ S, a ∈ A i)) := by
    intro l hl
    rw [Finset.mem_Icc] at hl
    have hl_sub : l - 1 + 1 = l := by omega
    rw [hl_sub, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [(Finset.mem_powersetCard.mp hS).2]
    have hpow : (-2 : ℤ) ^ l = (-2 : ℤ) * ((-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1)) := by
      rw [← mul_pow, show (-1 : ℤ) * 2 = -2 by ring]
      conv_lhs => rw [← hl_sub, pow_succ']
    rw [hpow]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hprod
  omega

private lemma card_filter_eq_sum_indZ {α : Type*} (U : Finset α) (P : α → Prop)
    [DecidablePred P] :
    ((U.filter P).card : ℤ) = ∑ a ∈ U, indZ (P a) := by
  classical
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  split_ifs with ha
  · exact (indZ_eq_one ha).symm ▸ Nat.cast_one
  · exact (indZ_eq_zero ha).symm ▸ Nat.cast_zero

private lemma filter_biUnion_eq_inf' {ι α : Type*} [DecidableEq α]
    {S : Finset ι} (hS : S.Nonempty) (A : ι → Finset α) :
    ((S.biUnion A).filter fun a ↦ ∀ i ∈ S, a ∈ A i) = S.inf' hS A := by
  ext a
  rw [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_inf' hS]
  obtain ⟨i₀, hi₀⟩ := hS
  exact ⟨fun h ↦ h.2, fun ha ↦ ⟨⟨i₀, hi₀, ha i₀ hi₀⟩, ha⟩⟩

/-- Alternating inclusion–exclusion formula for the cardinality of an iterated symmetric
difference:
$\left|\bigoplus_{i \in I} A_i\right| = \sum_{l=1}^{|I|} (-1)^{l-1} 2^{l-1}
\sum_{S \subseteq I, |S| = l} \left|\bigcap_{i \in S} A_i\right|$. -/
theorem card_symmDiffFold_eq {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (A : ι → Finset α) :
    ((symmDiffFold I A).card : ℤ) =
      ∑ l ∈ Finset.Icc 1 I.card,
        (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
          ∑ S ∈ I.powersetCard l,
            (((S.biUnion A).filter fun a ↦ ∀ i ∈ S, a ∈ A i).card : ℤ) := by
  classical
  let U : Finset α := I.biUnion A
  have hlhs : ((symmDiffFold I A).card : ℤ) = ∑ a ∈ U, indZ (a ∈ symmDiffFold I A) := by
    have hfilt : U.filter (fun a ↦ a ∈ symmDiffFold I A) = symmDiffFold I A := by
      ext a
      rw [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨symmDiffFold_subset_biUnion I A h, h⟩⟩
    conv_lhs => rw [← hfilt, card_filter_eq_sum_indZ]
  have hrhs : ∀ l ∈ Finset.Icc 1 I.card, ∀ S ∈ I.powersetCard l,
      (((S.biUnion A).filter fun a ↦ ∀ i ∈ S, a ∈ A i).card : ℤ) =
        ∑ a ∈ U, indZ (∀ i ∈ S, a ∈ A i) := by
    intro l hl S hS
    rw [Finset.mem_Icc] at hl
    rw [Finset.mem_powersetCard] at hS
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    have hfilt : U.filter (fun a ↦ ∀ i ∈ S, a ∈ A i) =
        (S.biUnion A).filter (fun a ↦ ∀ i ∈ S, a ∈ A i) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_biUnion, U]
      obtain ⟨i₀, hi₀⟩ := hSne
      exact ⟨fun ⟨_, ha⟩ ↦ ⟨⟨i₀, hi₀, ha i₀ hi₀⟩, ha⟩,
        fun ⟨_, ha⟩ ↦ ⟨⟨i₀, hS.1 hi₀, ha i₀ hi₀⟩, ha⟩⟩
    conv_lhs => rw [← hfilt, card_filter_eq_sum_indZ]
  rw [hlhs]
  simp_rw [indZ_symmDiffFold_eq_sum I A]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  have hfactor : (∑ x ∈ U, (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
      ∑ S ∈ I.powersetCard l, indZ (∀ i ∈ S, x ∈ A i)) =
      (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
      ∑ S ∈ I.powersetCard l, ∑ x ∈ U, indZ (∀ i ∈ S, x ∈ A i) := by
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hfactor]
  congr 1
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [hrhs l hl S hS]

/-- Alternating inclusion–exclusion formula for `symmDiffFold` expressed via `Finset.inf'`
over nonempty subsets `S ⊆ I`. -/
theorem card_symmDiffFold_eq_inf' {ι α : Type*} [DecidableEq α]
    (I : Finset ι) (A : ι → Finset α) :
    ((symmDiffFold I A).card : ℤ) =
      ∑ l ∈ (Finset.Icc 1 I.card).attach,
        (-1 : ℤ) ^ (l.val - 1) * (2 : ℤ) ^ (l.val - 1) *
          ∑ S ∈ (I.powersetCard l.val).attach,
            ((S.val.inf' (Finset.card_pos.mp (Nat.lt_of_lt_of_le Nat.zero_lt_one
              ((Finset.mem_Icc.mp l.property).1.trans_eq
                (Finset.mem_powersetCard.mp S.property).2.symm))) A).card : ℤ) := by
  rw [card_symmDiffFold_eq I A, ← Finset.sum_attach (Finset.Icc 1 I.card)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [← Finset.sum_attach (I.powersetCard l.val)]
  congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [filter_biUnion_eq_inf']

/-- Indexed `Fin k` version of the alternating inclusion–exclusion cardinality formula for
iterated symmetric differences. -/
theorem card_symmDiffFold_fin_eq {α : Type*} [DecidableEq α]
    (k : ℕ) (A : Fin k → Finset α) :
    ((symmDiffFold (Finset.univ : Finset (Fin k)) A).card : ℤ) =
      ∑ l ∈ Finset.Icc 1 k,
        (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
          ∑ S ∈ (Finset.univ : Finset (Fin k)).powersetCard l,
            (((S.biUnion A).filter fun a ↦ ∀ i ∈ S, a ∈ A i).card : ℤ) := by
  convert card_symmDiffFold_eq (Finset.univ : Finset (Fin k)) A
  exact (Finset.card_fin k).symm

/-- Concrete `Fin 3` witness exercising `symmDiffFold` and `card_symmDiffFold_fin_eq` across
elements of multiplicity `1`, `2`, and `3`. -/
theorem symmDiffFold_fin3_witness :
    let A : Fin 3 → Finset ℕ := fun i ↦ match i with
      | ⟨0, _⟩ => {0, 1, 2, 3}
      | ⟨1, _⟩ => {1, 2, 4}
      | ⟨2, _⟩ => {2, 3, 5}
    symmDiffFold Finset.univ A = {0, 2, 4, 5} ∧
      (∑ l ∈ Finset.Icc 1 3,
        (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
          ∑ S ∈ (Finset.univ : Finset (Fin 3)).powersetCard l,
            (((S.biUnion A).filter fun a ↦ ∀ i ∈ S, a ∈ A i).card : ℤ)) = 4 := by
  intro A
  have h1 : symmDiffFold Finset.univ A = {0, 2, 4, 5} := by
    have huniv : (Finset.univ : Finset (Fin 3)) = insert 0 (insert 1 {2}) := by decide
    rw [huniv, symmDiffFold_insert (by decide), symmDiffFold_insert (by decide),
      symmDiffFold_singleton]
    decide
  refine ⟨h1, ?_⟩
  rw [← card_symmDiffFold_fin_eq 3 A, h1]
  decide

/-- Concrete `Fin 4` witness exercising `symmDiffFold` and `card_symmDiffFold_fin_eq` across
elements of multiplicity `1`, `2`, `3`, and `4`. -/
theorem symmDiffFold_fin4_witness :
    let B : Fin 4 → Finset ℕ := fun i ↦ match i with
      | ⟨0, _⟩ => {0, 1, 2, 3, 7}
      | ⟨1, _⟩ => {0, 1, 2, 4, 7}
      | ⟨2, _⟩ => {0, 1, 3, 5}
      | ⟨3, _⟩ => {0, 2, 3, 6}
    symmDiffFold Finset.univ B = {1, 2, 3, 4, 5, 6} ∧
      (∑ l ∈ Finset.Icc 1 4,
        (-1 : ℤ) ^ (l - 1) * (2 : ℤ) ^ (l - 1) *
          ∑ S ∈ (Finset.univ : Finset (Fin 4)).powersetCard l,
            (((S.biUnion B).filter fun a ↦ ∀ i ∈ S, a ∈ B i).card : ℤ)) = 6 := by
  intro B
  have h1 : symmDiffFold Finset.univ B = {1, 2, 3, 4, 5, 6} := by
    have huniv : (Finset.univ : Finset (Fin 4)) =
        insert 0 (insert 1 (insert 2 {3})) := by decide
    rw [huniv, symmDiffFold_insert (by decide), symmDiffFold_insert (by decide),
      symmDiffFold_insert (by decide), symmDiffFold_singleton]
    decide
  refine ⟨h1, ?_⟩
  rw [← card_symmDiffFold_fin_eq 4 B, h1]
  decide

end Finset
