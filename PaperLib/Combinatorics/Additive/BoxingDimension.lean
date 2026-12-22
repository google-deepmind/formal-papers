module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Int.Interval

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boxing Dimension and Well-Separated Interval Decompositions on `ℤ`

This module develops discrete intervals (`Set.OrdConnected` on `ℤ`), well-separated subsets,
the boxing dimension `Set.boxingDim` (in `ℕ∞`) and `Finset.boxingDim` (in `ℕ`), subadditivity,
translation and reflection invariance, unique well-separated interval decompositions, canonical
ordered decompositions for finite subsets, and concrete witnesses:

1. **Discrete intervals (`Set.ordConnected_int_bdd_iff_Icc`, `Set.ordConnected_int_iff_interval`)**:
   classification of bounded and general order-convex subsets of `ℤ`.
2. **Well-separated sets (`Set.IsWellSeparated`)**: subsets `X, Y ⊆ ℤ` with `2 ≤ |x - y|` for all
   `x ∈ X` and `y ∈ Y`, disjointness, translation/negation invariance, bounded-interval criterion,
   and interval merging when not well separated.
3. **Boxing dimension (`Set.boxingDim`, `Finset.boxingDim`)**: minimum number of order-convex
   subsets covering `S ⊆ ℤ` (`⊤` if no finite cover exists), characterization of values `0` and
   `1`, subadditivity under binary and finite unions, translation/reflection invariance, the
   well-separated cardinality theorem (`Set.boxingDim_eq_card_of_pairwise_isWellSeparated`), unique
   well-separated interval decomposition (`Set.boxingDim_eq_coe_iff_existsUnique`), and the unique
   ordered endpoint decomposition for finite sets of positive boxing dimension
   (`Finset.existsUnique_ordered_intervals_of_boxingDim_eq`).
4. **Witnesses (`Set.boxingDim_evenInts_eq_top`, `Set.boxingDim_oddInts_eq_top`,
   `Set.boxingDim_three_witness`, `Set.boxingDim_two_witness`)**: infinite boxing dimension on
   even/odd integers and exact finite evaluations `{0, 5} ∪ [7, ∞)` (`3`) and `{-2, 2, 3}` (`2`).

## Main declarations

* `Set.ordConnected_int_bdd_iff_Icc`, `Set.ordConnected_int_iff_interval`
* `Set.IsWellSeparated`, `Set.isWellSeparated_Icc_iff`,
  `Set.OrdConnected.union_of_not_isWellSeparated`
* `Set.boxingDim`, `Finset.boxingDim`, `Finset.coe_boxingDim`
* `Set.boxingDim_eq_zero_iff`, `Set.boxingDim_eq_one_iff`, `Finset.boxingDim_eq_one_iff`,
  `Set.boxingDim_union_le`, `Set.boxingDim_iUnion_le`, `Set.boxingDim_image_add_left`,
  `Set.boxingDim_neg`
* `Set.boxingDim_eq_card_of_pairwise_isWellSeparated`, `Set.boxingDim_eq_coe_iff_existsUnique`,
  `Finset.existsUnique_ordered_intervals_of_boxingDim_eq`
* `Set.boxingDim_evenInts_eq_top`, `Set.boxingDim_oddInts_eq_top`,
  `Set.boxingDim_three_witness`, `Set.boxingDim_two_witness`

## References

* Salvatore Tringali, Weihao Yan, *On power monoids and their automorphisms*, arXiv:2312.04439
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### 1. Discrete intervals on `ℤ` -/

section DiscreteIntervals

namespace Set

private lemma exists_min_int {I : Set ℤ} (hne : I.Nonempty) (hb : BddBelow I) :
    ∃ a ∈ I, ∀ x ∈ I, a ≤ x := by
  classical
  obtain ⟨b, hb_le⟩ := hb
  obtain ⟨x₀, hx₀⟩ := hne
  let F := (Finset.Icc b x₀).filter (· ∈ I)
  have hF : F.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_le hx₀, le_rfl⟩, hx₀⟩⟩
  refine ⟨F.min' hF, (Finset.mem_filter.mp (Finset.min'_mem F hF)).2, fun x hx ↦ ?_⟩
  rcases le_total x x₀ with hxx₀ | hx₀x
  · exact Finset.min'_le F x (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_le hx, hxx₀⟩, hx⟩)
  · exact (Finset.min'_le F x₀
      (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb_le hx₀, le_rfl⟩, hx₀⟩)).trans hx₀x

private lemma exists_max_int {I : Set ℤ} (hne : I.Nonempty) (ha : BddAbove I) :
    ∃ b ∈ I, ∀ x ∈ I, x ≤ b := by
  classical
  obtain ⟨u, hu_ge⟩ := ha
  obtain ⟨x₀, hx₀⟩ := hne
  let F := (Finset.Icc x₀ u).filter (· ∈ I)
  have hF : F.Nonempty := ⟨x₀, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hu_ge hx₀⟩, hx₀⟩⟩
  refine ⟨F.max' hF, (Finset.mem_filter.mp (Finset.max'_mem F hF)).2, fun x hx ↦ ?_⟩
  rcases le_total x₀ x with hx₀x | hxx₀
  · exact Finset.le_max' F x (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hx₀x, hu_ge hx⟩, hx⟩)
  · exact hxx₀.trans
      (Finset.le_max' F x₀ (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hu_ge hx₀⟩, hx₀⟩))

/-- Every bounded order-convex subset of `ℤ` is either empty or of the form `Set.Icc a b` with
`a ≤ b`. -/
theorem ordConnected_int_bdd_iff_Icc {I : Set ℤ} (hb : BddBelow I) (ha : BddAbove I) :
    I.OrdConnected ↔ I = ∅ ∨ ∃ a b : ℤ, a ≤ b ∧ I = Set.Icc a b := by
  constructor
  · intro hconn
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · right
      obtain ⟨a, ha_mem, ha_min⟩ := exists_min_int hne hb
      obtain ⟨b, hb_mem, hb_max⟩ := exists_max_int hne ha
      refine ⟨a, b, ha_min b hb_mem, Set.Subset.antisymm (fun x hx ↦ ?_) (hconn.out ha_mem hb_mem)⟩
      exact ⟨ha_min x hx, hb_max x hx⟩
  · rintro (rfl | ⟨a, b, -, rfl⟩)
    · exact ordConnected_empty
    · exact ordConnected_Icc

/-- Every order-convex subset of `ℤ` is empty, a bounded interval `Set.Icc a b`, a ray
`Set.Ici a` or `Set.Iic b`, or `Set.univ`. -/
theorem ordConnected_int_iff_interval {I : Set ℤ} :
    I.OrdConnected ↔
      I = ∅ ∨ (∃ a b : ℤ, a ≤ b ∧ I = Set.Icc a b) ∨
        (∃ a : ℤ, I = Set.Ici a) ∨ (∃ b : ℤ, I = Set.Iic b) ∨ I = Set.univ := by
  constructor
  · intro hconn
    rcases I.eq_empty_or_nonempty with rfl | hne
    · exact Or.inl rfl
    · by_cases hb : BddBelow I <;> by_cases ha : BddAbove I
      · rcases (ordConnected_int_bdd_iff_Icc hb ha).mp hconn with rfl | hIcc
        · exact Or.inl rfl
        · exact Or.inr (Or.inl hIcc)
      · right; right; left
        obtain ⟨a, ha_mem, ha_min⟩ := exists_min_int hne hb
        refine ⟨a, Set.Subset.antisymm (fun x hx ↦ ha_min x hx) fun x hx ↦ ?_⟩
        rw [not_bddAbove_iff] at ha
        obtain ⟨y, hyI, hxy⟩ := ha x
        exact hconn.out ha_mem hyI ⟨hx, hxy.le⟩
      · right; right; right; left
        obtain ⟨b, hb_mem, hb_max⟩ := exists_max_int hne ha
        refine ⟨b, Set.Subset.antisymm (fun x hx ↦ hb_max x hx) fun x hx ↦ ?_⟩
        rw [not_bddBelow_iff] at hb
        obtain ⟨y, hyI, hyx⟩ := hb x
        exact hconn.out hyI hb_mem ⟨hyx.le, hx⟩
      · right; right; right; right
        ext x
        simp only [Set.mem_univ, iff_true]
        rw [not_bddBelow_iff] at hb
        rw [not_bddAbove_iff] at ha
        obtain ⟨y, hyI, hyx⟩ := hb x
        obtain ⟨z, hzI, hxz⟩ := ha x
        exact hconn.out hyI hzI ⟨hyx.le, hxz.le⟩
  · rintro (rfl | ⟨a, b, -, rfl⟩ | ⟨a, rfl⟩ | ⟨b, rfl⟩ | rfl)
    · exact ordConnected_empty
    · exact ordConnected_Icc
    · exact ordConnected_Ici
    · exact ordConnected_Iic
    · exact ordConnected_univ

/-- Translation preserves `Set.OrdConnected` on `ℤ`. -/
theorem OrdConnected.image_add_left {I : Set ℤ} (hI : I.OrdConnected) (c : ℤ) :
    ((fun x ↦ c + x) '' I).OrdConnected := by
  rw [Set.ordConnected_iff]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ z ⟨hxz, hzy⟩
  dsimp only at hxz hzy
  have hxz' : x ≤ z - c := by omega
  have hzy' : z - c ≤ y := by omega
  refine ⟨z - c, hI.out hx hy ⟨hxz', hzy'⟩, ?_⟩
  dsimp only
  omega

/-- Negation preserves `Set.OrdConnected` on `ℤ`. -/
theorem OrdConnected.neg {I : Set ℤ} (hI : I.OrdConnected) : ((-I : Set ℤ)).OrdConnected := by
  rw [Set.ordConnected_iff]
  rintro x hx y hy _ z ⟨hxz, hzy⟩
  rw [Set.mem_neg] at hx hy ⊢
  exact hI.out hy hx ⟨by omega, by omega⟩

end Set

end DiscreteIntervals

/-! ### 2. Well-separated sets on `ℤ` -/

section WellSeparated

namespace Set

/-- Two subsets `X, Y ⊆ ℤ` are *well separated* if `2 ≤ |x - y|` for all `x ∈ X` and `y ∈ Y`. -/
def IsWellSeparated (X Y : Set ℤ) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, (2 : ℤ) ≤ |x - y|

/-- Definitional unfolding of `Set.IsWellSeparated`. -/
theorem isWellSeparated_def (X Y : Set ℤ) :
    IsWellSeparated X Y = ∀ x ∈ X, ∀ y ∈ Y, (2 : ℤ) ≤ |x - y| := rfl

/-- Characterization of `Set.IsWellSeparated`. -/
@[simp, grind =]
theorem isWellSeparated_iff {X Y : Set ℤ} :
    IsWellSeparated X Y ↔ ∀ x ∈ X, ∀ y ∈ Y, (2 : ℤ) ≤ |x - y| := Iff.rfl

/-- Symmetry of `Set.IsWellSeparated`. -/
theorem IsWellSeparated.symm {X Y : Set ℤ} (h : IsWellSeparated X Y) : IsWellSeparated Y X :=
  fun y hy x hx ↦ by rw [abs_sub_comm]; exact h x hx y hy

/-- Commutativity equivalence for `Set.IsWellSeparated`. -/
theorem isWellSeparated_comm {X Y : Set ℤ} : IsWellSeparated X Y ↔ IsWellSeparated Y X :=
  ⟨IsWellSeparated.symm, IsWellSeparated.symm⟩

/-- Well-separated subsets of `ℤ` are disjoint. -/
theorem IsWellSeparated.disjoint {X Y : Set ℤ} (h : IsWellSeparated X Y) : Disjoint X Y := by
  rw [Set.disjoint_left]
  intro x hx hy
  have := h x hx x hy
  rw [sub_self, abs_zero] at this
  omega

/-- The empty set is well separated from every subset of `ℤ` on the left. -/
theorem isWellSeparated_empty_left (Y : Set ℤ) : IsWellSeparated ∅ Y :=
  fun _ hx ↦ False.elim hx

/-- Every subset of `ℤ` is well separated from the empty set on the right. -/
theorem isWellSeparated_empty_right (X : Set ℤ) : IsWellSeparated X ∅ :=
  fun _ _ _ hy ↦ False.elim hy

/-- Monotonicity of `Set.IsWellSeparated` under subset inclusion. -/
theorem IsWellSeparated.mono {X₁ X₂ Y₁ Y₂ : Set ℤ} (hX : X₁ ⊆ X₂) (hY : Y₁ ⊆ Y₂)
    (h : IsWellSeparated X₂ Y₂) : IsWellSeparated X₁ Y₁ :=
  fun x hx y hy ↦ h x (hX hx) y (hY hy)

/-- Two nonempty bounded discrete intervals `Set.Icc a b` and `Set.Icc c d` in `ℤ` are well
separated if and only if `b + 2 ≤ c` or `d + 2 ≤ a`. -/
theorem isWellSeparated_Icc_iff {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    IsWellSeparated (Set.Icc a b) (Set.Icc c d) ↔ b + 2 ≤ c ∨ d + 2 ≤ a := by
  constructor
  · intro h
    by_contra hnot
    push Not at hnot
    rcases le_total a c with hac | hca
    · by_cases hbc : b < c
      · have := h b ⟨hab, le_rfl⟩ c ⟨le_rfl, hcd⟩
        rw [abs_of_nonpos (by omega)] at this
        omega
      · have hmem : max a c ∈ Set.Icc a b ∧ max a c ∈ Set.Icc c d :=
          ⟨⟨le_max_left _ _, max_le hab (by omega)⟩, ⟨le_max_right _ _, max_le (by omega) hcd⟩⟩
        have := h (max a c) hmem.1 (max a c) hmem.2
        rw [sub_self, abs_zero] at this
        omega
    · by_cases hda : d < a
      · have := h a ⟨le_rfl, hab⟩ d ⟨hcd, le_rfl⟩
        rw [abs_of_nonneg (by omega)] at this
        omega
      · have hmem : max a c ∈ Set.Icc a b ∧ max a c ∈ Set.Icc c d :=
          ⟨⟨le_max_left _ _, max_le hab (by omega)⟩, ⟨le_max_right _ _, max_le (by omega) hcd⟩⟩
        have := h (max a c) hmem.1 (max a c) hmem.2
        rw [sub_self, abs_zero] at this
        omega
  · rintro (hbc | hda) x ⟨_, hxb⟩ y ⟨hcy, _⟩
    · rw [abs_of_nonpos (by omega)]; omega
    · rw [abs_of_nonneg (by omega)]; omega

/-- Simultaneous left translation preserves `Set.IsWellSeparated`. -/
theorem isWellSeparated_image_add_left {X Y : Set ℤ} (c : ℤ) :
    IsWellSeparated ((fun x ↦ c + x) '' X) ((fun x ↦ c + x) '' Y) ↔ IsWellSeparated X Y := by
  constructor
  · intro h x hx y hy
    have := h (c + x) ⟨x, hx, rfl⟩ (c + y) ⟨y, hy, rfl⟩
    have heq : (c + x) - (c + y) = x - y := by ring
    rwa [heq] at this
  · rintro h _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    have heq : (c + x) - (c + y) = x - y := by ring
    rw [heq]
    exact h x hx y hy

/-- Pointwise negation preserves `Set.IsWellSeparated`. -/
theorem isWellSeparated_neg {X Y : Set ℤ} :
    IsWellSeparated (-X) (-Y) ↔ IsWellSeparated X Y := by
  constructor
  · intro h x hx y hy
    have := h (-x) (Set.mem_neg.mpr (by simpa using hx)) (-y) (Set.mem_neg.mpr (by simpa using hy))
    have heq : |-x - -y| = |x - y| := by rw [← abs_neg]; ring_nf
    rwa [heq] at this
  · intro h x hx y hy
    rw [Set.mem_neg] at hx hy
    have := h (-x) hx (-y) hy
    have heq : |x - y| = |-x - -y| := by rw [← abs_neg]; ring_nf
    rwa [← heq] at this

/-- If two order-convex subsets of `ℤ` are not well separated, their union is order-convex. -/
theorem OrdConnected.union_of_not_isWellSeparated {I J : Set ℤ} (hI : I.OrdConnected)
    (hJ : J.OrdConnected) (hnot : ¬ IsWellSeparated I J) : (I ∪ J).OrdConnected := by
  rw [isWellSeparated_iff] at hnot
  push Not at hnot
  obtain ⟨x₀, hx₀, y₀, hy₀, hdist⟩ := hnot
  have hxy_abs : -(1 : ℤ) ≤ x₀ - y₀ ∧ x₀ - y₀ ≤ 1 := by
    have : |x₀ - y₀| ≤ 1 := by omega
    exact abs_le.mp this
  rw [Set.ordConnected_iff]
  intro u hu v hv _ z hz
  rcases hu with huI | huJ <;> rcases hv with hvI | hvJ
  · exact Or.inl (hI.out huI hvI hz)
  · by_cases hzx : z ≤ x₀
    · exact Or.inl (hI.out huI hx₀ ⟨hz.1, hzx⟩)
    · have hyz : y₀ ≤ z := by omega
      exact Or.inr (hJ.out hy₀ hvJ ⟨hyz, hz.2⟩)
  · by_cases hzy : z ≤ y₀
    · exact Or.inr (hJ.out huJ hy₀ ⟨hz.1, hzy⟩)
    · have hxz : x₀ ≤ z := by omega
      exact Or.inl (hI.out hx₀ hvI ⟨hxz, hz.2⟩)
  · exact Or.inr (hJ.out huJ hvJ hz)

end Set

end WellSeparated

/-! ### 3. Boxing dimension, interval components, and unique decompositions -/

section BoxingDim

namespace Set

/-- The **boxing dimension** `S.boxingDim : ℕ∞` of `S : Set ℤ`: the minimum `n : ℕ` for which
`S` is a union of `n` order-convex subsets of `ℤ`, or `⊤` if no finite cover exists. -/
noncomputable def boxingDim (S : Set ℤ) : ℕ∞ :=
  sInf {k : ℕ∞ | ∃ (n : ℕ) (I : Fin n → Set ℤ),
    (n : ℕ∞) = k ∧ (∀ i, (I i).OrdConnected) ∧ S = ⋃ i, I i}

/-- Definitional unfolding of `Set.boxingDim`. -/
theorem boxingDim_def (S : Set ℤ) :
    S.boxingDim = sInf {k : ℕ∞ | ∃ (n : ℕ) (I : Fin n → Set ℤ),
      (n : ℕ∞) = k ∧ (∀ i, (I i).OrdConnected) ∧ S = ⋃ i, I i} := rfl

private lemma pad_cover {S : Set ℤ} {n k : ℕ} (hnk : n ≤ k) {I : Fin n → Set ℤ}
    (hI : ∀ i, (I i).OrdConnected) (hS : S = ⋃ i, I i) :
    ∃ J : Fin k → Set ℤ, (∀ j, (J j).OrdConnected) ∧ S = ⋃ j, J j := by
  let J : Fin k → Set ℤ := fun j ↦ if h : j.val < n then I ⟨j.val, h⟩ else ∅
  refine ⟨J, fun j ↦ ?_, ?_⟩
  · dsimp [J]
    split_ifs with h
    · exact hI ⟨j.val, h⟩
    · exact ordConnected_empty
  · rw [hS]
    ext x
    simp only [Set.mem_iUnion, J]
    constructor
    · rintro ⟨i, hi⟩
      refine ⟨⟨i.val, lt_of_lt_of_le i.isLt hnk⟩, ?_⟩
      simpa [i.isLt] using hi
    · rintro ⟨j, hj⟩
      split_ifs at hj with h
      · exact ⟨⟨j.val, h⟩, hj⟩
      · exact False.elim hj

/-- `S.boxingDim ≤ k` if and only if `S` can be covered by `k` order-convex subsets of `ℤ`. -/
theorem boxingDim_le_iff {S : Set ℤ} {k : ℕ} :
    S.boxingDim ≤ (k : ℕ∞) ↔
      ∃ I : Fin k → Set ℤ, (∀ i, (I i).OrdConnected) ∧ S = ⋃ i, I i := by
  constructor
  · intro hk
    have hne : {m : ℕ∞ | ∃ (n : ℕ) (I : Fin n → Set ℤ),
        (n : ℕ∞) = m ∧ (∀ i, (I i).OrdConnected) ∧ S = ⋃ i, I i}.Nonempty := by
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty] at hemp
      have htop : S.boxingDim = ⊤ := by rw [boxingDim_def, hemp, sInf_empty]
      rw [htop] at hk
      exact (ENat.natCast_lt_top k).not_ge hk
    obtain ⟨n, I, hn_eq, hI, hS⟩ := csInf_mem hne
    have hnk : n ≤ k := by
      have hle : (n : ℕ∞) ≤ (k : ℕ∞) := by rw [hn_eq]; exact hk
      exact Nat.cast_le.mp hle
    exact pad_cover hnk hI hS
  · rintro ⟨I, hI, hS⟩
    exact sInf_le ⟨k, I, rfl, hI, hS⟩

/-- `S.boxingDim < ⊤` if and only if `S` is a union of finitely many order-convex subsets of `ℤ`. -/
theorem boxingDim_lt_top_iff {S : Set ℤ} :
    S.boxingDim < ⊤ ↔ ∃ (n : ℕ) (I : Fin n → Set ℤ),
      (∀ i, (I i).OrdConnected) ∧ S = ⋃ i, I i := by
  constructor
  · intro hlt
    lift S.boxingDim to ℕ using hlt.ne with k hk
    exact ⟨k, boxingDim_le_iff.mp hk.symm.le⟩
  · rintro ⟨n, I, hI, hS⟩
    exact lt_of_le_of_lt (boxingDim_le_iff.mpr ⟨I, hI, hS⟩) (ENat.natCast_lt_top n)

/-- Every finite subset of `ℤ` has finite boxing dimension bounded above by its cardinality. -/
theorem Finite.boxingDim_le {S : Set ℤ} (hS : S.Finite) :
    S.boxingDim ≤ (hS.toFinset.card : ℕ∞) := by
  rw [boxingDim_le_iff]
  let e := hS.toFinset.equivFin
  refine ⟨fun i ↦ {(e.symm i).val}, fun _ ↦ ordConnected_singleton, ?_⟩
  ext x
  simp only [Set.mem_iUnion, Set.mem_singleton_iff]
  constructor
  · intro hx
    exact ⟨e ⟨x, hS.mem_toFinset.mpr hx⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact hS.mem_toFinset.mp (e.symm i).property

/-- The empty subset of `ℤ` has boxing dimension `0`. -/
@[simp]
theorem boxingDim_empty : (∅ : Set ℤ).boxingDim = 0 := by
  apply le_antisymm _ (bot_le)
  exact boxingDim_le_iff.mpr ⟨Fin.elim0, fun i ↦ i.elim0, by simp⟩

/-- `S.boxingDim = 0` if and only if `S = ∅`. -/
@[simp]
theorem boxingDim_eq_zero_iff {S : Set ℤ} : S.boxingDim = 0 ↔ S = ∅ := by
  constructor
  · intro h
    obtain ⟨I, -, hS⟩ := boxingDim_le_iff.mp (h.le : S.boxingDim ≤ ((0 : ℕ) : ℕ∞))
    simpa using hS
  · rintro rfl
    exact boxingDim_empty

/-- `S.boxingDim = 1` if and only if `S` is nonempty and order-convex. -/
theorem boxingDim_eq_one_iff {S : Set ℤ} : S.boxingDim = 1 ↔ S.Nonempty ∧ S.OrdConnected := by
  constructor
  · intro h
    have hne : S.Nonempty := by
      rw [← Set.ne_empty_iff_nonempty]
      intro hemp
      rw [hemp, boxingDim_empty] at h
      exact zero_ne_one h
    refine ⟨hne, ?_⟩
    obtain ⟨I, hI, hS⟩ := boxingDim_le_iff.mp (by simpa using h.le : S.boxingDim ≤ ((1 : ℕ) : ℕ∞))
    have hS' : S = I 0 := by
      rw [hS]
      ext x
      simp [Fin.exists_fin_one]
    exact hS' ▸ hI 0
  · rintro ⟨hne, hconn⟩
    apply le_antisymm
    · exact boxingDim_le_iff.mpr ⟨fun _ ↦ S, fun _ ↦ hconn, by ext x; simp⟩
    · by_contra hlt
      have hlt1 : S.boxingDim < (1 : ℕ∞) := lt_of_not_ge hlt
      lift S.boxingDim to ℕ using (lt_trans hlt1 (ENat.natCast_lt_top 1)).ne with k hk
      have hk0 : k = 0 := by
        have h1 : (k : ℕ∞) < (1 : ℕ∞) := hk ▸ hlt1
        exact Nat.lt_one_iff.mp (Nat.cast_lt.mp h1)
      have hS0 : S.boxingDim = 0 := by rw [← hk, hk0, Nat.cast_zero]
      exact hne.ne_empty (boxingDim_eq_zero_iff.mp hS0)

/-- Any nonempty bounded discrete interval `Set.Icc a b` (`a ≤ b`) has boxing dimension `1`. -/
theorem boxingDim_Icc {a b : ℤ} (hab : a ≤ b) : (Set.Icc a b).boxingDim = 1 :=
  boxingDim_eq_one_iff.mpr ⟨⟨a, left_mem_Icc.mpr hab⟩, ordConnected_Icc⟩

/-- Subadditivity of boxing dimension under binary unions. -/
theorem boxingDim_union_le (X Y : Set ℤ) : (X ∪ Y).boxingDim ≤ X.boxingDim + Y.boxingDim := by
  by_cases hX : X.boxingDim = ⊤
  · simp [hX]
  by_cases hY : Y.boxingDim = ⊤
  · simp [hY]
  lift X.boxingDim to ℕ using hX with m hm
  lift Y.boxingDim to ℕ using hY with n hn
  obtain ⟨IX, hIX, hSX⟩ := boxingDim_le_iff.mp hm.symm.le
  obtain ⟨IY, hIY, hSY⟩ := boxingDim_le_iff.mp hn.symm.le
  rw [← Nat.cast_add, boxingDim_le_iff]
  let J : Fin (m + n) → Set ℤ :=
    fun i ↦ if h : i.val < m then IX ⟨i.val, h⟩ else IY ⟨i.val - m, by omega⟩
  refine ⟨J, fun i ↦ ?_, ?_⟩
  · dsimp [J]
    split_ifs with h
    · exact hIX ⟨i.val, h⟩
    · exact hIY ⟨i.val - m, by omega⟩
  · rw [hSX, hSY]
    ext z
    simp only [Set.mem_union, Set.mem_iUnion, J]
    constructor
    · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
      · refine ⟨⟨i.val, by omega⟩, ?_⟩
        simpa [i.isLt] using hi
      · refine ⟨⟨m + j.val, by omega⟩, ?_⟩
        split_ifs with h
        · dsimp at h
          omega
        · simpa using hj
    · rintro ⟨i, hi⟩
      split_ifs at hi with h
      · exact Or.inl ⟨⟨i.val, h⟩, hi⟩
      · exact Or.inr ⟨⟨i.val - m, by omega⟩, hi⟩

/-- Subadditivity of boxing dimension under finite unions. -/
theorem boxingDim_iUnion_le {ι : Type*} (s : Finset ι) (I : ι → Set ℤ) :
    (⋃ i ∈ s, I i).boxingDim ≤ ∑ i ∈ s, (I i).boxingDim := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.sum_insert has]
    have hEq : (⋃ i ∈ insert a s, I i) = I a ∪ (⋃ i ∈ s, I i) := by
      ext z
      simp [Finset.mem_insert]
    rw [hEq]
    exact (boxingDim_union_le _ _).trans (add_le_add le_rfl ih)

private lemma boxingDim_image_add_left_le (c : ℤ) (S : Set ℤ) :
    ((fun x ↦ c + x) '' S).boxingDim ≤ S.boxingDim := by
  by_cases hS : S.boxingDim = ⊤
  · simp [hS]
  lift S.boxingDim to ℕ using hS with n hn
  obtain ⟨I, hI, hcov⟩ := boxingDim_le_iff.mp hn.symm.le
  rw [boxingDim_le_iff]
  refine ⟨fun i ↦ (fun x ↦ c + x) '' I i, fun i ↦ (hI i).image_add_left c, ?_⟩
  rw [hcov, Set.image_iUnion]

/-- Translation invariance of `Set.boxingDim`. -/
theorem boxingDim_image_add_left (c : ℤ) (S : Set ℤ) :
    ((fun x ↦ c + x) '' S).boxingDim = S.boxingDim := by
  apply le_antisymm (boxingDim_image_add_left_le c S)
  have himg : (fun x ↦ -c + x) '' ((fun x ↦ c + x) '' S) = S := by
    ext z
    simp only [Set.mem_image, exists_exists_and_eq_and]
    constructor
    · rintro ⟨x, hx, h⟩
      have hxz : x = z := by omega
      exact hxz ▸ hx
    · intro hz
      exact ⟨z, hz, by omega⟩
  calc S.boxingDim = ((fun x ↦ -c + x) '' ((fun x ↦ c + x) '' S)).boxingDim := by rw [himg]
    _ ≤ ((fun x ↦ c + x) '' S).boxingDim := boxingDim_image_add_left_le (-c) _

/-- Negation invariance of `Set.boxingDim`. -/
@[simp]
theorem boxingDim_neg (S : Set ℤ) : (-S).boxingDim = S.boxingDim := by
  suffices hle : ∀ T : Set ℤ, (-T).boxingDim ≤ T.boxingDim by
    have h1 := hle S
    have h2 := hle (-S)
    rw [neg_neg] at h2
    exact le_antisymm h1 h2
  intro T
  by_cases hT : T.boxingDim = ⊤
  · simp [hT]
  lift T.boxingDim to ℕ using hT with n hn
  obtain ⟨I, hI, hcov⟩ := boxingDim_le_iff.mp hn.symm.le
  rw [boxingDim_le_iff]
  refine ⟨fun i ↦ -(I i), fun i ↦ (hI i).neg, ?_⟩
  rw [hcov]
  ext z
  simp

/-! ### 4. Integer components and unique well-separated decompositions -/

/-- The maximal discrete-interval component of `S ⊆ ℤ` containing `x`: the set of `y ∈ ℤ` whose
closed interval `[min x y, max x y]` lies entirely inside `S`. -/
def intComponent (S : Set ℤ) (x : ℤ) : Set ℤ :=
  {y : ℤ | ∀ z : ℤ, min x y ≤ z → z ≤ max x y → z ∈ S}

/-- Any element `x ∈ S` belongs to its own integer component `S.intComponent x`. -/
theorem mem_intComponent_self {S : Set ℤ} {x : ℤ} (hx : x ∈ S) : x ∈ S.intComponent x := by
  intro z hz1 hz2
  have hzx : z = x := by omega
  exact hzx ▸ hx

/-- Every integer component `S.intComponent x` is contained in `S`. -/
theorem intComponent_subset {S : Set ℤ} {x : ℤ} : S.intComponent x ⊆ S :=
  fun y hy ↦ hy y (min_le_right x y) (le_max_right x y)

/-- Every integer component `S.intComponent x` is order-convex. -/
theorem ordConnected_intComponent (S : Set ℤ) (x : ℤ) : (S.intComponent x).OrdConnected := by
  rw [Set.ordConnected_iff]
  intro u hu v hv huv z hz w hw1 hw2
  have hu' : ∀ t, (u ≤ t ∧ t ≤ x ∨ x ≤ t ∧ t ≤ u) → t ∈ S := fun t ht ↦ by
    apply hu t <;> rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [min_le_iff, le_max_iff, h1, h2]
  have hv' : ∀ t, (v ≤ t ∧ t ≤ x ∨ x ≤ t ∧ t ≤ v) → t ∈ S := fun t ht ↦ by
    apply hv t <;> rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [min_le_iff, le_max_iff, h1, h2]
  have hwx : min x z ≤ w ∧ w ≤ max x z := ⟨hw1, hw2⟩
  rw [min_le_iff, le_max_iff] at hwx
  have hzu : u ≤ z := hz.1
  have hzv : z ≤ v := hz.2
  rcases le_total x z with hxz | hzx
  · have hwx' : x ≤ w ∧ w ≤ z := by omega
    exact hv' w (Or.inr ⟨hwx'.1, hwx'.2.trans hzv⟩)
  · have hwx' : z ≤ w ∧ w ≤ x := by omega
    exact hu' w (Or.inl ⟨hzu.trans hwx'.1, hwx'.2⟩)

/-- If `y` lies in `S.intComponent x`, then `S.intComponent y = S.intComponent x`. -/
theorem intComponent_eq_of_mem {S : Set ℤ} {x y : ℤ} (hy : y ∈ S.intComponent x) :
    S.intComponent y = S.intComponent x := by
  have hy_mem : ∀ t, (x ≤ t ∧ t ≤ y ∨ y ≤ t ∧ t ≤ x) → t ∈ S := fun t ht ↦ by
    apply hy t <;> rcases ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [min_le_iff, le_max_iff, h1, h2]
  ext w
  constructor
  · intro hw z hz1 hz2
    have hzx : x ≤ z ∧ z ≤ w ∨ w ≤ z ∧ z ≤ x := by
      rw [min_le_iff] at hz1; rw [le_max_iff] at hz2; omega
    by_cases hbetween : x ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ x
    · exact hy_mem z hbetween
    · exact hw z (by simp [min_le_iff]; omega) (by simp [le_max_iff]; omega)
  · intro hw z hz1 hz2
    have hzy : y ≤ z ∧ z ≤ w ∨ w ≤ z ∧ z ≤ y := by
      rw [min_le_iff] at hz1; rw [le_max_iff] at hz2; omega
    by_cases hbetween : x ≤ z ∧ z ≤ y ∨ y ≤ z ∧ z ≤ x
    · exact hy_mem z hbetween
    · exact hw z (by simp [min_le_iff]; omega) (by simp [le_max_iff]; omega)

/-- Any order-convex subset `I ⊆ S` containing `x` is contained in `S.intComponent x`. -/
theorem subset_intComponent_of_ordConnected {S I : Set ℤ} (hI : I.OrdConnected) (hIS : I ⊆ S)
    {x : ℤ} (hx : x ∈ I) : I ⊆ S.intComponent x := by
  intro y hy z hz1 hz2
  apply hIS
  rcases le_total x y with hxy | hyx
  · exact hI.out hx hy ⟨by simp [min_le_iff] at hz1; omega, by simp [le_max_iff] at hz2; omega⟩
  · exact hI.out hy hx ⟨by simp [min_le_iff] at hz1; omega, by simp [le_max_iff] at hz2; omega⟩

/-- In any pairwise well-separated cover `ℱ` of `S`, a member `J ∈ ℱ` containing `x` absorbs the
entire integer component `S.intComponent x`. -/
theorem mem_of_mem_intComponent_wellSeparated {S : Set ℤ}
    {ℱ : Finset (Set ℤ)} (hcov : S = ⋃ I ∈ ℱ, I)
    (hsep : (ℱ : Set (Set ℤ)).Pairwise IsWellSeparated)
    {J : Set ℤ} (hJ : J ∈ ℱ) {x y : ℤ} (hx : x ∈ J) (hy : y ∈ S.intComponent x) :
    y ∈ J := by
  classical
  have hsub : Set.Icc (min x y) (max x y) ⊆ S := fun z hz ↦ hy z hz.1 hz.2
  rcases le_total x y with hxy | hyx
  · have hne : ((Finset.Icc x y).filter (· ∈ J)).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hxy⟩, hx⟩⟩
    set m := ((Finset.Icc x y).filter (· ∈ J)).max' hne
    have hm_mem := Finset.max'_mem _ hne
    have hm_J : m ∈ J := (Finset.mem_filter.mp hm_mem).2
    have hm_le : m ≤ y := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).2
    have hx_le_m : x ≤ m :=
      Finset.le_max' _ x (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hxy⟩, hx⟩)
    rcases eq_or_lt_of_le hm_le with hm_eq | hmlt
    · exact hm_eq ▸ hm_J
    · exfalso
      have hm1_S : m + 1 ∈ S := hsub ⟨by simp [min_le_iff]; omega, by simp [le_max_iff]; omega⟩
      rw [hcov] at hm1_S
      simp only [Set.mem_iUnion, exists_prop] at hm1_S
      obtain ⟨J', hJ', hm1_J'⟩ := hm1_S
      have hne_JJ' : J ≠ J' := by
        intro hEq
        have hm1_filt : m + 1 ∈ (Finset.Icc x y).filter (· ∈ J) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hEq ▸ hm1_J'⟩
        have := Finset.le_max' _ (m + 1) hm1_filt
        omega
      have hsep_JJ' := hsep hJ hJ' hne_JJ' m hm_J (m + 1) hm1_J'
      rw [abs_of_nonpos (by omega)] at hsep_JJ'
      omega
  · have hne : ((Finset.Icc y x).filter (· ∈ J)).Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hyx, le_rfl⟩, hx⟩⟩
    set m := ((Finset.Icc y x).filter (· ∈ J)).min' hne
    have hm_mem := Finset.min'_mem _ hne
    have hm_J : m ∈ J := (Finset.mem_filter.mp hm_mem).2
    have hy_le : y ≤ m := (Finset.mem_Icc.mp (Finset.mem_filter.mp hm_mem).1).1
    have hm_le_x : m ≤ x :=
      Finset.min'_le _ x (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hyx, le_rfl⟩, hx⟩)
    rcases eq_or_lt_of_le hy_le with hy_eq | hylt
    · exact hy_eq ▸ hm_J
    · exfalso
      have hm1_S : m - 1 ∈ S := hsub ⟨by simp [min_le_iff]; omega, by simp [le_max_iff]; omega⟩
      rw [hcov] at hm1_S
      simp only [Set.mem_iUnion, exists_prop] at hm1_S
      obtain ⟨J', hJ', hm1_J'⟩ := hm1_S
      have hne_JJ' : J ≠ J' := by
        intro hEq
        have hm1_filt : m - 1 ∈ (Finset.Icc y x).filter (· ∈ J) :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, hEq ▸ hm1_J'⟩
        have := Finset.min'_le _ (m - 1) hm1_filt
        omega
      have hsep_JJ' := hsep hJ hJ' hne_JJ' m hm_J (m - 1) hm1_J'
      rw [abs_of_nonneg (by omega)] at hsep_JJ'
      omega

/-- Any finite collection `ℱ` of pairwise well-separated nonempty order-convex subsets covering
`S` consists precisely of the integer components of `S` and has cardinality equal to
`S.boxingDim`. -/
theorem boxingDim_eq_card_of_pairwise_isWellSeparated {S : Set ℤ} {ℱ : Finset (Set ℤ)}
    (hnon : ∀ I ∈ ℱ, I.Nonempty ∧ I.OrdConnected)
    (hsep : (ℱ : Set (Set ℤ)).Pairwise IsWellSeparated) (hcov : S = ⋃ I ∈ ℱ, I) :
    S.boxingDim = (ℱ.card : ℕ∞) := by
  classical
  apply le_antisymm
  · rw [boxingDim_le_iff]
    let e := ℱ.equivFin
    refine ⟨fun i ↦ (e.symm i).val, fun i ↦ (hnon _ (e.symm i).property).2, ?_⟩
    rw [hcov]
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨J, hJ, hxJ⟩ ↦ ⟨e ⟨J, hJ⟩, by simpa using hxJ⟩,
      fun ⟨i, hi⟩ ↦ ⟨(e.symm i).val, (e.symm i).property, hi⟩⟩
  · by_contra hlt
    have hlt' : S.boxingDim < (ℱ.card : ℕ∞) := lt_of_not_ge hlt
    lift S.boxingDim to ℕ using (lt_trans hlt' (ENat.natCast_lt_top ℱ.card)).ne with m hm
    have hmk : m < ℱ.card := by
      have h1 : (m : ℕ∞) < (ℱ.card : ℕ∞) := hm ▸ hlt'
      exact Nat.cast_lt.mp h1
    obtain ⟨I, hI_conn, hI_cov⟩ := boxingDim_le_iff.mp hm.symm.le
    choose rep hrep using fun (J : ℱ) ↦ (hnon J.val J.property).1
    have hrep_S : ∀ J : ℱ, rep J ∈ S :=
      fun J ↦ by rw [hcov]; exact Set.mem_biUnion J.property (hrep J)
    choose idx hidx using fun J : ℱ ↦ Set.mem_iUnion.mp (hI_cov ▸ hrep_S J)
    have hidx_inj : Function.Injective idx := by
      intro J₁ J₂ heq
      by_contra hne
      have hsub : I (idx J₁) ⊆ S := fun z hz ↦ by rw [hI_cov]; exact Set.mem_iUnion.mpr ⟨_, hz⟩
      have hcomp : I (idx J₁) ⊆ S.intComponent (rep J₁) :=
        subset_intComponent_of_ordConnected (hI_conn _) hsub (hidx J₁)
      have hrep2_J1 : rep J₂ ∈ J₁.val := mem_of_mem_intComponent_wellSeparated hcov hsep J₁.property
        (hrep J₁) (hcomp (heq ▸ hidx J₂))
      have hdisj := (hsep J₁.property J₂.property (fun h ↦ hne (Subtype.ext h))).disjoint
      exact Set.disjoint_left.mp hdisj hrep2_J1 (hrep J₂)
    have hcard_le : Fintype.card ℱ ≤ Fintype.card (Fin m) :=
      Fintype.card_le_of_injective idx hidx_inj
    simp only [Fintype.card_coe, Fintype.card_fin] at hcard_le
    omega

/-- **Unique well-separated interval decomposition**: `S.boxingDim = k` if and only if there is a
unique finite family `ℱ : Finset (Set ℤ)` of cardinality `k` consisting of pairwise well-separated
nonempty order-convex subsets whose union is `S`. -/
theorem boxingDim_eq_coe_iff_existsUnique {S : Set ℤ} {k : ℕ} :
    S.boxingDim = (k : ℕ∞) ↔
      ∃! ℱ : Finset (Set ℤ), ℱ.card = k ∧
        (∀ I ∈ ℱ, I.Nonempty ∧ I.OrdConnected) ∧
        (ℱ : Set (Set ℤ)).Pairwise IsWellSeparated ∧ S = ⋃ I ∈ ℱ, I := by
  classical
  constructor
  · intro hdim
    obtain ⟨I, hI_conn, hI_cov⟩ := boxingDim_le_iff.mp hdim.le
    have hI_nonempty : ∀ i : Fin k, (I i).Nonempty := by
      intro i₀
      rw [← Set.ne_empty_iff_nonempty]
      intro hemp
      rcases k with _ | k'
      · exact i₀.elim0
      · have hle : S.boxingDim ≤ (k' : ℕ∞) := by
          rw [boxingDim_le_iff]
          refine ⟨fun j ↦ I (i₀.succAbove j), fun j ↦ hI_conn _, ?_⟩
          rw [hI_cov]
          ext x
          simp only [Set.mem_iUnion]
          constructor
          · rintro ⟨i, hi⟩
            rcases eq_or_ne i i₀ with rfl | hne
            · rw [hemp] at hi
              exact False.elim hi
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
              exact ⟨j, hi⟩
          · rintro ⟨j, hj⟩
            exact ⟨_, hj⟩
        rw [hdim] at hle
        exact absurd (Nat.cast_le.mp hle) (by omega)
    have hI_sep : Pairwise (fun i j ↦ IsWellSeparated (I i) (I j)) := by
      intro i j hij
      by_contra hnot
      rcases k with _ | k'
      · exact i.elim0
      · have hle : S.boxingDim ≤ (k' : ℕ∞) := by
          rw [boxingDim_le_iff]
          let J : Fin k' → Set ℤ := fun t ↦
            if i.succAbove t = j then I i ∪ I j else I (i.succAbove t)
          refine ⟨J, fun t ↦ ?_, ?_⟩
          · dsimp [J]
            split_ifs
            · exact (hI_conn i).union_of_not_isWellSeparated (hI_conn j) hnot
            · exact hI_conn _
          · rw [hI_cov]
            ext x
            simp only [Set.mem_iUnion, J]
            constructor
            · rintro ⟨m, hm⟩
              rcases eq_or_ne m i with rfl | hmi
              · obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq hij.symm
                exact ⟨t, by simp [ht, hm]⟩
              · obtain ⟨t, rfl⟩ := Fin.exists_succAbove_eq hmi
                refine ⟨t, ?_⟩
                split_ifs with h
                · rw [h] at hm
                  exact Or.inr hm
                · exact hm
            · rintro ⟨t, ht⟩
              split_ifs at ht
              · rcases ht with h1 | h2
                · exact ⟨i, h1⟩
                · exact ⟨j, h2⟩
              · exact ⟨_, ht⟩
        rw [hdim] at hle
        exact absurd (Nat.cast_le.mp hle) (by omega)
    have hI_inj : Function.Injective I := by
      intro i j heq
      by_contra hij
      have hdisj := (hI_sep hij).disjoint
      obtain ⟨x, hx⟩ := hI_nonempty j
      exact Set.disjoint_left.mp hdisj (heq ▸ hx) hx
    let ℱ : Finset (Set ℤ) := Finset.univ.image I
    have hℱ_card : ℱ.card = k := by
      rw [Finset.card_image_of_injective _ hI_inj, Finset.card_fin]
    have hℱ_non : ∀ J ∈ ℱ, J.Nonempty ∧ J.OrdConnected := by
      rintro J hJ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hJ
      exact ⟨hI_nonempty i, hI_conn i⟩
    have hℱ_sep : (ℱ : Set (Set ℤ)).Pairwise IsWellSeparated := by
      rintro A hA B hB hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
      exact hI_sep (fun hij ↦ hne (hij ▸ rfl))
    have hℱ_cov : S = ⋃ J ∈ ℱ, J := by
      rw [hI_cov]
      ext x
      simp [ℱ]
    have h_eq_comp : ∀ (G : Finset (Set ℤ)),
        (∀ J ∈ G, J.Nonempty ∧ J.OrdConnected) →
        (G : Set (Set ℤ)).Pairwise IsWellSeparated →
        S = ⋃ J ∈ G, J →
        ∀ J ∈ G, ∃ x ∈ S, J = S.intComponent x := by
      intro G hG_non hG_sep hG_cov J hJG
      obtain ⟨x, hxJ⟩ := (hG_non J hJG).1
      have hxS : x ∈ S := by rw [hG_cov]; exact Set.mem_biUnion hJG hxJ
      have hJS : J ⊆ S := fun z hz ↦ by rw [hG_cov]; exact Set.mem_biUnion hJG hz
      refine ⟨x, hxS, Set.Subset.antisymm ?_ fun y hy ↦ ?_⟩
      · exact subset_intComponent_of_ordConnected (hG_non J hJG).2 hJS hxJ
      · exact mem_of_mem_intComponent_wellSeparated hG_cov hG_sep hJG hxJ hy
    refine ⟨ℱ, ⟨hℱ_card, hℱ_non, hℱ_sep, hℱ_cov⟩, ?_⟩
    rintro ℱ' ⟨-, hℱ'_non, hℱ'_sep, hℱ'_cov⟩
    ext J
    constructor
    · intro hJ'
      obtain ⟨x, hxS, rfl⟩ := h_eq_comp ℱ' hℱ'_non hℱ'_sep hℱ'_cov J hJ'
      have hx_cov := hxS
      rw [hℱ_cov] at hx_cov
      simp only [Set.mem_iUnion, exists_prop] at hx_cov
      obtain ⟨K, hK, hxK⟩ := hx_cov
      have hKS : K ⊆ S := fun z hz ↦ by rw [hℱ_cov]; exact Set.mem_biUnion hK hz
      have hK_eq : K = S.intComponent x := Set.Subset.antisymm
        (subset_intComponent_of_ordConnected (hℱ_non K hK).2 hKS hxK)
        (fun y hy ↦ mem_of_mem_intComponent_wellSeparated hℱ_cov hℱ_sep hK hxK hy)
      exact hK_eq ▸ hK
    · intro hJ
      obtain ⟨x, hxS, rfl⟩ := h_eq_comp ℱ hℱ_non hℱ_sep hℱ_cov J hJ
      have hx_cov := hxS
      rw [hℱ'_cov] at hx_cov
      simp only [Set.mem_iUnion, exists_prop] at hx_cov
      obtain ⟨K, hK, hxK⟩ := hx_cov
      have hKS : K ⊆ S := fun z hz ↦ by rw [hℱ'_cov]; exact Set.mem_biUnion hK hz
      have hK_eq : K = S.intComponent x := Set.Subset.antisymm
        (subset_intComponent_of_ordConnected (hℱ'_non K hK).2 hKS hxK)
        (fun y hy ↦ mem_of_mem_intComponent_wellSeparated hℱ'_cov hℱ'_sep hK hxK hy)
      exact hK_eq ▸ hK
  · rintro ⟨ℱ, ⟨hcard, hnon, hsep, hcov⟩, -⟩
    rw [← hcard]
    exact boxingDim_eq_card_of_pairwise_isWellSeparated hnon hsep hcov

end Set

end BoxingDim

/-! ### 5. Finite boxing dimension and ordered interval decompositions -/

section FinsetBoxingDim

namespace Finset

/-- Existence of a finite order-convex cover for every `S : Finset ℤ`. -/
theorem exists_ordConnected_cover (S : Finset ℤ) :
    ∃ n : ℕ, ∃ I : Fin n → Set ℤ, (∀ i, (I i).OrdConnected) ∧ (S : Set ℤ) = ⋃ i, I i :=
  ⟨S.card, fun i ↦ {((S.equivFin.symm i).val : ℤ)}, fun _ ↦ Set.ordConnected_singleton, by
    ext x
    simp only [Finset.mem_coe, Set.mem_iUnion, Set.mem_singleton_iff]
    exact ⟨fun hx ↦ ⟨S.equivFin ⟨x, hx⟩, by simp⟩,
      fun ⟨i, hi⟩ ↦ hi ▸ (S.equivFin.symm i).property⟩⟩

/-- The **boxing dimension** `S.boxingDim : ℕ` of a finite integer set `S : Finset ℤ`. -/
noncomputable def boxingDim (S : Finset ℤ) : ℕ :=
  @Nat.find (fun n ↦ ∃ I : Fin n → Set ℤ, (∀ i, (I i).OrdConnected) ∧ (S : Set ℤ) = ⋃ i, I i)
    (Classical.decPred _) (exists_ordConnected_cover S)

/-- Casting `Finset.boxingDim S` to `ℕ∞` agrees with `Set.boxingDim (S : Set ℤ)`. -/
@[simp]
theorem coe_boxingDim (S : Finset ℤ) : (S.boxingDim : ℕ∞) = Set.boxingDim (S : Set ℤ) := by
  have hspec : ∃ I : Fin S.boxingDim → Set ℤ,
      (∀ i, (I i).OrdConnected) ∧ (S : Set ℤ) = ⋃ i, I i :=
    @Nat.find_spec _ (Classical.decPred _) (exists_ordConnected_cover S)
  apply le_antisymm
  · by_contra hlt
    have hlt' : Set.boxingDim (S : Set ℤ) < (S.boxingDim : ℕ∞) := lt_of_not_ge hlt
    lift Set.boxingDim (S : Set ℤ) to ℕ using
      (lt_trans hlt' (ENat.natCast_lt_top S.boxingDim)).ne with m hm
    have hm_lt : m < S.boxingDim := by
      have h1 : (m : ℕ∞) < (S.boxingDim : ℕ∞) := hm ▸ hlt'
      exact Nat.cast_lt.mp h1
    have hm_cov := Set.boxingDim_le_iff.mp hm.symm.le
    exact @Nat.find_min _ (Classical.decPred _) (exists_ordConnected_cover S) m hm_lt hm_cov
  · exact Set.boxingDim_le_iff.mpr hspec

/-- The empty finset in `ℤ` has boxing dimension `0`. -/
@[simp]
theorem boxingDim_empty : (∅ : Finset ℤ).boxingDim = 0 := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_boxingDim, Finset.coe_empty, Set.boxingDim_empty,
    Nat.cast_zero]

/-- `S.boxingDim = 0` if and only if `S = ∅`. -/
@[simp]
theorem boxingDim_eq_zero_iff {S : Finset ℤ} : S.boxingDim = 0 ↔ S = ∅ := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_boxingDim, Nat.cast_zero, Set.boxingDim_eq_zero_iff,
    Finset.coe_eq_empty]

/-- `S.boxingDim = 1` if and only if `S` is a nonempty bounded discrete interval `Finset.Icc a b`
(`a ≤ b`). -/
theorem boxingDim_eq_one_iff {S : Finset ℤ} :
    S.boxingDim = 1 ↔ ∃ a b : ℤ, a ≤ b ∧ S = Finset.Icc a b := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_boxingDim, Nat.cast_one, Set.boxingDim_eq_one_iff]
  constructor
  · rintro ⟨hne, hconn⟩
    rcases (Set.ordConnected_int_bdd_iff_Icc S.bddBelow S.bddAbove).mp hconn with hemp |
      ⟨a, b, hab, hI⟩
    · exact False.elim (hne.ne_empty hemp)
    · refine ⟨a, b, hab, Finset.coe_injective ?_⟩
      simpa [Finset.coe_Icc] using hI
  · rintro ⟨a, b, hab, rfl⟩
    exact ⟨⟨a, by simp [hab]⟩, by rw [Finset.coe_Icc]; exact Set.ordConnected_Icc⟩

/-- Subadditivity of `Finset.boxingDim` under binary unions. -/
theorem boxingDim_union_le (X Y : Finset ℤ) :
    (X ∪ Y).boxingDim ≤ X.boxingDim + Y.boxingDim := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_add, coe_boxingDim, coe_boxingDim, coe_boxingDim,
    Finset.coe_union]
  exact Set.boxingDim_union_le _ _

/-- Subadditivity of `Finset.boxingDim` under finite unions. -/
theorem boxingDim_biUnion_le {ι : Type*} (s : Finset ι) (I : ι → Finset ℤ) :
    (s.biUnion I).boxingDim ≤ ∑ i ∈ s, (I i).boxingDim := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s has ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    exact (boxingDim_union_le _ _).trans (add_le_add le_rfl ih)

/-- Left-translation invariance of `Finset.boxingDim`. -/
theorem boxingDim_image_add_left (c : ℤ) (S : Finset ℤ) :
    (S.image (c + ·)).boxingDim = S.boxingDim := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_boxingDim, coe_boxingDim, Finset.coe_image]
  exact Set.boxingDim_image_add_left c (S : Set ℤ)

/-- Pointwise-negation invariance of `Finset.boxingDim`. -/
@[simp]
theorem boxingDim_neg (S : Finset ℤ) : (-S).boxingDim = S.boxingDim := by
  rw [← Nat.cast_inj (R := ℕ∞), coe_boxingDim, coe_boxingDim, Finset.coe_neg]
  exact Set.boxingDim_neg (S : Set ℤ)

private lemma set_Icc_eq_iff_of_le {a b c d : ℤ} (hab : a ≤ b) (hcd : c ≤ d) :
    Set.Icc a b = Set.Icc c d ↔ a = c ∧ b = d := by
  constructor
  · intro heq
    have ha : a ∈ Set.Icc c d := heq ▸ Set.left_mem_Icc.mpr hab
    have hb : b ∈ Set.Icc c d := heq ▸ Set.right_mem_Icc.mpr hab
    have hc : c ∈ Set.Icc a b := heq.symm ▸ Set.left_mem_Icc.mpr hcd
    have hd : d ∈ Set.Icc a b := heq.symm ▸ Set.right_mem_Icc.mpr hcd
    rw [Set.mem_Icc] at ha hb hc hd
    omega
  · rintro ⟨rfl, rfl⟩
    rfl

private lemma strictMono_fin_le {n : ℕ} {f g : Fin n → ℤ} (hf : StrictMono f) (hg : StrictMono g)
    (him : Finset.univ.image f = Finset.univ.image g) : ∀ i : Fin n, f i ≤ g i := by
  classical
  intro i
  by_contra hlt
  have hgt : g i < f i := lt_of_not_ge hlt
  have hmem : ∀ a : Fin (i.val + 1), ∃ b : Fin n, f b = g ⟨a.val, by omega⟩ := by
    intro a
    have ha_mem : g ⟨a.val, by omega⟩ ∈ Finset.univ.image f :=
      him.symm ▸ Finset.mem_image_of_mem g (Finset.mem_univ _)
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp ha_mem
    exact ⟨b, hb⟩
  choose b_of hb_eq using hmem
  have hb_lt : ∀ a : Fin (i.val + 1), (b_of a).val < i.val := by
    intro a
    have hga_le : g ⟨a.val, by omega⟩ ≤ g i := hg.monotone (Fin.mk_le_mk.mpr (by omega))
    have hfb_lt : f (b_of a) < f i := by rw [hb_eq a]; exact lt_of_le_of_lt hga_le hgt
    exact hf.lt_iff_lt.mp hfb_lt
  let ψ : Fin (i.val + 1) → Fin i.val := fun a ↦ ⟨(b_of a).val, hb_lt a⟩
  have hψ_inj : Function.Injective ψ := by
    intro a₁ a₂ h
    have hval : (ψ a₁).val = (ψ a₂).val := congrArg Fin.val h
    have hb_same : b_of a₁ = b_of a₂ := Fin.ext hval
    have hg_same : g ⟨a₁.val, by omega⟩ = g ⟨a₂.val, by omega⟩ := by
      rw [← hb_eq a₁, ← hb_eq a₂, hb_same]
    have ha_same : (⟨a₁.val, by omega⟩ : Fin n) = ⟨a₂.val, by omega⟩ := hg.injective hg_same
    have hval2 : a₁.val = a₂.val := congrArg (Fin.val (n := n)) ha_same
    exact Fin.ext hval2
  have hcard := Fintype.card_le_of_injective ψ hψ_inj
  simp only [Fintype.card_fin] at hcard
  omega

private lemma strictMono_fin_eq_of_image_eq {n : ℕ} {f g : Fin n → ℤ} (hf : StrictMono f)
    (hg : StrictMono g) (him : Finset.univ.image f = Finset.univ.image g) : f = g :=
  funext fun i ↦ le_antisymm (strictMono_fin_le hf hg him i) (strictMono_fin_le hg hf him.symm i)

/-- **Canonical ordered interval decomposition for finite subsets**: if `S : Finset ℤ` satisfies
`S.boxingDim = r + 1`, then there exists a unique pair `(lo, hi)` of endpoint functions
`Fin (r + 1) → ℤ` satisfying `lo i ≤ hi i`, `hi i.castSucc + 2 ≤ lo i.succ`, and
`S = Finset.univ.biUnion fun i ↦ Finset.Icc (lo i) (hi i)`. -/
theorem existsUnique_ordered_intervals_of_boxingDim_eq {S : Finset ℤ} {r : ℕ}
    (hr : S.boxingDim = r + 1) :
    ∃! p : (Fin (r + 1) → ℤ) × (Fin (r + 1) → ℤ),
      (∀ i : Fin (r + 1), p.1 i ≤ p.2 i) ∧
      (∀ i : Fin r, p.2 i.castSucc + 2 ≤ p.1 i.succ) ∧
      S = Finset.univ.biUnion (fun i ↦ Finset.Icc (p.1 i) (p.2 i)) := by
  classical
  have hset : Set.boxingDim (S : Set ℤ) = ((r + 1 : ℕ) : ℕ∞) := by
    rw [← coe_boxingDim, hr]
  obtain ⟨ℱ, ⟨hcard, hnon, hsep, hcov⟩, huniq⟩ :=
    Set.boxingDim_eq_coe_iff_existsUnique.mp hset
  have hℱ_bdd : ∀ J ∈ ℱ, ∃ a b : ℤ, a ≤ b ∧ J = Set.Icc a b := by
    intro J hJ
    have hJS : J ⊆ (S : Set ℤ) := fun z hz ↦ by rw [hcov]; exact Set.mem_biUnion hJ hz
    rcases (Set.ordConnected_int_bdd_iff_Icc (S.bddBelow.mono hJS)
        (S.bddAbove.mono hJS)).mp (hnon J hJ).2 with hemp | hab
    · exact False.elim ((hnon J hJ).1.ne_empty hemp)
    · exact hab
  choose lo_of hi_of hle_of hIcc_of using fun J (hJ : J ∈ ℱ) ↦ hℱ_bdd J hJ
  have hlo_inj : ∀ {J₁ J₂ : Set ℤ} (h₁ : J₁ ∈ ℱ) (h₂ : J₂ ∈ ℱ),
      lo_of J₁ h₁ = lo_of J₂ h₂ → J₁ = J₂ := fun {J₁ J₂} h₁ h₂ heq ↦ by
    by_contra hne
    have hdisj := (hsep (Finset.mem_coe.mpr h₁) (Finset.mem_coe.mpr h₂) hne).disjoint
    have hm1 : lo_of J₁ h₁ ∈ J₁ :=
      (hIcc_of J₁ h₁).superset (Set.left_mem_Icc.mpr (hle_of J₁ h₁))
    have hm2 : lo_of J₁ h₁ ∈ J₂ :=
      (hIcc_of J₂ h₂).superset (by rw [heq]; exact Set.left_mem_Icc.mpr (hle_of J₂ h₂))
    exact Set.disjoint_left.mp hdisj hm1 hm2
  let L : Finset ℤ := ℱ.attach.image fun p ↦ lo_of p.val p.property
  have hL_card : L.card = r + 1 := by
    have hinj : Function.Injective (fun p : ℱ ↦ lo_of p.val p.property) :=
      fun p₁ p₂ h ↦ Subtype.ext (hlo_inj p₁.property p₂.property h)
    rw [Finset.card_image_of_injective _ hinj, Finset.card_attach, hcard]
  let iso := L.orderIsoOfFin hL_card
  have h_mem_L : ∀ i : Fin (r + 1), ∃ p : ℱ, lo_of p.val p.property = (iso i).val := by
    intro i
    obtain ⟨p, -, hEq⟩ := Finset.mem_image.mp (iso i).property
    exact ⟨p, hEq⟩
  choose p_of hlo_eq using h_mem_L
  let lo : Fin (r + 1) → ℤ := fun i ↦ (iso i).val
  let hi : Fin (r + 1) → ℤ := fun i ↦ hi_of (p_of i).val (p_of i).property
  have hlo_strict : StrictMono lo := fun _ _ hab ↦ iso.strictMono hab
  have hle : ∀ i : Fin (r + 1), lo i ≤ hi i := fun i ↦ by
    dsimp [lo, hi]
    rw [← hlo_eq i]
    exact hle_of _ _
  have hsep_ord : ∀ i : Fin r, hi i.castSucc + 2 ≤ lo i.succ := by
    intro i
    have hlt : lo i.castSucc < lo i.succ := hlo_strict Fin.castSucc_lt_succ
    have hne : (p_of i.castSucc).val ≠ (p_of i.succ).val := by
      intro hEq
      have hp_eq : p_of i.castSucc = p_of i.succ := Subtype.ext hEq
      have hlo_same : lo i.castSucc = lo i.succ := by
        dsimp [lo]
        rw [← hlo_eq i.castSucc, ← hlo_eq i.succ, hp_eq]
      exact hlt.ne hlo_same
    have hsep_i := hsep (Finset.mem_coe.mpr (p_of i.castSucc).property)
      (Finset.mem_coe.mpr (p_of i.succ).property) hne
    rw [hIcc_of (p_of i.castSucc).val (p_of i.castSucc).property,
      hIcc_of (p_of i.succ).val (p_of i.succ).property, hlo_eq i.castSucc, hlo_eq i.succ,
      Set.isWellSeparated_Icc_iff (hle i.castSucc) (hle i.succ)] at hsep_i
    rcases hsep_i with hgood | hbad
    · exact hgood
    · have := hle i.succ
      omega
  have hS_eq : S = Finset.univ.biUnion (fun i ↦ Finset.Icc (lo i) (hi i)) := by
    apply Finset.coe_injective
    rw [Finset.coe_biUnion, hcov]
    ext x
    simp only [Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Finset.coe_Icc, Set.mem_iUnion,
      exists_prop]
    constructor
    · rintro ⟨J, hJ, hxJ⟩
      have hlo_L : lo_of J hJ ∈ L := Finset.mem_image.mpr ⟨⟨J, hJ⟩, Finset.mem_attach _ _, rfl⟩
      let i := iso.symm ⟨lo_of J hJ, hlo_L⟩
      have hi_lo : lo i = lo_of J hJ := by simp [lo, i]
      have hp_eq : (p_of i).val = J := hlo_inj (p_of i).property hJ ((hlo_eq i).trans hi_lo)
      refine ⟨i, ?_⟩
      have hIcc_same : Set.Icc (lo i) (hi i) = J := by
        have h1 := hIcc_of (p_of i).val (p_of i).property
        dsimp [lo, hi]
        rw [← hlo_eq i, ← h1]
        exact hp_eq
      exact hIcc_same.symm ▸ hxJ
    · rintro ⟨i, hxi⟩
      refine ⟨(p_of i).val, (p_of i).property, ?_⟩
      rw [hIcc_of (p_of i).val (p_of i).property, hlo_eq i]
      exact hxi
  refine ⟨(lo, hi), ⟨hle, hsep_ord, hS_eq⟩, ?_⟩
  rintro ⟨lo', hi'⟩ ⟨hle', hsep', hS'⟩
  dsimp only at hle' hsep' hS'
  have hsep'_all : ∀ a b : Fin (r + 1), a < b → hi' a + 2 ≤ lo' b := by
    intro a b hab
    have hstep : ∀ d : ℕ, ∀ x y : Fin (r + 1), y.val = x.val + 1 + d → hi' x + 2 ≤ lo' y := by
      intro d
      induction d with
      | zero =>
        intro x y hxy
        have hx_lt : x.val < r := by have := y.isLt; omega
        have h1 := hsep' ⟨x.val, hx_lt⟩
        have hx_eq : (⟨x.val, hx_lt⟩ : Fin r).castSucc = x := Fin.ext rfl
        have hy_eq : (⟨x.val, hx_lt⟩ : Fin r).succ = y := Fin.ext (by simpa using hxy.symm)
        rw [hx_eq, hy_eq] at h1
        exact h1
      | succ d ih =>
        intro x y hxy
        have hy_lt : y.val < r + 1 := y.isLt
        have hz_lt : x.val + 1 + d < r := by omega
        let z : Fin (r + 1) := ⟨x.val + 1 + d, by omega⟩
        have h1 := ih x z rfl
        have h2 := hsep' ⟨x.val + 1 + d, hz_lt⟩
        have hz_eq : (⟨x.val + 1 + d, hz_lt⟩ : Fin r).castSucc = z := Fin.ext rfl
        have hy_eq : (⟨x.val + 1 + d, hz_lt⟩ : Fin r).succ = y :=
          Fin.ext (by dsimp; omega)
        rw [hz_eq, hy_eq] at h2
        have hle_z := hle' z
        omega
    exact hstep (b.val - a.val - 1) a b (by omega)
  have hlo'_strict : StrictMono lo' := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    have h1 := hle' i.castSucc
    have h2 := hsep' i
    omega
  let ℱ' : Finset (Set ℤ) := Finset.univ.image fun i ↦ Set.Icc (lo' i) (hi' i)
  have hI'_inj : Function.Injective (fun i : Fin (r + 1) ↦ Set.Icc (lo' i) (hi' i)) := by
    intro i j heq
    exact hlo'_strict.injective ((set_Icc_eq_iff_of_le (hle' i) (hle' j)).mp heq).1
  have hℱ'_eq : ℱ' = ℱ := by
    apply huniq
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ hI'_inj, Finset.card_fin]
    · rintro J hJ
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hJ
      exact ⟨⟨lo' i, Set.left_mem_Icc.mpr (hle' i)⟩, Set.ordConnected_Icc⟩
    · rintro A hA B hB hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hA)
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hB)
      rw [Set.isWellSeparated_Icc_iff (hle' i) (hle' j)]
      rcases lt_trichotomy i j with hij | rfl | hij
      · exact Or.inl (hsep'_all i j hij)
      · exact False.elim (hne rfl)
      · exact Or.inr (hsep'_all j i hij)
    · conv_lhs => rw [hS']
      rw [Finset.coe_biUnion]
      ext x
      simp [ℱ']
  have hℱ_img : ℱ = Finset.univ.image (fun i ↦ Set.Icc (lo i) (hi i)) := by
    ext J
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hJ
      have hlo_L : lo_of J hJ ∈ L := Finset.mem_image.mpr ⟨⟨J, hJ⟩, Finset.mem_attach _ _, rfl⟩
      let i := iso.symm ⟨lo_of J hJ, hlo_L⟩
      have hi_lo : lo i = lo_of J hJ := by simp [lo, i]
      have hp_eq : (p_of i).val = J := hlo_inj (p_of i).property hJ ((hlo_eq i).trans hi_lo)
      refine ⟨i, ?_⟩
      have h1 := hIcc_of (p_of i).val (p_of i).property
      dsimp [lo, hi]
      rw [← hlo_eq i, ← h1]
      exact hp_eq
    · rintro ⟨i, rfl⟩
      have h1 := hIcc_of (p_of i).val (p_of i).property
      have h2 : Set.Icc (lo i) (hi i) = (p_of i).val := by
        dsimp [lo, hi]
        rw [← hlo_eq i, ← h1]
      exact h2 ▸ (p_of i).property
  have himg_lo : Finset.univ.image lo' = Finset.univ.image lo := by
    have hmem : ∀ i, ∃ j, Set.Icc (lo' i) (hi' i) = Set.Icc (lo j) (hi j) := by
      intro i
      have hJ : Set.Icc (lo' i) (hi' i) ∈ ℱ :=
        hℱ'_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
      rw [hℱ_img] at hJ
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hJ
      exact ⟨j, hj.symm⟩
    have hmem2 : ∀ j, ∃ i, Set.Icc (lo j) (hi j) = Set.Icc (lo' i) (hi' i) := by
      intro j
      have hJ : Set.Icc (lo j) (hi j) ∈ ℱ' := by
        rw [hℱ'_eq, hℱ_img]
        exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
      obtain ⟨i, -, hi⟩ := Finset.mem_image.mp hJ
      exact ⟨i, hi.symm⟩
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      obtain ⟨j, hj⟩ := hmem i
      exact ⟨j, ((set_Icc_eq_iff_of_le (hle' i) (hle j)).mp hj).1.symm⟩
    · rintro ⟨j, rfl⟩
      obtain ⟨i, hi⟩ := hmem2 j
      exact ⟨i, ((set_Icc_eq_iff_of_le (hle j) (hle' i)).mp hi).1.symm⟩
  have hlo_eq_fin : lo' = lo := strictMono_fin_eq_of_image_eq hlo'_strict hlo_strict himg_lo
  have hhi_eq_fin : hi' = hi := by
    ext i
    have hJ : Set.Icc (lo' i) (hi' i) ∈ ℱ :=
      hℱ'_eq ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    rw [hℱ_img] at hJ
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hJ
    have h_eq := (set_Icc_eq_iff_of_le (hle j) (hle' i)).mp hj
    have hij : j = i := hlo_strict.injective (h_eq.1.trans (congrFun hlo_eq_fin i))
    exact (hij ▸ h_eq.2).symm
  ext i <;> simp [hlo_eq_fin, hhi_eq_fin]

end Finset

end FinsetBoxingDim

/-! ### 6. Concrete witnesses (including infinite and small finite sets) -/

section Witnesses

namespace Set

/-- The set of even integers has infinite boxing dimension (`⊤`). -/
theorem boxingDim_evenInts_eq_top : ({x : ℤ | Even x}).boxingDim = ⊤ := by
  by_contra hne
  have hlt : ({x : ℤ | Even x}).boxingDim < ⊤ := lt_top_iff_ne_top.mpr hne
  obtain ⟨n, I, hI, hcov⟩ := boxingDim_lt_top_iff.mp hlt
  have hmem : ∀ k : ℕ, (2 * (k : ℤ)) ∈ ⋃ i : Fin n, I i := fun k ↦ by
    rw [← hcov]
    exact ⟨(k : ℤ), by ring⟩
  choose f hf using fun k : ℕ ↦ Set.mem_iUnion.mp (hmem k)
  have hpig : ∃ a b : ℕ, a < b ∧ f a = f b := by
    by_contra hno
    push Not at hno
    have hinj : Function.Injective (fun k : Fin (n + 1) ↦ f k.val) := by
      intro a b hab
      rcases lt_trichotomy a.val b.val with h1 | h2 | h3
      · exact False.elim ((hno a.val b.val h1) hab)
      · exact Fin.ext h2
      · exact False.elim ((hno b.val a.val h3) hab.symm)
    have := Fintype.card_le_of_injective _ hinj
    simp at this
  obtain ⟨a, b, hab, heq⟩ := hpig
  have hodd_in : 2 * (a : ℤ) + 1 ∈ I (f a) :=
    (hI (f a)).out (hf a) (heq ▸ hf b) ⟨by omega, by omega⟩
  have hodd_S : 2 * (a : ℤ) + 1 ∈ ({x : ℤ | Even x} : Set ℤ) := by
    rw [hcov]
    exact Set.mem_iUnion.mpr ⟨f a, hodd_in⟩
  obtain ⟨m, hm⟩ := hodd_S
  omega

/-- The set of odd integers has infinite boxing dimension (`⊤`). -/
theorem boxingDim_oddInts_eq_top : ({x : ℤ | Odd x}).boxingDim = ⊤ := by
  have heq : ({x : ℤ | Odd x} : Set ℤ) = (fun x ↦ 1 + x) '' {x : ℤ | Even x} := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨2 * m, ⟨m, by ring⟩, by ring⟩
    · rintro ⟨y, ⟨m, rfl⟩, rfl⟩
      exact ⟨m, by ring⟩
  rw [heq, boxingDim_image_add_left, boxingDim_evenInts_eq_top]

/-- Concrete witness: `{0, 5} ∪ {x : ℤ | 7 ≤ x}` has boxing dimension `3`. -/
theorem boxingDim_three_witness : ({0, 5} ∪ Set.Ici (7 : ℤ)).boxingDim = 3 := by
  classical
  let ℱ : Finset (Set ℤ) := {{0}, {5}, Set.Ici (7 : ℤ)}
  have h05 : ({0} : Set ℤ) ≠ {5} := by
    intro h; have : (0 : ℤ) ∈ ({5} : Set ℤ) := h ▸ rfl; simp at this
  have h07 : ({0} : Set ℤ) ≠ Set.Ici 7 := by
    intro h; have : (0 : ℤ) ∈ Set.Ici (7 : ℤ) := h ▸ rfl; simp at this
  have h57 : ({5} : Set ℤ) ≠ Set.Ici 7 := by
    intro h; have : (5 : ℤ) ∈ Set.Ici (7 : ℤ) := h ▸ rfl; simp at this
  have hcard : ℱ.card = 3 := by simp [ℱ, h05, h07, h57]
  have hnon : ∀ I ∈ ℱ, I.Nonempty ∧ I.OrdConnected := by
    intro I hI
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl | rfl
    · exact ⟨⟨0, rfl⟩, ordConnected_singleton⟩
    · exact ⟨⟨5, rfl⟩, ordConnected_singleton⟩
    · exact ⟨⟨7, Set.mem_Ici.mpr le_rfl⟩, ordConnected_Ici⟩
  have hsep : (ℱ : Set (Set ℤ)).Pairwise IsWellSeparated := by
    intro A hA B hB hne
    simp only [ℱ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl | rfl <;> rcases hB with rfl | rfl | rfl
    · exact False.elim (hne rfl)
    · intro x hx y hy; simp_all
    · intro x hx y hy; simp only [Set.mem_singleton_iff] at hx; subst hx
      simp only [Set.mem_Ici] at hy; rw [abs_of_nonpos (by omega)]; omega
    · intro x hx y hy; simp_all
    · exact False.elim (hne rfl)
    · intro x hx y hy; simp only [Set.mem_singleton_iff] at hx; subst hx
      simp only [Set.mem_Ici] at hy; rw [abs_of_nonpos (by omega)]; omega
    · intro x hx y hy; simp only [Set.mem_singleton_iff] at hy; subst hy
      simp only [Set.mem_Ici] at hx; rw [abs_of_nonneg (by omega)]; omega
    · intro x hx y hy; simp only [Set.mem_singleton_iff] at hy; subst hy
      simp only [Set.mem_Ici] at hx; rw [abs_of_nonneg (by omega)]; omega
    · exact False.elim (hne rfl)
  have hcov : ({0, 5} ∪ Set.Ici (7 : ℤ)) = ⋃ I ∈ ℱ, I := by
    ext x
    simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Ici,
      Set.mem_iUnion, exists_prop, ℱ, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | hx)
      · exact ⟨{0}, Or.inl rfl, rfl⟩
      · exact ⟨{5}, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨Set.Ici 7, Or.inr (Or.inr rfl), hx⟩
    · rintro ⟨I, rfl | rfl | rfl, hx⟩
      · exact Or.inl (Or.inl hx)
      · exact Or.inl (Or.inr hx)
      · exact Or.inr hx
  have hmain := boxingDim_eq_card_of_pairwise_isWellSeparated hnon hsep hcov
  simpa [hcard] using hmain

/-- Concrete witness: `{-2, 2, 3} : Set ℤ` has boxing dimension `2`. -/
theorem boxingDim_two_witness : ({-2, 2, 3} : Set ℤ).boxingDim = 2 := by
  let ℱ : Finset (Set ℤ) := {{(-2 : ℤ)}, Set.Icc (2 : ℤ) 3}
  have hne : ({(-2 : ℤ)} : Set ℤ) ≠ Set.Icc (2 : ℤ) 3 := by
    intro h; have : (-2 : ℤ) ∈ Set.Icc (2 : ℤ) 3 := h ▸ rfl; simp at this
  have hcard : ℱ.card = 2 := by simp [ℱ, hne]
  have hnon : ∀ I ∈ ℱ, I.Nonempty ∧ I.OrdConnected := by
    intro I hI
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hI
    rcases hI with rfl | rfl
    · exact ⟨⟨-2, rfl⟩, ordConnected_singleton⟩
    · exact ⟨⟨2, by simp⟩, ordConnected_Icc⟩
  have hsep : (ℱ : Set (Set ℤ)).Pairwise IsWellSeparated := by
    intro A hA B hB hAB
    simp only [ℱ, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hA hB
    rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
    · exact False.elim (hAB rfl)
    · intro x hx y hy; simp only [Set.mem_singleton_iff] at hx; subst hx
      simp only [Set.mem_Icc] at hy; rw [abs_of_nonpos (by omega)]; omega
    · intro x hx y hy; simp only [Set.mem_singleton_iff] at hy; subst hy
      simp only [Set.mem_Icc] at hx; rw [abs_of_nonneg (by omega)]; omega
    · exact False.elim (hAB rfl)
  have hcov : ({-2, 2, 3} : Set ℤ) = ⋃ I ∈ ℱ, I := by
    ext x
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion, exists_prop,
      ℱ, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨{-2}, Or.inl rfl, rfl⟩
      · exact ⟨Set.Icc 2 3, Or.inr rfl, by simp⟩
      · exact ⟨Set.Icc 2 3, Or.inr rfl, by simp⟩
    · rintro ⟨I, rfl | rfl, hx⟩
      · exact Or.inl hx
      · simp only [Set.mem_Icc] at hx; omega
  have hmain := boxingDim_eq_card_of_pairwise_isWellSeparated hnon hsep hcov
  simpa [hcard] using hmain

end Set

end Witnesses
