module

public import PaperLib.Combinatorics.Words.Bifix

/-!
# Cross-Bifix-Free Words, Non-Overlapping Pairs, and Strong Non-Overlapping Word Sets

This module extends `PaperLib.Combinatorics.Words.Bifix` with the theory of cross-bifix-free
word pairs, non-overlapping words, strong non-overlapping words (excluding proper infix
containment), non-overlapping word sets, and boundary-aligned slice-overlap rigidity for finite
words `List α`:

1. **Cross-bifix-free pairs (`List.IsCrossBifixFree`)**:
   two words `u, v : List α` are cross-bifix-free if no nonempty word strictly shorter than both
   `u` and `v` is simultaneously a prefix of one and a suffix of the other, with symmetry,
   diagonal reduction to `List.IsBifixFree`, empty/singleton cases, bounded prefix-suffix
   characterization `List.isCrossBifixFree_iff_take_ne_drop`, and decidability.
2. **Non-overlapping pairs (`List.IsNonOverlapping`)**:
   `u` and `v` are non-overlapping if both are bifix-free (`List.IsBifixFree`) and they are
   cross-bifix-free, with symmetry, diagonal reduction, and decidability.
3. **Strong non-overlapping pairs (`List.IsStrongNonOverlapping`)**:
   `u` and `v` are strong non-overlapping if they are non-overlapping and neither word occurs as a
   proper contiguous infix of the other (`v ≠ α₁ ++ u ++ β₁` and `u ≠ α₁ ++ v ++ β₁` whenever
   `α₁ ≠ [] ∨ β₁ ≠ []`), with equal-length collapse, bounded slice characterization
   `List.isStrongNonOverlapping_iff_take_drop`, and decidability.
4. **Word sets (`List.IsNonOverlappingSet`, `List.IsStrongNonOverlappingSet`)**:
   pairwise predicates on `Set (List α)`, characterization via bifix-freeness and
   cross-bifix-freeness, monotonicity, uniform-length equivalence, and `Finset` decidable bridges.
5. **Slice-overlap rigidity (`List.eq_of_isStrongNonOverlapping_slice_overlap`)**:
   any nonempty boundary-aligned slice overlap between two strong non-overlapping words forces
   both slices to span the full words and forces `u = v`.
6. **Concrete binary witnesses over `Fin 2`**:
   explicit pairs separating `IsNonOverlapping` from `IsStrongNonOverlapping`, a nontrivial
   unequal-length strong non-overlapping pair, and corresponding set witnesses.

## Main declarations

- `List.IsCrossBifixFree`, `List.isCrossBifixFree_iff_take_ne_drop`,
  `List.instDecidableIsCrossBifixFree`: cross-bifix-freeness of word pairs.
- `List.IsNonOverlapping`, `List.instDecidableIsNonOverlapping`: non-overlapping word pairs.
- `List.IsStrongNonOverlapping`, `List.isStrongNonOverlapping_of_length_eq`,
  `List.isStrongNonOverlapping_iff_take_drop`, `List.instDecidableIsStrongNonOverlapping`:
  strong non-overlapping word pairs.
- `List.IsNonOverlappingSet`, `List.IsStrongNonOverlappingSet`,
  `List.isNonOverlappingSet_iff_bifixFree_and_crossBifixFree`,
  `List.isStrongNonOverlappingSet_of_forall_length_eq`,
  `List.forall_mem_finset_isStrongNonOverlapping_iff`: set-level theory and finite-set bridges.
- `List.eq_of_isStrongNonOverlapping_slice_overlap`: boundary-aligned slice-overlap rigidity.

## References

* Elena Barcucci, Antonio Bernini, Stefano Bilotta, Renzo Pinzani, *A Construction for Variable
  Dimension Strong Non-Overlapping Matrices*, arXiv:2204.09365 (2022) (source licensed under CC
  BY 4.0).
-/

public section

namespace List

section CrossBifixFree

variable {α : Type*}

private lemma take_length_of_isPrefix {p w : List α} (h : p <+: w) :
    w.take p.length = p := by
  rcases h with ⟨r, rfl⟩
  exact take_left

private lemma drop_sub_length_of_isSuffix {p w : List α} (h : p <:+ w) :
    w.drop (w.length - p.length) = p := by
  rcases h with ⟨l, hl⟩
  rw [← hl, length_append, Nat.add_sub_cancel, drop_left]

/-- Two finite words `u` and `v` are cross-bifix-free if no nonempty word strictly shorter than
both `u` and `v` is simultaneously a prefix of one and a suffix of the other. -/
@[expose] def IsCrossBifixFree (u v : List α) : Prop :=
  ∀ p : List α, p ≠ [] → p.length < u.length → p.length < v.length →
    ¬ (p <+: u ∧ p <:+ v) ∧ ¬ (p <+: v ∧ p <:+ u)

/-- Definitional unfolding of `List.IsCrossBifixFree`. -/
lemma isCrossBifixFree_def (u v : List α) :
    IsCrossBifixFree u v ↔
      ∀ p : List α, p ≠ [] → p.length < u.length → p.length < v.length →
        ¬ (p <+: u ∧ p <:+ v) ∧ ¬ (p <+: v ∧ p <:+ u) :=
  Iff.rfl

/-- Characterization of `List.IsCrossBifixFree`. -/
lemma isCrossBifixFree_iff {u v : List α} :
    IsCrossBifixFree u v ↔
      ∀ p : List α, p ≠ [] → p.length < u.length → p.length < v.length →
        ¬ (p <+: u ∧ p <:+ v) ∧ ¬ (p <+: v ∧ p <:+ u) :=
  Iff.rfl

/-- Symmetry of `List.IsCrossBifixFree`. -/
lemma IsCrossBifixFree.symm {u v : List α} (h : IsCrossBifixFree u v) :
    IsCrossBifixFree v u :=
  fun p hp hltv hltu ↦ let ⟨h1, h2⟩ := h p hp hltu hltv; ⟨h2, h1⟩

/-- Commutativity of `List.IsCrossBifixFree`. -/
lemma isCrossBifixFree_comm {u v : List α} :
    IsCrossBifixFree u v ↔ IsCrossBifixFree v u :=
  ⟨IsCrossBifixFree.symm, IsCrossBifixFree.symm⟩

/-- A word `u` is cross-bifix-free with itself if and only if `u` is bifix-free. -/
lemma isCrossBifixFree_self_iff_isBifixFree {u : List α} :
    IsCrossBifixFree u u ↔ IsBifixFree u := by
  simp only [isCrossBifixFree_iff, isBifixFree_iff, isProperBifix_iff, and_self]
  constructor
  · intro h p hp
    exact h p hp.1 hp.2.1 hp.2.1 hp.2.2
  · intro h p hne hlt _ hp
    exact h p ⟨hne, hlt, hp⟩

/-- The empty word `[]` is cross-bifix-free with every word `v`. -/
lemma isCrossBifixFree_nil_left (v : List α) : IsCrossBifixFree [] v :=
  fun _ _ hlt ↦ absurd hlt (Nat.not_lt_zero _)

/-- Every word `u` is cross-bifix-free with the empty word `[]`. -/
lemma isCrossBifixFree_nil_right (u : List α) : IsCrossBifixFree u [] :=
  (isCrossBifixFree_nil_left u).symm

/-- Every single-letter word `[a]` is cross-bifix-free with every word `v`. -/
lemma isCrossBifixFree_singleton_left (a : α) (v : List α) : IsCrossBifixFree [a] v := by
  intro p hp hlt _
  have hpos : 0 < p.length := length_pos_of_ne_nil hp
  simp only [length_singleton] at hlt
  omega

/-- Every word `u` is cross-bifix-free with every single-letter word `[a]`. -/
lemma isCrossBifixFree_singleton_right (u : List α) (a : α) : IsCrossBifixFree u [a] :=
  (isCrossBifixFree_singleton_left a u).symm

/-- Bounded prefix-suffix characterization of `List.IsCrossBifixFree` over
`k ∈ Finset.Ico 1 (min u.length v.length)`. -/
lemma isCrossBifixFree_iff_take_ne_drop {u v : List α} :
    IsCrossBifixFree u v ↔
      ∀ k ∈ Finset.Ico 1 (min u.length v.length),
        u.take k ≠ v.drop (v.length - k) ∧ v.take k ≠ u.drop (u.length - k) := by
  constructor
  · intro h k hk
    rw [Finset.mem_Ico] at hk
    have hku : k < u.length := lt_of_lt_of_le hk.2 (min_le_left _ _)
    have hkv : k < v.length := lt_of_lt_of_le hk.2 (min_le_right _ _)
    constructor
    · intro heq
      have hlen : (u.take k).length = k := length_take_of_le hku.le
      have hne : u.take k ≠ [] := ne_nil_of_length_pos (by omega)
      exact (h (u.take k) hne (by omega) (by omega)).1
        ⟨take_prefix k u, heq ▸ drop_suffix (v.length - k) v⟩
    · intro heq
      have hlen : (v.take k).length = k := length_take_of_le hkv.le
      have hne : v.take k ≠ [] := ne_nil_of_length_pos (by omega)
      exact (h (v.take k) hne (by omega) (by omega)).2
        ⟨take_prefix k v, heq ▸ drop_suffix (u.length - k) u⟩
  · intro h p hp hltu hltv
    have hmem : p.length ∈ Finset.Ico 1 (min u.length v.length) :=
      Finset.mem_Ico.mpr ⟨length_pos_of_ne_nil hp, lt_min hltu hltv⟩
    have hne := h p.length hmem
    constructor
    · rintro ⟨hpu, hpv⟩
      exact hne.1 ((take_length_of_isPrefix hpu).trans (drop_sub_length_of_isSuffix hpv).symm)
    · rintro ⟨hpv, hpu⟩
      exact hne.2 ((take_length_of_isPrefix hpv).trans (drop_sub_length_of_isSuffix hpu).symm)

/-- Decidability of `List.IsCrossBifixFree u v` when `α` has decidable equality. -/
instance instDecidableIsCrossBifixFree [DecidableEq α] (u v : List α) :
    Decidable (IsCrossBifixFree u v) :=
  decidable_of_iff _ isCrossBifixFree_iff_take_ne_drop.symm

end CrossBifixFree

section NonOverlapping

variable {α : Type*}

/-- Two finite words `u` and `v` are non-overlapping if both are bifix-free and they are
cross-bifix-free. -/
@[expose] def IsNonOverlapping (u v : List α) : Prop :=
  IsBifixFree u ∧ IsBifixFree v ∧ IsCrossBifixFree u v

/-- Definitional unfolding of `List.IsNonOverlapping`. -/
lemma isNonOverlapping_def (u v : List α) :
    IsNonOverlapping u v ↔ IsBifixFree u ∧ IsBifixFree v ∧ IsCrossBifixFree u v :=
  Iff.rfl

/-- Characterization of `List.IsNonOverlapping`. -/
lemma isNonOverlapping_iff {u v : List α} :
    IsNonOverlapping u v ↔ IsBifixFree u ∧ IsBifixFree v ∧ IsCrossBifixFree u v :=
  Iff.rfl

/-- The left word of a non-overlapping pair is bifix-free. -/
lemma IsNonOverlapping.isBifixFree_left {u v : List α} (h : IsNonOverlapping u v) :
    IsBifixFree u :=
  h.1

/-- The right word of a non-overlapping pair is bifix-free. -/
lemma IsNonOverlapping.isBifixFree_right {u v : List α} (h : IsNonOverlapping u v) :
    IsBifixFree v :=
  h.2.1

/-- A non-overlapping pair of words is cross-bifix-free. -/
lemma IsNonOverlapping.isCrossBifixFree {u v : List α} (h : IsNonOverlapping u v) :
    IsCrossBifixFree u v :=
  h.2.2

/-- Symmetry of `List.IsNonOverlapping`. -/
lemma IsNonOverlapping.symm {u v : List α} (h : IsNonOverlapping u v) :
    IsNonOverlapping v u :=
  ⟨h.2.1, h.1, h.2.2.symm⟩

/-- Commutativity of `List.IsNonOverlapping`. -/
lemma isNonOverlapping_comm {u v : List α} :
    IsNonOverlapping u v ↔ IsNonOverlapping v u :=
  ⟨IsNonOverlapping.symm, IsNonOverlapping.symm⟩

/-- A word `u` is non-overlapping with itself if and only if `u` is bifix-free. -/
lemma isNonOverlapping_self_iff {u : List α} :
    IsNonOverlapping u u ↔ IsBifixFree u := by
  simp only [isNonOverlapping_iff, isCrossBifixFree_self_iff_isBifixFree, and_self]

/-- `[]` and `v` are non-overlapping if and only if `v` is bifix-free. -/
lemma isNonOverlapping_nil_left (v : List α) :
    IsNonOverlapping [] v ↔ IsBifixFree v := by
  simp only [isNonOverlapping_iff, isBifixFree_nil, isCrossBifixFree_nil_left, true_and, and_true]

/-- `u` and `[]` are non-overlapping if and only if `u` is bifix-free. -/
lemma isNonOverlapping_nil_right (u : List α) :
    IsNonOverlapping u [] ↔ IsBifixFree u := by
  rw [isNonOverlapping_comm, isNonOverlapping_nil_left]

/-- Decidability of `List.IsNonOverlapping u v` when `α` has decidable equality. -/
instance instDecidableIsNonOverlapping [DecidableEq α] (u v : List α) :
    Decidable (IsNonOverlapping u v) :=
  decidable_of_iff _ isNonOverlapping_iff.symm

end NonOverlapping

section StrongNonOverlapping

variable {α : Type*}

/-- Two finite words `u` and `v` are strong non-overlapping if they are non-overlapping and neither
word occurs as a proper contiguous infix of the other (`v ≠ α₁ ++ u ++ β₁` and
`u ≠ α₁ ++ v ++ β₁` whenever `α₁ ≠ [] ∨ β₁ ≠ []`). -/
@[expose] def IsStrongNonOverlapping (u v : List α) : Prop :=
  IsNonOverlapping u v ∧
    ∀ α₁ β₁ : List α, α₁ ≠ [] ∨ β₁ ≠ [] → v ≠ α₁ ++ u ++ β₁ ∧ u ≠ α₁ ++ v ++ β₁

/-- Definitional unfolding of `List.IsStrongNonOverlapping`. -/
lemma isStrongNonOverlapping_def (u v : List α) :
    IsStrongNonOverlapping u v ↔
      IsNonOverlapping u v ∧
        ∀ α₁ β₁ : List α, α₁ ≠ [] ∨ β₁ ≠ [] → v ≠ α₁ ++ u ++ β₁ ∧ u ≠ α₁ ++ v ++ β₁ :=
  Iff.rfl

/-- Characterization of `List.IsStrongNonOverlapping`. -/
lemma isStrongNonOverlapping_iff {u v : List α} :
    IsStrongNonOverlapping u v ↔
      IsNonOverlapping u v ∧
        ∀ α₁ β₁ : List α, α₁ ≠ [] ∨ β₁ ≠ [] → v ≠ α₁ ++ u ++ β₁ ∧ u ≠ α₁ ++ v ++ β₁ :=
  Iff.rfl

/-- A strong non-overlapping pair is non-overlapping. -/
lemma IsStrongNonOverlapping.isNonOverlapping {u v : List α}
    (h : IsStrongNonOverlapping u v) : IsNonOverlapping u v :=
  h.1

/-- Symmetry of `List.IsStrongNonOverlapping`. -/
lemma IsStrongNonOverlapping.symm {u v : List α} (h : IsStrongNonOverlapping u v) :
    IsStrongNonOverlapping v u :=
  ⟨h.1.symm, fun α₁ β₁ hne ↦ let ⟨h1, h2⟩ := h.2 α₁ β₁ hne; ⟨h2, h1⟩⟩

/-- Commutativity of `List.IsStrongNonOverlapping`. -/
lemma isStrongNonOverlapping_comm {u v : List α} :
    IsStrongNonOverlapping u v ↔ IsStrongNonOverlapping v u :=
  ⟨IsStrongNonOverlapping.symm, IsStrongNonOverlapping.symm⟩

/-- Any non-overlapping pair of equal-length words is strong non-overlapping. -/
lemma isStrongNonOverlapping_of_length_eq {u v : List α}
    (hlen : u.length = v.length) (h : IsNonOverlapping u v) :
    IsStrongNonOverlapping u v := by
  refine ⟨h, fun α₁ β₁ hne ↦ ?_⟩
  have hpos : 0 < α₁.length + β₁.length := by
    rcases hne with hα | hβ
    · have := length_pos_of_ne_nil hα; omega
    · have := length_pos_of_ne_nil hβ; omega
  constructor
  · intro hv
    have hvlen := congrArg length hv
    simp only [length_append] at hvlen
    omega
  · intro hu
    have hulen := congrArg length hu
    simp only [length_append] at hulen
    omega

/-- A word `u` is strong non-overlapping with itself if and only if `u` is bifix-free. -/
lemma isStrongNonOverlapping_self_iff {u : List α} :
    IsStrongNonOverlapping u u ↔ IsBifixFree u :=
  ⟨fun h ↦ isNonOverlapping_self_iff.mp h.isNonOverlapping,
    fun h ↦ isStrongNonOverlapping_of_length_eq rfl (isNonOverlapping_self_iff.mpr h)⟩

private lemma not_proper_infix_iff_take_drop {a b : List α} :
    (∀ α₁ β₁ : List α, α₁ ≠ [] ∨ β₁ ≠ [] → b ≠ α₁ ++ a ++ β₁) ↔
      (a.length < b.length →
        ∀ k ∈ Finset.range (b.length - a.length + 1), (b.drop k).take a.length ≠ a) := by
  constructor
  · intro h hlt k hk heq
    rw [Finset.mem_range] at hk
    have hkb : k + a.length ≤ b.length := by omega
    have hb_eq : b = b.take k ++ a ++ b.drop (k + a.length) := by
      have hdrop : b.drop k = a ++ b.drop (k + a.length) := by
        have h1 := take_append_drop a.length (b.drop k)
        rw [heq, drop_drop] at h1
        exact h1.symm
      rw [append_assoc, ← hdrop, take_append_drop]
    have hne : b.take k ≠ [] ∨ b.drop (k + a.length) ≠ [] := by
      by_contra hnil
      rw [not_or, not_not, not_not] at hnil
      have hlen1 := congrArg length hnil.1
      have hlen2 := congrArg length hnil.2
      rw [length_take_of_le (by omega), length_nil] at hlen1
      rw [length_drop, length_nil] at hlen2
      omega
    exact h (b.take k) (b.drop (k + a.length)) hne hb_eq
  · intro h α₁ β₁ hne hb
    have hblen := congrArg length hb
    simp only [length_append] at hblen
    have hpos : 0 < α₁.length + β₁.length := by
      rcases hne with hα | hβ
      · have := length_pos_of_ne_nil hα; omega
      · have := length_pos_of_ne_nil hβ; omega
    have hlt : a.length < b.length := by omega
    have hmem : α₁.length ∈ Finset.range (b.length - a.length + 1) := by
      rw [Finset.mem_range]; omega
    have heq : (b.drop α₁.length).take a.length = a := by
      rw [hb, append_assoc, drop_left, take_left]
    exact h hlt α₁.length hmem heq

/-- Bounded slice characterization of `List.IsStrongNonOverlapping`: `u` and `v` are strong
non-overlapping if and only if they are non-overlapping and neither occurs as a proper infix slice
`(·.drop k).take _` of the other. -/
lemma isStrongNonOverlapping_iff_take_drop {u v : List α} :
    IsStrongNonOverlapping u v ↔
      IsNonOverlapping u v ∧
        (u.length < v.length →
          ∀ k ∈ Finset.range (v.length - u.length + 1), (v.drop k).take u.length ≠ u) ∧
        (v.length < u.length →
          ∀ k ∈ Finset.range (u.length - v.length + 1), (u.drop k).take v.length ≠ v) := by
  rw [isStrongNonOverlapping_iff, ← not_proper_infix_iff_take_drop,
    ← not_proper_infix_iff_take_drop]
  constructor
  · rintro ⟨hnon, h⟩
    exact ⟨hnon, fun α₁ β₁ hne ↦ (h α₁ β₁ hne).1, fun α₁ β₁ hne ↦ (h α₁ β₁ hne).2⟩
  · rintro ⟨hnon, h1, h2⟩
    exact ⟨hnon, fun α₁ β₁ hne ↦ ⟨h1 α₁ β₁ hne, h2 α₁ β₁ hne⟩⟩

/-- Decidability of `List.IsStrongNonOverlapping u v` when `α` has decidable equality. -/
instance instDecidableIsStrongNonOverlapping [DecidableEq α] (u v : List α) :
    Decidable (IsStrongNonOverlapping u v) :=
  decidable_of_iff _ isStrongNonOverlapping_iff_take_drop.symm

end StrongNonOverlapping

section NonOverlappingSets

variable {α : Type*}

/-- A word set `W : Set (List α)` is non-overlapping if every ordered pair of words in `W` is
non-overlapping. -/
@[expose] def IsNonOverlappingSet (W : Set (List α)) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, IsNonOverlapping u v

/-- Definitional unfolding of `List.IsNonOverlappingSet`. -/
lemma isNonOverlappingSet_def (W : Set (List α)) :
    IsNonOverlappingSet W ↔ ∀ u ∈ W, ∀ v ∈ W, IsNonOverlapping u v :=
  Iff.rfl

/-- Characterization of `List.IsNonOverlappingSet`. -/
lemma isNonOverlappingSet_iff {W : Set (List α)} :
    IsNonOverlappingSet W ↔ ∀ u ∈ W, ∀ v ∈ W, IsNonOverlapping u v :=
  Iff.rfl

/-- A word set `W : Set (List α)` is strong non-overlapping if every ordered pair of words in `W`
is strong non-overlapping. -/
@[expose] def IsStrongNonOverlappingSet (W : Set (List α)) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, IsStrongNonOverlapping u v

/-- Definitional unfolding of `List.IsStrongNonOverlappingSet`. -/
lemma isStrongNonOverlappingSet_def (W : Set (List α)) :
    IsStrongNonOverlappingSet W ↔ ∀ u ∈ W, ∀ v ∈ W, IsStrongNonOverlapping u v :=
  Iff.rfl

/-- Characterization of `List.IsStrongNonOverlappingSet`. -/
lemma isStrongNonOverlappingSet_iff {W : Set (List α)} :
    IsStrongNonOverlappingSet W ↔ ∀ u ∈ W, ∀ v ∈ W, IsStrongNonOverlapping u v :=
  Iff.rfl

/-- A word set `W` is non-overlapping if and only if every word in `W` is bifix-free and every
pair of words in `W` is cross-bifix-free. -/
lemma isNonOverlappingSet_iff_bifixFree_and_crossBifixFree {W : Set (List α)} :
    IsNonOverlappingSet W ↔
      (∀ u ∈ W, IsBifixFree u) ∧ ∀ u ∈ W, ∀ v ∈ W, IsCrossBifixFree u v := by
  constructor
  · intro h
    exact ⟨fun u hu ↦ (h u hu u hu).isBifixFree_left,
      fun u hu v hv ↦ (h u hu v hv).isCrossBifixFree⟩
  · rintro ⟨hbf, hcross⟩ u hu v hv
    exact ⟨hbf u hu, hbf v hv, hcross u hu v hv⟩

/-- A word set `W` is non-overlapping if and only if every word in `W` is bifix-free and any two
distinct words in `W` are cross-bifix-free. -/
lemma isNonOverlappingSet_iff_bifixFree_and_crossBifixFree_of_ne {W : Set (List α)} :
    IsNonOverlappingSet W ↔
      (∀ u ∈ W, IsBifixFree u) ∧ ∀ u ∈ W, ∀ v ∈ W, u ≠ v → IsCrossBifixFree u v := by
  rw [isNonOverlappingSet_iff_bifixFree_and_crossBifixFree]
  refine ⟨fun ⟨hbf, hcross⟩ ↦ ⟨hbf, fun u hu v hv _ ↦ hcross u hu v hv⟩,
    fun ⟨hbf, hcross⟩ ↦ ⟨hbf, fun u hu v hv ↦ ?_⟩⟩
  by_cases huv : u = v
  · subst huv
    exact isCrossBifixFree_self_iff_isBifixFree.mpr (hbf u hu)
  · exact hcross u hu v hv huv

/-- Every strong non-overlapping word set is non-overlapping. -/
lemma IsStrongNonOverlappingSet.isNonOverlappingSet {W : Set (List α)}
    (h : IsStrongNonOverlappingSet W) : IsNonOverlappingSet W :=
  fun u hu v hv ↦ (h u hu v hv).isNonOverlapping

/-- Subsets of a non-overlapping word set remain non-overlapping. -/
lemma IsNonOverlappingSet.mono {W₁ W₂ : Set (List α)}
    (hsub : W₁ ⊆ W₂) (h : IsNonOverlappingSet W₂) : IsNonOverlappingSet W₁ :=
  fun u hu v hv ↦ h u (hsub hu) v (hsub hv)

/-- Subsets of a strong non-overlapping word set remain strong non-overlapping. -/
lemma IsStrongNonOverlappingSet.mono {W₁ W₂ : Set (List α)}
    (hsub : W₁ ⊆ W₂) (h : IsStrongNonOverlappingSet W₂) : IsStrongNonOverlappingSet W₁ :=
  fun u hu v hv ↦ h u (hsub hu) v (hsub hv)

/-- If all words in `W` have the same length `s`, then `W` is non-overlapping if and only if it
is strong non-overlapping. -/
theorem isStrongNonOverlappingSet_of_forall_length_eq {W : Set (List α)} {s : ℕ}
    (hs : ∀ u ∈ W, u.length = s) :
    IsNonOverlappingSet W ↔ IsStrongNonOverlappingSet W :=
  ⟨fun h u hu v hv ↦ isStrongNonOverlapping_of_length_eq
    ((hs u hu).trans (hs v hv).symm) (h u hu v hv),
    IsStrongNonOverlappingSet.isNonOverlappingSet⟩

/-- Finite-set bridge: `IsStrongNonOverlappingSet` on `(F : Set (List α))` holds if and only if
every pair `u, v ∈ F` satisfies `IsStrongNonOverlapping u v`. -/
lemma forall_mem_finset_isStrongNonOverlapping_iff {F : Finset (List α)} :
    (∀ u ∈ F, ∀ v ∈ F, IsStrongNonOverlapping u v) ↔
      IsStrongNonOverlappingSet (F : Set (List α)) := by
  simp only [isStrongNonOverlappingSet_iff, Finset.mem_coe]

/-- Finite-set bridge: `IsNonOverlappingSet` on `(F : Set (List α))` holds if and only if every
pair `u, v ∈ F` satisfies `IsNonOverlapping u v`. -/
lemma forall_mem_finset_isNonOverlapping_iff {F : Finset (List α)} :
    (∀ u ∈ F, ∀ v ∈ F, IsNonOverlapping u v) ↔
      IsNonOverlappingSet (F : Set (List α)) := by
  simp only [isNonOverlappingSet_iff, Finset.mem_coe]

/-- Decidability of `IsStrongNonOverlappingSet` on a coerced `Finset (List α)` when `α` has
decidable equality. -/
instance instDecidableIsStrongNonOverlappingSetCoe [DecidableEq α] (F : Finset (List α)) :
    Decidable (IsStrongNonOverlappingSet (F : Set (List α))) :=
  decidable_of_iff _ forall_mem_finset_isStrongNonOverlapping_iff

/-- Decidability of `IsNonOverlappingSet` on a coerced `Finset (List α)` when `α` has decidable
equality. -/
instance instDecidableIsNonOverlappingSetCoe [DecidableEq α] (F : Finset (List α)) :
    Decidable (IsNonOverlappingSet (F : Set (List α))) :=
  decidable_of_iff _ forall_mem_finset_isNonOverlapping_iff

end NonOverlappingSets

section SliceOverlap

variable {α : Type*}

private lemma eq_of_isStrongNonOverlapping_infix_slice {u v : List α} {c₀' c₁' : ℕ}
    (hstrong : IsStrongNonOverlapping u v) (hc₀' : c₀' < c₁') (hc₁' : c₁' ≤ v.length)
    (heq : u = (v.drop c₀').take (c₁' - c₀')) :
    c₀' = 0 ∧ c₁' = v.length ∧ u = v := by
  have hv : v = v.take c₀' ++ u ++ v.drop c₁' := by
    have hdrop : v.drop c₀' = u ++ v.drop c₁' := by
      have h1 := take_append_drop (c₁' - c₀') (v.drop c₀')
      rw [← heq, drop_drop, show c₀' + (c₁' - c₀') = c₁' by omega] at h1
      exact h1.symm
    rw [append_assoc, ← hdrop, take_append_drop]
  have hnil : ¬ (v.take c₀' ≠ [] ∨ v.drop c₁' ≠ []) :=
    fun hne ↦ (hstrong.2 (v.take c₀') (v.drop c₁') hne).1 hv
  rw [not_or, not_not, not_not] at hnil
  rcases hnil with ⟨hpre, hsuf⟩
  have hc₀'_eq : c₀' = 0 := by
    have hlen_pre := congrArg length hpre
    rw [length_take_of_le (by omega), length_nil] at hlen_pre
    exact hlen_pre
  have hc₁'_eq : c₁' = v.length := by
    have hlen_suf := congrArg length hsuf
    rw [length_drop, length_nil] at hlen_suf
    omega
  rw [hpre, hsuf, nil_append, append_nil] at hv
  exact ⟨hc₀'_eq, hc₁'_eq, hv.symm⟩

private lemma false_of_isCrossBifixFree_prefix_eq_suffix {a b : List α} {c₁ c₀' : ℕ}
    (hcross : IsCrossBifixFree a b)
    (hc₁_pos : 0 < c₁) (hc₁_lt : c₁ < a.length)
    (hc₀'_pos : 0 < c₀') (hc₀'_le : c₀' ≤ b.length)
    (hlen : c₁ = b.length - c₀') (heq : a.take c₁ = b.drop c₀') : False := by
  have hplen : (a.take c₁).length = c₁ := length_take_of_le hc₁_lt.le
  have hpne : a.take c₁ ≠ [] := ne_nil_of_length_pos (by omega)
  exact (hcross (a.take c₁) hpne (by omega) (by omega)).1
    ⟨take_prefix c₁ a, heq ▸ drop_suffix c₀' b⟩

/-- Boundary-aligned slice-overlap rigidity for strong non-overlapping words: if `u` and `v` are
strong non-overlapping and share a nonempty contiguous slice `(u.drop c₀).take (c₁ - c₀) =
(v.drop c₀').take (c₁' - c₀')` with aligned left endpoint (`c₀ = 0 ∨ c₀' = 0`) and aligned right
endpoint (`c₁ = u.length ∨ c₁' = v.length`), then both slices span the entire words and
`u = v`. -/
theorem eq_of_isStrongNonOverlapping_slice_overlap {u v : List α} {c₀ c₁ c₀' c₁' : ℕ}
    (hstrong : IsStrongNonOverlapping u v)
    (hc₀ : c₀ < c₁) (hc₁ : c₁ ≤ u.length)
    (hc₀' : c₀' < c₁') (hc₁' : c₁' ≤ v.length)
    (hlen : c₁ - c₀ = c₁' - c₀')
    (heq : (u.drop c₀).take (c₁ - c₀) = (v.drop c₀').take (c₁' - c₀'))
    (hleft : c₀ = 0 ∨ c₀' = 0)
    (hright : c₁ = u.length ∨ c₁' = v.length) :
    c₀ = 0 ∧ c₁ = u.length ∧ c₀' = 0 ∧ c₁' = v.length ∧ u = v := by
  by_cases hc₀_zero : c₀ = 0
  · subst hc₀_zero
    by_cases hc₁_len : c₁ = u.length
    · subst hc₁_len
      have hu_eq : (u.drop 0).take (u.length - 0) = u := by
        rw [drop_zero, Nat.sub_zero, take_length]
      rw [hu_eq] at heq
      rcases eq_of_isStrongNonOverlapping_infix_slice hstrong hc₀' hc₁' heq with
        ⟨hc₀'_eq, hc₁'_eq, huv⟩
      exact ⟨rfl, rfl, hc₀'_eq, hc₁'_eq, huv⟩
    · have hc₁'_len : c₁' = v.length := hright.resolve_left hc₁_len
      subst hc₁'_len
      by_cases hc₀'_zero : c₀' = 0
      · subst hc₀'_zero
        have hv_eq : (v.drop 0).take (v.length - 0) = v := by
          rw [drop_zero, Nat.sub_zero, take_length]
        rw [hv_eq] at heq
        rcases eq_of_isStrongNonOverlapping_infix_slice hstrong.symm hc₀ hc₁ heq.symm with
          ⟨_, hc₁_eq, _⟩
        exact absurd hc₁_eq hc₁_len
      · have hu_slice : (u.drop 0).take (c₁ - 0) = u.take c₁ := by
          rw [drop_zero, Nat.sub_zero]
        have hv_slice : (v.drop c₀').take (v.length - c₀') = v.drop c₀' :=
          take_of_length_le (by rw [length_drop])
        rw [hu_slice, hv_slice] at heq
        exact False.elim (false_of_isCrossBifixFree_prefix_eq_suffix
          hstrong.isNonOverlapping.isCrossBifixFree hc₀ (by omega)
          (Nat.pos_of_ne_zero hc₀'_zero) hc₀'.le (by omega) heq)
  · have hc₀'_zero : c₀' = 0 := hleft.resolve_left hc₀_zero
    subst hc₀'_zero
    by_cases hc₁'_len : c₁' = v.length
    · subst hc₁'_len
      have hv_eq : (v.drop 0).take (v.length - 0) = v := by
        rw [drop_zero, Nat.sub_zero, take_length]
      rw [hv_eq] at heq
      rcases eq_of_isStrongNonOverlapping_infix_slice hstrong.symm hc₀ hc₁ heq.symm with
        ⟨hc₀_eq, _, _⟩
      exact absurd hc₀_eq hc₀_zero
    · have hc₁_len : c₁ = u.length := hright.resolve_right hc₁'_len
      subst hc₁_len
      have hu_slice : (u.drop c₀).take (u.length - c₀) = u.drop c₀ :=
        take_of_length_le (by rw [length_drop])
      have hv_slice : (v.drop 0).take (c₁' - 0) = v.take c₁' := by
        rw [drop_zero, Nat.sub_zero]
      rw [hu_slice, hv_slice] at heq
      exact False.elim (false_of_isCrossBifixFree_prefix_eq_suffix
        hstrong.isNonOverlapping.isCrossBifixFree.symm hc₀' (by omega)
        (Nat.pos_of_ne_zero hc₀_zero) hc₀.le (by omega) heq.symm)

end SliceOverlap

section NonOverlappingWitnesses

/-- Concrete witness over `Fin 2`: `[1, 1, 1, 1, 0, 0, 0]` and `[1, 0]` are non-overlapping. -/
lemma isNonOverlapping_1111000_10 :
    IsNonOverlapping ([1, 1, 1, 1, 0, 0, 0] : List (Fin 2)) [1, 0] := by
  decide

/-- Concrete witness over `Fin 2`: `[1, 1, 1, 1, 0, 0, 0]` and `[1, 0]` are not strong
non-overlapping (`[1, 1, 1, 1, 0, 0, 0] = [1, 1, 1] ++ [1, 0] ++ [0, 0]`). -/
lemma not_isStrongNonOverlapping_1111000_10 :
    ¬ IsStrongNonOverlapping ([1, 1, 1, 1, 0, 0, 0] : List (Fin 2)) [1, 0] := by
  decide

/-- Concrete witness over `Fin 2`: `[1, 1, 1, 1, 0, 0, 0]` and `[1, 0, 1, 0, 0]` are strong
non-overlapping. -/
lemma isStrongNonOverlapping_1111000_10100 :
    IsStrongNonOverlapping ([1, 1, 1, 1, 0, 0, 0] : List (Fin 2)) [1, 0, 1, 0, 0] := by
  decide

/-- Concrete witness over `Fin 2`: `[1, 1, 0, 0]` and `[1, 1, 1, 0, 0, 1, 0, 0]` are
non-overlapping. -/
lemma isNonOverlapping_1100_11100100 :
    IsNonOverlapping ([1, 1, 0, 0] : List (Fin 2)) [1, 1, 1, 0, 0, 1, 0, 0] := by
  decide

/-- Concrete witness over `Fin 2`: `[1, 1, 0, 0]` and `[1, 1, 1, 0, 0, 1, 0, 0]` are not strong
non-overlapping (`[1, 1, 1, 0, 0, 1, 0, 0] = [1] ++ [1, 1, 0, 0] ++ [1, 0, 0]`). -/
lemma not_isStrongNonOverlapping_1100_11100100 :
    ¬ IsStrongNonOverlapping ([1, 1, 0, 0] : List (Fin 2)) [1, 1, 1, 0, 0, 1, 0, 0] := by
  decide

/-- Concrete set witness over `Fin 2`: `{[1, 1, 1, 1, 0, 0, 0], [1, 0, 1, 0, 0]}` is a strong
non-overlapping word set. -/
lemma isStrongNonOverlappingSet_1111000_10100 :
    IsStrongNonOverlappingSet
      ({[1, 1, 1, 1, 0, 0, 0], [1, 0, 1, 0, 0]} : Set (List (Fin 2))) := by
  have h : IsStrongNonOverlappingSet
      (({[1, 1, 1, 1, 0, 0, 0], [1, 0, 1, 0, 0]} : Finset (List (Fin 2))) :
        Set (List (Fin 2))) := by
    decide
  simpa only [Finset.coe_insert, Finset.coe_singleton] using h

/-- Concrete set witness over `Fin 2`: `{[1, 1, 1, 1, 0, 0, 0], [1, 0]}` is a non-overlapping
word set. -/
lemma isNonOverlappingSet_1111000_10 :
    IsNonOverlappingSet ({[1, 1, 1, 1, 0, 0, 0], [1, 0]} : Set (List (Fin 2))) := by
  have h : IsNonOverlappingSet
      (({[1, 1, 1, 1, 0, 0, 0], [1, 0]} : Finset (List (Fin 2))) : Set (List (Fin 2))) := by
    decide
  simpa only [Finset.coe_insert, Finset.coe_singleton] using h

/-- Concrete negative set witness over `Fin 2`: `{[1, 1, 1, 1, 0, 0, 0], [1, 0]}` is not a
strong non-overlapping word set. -/
lemma not_isStrongNonOverlappingSet_1111000_10 :
    ¬ IsStrongNonOverlappingSet ({[1, 1, 1, 1, 0, 0, 0], [1, 0]} : Set (List (Fin 2))) :=
  fun h ↦ not_isStrongNonOverlapping_1111000_10 (h _ (by simp) _ (by simp))

end NonOverlappingWitnesses

end List
