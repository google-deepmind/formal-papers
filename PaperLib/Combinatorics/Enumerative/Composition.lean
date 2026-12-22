module

public import Mathlib.Combinatorics.Enumerative.Composition

/-!
# Refinement Boolean Algebra, Reversal Symmetry, and Block Enumeration of Compositions

This module develops the refinement lattice structure and block-count enumeration of integer
compositions (`Composition n`):

- **Refinement Boolean algebra (`Composition n`)**: Ordering compositions of $n$ by reverse
  boundary inclusion (`c₁ ≤ c₂ ↔ c₂.boundaries ⊆ c₁.boundaries`) equips `Composition n` with a
  finite Boolean algebra structure (`Composition.instPartialOrder`,
  `Composition.instDistribLattice`, `Composition.instBooleanAlgebra`) with least element
  `Composition.ones n` (`Composition.bot_eq_ones`) and, for $n \ge 1$, greatest element
  `Composition.single n hn` (`Composition.top_eq_single`).
- **Dual internal-boundary isomorphism and reversal automorphism**: Sending a composition to its
  internal boundary set establishes an order isomorphism
  `(Composition n)ᵒᵈ ≃o Finset (Fin (n - 1))` (`Composition.internalBoundariesOrderIso`), and
  block reversal defines an involutive order automorphism (`Composition.reverseOrderIso`,
  `Composition.mem_boundaries_reverse_iff`).
- **$k$-block enumeration**: For $n, k \ge 1$, the number of $k$-block compositions of $n$ equals
  $\binom{n - 1}{k - 1}$ (`Composition.card_filter_length_eq`,
  `Composition.card_filter_length_eq_choose`, `Composition.card_filter_length_succ_eq_choose`).

## Main declarations

- `Composition.instPartialOrder`, `Composition.le_iff_boundaries_subset`,
  `Composition.lt_iff_boundaries_ssubset`: refinement partial order on `Composition n`.
- `Composition.internalBoundariesOrderIso`, `Composition.instDistribLattice`,
  `Composition.instBooleanAlgebra`, `Composition.bot_eq_ones`, `Composition.top_eq_single`,
  `Composition.length_anti`, `Composition.length_strictAnti`: Boolean algebra structure and dual
  internal-boundary order isomorphism.
- `Composition.reverseOrderIso`, `Composition.mem_boundaries_reverse_iff`,
  `Composition.boundaries_reverse`: involutive reversal order automorphism.
- `Composition.card_filter_length_eq`, `Composition.card_filter_length_eq_choose`,
  `Composition.card_filter_length_succ_eq_choose`: exact $k$-block enumeration of `Composition n`.

## References

* Mélodie Lapointe, *Number of orbits of Discrete Interval Exchanges*, arXiv:1810.13000 (2018)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

/-! ### Refinement Boolean Algebra, Reversal Symmetry, and Block Enumeration of Compositions -/

namespace Composition

/-- A composition of `n` is uniquely determined by its boundary finset in `Fin (n + 1)`. -/
theorem _root_.PaperLib.Combinatorics.Enumerative.boundaries_injective (n : ℕ) : Function.Injective
  (Composition.boundaries (n := n)) :=
  fun _ _ h ↦ (compositionEquiv n).injective (CompositionAsSet.ext h)

/-- Two compositions of `n` have the same boundary finset if and only if they are equal. -/
@[simp]
theorem boundaries_inj {n : ℕ} {c₁ c₂ : Composition n} :
    c₁.boundaries = c₂.boundaries ↔ c₁ = c₂ :=
  (PaperLib.Combinatorics.Enumerative.boundaries_injective n).eq_iff

/-- Zero is always a boundary point of a composition `c` of `n`. -/
@[simp]
theorem _root_.PaperLib.Combinatorics.Enumerative.zero_mem_boundaries {n : ℕ} (c : Composition n) :
  (0 : Fin (n + 1)) ∈ c.boundaries :=
  c.toCompositionAsSet.zero_mem

/-- The endpoint `Fin.last n` is always a boundary point of a composition `c` of `n`. -/
@[simp]
theorem _root_.PaperLib.Combinatorics.Enumerative.last_mem_boundaries {n : ℕ}
  (c : Composition n) : Fin.last n ∈ c.boundaries :=
  c.toCompositionAsSet.getLast_mem

/-- The refinement partial order on compositions of `n`: `c₁ ≤ c₂` holds when `c₁` refines `c₂`,
meaning every boundary point of `c₂` is also a boundary point of `c₁`. -/
instance instPartialOrder (n : ℕ) : PartialOrder (Composition n) where
  le c₁ c₂ := c₂.boundaries ⊆ c₁.boundaries
  le_refl _ := Finset.Subset.refl _
  le_trans _ _ _ h₁ h₂ := Finset.Subset.trans h₂ h₁
  le_antisymm _ _ h₁ h₂ := PaperLib.Combinatorics.Enumerative.boundaries_injective n
    (Finset.Subset.antisymm h₂ h₁)

/-- Decidability of the refinement relation on `Composition n`. -/
instance instDecidableLE (n : ℕ) : DecidableLE (Composition n) :=
  fun c₁ c₂ ↦ inferInstanceAs (Decidable (c₂.boundaries ⊆ c₁.boundaries))

/-- A composition `c₁` refines `c₂` if and only if every boundary of `c₂` is a boundary of `c₁`. -/
@[simp, grind =]
theorem le_iff_boundaries_subset {n : ℕ} {c₁ c₂ : Composition n} :
    c₁ ≤ c₂ ↔ c₂.boundaries ⊆ c₁.boundaries :=
  Iff.rfl

/-- Strict refinement on `Composition n` corresponds to strict reverse inclusion of boundary
finsets. -/
theorem lt_iff_boundaries_ssubset {n : ℕ} {c₁ c₂ : Composition n} :
    c₁ < c₂ ↔ c₂.boundaries ⊂ c₁.boundaries :=
  lt_iff_le_not_ge.trans Finset.ssubset_def.symm

private theorem mem_compositionAsSetEquiv_iff {n : ℕ} (c : CompositionAsSet n)
    (i : Fin (n - 1)) :
    i ∈ compositionAsSetEquiv n c ↔ (⟨1 + (i : ℕ), by omega⟩ : Fin (n + 1)) ∈ c.boundaries := by
  simp [compositionAsSetEquiv]

private theorem mem_symm_compositionAsSetEquiv_boundaries_iff {n : ℕ} (s : Finset (Fin (n - 1)))
    (x : Fin (n + 1)) :
    x ∈ ((compositionAsSetEquiv n).symm s).boundaries ↔
      x = 0 ∨ x = Fin.last n ∨ ∃ j ∈ s, (x : ℕ) = (j : ℕ) + 1 := by
  simp [compositionAsSetEquiv]

/-- The internal boundary map defines an order isomorphism from the order dual `(Composition n)ᵒᵈ`
onto the power-set lattice `Finset (Fin (n - 1))`. -/
def internalBoundariesOrderIso (n : ℕ) : (Composition n)ᵒᵈ ≃o Finset (Fin (n - 1)) where
  toEquiv := OrderDual.ofDual.trans ((compositionEquiv n).trans (compositionAsSetEquiv n))
  map_rel_iff' {c₁ c₂} := by
    change compositionAsSetEquiv n (OrderDual.ofDual c₁).toCompositionAsSet ⊆
        compositionAsSetEquiv n (OrderDual.ofDual c₂).toCompositionAsSet ↔
      (OrderDual.ofDual c₁).boundaries ⊆ (OrderDual.ofDual c₂).boundaries
    set x := OrderDual.ofDual c₁
    set y := OrderDual.ofDual c₂
    constructor
    · intro h b hb
      have hb' : b ∈ ((compositionAsSetEquiv n).symm
          (compositionAsSetEquiv n x.toCompositionAsSet)).boundaries := by
        simpa using hb
      rw [mem_symm_compositionAsSetEquiv_boundaries_iff] at hb'
      have hy' : b ∈ ((compositionAsSetEquiv n).symm
          (compositionAsSetEquiv n y.toCompositionAsSet)).boundaries := by
        rw [mem_symm_compositionAsSetEquiv_boundaries_iff]
        rcases hb' with rfl | rfl | ⟨j, hj, hbj⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨j, h hj, hbj⟩)
      simpa using hy'
    · intro h i hi
      rw [mem_compositionAsSetEquiv_iff] at hi ⊢
      exact h hi

/-- Forward evaluation of `Composition.internalBoundariesOrderIso`. -/
@[simp]
theorem internalBoundariesOrderIso_apply (n : ℕ) (x : (Composition n)ᵒᵈ) :
    internalBoundariesOrderIso n x =
      compositionAsSetEquiv n (OrderDual.ofDual x).toCompositionAsSet :=
  rfl

/-- Inverse evaluation of `Composition.internalBoundariesOrderIso`. -/
@[simp]
theorem internalBoundariesOrderIso_symm_apply (n : ℕ) (s : Finset (Fin (n - 1))) :
    (internalBoundariesOrderIso n).symm s =
      OrderDual.toDual ((compositionAsSetEquiv n).symm s).toComposition :=
  rfl

/-- Join (coarsest common coarsening) of two compositions of `n`, formed by intersecting their
boundary sets. -/
instance instMax (n : ℕ) : Max (Composition n) where
  max c₁ c₂ := CompositionAsSet.toComposition
    { boundaries := c₁.boundaries ∩ c₂.boundaries
      zero_mem := Finset.mem_inter.mpr ⟨(PaperLib.Combinatorics.Enumerative.zero_mem_boundaries c₁),
        (PaperLib.Combinatorics.Enumerative.zero_mem_boundaries c₂)⟩
      getLast_mem
        := Finset.mem_inter.mpr ⟨(PaperLib.Combinatorics.Enumerative.last_mem_boundaries c₁),
        (PaperLib.Combinatorics.Enumerative.last_mem_boundaries c₂)⟩ }

/-- Meet (coarsest common refinement) of two compositions of `n`, formed by taking the union of
their boundary sets. -/
instance instMin (n : ℕ) : Min (Composition n) where
  min c₁ c₂ := CompositionAsSet.toComposition
    { boundaries := c₁.boundaries ∪ c₂.boundaries
      zero_mem
        := Finset.mem_union_left _ (PaperLib.Combinatorics.Enumerative.zero_mem_boundaries c₁)
      getLast_mem
        := Finset.mem_union_left _ (PaperLib.Combinatorics.Enumerative.last_mem_boundaries c₁) }

/-- Greatest (coarsest) element of `Composition n`, whose only boundaries are `0` and `n`. -/
instance instTop (n : ℕ) : Top (Composition n) where
  top := CompositionAsSet.toComposition
    { boundaries := {0, Fin.last n}
      zero_mem := by simp
      getLast_mem := by simp }

/-- Least (finest) element of `Composition n`, given by the all-ones composition `ones n`. -/
instance instBot (n : ℕ) : Bot (Composition n) where
  bot := Composition.ones n

/-- Boolean complement in the refinement lattice of `Composition n`, toggling all internal
boundaries in `{1, ..., n - 1}`. -/
instance instCompl (n : ℕ) : Compl (Composition n) where
  compl c := CompositionAsSet.toComposition
    { boundaries := c.boundariesᶜ ∪ {0, Fin.last n}
      zero_mem := by simp
      getLast_mem := by simp }

/-- The boundary finset of the join `c₁ ⊔ c₂` is the intersection of the boundary finsets of `c₁`
and `c₂`. -/
@[simp]
theorem boundaries_sup {n : ℕ} (c₁ c₂ : Composition n) :
    (c₁ ⊔ c₂).boundaries = c₁.boundaries ∩ c₂.boundaries :=
  CompositionAsSet.toComposition_boundaries _

/-- The boundary finset of the meet `c₁ ⊓ c₂` is the union of the boundary finsets of `c₁` and
`c₂`. -/
@[simp]
theorem boundaries_inf {n : ℕ} (c₁ c₂ : Composition n) :
    (c₁ ⊓ c₂).boundaries = c₁.boundaries ∪ c₂.boundaries :=
  CompositionAsSet.toComposition_boundaries _

/-- The boundary finset of the top element `⊤ : Composition n` consists solely of `0` and
`Fin.last n`. -/
@[simp]
theorem boundaries_top (n : ℕ) : (⊤ : Composition n).boundaries = {0, Fin.last n} :=
  CompositionAsSet.toComposition_boundaries _

/-- The least element of `Composition n` in the refinement order is `Composition.ones n`. -/
@[simp]
theorem bot_eq_ones (n : ℕ) : (⊥ : Composition n) = Composition.ones n :=
  rfl

/-- Every point of `Fin (n + 1)` is a boundary point of the all-ones composition
`Composition.ones n`. -/
@[simp]
theorem _root_.PaperLib.Combinatorics.Enumerative.boundaries_ones (n : ℕ) :
  (Composition.ones n).boundaries = Finset.univ := by
  ext ⟨k, hk⟩
  simp only [boundaries, Finset.mem_map, Finset.mem_univ, true_and, iff_true]
  refine ⟨⟨k, by simpa using hk⟩, ?_⟩
  ext
  simp [boundary, Nat.min_eq_left (Nat.le_of_lt_succ hk)]

/-- The boundary finset of the Boolean complement `cᶜ` is `c.boundariesᶜ ∪ {0, Fin.last n}`. -/
@[simp]
theorem boundaries_compl {n : ℕ} (c : Composition n) :
    (cᶜ).boundaries = c.boundariesᶜ ∪ {0, Fin.last n} :=
  CompositionAsSet.toComposition_boundaries _

/-- Distributive lattice structure on `Composition n` under refinement. -/
instance instDistribLattice (n : ℕ) : DistribLattice (Composition n) :=
  Function.Injective.distribLattice
    (fun c : Composition n ↦ OrderDual.toDual c.boundaries)
    (fun _ _ h ↦ PaperLib.Combinatorics.Enumerative.boundaries_injective n
      (OrderDual.ofDual_inj.mp h))
    (fun {_ _} ↦ Iff.rfl)
    (fun {_ _} ↦ lt_iff_boundaries_ssubset.symm)
    (fun a b ↦ OrderDual.toDual_inj.mpr (boundaries_sup a b))
    (fun a b ↦ OrderDual.toDual_inj.mpr (boundaries_inf a b))

/-- Finite Boolean algebra structure on `Composition n` under refinement, providing both
`BoundedOrder (Composition n)` and `DistribLattice (Composition n)`. -/
instance instBooleanAlgebra (n : ℕ) : BooleanAlgebra (Composition n) where
  inf_compl_le_bot c := by
    rw [le_iff_boundaries_subset, bot_eq_ones, PaperLib.Combinatorics.Enumerative.boundaries_ones,
      boundaries_inf, boundaries_compl]
    intro x _
    by_cases hx : x ∈ c.boundaries
    · exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_compl.mpr hx))
  top_le_sup_compl c := by
    rw [le_iff_boundaries_subset, boundaries_sup, boundaries_compl, boundaries_top]
    intro x hx
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_compl, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    rcases hx.2 with hnot | rfl | rfl
    · exact absurd hx.1 hnot
    · left; rfl
    · right; rfl
  le_top c := by
    rw [le_iff_boundaries_subset, boundaries_top]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (PaperLib.Combinatorics.Enumerative.zero_mem_boundaries c)
    · exact (PaperLib.Combinatorics.Enumerative.last_mem_boundaries c)
  bot_le _ := by
    rw [le_iff_boundaries_subset, bot_eq_ones, PaperLib.Combinatorics.Enumerative.boundaries_ones]
    exact Finset.subset_univ _

/-- For positive `n`, the boundary finset of the single-block composition `Composition.single n hn`
is `{0, Fin.last n}`. -/
@[simp]
theorem _root_.PaperLib.Combinatorics.Enumerative.boundaries_single {n : ℕ} (hn : 0 < n) :
    (Composition.single n hn).boundaries = {0, Fin.last n} := by
  ext x
  simp only [boundaries, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨i, hi⟩, rfl⟩
    have hi2 : i < 2 := by simpa using hi
    rcases i with _ | _ | i
    · left; exact (single n hn).boundary_zero
    · right; exact (single n hn).boundary_last
    · omega
  · rintro (rfl | rfl)
    · exact ⟨0, (single n hn).boundary_zero⟩
    · exact ⟨Fin.last _, (single n hn).boundary_last⟩

/-- For positive `n`, the greatest element of `Composition n` in the refinement order is the
single-block composition `Composition.single n hn`. -/
theorem top_eq_single {n : ℕ} (hn : 0 < n) : (⊤ : Composition n) = Composition.single n hn :=
  PaperLib.Combinatorics.Enumerative.boundaries_injective n
    (by rw [boundaries_top, PaperLib.Combinatorics.Enumerative.boundaries_single hn])

/-- Finer compositions have at least as many blocks: `Composition.length` is antitone with respect
to refinement. -/
theorem length_anti {n : ℕ} : Antitone (Composition.length (n := n)) := by
  intro c₁ c₂ h
  have hcard := Finset.card_le_card h
  rw [c₁.card_boundaries_eq_succ_length, c₂.card_boundaries_eq_succ_length] at hcard
  omega

/-- Strictly finer compositions have strictly more blocks: `Composition.length` is strictly
antitone with respect to refinement. -/
theorem length_strictAnti {n : ℕ} : StrictAnti (Composition.length (n := n)) := by
  intro c₁ c₂ h
  have hcard := Finset.card_lt_card (lt_iff_boundaries_ssubset.mp h)
  rw [c₁.card_boundaries_eq_succ_length, c₂.card_boundaries_eq_succ_length] at hcard
  omega

/-- Reversing the blocks of a composition preserves its length. -/
theorem _root_.PaperLib.Combinatorics.Enumerative.length_reverse {n : ℕ}
  (c : Composition n) : c.reverse.length = c.length := by
  dsimp [length]
  rw [c.reverse_blocks, List.length_reverse]

/-- Prefix sums of a reversed composition reflect complementary suffix sums: the `i`-th prefix sum
of `c.reverse` equals `n - c.sizeUpTo (c.length - i)`. -/
theorem sizeUpTo_reverse {n : ℕ} (c : Composition n) (i : ℕ) :
    c.reverse.sizeUpTo i = n - c.sizeUpTo (c.length - i) := by
  have htake : c.blocks.reverse.take i = (c.blocks.drop (c.blocks.length - i)).reverse := by
    rw [List.take_reverse]
  have hsum : (c.blocks.take (c.length - i)).sum + (c.blocks.drop (c.length - i)).sum = n := by
    rw [List.sum_take_add_sum_drop, c.blocks_sum]
  dsimp [sizeUpTo]
  rw [c.reverse_blocks, htake, List.sum_reverse, c.blocks_length]
  omega

/-- A point `b` is a boundary of `c.reverse` if and only if its reflection `b.rev` (`n - b`) is a
boundary of `c`. -/
@[simp, grind =]
theorem mem_boundaries_reverse_iff {n : ℕ} {c : Composition n} {b : Fin (n + 1)} :
    b ∈ c.reverse.boundaries ↔ b.rev ∈ c.boundaries := by
  have hlen : c.reverse.length = c.length := (PaperLib.Combinatorics.Enumerative.length_reverse c)
  simp only [boundaries, Finset.mem_map, Finset.mem_univ, true_and, Fin.ext_iff, boundary,
    Fin.val_rev]
  constructor
  · rintro ⟨⟨i, hi⟩, hbi⟩
    dsimp at hbi
    have hi' : i ≤ c.length := by omega
    refine ⟨⟨c.length - i, by omega⟩, ?_⟩
    dsimp
    have hrev := c.sizeUpTo_reverse i
    have hle : c.sizeUpTo (c.length - i) ≤ n := c.sizeUpTo_le _
    omega
  · rintro ⟨⟨j, hj⟩, hbj⟩
    dsimp at hbj
    have hj' : j ≤ c.length := by omega
    refine ⟨⟨c.length - j, by omega⟩, ?_⟩
    dsimp
    have hrev := c.sizeUpTo_reverse (c.length - j)
    have hsub : c.length - (c.length - j) = j := by omega
    rw [hsub] at hrev
    have hb_le : (b : ℕ) ≤ n := Nat.le_of_lt_succ b.isLt
    omega

/-- The boundary set of `c.reverse` is the image of `c.boundaries` under `Fin.rev` (`b ↦ n - b`). -/
theorem boundaries_reverse {n : ℕ} (c : Composition n) :
    c.reverse.boundaries = c.boundaries.map ⟨Fin.rev, Fin.rev_injective⟩ := by
  ext b
  simp only [mem_boundaries_reverse_iff, Finset.mem_map, Function.Embedding.coeFn_mk]
  exact ⟨fun h ↦ ⟨b.rev, h, b.rev_rev⟩, fun ⟨a, ha, hab⟩ ↦ by simpa [← hab] using ha⟩

/-- Block reversal preserves and reflects the refinement order on `Composition n`. -/
theorem reverse_le_reverse_iff {n : ℕ} {c₁ c₂ : Composition n} :
    c₁.reverse ≤ c₂.reverse ↔ c₁ ≤ c₂ := by
  simp only [le_iff_boundaries_subset, Finset.subset_iff, mem_boundaries_reverse_iff]
  exact ⟨fun h x hx ↦ by simpa using @h x.rev (by simpa using hx), fun h b hb ↦ h hb⟩

/-- Reversing the order of blocks defines an order automorphism of `Composition n`. -/
def reverseOrderIso (n : ℕ) : Composition n ≃o Composition n where
  toFun := reverse
  invFun := reverse
  left_inv := reverse_reverse
  right_inv := reverse_reverse
  map_rel_iff' := reverse_le_reverse_iff

/-- Forward evaluation of `Composition.reverseOrderIso`. -/
@[simp]
theorem reverseOrderIso_apply (n : ℕ) (c : Composition n) :
    reverseOrderIso n c = c.reverse :=
  rfl

/-- Inverse evaluation of `Composition.reverseOrderIso`. -/
@[simp]
theorem reverseOrderIso_symm_apply (n : ℕ) (c : Composition n) :
    (reverseOrderIso n).symm c = c.reverse :=
  rfl

/-- `Composition.reverseOrderIso` is self-inverse as an order isomorphism. -/
theorem reverseOrderIso_symm (n : ℕ) :
    (reverseOrderIso n).symm = reverseOrderIso n :=
  rfl

/-- `Composition.reverseOrderIso` is an involution on `Composition n`. -/
theorem reverseOrderIso_involutive (n : ℕ) :
    Function.Involutive (reverseOrderIso n) :=
  reverse_reverse

/-- Composing `Composition.reverseOrderIso` with itself yields the identity order isomorphism. -/
theorem reverseOrderIso_trans_self (n : ℕ) :
    (reverseOrderIso n).trans (reverseOrderIso n) = OrderIso.refl (Composition n) := by
  ext1
  funext c
  exact c.reverse_reverse

/-- For `n ≥ 1`, the length of any composition `c : Composition n` exceeds the cardinality of its
internal boundary finset by `1`. -/
theorem card_internalBoundaries_add_one {n : ℕ} (hn : 1 ≤ n) (c : Composition n) :
    #(compositionAsSetEquiv n c.toCompositionAsSet) + 1 = c.length := by
  let emb : Fin (n - 1) ↪ Fin (n + 1) :=
    ⟨fun j ↦ ⟨(j : ℕ) + 1, by omega⟩, fun a b h ↦ by
      apply Fin.ext
      have h' : (a : ℕ) + 1 = (b : ℕ) + 1 := Fin.mk.inj h
      omega⟩
  have hbd : c.boundaries =
      insert 0 (insert (Fin.last n)
        ((compositionAsSetEquiv n c.toCompositionAsSet).map emb)) := by
    have heq := (compositionAsSetEquiv n).left_inv c.toCompositionAsSet
    have h1 : c.boundaries = ((compositionAsSetEquiv n).symm
        (compositionAsSetEquiv n c.toCompositionAsSet)).boundaries :=
      congrArg CompositionAsSet.boundaries heq.symm
    rw [h1]
    ext x
    rw [mem_symm_compositionAsSetEquiv_boundaries_iff]
    simp only [Finset.mem_insert, Finset.mem_map, emb, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    constructor
    · rintro (h | h | ⟨j, hj, hxj⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, hj, hxj.symm⟩)
    · rintro (h | h | ⟨j, hj, hxj⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j, hj, hxj.symm⟩)
  have h0 : (0 : Fin (n + 1)) ∉
      insert (Fin.last n) ((compositionAsSetEquiv n c.toCompositionAsSet).map emb) := by
    simp only [Finset.mem_insert, Finset.mem_map, emb, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    rintro (h | ⟨j, _, hj⟩)
    · omega
    · change (j : ℕ) + 1 = 0 at hj
      omega
  have hlast : Fin.last n ∉
      (compositionAsSetEquiv n c.toCompositionAsSet).map emb := by
    simp only [Finset.mem_map, emb, Fin.ext_iff, Fin.val_last]
    rintro ⟨j, _, hj⟩
    have hjlt := j.isLt
    change (j : ℕ) + 1 = n at hj
    omega
  have hcard := congrArg Finset.card hbd
  rw [c.card_boundaries_eq_succ_length, Finset.card_insert_of_notMem h0,
    Finset.card_insert_of_notMem hlast, Finset.card_map] at hcard
  omega

/-- Exact count of compositions of `n` into `k` blocks for all `n, k : ℕ`: `1` when `n = k = 0`,
`0` when exactly one of `n, k` is `0`, and `(n - 1).choose (k - 1)` when `n ≥ 1` and `k ≥ 1`. -/
theorem card_filter_length_eq (n k : ℕ) :
    #{c : Composition n | c.length = k} =
      if n = 0 then (if k = 0 then 1 else 0)
      else if k = 0 then 0
      else (n - 1).choose (k - 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [↓reduceIte]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have huniv : ({c : Composition 0 | c.length = 0} : Finset (Composition 0)) = Finset.univ := by
        ext c
        simp
      rw [huniv, Finset.card_univ, composition_card]
      rfl
    · simp only [hk.ne', ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _
      rw [c.length_eq_zero.mpr rfl]
      exact hk.ne
  · simp only [hn.ne', ↓reduceIte]
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp only [↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro c _
      exact (c.length_pos_of_pos hn).ne'
    · simp only [hk.ne', ↓reduceIte]
      let e : Composition n ≃ Finset (Fin (n - 1)) :=
        (compositionEquiv n).trans (compositionAsSetEquiv n)
      calc
        #{c : Composition n | c.length = k}
            = #{s : Finset (Fin (n - 1)) | #s = k - 1} := by
          refine Finset.card_bij (fun c _ ↦ e c) ?_ ?_ ?_
          · intro c hc
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
            have hlen := card_internalBoundaries_add_one hn c
            change #(compositionAsSetEquiv n c.toCompositionAsSet) = k - 1
            omega
          · intro c₁ _ c₂ _ h
            exact e.injective h
          · intro s hs
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
            refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hlen := card_internalBoundaries_add_one hn (e.symm s)
            have he : compositionAsSetEquiv n (e.symm s).toCompositionAsSet = s :=
              e.apply_symm_apply s
            rw [he] at hlen
            omega
        _ = #((Finset.univ : Finset (Fin (n - 1))).powersetCard (k - 1)) := by
          congr 1
          ext s
          simp [Finset.mem_powersetCard]
        _ = (n - 1).choose (k - 1) := by
          rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ n` and `1 ≤ k`, the number of compositions of `n` of length `k` equals
`(n - 1).choose (k - 1)`. -/
theorem card_filter_length_eq_choose {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    #{c : Composition n | c.length = k} = (n - 1).choose (k - 1) := by
  have hn0 : n ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  simp [card_filter_length_eq, hn0, hk0]

/-- The number of compositions of `n + 1` into `k + 1` blocks equals `n.choose k`. -/
theorem card_filter_length_succ_eq_choose (n k : ℕ) :
    #{c : Composition (n + 1) | c.length = k + 1} = n.choose k := by
  simpa using card_filter_length_eq_choose (Nat.succ_pos n) (Nat.succ_pos k)

/-- For `n ≥ 2`, `Composition n` is nontrivial (`ones n ≠ single n _`). -/
theorem nontrivial_of_two_le {n : ℕ} (hn : 2 ≤ n) : Nontrivial (Composition n) :=
  ⟨⟨ones n, single n (by omega), fun h ↦ by
    have hlen := congrArg Composition.length h
    simp only [ones_length, single_length] at hlen
    omega⟩⟩

/-- Non-vacuity witness: on `Composition 3`, the refinement order admits both a strict chain and
incomparable compositions (`[1, 2]` and `[2, 1]`). -/
theorem exists_lt_and_incomparable_three :
    Nontrivial (Composition 3) ∧
      (∃ c₁ c₂ : Composition 3, c₁ < c₂) ∧
      (∃ c₁ c₂ : Composition 3, ¬ c₁ ≤ c₂ ∧ ¬ c₂ ≤ c₁) := by
  refine ⟨nontrivial_of_two_le (by omega), ⟨ones 3, single 3 (by omega), ?_⟩, ?_⟩
  · refine lt_of_le_of_ne (bot_eq_ones 3 ▸ bot_le) fun h ↦ ?_
    have hlen := congrArg Composition.length h
    simp at hlen
  · let c₁ : Composition 3 := append (single 1 (by omega)) (single 2 (by omega))
    let c₂ : Composition 3 := c₁.reverse
    refine ⟨c₁, c₂, ?_, ?_⟩
    · intro hle
      have h1 : (1 : Fin 4) ∈ c₁.boundaries := by
        refine Finset.mem_map.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, ?_⟩
        decide
      have h2 : (2 : Fin 4) ∈ c₂.boundaries := by
        rw [mem_boundaries_reverse_iff]
        exact h1
      have h21 : (2 : Fin 4) ∈ c₁.boundaries := hle h2
      revert h21
      decide
    · intro hle
      have h1 : (1 : Fin 4) ∈ c₁.boundaries := by
        refine Finset.mem_map.mpr ⟨⟨1, by decide⟩, Finset.mem_univ _, ?_⟩
        decide
      have h12 : (1 : Fin 4) ∈ c₂.boundaries := hle h1
      rw [mem_boundaries_reverse_iff] at h12
      revert h12
      decide

end Composition

