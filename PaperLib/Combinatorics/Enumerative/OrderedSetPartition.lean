module

public import PaperLib.Combinatorics.Analytic.GeneratingSeries
public import PaperLib.Combinatorics.Enumerative.BooleanChainSum
public import PaperLib.Combinatorics.Enumerative.WeakComposition
public import Mathlib.Data.Finset.Sort

/-!
# Ordered Set Partitions and Exponential Generating Reciprocals

This module develops ordered set partitions `OrderedSetPartition s` of a finite set `s`, inductive
block-manipulation primitives (`snoc`, `dropLast`, `mergeLast`, `splitLast`), transport along
bijections and order isomorphisms, multinomial shape enumeration, and the exponential generating
function reciprocal identity over commutative `ℚ`-algebras.

## Main declarations

- `Combinatorics.OrderedSetPartition`, `Combinatorics.orderedSetPartitionEquivSubtype`,
  `Combinatorics.allOrderedPartitionLists`, `Combinatorics.mem_allOrderedPartitionLists_iff`:
  ordered set partitions of `s : Finset α` with computable `DecidableEq` and `Fintype` instances.
- `Combinatorics.OrderedSetPartition.blockSizes`,
  `Combinatorics.OrderedSetPartition.sum_blockSizes`,
  `Combinatorics.OrderedSetPartition.blockSizes_mem_posCompositions`,
  `Combinatorics.OrderedSetPartition.blocks_subset`,
  `Combinatorics.OrderedSetPartition.length_blocks_le_card`,
  `Combinatorics.OrderedSetPartition.nodup_blocks`,
  `Combinatorics.OrderedSetPartition.empty`,
  `Combinatorics.OrderedSetPartition.singleton`: core block-size and boundary APIs.
- `Combinatorics.OrderedSetPartition.snoc`, `Combinatorics.OrderedSetPartition.dropLast`,
  `Combinatorics.OrderedSetPartition.mergeLast`, `Combinatorics.OrderedSetPartition.splitLast`:
  tail block insertion, deletion, merging, and max-element splitting operations.
- `Combinatorics.OrderedSetPartition.transport`,
  `Combinatorics.OrderedSetPartition.sortedUnderlying`: transport along `e : s ≃ t` and
  order-preserving properties along `e : s ≃o t`.
- `Combinatorics.OrderedSetPartition.card_filter_blockSizes_eq`,
  `Combinatorics.OrderedSetPartition.card_filter_blockSizes_eq_zero_of_notMem`,
  `Combinatorics.coeff_invOfUnit_egf_eq_sum`,
  `Combinatorics.exists_orderedSetPartition_witness_fin3`: multinomial shape counting, EGF
  reciprocal formula, and concrete enumeration witness on `Finset.Icc 1 3`.

## References

* David Galvin, John Engbers, Clifford Smyth, *Reciprocals of thinned exponential series*,
  arXiv:2303.14057 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Finset

namespace Combinatorics

/-! ### Ordered set partitions and computable finiteness -/

/-- An ordered set partition of `s : Finset α`: an ordered list `blocks` of nonempty, pairwise
disjoint finite subsets whose union equals `s`. -/
@[ext]
structure OrderedSetPartition {α : Type*} [DecidableEq α] (s : Finset α) where
  /-- The ordered sequence of constituent blocks of the partition. -/
  blocks : List (Finset α)
  /-- Every block in `blocks` is nonempty. -/
  nonempty_mem : ∀ B ∈ blocks, B.Nonempty
  /-- Distinct positions in `blocks` hold disjoint subsets. -/
  pairwise_disjoint : blocks.Pairwise Disjoint
  /-- The union of all blocks in `blocks` equals `s`. -/
  foldr_union_eq : blocks.foldr (· ∪ ·) ∅ = s

section BasicAPI

variable {α : Type*} [DecidableEq α]

/-- Canonical equivalence between `OrderedSetPartition s` and the subtype of lists satisfying
`BooleanChain.IsOrderedPartition s`. -/
def orderedSetPartitionEquivSubtype (s : Finset α) :
    OrderedSetPartition s ≃ {L : List (Finset α) // BooleanChain.IsOrderedPartition s L} where
  toFun P := ⟨P.blocks, BooleanChain.isOrderedPartition_iff.mpr
    ⟨P.nonempty_mem, P.pairwise_disjoint, P.foldr_union_eq⟩⟩
  invFun L :=
    have h := BooleanChain.isOrderedPartition_iff.mp L.property
    ⟨L.val, h.1, h.2.1, h.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem orderedSetPartitionEquivSubtype_apply (s : Finset α) (P : OrderedSetPartition s) :
    (orderedSetPartitionEquivSubtype s P).val = P.blocks :=
  rfl

@[simp, grind =]
theorem orderedSetPartitionEquivSubtype_symm_blocks (s : Finset α)
    (L : {L : List (Finset α) // BooleanChain.IsOrderedPartition s L}) :
    ((orderedSetPartitionEquivSubtype s).symm L).blocks = L.val :=
  rfl

/-- Decidable equality on `OrderedSetPartition s` inherited from `blocks`. -/
instance OrderedSetPartition.instDecidableEq (s : Finset α) :
    DecidableEq (OrderedSetPartition s) :=
  fun P Q ↦ decidable_of_iff (P.blocks = Q.blocks) OrderedSetPartition.ext_iff.symm

private lemma mem_foldr_union_iff {L : List (Finset α)} {x : α} :
    x ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ B ∈ L, x ∈ B := by
  induction L with
  | nil => simp
  | cons B rest ih => simp [ih]

private lemma subset_foldr_union_of_mem {L : List (Finset α)} {B : Finset α} (hB : B ∈ L) :
    B ⊆ L.foldr (· ∪ ·) ∅ :=
  fun _ hx ↦ mem_foldr_union_iff.mpr ⟨B, hB, hx⟩

private lemma card_foldr_union_of_pairwise_disjoint {L : List (Finset α)}
    (hpw : L.Pairwise Disjoint) :
    (L.foldr (· ∪ ·) (∅ : Finset α)).card = (L.map Finset.card).sum := by
  induction L with
  | nil => simp
  | cons B rest ih =>
    rcases List.pairwise_cons.mp hpw with ⟨hdisj, hpw'⟩
    have hd : Disjoint B (rest.foldr (· ∪ ·) (∅ : Finset α)) := by
      rw [Finset.disjoint_left]
      intro x hxB hxr
      rcases mem_foldr_union_iff.mp hxr with ⟨C, hC, hxC⟩
      exact Finset.disjoint_left.mp (hdisj C hC) hxB hxC
    rw [List.foldr_cons, Finset.card_union_of_disjoint hd, List.map_cons, List.sum_cons, ih hpw']

/-- Head (`cons`) characterization of `BooleanChain.IsOrderedPartition`. -/
theorem isOrderedPartition_cons_iff {s B : Finset α} {rest : List (Finset α)} :
    BooleanChain.IsOrderedPartition s (B :: rest) ↔
      B.Nonempty ∧ B ⊆ s ∧ BooleanChain.IsOrderedPartition (s \ B) rest := by
  rw [BooleanChain.isOrderedPartition_iff, BooleanChain.isOrderedPartition_iff]
  constructor
  · rintro ⟨hne, hpw, hfold⟩
    rcases List.pairwise_cons.mp hpw with ⟨hd, hpw'⟩
    have hBne : B.Nonempty := hne B List.mem_cons_self
    have hBsub : B ⊆ s := hfold ▸ subset_foldr_union_of_mem List.mem_cons_self
    refine ⟨hBne, hBsub, fun C hC ↦ hne C (List.mem_cons_of_mem B hC), hpw', ?_⟩
    rw [List.foldr_cons] at hfold
    ext x
    have hx_iff : x ∈ s ↔ x ∈ B ∨ x ∈ rest.foldr (· ∪ ·) ∅ := by
      rw [← hfold, Finset.mem_union]
    rw [Finset.mem_sdiff, hx_iff]
    refine ⟨fun hx ↦ ⟨Or.inr hx, fun hxB ↦ ?_⟩, fun ⟨h, hxB⟩ ↦ h.resolve_left hxB⟩
    rcases mem_foldr_union_iff.mp hx with ⟨C, hC, hxC⟩
    exact Finset.disjoint_left.mp (hd C hC) hxB hxC
  · rintro ⟨hBne, hBsub, hne', hpw', hfold'⟩
    refine ⟨?_, List.pairwise_cons.mpr ⟨?_, hpw'⟩, ?_⟩
    · intro C hC
      rcases List.mem_cons.mp hC with rfl | hC'
      · exact hBne
      · exact hne' C hC'
    · intro C hC
      have hCsdiff : C ⊆ s \ B := hfold' ▸ subset_foldr_union_of_mem hC
      exact Finset.disjoint_left.mpr fun x hxB hxC ↦ (Finset.mem_sdiff.mp (hCsdiff hxC)).2 hxB
    · simp only [List.foldr_cons, hfold', Finset.union_sdiff_of_subset hBsub]

/-- Auxiliary recursion enumerating ordered set partition lists of `s` of length at most `fuel`. -/
def allOrderedPartitionListsAux : ℕ → Finset α → Finset (List (Finset α))
  | 0, s => if s = ∅ then {[]} else ∅
  | k + 1, s =>
    (if s = ∅ then {[]} else ∅) ∪
      (s.powerset.filter Finset.Nonempty).biUnion fun B ↦
        (allOrderedPartitionListsAux k (s \ B)).image (List.cons B)

private lemma mem_allOrderedPartitionListsAux_iff (k : ℕ) (s : Finset α) (L : List (Finset α)) :
    L ∈ allOrderedPartitionListsAux k s ↔
      L.length ≤ k ∧ BooleanChain.IsOrderedPartition s L := by
  induction k generalizing s L with
  | zero =>
    simp only [allOrderedPartitionListsAux, Nat.le_zero, List.length_eq_zero_iff]
    split_ifs with hs
    · subst hs
      simp only [Finset.mem_singleton, BooleanChain.isOrderedPartition_iff]
      exact ⟨fun h ↦ ⟨h, by simp [h]⟩, fun h ↦ h.1⟩
    · simp only [Finset.notMem_empty, false_iff, not_and]
      rintro rfl h
      exact hs (BooleanChain.isOrderedPartition_iff.mp h).2.2.symm
  | succ k ih =>
    simp only [allOrderedPartitionListsAux, Finset.mem_union, Finset.mem_biUnion,
      Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
    rcases L with _ | ⟨B, rest⟩
    · simp only [List.length_nil, Nat.zero_le, true_and, reduceCtorEq, and_false, exists_false,
        or_false]
      split_ifs with hs
      · subst hs; simp [BooleanChain.isOrderedPartition_iff]
      · simp only [Finset.notMem_empty, false_iff]
        intro h
        exact hs (BooleanChain.isOrderedPartition_iff.mp h).2.2.symm
    · have hnotnil : (B :: rest) ∉ (if s = ∅ then ({[]} : Finset (List (Finset α))) else ∅) := by
        split_ifs <;> simp
      simp only [List.length_cons, add_le_add_iff_right, isOrderedPartition_cons_iff]
      constructor
      · rintro (h0 | ⟨B', ⟨hB'sub, hB'ne⟩, rest', hrest', hcons⟩)
        · exact (hnotnil h0).elim
        · rcases List.cons.inj hcons with ⟨rfl, rfl⟩
          rcases (ih (s \ B') rest').mp hrest' with ⟨hlen, hpart⟩
          exact ⟨hlen, hB'ne, hB'sub, hpart⟩
      · rintro ⟨hlen, hBne, hBsub, hpart⟩
        exact Or.inr ⟨B, ⟨hBsub, hBne⟩, rest, (ih (s \ B) rest).mpr ⟨hlen, hpart⟩, rfl⟩

/-- The finite set of all lists `L : List (Finset α)` forming an ordered set partition of `s`. -/
def allOrderedPartitionLists (s : Finset α) : Finset (List (Finset α)) :=
  allOrderedPartitionListsAux s.card s

/-- Definitional unfolding of `Combinatorics.allOrderedPartitionLists`. -/
theorem allOrderedPartitionLists_def (s : Finset α) :
    allOrderedPartitionLists s = allOrderedPartitionListsAux s.card s :=
  rfl

/-- Membership characterization for `allOrderedPartitionLists s`. -/
@[simp, grind =]
theorem mem_allOrderedPartitionLists_iff {s : Finset α} {L : List (Finset α)} :
    L ∈ allOrderedPartitionLists s ↔ BooleanChain.IsOrderedPartition s L := by
  rw [allOrderedPartitionLists_def, mem_allOrderedPartitionListsAux_iff, and_iff_right_iff_imp]
  intro h
  rcases BooleanChain.isOrderedPartition_iff.mp h with ⟨hne, hpw, hfold⟩
  have hsum : (L.map Finset.card).sum = s.card := by
    rw [← card_foldr_union_of_pairwise_disjoint hpw, hfold]
  have hpos : ∀ k ∈ L.map Finset.card, 1 ≤ k := by
    intro k hk
    rcases List.mem_map.mp hk with ⟨B, hB, rfl⟩
    exact Finset.card_pos.mpr (hne B hB)
  simpa [hsum] using length_le_sum_of_forall_pos hpos

/-- Computable `Fintype` instance on `OrderedSetPartition s` via `allOrderedPartitionLists s`. -/
instance OrderedSetPartition.instFintype (s : Finset α) : Fintype (OrderedSetPartition s) :=
  Fintype.ofEquiv {L : List (Finset α) // L ∈ allOrderedPartitionLists s}
    ((Equiv.subtypeEquivRight fun _ ↦ mem_allOrderedPartitionLists_iff).trans
      (orderedSetPartitionEquivSubtype s).symm)

end BasicAPI

namespace OrderedSetPartition

section CoreProperties

variable {α : Type*} [DecidableEq α] {s : Finset α}

/-- Every block of `P : OrderedSetPartition s` is a subset of `s`. -/
theorem blocks_subset (P : OrderedSetPartition s) {B : Finset α} (hB : B ∈ P.blocks) : B ⊆ s :=
  P.foldr_union_eq ▸ Combinatorics.subset_foldr_union_of_mem hB

/-- Membership in `s` is equivalent to belonging to at least one block of `P`. -/
theorem mem_iff_exists_mem_blocks (P : OrderedSetPartition s) {x : α} :
    x ∈ s ↔ ∃ B ∈ P.blocks, x ∈ B := by
  conv_lhs => rw [← P.foldr_union_eq]
  exact Combinatorics.mem_foldr_union_iff

/-- Every block of `P : OrderedSetPartition s` has positive cardinality. -/
theorem card_pos_of_mem_blocks (P : OrderedSetPartition s) {B : Finset α} (hB : B ∈ P.blocks) :
    0 < B.card :=
  Finset.card_pos.mpr (P.nonempty_mem B hB)

/-- No block of `P : OrderedSetPartition s` is empty. -/
@[simp]
theorem empty_notMem_blocks (P : OrderedSetPartition s) : ∅ ∉ P.blocks :=
  fun h ↦ Finset.not_nonempty_empty (P.nonempty_mem ∅ h)

/-- The blocks of `P : OrderedSetPartition s` contain no duplicates. -/
theorem nodup_blocks (P : OrderedSetPartition s) : P.blocks.Nodup :=
  List.Pairwise.imp_of_mem
    (fun {B₁ B₂} hB₁ _ hd hEq ↦ by
      subst hEq
      obtain ⟨x, hx⟩ := P.nonempty_mem B₁ hB₁
      exact Finset.disjoint_left.mp hd hx hx)
    P.pairwise_disjoint

/-- The ordered list of block cardinalities `[|B₁|, ..., |B_ℓ|]` of `P : OrderedSetPartition s`. -/
def blockSizes (P : OrderedSetPartition s) : List ℕ :=
  P.blocks.map Finset.card

/-- Definitional unfolding of `OrderedSetPartition.blockSizes`. -/
theorem blockSizes_def (P : OrderedSetPartition s) : P.blockSizes = P.blocks.map Finset.card :=
  rfl

@[simp, grind =]
theorem length_blockSizes (P : OrderedSetPartition s) : P.blockSizes.length = P.blocks.length :=
  List.length_map _

/-- The sum of the block sizes of `P : OrderedSetPartition s` equals `s.card`. -/
@[simp, grind =]
theorem sum_blockSizes (P : OrderedSetPartition s) : P.blockSizes.sum = s.card := by
  rw [blockSizes_def, ← Combinatorics.card_foldr_union_of_pairwise_disjoint P.pairwise_disjoint,
    P.foldr_union_eq]

/-- Every entry of `P.blockSizes` is at least `1`. -/
theorem one_le_of_mem_blockSizes (P : OrderedSetPartition s) {k : ℕ} (hk : k ∈ P.blockSizes) :
    1 ≤ k := by
  rcases List.mem_map.mp hk with ⟨B, hB, rfl⟩
  exact P.card_pos_of_mem_blocks hB

/-- The block-size list `P.blockSizes` is a positive composition of `s.card`. -/
theorem blockSizes_mem_posCompositions (P : OrderedSetPartition s) :
    P.blockSizes ∈ posCompositions s.card :=
  mem_posCompositions_iff.mpr ⟨fun _ hk ↦ P.one_le_of_mem_blockSizes hk, P.sum_blockSizes⟩

/-- An ordered set partition of `s` has at most `s.card` blocks. -/
theorem length_blocks_le_card (P : OrderedSetPartition s) : P.blocks.length ≤ s.card := by
  rw [← P.length_blockSizes]
  exact length_le_of_mem_posCompositions P.blockSizes_mem_posCompositions

/-- `P.blocks = []` holds if and only if `s = ∅`. -/
@[simp, grind =]
theorem blocks_eq_nil_iff (P : OrderedSetPartition s) : P.blocks = [] ↔ s = ∅ := by
  constructor
  · intro h
    simpa [h] using P.foldr_union_eq.symm
  · rintro rfl
    have hlen := P.length_blocks_le_card
    simpa using hlen

/-- The empty ordered set partition of `∅ : Finset α`. -/
def empty : OrderedSetPartition (∅ : Finset α) where
  blocks := []
  nonempty_mem := by simp
  pairwise_disjoint := .nil
  foldr_union_eq := rfl

@[simp, grind =]
theorem blocks_empty : (empty : OrderedSetPartition (∅ : Finset α)).blocks = [] :=
  rfl

@[simp, grind =]
theorem blockSizes_empty : (empty : OrderedSetPartition (∅ : Finset α)).blockSizes = [] :=
  rfl

/-- There is a unique ordered set partition of `∅ : Finset α`, namely `empty`. -/
instance instUniqueEmpty : Unique (OrderedSetPartition (∅ : Finset α)) where
  default := empty
  uniq P := OrderedSetPartition.ext (P.blocks_eq_nil_iff.mpr rfl)

/-- The single-block ordered set partition `[{a}]` of `{a} : Finset α`. -/
def singleton (a : α) : OrderedSetPartition ({a} : Finset α) where
  blocks := [{a}]
  nonempty_mem := by simp
  pairwise_disjoint := List.pairwise_singleton _ _
  foldr_union_eq := by simp

@[simp, grind =]
theorem blocks_singleton (a : α) : (singleton a).blocks = [{a}] :=
  rfl

@[simp, grind =]
theorem blockSizes_singleton (a : α) : (singleton a).blockSizes = [1] :=
  rfl

/-- There is a unique ordered set partition of `{a} : Finset α`, namely `singleton a`. -/
instance instUniqueSingleton (a : α) : Unique (OrderedSetPartition ({a} : Finset α)) where
  default := singleton a
  uniq P := by
    ext : 1
    have hlen : P.blocks.length ≤ 1 := by simpa using P.length_blocks_le_card
    rcases hblocks : P.blocks with _ | ⟨B, rest⟩
    · have hemp := P.blocks_eq_nil_iff.mp hblocks
      exact absurd hemp (Finset.singleton_nonempty a).ne_empty
    · rw [hblocks, List.length_cons] at hlen
      have hrest : rest = [] := List.length_eq_zero_iff.mp (by omega)
      subst hrest
      have hfold := P.foldr_union_eq
      rw [hblocks] at hfold
      simpa using hfold

end CoreProperties

/-! ### Tail operations: `cast`, `snoc`, `dropLast`, `mergeLast`, and `splitLast` -/

section InductiveOperations

variable {α : Type*} [DecidableEq α]

/-- Cast an ordered set partition along an equality `s = t` of ambient finite sets. -/
def cast {s t : Finset α} (h : s = t) (P : OrderedSetPartition s) : OrderedSetPartition t where
  blocks := P.blocks
  nonempty_mem := P.nonempty_mem
  pairwise_disjoint := P.pairwise_disjoint
  foldr_union_eq := P.foldr_union_eq.trans h

/-- Definitional unfolding of `(P.cast h).blocks`. -/
@[simp, grind =]
theorem blocks_cast {s t : Finset α} (h : s = t) (P : OrderedSetPartition s) :
    (P.cast h).blocks = P.blocks :=
  rfl

@[simp, grind =]
theorem blockSizes_cast {s t : Finset α} (h : s = t) (P : OrderedSetPartition s) :
    (P.cast h).blockSizes = P.blockSizes :=
  rfl

@[simp, grind =]
theorem cast_rfl {s : Finset α} (P : OrderedSetPartition s) : P.cast rfl = P :=
  rfl

@[simp, grind =]
theorem cast_trans {s t u : Finset α} (h₁ : s = t) (h₂ : t = u) (P : OrderedSetPartition s) :
    (P.cast h₁).cast h₂ = P.cast (h₁.trans h₂) :=
  rfl

private lemma foldr_union_append {L₁ L₂ : List (Finset α)} :
    (L₁ ++ L₂).foldr (· ∪ ·) (∅ : Finset α) =
      L₁.foldr (· ∪ ·) (∅ : Finset α) ∪ L₂.foldr (· ∪ ·) (∅ : Finset α) := by
  induction L₁ with
  | nil => simp
  | cons B rest ih => simp [ih, Finset.union_assoc]

/-- Append a nonempty block `B` disjoint from `s` to the right end of `P : OrderedSetPartition s`,
producing an ordered set partition of `s ∪ B`. -/
def snoc {s B : Finset α} (P : OrderedSetPartition s) (hB : B.Nonempty) (hdisj : Disjoint s B) :
    OrderedSetPartition (s ∪ B) where
  blocks := P.blocks ++ [B]
  nonempty_mem C hC := by
    rcases List.mem_append.mp hC with hC | hC
    · exact P.nonempty_mem C hC
    · rwa [List.mem_singleton.mp hC]
  pairwise_disjoint := by
    rw [List.pairwise_append]
    refine ⟨P.pairwise_disjoint, List.pairwise_singleton _ _, fun C hC D hD ↦ ?_⟩
    rw [List.mem_singleton.mp hD]
    exact Disjoint.mono_left (P.blocks_subset hC) hdisj
  foldr_union_eq := by
    rw [foldr_union_append, P.foldr_union_eq]
    simp

/-- Definitional unfolding of `(P.snoc hB hdisj).blocks`. -/
@[simp, grind =]
theorem blocks_snoc {s B : Finset α} (P : OrderedSetPartition s) (hB : B.Nonempty)
    (hdisj : Disjoint s B) :
    (P.snoc hB hdisj).blocks = P.blocks ++ [B] :=
  rfl

/-- Appending a block via `snoc` increases `blocks.length` by `1`. -/
@[grind =]
theorem length_blocks_snoc {s B : Finset α} (P : OrderedSetPartition s) (hB : B.Nonempty)
    (hdisj : Disjoint s B) :
    (P.snoc hB hdisj).blocks.length = P.blocks.length + 1 := by simp

@[simp, grind =]
theorem blockSizes_snoc {s B : Finset α} (P : OrderedSetPartition s) (hB : B.Nonempty)
    (hdisj : Disjoint s B) :
    (P.snoc hB hdisj).blockSizes = P.blockSizes ++ [B.card] := by simp [blockSizes_def]

/-- The block list of `P.snoc hB hdisj` is nonempty. -/
theorem blocks_snoc_ne_nil {s B : Finset α} (P : OrderedSetPartition s) (hB : B.Nonempty)
    (hdisj : Disjoint s B) : (P.snoc hB hdisj).blocks ≠ [] := by simp

/-- The last block of `P.snoc hB hdisj` is `B`. -/
@[grind =]
theorem getLast_blocks_snoc {s B : Finset α} (P : OrderedSetPartition s) (hB : B.Nonempty)
    (hdisj : Disjoint s B) (hne : (P.snoc hB hdisj).blocks ≠ [] := P.blocks_snoc_ne_nil hB hdisj) :
    (P.snoc hB hdisj).blocks.getLast hne = B := by simp

/-- Delete the final block `P.blocks.getLast hne` from `P : OrderedSetPartition s`, producing an
ordered set partition of `s \ P.blocks.getLast hne`. -/
def dropLast {s : Finset α} (P : OrderedSetPartition s) (hne : P.blocks ≠ []) :
    OrderedSetPartition (s \ P.blocks.getLast hne) where
  blocks := P.blocks.dropLast
  nonempty_mem B hB := P.nonempty_mem B (List.dropLast_subset _ hB)
  pairwise_disjoint := by
    have hsplit : P.blocks.dropLast ++ [P.blocks.getLast hne] = P.blocks :=
      List.dropLast_append_getLast hne
    have hpw := P.pairwise_disjoint
    rw [← hsplit, List.pairwise_append] at hpw
    exact hpw.1
  foldr_union_eq := by
    have hsplit : P.blocks.dropLast ++ [P.blocks.getLast hne] = P.blocks :=
      List.dropLast_append_getLast hne
    have hpw := P.pairwise_disjoint
    rw [← hsplit, List.pairwise_append] at hpw
    have hd : Disjoint (P.blocks.dropLast.foldr (· ∪ ·) (∅ : Finset α)) (P.blocks.getLast hne) := by
      rw [Finset.disjoint_left]
      intro x hxl hxr
      rcases Combinatorics.mem_foldr_union_iff.mp hxl with ⟨C, hC, hxC⟩
      exact Finset.disjoint_left.mp (hpw.2.2 C hC _ (List.mem_singleton_self _)) hxC hxr
    have hfold := P.foldr_union_eq
    rw [← hsplit, foldr_union_append] at hfold
    simp only [List.foldr_cons, List.foldr_nil, Finset.union_empty] at hfold
    have hsdiff := congrArg (· \ P.blocks.getLast hne) hfold
    rwa [Finset.union_sdiff_cancel_right hd] at hsdiff

/-- Definitional unfolding of `(P.dropLast hne).blocks`. -/
@[simp, grind =]
theorem blocks_dropLast {s : Finset α} (P : OrderedSetPartition s) (hne : P.blocks ≠ []) :
    (P.dropLast hne).blocks = P.blocks.dropLast := rfl

/-- Deleting the final block via `dropLast` decreases `blocks.length` by `1`. -/
@[grind =]
theorem length_blocks_dropLast {s : Finset α} (P : OrderedSetPartition s) (hne : P.blocks ≠ []) :
    (P.dropLast hne).blocks.length = P.blocks.length - 1 := by simp

@[simp, grind =]
theorem blockSizes_dropLast {s : Finset α} (P : OrderedSetPartition s) (hne : P.blocks ≠ []) :
    (P.dropLast hne).blockSizes = P.blockSizes.dropLast := by
  simp [blockSizes_def, List.map_dropLast]

/-- Re-appending `P.blocks.getLast hne` to `P.dropLast hne` recovers `P` up to `s \ L ∪ L = s`. -/
@[simp]
theorem snoc_dropLast {s : Finset α} (P : OrderedSetPartition s) (hne : P.blocks ≠ []) :
    ((P.dropLast hne).snoc (P.nonempty_mem _ (List.getLast_mem hne)) Finset.sdiff_disjoint).cast
        (Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))) = P := by
  ext1; simp [List.dropLast_append_getLast hne]

/-- Dropping the last block of `P.snoc hB hdisj` recovers `P` up to `(s ∪ B) \ B = s`. -/
@[simp]
theorem dropLast_snoc {s B : Finset α} (P : OrderedSetPartition s) (hB : B.Nonempty)
    (hdisj : Disjoint s B)
    (hne : (P.snoc hB hdisj).blocks ≠ [] := P.blocks_snoc_ne_nil hB hdisj) :
    ((P.snoc hB hdisj).dropLast hne).cast
        (by rw [getLast_blocks_snoc, Finset.union_sdiff_cancel_right hdisj]) = P := by
  ext1; rw [blocks_cast, blocks_dropLast, blocks_snoc, List.dropLast_concat]

/-- An ordered set partition `P` with `2 ≤ P.blocks.length` has nonempty `P.blocks`. -/
theorem blocks_ne_nil_of_two_le {s : Finset α} {P : OrderedSetPartition s}
    (h₂ : 2 ≤ P.blocks.length) : P.blocks ≠ [] := by
  intro h; rw [h, List.length_nil] at h₂; omega

/-- An ordered set partition `P` with `2 ≤ P.blocks.length` has nonempty `P.blocks.dropLast`. -/
theorem dropLast_blocks_ne_nil_of_two_le {s : Finset α} {P : OrderedSetPartition s}
    (h₂ : 2 ≤ P.blocks.length) : P.blocks.dropLast ≠ [] := by
  intro h; have := congrArg List.length h; simp at this; omega

/-- Merge the last two blocks of `P : OrderedSetPartition s` (when `2 ≤ P.blocks.length`) into a
single trailing block `B_{ℓ-1} ∪ B_ℓ`, preserving the ground set `s`. -/
def mergeLast {s : Finset α} (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length) :
    OrderedSetPartition s :=
  let hne : P.blocks ≠ [] := P.blocks_ne_nil_of_two_le h₂
  let Q := P.dropLast hne
  let hQne : Q.blocks ≠ [] := P.dropLast_blocks_ne_nil_of_two_le h₂
  let R := Q.dropLast hQne
  let L₁ := P.blocks.getLast hne
  let L₂ := Q.blocks.getLast hQne
  have hdisj : Disjoint ((s \ L₁) \ L₂) (L₂ ∪ L₁) :=
    Finset.disjoint_union_right.mpr ⟨Finset.sdiff_disjoint,
      Disjoint.mono_left Finset.sdiff_subset Finset.sdiff_disjoint⟩
  have hunion : ((s \ L₁) \ L₂) ∪ (L₂ ∪ L₁) = s := by
    rw [← Finset.union_assoc,
      Finset.sdiff_union_of_subset (Q.blocks_subset (List.getLast_mem hQne)),
      Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))]
  (R.snoc ((Q.nonempty_mem L₂ (List.getLast_mem hQne)).mono Finset.subset_union_left)
    hdisj).cast hunion

/-- Explicit block list of `P.mergeLast h₂`. -/
theorem blocks_mergeLast {s : Finset α} (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length) :
    (P.mergeLast h₂).blocks =
      P.blocks.dropLast.dropLast ++
        [P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂) ∪
          P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂)] :=
  rfl

@[simp, grind =]
theorem length_blocks_mergeLast {s : Finset α} (P : OrderedSetPartition s)
    (h₂ : 2 ≤ P.blocks.length) :
    (P.mergeLast h₂).blocks.length = P.blocks.length - 1 := by
  rw [P.blocks_mergeLast h₂, List.length_append, List.length_dropLast, List.length_dropLast,
    List.length_singleton]
  omega

/-- The block list of `P.mergeLast h₂` is nonempty. -/
theorem blocks_mergeLast_ne_nil {s : Finset α} (P : OrderedSetPartition s)
    (h₂ : 2 ≤ P.blocks.length) : (P.mergeLast h₂).blocks ≠ [] := by
  intro h; have hlen := P.length_blocks_mergeLast h₂; rw [h, List.length_nil] at hlen; omega

@[simp]
theorem getLast_blocks_mergeLast {s : Finset α} (P : OrderedSetPartition s)
    (h₂ : 2 ≤ P.blocks.length)
    (hne_m : (P.mergeLast h₂).blocks ≠ [] := P.blocks_mergeLast_ne_nil h₂) :
    (P.mergeLast h₂).blocks.getLast hne_m =
      P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂) ∪
        P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂) := by
  simp [P.blocks_mergeLast h₂]

end InductiveOperations

section SplitLastLinearOrder

variable {α : Type*} [LinearOrder α]

/-- Over a linear order, split the final block `L = P.blocks.getLast hne` (assuming `2 ≤ L.card`)
into `L.erase m` followed by `{m}`, where `m = L.max' _`, preserving `s`. -/
def splitLast {s : Finset α} (P : OrderedSetPartition s)
    (hne : P.blocks ≠ []) (hcard : 2 ≤ (P.blocks.getLast hne).card) :
    OrderedSetPartition s :=
  let L := P.blocks.getLast hne
  let m := L.max' (P.nonempty_mem L (List.getLast_mem hne))
  have hmL : m ∈ L := Finset.max'_mem L _
  have hLerase_ne : (L.erase m).Nonempty := Finset.card_pos.mp (by
    rw [Finset.card_erase_of_mem hmL]
    have hLcard : 2 ≤ L.card := hcard
    omega)
  let Q := P.dropLast hne
  have hdisj₁ : Disjoint (s \ L) (L.erase m) :=
    Disjoint.mono_right (Finset.erase_subset m L) Finset.sdiff_disjoint
  let Q₁ := Q.snoc hLerase_ne hdisj₁
  have hdisj₂ : Disjoint ((s \ L) ∪ L.erase m) {m} := by
    rw [Finset.disjoint_singleton_right, Finset.mem_union, not_or]
    exact ⟨fun h ↦ (Finset.mem_sdiff.mp h).2 hmL, Finset.notMem_erase m L⟩
  have hunion : ((s \ L) ∪ L.erase m) ∪ {m} = s := by
    rw [Finset.union_assoc, Finset.erase_eq, Finset.sdiff_union_of_subset
      (Finset.singleton_subset_iff.mpr hmL),
      Finset.sdiff_union_of_subset (P.blocks_subset (List.getLast_mem hne))]
  (Q₁.snoc (Finset.singleton_nonempty m) hdisj₂).cast hunion

/-- Explicit block list of `P.splitLast hne hcard`. -/
theorem blocks_splitLast {s : Finset α} (P : OrderedSetPartition s)
    (hne : P.blocks ≠ []) (hcard : 2 ≤ (P.blocks.getLast hne).card) :
    (P.splitLast hne hcard).blocks =
      P.blocks.dropLast ++
        [(P.blocks.getLast hne).erase
          ((P.blocks.getLast hne).max' (P.nonempty_mem _ (List.getLast_mem hne))),
         {(P.blocks.getLast hne).max' (P.nonempty_mem _ (List.getLast_mem hne))}] := by
  change (P.blocks.dropLast ++ [_]) ++ [_] = _
  rw [List.append_assoc]; rfl

@[simp, grind =]
theorem length_blocks_splitLast {s : Finset α}
    (P : OrderedSetPartition s) (hne : P.blocks ≠ []) (hcard : 2 ≤ (P.blocks.getLast hne).card) :
    (P.splitLast hne hcard).blocks.length = P.blocks.length + 1 := by
  have hpos : 1 ≤ P.blocks.length := List.length_pos_iff.mpr hne
  rw [P.blocks_splitLast hne hcard, List.length_append, List.length_dropLast]
  simp only [List.length_cons, List.length_nil]
  omega

/-- Splitting the final block produces an ordered set partition with at least `2` blocks. -/
theorem two_le_length_blocks_splitLast {s : Finset α}
    (P : OrderedSetPartition s) (hne : P.blocks ≠ []) (hcard : 2 ≤ (P.blocks.getLast hne).card) :
    2 ≤ (P.splitLast hne hcard).blocks.length := by
  have hpos : 1 ≤ P.blocks.length := List.length_pos_iff.mpr hne
  rw [P.length_blocks_splitLast hne hcard]
  omega

/-- Merging the last two blocks after `splitLast` recovers `P`. -/
@[simp]
theorem mergeLast_splitLast {s : Finset α}
    (P : OrderedSetPartition s) (hne : P.blocks ≠ []) (hcard : 2 ≤ (P.blocks.getLast hne).card)
    (h₂ : 2 ≤ (P.splitLast hne hcard).blocks.length := P.two_le_length_blocks_splitLast hne hcard) :
    (P.splitLast hne hcard).mergeLast h₂ = P := by
  ext1
  rw [blocks_mergeLast]
  have hsp := P.blocks_splitLast hne hcard
  set L := P.blocks.getLast hne
  set m := L.max' (P.nonempty_mem L (List.getLast_mem hne))
  have hmL : m ∈ L := Finset.max'_mem L _
  have hunion : L.erase m ∪ {m} = L := by
    rw [Finset.erase_eq, Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hmL)]
  have h1 : (P.splitLast hne hcard).blocks.dropLast = P.blocks.dropLast ++ [L.erase m] := by
    rw [hsp, show P.blocks.dropLast ++ [L.erase m, {m}] =
      (P.blocks.dropLast ++ [L.erase m]) ++ [{m}] by simp, List.dropLast_concat]
  have h2 : (P.splitLast hne hcard).blocks.dropLast.dropLast = P.blocks.dropLast := by
    rw [h1, List.dropLast_concat]
  have h3 : (P.splitLast hne hcard).blocks.dropLast.getLast
      ((P.splitLast hne hcard).dropLast_blocks_ne_nil_of_two_le h₂) = L.erase m := by
    simp [h1]
  have h4 : (P.splitLast hne hcard).blocks.getLast
      ((P.splitLast hne hcard).blocks_ne_nil_of_two_le h₂) = {m} := by
    simp [hsp]
  rw [h2, h3, h4, hunion, List.dropLast_append_getLast hne]

/-- Splitting the merged block of `P.mergeLast h₂` recovers `P` whenever the trailing block of `P`
is a singleton `{m}` strictly greater than every element of the penultimate block. -/
theorem splitLast_mergeLast {s : Finset α}
    (P : OrderedSetPartition s) (h₂ : 2 ≤ P.blocks.length)
    {m : α} (hlast : P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂) = {m})
    (hgt : (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).max'
      (P.nonempty_mem _ (List.dropLast_subset _
        (List.getLast_mem (P.dropLast_blocks_ne_nil_of_two_le h₂)))) < m) :
    let hne_m : (P.mergeLast h₂).blocks ≠ [] := P.blocks_mergeLast_ne_nil h₂
    have hcard_m : 2 ≤ ((P.mergeLast h₂).blocks.getLast hne_m).card := by
      rw [P.getLast_blocks_mergeLast h₂ hne_m, hlast]
      have hdisj : Disjoint (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂))
          {m} := by
        rw [Finset.disjoint_singleton_right]
        intro hm_in
        exact (Finset.le_max' _ m hm_in).not_gt hgt
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton]
      have hpos := P.card_pos_of_mem_blocks
        (List.dropLast_subset _ (List.getLast_mem (P.dropLast_blocks_ne_nil_of_two_le h₂)))
      omega
    (P.mergeLast h₂).splitLast hne_m hcard_m = P := by
  intro hne_m hcard_m
  ext1
  rw [blocks_splitLast]
  have hm_merge := P.blocks_mergeLast h₂
  set hne := P.blocks_ne_nil_of_two_le h₂
  set hne' := P.dropLast_blocks_ne_nil_of_two_le h₂
  set A := P.blocks.dropLast.getLast hne'
  have hm_notMem : m ∉ A := fun hm_in ↦ (Finset.le_max' A m hm_in).not_gt hgt
  have hdl : (P.mergeLast h₂).blocks.dropLast = P.blocks.dropLast.dropLast := by
    rw [hm_merge, List.dropLast_concat]
  have hgl : (P.mergeLast h₂).blocks.getLast hne_m = A ∪ {m} := by
    rw [P.getLast_blocks_mergeLast h₂ hne_m, hlast]
  have hmax : ((P.mergeLast h₂).blocks.getLast hne_m).max'
      ((P.mergeLast h₂).nonempty_mem _ (List.getLast_mem hne_m)) = m := by
    apply le_antisymm
    · rw [Finset.max'_le_iff]
      intro x hx
      rw [hgl, Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with hxA | rfl
      · exact ((Finset.le_max' A x hxA).trans_lt hgt).le
      · exact le_rfl
    · apply Finset.le_max'
      rw [hgl]
      exact Finset.mem_union_right A (Finset.mem_singleton_self m)
  have herase : (A ∪ {m}).erase m = A := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_singleton]
    exact ⟨fun ⟨hne_xm, hx⟩ ↦ hx.resolve_right hne_xm, fun hxA ↦ ⟨fun h ↦ hm_notMem (h ▸ hxA),
      Or.inl hxA⟩⟩
  rw [hdl, hmax, hgl, herase, ← hlast]
  have h1 : P.blocks.dropLast.dropLast ++ [A, P.blocks.getLast hne] =
      (P.blocks.dropLast.dropLast ++ [A]) ++ [P.blocks.getLast hne] := by simp
  rw [h1, List.dropLast_append_getLast hne', List.dropLast_append_getLast hne]

end SplitLastLinearOrder

/-! ### Functorial transport along bijections and order isomorphisms -/

section MapBlock

variable {α β γ : Type*} [DecidableEq α]

/-- Transport a subset `B ⊆ s` along a bijection `e : s ≃ t` to a subset of `t`. -/
def mapBlock {s : Finset α} {t : Finset β} (e : s ≃ t) (B : Finset α) : Finset β :=
  (s.attach.filter fun x ↦ x.val ∈ B).map
    ⟨fun x ↦ (e x).val, fun _ _ h ↦ e.injective (Subtype.ext h)⟩

/-- Definitional unfolding of `OrderedSetPartition.mapBlock`. -/
theorem mapBlock_def {s : Finset α} {t : Finset β} (e : s ≃ t) (B : Finset α) :
    mapBlock e B = (s.attach.filter fun x ↦ x.val ∈ B).map
      ⟨fun x ↦ (e x).val, fun _ _ h ↦ e.injective (Subtype.ext h)⟩ :=
  rfl

@[simp, grind =]
theorem mem_mapBlock_iff {s : Finset α} {t : Finset β} (e : s ≃ t) {B : Finset α} {y : β} :
    y ∈ mapBlock e B ↔ ∃ (hy : y ∈ t), (e.symm ⟨y, hy⟩).val ∈ B := by
  rw [mapBlock_def, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, hEq⟩
    change (e x).val = y at hEq
    subst hEq
    exact ⟨(e x).property, by simpa using (Finset.mem_filter.mp hx).2⟩
  · rintro ⟨hy, hmem⟩
    refine ⟨e.symm ⟨y, hy⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hmem⟩, ?_⟩
    change (e (e.symm ⟨y, hy⟩)).val = y
    simp

/-- Every transported block `mapBlock e B` is a subset of `t`. -/
theorem mapBlock_subset {s : Finset α} {t : Finset β} (e : s ≃ t) (B : Finset α) :
    mapBlock e B ⊆ t := fun _ hy ↦ (mem_mapBlock_iff e |>.mp hy).1

/-- Transporting along `e : s ≃ t` maps `x.1` into `mapBlock e B` iff `x.1 ∈ B`. -/
@[grind =]
theorem coe_apply_mem_mapBlock {s : Finset α} {t : Finset β} (e : s ≃ t) {B : Finset α} (x : s) :
    (e x).val ∈ mapBlock e B ↔ x.val ∈ B := by
  rw [mem_mapBlock_iff]
  exact ⟨fun ⟨_, h⟩ ↦ by simpa using h, fun hxB ↦ ⟨(e x).property, by simpa using hxB⟩⟩

/-- Transport preserves cardinality on subsets `B ⊆ s`. -/
theorem card_mapBlock_of_subset {s : Finset α} {t : Finset β} (e : s ≃ t) {B : Finset α}
    (hB : B ⊆ s) : (mapBlock e B).card = B.card := by
  rw [mapBlock_def, Finset.card_map]
  refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ (Finset.mem_filter.mp hx).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun b hb ↦ ⟨⟨b, hB hb⟩, ?_, rfl⟩)
  exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hb⟩

/-- Transport preserves nonemptiness on subsets `B ⊆ s`. -/
theorem nonempty_mapBlock_of_subset {s : Finset α} {t : Finset β} (e : s ≃ t) {B : Finset α}
    (hB : B ⊆ s) (hne : B.Nonempty) : (mapBlock e B).Nonempty := by
  rw [← Finset.card_pos, card_mapBlock_of_subset e hB]; exact Finset.card_pos.mpr hne

/-- Transport along `e : s ≃ t` preserves disjointness of blocks. -/
theorem disjoint_mapBlock {s : Finset α} {t : Finset β} (e : s ≃ t) {B₁ B₂ : Finset α}
    (hd : Disjoint B₁ B₂) : Disjoint (mapBlock e B₁) (mapBlock e B₂) := by
  rw [Finset.disjoint_left]; intro y hy₁ hy₂
  rcases (mem_mapBlock_iff e).mp hy₁ with ⟨_, h₁⟩
  rcases (mem_mapBlock_iff e).mp hy₂ with ⟨_, h₂⟩
  exact Finset.disjoint_left.mp hd h₁ h₂

@[simp]
theorem mapBlock_refl {s : Finset α} {B : Finset α} (hB : B ⊆ s) :
    mapBlock (Equiv.refl s) B = B := by
  ext x; rw [mem_mapBlock_iff]; exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hB hx, hx⟩⟩

@[simp]
theorem mapBlock_trans [DecidableEq β] {s : Finset α} {t : Finset β} {u : Finset γ}
    (e₁ : s ≃ t) (e₂ : t ≃ u) (B : Finset α) :
    mapBlock (e₁.trans e₂) B = mapBlock e₂ (mapBlock e₁ B) := by
  ext z; simp only [mem_mapBlock_iff, Equiv.symm_trans_apply, Subtype.coe_eta]
  exact ⟨fun ⟨hz, h⟩ ↦ ⟨hz, (e₂.symm ⟨z, hz⟩).property, h⟩, fun ⟨hz, _, h⟩ ↦ ⟨hz, h⟩⟩

@[simp]
theorem mapBlock_symm_mapBlock [DecidableEq β] {s : Finset α} {t : Finset β} (e : s ≃ t)
    {B : Finset α} (hB : B ⊆ s) : mapBlock e.symm (mapBlock e B) = B := by
  rw [← mapBlock_trans, Equiv.self_trans_symm, mapBlock_refl hB]

end MapBlock

section Transport

variable {α β γ : Type*} [DecidableEq α] [DecidableEq β]

/-- Forward map on `OrderedSetPartition` induced by a bijection `e : s ≃ t`. -/
def transportFun {s : Finset α} {t : Finset β} (e : s ≃ t) (P : OrderedSetPartition s) :
    OrderedSetPartition t where
  blocks := P.blocks.map (mapBlock e)
  nonempty_mem C hC := by
    rcases List.mem_map.mp hC with ⟨B, hB, rfl⟩
    exact nonempty_mapBlock_of_subset e (P.blocks_subset hB) (P.nonempty_mem B hB)
  pairwise_disjoint := by
    rw [List.pairwise_map]; exact P.pairwise_disjoint.imp fun hd ↦ disjoint_mapBlock e hd
  foldr_union_eq := by
    ext y; rw [Combinatorics.mem_foldr_union_iff]; simp only [List.mem_map]; constructor
    · rintro ⟨_, ⟨B, _, rfl⟩, hy⟩; exact (mem_mapBlock_iff e |>.mp hy).1
    · intro hy; obtain ⟨B, hB, hxB⟩ := (P.mem_iff_exists_mem_blocks).mp (e.symm ⟨y, hy⟩).property
      exact ⟨mapBlock e B, ⟨B, hB, rfl⟩, (mem_mapBlock_iff e).mpr ⟨hy, hxB⟩⟩

/-- Canonical equivalence `OrderedSetPartition s ≃ OrderedSetPartition t` induced by any bijection
`e : s ≃ t`. -/
def transport {s : Finset α} {t : Finset β} (e : s ≃ t) :
    OrderedSetPartition s ≃ OrderedSetPartition t where
  toFun := transportFun e
  invFun := transportFun e.symm
  left_inv P := by
    ext1; simp only [transportFun, List.map_map]
    calc List.map (mapBlock e.symm ∘ mapBlock e) P.blocks = List.map id P.blocks :=
          List.map_congr_left fun B hB ↦ mapBlock_symm_mapBlock e (P.blocks_subset hB)
      _ = P.blocks := List.map_id P.blocks
  right_inv Q := by
    ext1; simp only [transportFun, List.map_map]
    calc List.map (mapBlock e ∘ mapBlock e.symm) Q.blocks = List.map id Q.blocks :=
          List.map_congr_left fun C hC ↦ mapBlock_symm_mapBlock e.symm (Q.blocks_subset hC)
      _ = Q.blocks := List.map_id Q.blocks

/-- Definitional unfolding of `(transport e P).blocks`. -/
@[simp, grind =]
theorem blocks_transport {s : Finset α} {t : Finset β} (e : s ≃ t) (P : OrderedSetPartition s) :
    (transport e P).blocks = P.blocks.map (mapBlock e) := rfl

@[simp, grind =]
theorem transport_symm {s : Finset α} {t : Finset β} (e : s ≃ t) :
    (transport e).symm = transport e.symm := rfl

@[simp, grind =]
theorem transport_refl {s : Finset α} (P : OrderedSetPartition s) :
    transport (Equiv.refl s) P = P := by
  ext1
  calc List.map (mapBlock (Equiv.refl s)) P.blocks = List.map id P.blocks :=
        List.map_congr_left fun B hB ↦ mapBlock_refl (P.blocks_subset hB)
    _ = P.blocks := List.map_id P.blocks

@[simp, grind =]
theorem transport_trans [DecidableEq γ] {s : Finset α} {t : Finset β} {u : Finset γ}
    (e₁ : s ≃ t) (e₂ : t ≃ u) (P : OrderedSetPartition s) :
    transport (e₁.trans e₂) P = transport e₂ (transport e₁ P) := by
  ext1; simp [List.map_map, Function.comp_def]

/-- Bijective transport preserves the number of blocks `P.blocks.length`. -/
@[grind =]
theorem blocks_length_transport {s : Finset α} {t : Finset β} (e : s ≃ t)
    (P : OrderedSetPartition s) : (transport e P).blocks.length = P.blocks.length := by simp

@[simp, grind =]
theorem blockSizes_transport {s : Finset α} {t : Finset β} (e : s ≃ t)
    (P : OrderedSetPartition s) : (transport e P).blockSizes = P.blockSizes := by
  rw [blockSizes_def, blockSizes_def, blocks_transport, List.map_map]
  exact List.map_congr_left fun B hB ↦ card_mapBlock_of_subset e (P.blocks_subset hB)

end Transport

section OrderPreservation

/-- The underlying word of `P : OrderedSetPartition s` over a linear order, formed by sorting each
block in increasing order and concatenating across `P.blocks`. -/
def sortedUnderlying {α : Type*} [LinearOrder α] {s : Finset α} (P : OrderedSetPartition s) :
    List α :=
  P.blocks.flatMap fun B ↦ B.sort (· ≤ ·)

/-- Definitional unfolding of `OrderedSetPartition.sortedUnderlying`. -/
theorem sortedUnderlying_def {α : Type*} [LinearOrder α] {s : Finset α}
    (P : OrderedSetPartition s) :
    P.sortedUnderlying = P.blocks.flatMap fun B ↦ B.sort (· ≤ ·) := rfl

section SingleLinearOrder

variable {α : Type*} [LinearOrder α]

@[simp, grind =]
theorem sortedUnderlying_empty :
    (empty : OrderedSetPartition (∅ : Finset α)).sortedUnderlying = [] := rfl

@[simp, grind =]
theorem sortedUnderlying_singleton (a : α) :
    (singleton a).sortedUnderlying = [a] := by simp [sortedUnderlying_def]

@[simp, grind =]
theorem sortedUnderlying_cast {s t : Finset α} (h : s = t) (P : OrderedSetPartition s) :
    (P.cast h).sortedUnderlying = P.sortedUnderlying := rfl

@[simp, grind =]
theorem sortedUnderlying_snoc {s B : Finset α} (P : OrderedSetPartition s)
    (hB : B.Nonempty) (hdisj : Disjoint s B) :
    (P.snoc hB hdisj).sortedUnderlying = P.sortedUnderlying ++ B.sort (· ≤ ·) := by
  simp [sortedUnderlying_def]

@[simp, grind =]
theorem length_sortedUnderlying {s : Finset α} (P : OrderedSetPartition s) :
    P.sortedUnderlying.length = s.card := by
  rw [sortedUnderlying_def, List.length_flatMap]
  have hmap : (P.blocks.map fun B ↦ (B.sort (· ≤ ·)).length) = P.blockSizes := by
    simp [blockSizes_def]
  rw [hmap, P.sum_blockSizes]

@[simp, grind =]
theorem mem_sortedUnderlying_iff {s : Finset α} (P : OrderedSetPartition s) {x : α} :
    x ∈ P.sortedUnderlying ↔ x ∈ s := by
  rw [sortedUnderlying_def, List.mem_flatMap, P.mem_iff_exists_mem_blocks]
  simp only [Finset.mem_sort]

/-- The sorted underlying word `P.sortedUnderlying` has no duplicate elements. -/
theorem nodup_sortedUnderlying {s : Finset α} (P : OrderedSetPartition s) :
    P.sortedUnderlying.Nodup := by
  rw [sortedUnderlying_def, List.nodup_flatMap]
  refine ⟨fun B _ ↦ Finset.sort_nodup _ _, ?_⟩
  exact P.pairwise_disjoint.imp fun hd x hx₁ hx₂ ↦
    Finset.disjoint_left.mp hd ((Finset.mem_sort _).mp hx₁) ((Finset.mem_sort _).mp hx₂)

@[simp]
theorem toFinset_sortedUnderlying {s : Finset α} (P : OrderedSetPartition s) :
    P.sortedUnderlying.toFinset = s := by ext x; simp

private lemma sort_erase_max_append {L : Finset α} (hne : L.Nonempty) :
    let m := L.max' hne
    (L.erase m).sort (· ≤ ·) ++ [m] = L.sort (· ≤ ·) := by
  intro m
  have hmL : m ∈ L := Finset.max'_mem L hne
  have hnodup : ((L.erase m).sort (· ≤ ·) ++ [m]).Nodup := by
    rw [List.nodup_append]
    refine ⟨Finset.sort_nodup _ _, List.nodup_singleton m, fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    rw [List.mem_singleton] at hy
    subst hy
    exact Finset.notMem_erase m L ((Finset.mem_sort _).mp hx)
  have htoFin : ((L.erase m).sort (· ≤ ·) ++ [m]).toFinset = L := by
    ext x
    simp only [List.mem_toFinset, List.mem_append, Finset.mem_sort, Finset.mem_erase,
      List.mem_singleton]
    exact ⟨fun h ↦ h.elim (fun h ↦ h.2) (fun h ↦ h ▸ hmL),
      fun hx ↦ if hxm : x = m then Or.inr hxm else Or.inl ⟨hxm, hx⟩⟩
  have hsort := (List.toFinset_sort (· ≤ ·) hnodup).mpr ?_
  · rw [htoFin] at hsort; exact hsort.symm
  · rw [List.pairwise_append]
    refine ⟨Finset.pairwise_sort _ _, List.pairwise_singleton _ _, fun x hx y hy ↦ ?_⟩
    rw [List.mem_singleton.mp hy]
    exact Finset.le_max' L x (Finset.erase_subset m L ((Finset.mem_sort _).mp hx))

/-- `splitLast` preserves the underlying sorted word of an ordered set partition. -/
@[simp]
theorem sortedUnderlying_splitLast {s : Finset α} (P : OrderedSetPartition s)
    (hne : P.blocks ≠ []) (hcard : 2 ≤ (P.blocks.getLast hne).card) :
    (P.splitLast hne hcard).sortedUnderlying = P.sortedUnderlying := by
  rw [sortedUnderlying_def, sortedUnderlying_def, P.blocks_splitLast hne hcard,
    List.flatMap_append]
  conv_rhs => rw [← List.dropLast_append_getLast hne, List.flatMap_append]
  congr 1
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Finset.sort_singleton]
  exact sort_erase_max_append (P.nonempty_mem _ (List.getLast_mem hne))

/-- When the trailing block of `P` is `{m}` with `m` strictly greater than the penultimate block's
maximum, `mergeLast` preserves `sortedUnderlying`. -/
theorem sortedUnderlying_mergeLast {s : Finset α} (P : OrderedSetPartition s)
    (h₂ : 2 ≤ P.blocks.length)
    {m : α} (hlast : P.blocks.getLast (P.blocks_ne_nil_of_two_le h₂) = {m})
    (hgt : (P.blocks.dropLast.getLast (P.dropLast_blocks_ne_nil_of_two_le h₂)).max'
      (P.nonempty_mem _ (List.dropLast_subset _
        (List.getLast_mem (P.dropLast_blocks_ne_nil_of_two_le h₂)))) < m) :
    (P.mergeLast h₂).sortedUnderlying = P.sortedUnderlying := by
  have hinv := P.splitLast_mergeLast h₂ hlast hgt
  dsimp only at hinv
  conv_rhs => rw [← hinv]
  exact (sortedUnderlying_splitLast _ _ _).symm

end SingleLinearOrder

section TwoLinearOrders

variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- An order isomorphism `e : s ≃o t` preserves `Finset.min'` on every nonempty subset `B ⊆ s`. -/
@[simp]
theorem min'_mapBlock_orderIso {s : Finset α} {t : Finset β} (e : s ≃o t) {B : Finset α}
    (hB : B ⊆ s) (hne : B.Nonempty) :
    (mapBlock e.toEquiv B).min' (nonempty_mapBlock_of_subset e.toEquiv hB hne) =
      (e ⟨B.min' hne, hB (Finset.min'_mem B hne)⟩).val := by
  apply le_antisymm
  · apply Finset.min'_le
    exact (coe_apply_mem_mapBlock e.toEquiv ⟨B.min' hne, hB (Finset.min'_mem B hne)⟩).mpr
      (Finset.min'_mem B hne)
  · rw [Finset.le_min'_iff]
    intro y hy
    rcases (mem_mapBlock_iff e.toEquiv).mp hy with ⟨hyt, hxB⟩
    have hle : (⟨B.min' hne, hB (Finset.min'_mem B hne)⟩ : s) ≤ e.symm ⟨y, hyt⟩ :=
      Subtype.mk_le_mk.mpr (Finset.min'_le B _ hxB)
    have hle' := Subtype.mk_le_mk.mp (e.monotone hle)
    simpa using hle'

/-- An order isomorphism `e : s ≃o t` preserves `Finset.max'` on every nonempty subset `B ⊆ s`. -/
@[simp]
theorem max'_mapBlock_orderIso {s : Finset α} {t : Finset β} (e : s ≃o t) {B : Finset α}
    (hB : B ⊆ s) (hne : B.Nonempty) :
    (mapBlock e.toEquiv B).max' (nonempty_mapBlock_of_subset e.toEquiv hB hne) =
      (e ⟨B.max' hne, hB (Finset.max'_mem B hne)⟩).val := by
  apply le_antisymm
  · rw [Finset.max'_le_iff]
    intro y hy
    rcases (mem_mapBlock_iff e.toEquiv).mp hy with ⟨hyt, hxB⟩
    have hle : e.symm ⟨y, hyt⟩ ≤ (⟨B.max' hne, hB (Finset.max'_mem B hne)⟩ : s) :=
      Subtype.mk_le_mk.mpr (Finset.le_max' B _ hxB)
    have hle' := Subtype.mk_le_mk.mp (e.monotone hle)
    simpa using hle'
  · apply Finset.le_max'
    exact (coe_apply_mem_mapBlock e.toEquiv ⟨B.max' hne, hB (Finset.max'_mem B hne)⟩).mpr
      (Finset.max'_mem B hne)

/-- An order isomorphism `e : s ≃o t` commutes with `Finset.sort (· ≤ ·)` on every subset
`B ⊆ s`. -/
theorem sort_mapBlock_orderIso {s : Finset α} {t : Finset β} (e : s ≃o t) {B : Finset α}
    (hB : B ⊆ s) :
    (mapBlock e.toEquiv B).sort (· ≤ ·) =
      (B.sort (· ≤ ·)).pmap (fun a ha ↦ (e ⟨a, ha⟩).val)
        (fun _ ha ↦ hB ((Finset.mem_sort _).mp ha)) := by
  set L := (B.sort (· ≤ ·)).pmap (fun a ha ↦ (e ⟨a, ha⟩).val)
    (fun _ ha ↦ hB ((Finset.mem_sort _).mp ha))
  have hnodup : L.Nodup :=
    (Finset.sort_nodup _ _).pmap fun _ _ _ _ hEq ↦
      congrArg (fun z : s ↦ z.val) (e.injective (Subtype.ext hEq))
  have htoFin : L.toFinset = mapBlock e.toEquiv B := by
    ext y
    simp only [L, List.mem_toFinset, List.mem_pmap, Finset.mem_sort, mem_mapBlock_iff]
    constructor
    · rintro ⟨x, hxB, rfl⟩
      exact ⟨(e ⟨x, hB hxB⟩).property, by simpa using hxB⟩
    · rintro ⟨hyt, hxB⟩
      exact ⟨(e.symm ⟨y, hyt⟩).val, hxB, by simp⟩
  have hpw_pmap : ∀ (l : List α) (hl : l.Pairwise (· ≤ ·)) (hmem : ∀ a ∈ l, a ∈ s),
      (l.pmap (fun a ha ↦ (e ⟨a, ha⟩).val) hmem).Pairwise (· ≤ ·) := by
    intro l hl hmem
    induction l with
    | nil => exact .nil
    | cons a as ih =>
      rcases List.pairwise_cons.mp hl with ⟨ha_le, hlas⟩
      rw [List.pmap_cons, List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, ih hlas (fun z hz ↦ hmem z (List.mem_cons_of_mem a hz))⟩
      rcases List.mem_pmap.mp hy with ⟨z, hz, _, rfl⟩
      exact Subtype.mk_le_mk.mp (e.monotone (Subtype.mk_le_mk.mpr (ha_le z hz)))
  have hpw : L.Pairwise (· ≤ ·) := hpw_pmap _ (Finset.pairwise_sort B (· ≤ ·)) _
  have hsort : L.toFinset.sort (· ≤ ·) = L :=
    (List.toFinset_sort (r := (· ≤ ·)) hnodup).mpr hpw
  rwa [htoFin] at hsort

/-- Transporting `P : OrderedSetPartition s` along an order isomorphism `e : s ≃o t` maps its
`sortedUnderlying` word entrywise by `e`. -/
theorem sortedUnderlying_transport_orderIso {s : Finset α} {t : Finset β} (e : s ≃o t)
    (P : OrderedSetPartition s) :
    (transport e.toEquiv P).sortedUnderlying =
      P.sortedUnderlying.pmap (fun a ha ↦ (e ⟨a, ha⟩).val)
        (fun _ ha ↦ P.mem_sortedUnderlying_iff.mp ha) := by
  have hgen : ∀ (L : List (Finset α)) (hsub : ∀ C ∈ L, C ⊆ s)
      (hmem : ∀ x ∈ L.flatMap (fun C ↦ C.sort (· ≤ ·)), x ∈ s),
      ((L.map (mapBlock e.toEquiv)).flatMap fun D ↦ D.sort (· ≤ ·)) =
        (L.flatMap fun C ↦ C.sort (· ≤ ·)).pmap (fun a ha ↦ (e ⟨a, ha⟩).val) hmem := by
    intro L hsub hmem
    induction L with
    | nil => simp
    | cons C cs ihL =>
      change (mapBlock e.toEquiv C).sort (· ≤ ·) ++
          ((cs.map (mapBlock e.toEquiv)).flatMap fun D ↦ D.sort (· ≤ ·)) =
        (C.sort (· ≤ ·) ++ cs.flatMap (fun D ↦ D.sort (· ≤ ·))).pmap
          (fun a ha ↦ (e ⟨a, ha⟩).val) hmem
      rw [List.pmap_append, sort_mapBlock_orderIso e (hsub C List.mem_cons_self),
        ihL (fun D hD ↦ hsub D (List.mem_cons_of_mem C hD))
          (fun x hx ↦ hmem x (List.mem_append_right _ hx))]
  exact hgen P.blocks (fun C hC ↦ P.blocks_subset hC)
    (fun _ ha ↦ P.mem_sortedUnderlying_iff.mp ha)

end TwoLinearOrders

end OrderPreservation

/-! ### Multinomial shape enumeration -/

section MultinomialShape

variable {α : Type*} [DecidableEq α]

/-- Prepend a nonempty subset `B ⊆ s` as the first block of an ordered set partition `Q` of
`s \ B`. -/
def cons {s B : Finset α} (hBne : B.Nonempty) (hBsub : B ⊆ s)
    (Q : OrderedSetPartition (s \ B)) : OrderedSetPartition s :=
  let hpart : BooleanChain.IsOrderedPartition s (B :: Q.blocks) :=
    (Combinatorics.isOrderedPartition_cons_iff).mpr
      ⟨hBne, hBsub, BooleanChain.isOrderedPartition_iff.mpr
        ⟨Q.nonempty_mem, Q.pairwise_disjoint, Q.foldr_union_eq⟩⟩
  (orderedSetPartitionEquivSubtype s).symm ⟨B :: Q.blocks, hpart⟩

@[simp, grind =]
theorem blocks_cons {s B : Finset α} (hBne : B.Nonempty) (hBsub : B ⊆ s)
    (Q : OrderedSetPartition (s \ B)) :
    (cons hBne hBsub Q).blocks = B :: Q.blocks :=
  rfl

@[simp, grind =]
theorem blockSizes_cons {s B : Finset α} (hBne : B.Nonempty) (hBsub : B ⊆ s)
    (Q : OrderedSetPartition (s \ B)) :
    (cons hBne hBsub Q).blockSizes = B.card :: Q.blockSizes :=
  rfl

/-- Delete the first block `B` of `P : OrderedSetPartition s` (given `P.blocks = B :: rest`),
yielding an ordered set partition of `s \ B`. -/
def tailOfCons {s B : Finset α} {rest : List (Finset α)}
    (P : OrderedSetPartition s) (hP : P.blocks = B :: rest) :
    OrderedSetPartition (s \ B) :=
  let hpart : BooleanChain.IsOrderedPartition s (B :: rest) :=
    hP ▸ BooleanChain.isOrderedPartition_iff.mpr
      ⟨P.nonempty_mem, P.pairwise_disjoint, P.foldr_union_eq⟩
  (orderedSetPartitionEquivSubtype (s \ B)).symm
    ⟨rest, (Combinatorics.isOrderedPartition_cons_iff.mp hpart).2.2⟩

@[simp, grind =]
theorem blocks_tailOfCons {s B : Finset α} {rest : List (Finset α)}
    (P : OrderedSetPartition s) (hP : P.blocks = B :: rest) :
    (P.tailOfCons hP).blocks = rest :=
  rfl

/-- If `K ∉ posCompositions s.card`, no ordered set partition of `s` has block sizes `K`. -/
theorem card_filter_blockSizes_eq_zero_of_notMem (s : Finset α) {K : List ℕ}
    (hK : K ∉ posCompositions s.card) :
    #{P : OrderedSetPartition s | P.blockSizes = K} = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro P _ hPK
  exact hK (hPK ▸ P.blockSizes_mem_posCompositions)

/-- **Multinomial shape counting**: for `K ∈ posCompositions s.card`, the number of ordered set
partitions of `s` with block-size list `K` satisfies
`#{P : OrderedSetPartition s | P.blockSizes = K} * (K.map Nat.factorial).prod = s.card.factorial`.
-/
theorem card_filter_blockSizes_eq (s : Finset α) {K : List ℕ}
    (hK : K ∈ posCompositions s.card) :
    #{P : OrderedSetPartition s | P.blockSizes = K} * (K.map Nat.factorial).prod =
      s.card.factorial := by
  induction K generalizing s with
  | nil =>
    rcases mem_posCompositions_iff.mp hK with ⟨_, hsum⟩
    simp only [List.sum_nil] at hsum
    have hs : s = ∅ := Finset.card_eq_zero.mp hsum.symm
    subst hs
    have huniv : ({P : OrderedSetPartition (∅ : Finset α) | P.blockSizes = []} : Finset _) =
        Finset.univ := by
      ext P
      have hP : P = empty := Subsingleton.elim P empty
      simp [hP]
    rw [huniv, Finset.card_univ, Fintype.card_unique]
    simp
  | cons k ks ih =>
    rcases mem_posCompositions_iff.mp hK with ⟨hpos, hsum⟩
    simp only [List.sum_cons] at hsum
    have hk1 : 1 ≤ k := hpos k List.mem_cons_self
    have hks_pos : ∀ j ∈ ks, 1 ≤ j := fun j hj ↦ hpos j (List.mem_cons_of_mem k hj)
    have hkn : k ≤ s.card := by omega
    let target : Finset (OrderedSetPartition s) :=
      Finset.univ.filter fun P ↦ P.blockSizes = k :: ks
    let fiber : Finset α → Finset (OrderedSetPartition s) := fun B ↦
      if hB : B ∈ s.powersetCard k then
        (Finset.univ.filter fun Q : OrderedSetPartition (s \ B) ↦ Q.blockSizes = ks).image
          (cons (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp hB).2]; omega))
            (Finset.mem_powersetCard.mp hB).1)
      else ∅
    have hpart : target = (s.powersetCard k).biUnion fiber := by
      ext P
      simp only [target, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · intro hPK
        rcases hblocks : P.blocks with _ | ⟨B, rest⟩
        · simp [blockSizes_def, hblocks] at hPK
        · rw [blockSizes_def, hblocks, List.map_cons, List.cons.injEq] at hPK
          have hBmem : B ∈ s.powersetCard k :=
            Finset.mem_powersetCard.mpr
              ⟨P.blocks_subset (hblocks ▸ List.mem_cons_self), hPK.1⟩
          refine ⟨B, hBmem, ?_⟩
          simp only [fiber, dite_eq_left hBmem, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and]
          refine ⟨P.tailOfCons hblocks, ?_, ?_⟩
          · rw [blockSizes_def, blocks_tailOfCons, hPK.2]
          · ext1; simp [hblocks]
      · rintro ⟨B, hB, hmem⟩
        simp only [fiber, dite_eq_left hB, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and] at hmem
        rcases hmem with ⟨Q, hQ, rfl⟩
        rw [blockSizes_cons, (Finset.mem_powersetCard.mp hB).2, hQ]
    have hdisj : (s.powersetCard k : Set (Finset α)).PairwiseDisjoint fiber := by
      intro B₁ hB₁ B₂ hB₂ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro P hP₁ hP₂
      simp only [fiber, dite_eq_left (Finset.mem_coe.mp hB₁),
        dite_eq_left (Finset.mem_coe.mp hB₂), Finset.mem_image] at hP₁ hP₂
      rcases hP₁ with ⟨Q₁, _, hEq₁⟩
      rcases hP₂ with ⟨Q₂, _, hEq₂⟩
      have hblk := (congrArg OrderedSetPartition.blocks hEq₁).trans
        (congrArg OrderedSetPartition.blocks hEq₂).symm
      simp only [blocks_cons, List.cons.injEq] at hblk
      exact hne hblk.1
    have hcard_target : target.card * (k.factorial * (ks.map Nat.factorial).prod) =
        s.card.factorial := by
      rw [hpart, Finset.card_biUnion hdisj, Finset.sum_mul]
      have hterm : ∀ B ∈ s.powersetCard k,
          (fiber B).card * (k.factorial * (ks.map Nat.factorial).prod) =
            k.factorial * (s.card - k).factorial := by
        intro B hB
        rcases Finset.mem_powersetCard.mp hB with ⟨hBsub, hBcard⟩
        have hcard_sdiff : (s \ B).card = s.card - k := by
          rw [Finset.card_sdiff_of_subset hBsub, hBcard]
        have hks_mem : ks ∈ posCompositions (s \ B).card :=
          mem_posCompositions_iff.mpr ⟨hks_pos, by omega⟩
        have hfib_card : (fiber B).card =
            #{Q : OrderedSetPartition (s \ B) | Q.blockSizes = ks} := by
          simp only [fiber, dite_eq_left hB]
          refine Finset.card_image_of_injective _ fun Q₁ Q₂ hEq ↦ ?_
          ext1
          have hblk := congrArg OrderedSetPartition.blocks hEq
          simpa using hblk
        calc
          (fiber B).card * (k.factorial * (ks.map Nat.factorial).prod)
            = k.factorial * (#{Q : OrderedSetPartition (s \ B) | Q.blockSizes = ks} *
                (ks.map Nat.factorial).prod) := by rw [hfib_card]; ring
          _ = k.factorial * (s \ B).card.factorial := by rw [ih (s \ B) hks_mem]
          _ = k.factorial * (s.card - k).factorial := by rw [hcard_sdiff]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
        ← mul_assoc, Nat.choose_mul_factorial_mul_factorial hkn]
    simpa [target] using hcard_target

/-- Exact quotient form of multinomial shape counting for `K ∈ posCompositions s.card`. -/
theorem card_filter_blockSizes_eq_div (s : Finset α) {K : List ℕ}
    (hK : K ∈ posCompositions s.card) :
    #{P : OrderedSetPartition s | P.blockSizes = K} =
      s.card.factorial / (K.map Nat.factorial).prod := by
  have hpos : 0 < (K.map Nat.factorial).prod :=
    List.prod_pos fun m hm ↦ by
      rcases List.mem_map.mp hm with ⟨k, _, rfl⟩
      exact Nat.factorial_pos k
  rw [← card_filter_blockSizes_eq s hK]
  exact (Nat.mul_div_cancel _ hpos).symm

/-- Total cardinality of `OrderedSetPartition s` stratified over `posCompositions s.card`. -/
theorem card_orderedSetPartition_eq_sum (s : Finset α) :
    Fintype.card (OrderedSetPartition s) =
      ∑ K ∈ posCompositions s.card, s.card.factorial / (K.map Nat.factorial).prod := by
  rw [← Finset.card_univ]
  have hpart :
      (Finset.univ : Finset (OrderedSetPartition s)) =
        (posCompositions s.card).biUnion fun K ↦
          Finset.univ.filter fun P : OrderedSetPartition s ↦ P.blockSizes = K := by
    ext P
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨P.blockSizes, P.blockSizes_mem_posCompositions, rfl⟩
  have hdisj : (posCompositions s.card : Set (List ℕ)).PairwiseDisjoint
      (fun K ↦ Finset.univ.filter fun P : OrderedSetPartition s ↦ P.blockSizes = K) := by
    intro K₁ _ K₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP₁ hP₂
    rw [Finset.mem_filter] at hP₁ hP₂
    exact hne (hP₁.2.symm.trans hP₂.2)
  rw [hpart, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun K hK ↦ card_filter_blockSizes_eq_div s hK

end MultinomialShape

end OrderedSetPartition

/-! ### Exponential generating series reciprocal identity and concrete witness -/

section EGFReciprocal

private lemma list_prod_inv_factorial_mul_prod_factorial {F : Type*} [CommRing F] [Algebra ℚ F]
    (K : List ℕ) :
    (K.map fun k ↦ algebraMap ℚ F (1 / (k.factorial : ℚ))).prod *
      ((K.map Nat.factorial).prod : F) = 1 := by
  induction K with
  | nil => simp
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons, Nat.cast_mul]
    have hk : algebraMap ℚ F (1 / (k.factorial : ℚ)) * (k.factorial : F) = 1 := by
      rw [← map_natCast (algebraMap ℚ F) k.factorial, ← map_mul]
      have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      rw [one_div_mul_cancel hkf, map_one]
    calc
      (algebraMap ℚ F (1 / ↑k.factorial) *
          (List.map (fun k ↦ algebraMap ℚ F (1 / ↑k.factorial)) ks).prod) *
          (↑k.factorial * ↑(List.map Nat.factorial ks).prod)
        = (algebraMap ℚ F (1 / ↑k.factorial) * ↑k.factorial) *
            ((List.map (fun k ↦ algebraMap ℚ F (1 / ↑k.factorial)) ks).prod *
              ↑(List.map Nat.factorial ks).prod) := by ring
      _ = 1 * 1 := by rw [hk, ih]
      _ = 1 := mul_one 1

private lemma list_prod_egf_coeff_eq {F : Type*} [CommRing F] [Algebra ℚ F]
    (y : ℕ → F) {K : List ℕ} (hpos : ∀ k ∈ K, 1 ≤ k) :
    (K.map fun k ↦ PowerSeries.coeff k
      (PowerSeries.egf fun m ↦ if m = 0 then (1 : F) else y m)).prod =
      (K.map fun k ↦ algebraMap ℚ F (1 / (k.factorial : ℚ))).prod * (K.map y).prod := by
  induction K with
  | nil => simp
  | cons k ks ih =>
    have hk0 : k ≠ 0 := by have := hpos k List.mem_cons_self; omega
    rw [List.map_cons, List.prod_cons, ih (fun j hj ↦ hpos j (List.mem_cons_of_mem k hj)),
      PowerSeries.coeff_egf, ite_eq_right hk0, List.map_cons, List.prod_cons, List.map_cons,
      List.prod_cons]
    ring

/-- **Exponential generating function reciprocal identity**: over any commutative `ℚ`-algebra `F`,
for any sequence `y : ℕ → F` and any finite set `s : Finset α` with `s.card = n`, the `n`-th
coefficient of the formal multiplicative inverse of `1 + ∑_{k ≥ 1} y k * X^k / k!` satisfies
`n! * [X^n] ((egf (if k = 0 then 1 else y k))⁻¹) =
  ∑_{P : OrderedSetPartition s} (-1)^{|P|} ∏_{B ∈ P} y |B|`. -/
theorem coeff_invOfUnit_egf_eq_sum {α F : Type*} [DecidableEq α] [CommRing F] [Algebra ℚ F]
    (y : ℕ → F) (s : Finset α) {n : ℕ} (hs : s.card = n) :
    (n.factorial : F) *
        PowerSeries.coeff n
          (PowerSeries.invOfUnit
            (PowerSeries.egf fun k ↦ if k = 0 then (1 : F) else y k) 1) =
      ∑ P : OrderedSetPartition s, (-1 : F) ^ P.blocks.length * (P.blockSizes.map y).prod := by
  subst hs
  let E : PowerSeries F := PowerSeries.egf fun k ↦ if k = 0 then (1 : F) else y k
  have hE0 : PowerSeries.constantCoeff E = 1 := by
    simp [E]
  rw [coeff_invOfUnit_eq_posCompositionSignedSum hE0, posCompositionSignedSum_def, Finset.mul_sum]
  have hfiber :
      (Finset.univ : Finset (OrderedSetPartition s)) =
        (posCompositions s.card).biUnion fun K ↦
          Finset.univ.filter fun P : OrderedSetPartition s ↦ P.blockSizes = K := by
    ext P
    simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and, true_iff]
    exact ⟨P.blockSizes, P.blockSizes_mem_posCompositions, rfl⟩
  have hdisj : (posCompositions s.card : Set (List ℕ)).PairwiseDisjoint
      (fun K ↦ Finset.univ.filter fun P : OrderedSetPartition s ↦ P.blockSizes = K) := by
    intro K₁ _ K₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro P hP₁ hP₂
    rw [Finset.mem_filter] at hP₁ hP₂
    exact hne (hP₁.2.symm.trans hP₂.2)
  rw [hfiber, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl fun K hK ↦ ?_
  rcases mem_posCompositions_iff.mp hK with ⟨hKpos, _⟩
  have hrhs :
      (∑ P ∈ Finset.univ.filter (fun P : OrderedSetPartition s ↦ P.blockSizes = K),
          (-1 : F) ^ P.blocks.length * (P.blockSizes.map y).prod) =
        (#{P : OrderedSetPartition s | P.blockSizes = K} : F) *
          ((-1 : F) ^ K.length * (K.map y).prod) := by
    have hcongr :
        ∀ P ∈ Finset.univ.filter (fun P : OrderedSetPartition s ↦ P.blockSizes = K),
          (-1 : F) ^ P.blocks.length * (P.blockSizes.map y).prod =
            (-1 : F) ^ K.length * (K.map y).prod := by
      intro P hP
      have hPK : P.blockSizes = K := (Finset.mem_filter.mp hP).2
      rw [← P.length_blockSizes, hPK]
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
  rw [hrhs]
  have hmult_nat := OrderedSetPartition.card_filter_blockSizes_eq s hK
  have hmult_F :
      (s.card.factorial : F) =
        (#{P : OrderedSetPartition s | P.blockSizes = K} : F) *
          ((K.map Nat.factorial).prod : F) := by
    rw [← hmult_nat, Nat.cast_mul]
  have hprod_E :
      (K.map fun k ↦ PowerSeries.coeff k E).prod =
        (K.map fun k ↦ algebraMap ℚ F (1 / (k.factorial : ℚ))).prod * (K.map y).prod :=
    list_prod_egf_coeff_eq y hKpos
  rw [hmult_F, hprod_E]
  calc
    (#{P : OrderedSetPartition s | P.blockSizes = K} : F) * ↑(List.map Nat.factorial K).prod *
        ((-1 : F) ^ K.length *
          ((List.map (fun k ↦ algebraMap ℚ F (1 / ↑k.factorial)) K).prod * (List.map y K).prod))
      = (#{P : OrderedSetPartition s | P.blockSizes = K} : F) *
          (((List.map (fun k ↦ algebraMap ℚ F (1 / ↑k.factorial)) K).prod *
            ↑(List.map Nat.factorial K).prod) *
            ((-1 : F) ^ K.length * (List.map y K).prod)) := by ring
    _ = (#{P : OrderedSetPartition s | P.blockSizes = K} : F) *
          (1 * ((-1 : F) ^ K.length * (List.map y K).prod)) := by
          rw [list_prod_inv_factorial_mul_prod_factorial K]
    _ = (#{P : OrderedSetPartition s | P.blockSizes = K} : F) *
          ((-1 : F) ^ K.length * (List.map y K).prod) := by rw [one_mul]

/-- Concrete non-vacuity and enumeration witness on `Finset.Icc 1 3`: there are `13` ordered set
partitions in total (the third ordered Bell / Fubini number), `3` of which have shape `[2, 1]`, and
evaluating the EGF reciprocal formula at `y k = (-1)^k` (inverting `e^{-X}`) yields `1` at `n = 3`.
-/
theorem exists_orderedSetPartition_witness_fin3 :
    Fintype.card (OrderedSetPartition (Finset.Icc 1 3)) = 13 ∧
      #{P : OrderedSetPartition (Finset.Icc 1 3) | P.blockSizes = [2, 1]} = 3 ∧
      (∑ P : OrderedSetPartition (Finset.Icc 1 3),
          (-1 : ℚ) ^ P.blocks.length *
            (P.blockSizes.map fun k ↦ (-1 : ℚ) ^ k).prod = 1) := by
  have hcard_s : (Finset.Icc 1 3).card = 3 := by decide
  have htot : Fintype.card (OrderedSetPartition (Finset.Icc 1 3)) = 13 := by
    rw [OrderedSetPartition.card_orderedSetPartition_eq_sum, hcard_s, posCompositions_three]
    decide
  have hshape21 :
      #{P : OrderedSetPartition (Finset.Icc 1 3) | P.blockSizes = [2, 1]} = 3 := by
    have hmem : [2, 1] ∈ posCompositions (Finset.Icc 1 3).card := by
      rw [hcard_s, mem_posCompositions_iff]
      decide
    rw [OrderedSetPartition.card_filter_blockSizes_eq_div (Finset.Icc 1 3) hmem, hcard_s]
    decide
  have halt :
      (∑ P : OrderedSetPartition (Finset.Icc 1 3),
          (-1 : ℚ) ^ P.blocks.length *
            (P.blockSizes.map fun k ↦ (-1 : ℚ) ^ k).prod) = 1 := by
    rw [← coeff_invOfUnit_egf_eq_sum (fun k ↦ (-1 : ℚ) ^ k) (Finset.Icc 1 3) hcard_s]
    let E : PowerSeries ℚ := PowerSeries.egf fun k ↦ if k = 0 then (1 : ℚ) else (-1 : ℚ) ^ k
    have hE0 : PowerSeries.constantCoeff E = 1 := by simp [E]
    rw [coeff_invOfUnit_eq_posCompositionSignedSum hE0, posCompositionSignedSum_three]
    have hc1 : PowerSeries.coeff 1 E = -1 := by norm_num [E, Nat.factorial]
    have hc2 : PowerSeries.coeff 2 E = 1 / 2 := by norm_num [E, Nat.factorial]
    have hc3 : PowerSeries.coeff 3 E = -(1 / 6) := by norm_num [E, Nat.factorial]
    rw [hc1, hc2, hc3]
    norm_num [Nat.factorial]
  exact ⟨htot, hshape21, halt⟩

end EGFReciprocal

end Combinatorics

