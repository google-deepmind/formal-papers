module

public import PaperLib.Order.WellQuasiOrder.Higman
public import Mathlib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.List.InsertIdx
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Positive Compositions, Dominated Subword Order, and Occurrence Counts

This module develops positive integer compositions (`Combinatorics.PosComposition`), their canonical
bridges to `Composition n` and layered permutations, the dominated subword partial order and its
well-quasi-ordering via Higman's lemma, one-element upward extensions, and pattern occurrence and
support-covering theory:

1. **Positive compositions (`PosComposition`)**: nonempty lists of positive integers `ℕ+` equipped
   with `size`, `length`, part indexing `part`, boundary parts `first` and `last`, constructors
   `singleton`, `one`, `append`, `consOne`, `snocOne`, `reverse`, and `ones`, and a
   `@[simp, grind =]` structural API.
2. **Bridges to `Composition n` and layered permutations**: `toComposition`, `ofComposition`,
   `equivSigmaComposition`, `ofSizeEquiv`, `card_subtype_size_eq`, and `toLayeredPerm`
   (`toLayeredPerm_injective`).
3. **Dominated subword partial order and Higman's lemma**: `PartialOrder PosComposition` given by
   `u ≤ v ↔ Order.DominatedSubword (· ≤ ·) u.blocks v.blocks`, `WellQuasiOrderedLE PosComposition`
   from `WellQuasiOrdered.dominatedSubword`, order-embedding, interval-partition, and layered
   permutation-pattern characterizations (`le_iff_exists_orderEmbedding`,
   `le_iff_exists_partition_embedding`, `permPattern_toLayeredPerm_iff`), and reversal symmetry.
4. **One-element upward extensions**: `OneInsertion` (`incPart` and `insertOne`), `applyInsertion`,
   `size_applyInsertion`, `lt_applyInsertion`, `lt_iff_exists_oneInsertion_le`,
   `lt_iff_exists_size_eq_add_one_and_lt`, and covering characterizations.
5. **Subcompositions, supports, occurrence counts, and covers**: `subcomp`, `supp`, `mem_supp_iff`,
   `mem_supp_iff_orderEmbedding`, `occ`, `occ_eq_sum_supp`, `occ_pos_iff_le`, `occ_mono`,
   `occ_reverse`, `IsCovered`, `isCovered_iff_biUnion`, and `isCovered_reverse_iff`.

## Main declarations

- `Combinatorics.PosComposition`, `size`, `size_pos`, `length`, `length_pos`, `length_le_size`,
  `part`, `first`, `last`, `singleton`, `one`, `append`, `consOne`, `snocOne`, `reverse`, `ones`.
- `toComposition`, `ofComposition`, `equivSigmaComposition`, `ofSizeEquiv`,
  `card_subtype_size_eq`, `toLayeredPerm`, `toLayeredPerm_symm`, `toLayeredPerm_lt_iff`,
  `toLayeredPerm_injective`, `toLayeredPerm_fiber_injective`.
- `instPartialOrder`, `instWellQuasiOrderedLE`, `length_le_of_le`, `size_le_of_le`,
  `eq_of_le_of_size_le`, `lt_iff_le_and_size_lt`, `le_iff_exists_orderEmbedding`,
  `le_iff_exists_partition_embedding`, `permPattern_toLayeredPerm_iff`, `reverse_le_reverse_iff`,
  `reverseOrderIso`, `ones_le`.
- `OneInsertion`, `applyInsertion`, `size_applyInsertion`, `lt_applyInsertion`,
  `lt_iff_exists_oneInsertion_le`, `lt_iff_exists_size_eq_add_one_and_lt`,
  `covBy_iff_lt_and_size_eq_add_one`, `covBy_iff_exists_applyInsertion`.
- `subcomp`, `subcomp_le`, `subcomp_univ`, `supp`, `mem_supp_iff`, `mem_supp_iff_orderEmbedding`,
  `occ`, `occ_eq_sum_supp`, `occ_eq_sum_supp_prod`, `occ_pos_iff_le`, `occ_mono`, `occ_reverse`,
  `IsCovered`, `isCovered_iff_biUnion`, `le_of_isCovered`, `isCovered_reverse_iff`.

## References

* Murray Tannock, Michael Albert, *Prolific Compositions*, arXiv:1904.05533 (2019) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace Combinatorics

open scoped Finset

/-- A positive integer composition: a nonempty finite sequence of positive integers `ℕ+`. -/
@[ext]
structure PosComposition where
  /-- The nonempty list of positive parts (blocks). -/
  blocks : List ℕ+
  /-- Proof that the composition has at least one part. -/
  nonempty : blocks ≠ []
  deriving DecidableEq

namespace PosComposition

/-! ### 1. Basic Accessors and Constructors -/

section BasicOperations

/-- A single-part positive composition `[a]` of size `a`. -/
def singleton (a : ℕ+) : PosComposition := ⟨[a], List.cons_ne_nil a []⟩

lemma singleton_def (a : ℕ+) : singleton a = ⟨[a], List.cons_ne_nil a []⟩ := rfl

@[simp, grind =] theorem blocks_singleton (a : ℕ+) : (singleton a).blocks = [a] := rfl

/-- The unique positive composition `[1]` of size `1`. -/
def one : PosComposition := singleton 1

lemma one_def : one = singleton 1 := rfl

@[simp, grind =] theorem blocks_one : one.blocks = [1] := rfl

/-- Default inhabitant `one = [1]` of `PosComposition`. -/
instance instInhabited : Inhabited PosComposition := ⟨one⟩

/-- `PosComposition` has at least two distinct elements (`[1]` and `[2]`). -/
instance instNontrivial : Nontrivial PosComposition := ⟨⟨one, singleton 2, fun h ↦ by cases h⟩⟩

/-- The size `|u|` of a positive composition `u`, equal to the sum of its parts. -/
def size (u : PosComposition) : ℕ := (u.blocks.map PNat.val).sum

lemma size_def (u : PosComposition) : u.size = (u.blocks.map PNat.val).sum := rfl

theorem size_pos (u : PosComposition) : 0 < u.size := by
  rcases List.exists_cons_of_ne_nil u.nonempty with ⟨a, _, h⟩
  simp only [size, h, List.map_cons, List.sum_cons]; exact Nat.add_pos_left a.pos _

/-- The length (number of parts) of a positive composition `u`. -/
def length (u : PosComposition) : ℕ := u.blocks.length

lemma length_def (u : PosComposition) : u.length = u.blocks.length := rfl

theorem length_pos (u : PosComposition) : 0 < u.length := List.length_pos_iff.mpr u.nonempty

theorem length_le_size (u : PosComposition) : u.length ≤ u.size := by
  rw [length_def, size_def, ← List.length_map PNat.val]
  refine List.length_le_sum_of_one_le _ fun x hx ↦ ?_
  rcases List.mem_map.mp hx with ⟨a, _, rfl⟩; exact a.pos

/-- The `i`-th part of a positive composition `u`. -/
def part (u : PosComposition) (i : Fin u.length) : ℕ+ := u.blocks[i]

lemma part_def (u : PosComposition) (i : Fin u.length) : u.part i = u.blocks[i] := rfl

@[simp] theorem part_mem_blocks (u : PosComposition) (i : Fin u.length) :
    u.part i ∈ u.blocks := List.getElem_mem i.isLt

@[simp] theorem part_le_size (u : PosComposition) (i : Fin u.length) :
    (u.part i : ℕ) ≤ u.size :=
  size_def u ▸ List.le_sum_of_mem (List.mem_map_of_mem (u.part_mem_blocks i))

@[simp] theorem sum_part (u : PosComposition) : ∑ i : Fin u.length, (u.part i : ℕ) = u.size := by
  rw [size_def, ← List.ofFn_getElem (xs := u.blocks), List.map_ofFn, Fin.sum_ofFn]; rfl

@[simp] theorem ofFn_part (u : PosComposition) : List.ofFn u.part = u.blocks :=
  List.ofFn_getElem (xs := u.blocks)

theorem ext_part {u v : PosComposition} (hlen : u.length = v.length)
    (hpart : ∀ i : Fin u.length, u.part i = v.part (i.cast hlen)) : u = v :=
  PosComposition.ext (List.ext_getElem hlen fun i hi₁ _ ↦ hpart ⟨i, hi₁⟩)

/-- The first part of a positive composition `u`. -/
def first (u : PosComposition) : ℕ+ := u.blocks.head u.nonempty

lemma first_def (u : PosComposition) : u.first = u.blocks.head u.nonempty := rfl

theorem first_eq_part_zero (u : PosComposition) : u.first = u.part ⟨0, u.length_pos⟩ :=
  List.head_eq_getElem u.nonempty

/-- The last part of a positive composition `u`. -/
def last (u : PosComposition) : ℕ+ := u.blocks.getLast u.nonempty

lemma last_def (u : PosComposition) : u.last = u.blocks.getLast u.nonempty := rfl

theorem last_eq_part (u : PosComposition) :
    u.last = u.part ⟨u.length - 1, Nat.sub_lt u.length_pos Nat.zero_lt_one⟩ :=
  List.getLast_eq_getElem u.nonempty

@[simp, grind =] theorem size_singleton (a : ℕ+) : (singleton a).size = a := by simp [size]

@[simp, grind =] theorem length_singleton (a : ℕ+) : (singleton a).length = 1 := rfl

@[simp, grind =] theorem first_singleton (a : ℕ+) : (singleton a).first = a := rfl

@[simp, grind =] theorem last_singleton (a : ℕ+) : (singleton a).last = a := rfl

theorem part_singleton (a : ℕ+) (i : Fin (singleton a).length) : (singleton a).part i = a := by
  have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by simpa using i.isLt); rw [hi]; rfl

@[simp, grind =] theorem size_one : one.size = 1 := rfl

@[simp, grind =] theorem length_one : one.length = 1 := rfl

@[simp, grind =] theorem first_one : one.first = 1 := rfl

@[simp, grind =] theorem last_one : one.last = 1 := rfl

theorem part_one (i : Fin one.length) : one.part i = 1 := part_singleton 1 i

/-- Concatenation of two positive compositions. -/
def append (u v : PosComposition) : PosComposition :=
  ⟨u.blocks ++ v.blocks, List.append_ne_nil_of_left_ne_nil u.nonempty v.blocks⟩

lemma append_def (u v : PosComposition) :
    u.append v = ⟨u.blocks ++ v.blocks, List.append_ne_nil_of_left_ne_nil u.nonempty v.blocks⟩ :=
  rfl

@[simp, grind =] theorem blocks_append (u v : PosComposition) :
    (u.append v).blocks = u.blocks ++ v.blocks := rfl

@[simp, grind =] theorem size_append (u v : PosComposition) :
    (u.append v).size = u.size + v.size := by simp [size]

@[simp, grind =] theorem length_append (u v : PosComposition) :
    (u.append v).length = u.length + v.length := List.length_append

@[simp, grind =] theorem first_append (u v : PosComposition) :
    (u.append v).first = u.first := List.head_append_of_ne_nil u.nonempty

@[simp, grind =] theorem last_append (u v : PosComposition) :
    (u.append v).last = v.last := List.getLast_append_of_ne_nil _ v.nonempty

theorem append_assoc (u v w : PosComposition) :
    (u.append v).append w = u.append (v.append w) :=
  PosComposition.ext (List.append_assoc u.blocks v.blocks w.blocks)

/-- Prepend a part of size `1` to `u`. -/
def consOne (u : PosComposition) : PosComposition := ⟨1 :: u.blocks, List.cons_ne_nil 1 u.blocks⟩

lemma consOne_def (u : PosComposition) :
    u.consOne = ⟨1 :: u.blocks, List.cons_ne_nil 1 u.blocks⟩ := rfl

@[simp, grind =] theorem blocks_consOne (u : PosComposition) :
    u.consOne.blocks = 1 :: u.blocks := rfl

@[simp, grind =] theorem size_consOne (u : PosComposition) :
    u.consOne.size = u.size + 1 := by simp [size, Nat.add_comm]

@[simp, grind =] theorem length_consOne (u : PosComposition) :
    u.consOne.length = u.length + 1 := rfl

@[simp, grind =] theorem first_consOne (u : PosComposition) : u.consOne.first = 1 := rfl

@[simp, grind =] theorem last_consOne (u : PosComposition) :
    u.consOne.last = u.last := List.getLast_cons u.nonempty

theorem consOne_eq_append (u : PosComposition) : u.consOne = one.append u := rfl

/-- Append a part of size `1` at the end of `u`. -/
def snocOne (u : PosComposition) : PosComposition :=
  ⟨u.blocks ++ [1], List.append_ne_nil_of_right_ne_nil u.blocks (List.cons_ne_nil 1 [])⟩

lemma snocOne_def (u : PosComposition) :
    u.snocOne = ⟨u.blocks ++ [1],
      List.append_ne_nil_of_right_ne_nil u.blocks (List.cons_ne_nil 1 [])⟩ := rfl

@[simp, grind =] theorem blocks_snocOne (u : PosComposition) :
    u.snocOne.blocks = u.blocks ++ [1] := rfl

@[simp, grind =] theorem size_snocOne (u : PosComposition) :
    u.snocOne.size = u.size + 1 := by simp [size]

@[simp, grind =] theorem length_snocOne (u : PosComposition) :
    u.snocOne.length = u.length + 1 := by simp [length]

@[simp, grind =] theorem first_snocOne (u : PosComposition) :
    u.snocOne.first = u.first := List.head_append_of_ne_nil u.nonempty

theorem snocOne_eq_append (u : PosComposition) : u.snocOne = u.append one := rfl

@[simp, grind =] theorem last_snocOne (u : PosComposition) : u.snocOne.last = 1 := by
  rw [snocOne_eq_append, last_append, last_one]

/-- Reverse the order of parts of `u`. -/
def reverse (u : PosComposition) : PosComposition :=
  ⟨u.blocks.reverse, List.reverse_ne_nil_iff.mpr u.nonempty⟩

lemma reverse_def (u : PosComposition) :
    u.reverse = ⟨u.blocks.reverse, List.reverse_ne_nil_iff.mpr u.nonempty⟩ := rfl

@[simp, grind =] theorem blocks_reverse (u : PosComposition) :
    u.reverse.blocks = u.blocks.reverse := rfl

@[simp, grind =] theorem size_reverse (u : PosComposition) : u.reverse.size = u.size := by
  rw [size_def, blocks_reverse, List.map_reverse, List.sum_reverse, size_def]

@[simp, grind =] theorem length_reverse (u : PosComposition) :
    u.reverse.length = u.length := List.length_reverse

@[simp, grind =] theorem reverse_reverse (u : PosComposition) :
    u.reverse.reverse = u := PosComposition.ext (List.reverse_reverse u.blocks)

theorem reverse_involutive : Function.Involutive reverse := reverse_reverse

theorem reverse_injective : Function.Injective reverse := reverse_involutive.injective

@[simp, grind =] theorem reverse_inj {u v : PosComposition} :
    u.reverse = v.reverse ↔ u = v := reverse_injective.eq_iff

@[simp, grind =] theorem first_reverse (u : PosComposition) :
    u.reverse.first = u.last := by simp [first, last, List.head_reverse]

@[simp, grind =] theorem last_reverse (u : PosComposition) :
    u.reverse.last = u.first := by simp [first, last, List.getLast_reverse]

@[simp, grind =] theorem reverse_singleton (a : ℕ+) : (singleton a).reverse = singleton a := rfl

@[simp, grind =] theorem reverse_one : one.reverse = one := rfl

@[simp, grind =] theorem reverse_append (u v : PosComposition) :
    (u.append v).reverse = v.reverse.append u.reverse := PosComposition.ext List.reverse_append

@[simp, grind =] theorem reverse_consOne (u : PosComposition) :
    u.consOne.reverse = u.reverse.snocOne := PosComposition.ext List.reverse_cons

@[simp, grind =] theorem reverse_snocOne (u : PosComposition) :
    u.snocOne.reverse = u.reverse.consOne := PosComposition.ext (by simp)

theorem part_reverse (u : PosComposition) (i : Fin u.reverse.length) :
    u.reverse.part i = u.part ⟨u.length - 1 - i.val, by have := i.isLt; simp at this; omega⟩ := by
  have hlt : u.length - 1 - i.val < u.blocks.length := by
    have := i.isLt; simp [length_def] at this ⊢; omega
  change u.blocks.reverse[i.val] =
      u.blocks[u.length - 1 - i.val]'hlt; rw [List.getElem_reverse]; rfl

/-- The all-ones composition `[1, ..., 1]` of size `n : ℕ+`. -/
def ones (n : ℕ+) : PosComposition :=
  ⟨List.replicate n 1, fun h ↦ by have hc := congrArg List.length h; simp at hc⟩

lemma ones_def (n : ℕ+) :
    ones n = ⟨List.replicate n 1, fun h ↦ by have hc := congrArg List.length h; simp at hc⟩ := rfl

@[simp, grind =] theorem blocks_ones (n : ℕ+) : (ones n).blocks = List.replicate n 1 := rfl

@[simp, grind =] theorem size_ones (n : ℕ+) : (ones n).size = n := by simp [size]

@[simp, grind =] theorem length_ones (n : ℕ+) : (ones n).length = n := List.length_replicate

theorem part_ones (n : ℕ+) (i : Fin (ones n).length) : (ones n).part i = 1 := by simp [part]

@[simp, grind =] theorem first_ones (n : ℕ+) :
    (ones n).first = 1 := by rw [first_eq_part_zero, part_ones]

@[simp, grind =] theorem last_ones (n : ℕ+) :
    (ones n).last = 1 := by rw [last_eq_part, part_ones]

@[simp, grind =] theorem reverse_ones (n : ℕ+) :
    (ones n).reverse = ones n := PosComposition.ext List.reverse_replicate

@[simp, grind =] theorem ones_one : ones 1 = one := rfl

theorem ones_injective : Function.Injective ones := by
  intro m n h; exact PNat.coe_inj.mp (by simpa using congrArg size h)

@[simp, grind =] theorem ones_inj {m n : ℕ+} : ones m = ones n ↔ m = n := ones_injective.eq_iff

theorem eq_ones_iff {u : PosComposition} :
    u = ones (Nat.toPNat u.size u.size_pos) ↔ ∀ a ∈ u.blocks, a = 1 := by
  refine ⟨fun h a ha ↦ by rw [h, blocks_ones] at ha; exact List.eq_of_mem_replicate ha, fun h ↦ ?_⟩
  apply PosComposition.ext
  have hrep : u.blocks = List.replicate u.blocks.length 1 := List.eq_replicate_of_mem h
  have hsz : u.size = u.blocks.length := by conv_lhs => rw [size_def, hrep]; simp
  have hmk : Nat.toPNat u.size u.size_pos = Nat.toPNat u.blocks.length u.length_pos :=
    Subtype.ext hsz
  rw [hrep, blocks_ones, hmk]; rfl

theorem eq_ones_iff_length {u : PosComposition} :
    u = ones (Nat.toPNat u.size u.size_pos) ↔ u.length = u.size := by
  refine ⟨fun h ↦ by rw [h]; simp, fun hlen ↦ eq_ones_iff.mpr ?_⟩
  by_contra! hne; rcases hne with ⟨a, ha, ha1⟩
  have ha_gt : 1 < (a : ℕ) := lt_of_le_of_ne a.pos (fun h ↦ ha1 (PNat.coe_inj.mp h.symm))
  rcases List.mem_iff_getElem.mp ha with ⟨k, hk, rfl⟩
  have hlt : u.length < u.size := by
    rw [← u.sum_part]
    calc u.length = ∑ _i : Fin u.length, 1 := by simp
      _ < ∑ i : Fin u.length, (u.part i : ℕ) :=
        Finset.sum_lt_sum (fun i _ ↦ (u.part i).pos) ⟨⟨k, hk⟩, Finset.mem_univ _, ha_gt⟩
  omega

end BasicOperations

/-! ### 2. Canonical Bridges to `Composition n` and Layered Permutations -/

section Bridges

/-- Convert a `PosComposition` into a Mathlib `Composition u.size`. -/
def toComposition (u : PosComposition) : Composition u.size where
  blocks := u.blocks.map PNat.val
  blocks_pos hi := by rcases List.mem_map.mp hi with ⟨a, _, rfl⟩; exact a.pos
  blocks_sum := rfl

lemma toComposition_def (u : PosComposition) :
    u.toComposition =
      ⟨u.blocks.map PNat.val, fun hi ↦ by rcases List.mem_map.mp hi with ⟨a, _, rfl⟩; exact a.pos,
        rfl⟩ := rfl

@[simp, grind =] theorem blocks_toComposition (u : PosComposition) :
    u.toComposition.blocks = u.blocks.map PNat.val := rfl

theorem length_toComposition (u : PosComposition) : u.toComposition.length = u.length :=
  List.length_map PNat.val

@[simp, grind =] theorem blocksFun_toComposition (u : PosComposition)
    (i : Fin u.toComposition.length) :
    u.toComposition.blocksFun i = u.part (i.cast (length_toComposition u)) := by
  change (u.blocks.map PNat.val)[i.val] =
    (u.blocks[i.val]'(i.isLt.trans_eq (length_toComposition u)) : ℕ)
  exact List.getElem_map PNat.val

private lemma pmap_val_eq :
    ∀ (l : List ℕ) (h : ∀ a ∈ l, 0 < a), (l.pmap (fun k hk ↦ Nat.toPNat k hk) h).map PNat.val = l
  | [], _ => rfl
  | a :: t, h => congrArg (a :: ·) (pmap_val_eq t fun _ hx ↦ h _ (List.mem_cons_of_mem _ hx))

private lemma pmap_mk_val :
    ∀ (l : List ℕ+) (h : ∀ a ∈ l.map PNat.val, 0 < a),
      (l.map PNat.val).pmap (fun k hk ↦ Nat.toPNat k hk) h = l
  | [], _ => rfl
  | a :: t, h => congrArg (a :: ·) (pmap_mk_val t fun _ hx ↦ h _ (List.mem_cons_of_mem _ hx))

/-- Convert a Mathlib `Composition n` with `0 < n` into a `PosComposition`. -/
def ofComposition {n : ℕ} (hn : 0 < n) (c : Composition n) : PosComposition where
  blocks := c.blocks.pmap (fun k hk ↦ Nat.toPNat k hk) fun _ hi ↦ c.blocks_pos hi
  nonempty := by
    rw [← List.length_pos_iff, List.length_pmap, List.length_pos_iff]
    exact mt c.blocks_eq_nil.mp hn.ne'

lemma ofComposition_def {n : ℕ} (hn : 0 < n) (c : Composition n) :
    ofComposition hn c =
      ⟨c.blocks.pmap (fun k hk ↦ Nat.toPNat k hk) fun _ hi ↦ c.blocks_pos hi, by
        rw [← List.length_pos_iff, List.length_pmap, List.length_pos_iff]
        exact mt c.blocks_eq_nil.mp hn.ne'⟩ := rfl

theorem blocks_ofComposition {n : ℕ} (hn : 0 < n) (c : Composition n) :
    (ofComposition hn c).blocks =
      c.blocks.pmap (fun k hk ↦ Nat.toPNat k hk) fun _ hi ↦ c.blocks_pos hi := rfl

@[simp, grind =] theorem map_val_blocks_ofComposition {n : ℕ} (hn : 0 < n) (c : Composition n) :
    (ofComposition hn c).blocks.map PNat.val = c.blocks := pmap_val_eq c.blocks _

@[simp, grind =] theorem size_ofComposition {n : ℕ} (hn : 0 < n) (c : Composition n) :
    (ofComposition hn c).size = n := by rw [size_def, map_val_blocks_ofComposition, c.blocks_sum]

theorem length_ofComposition {n : ℕ} (hn : 0 < n) (c : Composition n) :
    (ofComposition hn c).length = c.length := List.length_pmap

@[simp, grind =] theorem ofComposition_toComposition (u : PosComposition) :
    ofComposition u.size_pos u.toComposition = u := PosComposition.ext (pmap_mk_val u.blocks _)

theorem toComposition_ofComposition {n : ℕ} (hn : 0 < n) (c : Composition n) :
    (ofComposition hn c).toComposition = c.cast (size_ofComposition hn c).symm :=
  Composition.ext (by simp)

/-- Canonical bijection between `PosComposition` and `Σ n : ℕ+, Composition n`. -/
def equivSigmaComposition : PosComposition ≃ Σ n : ℕ+, Composition n where
  toFun u := ⟨Nat.toPNat u.size u.size_pos, u.toComposition⟩
  invFun x := ofComposition x.1.pos x.2
  left_inv u := ofComposition_toComposition u
  right_inv x := by
    rcases x with ⟨⟨n, hn⟩, c⟩; have hsz : (ofComposition hn c).size = n := size_ofComposition hn c
    refine Sigma.ext (Subtype.ext hsz) ?_; change (ofComposition hn c).toComposition ≍ c
    rw [toComposition_ofComposition hn c]; exact Composition.cast_heq c hsz.symm

@[simp, grind =] theorem equivSigmaComposition_apply (u : PosComposition) :
    equivSigmaComposition u = ⟨Nat.toPNat u.size u.size_pos, u.toComposition⟩ := rfl

@[simp, grind =] theorem equivSigmaComposition_symm_apply (x : Σ n : ℕ+, Composition n) :
    equivSigmaComposition.symm x = ofComposition x.1.pos x.2 := rfl

/-- Canonical bijection between positive compositions of fixed size `n > 0` and `Composition n`. -/
def ofSizeEquiv (n : ℕ) (hn : 0 < n) : { u : PosComposition // u.size = n } ≃ Composition n where
  toFun u := u.val.toComposition.cast u.property
  invFun c := ⟨ofComposition hn c, size_ofComposition hn c⟩
  left_inv u := Subtype.ext (by rcases u with ⟨u, rfl⟩; exact ofComposition_toComposition u)
  right_inv c := Composition.ext (by simp)

@[simp, grind =] theorem ofSizeEquiv_apply (n : ℕ) (hn : 0 < n)
    (u : { u : PosComposition // u.size = n }) :
    ofSizeEquiv n hn u = u.val.toComposition.cast u.property := rfl

@[simp, grind =] theorem ofSizeEquiv_symm_apply (n : ℕ) (hn : 0 < n) (c : Composition n) :
    (ofSizeEquiv n hn).symm c = ⟨ofComposition hn c, size_ofComposition hn c⟩ := rfl

/-- Finite enumeration of positive compositions of a fixed size `n`. -/
instance instFintypeSubtypeSizeEq (n : ℕ) : Fintype { u : PosComposition // u.size = n } :=
  if hn : 0 < n then Fintype.ofEquiv (Composition n) (ofSizeEquiv n hn).symm
  else ⟨∅, fun ⟨u, hu⟩ ↦ absurd (hu ▸ u.size_pos) hn⟩

theorem card_subtype_size_eq (n : ℕ) (hn : 0 < n) :
    Fintype.card { u : PosComposition // u.size = n } = 2 ^ (n - 1) := by
  rw [Fintype.card_congr (ofSizeEquiv n hn), composition_card]

/-- The layered permutation in `Equiv.Perm (Fin u.size)` corresponding to `u`. -/
def toLayeredPerm (u : PosComposition) : Equiv.Perm (Fin u.size) :=
  u.toComposition.blocksFinEquiv.permCongr
    (Equiv.sigmaCongrRight fun _ ↦
      { toFun := Fin.rev, invFun := Fin.rev, left_inv := Fin.rev_rev, right_inv := Fin.rev_rev })

lemma toLayeredPerm_def (u : PosComposition) :
    toLayeredPerm u =
      u.toComposition.blocksFinEquiv.permCongr
        (Equiv.sigmaCongrRight fun _ ↦
          { toFun := Fin.rev, invFun := Fin.rev,
            left_inv := Fin.rev_rev, right_inv := Fin.rev_rev }) := rfl

@[simp, grind =] theorem toLayeredPerm_apply (u : PosComposition) (x : Fin u.size) :
    toLayeredPerm u x =
      u.toComposition.embedding (u.toComposition.index x)
        (u.toComposition.invEmbedding x).rev := by
  simp [toLayeredPerm, Equiv.permCongr_apply, Composition.blocksFinEquiv]

@[simp, grind =] theorem toLayeredPerm_symm (u : PosComposition) :
    (toLayeredPerm u).symm = toLayeredPerm u := by
  ext1 x; apply (toLayeredPerm u).injective
  rw [Equiv.apply_symm_apply, toLayeredPerm_apply, toLayeredPerm_apply]
  set c := u.toComposition; set i := c.index x; set r := (c.invEmbedding x).rev
  have hidx0 : c.index (c.embedding i r) = i := c.index_embedding i r
  have hidx : (c.index (c.embedding i r) : ℕ) = i := congrArg Fin.val hidx0
  have hblk : c.blocksFun (c.index (c.embedding i r)) = c.blocksFun i := congrArg c.blocksFun hidx0
  apply Fin.ext; rw [c.coe_embedding, hidx, Fin.val_rev, c.invEmbedding_comp i r, hblk, Fin.val_rev]
  have hr : (c.invEmbedding x : ℕ) < c.blocksFun i := (c.invEmbedding x).isLt
  have hsub : c.blocksFun i - (c.blocksFun i - ((c.invEmbedding x : ℕ) + 1) + 1) =
      (c.invEmbedding x : ℕ) := by omega
  rw [hsub, ← c.coe_embedding]; exact (congrArg Fin.val (c.embedding_comp_inv x)).symm

private lemma composition_embedding_lt_of_index_lt {n : ℕ} (c : Composition n)
    {i₁ i₂ : Fin c.length} (h : i₁ < i₂)
    (r₁ : Fin (c.blocksFun i₁)) (r₂ : Fin (c.blocksFun i₂)) :
    c.embedding i₁ r₁ < c.embedding i₂ r₂ := by
  rw [Fin.lt_def, c.coe_embedding, c.coe_embedding]
  have h1 : c.sizeUpTo i₁ + r₁ < c.sizeUpTo (i₁ + 1) := by
    rw [c.sizeUpTo_succ i₁.isLt]; exact Nat.add_lt_add_left r₁.isLt _
  have h2 : c.sizeUpTo (i₁ + 1) ≤ c.sizeUpTo i₂ := c.monotone_sizeUpTo (Nat.succ_le_of_lt h)
  omega

private lemma composition_index_mono {n : ℕ} (c : Composition n) : Monotone c.index := by
  intro x y hxy; by_contra! hlt
  have hyx := composition_embedding_lt_of_index_lt c hlt (c.invEmbedding y) (c.invEmbedding x)
  rw [c.embedding_comp_inv, c.embedding_comp_inv] at hyx; exact absurd hyx (not_lt_of_ge hxy)

private lemma invEmbedding_val_lt {n : ℕ} (c : Composition n) {x y : Fin n}
    (hxy : x < y) (heq : c.index x = c.index y) :
    (c.invEmbedding x : ℕ) < (c.invEmbedding y : ℕ) := by
  have hx := congrArg Fin.val (c.embedding_comp_inv x)
  have hy := congrArg Fin.val (c.embedding_comp_inv y)
  have hidx : (c.index x : ℕ) = c.index y := congrArg Fin.val heq
  rw [c.coe_embedding, hidx] at hx; rw [c.coe_embedding] at hy
  have hlt : (x : ℕ) < (y : ℕ) := hxy; omega

theorem toLayeredPerm_lt_iff {u : PosComposition} {x y : Fin u.size} (hxy : x < y) :
    toLayeredPerm u y < toLayeredPerm u x ↔
      u.toComposition.index x = u.toComposition.index y := by
  rcases (composition_index_mono u.toComposition hxy.le).lt_or_eq with hlt | heq
  · exact ⟨fun hyx ↦ absurd (lt_trans hyx (composition_embedding_lt_of_index_lt _ hlt _ _))
      (lt_irrefl _), fun h ↦ absurd h hlt.ne⟩
  · rw [toLayeredPerm_apply, toLayeredPerm_apply, Fin.lt_def, Composition.coe_embedding,
      Composition.coe_embedding, Fin.val_rev, Fin.val_rev]
    have hinv := invEmbedding_val_lt u.toComposition hxy heq
    have h1 : (u.toComposition.invEmbedding y : ℕ) <
        u.toComposition.blocksFun (u.toComposition.index y) :=
      (u.toComposition.invEmbedding y).isLt
    simp only [heq, iff_true]; omega

end Bridges

/-! ### 3. Dominated Subword Partial Order, WQO, and Embeddings -/

section PartialOrderAndEmbeddings

/-- Computable decision procedure for `Order.DominatedSubword`. -/
def decidableDominatedSubword {α : Type*} (r : α → α → Prop) [DecidableRel r] :
    ∀ u v : List α, Decidable (Order.DominatedSubword r u v)
  | [], v => isTrue (Order.dominatedSubword_nil_left r v)
  | _ :: _, [] => isFalse (by simp)
  | a :: u, b :: v =>
    have := decidableDominatedSubword r u v; have := decidableDominatedSubword r (a :: u) v
    decidable_of_iff
      (r a b ∧ Order.DominatedSubword r u v ∨ Order.DominatedSubword r (a :: u) v)
      Order.dominatedSubword_cons_cons_iff.symm

/-- Scoped decidability instance for `Order.DominatedSubword`. -/
scoped instance instDecidableRelDominatedSubword {α : Type*} (r : α → α → Prop) [DecidableRel r] :
    DecidableRel (Order.DominatedSubword r) := decidableDominatedSubword r

/-- Partial order on `PosComposition` given by dominated subword containment on block lists. -/
instance instPartialOrder : PartialOrder PosComposition where
  le u v := Order.DominatedSubword (· ≤ ·) u.blocks v.blocks
  le_refl u := Order.DominatedSubword.refl u.blocks
  le_trans _ _ _ := Order.DominatedSubword.trans
  le_antisymm _ _ h₁ h₂ := PosComposition.ext (Order.DominatedSubword.antisymm h₁ h₂)

lemma le_def (u v : PosComposition) :
    (u ≤ v) = Order.DominatedSubword (· ≤ ·) u.blocks v.blocks := rfl

theorem le_iff {u v : PosComposition} :
    u ≤ v ↔ Order.DominatedSubword (· ≤ ·) u.blocks v.blocks := Iff.rfl

/-- Computable decidability of `≤` on `PosComposition`. -/
instance instDecidableLE : DecidableLE PosComposition :=
  fun u v ↦ decidableDominatedSubword (· ≤ ·) u.blocks v.blocks

/-- Computable decidability of `<` on `PosComposition`. -/
instance instDecidableLT : DecidableLT PosComposition :=
  fun u v ↦ decidable_of_iff (u ≤ v ∧ ¬ v ≤ u) lt_iff_le_not_ge.symm

/-- Higman's lemma for `PosComposition`: `(PosComposition, ≤)` is a well-quasi-order. -/
instance instWellQuasiOrderedLE : WellQuasiOrderedLE PosComposition where
  wqo f := by
    obtain ⟨m, n, hmn, hsub⟩ :=
      Order.wellQuasiOrdered_dominatedSubword_le (α := ℕ+) (fun k ↦ (f k).blocks)
    exact ⟨m, n, hmn, hsub⟩

theorem length_le_of_le {u v : PosComposition} (h : u ≤ v) : u.length ≤ v.length :=
  Order.DominatedSubword.length_le h

private lemma sum_val_le_of_dominatedSubword :
    ∀ {u v : List ℕ+}, Order.DominatedSubword (· ≤ ·) u v →
      (u.map PNat.val).sum ≤ (v.map PNat.val).sum
  | _, _, .nil => le_rfl
  | _, _ :: _, .cons_right _ h => le_trans (sum_val_le_of_dominatedSubword h) (Nat.le_add_left _ _)
  | _ :: _, _ :: _, .cons₂ hab h => Nat.add_le_add hab (sum_val_le_of_dominatedSubword h)

theorem size_le_of_le {u v : PosComposition} (h : u ≤ v) : u.size ≤ v.size :=
  sum_val_le_of_dominatedSubword h

private lemma eq_of_dominatedSubword_of_sum_le :
    ∀ {u v : List ℕ+}, Order.DominatedSubword (· ≤ ·) u v →
      (v.map PNat.val).sum ≤ (u.map PNat.val).sum → u = v
  | [], [], _, _ => rfl
  | [], b :: _, _, hs => by
    have hb := b.pos; simp only [List.map, List.sum_nil, List.sum_cons] at hs; omega
  | _ :: _, [], h, _ => by simp at h
  | u, b :: v, .cons_right _ h, hs => by
    have hb := b.pos; have h1 := sum_val_le_of_dominatedSubword h
    simp only [List.map_cons, List.sum_cons] at hs; omega
  | a :: u, b :: v, .cons₂ hab h, hs => by
    have h1 := sum_val_le_of_dominatedSubword h
    simp only [List.map_cons, List.sum_cons] at hs
    have hab_nat : (a : ℕ) ≤ b := hab
    exact congrArg₂ List.cons (PNat.coe_inj.mp (by omega))
      (eq_of_dominatedSubword_of_sum_le h (by omega))

theorem eq_of_le_of_size_le {u v : PosComposition} (h : u ≤ v) (hsz : v.size ≤ u.size) :
    u = v := PosComposition.ext (eq_of_dominatedSubword_of_sum_le h hsz)

theorem lt_iff_le_and_size_lt {u v : PosComposition} : u < v ↔ u ≤ v ∧ u.size < v.size :=
  ⟨fun h ↦ ⟨h.le, lt_of_le_of_ne (size_le_of_le h.le)
    fun heq ↦ h.ne (eq_of_le_of_size_le h.le heq.ge)⟩,
   fun ⟨hle, hlt⟩ ↦ lt_of_le_of_ne hle fun heq ↦ by subst heq; exact lt_irrefl _ hlt⟩

theorem size_lt_of_lt {u v : PosComposition} (h : u < v) : u.size < v.size :=
  (lt_iff_le_and_size_lt.mp h).2

theorem le_iff_exists_orderEmbedding {u v : PosComposition} :
    u ≤ v ↔ ∃ e : Fin u.length ↪o Fin v.length, ∀ i : Fin u.length, u.part i ≤ v.part (e i) :=
  Order.dominatedSubword_iff_exists_orderEmbedding

theorem le_iff_exists_partition_embedding {u v : PosComposition} :
    u ≤ v ↔
      ∃ φ : Fin u.size ↪o Fin v.size,
        ∀ x y : Fin u.size,
          u.toComposition.index x = u.toComposition.index y ↔
            v.toComposition.index (φ x) = v.toComposition.index (φ y) := by
  set cu := u.toComposition; set cv := v.toComposition
  constructor
  · intro huv; rcases le_iff_exists_orderEmbedding.mp huv with ⟨e0, he0⟩
    let e : Fin cu.length ↪o Fin cv.length :=
      (Fin.castOrderIso (length_toComposition u)).toOrderEmbedding.trans
        (e0.trans (Fin.castOrderIso (length_toComposition v).symm).toOrderEmbedding)
    have he : ∀ i : Fin cu.length, cu.blocksFun i ≤ cv.blocksFun (e i) := by
      intro i; have hpart : (u.part (i.cast (length_toComposition u)) : ℕ) ≤
          v.part (e0 (i.cast (length_toComposition u))) := he0 _
      rw [blocksFun_toComposition, blocksFun_toComposition]
      simpa only [e, RelEmbedding.coe_trans, Function.comp_apply, OrderIso.coe_toOrderEmbedding,
        Fin.castOrderIso_apply, Fin.cast_cast, Fin.cast_eq_self] using hpart
    let rawFun : Fin u.size → Fin v.size := fun x ↦
      cv.embedding (e (cu.index x)) (Fin.castLE (he (cu.index x)) (cu.invEmbedding x))
    have hraw_idx : ∀ x : Fin u.size, cv.index (rawFun x) = e (cu.index x) := fun x ↦
      cv.index_embedding _ _
    have hraw_mono : StrictMono rawFun := by
      intro x y hxy; rcases (composition_index_mono cu hxy.le).lt_or_eq with hlt | heq
      · exact composition_embedding_lt_of_index_lt cv (e.strictMono hlt) _ _
      · rw [Fin.lt_def, cv.coe_embedding, cv.coe_embedding]
        have hidx : (e (cu.index x) : ℕ) = e (cu.index y) := congrArg Fin.val (congrArg e heq)
        rw [hidx]; exact Nat.add_lt_add_left (invEmbedding_val_lt cu hxy heq) _
    refine ⟨OrderEmbedding.ofStrictMono rawFun hraw_mono, fun x y ↦ ?_⟩
    simp only [OrderEmbedding.coe_ofStrictMono, hraw_idx, e.eq_iff_eq]
  · rintro ⟨φ, hφ⟩
    have hrep : ∀ i : Fin cu.length, ∃ x : Fin u.size, cu.index x = i := fun i ↦
      ⟨cu.embedding i ⟨0, cu.blocks_pos' i.val i.isLt⟩, cu.index_embedding i _⟩
    let rep : Fin cu.length → Fin u.size := fun i ↦ (hrep i).choose
    have hrep_spec : ∀ i : Fin cu.length, cu.index (rep i) = i := fun i ↦ (hrep i).choose_spec
    let eFun : Fin cu.length → Fin cv.length := fun i ↦ cv.index (φ (rep i))
    have he_mono : StrictMono eFun := by
      intro i₁ i₂ hi
      have hi' : cu.index (rep i₁) < cu.index (rep i₂) := by simpa [hrep_spec] using hi
      have hxlt : rep i₁ < rep i₂ := by
        simpa only [cu.embedding_comp_inv] using
          composition_embedding_lt_of_index_lt cu hi' (cu.invEmbedding _) (cu.invEmbedding _)
      refine lt_of_le_of_ne (composition_index_mono cv (φ.strictMono hxlt).le) fun heq ↦ ?_
      have hidx_eq : cu.index (rep i₁) = cu.index (rep i₂) := (hφ (rep i₁) (rep i₂)).mpr heq
      rw [hrep_spec i₁, hrep_spec i₂] at hidx_eq; exact hi.ne hidx_eq
    have hblk : ∀ (i : Fin cu.length) (r : Fin (cu.blocksFun i)),
        cv.index (φ (cu.embedding i r)) = eFun i := fun i r ↦
      (hφ (cu.embedding i r) (rep i)).mp ((cu.index_embedding i r).trans (hrep_spec i).symm)
    have hle_blocks : ∀ i : Fin cu.length, cu.blocksFun i ≤ cv.blocksFun (eFun i) := by
      intro i
      let ψ : Fin (cu.blocksFun i) → Fin (cv.blocksFun (eFun i)) := fun r ↦
        (cv.invEmbedding (φ (cu.embedding i r))).cast (by rw [hblk i r])
      have hcard := Fintype.card_le_of_injective ψ fun r₁ r₂ hr ↦ by
        have hval : (cv.invEmbedding (φ (cu.embedding i r₁)) : ℕ) =
            (cv.invEmbedding (φ (cu.embedding i r₂)) : ℕ) := congrArg Fin.val hr
        have hemp : φ (cu.embedding i r₁) = φ (cu.embedding i r₂) := by
          apply Fin.ext
          have h1 := congrArg Fin.val (cv.embedding_comp_inv (φ (cu.embedding i r₁)))
          have h2 := congrArg Fin.val (cv.embedding_comp_inv (φ (cu.embedding i r₂)))
          have hi1 : (cv.index (φ (cu.embedding i r₁)) : ℕ) = eFun i := congrArg Fin.val (hblk i r₁)
          have hi2 : (cv.index (φ (cu.embedding i r₂)) : ℕ) = eFun i := congrArg Fin.val (hblk i r₂)
          rw [cv.coe_embedding, hi1] at h1; rw [cv.coe_embedding, hi2] at h2; omega
        exact (cu.embedding i).injective (φ.injective hemp)
      simpa only [Fintype.card_fin] using hcard
    rw [le_iff_exists_orderEmbedding]
    let e0 : Fin u.length ↪o Fin v.length :=
      (Fin.castOrderIso (length_toComposition u).symm).toOrderEmbedding.trans
        ((OrderEmbedding.ofStrictMono eFun he_mono).trans
          (Fin.castOrderIso (length_toComposition v)).toOrderEmbedding)
    refine ⟨e0, fun i ↦ ?_⟩; change (u.part i : ℕ) ≤ (v.part (e0 i) : ℕ)
    have h := hle_blocks (i.cast (length_toComposition u).symm)
    rw [blocksFun_toComposition, blocksFun_toComposition, Fin.cast_cast, Fin.cast_eq_self] at h
    exact h

theorem permPattern_toLayeredPerm_iff {u v : PosComposition} :
    u ≤ v ↔
      ∃ φ : Fin u.size ↪o Fin v.size,
        ∀ x y : Fin u.size,
          toLayeredPerm v (φ x) < toLayeredPerm v (φ y) ↔
            toLayeredPerm u x < toLayeredPerm u y := by
  rw [le_iff_exists_partition_embedding]
  refine exists_congr fun φ ↦ ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · have h1 := toLayeredPerm_lt_iff hxy; have h2 := toLayeredPerm_lt_iff (φ.strictMono hxy)
      have hne1 : toLayeredPerm u x ≠ toLayeredPerm u y := (toLayeredPerm u).injective.ne hxy.ne
      have hne2 : toLayeredPerm v (φ x) ≠ toLayeredPerm v (φ y) :=
        (toLayeredPerm v).injective.ne (φ.strictMono hxy).ne
      have hidx := h x y
      rcases lt_or_gt_of_ne hne1 with hu | hu <;> rcases lt_or_gt_of_ne hne2 with hv | hv <;>
        simp_all [lt_asymm]
    · simp
    · rw [toLayeredPerm_lt_iff hyx, toLayeredPerm_lt_iff (φ.strictMono hyx),
        eq_comm (a := u.toComposition.index y), eq_comm (a := v.toComposition.index (φ y)), h x y]
  · rcases lt_trichotomy x y with hxy | rfl | hyx
    · rw [← toLayeredPerm_lt_iff hxy, ← toLayeredPerm_lt_iff (φ.strictMono hxy), h y x]
    · simp
    · rw [eq_comm (a := u.toComposition.index x), eq_comm (a := v.toComposition.index (φ x)),
        ← toLayeredPerm_lt_iff hyx, ← toLayeredPerm_lt_iff (φ.strictMono hyx), h x y]

private lemma le_of_toLayeredPerm_eq {u v : PosComposition} (hsz : u.size = v.size)
    (h : Equiv.permCongr (finCongr hsz) (toLayeredPerm u) = toLayeredPerm v) : u ≤ v := by
  let φ : Fin u.size ↪o Fin v.size :=
    OrderEmbedding.ofStrictMono (fun x ↦ x.cast hsz) fun _ _ hlt ↦ hlt
  have hperm : ∀ x : Fin u.size, toLayeredPerm v (φ x) = φ (toLayeredPerm u x) := by
    intro x; have hx := Equiv.Perm.ext_iff.mp h (x.cast hsz); rw [Equiv.permCongr_apply] at hx
    have hcast : (finCongr hsz).symm (x.cast hsz) = x := Fin.ext rfl
    rw [hcast] at hx; exact hx.symm
  rw [permPattern_toLayeredPerm_iff]; exact ⟨φ, fun x y ↦ by rw [hperm x, hperm y, φ.lt_iff_lt]⟩

theorem toLayeredPerm_injective {u v : PosComposition} (hsz : u.size = v.size)
    (h : Equiv.permCongr (finCongr hsz) (toLayeredPerm u) = toLayeredPerm v) : u = v := by
  have hsymm : Equiv.permCongr (finCongr hsz.symm) (toLayeredPerm v) = toLayeredPerm u := by
    rw [← h]; ext x; simp [Equiv.permCongr_apply]
  exact le_antisymm (le_of_toLayeredPerm_eq hsz h) (le_of_toLayeredPerm_eq hsz.symm hsymm)

theorem toLayeredPerm_fiber_injective (n : ℕ) :
    Function.Injective fun u : { u : PosComposition // u.size = n } ↦
      Equiv.permCongr (finCongr u.property) (toLayeredPerm u.val) := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩ h; have hsz : u.size = v.size := hu.trans hv.symm
  have h' : Equiv.permCongr (finCongr hsz) (toLayeredPerm u) = toLayeredPerm v := by
    ext x; have hx := Equiv.Perm.ext_iff.mp h (x.cast hv)
    simpa [Equiv.permCongr_apply, Fin.ext_iff] using hx
  exact Subtype.ext (toLayeredPerm_injective hsz h')

@[simp, grind =] theorem reverse_le_reverse_iff {u v : PosComposition} :
    u.reverse ≤ v.reverse ↔ u ≤ v := Order.dominatedSubword_reverse_iff

@[simp, grind =] theorem reverse_lt_reverse_iff {u v : PosComposition} :
    u.reverse < v.reverse ↔ u < v := by simp only [lt_iff_le_not_ge, reverse_le_reverse_iff]

/-- Reversal as an order automorphism of `PosComposition`. -/
def reverseOrderIso : PosComposition ≃o PosComposition where
  toFun := reverse; invFun := reverse
  left_inv := reverse_reverse; right_inv := reverse_reverse
  map_rel_iff' := reverse_le_reverse_iff

theorem ones_le (u : PosComposition) : ones (Nat.toPNat u.length u.length_pos) ≤ u := by
  rw [le_iff_exists_orderEmbedding]
  refine ⟨(Fin.castOrderIso (length_ones _)).toOrderEmbedding, fun i ↦ ?_⟩
  rw [part_ones (Nat.toPNat u.length u.length_pos)]; exact (u.part _).pos

end PartialOrderAndEmbeddings

/-! ### 4. One-Element Extensions (`OneInsertion`) -/

section OneInsertions

/-- An elementary size-1 upward move from `v : PosComposition`. -/
inductive OneInsertion (v : PosComposition) : Type
  /-- Increment the `i`-th part of `v` by `1`. -/
  | incPart (i : Fin v.length) : OneInsertion v
  /-- Insert a new part equal to `1` at position `gap`. -/
  | insertOne (gap : Fin (v.length + 1)) : OneInsertion v
  deriving DecidableEq

/-- Apply a `OneInsertion v` to produce a positive composition of size `v.size + 1`. -/
def applyInsertion (v : PosComposition) : OneInsertion v → PosComposition
  | .incPart i =>
    { blocks := v.blocks.set i (v.part i + 1)
      nonempty := by rw [← List.length_pos_iff, List.length_set]; exact v.length_pos }
  | .insertOne gap =>
    { blocks := v.blocks.insertIdx gap 1
      nonempty := by
        rw [← List.length_pos_iff,
          List.length_insertIdx_of_le_length (Nat.lt_succ_iff.mp gap.isLt)]
        exact Nat.succ_pos _ }

@[simp, grind =] theorem blocks_applyInsertion_incPart (v : PosComposition) (i : Fin v.length) :
    (v.applyInsertion (.incPart i)).blocks = v.blocks.set i (v.part i + 1) := rfl

@[simp, grind =] theorem blocks_applyInsertion_insertOne (v : PosComposition)
    (gap : Fin (v.length + 1)) :
    (v.applyInsertion (.insertOne gap)).blocks = v.blocks.insertIdx gap 1 := rfl

@[simp, grind =] theorem length_applyInsertion_incPart (v : PosComposition) (i : Fin v.length) :
    (v.applyInsertion (.incPart i)).length = v.length := List.length_set

@[simp, grind =] theorem length_applyInsertion_insertOne (v : PosComposition)
    (gap : Fin (v.length + 1)) :
    (v.applyInsertion (.insertOne gap)).length = v.length + 1 :=
  List.length_insertIdx_of_le_length (Nat.lt_succ_iff.mp gap.isLt) 1

private lemma sum_val_set_add_one :
    ∀ (l : List ℕ+) (i : ℕ) (hi : i < l.length),
      ((l.set i (l[i] + 1)).map PNat.val).sum = (l.map PNat.val).sum + 1
  | _ :: _, 0, _ => by
    simp only [List.set_cons_zero, List.map_cons, List.sum_cons, List.getElem_cons_zero,
      PNat.add_coe, PNat.one_coe]; omega
  | _ :: t, i + 1, hi => by
    simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getElem_cons_succ]
    rw [sum_val_set_add_one t i (by simpa using hi)]; omega

private lemma sum_val_insertIdx_one :
    ∀ (l : List ℕ+) (g : ℕ) (_ : g ≤ l.length),
      ((l.insertIdx g 1).map PNat.val).sum = (l.map PNat.val).sum + 1
  | _, 0, _ => by simp only [List.insertIdx_zero, List.map_cons, List.sum_cons, PNat.one_coe]; omega
  | _ :: t, g + 1, hg => by
    simp only [List.insertIdx_succ_cons, List.map_cons, List.sum_cons]
    rw [sum_val_insertIdx_one t g (by simpa using hg)]; omega

@[simp, grind =] theorem size_applyInsertion (v : PosComposition) (ins : OneInsertion v) :
    (v.applyInsertion ins).size = v.size + 1 := by
  cases ins with
  | incPart i =>
    rw [size_def, blocks_applyInsertion_incPart, part_def, size_def]
    exact sum_val_set_add_one v.blocks i.val i.isLt
  | insertOne gap =>
    rw [size_def, blocks_applyInsertion_insertOne, size_def]
    exact sum_val_insertIdx_one v.blocks gap.val (Nat.lt_succ_iff.mp gap.isLt)

private lemma dominatedSubword_set_add_one :
    ∀ (l : List ℕ+) (i : ℕ) (hi : i < l.length),
      Order.DominatedSubword (· ≤ ·) l (l.set i (l[i] + 1))
  | a :: t, 0, _ => by
    simp only [List.set_cons_zero, List.getElem_cons_zero]
    exact .cons₂ (Nat.le_succ a) (Order.DominatedSubword.refl t)
  | _ :: t, i + 1, hi => by
    simp only [List.set_cons_succ, List.getElem_cons_succ]
    exact .cons₂ le_rfl (dominatedSubword_set_add_one t i (by simpa using hi))

theorem lt_applyInsertion (v : PosComposition) (ins : OneInsertion v) :
    v < v.applyInsertion ins := by
  rw [lt_iff_le_and_size_lt, size_applyInsertion]; refine ⟨?_, Nat.lt_succ_self _⟩
  cases ins with
  | incPart i =>
    rw [le_iff, blocks_applyInsertion_incPart, part_def]
    exact dominatedSubword_set_add_one v.blocks i.val i.isLt
  | insertOne gap =>
    rw [le_iff, blocks_applyInsertion_insertOne]
    exact (List.sublist_insertIdx v.blocks gap.val 1).dominatedSubword

private lemma exists_oneInsertion_list :
    ∀ (l₁ l₂ : List ℕ+), l₁ ≠ [] → Order.DominatedSubword (· ≤ ·) l₁ l₂ → l₁ ≠ l₂ →
      (∃ i : Fin l₁.length, Order.DominatedSubword (· ≤ ·) (l₁.set i (l₁[i] + 1)) l₂) ∨
      (∃ g : Fin (l₁.length + 1), Order.DominatedSubword (· ≤ ·) (l₁.insertIdx g 1) l₂)
  | _, _, hl₁, .nil, _ => absurd rfl hl₁
  | _, b :: _, _, .cons_right _ h', _ => by
    refine Or.inr ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
    have h1b : (1 : ℕ+) ≤ b := Nat.succ_le_of_lt b.pos
    simpa only [Fin.val_zero, List.insertIdx_zero] using Order.DominatedSubword.cons₂ h1b h'
  | a :: u', b :: v', _, .cons₂ hab h', hne => by
    by_cases hab_lt : a < b
    · refine Or.inl ⟨⟨0, Nat.succ_pos _⟩, ?_⟩
      simpa only [Fin.val_zero, Fin.getElem_fin, List.set_cons_zero, List.getElem_cons_zero] using
        Order.DominatedSubword.cons₂ (PNat.add_one_le_iff.mpr hab_lt) h'
    · obtain rfl : a = b := le_antisymm hab (le_of_not_gt hab_lt)
      have hu'_ne : u' ≠ v' := fun h ↦ hne (congrArg (a :: ·) h)
      by_cases hu'_nil : u' = []
      · subst hu'_nil; rcases List.exists_cons_of_ne_nil hu'_ne.symm with ⟨c, v'', rfl⟩
        refine Or.inr ⟨⟨1, by simp⟩, ?_⟩; have h1c : (1 : ℕ+) ≤ c := Nat.succ_le_of_lt c.pos
        simp only [List.insertIdx_succ_cons, List.insertIdx_zero]
        exact .cons₂ le_rfl (.cons₂ h1c (Order.dominatedSubword_nil_left _ v''))
      · rcases exists_oneInsertion_list u' v' hu'_nil h' hu'_ne with ⟨i, hi⟩ | ⟨g, hg⟩
        · refine Or.inl ⟨i.succ, ?_⟩
          simpa only [Fin.val_succ, Fin.getElem_fin, List.set_cons_succ, List.getElem_cons_succ]
            using Order.DominatedSubword.cons₂ le_rfl hi
        · refine Or.inr ⟨g.succ, ?_⟩
          simpa only [Fin.val_succ, List.insertIdx_succ_cons] using
            Order.DominatedSubword.cons₂ le_rfl hg

theorem lt_iff_exists_oneInsertion_le {u v : PosComposition} :
    u < v ↔ ∃ ins : OneInsertion u, u.applyInsertion ins ≤ v := by
  constructor
  · intro huv; have hne : u.blocks ≠ v.blocks := fun h ↦ huv.ne (PosComposition.ext h)
    rcases exists_oneInsertion_list u.blocks v.blocks u.nonempty huv.le hne with
      ⟨i, hi⟩ | ⟨g, hg⟩
    · exact ⟨.incPart i, hi⟩
    · exact ⟨.insertOne g, hg⟩
  · rintro ⟨ins, hins⟩; exact lt_of_lt_of_le (lt_applyInsertion u ins) hins

theorem lt_iff_exists_size_eq_add_one_and_lt {u v : PosComposition} :
    u < v ↔ ∃ w : PosComposition, w.size = u.size + 1 ∧ u < w ∧ w ≤ v := by
  rw [lt_iff_exists_oneInsertion_le]
  refine ⟨fun ⟨ins, hins⟩ ↦ ⟨u.applyInsertion ins, size_applyInsertion u ins,
    lt_applyInsertion u ins, hins⟩, fun ⟨w, _, huw, hwv⟩ ↦ ?_⟩
  obtain ⟨ins, hins⟩ := lt_iff_exists_oneInsertion_le.mp huw; exact ⟨ins, le_trans hins hwv⟩

theorem covBy_iff_lt_and_size_eq_add_one {u v : PosComposition} :
    u ⋖ v ↔ u < v ∧ v.size = u.size + 1 := by
  constructor
  · intro hcov; refine ⟨hcov.lt, ?_⟩
    obtain ⟨w, hw_sz, huw, hwv⟩ := lt_iff_exists_size_eq_add_one_and_lt.mp hcov.lt
    rcases hwv.eq_or_lt with rfl | hlt
    · exact hw_sz
    · exact absurd hlt (hcov.2 huw)
  · rintro ⟨huv, hsz⟩; refine ⟨huv, fun w huw hwv ↦ ?_⟩
    have h1 := size_lt_of_lt huw; have h2 := size_lt_of_lt hwv; omega

theorem covBy_iff_exists_applyInsertion {u v : PosComposition} :
    u ⋖ v ↔ ∃ ins : OneInsertion u, v = u.applyInsertion ins := by
  constructor
  · intro hcov; obtain ⟨ins, hins⟩ := lt_iff_exists_oneInsertion_le.mp hcov.lt
    rcases hins.eq_or_lt with heq | hlt
    · exact ⟨ins, heq.symm⟩
    · exact absurd hlt (hcov.2 (lt_applyInsertion u ins))
  · rintro ⟨ins, rfl⟩
    exact covBy_iff_lt_and_size_eq_add_one.mpr
      ⟨lt_applyInsertion u ins, size_applyInsertion u ins⟩

end OneInsertions

/-! ### 5. Subcompositions, Supports, Occurrence Counts, and Covers -/

section SupportsAndOccurrences

/-- The subcomposition `v.subcomp X hX` formed by the parts of `v` at indices in `X`. -/
def subcomp (v : PosComposition) (X : Finset (Fin v.length)) (hX : X.Nonempty) :
    PosComposition where
  blocks := (Finset.sort X (· ≤ ·)).map v.part
  nonempty := by
    intro h; have hc := congrArg List.length h
    rw [List.length_map, Finset.length_sort, List.length_nil, Finset.card_eq_zero] at hc
    exact hX.ne_empty hc

lemma subcomp_def (v : PosComposition) (X : Finset (Fin v.length)) (hX : X.Nonempty) :
    v.subcomp X hX =
      ⟨(Finset.sort X (· ≤ ·)).map v.part, by
        intro h; have hc := congrArg List.length h
        rw [List.length_map, Finset.length_sort, List.length_nil, Finset.card_eq_zero] at hc
        exact hX.ne_empty hc⟩ := rfl

@[simp, grind =] theorem blocks_subcomp (v : PosComposition) (X : Finset (Fin v.length))
    (hX : X.Nonempty) : (v.subcomp X hX).blocks = (Finset.sort X (· ≤ ·)).map v.part := rfl

@[simp, grind =] theorem length_subcomp (v : PosComposition) (X : Finset (Fin v.length))
    (hX : X.Nonempty) : (v.subcomp X hX).length = X.card := by
  rw [length, blocks_subcomp, List.length_map, Finset.length_sort]

@[simp, grind =] theorem size_subcomp (v : PosComposition) (X : Finset (Fin v.length))
    (hX : X.Nonempty) : (v.subcomp X hX).size = ∑ i ∈ X, (v.part i : ℕ) := by
  rw [size_def, blocks_subcomp, List.map_map, ← Multiset.sum_coe, ← Multiset.map_coe, X.sort_eq]
  rfl

theorem part_subcomp (v : PosComposition) (X : Finset (Fin v.length)) (hX : X.Nonempty)
    {k : ℕ} (hk : X.card = k) (i : Fin k) :
    (v.subcomp X hX).part (i.cast (hk.symm.trans (length_subcomp v X hX).symm)) =
      v.part (X.orderEmbOfFin hk i) := by
  change ((Finset.sort X (· ≤ ·)).map v.part)[(i.cast _).val] = v.part (X.orderEmbOfFin hk i)
  rw [List.getElem_map]; simp only [Fin.val_cast, Finset.orderEmbOfFin_apply]; rfl

theorem subcomp_le (v : PosComposition) (X : Finset (Fin v.length)) (hX : X.Nonempty) :
    v.subcomp X hX ≤ v := by
  rw [le_iff_exists_orderEmbedding]
  refine ⟨(Fin.castOrderIso (length_subcomp v X hX)).toOrderEmbedding.trans
    (X.orderEmbOfFin rfl), fun i ↦ ?_⟩
  have h := part_subcomp v X hX rfl (i.cast (length_subcomp v X hX))
  simpa only [Fin.cast_cast, Fin.cast_eq_self, RelEmbedding.coe_trans, Function.comp_apply,
    OrderIso.coe_toOrderEmbedding, Fin.castOrderIso_apply] using le_of_eq h

theorem subcomp_univ (v : PosComposition) :
    v.subcomp Finset.univ ⟨⟨0, v.length_pos⟩, Finset.mem_univ _⟩ = v := by
  apply PosComposition.ext
  change (Finset.sort (Finset.univ : Finset (Fin v.length)) (· ≤ ·)).map v.part = v.blocks
  rw [Fin.sort_univ, ← List.ofFn_eq_map]; exact ofFn_part v

/-- The support `supp u v` of `u` in `v`. -/
def supp (u v : PosComposition) : Finset (Finset (Fin v.length)) :=
  ((Finset.univ : Finset (Fin v.length)).powersetCard u.length).filter
    fun X ↦ Order.DominatedSubword (· ≤ ·) u.blocks ((Finset.sort X (· ≤ ·)).map v.part)

lemma supp_def (u v : PosComposition) :
    supp u v =
      ((Finset.univ : Finset (Fin v.length)).powersetCard u.length).filter
        fun X ↦ Order.DominatedSubword (· ≤ ·) u.blocks ((Finset.sort X (· ≤ ·)).map v.part) := rfl

theorem mem_supp_iff {u v : PosComposition} {X : Finset (Fin v.length)} :
    X ∈ supp u v ↔ ∃ hX : X.Nonempty, X.card = u.length ∧ u ≤ v.subcomp X hX := by
  rw [supp, Finset.mem_filter, Finset.mem_powersetCard]
  simp only [Finset.subset_univ, true_and, le_iff, blocks_subcomp]
  exact ⟨fun ⟨hc, hsub⟩ ↦ ⟨Finset.card_pos.mp (hc ▸ u.length_pos), hc, hsub⟩,
    fun ⟨_, hc, hsub⟩ ↦ ⟨hc, hsub⟩⟩

theorem card_eq_of_mem_supp {u v : PosComposition} {X : Finset (Fin v.length)}
    (hX : X ∈ supp u v) : X.card = u.length := (mem_supp_iff.mp hX).2.1

theorem mem_supp_iff_orderEmbedding {u v : PosComposition} {X : Finset (Fin v.length)} :
    X ∈ supp u v ↔
      ∃ e : Fin u.length ↪o Fin v.length,
        Finset.univ.map e.toEmbedding = X ∧ ∀ i : Fin u.length, u.part i ≤ v.part (e i) := by
  constructor
  · intro hX; rcases mem_supp_iff.mp hX with ⟨_, hcard, hle⟩
    refine ⟨X.orderEmbOfFin hcard, Finset.map_orderEmbOfFin_univ X hcard, fun i ↦ ?_⟩
    have hlen1 : ((Finset.sort X (· ≤ ·)).map v.part).length ≤ u.blocks.length := by
      rw [List.length_map, Finset.length_sort, hcard]; rfl
    have hlen2 : i.val < ((Finset.sort X (· ≤ ·)).map v.part).length := by
      rw [List.length_map, Finset.length_sort, hcard]; exact i.isLt
    have hf2 := Order.DominatedSubword.forall₂_of_length_le hle hlen1
    have hi := (List.forall₂_iff_get.mp hf2).2 i.val i.isLt hlen2
    simpa [part, Finset.orderEmbOfFin_apply] using hi
  · rintro ⟨e, rfl, hle⟩
    rw [supp, Finset.mem_filter, Finset.mem_powersetCard]
    refine ⟨⟨Finset.subset_univ _, by simp⟩, ?_⟩
    have hmono : StrictMonoOn e (Finset.univ : Finset (Fin u.length)) := e.strictMono.strictMonoOn _
    have hsort : Finset.sort (Finset.univ.map e.toEmbedding) (· ≤ ·) =
        (List.finRange u.length).map e := by rw [← hmono.map_finsetSort, Fin.sort_univ]; rfl
    rw [hsort, List.map_map, ← ofFn_part u, List.ofFn_eq_map]
    refine List.Forall₂.dominatedSubword (List.forall₂_map_left_iff.mpr ?_)
    rw [List.forall₂_map_right_iff, List.forall₂_same]; exact fun i _ ↦ hle i

theorem supp_eq_empty_of_length_lt {u v : PosComposition} (h : v.length < u.length) :
    supp u v = ∅ := by
  rw [supp, Finset.powersetCard_eq_empty.mpr (by simpa using h), Finset.filter_empty]

@[simp] theorem supp_self (u : PosComposition) : supp u u = {Finset.univ} := by
  ext X; rw [mem_supp_iff, Finset.mem_singleton]
  refine ⟨fun ⟨_, hc, _⟩ ↦ Finset.eq_univ_of_card X (by simpa using hc), fun h ↦ ?_⟩
  subst h; refine ⟨⟨⟨0, u.length_pos⟩, Finset.mem_univ _⟩, by simp, ?_⟩; rw [subcomp_univ]

/-- The occurrence count `occ u v` of `u` in `v`. -/
def occ (u v : PosComposition) : ℕ :=
  ∑ X ∈ (Finset.univ : Finset (Fin v.length)).powersetCard u.length,
    ((Finset.sort X (· ≤ ·)).zipWith (fun j (a : ℕ+) ↦ Nat.choose (v.part j : ℕ) (a : ℕ))
      u.blocks).prod

lemma occ_def (u v : PosComposition) :
    occ u v =
      ∑ X ∈ (Finset.univ : Finset (Fin v.length)).powersetCard u.length,
        ((Finset.sort X (· ≤ ·)).zipWith (fun j (a : ℕ+) ↦ Nat.choose (v.part j : ℕ) (a : ℕ))
          u.blocks).prod := rfl

private lemma dominatedSubword_of_zipWith_choose_pos {n : ℕ} (f : Fin n → ℕ+) :
    ∀ (l₁ : List (Fin n)) (l₂ : List ℕ+), l₁.length = l₂.length →
      0 < (l₁.zipWith (fun j (a : ℕ+) ↦ Nat.choose (f j : ℕ) (a : ℕ)) l₂).prod →
      Order.DominatedSubword (· ≤ ·) l₂ (l₁.map f)
  | [], [], _, _ => .nil
  | j :: l₁, a :: l₂, hlen, hpos => by
    simp only [List.zipWith, List.prod_cons, List.map_cons] at hpos ⊢
    have hchoose : 0 < Nat.choose (f j : ℕ) (a : ℕ) := (Nat.mul_pos_iff_of_pos_right
      (Nat.pos_of_ne_zero (fun h ↦ by simp [h] at hpos))).mp hpos
    have haj : (a : ℕ) ≤ (f j : ℕ) := by
      by_contra! hlt; rw [Nat.choose_eq_zero_of_lt hlt] at hchoose; exact lt_irrefl 0 hchoose
    exact .cons₂ haj (dominatedSubword_of_zipWith_choose_pos f l₁ l₂ (by simpa using hlen)
      ((Nat.mul_pos_iff_of_pos_left hchoose).mp hpos))

private lemma zipWith_choose_pos_of_dominatedSubword {n : ℕ} (f : Fin n → ℕ+) :
    ∀ (l₁ : List (Fin n)) (l₂ : List ℕ+), l₁.length = l₂.length →
      Order.DominatedSubword (· ≤ ·) l₂ (l₁.map f) →
      0 < (l₁.zipWith (fun j (a : ℕ+) ↦ Nat.choose (f j : ℕ) (a : ℕ)) l₂).prod
  | [], [], _, _ => by simp
  | j :: l₁, a :: l₂, hlen, hsub => by
    have hf2 := hsub.forall₂_of_length_le
      (by simp only [List.length_map, List.length_cons] at *; omega)
    cases hf2 with
    | cons haj hf2' =>
      simp only [List.zipWith, List.prod_cons]
      exact Nat.mul_pos (Nat.choose_pos haj)
        (zipWith_choose_pos_of_dominatedSubword f l₁ l₂ (by simpa using hlen) hf2'.dominatedSubword)

theorem occ_eq_sum_supp (u v : PosComposition) :
    occ u v =
      ∑ X ∈ supp u v,
        ((Finset.sort X (· ≤ ·)).zipWith (fun j (a : ℕ+) ↦ Nat.choose (v.part j : ℕ) (a : ℕ))
          u.blocks).prod := by
  rw [occ_def, supp]
  refine (Finset.sum_subset (Finset.filter_subset _ _) fun X hX hnot ↦ ?_).symm
  rw [Finset.mem_powersetCard] at hX; rw [Finset.mem_filter] at hnot; push Not at hnot
  have hnsub := hnot (Finset.mem_powersetCard.mpr ⟨hX.1, hX.2⟩)
  by_contra! hne
  have hlen : (Finset.sort X (· ≤ ·)).length = u.blocks.length := by
    rw [Finset.length_sort, hX.2]; rfl
  exact hnsub (dominatedSubword_of_zipWith_choose_pos v.part (Finset.sort X (· ≤ ·)) u.blocks
    hlen (Nat.pos_of_ne_zero hne))

private lemma zipWith_prod_eq_fin_prod {n : ℕ} (f : Fin n → ℕ+) :
    ∀ (k : ℕ) (e : Fin k ↪o Fin n) (l : List ℕ+) (hl : l.length = k),
      (((List.finRange k).map e).zipWith
          (fun j (a : ℕ+) ↦ Nat.choose (f j : ℕ) (a : ℕ)) l).prod =
        ∏ i : Fin k, Nat.choose (f (e i) : ℕ) (l[i.val]'(hl.symm ▸ i.isLt) : ℕ)
  | 0, _, [], _ => rfl
  | k + 1, e, a :: l, hl => by
    have hl' : l.length = k := by simpa using hl
    rw [List.finRange_succ, List.map_cons, List.zipWith, List.prod_cons, Fin.prod_univ_succ]
    congr 1; rw [List.map_map]
    exact zipWith_prod_eq_fin_prod f k
      ((OrderEmbedding.ofStrictMono Fin.succ fun _ _ h ↦ Nat.succ_lt_succ h).trans e) l hl'

theorem occ_eq_sum_supp_prod (u v : PosComposition) :
    occ u v =
      ∑ X ∈ (supp u v).attach,
        ∏ i : Fin u.length,
          Nat.choose (v.part (X.val.orderEmbOfFin (card_eq_of_mem_supp X.property) i) : ℕ)
            (u.part i : ℕ) := by
  rw [occ_eq_sum_supp, ← Finset.sum_attach (supp u v)]
  refine Finset.sum_congr rfl fun ⟨X, hX⟩ _ ↦ ?_
  have hc : X.card = u.length := card_eq_of_mem_supp hX
  rw [← Finset.listMap_orderEmbOfFin_finRange X hc]
  exact zipWith_prod_eq_fin_prod v.part u.length (X.orderEmbOfFin hc) u.blocks rfl

theorem occ_eq_zero_of_not_le {u v : PosComposition} (h : ¬ u ≤ v) : occ u v = 0 := by
  rw [occ_eq_sum_supp]; refine Finset.sum_eq_zero fun X hX ↦ ?_
  rcases mem_supp_iff.mp hX with ⟨hXne, _, hle⟩
  exact absurd (le_trans hle (subcomp_le v X hXne)) h

theorem occ_pos_iff_le {u v : PosComposition} : 0 < occ u v ↔ u ≤ v := by
  constructor
  · intro hpos; by_contra hnot; rw [occ_eq_zero_of_not_le hnot] at hpos; exact lt_irrefl 0 hpos
  · intro huv; rcases le_iff_exists_orderEmbedding.mp huv with ⟨e, he⟩
    let X : Finset (Fin v.length) := Finset.univ.map e.toEmbedding
    have hX : X ∈ supp u v := mem_supp_iff_orderEmbedding.mpr ⟨e, rfl, he⟩
    rw [supp] at hX
    have hX_pow : X ∈ (Finset.univ : Finset (Fin v.length)).powersetCard u.length :=
      (Finset.mem_filter.mp hX).1
    have hlen : (Finset.sort X (· ≤ ·)).length = u.blocks.length := by
      rw [Finset.length_sort, Finset.card_map, Finset.card_univ, Fintype.card_fin]; rfl
    have hterm : 0 <
        ((Finset.sort X (· ≤ ·)).zipWith (fun j (a : ℕ+) ↦ Nat.choose (v.part j : ℕ) (a : ℕ))
          u.blocks).prod :=
      zipWith_choose_pos_of_dominatedSubword v.part (Finset.sort X (· ≤ ·)) u.blocks
        hlen (Finset.mem_filter.mp hX).2
    rw [occ_def]
    exact lt_of_lt_of_le hterm
      (Finset.single_le_sum (f := fun Y : Finset (Fin v.length) ↦
        ((Finset.sort Y (· ≤ ·)).zipWith (fun j (a : ℕ+) ↦ Nat.choose (v.part j : ℕ) (a : ℕ))
          u.blocks).prod) (fun _ _ ↦ Nat.zero_le _) hX_pow)

@[simp] theorem occ_self (u : PosComposition) : occ u u = 1 := by
  rw [occ_eq_sum_supp, supp_self, Finset.sum_singleton, Fin.sort_univ]
  have h := zipWith_prod_eq_fin_prod u.part u.length (RelEmbedding.refl (· ≤ ·)) u.blocks rfl
  have hmap : (List.finRange u.length).map
      (RelEmbedding.refl (· ≤ · : Fin u.length → Fin u.length → Prop)) =
      List.finRange u.length := List.map_id _
  rw [hmap] at h; rw [h]; exact Finset.prod_eq_one fun i _ ↦ Nat.choose_self _

private lemma zipWith_choose_prod_le {n₁ n₂ : ℕ} (f₁ : Fin n₁ → ℕ+) (f₂ : Fin n₂ → ℕ+)
    (e : Fin n₁ → Fin n₂) (he : ∀ j, (f₁ j : ℕ) ≤ f₂ (e j)) :
    ∀ (l₁ : List (Fin n₁)) (l₂ : List ℕ+),
      (l₁.zipWith (fun j (a : ℕ+) ↦ Nat.choose (f₁ j : ℕ) (a : ℕ)) l₂).prod ≤
        ((l₁.map e).zipWith (fun j (a : ℕ+) ↦ Nat.choose (f₂ j : ℕ) (a : ℕ)) l₂).prod
  | [], _ => by simp
  | _ :: _, [] => by simp
  | j :: l₁, a :: l₂ => by
    simp only [List.zipWith, List.prod_cons, List.map_cons]
    exact Nat.mul_le_mul (Nat.choose_le_choose _ (he j))
      (zipWith_choose_prod_le f₁ f₂ e he l₁ l₂)

theorem occ_mono {u v₁ v₂ : PosComposition} (h : v₁ ≤ v₂) : occ u v₁ ≤ occ u v₂ := by
  rcases le_iff_exists_orderEmbedding.mp h with ⟨e, he⟩
  let F : Finset (Fin v₁.length) ↪ Finset (Fin v₂.length) :=
    ⟨Finset.map e.toEmbedding, Finset.map_injective e.toEmbedding⟩
  have hsub : ((Finset.univ : Finset (Fin v₁.length)).powersetCard u.length).map F ⊆
      (Finset.univ : Finset (Fin v₂.length)).powersetCard u.length := by
    intro Y hY; rcases Finset.mem_map.mp hY with ⟨X, hX, rfl⟩
    rw [Finset.mem_powersetCard] at hX ⊢; exact ⟨Finset.subset_univ _, by simp [F, hX.2]⟩
  rw [occ_def, occ_def]
  refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
  rw [Finset.sum_map]
  refine Finset.sum_le_sum fun X _ ↦ ?_
  have hsort : Finset.sort (F X) (· ≤ ·) = (Finset.sort X (· ≤ ·)).map e :=
    ((e.strictMono.strictMonoOn X).map_finsetSort).symm
  simp only [F, Function.Embedding.coeFn_mk] at hsort ⊢; rw [hsort]
  exact zipWith_choose_prod_le v₁.part v₂.part e he (Finset.sort X (· ≤ ·)) u.blocks

theorem monotone_occ (u : PosComposition) : Monotone (occ u) := fun _ _ h ↦ occ_mono h

private lemma zipWith_append_singleton {α β γ : Type*} (f : α → β → γ) :
    ∀ (l₁ : List α) (l₂ : List β) (a : α) (b : β), l₁.length = l₂.length →
      (l₁ ++ [a]).zipWith f (l₂ ++ [b]) = l₁.zipWith f l₂ ++ [f a b]
  | [], [], _, _, _ => rfl
  | x :: l₁, y :: l₂, a, b, h => by
    simp only [List.cons_append, List.zipWith]
    exact congrArg (f x y :: ·) (zipWith_append_singleton f l₁ l₂ a b (by simpa using h))

private lemma zipWith_reverse {α β γ : Type*} (f : α → β → γ) :
    ∀ (l₁ : List α) (l₂ : List β), l₁.length = l₂.length →
      l₁.reverse.zipWith f l₂.reverse = (l₁.zipWith f l₂).reverse
  | [], [], _ => rfl
  | x :: l₁, y :: l₂, h => by
    simp only [List.reverse_cons, List.zipWith]
    rw [zipWith_append_singleton f l₁.reverse l₂.reverse x y (by simpa using h),
      zipWith_reverse f l₁ l₂ (by simpa using h)]

private lemma rev_map_sort {n : ℕ} (X : Finset (Fin n)) :
    Finset.sort (X.map Fin.revPerm.toEmbedding) (· ≤ ·) =
      (Finset.sort X (· ≤ ·)).reverse.map Fin.rev := by
  have hnodup : (Finset.sort X (· ≤ ·)).reverse.Nodup := List.nodup_reverse.mpr (X.sort_nodup _)
  have hge : Finset.sort X (· ≥ ·) = (Finset.sort X (· ≤ ·)).reverse := by
    have h1 := (List.toFinset_sort (· ≥ ·) hnodup).mpr
      (List.pairwise_reverse.mpr (X.pairwise_sort _))
    simpa [List.toFinset_reverse] using h1
  have hmap : (Finset.sort X (· ≥ ·)).map Fin.revPerm.toEmbedding =
      Finset.sort (X.map Fin.revPerm.toEmbedding) (· ≤ ·) :=
    Finset.map_sort Fin.revPerm.toEmbedding X (· ≥ ·) (· ≤ ·) fun a _ b _ ↦ Fin.rev_le_rev.symm
  exact hmap.symm.trans (congrArg (List.map Fin.rev) hge)

theorem occ_reverse (u v : PosComposition) : occ u.reverse v.reverse = occ u v := by
  let e : Fin v.length ≃ Fin v.reverse.length :=
    Fin.revPerm.trans (finCongr (length_reverse v).symm)
  rw [occ_def, occ_def]
  refine (Finset.sum_bij (fun X _ ↦ X.map e.toEmbedding) (fun X hX ↦ ?_)
    (fun X₁ _ X₂ _ h ↦ Finset.map_injective e.toEmbedding h) (fun Y hY ↦ ?_)
    fun X hX ↦ ?_).symm
  · rw [Finset.mem_powersetCard] at hX ⊢; exact ⟨Finset.subset_univ _, by simp [hX.2]⟩
  · refine ⟨Y.map e.symm.toEmbedding, ?_, by ext j; simp [Finset.map_map]⟩
    rw [Finset.mem_powersetCard] at hY ⊢; exact ⟨Finset.subset_univ _, by simp [hY.2]⟩
  · rw [Finset.mem_powersetCard] at hX
    have hsort : Finset.sort (X.map e.toEmbedding) (· ≤ ·) =
        ((Finset.sort X (· ≤ ·)).reverse.map Fin.rev).map (finCongr (length_reverse v).symm) := by
      have h1 : X.map e.toEmbedding =
          (X.map Fin.revPerm.toEmbedding).map (finCongr (length_reverse v).symm).toEmbedding := by
        ext j; simp [e, Finset.map_map, Function.comp_apply]
      have hmono : StrictMonoOn (finCongr (length_reverse v).symm).toEmbedding
          (X.map Fin.revPerm.toEmbedding : Set (Fin v.length)) := fun _ _ _ _ hlt ↦ hlt
      rw [h1, ← hmono.map_finsetSort, rev_map_sort]; rfl
    rw [hsort, blocks_reverse, List.zipWith_map_left, List.zipWith_map_left]
    have hpart : ∀ (j : Fin v.length) (a : ℕ+),
        Nat.choose (v.reverse.part ((finCongr (length_reverse v).symm) j.rev) : ℕ) (a : ℕ) =
          Nat.choose (v.part j : ℕ) (a : ℕ) := by
      intro j a
      have hp : v.reverse.part ((finCongr (length_reverse v).symm) j.rev) = v.part j := by
        rw [part_reverse]; congr 1; ext; simp [Fin.val_rev]; omega
      rw [hp]
    have hzw : ((Finset.sort X (· ≤ ·)).reverse.zipWith (fun j (a : ℕ+) ↦
          Nat.choose (v.reverse.part ((finCongr (length_reverse v).symm) j.rev) : ℕ) (a : ℕ))
          u.blocks.reverse) =
        ((Finset.sort X (· ≤ ·)).reverse.zipWith
          (fun j (a : ℕ+) ↦ Nat.choose (v.part j : ℕ) (a : ℕ)) u.blocks.reverse) := by
      congr 1; funext j a; exact hpart j a
    have hlen : (Finset.sort X (· ≤ ·)).length = u.blocks.length := by
      rw [Finset.length_sort, hX.2]; rfl
    rw [hzw, zipWith_reverse _ (Finset.sort X (· ≤ ·)) u.blocks hlen, List.prod_reverse]

/-- A composition `v` is covered by `u` when every block index belongs to a support of `u`. -/
def IsCovered (u v : PosComposition) : Prop :=
  ∀ j : Fin v.length, ∃ X ∈ supp u v, j ∈ X

lemma isCovered_def (u v : PosComposition) :
    IsCovered u v ↔ ∀ j : Fin v.length, ∃ X ∈ supp u v, j ∈ X := Iff.rfl

/-- Computable decidability of `IsCovered`. -/
instance instDecidableIsCovered (u v : PosComposition) : Decidable (IsCovered u v) :=
  inferInstanceAs (Decidable (∀ j : Fin v.length, ∃ X ∈ supp u v, j ∈ X))

theorem isCovered_iff_biUnion {u v : PosComposition} :
    IsCovered u v ↔ (supp u v).biUnion id = Finset.univ := by simp [IsCovered, Finset.ext_iff]

theorem isCovered_self (u : PosComposition) : IsCovered u u := by
  rw [isCovered_iff_biUnion, supp_self]; ext j; simp

theorem le_of_isCovered {u v : PosComposition} (h : IsCovered u v) : u ≤ v := by
  obtain ⟨X, hX, _⟩ := h ⟨0, v.length_pos⟩
  rcases mem_supp_iff.mp hX with ⟨hXne, _, hle⟩
  exact le_trans hle (subcomp_le v X hXne)

private lemma mem_supp_reverse_map {u v : PosComposition} {X : Finset (Fin v.length)}
    (hX : X ∈ supp u v) :
    X.map (Fin.revPerm.trans (finCongr (length_reverse v).symm)).toEmbedding ∈
      supp u.reverse v.reverse := by
  rcases mem_supp_iff_orderEmbedding.mp hX with ⟨f, rfl, hf⟩
  let e := Fin.revPerm.trans (finCongr (length_reverse v).symm)
  let revIdx : Fin u.reverse.length → Fin u.length := fun i ↦
    ⟨u.length - 1 - i.val, by have := i.isLt; simp at this; omega⟩
  let f' : Fin u.reverse.length ↪o Fin v.reverse.length :=
    OrderEmbedding.ofStrictMono (fun i ↦ e (f (revIdx i))) fun i₁ i₂ hlt ↦ by
      have hlt' : revIdx i₂ < revIdx i₁ := by
        simp only [revIdx, Fin.lt_def]; have := i₁.isLt; have := i₂.isLt; simp at *; omega
      have hf' := f.strictMono hlt'
      simp only [e, Equiv.trans_apply, Fin.revPerm_apply, finCongr_apply, Fin.lt_def,
        Fin.val_cast, Fin.val_rev]; omega
  refine mem_supp_iff_orderEmbedding.mpr ⟨f', ?_, fun i ↦ ?_⟩
  · ext y; simp only [Finset.mem_map, Finset.mem_univ, true_and, Equiv.coe_toEmbedding]
    refine ⟨fun ⟨i, hi⟩ ↦ ⟨f (revIdx i), ⟨_, rfl⟩, hi⟩, fun ⟨_, ⟨j, rfl⟩, hy⟩ ↦ ?_⟩
    refine ⟨⟨u.length - 1 - j.val, by simp; omega⟩, ?_⟩
    have hj : revIdx ⟨u.length - 1 - j.val, by simp; omega⟩ = j := Fin.ext (by simp [revIdx]; omega)
    change e (f (revIdx ⟨u.length - 1 - j.val, _⟩)) = y; rw [hj]; exact hy
  · rw [part_reverse]
    have hp : v.reverse.part (f' i) = v.part (f (revIdx i)) := by
      simp only [f', OrderEmbedding.coe_ofStrictMono, e, Equiv.trans_apply, Fin.revPerm_apply,
        finCongr_apply, part_reverse]
      congr 1; ext; simp [Fin.val_rev]; omega
    rw [hp]; exact hf (revIdx i)

private lemma isCovered_reverse_imp {u v : PosComposition} (h : IsCovered u v) :
    IsCovered u.reverse v.reverse := by
  let e : Fin v.length ≃ Fin v.reverse.length :=
    Fin.revPerm.trans (finCongr (length_reverse v).symm)
  intro j'; obtain ⟨X, hX, hjX⟩ := h (e.symm j')
  exact ⟨X.map e.toEmbedding, mem_supp_reverse_map hX,
    Finset.mem_map.mpr ⟨e.symm j', hjX, e.apply_symm_apply j'⟩⟩

theorem isCovered_reverse_iff {u v : PosComposition} :
    IsCovered u.reverse v.reverse ↔ IsCovered u v := by
  refine ⟨fun h ↦ ?_, isCovered_reverse_imp⟩
  have h' := isCovered_reverse_imp h; rwa [reverse_reverse, reverse_reverse] at h'

end SupportsAndOccurrences

/-! ### 6. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete positive and negative witnesses for order and `IsCovered` on `PosComposition`. -/
theorem compositionOrder_witnesses :
    let u : PosComposition := ⟨[1, 2], by decide⟩
    let v : PosComposition := ⟨[2, 2, 2], by decide⟩
    u ≤ v ∧ singleton 2 ≤ u ∧ ¬ IsCovered (singleton 2) u := by
  refine ⟨by decide, by decide, ?_⟩
  intro hcov; obtain ⟨X, hX, h0⟩ := hcov ⟨0, by decide⟩
  obtain ⟨e, rfl, hpart⟩ := mem_supp_iff_orderEmbedding.mp hX
  simp only [Finset.mem_map, Finset.mem_univ, true_and] at h0
  rcases h0 with ⟨i, hi⟩
  have hi' : e i = ⟨0, by decide⟩ := hi
  have hp := hpart i; rw [hi', part_singleton] at hp; exact absurd hp (by decide)

end Witnesses

end PosComposition

end Combinatorics
