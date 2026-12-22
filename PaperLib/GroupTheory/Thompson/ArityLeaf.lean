module

public import PaperLib.Combinatorics.Enumerative.BranchingTree.Basic
public import PaperLib.GroupTheory.Thompson.BinaryTree
public import Mathlib.Data.Finset.Sort

import Mathlib.Tactic.FinCases
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Ordered Leaf Addresses, Cantor Partitions, and Right-Vine Trees for `ArityTree`

This module develops the ordered leaf-address theory and Cantor-space dictionary for uniform
`ι`-ary rooted trees `ArityTree ι` over a finite linearly ordered branching alphabet `ι`:

1. **Canonical ordered alphabet** (`ArityTree.orderedAlphabet`): strictly increasing list of `ι`
   with `Bool` and `Fin n` specializations.
2. **Prefix-incomparability and horizontal order** (`ArityTree.AddrIncomparable`,
   `ArityTree.AddrLt`): cylinder disjointness, strict horizontal partial order, trichotomy,
   `List.Lex` / `Pi.Lex` characterizations, and `Bool` bridges to `PiNat`.
3. **Ordered leaf addresses and child-leaf decomposition** (`ArityTree.leaves`,
   `ArityTree.nodeLeafEquiv`, `ArityTree.leafAddr`, `ArityTree.minBranch`, `ArityTree.maxBranch`):
   left-to-right leaf enumeration, order-preserving child-leaf decomposition, strict monotonicity
   of `leafAddr`, and extreme leaf endpoints.
4. **Cantor-space decomposition** (`ArityTree.leafIdx`, `ArityTree.leafTail`): unique clopen cone
   partition of `ℕ → ι` indexed by `Fin t.numLeaves`, reassembly, and continuity.
5. **Right-vine trees and `BinaryTree Unit` bridges** (`ArityTree.allRightTree`,
   `ArityTree.leaves_boolEquivBinaryTree`, `ArityTree.leafAddr_boolEquivBinaryTree`).

## References

* Xiaobing Sheng, *Quasi-isometric embeddings from the generalised Thompson's group $T_n$ to
  $T$*, arXiv:1803.00866 (2018) (source licensed under CC BY 4.0).
-/

public section

open Set Function Topology

namespace PaperLib.ArityTree

/-! ### 1. Ordered finite alphabet -/

section OrderedAlphabet

variable (ι : Type*) [LinearOrder ι] [Fintype ι]

/-- Canonical strictly increasing list of all elements of a finite linearly ordered alphabet
`ι`. -/
def orderedAlphabet : List ι := (Finset.univ : Finset ι).sort (· ≤ ·)

/-- Definitional expansion of `ArityTree.orderedAlphabet`. -/
theorem orderedAlphabet_def :
    orderedAlphabet ι = (Finset.univ : Finset ι).sort (· ≤ ·) := by rfl

/-- The length of `ArityTree.orderedAlphabet ι` equals `Fintype.card ι`. -/
@[simp] theorem length_orderedAlphabet : (orderedAlphabet ι).length = Fintype.card ι := by
  rw [orderedAlphabet_def, Finset.length_sort, Finset.card_univ]

/-- `ArityTree.orderedAlphabet ι` contains no duplicate elements. -/
theorem nodup_orderedAlphabet : (orderedAlphabet ι).Nodup := by
  rw [orderedAlphabet_def]; exact Finset.sort_nodup _ _

/-- `ArityTree.orderedAlphabet ι` is strictly increasing under `<`. -/
theorem pairwise_orderedAlphabet : (orderedAlphabet ι).Pairwise (· < ·) := by
  rw [orderedAlphabet_def]
  exact ((Finset.pairwise_sort _ _).and (Finset.sort_nodup _ _)).imp
    fun ⟨hle, hne⟩ ↦ lt_of_le_of_ne hle hne

/-- Every element of `ι` belongs to `ArityTree.orderedAlphabet ι`. -/
@[simp] theorem mem_orderedAlphabet (a : ι) : a ∈ orderedAlphabet ι := by
  rw [orderedAlphabet_def, Finset.mem_sort]; exact Finset.mem_univ a

/-- On `Bool`, `ArityTree.orderedAlphabet Bool` is `[false, true]`. -/
@[simp] theorem orderedAlphabet_bool : orderedAlphabet Bool = [false, true] := by
  refine List.Perm.eq_of_pairwise (fun _ _ _ _ ↦ le_antisymm)
    ((pairwise_orderedAlphabet Bool).imp le_of_lt) (by decide) ?_
  refine (orderedAlphabet_def Bool ▸ Finset.sort_perm_toList _ _).trans <|
    List.perm_of_nodup_nodup_toFinset_eq (Finset.nodup_toList _) (by decide) ?_
  ext b; cases b <;> simp

/-- On `Fin n`, `ArityTree.orderedAlphabet (Fin n)` equals `List.finRange n`. -/
@[simp] theorem orderedAlphabet_fin (n : ℕ) : orderedAlphabet (Fin n) = List.finRange n := by
  rw [orderedAlphabet_def, Fin.sort_univ]

end OrderedAlphabet

/-! ### 2. Prefix-incomparability and strict horizontal order on `List ι` -/

section AddressOrder

variable {ι : Type*}

/-- Two addresses `u, v : List ι` are prefix-incomparable when neither is a prefix of the
other. -/
def AddrIncomparable (u v : List ι) : Prop := ¬ u <+: v ∧ ¬ v <+: u

/-- Definitional expansion of `ArityTree.AddrIncomparable`. -/
theorem addrIncomparable_def (u v : List ι) :
    AddrIncomparable u v = (¬ u <+: v ∧ ¬ v <+: u) := by rfl

/-- Logical equivalence unfolding `ArityTree.AddrIncomparable`. -/
@[simp, grind =] theorem addrIncomparable_iff {u v : List ι} :
    AddrIncomparable u v ↔ ¬ u <+: v ∧ ¬ v <+: u := by rfl

/-- Decidability of prefix-incomparability `ArityTree.AddrIncomparable`. -/
instance instDecidableRelAddrIncomparable [DecidableEq ι] :
    DecidableRel (AddrIncomparable (ι := ι)) :=
  fun u v ↦ decidable_of_iff (¬ u <+: v ∧ ¬ v <+: u) addrIncomparable_iff.symm

/-- Prefix-incomparability `ArityTree.AddrIncomparable` is symmetric. -/
theorem AddrIncomparable.symm {u v : List ι} (h : AddrIncomparable u v) : AddrIncomparable v u :=
  ⟨h.2, h.1⟩

/-- Symmetry equivalence for `ArityTree.AddrIncomparable`. -/
theorem addrIncomparable_comm {u v : List ι} : AddrIncomparable u v ↔ AddrIncomparable v u :=
  ⟨AddrIncomparable.symm, AddrIncomparable.symm⟩

/-- No address is prefix-incomparable with itself. -/
theorem not_addrIncomparable_self (u : List ι) : ¬ AddrIncomparable u u := by simp

/-- Prefix-incomparable addresses are distinct. -/
theorem AddrIncomparable.ne {u v : List ι} (h : AddrIncomparable u v) : u ≠ v := by
  rintro rfl; exact not_addrIncomparable_self u h

/-- Prepending a common prefix `w` preserves and reflects `ArityTree.AddrIncomparable`. -/
theorem addrIncomparable_append_left {w u v : List ι} :
    AddrIncomparable (w ++ u) (w ++ v) ↔ AddrIncomparable u v := by simp

/-- Appending arbitrary suffixes preserves `ArityTree.AddrIncomparable`. -/
theorem addrIncomparable_append_of_addrIncomparable {u v u' v' : List ι}
    (h : AddrIncomparable u v) : AddrIncomparable (u ++ u') (v ++ v') := by
  induction u generalizing v with
  | nil => exact False.elim (h.1 List.nil_prefix)
  | cons a u₁ ih =>
    cases v with
    | nil => exact False.elim (h.2 List.nil_prefix)
    | cons b v₁ =>
      rcases eq_or_ne a b with rfl | hab
      · simpa using ih (by simpa using h)
      · simp [hab, Ne.symm hab]

/-- Addresses starting with distinct first letters are prefix-incomparable. -/
theorem addrIncomparable_cons_cons_of_ne {a b : ι} (hab : a ≠ b) (u v : List ι) :
    AddrIncomparable (a :: u) (b :: v) := by simp [hab, hab.symm]

/-- Over a nonempty alphabet, two word cylinders in `ℕ → ι` are disjoint iff their addresses are
prefix-incomparable. -/
theorem disjoint_wordCylinder_iff_addrIncomparable [Nonempty ι] {u v : List ι} :
    Disjoint (PiNat.wordCylinder u) (PiNat.wordCylinder v) ↔ AddrIncomparable u v := by
  rw [PiNat.disjoint_wordCylinder_iff, not_or, addrIncomparable_iff]

/-- Strict horizontal ("left-of") order on finite addresses: `AddrLt u v` holds when `u` and `v`
share a prefix `p` at whose next coordinate `u` takes `a` and `v` takes `b` with `a < b`. -/
def AddrLt [LT ι] (u v : List ι) : Prop :=
  ∃ p a b u' v', a < b ∧ u = p ++ a :: u' ∧ v = p ++ b :: v'

/-- Definitional expansion of `ArityTree.AddrLt`. -/
theorem addrLt_def [LT ι] (u v : List ι) :
    AddrLt u v = ∃ p a b u' v', a < b ∧ u = p ++ a :: u' ∧ v = p ++ b :: v' := by rfl

/-- Logical equivalence unfolding `ArityTree.AddrLt`. -/
@[grind =] theorem addrLt_iff [LT ι] {u v : List ι} :
    AddrLt u v ↔ ∃ p a b u' v', a < b ∧ u = p ++ a :: u' ∧ v = p ++ b :: v' := by rfl

/-- If `a < b`, then `a :: u` lies strictly left of `b :: v`. -/
theorem addrLt_cons_cons_of_lt [LT ι] {a b : ι} (hab : a < b) (u v : List ι) :
    AddrLt (a :: u) (b :: v) := ⟨[], a, b, u, v, hab, rfl, rfl⟩

private lemma not_addrLt_nil_left [LT ι] (v : List ι) : ¬ AddrLt [] v := by
  rintro ⟨_ | ⟨c, p⟩, _, _, _, _, _, h, _⟩ <;> simp at h

private lemma not_addrLt_nil_right [LT ι] (u : List ι) : ¬ AddrLt u [] := by
  rintro ⟨_ | ⟨c, p⟩, _, _, _, _, _, _, h⟩ <;> simp at h

private lemma addrLt_head_lt_of_ne [LT ι] {a b : ι} {u v : List ι}
    (hab : a ≠ b) (h : AddrLt (a :: u) (b :: v)) : a < b := by
  rcases h with ⟨_ | ⟨c, p⟩, a', b', u', v', hlt, hu, hv⟩
  · simp only [List.nil_append, List.cons.injEq] at hu hv; exact hu.1 ▸ hv.1 ▸ hlt
  · simp only [List.cons_append, List.cons.injEq] at hu hv
    exact False.elim (hab (hu.1.trans hv.1.symm))

private lemma addrLt_cons_same_iff [Preorder ι] (c : ι) (u v : List ι) :
    AddrLt (c :: u) (c :: v) ↔ AddrLt u v := by
  refine ⟨?_, fun ⟨p, a, b, u', v', hab, hu, hv⟩ ↦
    ⟨c :: p, a, b, u', v', hab, by simp [hu], by simp [hv]⟩⟩
  rintro ⟨_ | ⟨d, p⟩, a, b, u', v', hab, hu, hv⟩
  · simp only [List.nil_append, List.cons.injEq] at hu hv
    rcases hu with ⟨rfl, _⟩; rcases hv with ⟨rfl, _⟩; exact False.elim (lt_irrefl _ hab)
  · simp only [List.cons_append, List.cons.injEq] at hu hv; exact ⟨p, a, b, u', v', hab, hu.2, hv.2⟩

/-- Prepending a common prefix `w` preserves and reflects `ArityTree.AddrLt`. -/
@[simp] theorem addrLt_append_left [Preorder ι] {w u v : List ι} :
    AddrLt (w ++ u) (w ++ v) ↔ AddrLt u v := by
  induction w with
  | nil => rfl
  | cons c w ih => simp [List.cons_append, addrLt_cons_same_iff, ih]

/-- Appending arbitrary suffixes preserves `ArityTree.AddrLt`. -/
theorem addrLt_append_of_addrLt [LT ι] {u v u' v' : List ι} (h : AddrLt u v) :
    AddrLt (u ++ u') (v ++ v') := by
  obtain ⟨p, a, b, u₁, v₁, hab, rfl, rfl⟩ := h
  exact ⟨p, a, b, u₁ ++ u', v₁ ++ v', hab, by simp, by simp⟩

/-- Strictly horizontally ordered addresses are prefix-incomparable. -/
theorem AddrLt.addrIncomparable [Preorder ι] {u v : List ι} (h : AddrLt u v) :
    AddrIncomparable u v := by
  obtain ⟨p, a, b, u', v', hab, rfl, rfl⟩ := h
  exact addrIncomparable_append_left.mpr (addrIncomparable_cons_cons_of_ne (ne_of_lt hab) u' v')

/-- The strict horizontal order `ArityTree.AddrLt` is irreflexive. -/
theorem AddrLt.irrefl [Preorder ι] (u : List ι) : ¬ AddrLt u u :=
  fun h ↦ not_addrIncomparable_self u h.addrIncomparable

/-- Strictly horizontally ordered addresses are distinct. -/
theorem AddrLt.ne [Preorder ι] {u v : List ι} (h : AddrLt u v) : u ≠ v :=
  h.addrIncomparable.ne

/-- The strict horizontal order `ArityTree.AddrLt` is asymmetric. -/
theorem AddrLt.asymm [Preorder ι] {u v : List ι} (huv : AddrLt u v) : ¬ AddrLt v u := by
  intro hvu
  induction u generalizing v with
  | nil => exact not_addrLt_nil_left v huv
  | cons a u₁ ih =>
    cases v with
    | nil => exact not_addrLt_nil_right _ huv
    | cons b v₁ =>
      rcases eq_or_ne a b with rfl | hab
      · rw [addrLt_cons_same_iff] at huv hvu; exact ih huv hvu
      · exact lt_asymm (addrLt_head_lt_of_ne hab huv) (addrLt_head_lt_of_ne hab.symm hvu)

/-- The strict horizontal order `ArityTree.AddrLt` is transitive. -/
theorem AddrLt.trans [Preorder ι] {u v w : List ι} (huv : AddrLt u v) (hvw : AddrLt v w) :
    AddrLt u w := by
  induction u generalizing v w with
  | nil => exact False.elim (not_addrLt_nil_left v huv)
  | cons a u₁ ih =>
    cases v with
    | nil => exact False.elim (not_addrLt_nil_right _ huv)
    | cons b v₁ =>
      cases w with
      | nil => exact False.elim (not_addrLt_nil_right _ hvw)
      | cons c w₁ =>
        rcases eq_or_ne a b with rfl | hab
        · rcases eq_or_ne a c with rfl | hac
          · rw [addrLt_cons_same_iff] at huv hvw ⊢; exact ih huv hvw
          · exact addrLt_cons_cons_of_lt (addrLt_head_lt_of_ne hac hvw) u₁ w₁
        · rcases eq_or_ne b c with rfl | hbc
          · exact addrLt_cons_cons_of_lt (addrLt_head_lt_of_ne hab huv) u₁ w₁
          · exact addrLt_cons_cons_of_lt
              (lt_trans (addrLt_head_lt_of_ne hab huv) (addrLt_head_lt_of_ne hbc hvw)) u₁ w₁

/-- Over a linear order, two addresses are prefix-incomparable iff one lies strictly left of the
other under `ArityTree.AddrLt`. -/
theorem addrIncomparable_iff_addrLt_or_addrLt [LinearOrder ι] {u v : List ι} :
    AddrIncomparable u v ↔ AddrLt u v ∨ AddrLt v u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim AddrLt.addrIncomparable fun hvu ↦ hvu.addrIncomparable.symm⟩
  induction u generalizing v with
  | nil => exact False.elim (h.1 List.nil_prefix)
  | cons a u₁ ih =>
    cases v with
    | nil => exact False.elim (h.2 List.nil_prefix)
    | cons b v₁ =>
      rcases lt_trichotomy a b with hab | rfl | hba
      · exact Or.inl (addrLt_cons_cons_of_lt hab u₁ v₁)
      · exact (ih (addrIncomparable_append_left (w := [a]).mp h)).imp
          (addrLt_append_left (w := [a]).mpr) (addrLt_append_left (w := [a]).mpr)
      · exact Or.inr (addrLt_cons_cons_of_lt hba v₁ u₁)

/-- `ArityTree.AddrLt u v` implies lexicographic list order `List.Lex (· < ·) u v`. -/
theorem AddrLt.lex [LT ι] {u v : List ι} (h : AddrLt u v) : List.Lex (· < ·) u v := by
  obtain ⟨p, a, b, u', v', hab, rfl, rfl⟩ := h; exact List.Lex.append_left (· < ·) (.rel hab) p

/-- On prefix-incomparable addresses over a linear order, `ArityTree.AddrLt` coincides with
`List.Lex (· < ·)`. -/
theorem addrLt_iff_lex_of_addrIncomparable [LinearOrder ι] {u v : List ι}
    (h : AddrIncomparable u v) : AddrLt u v ↔ List.Lex (· < ·) u v :=
  ⟨AddrLt.lex, fun hlex ↦ (addrIncomparable_iff_addrLt_or_addrLt.mp h).elim id
    fun hvu ↦ False.elim (asymm hlex hvu.lex)⟩

/-- Characterization of `ArityTree.AddrLt` as prefix-incomparability together with
`List.Lex (· < ·)`. -/
theorem addrLt_iff_addrIncomparable_and_lex [LinearOrder ι] {u v : List ι} :
    AddrLt u v ↔ AddrIncomparable u v ∧ List.Lex (· < ·) u v :=
  ⟨fun h ↦ ⟨h.addrIncomparable, h.lex⟩, fun ⟨hinc, hlex⟩ ↦
    (addrLt_iff_lex_of_addrIncomparable hinc).mpr hlex⟩

/-- Decidability of the strict horizontal order `ArityTree.AddrLt` on linearly ordered
alphabets. -/
instance instDecidableRelAddrLt [LinearOrder ι] : DecidableRel (AddrLt (ι := ι)) :=
  fun _ _ ↦ decidable_of_iff _ addrLt_iff_addrIncomparable_and_lex.symm

private lemma AddrLt.piLex [LT ι] {u v : List ι} (h : AddrLt u v) {x y : ℕ → ι}
    (hx : x ∈ PiNat.wordCylinder u) (hy : y ∈ PiNat.wordCylinder v) :
    Pi.Lex (· < ·) (· < ·) x y := by
  obtain ⟨p, a, b, u', v', hab, rfl, rfl⟩ := h; rw [PiNat.mem_wordCylinder_iff] at hx hy
  refine ⟨p.length, fun j hj ↦ ?_, ?_⟩
  · rw [hx j (by simp; omega), hy j (by simp; omega),
      List.getElem_append_left hj, List.getElem_append_left hj]
  · rw [hx p.length (by simp), hy p.length (by simp),
      List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]; simpa using hab

/-- Conewise `Pi.Lex` characterization of `ArityTree.AddrLt` on nonempty linearly ordered
alphabets. -/
theorem addrLt_iff_forall_mem_wordCylinder_piLex [LinearOrder ι] [Nonempty ι] {u v : List ι} :
    AddrLt u v ↔
      ∀ x ∈ PiNat.wordCylinder u, ∀ y ∈ PiNat.wordCylinder v, Pi.Lex (· < ·) (· < ·) x y := by
  refine ⟨fun h _ hx _ hy ↦ h.piLex hx hy, fun H ↦ ?_⟩
  have hinc : AddrIncomparable u v := ⟨fun huv ↦ by
      obtain ⟨y, hy⟩ := PiNat.wordCylinder_nonempty (α := ι) v
      exact lt_irrefl (toLex y) (H y (huv.wordCylinder_subset hy) y hy),
    fun hvu ↦ by
      obtain ⟨x, hx⟩ := PiNat.wordCylinder_nonempty (α := ι) u
      exact lt_irrefl (toLex x) (H x hx x (hvu.wordCylinder_subset hx))⟩
  rcases addrIncomparable_iff_addrLt_or_addrLt.mp hinc with huv | hvu
  · exact huv
  · obtain ⟨x, hx⟩ := PiNat.wordCylinder_nonempty (α := ι) u
    obtain ⟨y, hy⟩ := PiNat.wordCylinder_nonempty (α := ι) v
    exact False.elim (lt_asymm (a := toLex x) (b := toLex y) (H x hx y hy) (hvu.piLex hy hx))

/-- Conewise `toLex` characterization of `ArityTree.AddrLt` on nonempty linearly ordered
alphabets. -/
theorem addrLt_iff_forall_mem_wordCylinder_toLex_lt [LinearOrder ι] [Nonempty ι] {u v : List ι} :
    AddrLt u v ↔ ∀ x ∈ PiNat.wordCylinder u, ∀ y ∈ PiNat.wordCylinder v, toLex x < toLex y :=
  addrLt_iff_forall_mem_wordCylinder_piLex

/-- Bridge between `ArityTree.AddrIncomparable` and `PiNat.Incomparable` on `Bool`. -/
theorem addrIncomparable_bool_iff (u v : List Bool) :
    AddrIncomparable u v ↔ PiNat.Incomparable u v := by
  rw [addrIncomparable_iff, PiNat.incomparable_iff]

/-- Bridge between `ArityTree.AddrLt` and `PiNat.AddrLt` on `Bool`. -/
theorem addrLt_bool_iff (u v : List Bool) : AddrLt u v ↔ PiNat.AddrLt u v := by
  constructor
  · rintro ⟨p, a, b, u', v', hab, rfl, rfl⟩
    cases a <;> cases b
    · exact False.elim (lt_irrefl _ hab)
    · exact ⟨p, u', v', rfl, rfl⟩
    · exact False.elim (by cases hab)
    · exact False.elim (lt_irrefl _ hab)
  · rintro ⟨p, u', v', rfl, rfl⟩; exact ⟨p, false, true, u', v', Bool.false_lt_true, rfl, rfl⟩

end AddressOrder

/-! ### 3. Ordered leaf addresses and child-leaf equivalence -/

section Leaves

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- Left-to-right ordered list of leaf addresses of `t : ArityTree ι`, ordered via
`ArityTree.orderedAlphabet ι`. -/
def leaves : ArityTree ι → List (List ι)
  | .leaf => [[]]
  | .node c => (orderedAlphabet ι).flatMap fun a ↦ (c a).leaves.map (a :: ·)

/-- Definitional expansion of `ArityTree.leaves`. -/
theorem leaves_def (t : ArityTree ι) :
    t.leaves = match t with
      | .leaf => [[]]
      | .node c => (orderedAlphabet ι).flatMap fun a ↦ (c a).leaves.map (a :: ·) := by
  cases t <;> rfl

/-- The single-leaf tree `.leaf` has leaf list `[[]]`. -/
@[simp, grind =] theorem leaves_leaf : (.leaf : ArityTree ι).leaves = [[]] := by rfl

/-- The leaf list of `.node c` concatenates `(c a).leaves.map (a :: ·)` along
`orderedAlphabet ι`. -/
@[simp, grind =] theorem leaves_node (c : ι → ArityTree ι) :
    (node c).leaves = (orderedAlphabet ι).flatMap fun a ↦ (c a).leaves.map (a :: ·) := by rfl

private lemma sum_map_orderedAlphabet (f : ι → ℕ) :
    ((orderedAlphabet ι).map f).sum = ∑ a : ι, f a := by
  rw [← List.sum_toFinset f (nodup_orderedAlphabet ι)]; congr 1; ext a; simp

/-- The length of `t.leaves` equals `t.numLeaves`. -/
@[simp, grind =] theorem length_leaves (t : ArityTree ι) : t.leaves.length = t.numLeaves := by
  induction t with
  | leaf => rfl
  | node c ih =>
    rw [leaves_node, List.length_flatMap]; simp only [List.length_map, ih, sum_map_orderedAlphabet,
      numLeaves_node]

/-- Over a nonempty alphabet `ι`, every `ArityTree ι` has a nonempty leaf list. -/
theorem leaves_ne_nil [Nonempty ι] (t : ArityTree ι) : t.leaves ≠ [] := by
  intro h; have hpos := t.numLeaves_pos; rw [← t.length_leaves, h] at hpos; simp at hpos

/-- The empty word `[]` is a leaf address of `t` if and only if `t = .leaf`. -/
@[simp] theorem nil_mem_leaves_iff {t : ArityTree ι} : [] ∈ t.leaves ↔ t = .leaf := by
  cases t <;> simp

/-- A nonempty address `a :: u` belongs to `t.leaves` iff `t = .node c` with `u ∈ (c a).leaves`. -/
theorem cons_mem_leaves_iff {t : ArityTree ι} {a : ι} {u : List ι} :
    (a :: u) ∈ t.leaves ↔ ∃ c, t = .node c ∧ u ∈ (c a).leaves := by cases t <;> simp

/-- The leaf addresses of `t` are strictly increasing under `ArityTree.AddrLt`. -/
theorem pairwise_addrLt_leaves (t : ArityTree ι) : t.leaves.Pairwise AddrLt := by
  induction t with
  | leaf => simp
  | node c ih =>
    rw [leaves_node, List.pairwise_flatMap]
    refine ⟨fun a _ ↦ List.pairwise_map.mpr ?_, ?_⟩
    · exact (ih a).imp fun h ↦ by simpa using addrLt_append_left (w := [a]).mpr h
    · exact (pairwise_orderedAlphabet ι).imp fun hab x hx y hy ↦ by
        obtain ⟨u, _, rfl⟩ := List.mem_map.mp hx; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hy
        exact addrLt_cons_cons_of_lt hab u v

/-- The leaf list `t.leaves` contains no duplicate addresses. -/
theorem nodup_leaves (t : ArityTree ι) : t.leaves.Nodup :=
  t.pairwise_addrLt_leaves.imp AddrLt.ne

private def orderIsoSigmaEquiv (c : ι → ArityTree ι) :
    (Σ k : Fin (Fintype.card ι), Fin (c (Fintype.orderIsoFinOfCardEq ι rfl k)).numLeaves) ≃
      Σ a : ι, Fin (c a).numLeaves :=
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  { toFun := fun ⟨k, j⟩ ↦ ⟨e k, j⟩
    invFun := fun ⟨a, j⟩ ↦ ⟨e.symm a, j.cast (by rw [e.apply_symm_apply])⟩
    left_inv := fun ⟨k, j⟩ ↦ Sigma.ext (e.symm_apply_apply k) (by
      simp [Fin.heq_ext_iff (congrArg (fun x ↦ (c x).numLeaves) (e.apply_symm_apply (e k)))])
    right_inv := fun ⟨a, j⟩ ↦ Sigma.ext (e.apply_symm_apply a) (by
      simp [Fin.heq_ext_iff (congrArg (fun x ↦ (c x).numLeaves) (e.apply_symm_apply a))]) }

private lemma sum_map_finRange : ∀ {m : ℕ} (g : Fin m → ℕ),
    ((List.finRange m).map g).sum = ∑ k : Fin m, g k
  | 0, _ => rfl
  | m + 1, g => by
    rw [List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton, List.sum_append,
      List.sum_singleton, Fin.sum_univ_castSucc]
    exact congrArg (· + g (Fin.last m)) (sum_map_finRange (g ∘ Fin.castSucc))

private lemma getElem_flatMap_finRange {β : Type*} :
    ∀ (m : ℕ) (sz : Fin m → ℕ) (f : Fin m → List β) (_ : ∀ i, (f i).length = sz i)
      (i : Fin m) (j : Fin (sz i)) {N : ℕ},
      N = (∑ k : Fin i.val, sz (Fin.castLE i.isLt.le k)) + j.val →
      ∀ (hb : N < ((List.finRange m).flatMap f).length),
      ((List.finRange m).flatMap f)[N]'hb = (f i)[j.val]'(by grind)
  | 0, _, _, _, i, _, _, _, _ => i.elim0
  | m + 1, sz, f, hf, i, j, N, hN, hb => by
    have hflat : (List.finRange (m + 1)).flatMap f =
        (List.finRange m).flatMap (f ∘ Fin.castSucc) ++ f (Fin.last m) := by
      rw [List.finRange_succ_last, List.flatMap_append, List.flatMap_map, List.flatMap_singleton]
      rfl
    have hlen : ((List.finRange m).flatMap (f ∘ Fin.castSucc)).length =
        ∑ k : Fin m, sz k.castSucc := by rw [List.length_flatMap]; simp [hf, sum_map_finRange]
    refine i.lastCases (motive := fun i ↦ ∀ (j : Fin (sz i))
      (hN : N = (∑ k : Fin i.val, sz (Fin.castLE i.isLt.le k)) + j.val),
      ((List.finRange (m + 1)).flatMap f)[N]'hb = (f i)[j.val]'(by grind)) (fun j hN ↦ ?_)
      (fun i' j hN ↦ ?_) j hN
    · have hsum : (∑ k : Fin (Fin.last m).val, sz (Fin.castLE (Fin.last m).isLt.le k)) =
          ∑ k : Fin m, sz k.castSucc :=
        Finset.sum_congr rfl fun k _ ↦ congrArg sz (Fin.ext rfl)
      have hle : ((List.finRange m).flatMap (f ∘ Fin.castSucc)).length ≤ N := by
        rw [hN, hlen, hsum]; exact Nat.le_add_right _ _
      simp only [hflat, List.getElem_append_right hle, hlen]
      congr 1; omega
    · have hlt : N < ((List.finRange m).flatMap (f ∘ Fin.castSucc)).length := by
        have hfin : N <
            (finSigmaFinEquiv (n := fun k : Fin m ↦ sz k.castSucc) ⟨i', j⟩ : ℕ).succ := by
          rw [finSigmaFinEquiv_apply]; simp [hN]
        rw [hlen]; exact lt_of_lt_of_le hfin (Fin.isLt _)
      simp only [hflat, List.getElem_append_left hlt]
      exact getElem_flatMap_finRange m (sz ∘ Fin.castSucc) (f ∘ Fin.castSucc)
        (fun k ↦ hf k.castSucc) i' j hN hlt

/-- Order-preserving equivalence between leaf indices of `ArityTree.node c` and pairs `⟨a, j⟩`
consisting of a branch `a : ι` and a leaf index `j` of `c a`. -/
def nodeLeafEquiv (c : ι → ArityTree ι) :
    Fin (node c).numLeaves ≃ Σ a : ι, Fin (c a).numLeaves :=
  (finCongr (by
    rw [numLeaves_node, ← Equiv.sum_comp (Fintype.orderIsoFinOfCardEq ι rfl).toEquiv]; rfl)).trans
    (finSigmaFinEquiv.symm.trans (orderIsoSigmaEquiv c))

/-- Index formula for the inverse of `ArityTree.nodeLeafEquiv`. -/
theorem coe_nodeLeafEquiv_symm (c : ι → ArityTree ι) (a : ι) (j : Fin (c a).numLeaves) :
    ((nodeLeafEquiv c).symm ⟨a, j⟩ : ℕ) =
      (∑ b ∈ Finset.univ.filter (· < a), (c b).numLeaves) + j.val := by
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  simp only [nodeLeafEquiv, orderIsoSigmaEquiv, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk,
    finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.symm_symm, finSigmaFinEquiv_apply]
  congr 1
  refine Finset.sum_bij (fun k _ ↦ e (Fin.castLE (e.symm a).isLt.le k))
    (fun k _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [← e.symm.lt_iff_lt, e.symm_apply_apply]; exact k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.castLE_injective _ (e.injective h))
    (fun b hb ↦ ?_) (fun _ _ ↦ rfl)
  have hlt : (e.symm b).val < (e.symm a).val := e.symm.lt_iff_lt.mpr (Finset.mem_filter.mp hb).2
  exact ⟨⟨(e.symm b).val, hlt⟩, Finset.mem_univ _, by simp [Fin.castLE, e.apply_symm_apply]⟩

/-- Definitional characterization of `ArityTree.nodeLeafEquiv`. -/
theorem nodeLeafEquiv_def (c : ι → ArityTree ι) (i : Fin (node c).numLeaves)
    (a : ι) (j : Fin (c a).numLeaves) :
    nodeLeafEquiv c i = ⟨a, j⟩ ↔
      i.val = (∑ b ∈ Finset.univ.filter (· < a), (c b).numLeaves) + j.val := by
  rw [← Equiv.eq_symm_apply, Fin.ext_iff, coe_nodeLeafEquiv_symm]

/-- `(nodeLeafEquiv c).symm` strictly preserves the lexicographic order on `(a, j)`. -/
theorem nodeLeafEquiv_symm_lt_iff (c : ι → ArityTree ι)
    (a₁ : ι) (j₁ : Fin (c a₁).numLeaves) (a₂ : ι) (j₂ : Fin (c a₂).numLeaves) :
    (nodeLeafEquiv c).symm ⟨a₁, j₁⟩ < (nodeLeafEquiv c).symm ⟨a₂, j₂⟩ ↔
      a₁ < a₂ ∨ (a₁ = a₂ ∧ j₁.val < j₂.val) := by
  rw [Fin.lt_def, coe_nodeLeafEquiv_symm, coe_nodeLeafEquiv_symm]
  have hle : ∀ {x y : ι}, x < y →
      (∑ b ∈ Finset.univ.filter (· < x), (c b).numLeaves) + (c x).numLeaves ≤
        ∑ b ∈ Finset.univ.filter (· < y), (c b).numLeaves := fun {x y} hxy ↦ by
    have hsub : insert x (Finset.univ.filter (· < x)) ⊆ Finset.univ.filter (· < y) := by
      intro b hb
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rcases hb with rfl | hbx; exacts [hxy, lt_trans hbx hxy]
    have hns : x ∉ Finset.univ.filter (· < x) := by simp
    simpa [Finset.sum_insert hns, Nat.add_comm] using
      Finset.sum_le_sum_of_subset (f := fun b ↦ (c b).numLeaves) hsub
  rcases lt_trichotomy a₁ a₂ with h12 | rfl | h21
  · have := hle h12; have := j₁.isLt; exact ⟨fun _ ↦ Or.inl h12, fun _ ↦ by omega⟩
  · simp
  · have := hle h21; have := j₂.isLt
    refine ⟨fun hlt ↦ by omega, ?_⟩; rintro (h | ⟨rfl, _⟩); exacts [False.elim (lt_asymm h h21),
      False.elim (lt_irrefl _ h21)]

/-- `ArityTree.nodeLeafEquiv` strictly preserves and reflects the index order into lexicographic
order on `(a, j)`. -/
theorem lt_iff_of_nodeLeafEquiv (c : ι → ArityTree ι) (i₁ i₂ : Fin (node c).numLeaves) :
    i₁ < i₂ ↔ (nodeLeafEquiv c i₁).1 < (nodeLeafEquiv c i₂).1 ∨
      ((nodeLeafEquiv c i₁).1 = (nodeLeafEquiv c i₂).1 ∧
        (nodeLeafEquiv c i₁).2.val < (nodeLeafEquiv c i₂).2.val) := by
  have h := nodeLeafEquiv_symm_lt_iff c (nodeLeafEquiv c i₁).1 (nodeLeafEquiv c i₁).2
    (nodeLeafEquiv c i₂).1 (nodeLeafEquiv c i₂).2
  rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h

/-- The `i`-th leaf address of `t : ArityTree ι` in left-to-right order. -/
def leafAddr (t : ArityTree ι) (i : Fin t.numLeaves) : List ι :=
  t.leaves[i.val]'(by rw [t.length_leaves]; exact i.isLt)

/-- Definitional expansion of `ArityTree.leafAddr`. -/
theorem leafAddr_def (t : ArityTree ι) (i : Fin t.numLeaves) :
    t.leafAddr i = t.leaves[i.val]'(by rw [t.length_leaves]; exact i.isLt) := by rfl

/-- The unique leaf of `.leaf` has empty address `[]`. -/
@[simp, grind =] theorem leafAddr_leaf (i : Fin (.leaf : ArityTree ι).numLeaves) :
    (.leaf : ArityTree ι).leafAddr i = [] := by
  rw [leafAddr_def]; rcases i with ⟨i, hi⟩; obtain rfl : i = 0 := by simpa using hi
  simp [leaves_leaf]

/-- Leaf address of `.node c` at index `(nodeLeafEquiv c).symm ⟨a, j⟩`. -/
theorem leafAddr_node_symm (c : ι → ArityTree ι) (a : ι) (j : Fin (c a).numLeaves) :
    (node c).leafAddr ((nodeLeafEquiv c).symm ⟨a, j⟩) = a :: (c a).leafAddr j := by
  let e := Fintype.orderIsoFinOfCardEq ι rfl
  have hord : (List.finRange (Fintype.card ι)).map e = orderedAlphabet ι := by
    have h : (e : Fin (Fintype.card ι) → ι) = Finset.univ.orderEmbOfFin Finset.card_univ :=
      funext fun _ ↦ rfl
    rw [h, Finset.listMap_orderEmbOfFin_finRange, orderedAlphabet_def]
  have hflat : (node c).leaves = (List.finRange (Fintype.card ι)).flatMap
      (fun k ↦ (c (e k)).leaves.map (e k :: ·)) := by
    rw [leaves_node, ← hord, List.flatMap_map]
  have hget := getElem_flatMap_finRange (Fintype.card ι) (fun k ↦ (c (e k)).numLeaves)
    (fun k ↦ (c (e k)).leaves.map (e k :: ·)) (fun k ↦ by simp) (e.symm a)
    (j.cast (by rw [e.apply_symm_apply])) (N := ((nodeLeafEquiv c).symm ⟨a, j⟩).val) (by
      simp only [nodeLeafEquiv, orderIsoSigmaEquiv, Equiv.symm_trans_apply, Equiv.coe_fn_symm_mk,
        finCongr_symm, finCongr_apply, Fin.val_cast, Equiv.symm_symm, finSigmaFinEquiv_apply]
      rfl) (by rw [← hflat, length_leaves]; exact ((nodeLeafEquiv c).symm ⟨a, j⟩).isLt)
  have hcongr : ∀ {x y : ι} (_ : x = y) {k : ℕ} {hk₁ : k < (c x).leaves.length}
      {hk₂ : k < (c y).leaves.length}, x :: (c x).leaves[k]'hk₁ = y :: (c y).leaves[k]'hk₂ := by
    rintro x _ rfl _ _ _; rfl
  rw [leafAddr_def]; simp_rw [hflat]; rw [hget, List.getElem_map, leafAddr_def]
  exact hcongr (e.apply_symm_apply a)

/-- Leaf `i` of `.node c` prepends `(nodeLeafEquiv c i).1` to the child leaf address. -/
theorem leafAddr_node (c : ι → ArityTree ι) (i : Fin (node c).numLeaves) :
    (node c).leafAddr i =
      (nodeLeafEquiv c i).1 :: (c (nodeLeafEquiv c i).1).leafAddr (nodeLeafEquiv c i).2 := by
  have h := leafAddr_node_symm c (nodeLeafEquiv c i).1 (nodeLeafEquiv c i).2
  simpa only [Sigma.eta, Equiv.symm_apply_apply] using h

/-- Every `t.leafAddr i` belongs to `t.leaves`. -/
theorem leafAddr_mem_leaves (t : ArityTree ι) (i : Fin t.numLeaves) :
    t.leafAddr i ∈ t.leaves := List.getElem_mem _

/-- An address belongs to `t.leaves` if and only if it equals `t.leafAddr i` for some `i`. -/
theorem mem_leaves_iff_exists_leafAddr {t : ArityTree ι} {u : List ι} :
    u ∈ t.leaves ↔ ∃ i : Fin t.numLeaves, t.leafAddr i = u := by
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨n, hn, hnu⟩ ↦ ⟨⟨n, t.length_leaves ▸ hn⟩, hnu⟩,
    fun ⟨⟨n, hn⟩, hnu⟩ ↦ ⟨n, by simpa using hn, hnu⟩⟩

/-- `ArityTree.leafAddr t` is injective. -/
theorem leafAddr_injective (t : ArityTree ι) : Function.Injective t.leafAddr :=
  fun _ _ hij ↦ Fin.ext (t.nodup_leaves.getElem_inj_iff.mp hij)

/-- Equality of leaf addresses in `t` is equivalent to equality of leaf indices. -/
@[simp, grind =] theorem leafAddr_inj {t : ArityTree ι} {i j : Fin t.numLeaves} :
    t.leafAddr i = t.leafAddr j ↔ i = j := t.leafAddr_injective.eq_iff

/-- `ArityTree.leafAddr` is strictly order-preserving and order-reflecting from `Fin t.numLeaves`
to `ArityTree.AddrLt`. -/
@[simp] theorem addrLt_leafAddr_iff {t : ArityTree ι} {i j : Fin t.numLeaves} :
    AddrLt (t.leafAddr i) (t.leafAddr j) ↔ i < j := by
  have hlt : ∀ {a b : Fin t.numLeaves}, a < b → AddrLt (t.leafAddr a) (t.leafAddr b) :=
    fun {a b} hab ↦ List.pairwise_iff_getElem.mp t.pairwise_addrLt_leaves a.val b.val
      (by simp [a.isLt]) (by simp [b.isLt]) hab
  refine ⟨fun h ↦ ?_, hlt⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact False.elim (AddrLt.irrefl _ h)
  · exact False.elim (AddrLt.asymm h (hlt hji))

/-- Distinct leaf indices of `t` yield prefix-incomparable leaf addresses. -/
theorem addrIncomparable_leafAddr_of_ne {t : ArityTree ι} {i j : Fin t.numLeaves} (hij : i ≠ j) :
    AddrIncomparable (t.leafAddr i) (t.leafAddr j) :=
  (lt_or_gt_of_ne hij).elim (fun h ↦ (addrLt_leafAddr_iff.mpr h).addrIncomparable)
    (fun h ↦ (addrLt_leafAddr_iff.mpr h).addrIncomparable.symm)

/-- Distinct addresses in `t.leaves` are prefix-incomparable. -/
theorem addrIncomparable_of_mem_leaves {t : ArityTree ι} {u v : List ι}
    (hu : u ∈ t.leaves) (hv : v ∈ t.leaves) (huv : u ≠ v) : AddrIncomparable u v := by
  obtain ⟨i, rfl⟩ := mem_leaves_iff_exists_leafAddr.mp hu
  obtain ⟨j, rfl⟩ := mem_leaves_iff_exists_leafAddr.mp hv
  exact addrIncomparable_leafAddr_of_ne fun hij ↦ huv (congrArg t.leafAddr hij)

end Leaves

section ExtremeBranchDefs

variable (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- The least branching index in a nonempty finite linearly ordered alphabet `ι`. -/
def minBranch : ι :=
  Finset.univ.min' Finset.univ_nonempty

/-- Definitional expansion of `ArityTree.minBranch`. -/
theorem minBranch_def :
    minBranch ι = Finset.univ.min' Finset.univ_nonempty := by rfl

/-- The greatest branching index in a nonempty finite linearly ordered alphabet `ι`. -/
def maxBranch : ι :=
  Finset.univ.max' Finset.univ_nonempty

/-- Definitional expansion of `ArityTree.maxBranch`. -/
theorem maxBranch_def :
    maxBranch ι = Finset.univ.max' Finset.univ_nonempty := by rfl

end ExtremeBranchDefs

section ExtremeLeaves

variable {ι : Type*} [LinearOrder ι] [Fintype ι] [Nonempty ι]

/-- Every element of `ι` is at least `minBranch ι`. -/
@[simp] theorem minBranch_le (a : ι) : minBranch ι ≤ a := Finset.min'_le _ a (Finset.mem_univ a)

/-- Every element of `ι` is at most `maxBranch ι`. -/
@[simp] theorem le_maxBranch (a : ι) : a ≤ maxBranch ι := Finset.le_max' _ a (Finset.mem_univ a)

/-- On `Bool`, `minBranch Bool = false`. -/
@[simp] theorem minBranch_bool : minBranch Bool = false :=
  le_antisymm (minBranch_le false) (Bool.false_le _)

/-- On `Bool`, `maxBranch Bool = true`. -/
@[simp] theorem maxBranch_bool : maxBranch Bool = true :=
  le_antisymm (Bool.le_true _) (le_maxBranch true)

/-- The leftmost leaf address of `.node c` begins with `minBranch ι` and descends into
`c (minBranch ι)`. -/
theorem leafAddr_node_zero (c : ι → ArityTree ι) :
    (node c).leafAddr ⟨0, (node c).numLeaves_pos⟩ =
      minBranch ι :: (c (minBranch ι)).leafAddr ⟨0, (c (minBranch ι)).numLeaves_pos⟩ := by
  have hfilt : Finset.univ.filter (· < minBranch ι) = ∅ := by
    ext b; simp [not_lt.mpr (minBranch_le b)]
  have hsymm : (nodeLeafEquiv c).symm ⟨minBranch ι, ⟨0, (c (minBranch ι)).numLeaves_pos⟩⟩ =
      ⟨0, (node c).numLeaves_pos⟩ := by
    ext; rw [coe_nodeLeafEquiv_symm, hfilt]; simp
  rw [← hsymm, leafAddr_node_symm]

/-- Every letter of the leftmost leaf address `t.leafAddr ⟨0, t.numLeaves_pos⟩` equals
`minBranch ι`. -/
theorem eq_minBranch_of_mem_leafAddr_zero (t : ArityTree ι) {a : ι}
    (ha : a ∈ t.leafAddr ⟨0, t.numLeaves_pos⟩) : a = minBranch ι := by
  induction t with
  | leaf => rw [leafAddr_leaf] at ha; simp at ha
  | node c ih =>
    rw [leafAddr_node_zero] at ha; exact (List.mem_cons.mp ha).elim id (ih (minBranch ι))

/-- The constant sequence `fun _ ↦ minBranch ι` lies in the word cylinder of leaf `0` of `t`. -/
theorem const_minBranch_mem_wordCylinder_leafAddr_zero (t : ArityTree ι) :
    (fun _ ↦ minBranch ι) ∈ PiNat.wordCylinder (t.leafAddr ⟨0, t.numLeaves_pos⟩) :=
  PiNat.mem_wordCylinder_iff.mpr fun _ hk ↦
    (t.eq_minBranch_of_mem_leafAddr_zero (List.getElem_mem hk)).symm

/-- The rightmost leaf address of `.node c` begins with `maxBranch ι` and descends into
`c (maxBranch ι)`. -/
theorem leafAddr_node_last (c : ι → ArityTree ι) :
    (node c).leafAddr ⟨(node c).numLeaves - 1, Nat.sub_lt (node c).numLeaves_pos Nat.one_pos⟩ =
      maxBranch ι :: (c (maxBranch ι)).leafAddr
        ⟨(c (maxBranch ι)).numLeaves - 1,
          Nat.sub_lt (c (maxBranch ι)).numLeaves_pos Nat.one_pos⟩ := by
  have hfilt : Finset.univ.filter (· < maxBranch ι) = Finset.univ.erase (maxBranch ι) := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    exact ⟨fun hlt ↦ ⟨ne_of_lt hlt, trivial⟩, fun ⟨hne, _⟩ ↦ lt_of_le_of_ne (le_maxBranch b) hne⟩
  have hsplit : (node c).numLeaves =
      (∑ b ∈ Finset.univ.filter (· < maxBranch ι), (c b).numLeaves) +
        (c (maxBranch ι)).numLeaves := by
    rw [hfilt, numLeaves_node, Finset.sum_erase_add _ _ (Finset.mem_univ (maxBranch ι))]
  have hpos := (c (maxBranch ι)).numLeaves_pos
  have hsymm : (nodeLeafEquiv c).symm ⟨maxBranch ι,
      ⟨(c (maxBranch ι)).numLeaves - 1, Nat.sub_lt hpos Nat.one_pos⟩⟩ =
      ⟨(node c).numLeaves - 1, Nat.sub_lt (node c).numLeaves_pos Nat.one_pos⟩ :=
    Fin.ext <| by rw [coe_nodeLeafEquiv_symm]; dsimp only; omega
  rw [← hsymm, leafAddr_node_symm]

/-- Every letter of the rightmost leaf address `t.leafAddr ⟨t.numLeaves - 1, _⟩` equals
`maxBranch ι`. -/
theorem eq_maxBranch_of_mem_leafAddr_last (t : ArityTree ι) {a : ι}
    (ha : a ∈ t.leafAddr ⟨t.numLeaves - 1, Nat.sub_lt t.numLeaves_pos Nat.one_pos⟩) :
    a = maxBranch ι := by
  induction t with
  | leaf => rw [leafAddr_leaf] at ha; simp at ha
  | node c ih =>
    rw [leafAddr_node_last] at ha; exact (List.mem_cons.mp ha).elim id (ih (maxBranch ι))

/-- The constant sequence `fun _ ↦ maxBranch ι` lies in the word cylinder of the last leaf of
`t`. -/
theorem const_maxBranch_mem_wordCylinder_leafAddr_last (t : ArityTree ι) :
    (fun _ ↦ maxBranch ι) ∈ PiNat.wordCylinder
      (t.leafAddr ⟨t.numLeaves - 1, Nat.sub_lt t.numLeaves_pos Nat.one_pos⟩) :=
  PiNat.mem_wordCylinder_iff.mpr fun _ hk ↦
    (t.eq_maxBranch_of_mem_leafAddr_last (List.getElem_mem hk)).symm

end ExtremeLeaves

/-! ### 4. Canonical Cantor-space decomposition `leafIdx` and `leafTail` -/

section CantorDecomposition

section TailDef

variable {ι : Type*}

/-- The infinite tail sequence remaining after stripping `t.leafAddr (t.leafIdx x)` from `x`. -/
def leafTail : ArityTree ι → (ℕ → ι) → (ℕ → ι)
  | .leaf, x => x
  | .node c, x => (c (x 0)).leafTail fun n ↦ x (n + 1)

/-- Definitional expansion of `ArityTree.leafTail`. -/
theorem leafTail_def (t : ArityTree ι) (x : ℕ → ι) :
    t.leafTail x = match t with
      | .leaf => x
      | .node c => (c (x 0)).leafTail fun n ↦ x (n + 1) := by cases t <;> rfl

/-- On `.leaf`, `ArityTree.leafTail` is the identity map on `ℕ → ι`. -/
@[simp, grind =] theorem leafTail_leaf (x : ℕ → ι) : (.leaf : ArityTree ι).leafTail x = x := by rfl

/-- On `.node c`, `ArityTree.leafTail` branches on `x 0` and shifts `x` by `1`. -/
@[simp, grind =] theorem leafTail_node (c : ι → ArityTree ι) (x : ℕ → ι) :
    (node c).leafTail x = (c (x 0)).leafTail fun n ↦ x (n + 1) := by rfl

private lemma prependWord_singleton_shift {a : ι} {x : ℕ → ι} (hx : x 0 = a) :
    PiNat.prependWord [a] (fun n ↦ x (n + 1)) = x := by
  ext (_ | m)
  · simpa [hx] using
      PiNat.prependWord_apply_of_lt (w := [a]) (x := fun n ↦ x (n + 1)) (n := 0) (by simp)
  · simpa [Nat.add_comm] using PiNat.prependWord_apply_length_add [a] (fun n ↦ x (n + 1)) m

/-- The leaf-tail map `ArityTree.leafTail t` is continuous on `ℕ → ι` for discrete `ι`. -/
@[continuity, fun_prop] theorem continuous_leafTail [TopologicalSpace ι] [DiscreteTopology ι]
    (t : ArityTree ι) : Continuous t.leafTail := by
  induction t with
  | leaf =>
    rw [show (.leaf : ArityTree ι).leafTail = id from funext leafTail_leaf]; exact continuous_id
  | node c ih =>
    refine continuous_iff_continuousAt.mpr fun x ↦ ?_
    have hcont : Continuous (fun y : ℕ → ι ↦ (c (x 0)).leafTail fun n ↦ y (n + 1)) :=
      (ih (x 0)).comp (continuous_pi fun n ↦ continuous_apply (n + 1))
    refine hcont.continuousAt.congr ?_
    have hopen : IsOpen ((fun y : ℕ → ι ↦ y 0) ⁻¹' {x 0}) :=
      (isOpen_discrete _).preimage (continuous_apply 0)
    filter_upwards [hopen.mem_nhds (Set.mem_singleton (x 0))] with y hy
    rw [leafTail_node, Set.mem_preimage.mp hy]

end TailDef

variable {ι : Type*} [LinearOrder ι] [Fintype ι]

/-- The index in `Fin t.numLeaves` of the unique leaf of `t` whose word cylinder contains
`x : ℕ → ι`. -/
def leafIdx : (t : ArityTree ι) → (ℕ → ι) → Fin t.numLeaves
  | .leaf, _ => ⟨0, Nat.zero_lt_one⟩
  | .node c, x => (nodeLeafEquiv c).symm ⟨x 0, (c (x 0)).leafIdx fun n ↦ x (n + 1)⟩

/-- Definitional expansion of `ArityTree.leafIdx`. -/
theorem leafIdx_def (t : ArityTree ι) (x : ℕ → ι) :
    t.leafIdx x = match t with
      | .leaf => ⟨0, Nat.zero_lt_one⟩
      | .node c => (nodeLeafEquiv c).symm ⟨x 0, (c (x 0)).leafIdx fun n ↦ x (n + 1)⟩ := by
  cases t <;> rfl

/-- On `.leaf`, `ArityTree.leafIdx` is identically `0`. -/
@[simp, grind =] theorem leafIdx_leaf (x : ℕ → ι) :
    (.leaf : ArityTree ι).leafIdx x = ⟨0, Nat.zero_lt_one⟩ := by rfl

/-- On `.node c`, `ArityTree.leafIdx` encodes `(x 0, (c (x 0)).leafIdx (x ∘ (· + 1)))` via
`nodeLeafEquiv`. -/
@[simp, grind =] theorem leafIdx_node (c : ι → ArityTree ι) (x : ℕ → ι) :
    (node c).leafIdx x =
      (nodeLeafEquiv c).symm ⟨x 0, (c (x 0)).leafIdx fun n ↦ x (n + 1)⟩ := by rfl

/-- Prepending `t.leafAddr (t.leafIdx x)` to `t.leafTail x` recovers `x` for every
`x : ℕ → ι`. -/
@[simp, grind =] theorem prependWord_leafAddr_leafTail (t : ArityTree ι) (x : ℕ → ι) :
    PiNat.prependWord (t.leafAddr (t.leafIdx x)) (t.leafTail x) = x := by
  induction t generalizing x with
  | leaf => rw [leafAddr_leaf, leafTail_leaf, PiNat.prependWord_nil]
  | node c ih =>
    rw [leafIdx_node, leafTail_node, leafAddr_node_symm, ← List.singleton_append,
      PiNat.prependWord_append, ih, prependWord_singleton_shift rfl]

/-- Every sequence `x : ℕ → ι` belongs to `PiNat.wordCylinder (t.leafAddr (t.leafIdx x))`. -/
theorem mem_wordCylinder_leafAddr_leafIdx (t : ArityTree ι) (x : ℕ → ι) :
    x ∈ PiNat.wordCylinder (t.leafAddr (t.leafIdx x)) := by
  have h := PiNat.prependWord_mem_wordCylinder (t.leafAddr (t.leafIdx x)) (t.leafTail x)
  rwa [t.prependWord_leafAddr_leafTail x] at h

/-- Distinct leaves of `t` determine pairwise disjoint word cylinders in `ℕ → ι`. -/
theorem pairwise_disjoint_wordCylinder_leafAddr (t : ArityTree ι) :
    Pairwise fun i j : Fin t.numLeaves ↦
      Disjoint (PiNat.wordCylinder (t.leafAddr i)) (PiNat.wordCylinder (t.leafAddr j)) := by
  intro i j hij; rw [Set.disjoint_left]; intro x hxi hxj; let _ : Nonempty ι := ⟨x 0⟩
  exact Set.disjoint_left.mp (disjoint_wordCylinder_iff_addrIncomparable.mpr
    (t.addrIncomparable_leafAddr_of_ne hij)) hxi hxj

/-- A sequence `x : ℕ → ι` lies in `PiNat.wordCylinder (t.leafAddr i)` iff `t.leafIdx x = i`. -/
theorem mem_wordCylinder_leafAddr_iff (t : ArityTree ι) (i : Fin t.numLeaves) (x : ℕ → ι) :
    x ∈ PiNat.wordCylinder (t.leafAddr i) ↔ t.leafIdx x = i := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ t.mem_wordCylinder_leafAddr_leafIdx x⟩
  by_contra hne
  exact Set.disjoint_left.mp (t.pairwise_disjoint_wordCylinder_leafAddr hne)
    (t.mem_wordCylinder_leafAddr_leafIdx x) hx

/-- `ArityTree.leafIdx` recovers `i` on any sequence starting with `t.leafAddr i`. -/
@[simp, grind =] theorem leafIdx_prependWord (t : ArityTree ι) (i : Fin t.numLeaves)
    (w : ℕ → ι) : t.leafIdx (PiNat.prependWord (t.leafAddr i) w) = i :=
  (t.mem_wordCylinder_leafAddr_iff i _).mp (PiNat.prependWord_mem_wordCylinder _ _)

/-- `ArityTree.leafTail` recovers the suffix `w` on `PiNat.prependWord (t.leafAddr i) w`. -/
@[simp, grind =] theorem leafTail_prependWord (t : ArityTree ι) (i : Fin t.numLeaves)
    (w : ℕ → ι) : t.leafTail (PiNat.prependWord (t.leafAddr i) w) = w := by
  apply PiNat.prependWord_injective (t.leafAddr i)
  have h := t.prependWord_leafAddr_leafTail (PiNat.prependWord (t.leafAddr i) w)
  rwa [t.leafIdx_prependWord i w] at h

/-- Coordinatewise formula for `ArityTree.leafTail` in terms of leaf-address length. -/
theorem leafTail_apply (t : ArityTree ι) (x : ℕ → ι) (n : ℕ) :
    t.leafTail x n = x ((t.leafAddr (t.leafIdx x)).length + n) := by
  simpa using congrFun (t.prependWord_leafAddr_leafTail x) ((t.leafAddr (t.leafIdx x)).length + n)

/-- The word cylinders of the leaves of `t` cover `ℕ → ι`. -/
theorem iUnion_wordCylinder_leafAddr (t : ArityTree ι) :
    (⋃ i : Fin t.numLeaves, PiNat.wordCylinder (t.leafAddr i)) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨t.leafIdx x, t.mem_wordCylinder_leafAddr_leafIdx x⟩

/-- The fiber `t.leafIdx ⁻¹' {i}` is the word cylinder `PiNat.wordCylinder (t.leafAddr i)`. -/
@[simp] theorem preimage_leafIdx_singleton (t : ArityTree ι) (i : Fin t.numLeaves) :
    t.leafIdx ⁻¹' {i} = PiNat.wordCylinder (t.leafAddr i) := by
  ext x; simp [t.mem_wordCylinder_leafAddr_iff]

/-- Every singleton fiber `t.leafIdx ⁻¹' {i}` is clopen in `ℕ → ι` for discrete `ι`. -/
theorem isClopen_preimage_leafIdx [TopologicalSpace ι] [DiscreteTopology ι]
    (t : ArityTree ι) (i : Fin t.numLeaves) : IsClopen (t.leafIdx ⁻¹' {i}) :=
  t.preimage_leafIdx_singleton i ▸ PiNat.isClopen_wordCylinder (t.leafAddr i)

/-- The leaf-index map `ArityTree.leafIdx t` is continuous from `ℕ → ι` to `Fin t.numLeaves`. -/
@[continuity, fun_prop] theorem continuous_leafIdx [TopologicalSpace ι] [DiscreteTopology ι]
    (t : ArityTree ι) : Continuous t.leafIdx :=
  IsLocallyConstant.continuous <| IsLocallyConstant.iff_isOpen_fiber.mpr fun i ↦
    (t.isClopen_preimage_leafIdx i).isOpen

end CantorDecomposition

/-! ### 5. All-right trees and `BinaryTree Unit` bridges -/

section AllRightAndBridges

/-- The right-vine `ArityTree ι` of depth `k` extending strictly along `maxBranch ι`. -/
def allRightTree (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι] : ℕ → ArityTree ι
  | 0 => .leaf
  | k + 1 => .node fun a ↦ if a = maxBranch ι then allRightTree ι k else .leaf

/-- Definitional expansion of `ArityTree.allRightTree`. -/
theorem allRightTree_def (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι] (k : ℕ) :
    allRightTree ι k = match k with
      | 0 => .leaf
      | k' + 1 => .node fun a ↦ if a = maxBranch ι then allRightTree ι k' else .leaf := by
  cases k <;> rfl

/-- `ArityTree.allRightTree ι 0` is `.leaf`. -/
@[simp, grind =] theorem allRightTree_zero (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι] :
    allRightTree ι 0 = .leaf := by rfl

/-- `ArityTree.allRightTree ι (k + 1)` branches into `allRightTree ι k` at `maxBranch ι` and
`.leaf` elsewhere. -/
@[simp, grind =] theorem allRightTree_succ (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι]
    (k : ℕ) :
    allRightTree ι (k + 1) =
      .node fun a ↦ if a = maxBranch ι then allRightTree ι k else .leaf := by rfl

/-- `ArityTree.allRightTree ι k` has exactly `k` internal vertices. -/
@[simp, grind =] theorem numInternal_allRightTree (ι : Type*) [LinearOrder ι] [Fintype ι]
    [Nonempty ι] (k : ℕ) : (allRightTree ι k).numInternal = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [allRightTree_succ, numInternal_node]
    have hsum : ∑ a : ι, (if a = maxBranch ι then allRightTree ι k else .leaf).numInternal =
        ∑ a : ι, if a = maxBranch ι then (allRightTree ι k).numInternal else 0 :=
      Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> simp
    rw [hsum, Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ absurd (Finset.mem_univ _) h), ih]

/-- `ArityTree.allRightTree ι k` has `k * (Fintype.card ι - 1) + 1` leaves. -/
@[simp, grind =] theorem numLeaves_allRightTree (ι : Type*) [LinearOrder ι] [Fintype ι]
    [Nonempty ι] (k : ℕ) :
    (allRightTree ι k).numLeaves = k * (Fintype.card ι - 1) + 1 := by
  have h := (allRightTree ι k).numLeaves_add_numInternal
  rw [numInternal_allRightTree] at h
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' (Fintype.card_pos (α := ι))
  rw [hd] at h ⊢; simp only [Nat.add_sub_cancel]; nlinarith

/-- The internal-node paths of `allRightTree ι k` are precisely `List.replicate j (maxBranch ι)`
for `j < k`. -/
theorem isInternalPath_allRightTree_iff (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι]
    (k : ℕ) (w : List ι) :
    (allRightTree ι k).IsInternalPath w ↔ ∃ j, w = List.replicate j (maxBranch ι) ∧ j < k := by
  induction k generalizing w with
  | zero => simp
  | succ k ih =>
    cases w with
    | nil => exact ⟨fun _ ↦ ⟨0, rfl, Nat.zero_lt_succ k⟩, fun _ ↦ by simp⟩
    | cons a w' =>
      rw [allRightTree_succ, isInternalPath_node_cons]
      by_cases ha : a = maxBranch ι
      · subst ha; simp only [↓reduceIte, ih w']
        refine ⟨fun ⟨j, hjw, hj⟩ ↦ ⟨j + 1, by rw [hjw, List.replicate_succ], Nat.succ_lt_succ hj⟩,
          ?_⟩
        rintro ⟨_ | j, hjw, hj⟩
        · simp at hjw
        · simp only [List.replicate_succ, List.cons.injEq] at hjw
          exact ⟨j, hjw.2, Nat.lt_of_succ_lt_succ hj⟩
      · simp only [ha, ↓reduceIte, isInternalPath_leaf, false_iff, not_exists, not_and]
        intro j hjw _; cases j with
        | zero => simp at hjw
        | succ _ => simp only [List.replicate_succ, List.cons.injEq] at hjw; exact ha hjw.1

/-- The rightmost leaf address of `allRightTree ι k` is `List.replicate k (maxBranch ι)`. -/
theorem leafAddr_allRightTree_last (ι : Type*) [LinearOrder ι] [Fintype ι] [Nonempty ι] (k : ℕ) :
    (allRightTree ι k).leafAddr
      ⟨(allRightTree ι k).numLeaves - 1,
        Nat.sub_lt (allRightTree ι k).numLeaves_pos Nat.one_pos⟩ =
      List.replicate k (maxBranch ι) := by
  induction k with
  | zero => simp only [allRightTree_zero, List.replicate_zero]; exact leafAddr_leaf _
  | succ k ih =>
    rw [allRightTree_succ, leafAddr_node_last]
    have hite : (if maxBranch ι = maxBranch ι then allRightTree ι k else .leaf) =
        allRightTree ι k := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    have hlast := congrArg (fun t : ArityTree ι ↦ t.leafAddr
      ⟨t.numLeaves - 1, Nat.sub_lt t.numLeaves_pos Nat.one_pos⟩) hite
    rw [hlast, ih, List.replicate_succ]

/-- `ArityTree.boolEquivBinaryTree` preserves the ordered leaf list `leaves`. -/
@[simp] theorem leaves_boolEquivBinaryTree (t : ArityTree Bool) :
    (boolEquivBinaryTree t).leaves = t.leaves := by
  induction t with
  | leaf => rfl
  | node c ih =>
    simp [boolEquivBinaryTree_node, BinaryTree.leaves_node, leaves_node, orderedAlphabet_bool,
      ih false, ih true]

/-- `(boolEquivBinaryTree.symm b).leaves` equals `b.leaves`. -/
@[simp] theorem leaves_boolEquivBinaryTree_symm (b : BinaryTree Unit) :
    (boolEquivBinaryTree.symm b).leaves = b.leaves := by
  simpa using (leaves_boolEquivBinaryTree (boolEquivBinaryTree.symm b)).symm

/-- `boolEquivBinaryTree.symm` preserves leaf counts. -/
@[simp] theorem numLeaves_boolEquivBinaryTree_symm (b : BinaryTree Unit) :
    (boolEquivBinaryTree.symm b).numLeaves = b.numLeaves := by
  simpa using (numLeaves_boolEquivBinaryTree (boolEquivBinaryTree.symm b)).symm

/-- `ArityTree.equivBinaryTree` transports `leaves` by mapping `1 ↦ true` and `0 ↦ false`. -/
theorem leaves_equivBinaryTree (t : ArityTree (Fin 2)) :
    (equivBinaryTree t).leaves = t.leaves.map (List.map fun i : Fin 2 ↦ decide (i = 1)) := by
  induction t with
  | leaf => rfl
  | node c ih =>
    simp [equivBinaryTree_node, BinaryTree.leaves_node, leaves_node, orderedAlphabet_fin,
      List.finRange_succ, List.map_map, Function.comp_def, ih 0, ih 1]

/-- `(equivBinaryTree.symm b).leaves` transports `b.leaves` by mapping `false ↦ 0` and
`true ↦ 1`. -/
theorem leaves_equivBinaryTree_symm (b : BinaryTree Unit) :
    (equivBinaryTree.symm b).leaves = b.leaves.map (List.map fun a : Bool ↦ cond a 1 0) := by
  have h := leaves_equivBinaryTree (equivBinaryTree.symm b)
  rw [equivBinaryTree.apply_symm_apply] at h
  have hinj : Function.Injective (List.map (List.map fun i : Fin 2 ↦ decide (i = 1))) :=
    List.map_injective_iff.mpr <| List.map_injective_iff.mpr fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all
  apply hinj; rw [← h, List.map_map]
  have hel : ∀ a : Bool, decide ((cond a (1 : Fin 2) 0) = 1) = a := by rintro (_ | _) <;> rfl
  have hid : (List.map (fun i : Fin 2 ↦ decide (i = 1)) ∘
      List.map (fun a : Bool ↦ cond a (1 : Fin 2) 0)) = id := by
    funext l; simp only [Function.comp_def, List.map_map, id_eq]
    exact (List.map_congr_left fun a _ ↦ hel a).trans (List.map_id l)
  rw [hid, List.map_id]

/-- `boolEquivBinaryTree` preserves leaf positivity on `ArityTree Bool`. -/
theorem numLeaves_pos_boolEquivBinaryTree (t : ArityTree Bool) :
    0 < (boolEquivBinaryTree t).numLeaves :=
  (numLeaves_boolEquivBinaryTree t).symm ▸ t.numLeaves_pos

/-- `equivBinaryTree` preserves leaf positivity on `ArityTree (Fin 2)`. -/
theorem numLeaves_pos_equivBinaryTree (t : ArityTree (Fin 2)) :
    0 < (equivBinaryTree t).numLeaves :=
  (numLeaves_equivBinaryTree t).symm ▸ t.numLeaves_pos

/-- `ArityTree.boolEquivBinaryTree` preserves `leafAddr` under the `numLeaves` cast. -/
@[simp] theorem leafAddr_boolEquivBinaryTree (t : ArityTree Bool) (i : Fin t.numLeaves) :
    (boolEquivBinaryTree t).leafAddr (i.cast (numLeaves_boolEquivBinaryTree t).symm) =
      t.leafAddr i := by simp [BinaryTree.leafAddr_def, leafAddr_def]

/-- `boolEquivBinaryTree.symm` preserves `leafAddr` under the `numLeaves` cast. -/
@[simp] theorem leafAddr_boolEquivBinaryTree_symm (b : BinaryTree Unit) (i : Fin b.numLeaves) :
    (boolEquivBinaryTree.symm b).leafAddr (i.cast (numLeaves_boolEquivBinaryTree_symm b).symm) =
      b.leafAddr i := by simp [BinaryTree.leafAddr_def, leafAddr_def]

/-- `ArityTree.boolEquivBinaryTree` preserves the leftmost leaf address `0`. -/
theorem leafAddr_boolEquivBinaryTree_zero (t : ArityTree Bool) :
    (boolEquivBinaryTree t).leafAddr ⟨0, (boolEquivBinaryTree t).numLeaves_pos⟩ =
      t.leafAddr ⟨0, t.numLeaves_pos⟩ := leafAddr_boolEquivBinaryTree t ⟨0, t.numLeaves_pos⟩

/-- `ArityTree.boolEquivBinaryTree` preserves the rightmost leaf address `numLeaves - 1`. -/
theorem leafAddr_boolEquivBinaryTree_last (t : ArityTree Bool) :
    (boolEquivBinaryTree t).leafAddr
      ⟨(boolEquivBinaryTree t).numLeaves - 1,
        Nat.sub_lt (boolEquivBinaryTree t).numLeaves_pos Nat.one_pos⟩ =
      t.leafAddr ⟨t.numLeaves - 1, Nat.sub_lt t.numLeaves_pos Nat.one_pos⟩ := by
  have heq : (⟨(boolEquivBinaryTree t).numLeaves - 1,
      Nat.sub_lt (boolEquivBinaryTree t).numLeaves_pos Nat.one_pos⟩ :
      Fin (boolEquivBinaryTree t).numLeaves) =
      (⟨t.numLeaves - 1, Nat.sub_lt t.numLeaves_pos Nat.one_pos⟩ : Fin t.numLeaves).cast
        (numLeaves_boolEquivBinaryTree t).symm := by ext; simp
  rw [heq, leafAddr_boolEquivBinaryTree]

/-- `ArityTree.equivBinaryTree` transports `leafAddr` by mapping `1 ↦ true` and `0 ↦ false`. -/
theorem leafAddr_equivBinaryTree (t : ArityTree (Fin 2)) (i : Fin t.numLeaves) :
    (equivBinaryTree t).leafAddr (i.cast (numLeaves_equivBinaryTree t).symm) =
      (t.leafAddr i).map fun j : Fin 2 ↦ decide (j = 1) := by
  simp [BinaryTree.leafAddr_def, leafAddr_def, leaves_equivBinaryTree]

/-- `ArityTree.boolEquivBinaryTree` preserves `leafIdx` up to `Fin.cast`. -/
@[simp] theorem leafIdx_boolEquivBinaryTree (t : ArityTree Bool) (x : ℕ → Bool) :
    (boolEquivBinaryTree t).leafIdx x =
      (t.leafIdx x).cast (numLeaves_boolEquivBinaryTree t).symm := by
  rw [← BinaryTree.mem_wordCylinder_leafAddr_iff, leafAddr_boolEquivBinaryTree]
  exact mem_wordCylinder_leafAddr_leafIdx t x

/-- `ArityTree.boolEquivBinaryTree` preserves `leafTail`. -/
@[simp] theorem leafTail_boolEquivBinaryTree (t : ArityTree Bool) (x : ℕ → Bool) :
    (boolEquivBinaryTree t).leafTail x = t.leafTail x := by
  induction t generalizing x with
  | leaf => rfl
  | node c ih => cases hx : x 0 <;> simp [boolEquivBinaryTree_node, hx, ih]

end AllRightAndBridges

end PaperLib.ArityTree
