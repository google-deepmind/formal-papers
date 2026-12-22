module

public import Mathlib.Order.PiLex
public import TauCeti.Topology.Instances.CantorSpace

import Mathlib.Topology.LocallyConstant.Basic

/-!
# Binary Addresses, Cantor Cones, and Planar Binary Trees

This module develops the combinatorial and topological dictionary between finite binary addresses
`List Bool`, clopen word cylinders (`PiNat.wordCylinder`) in Cantor space `ℕ → Bool`, and finite
rooted planar binary trees (`BinaryTree Unit`) underlying Richard Thompson's groups $F \le T \le V$:

1. **Incomparability and strict horizontal order on binary addresses** (`PiNat.Incomparable`,
   `PiNat.AddrLt`): prefix-incomparability, equivalence with disjointness of Cantor cones, the
   strict partial order $u \prec v$ witnessing divergence $p \frown 0 \frown u'$ versus
   $p \frown 1 \frown v'$, trichotomy on incomparable pairs, agreement with `List.Lex (· < ·)` on
   incomparable words, and the conewise lexicographic characterization via `Pi.Lex` on `ℕ → Bool`.
2. **Ordered leaf addresses of planar binary trees** (`BinaryTree.leaves`, `BinaryTree.leafAddr`):
   left-to-right enumeration of leaf words of `t : BinaryTree Unit`, length agreement with
   `t.numLeaves`, nodup and pairwise `PiNat.AddrLt` monotonicity (`BinaryTree.addrLt_leafAddr_iff`),
   pairwise prefix-incomparability, and the constant-`false` / constant-`true` endpoints in the
   first and last leaf cones.
3. **Canonical Cantor-space decomposition along a tree** (`BinaryTree.leafIdx`,
   `BinaryTree.leafTail`): unique clopen cone partition of `ℕ → Bool` indexed by `Fin t.numLeaves`,
   reassembly `PiNat.prependWord (t.leafAddr (t.leafIdx x)) (t.leafTail x) = x`, and continuity.
4. **Leaf grafting, caret splitting, refinement, common refinement, and cone partitions**
   (`BinaryTree.graftAtLeaf`, `BinaryTree.splitLeaf`, `BinaryTree.IsRefinement`,
   `BinaryTree.SplitStar`, `BinaryTree.supTree`, `BinaryTree.exists_tree_of_pairwise_incomparable`,
   `BinaryTree.exists_unique_tree_of_cone_partition`): leaf-list and leaf-address formulas,
   equivalence of refinement with `SplitStar`, least upper bounds via `supTree`, antichain
   completion, and unique tree reconstruction from finite clopen cone partitions of Cantor space.

## Main declarations

- `PiNat.Incomparable`, `PiNat.disjoint_wordCylinder_iff_incomparable`, `PiNat.AddrLt`,
  `PiNat.incomparable_iff_addrLt_or_addrLt`, `PiNat.addrLt_iff_lex_of_incomparable`,
  `PiNat.addrLt_iff_forall_mem_wordCylinder_piLex`,
  `PiNat.addrLt_iff_forall_mem_wordCylinder_toLex_lt`.
- `BinaryTree.leaves`, `BinaryTree.length_leaves`, `BinaryTree.nodup_leaves`, `BinaryTree.leafAddr`,
  `BinaryTree.leafAddr_injective`, `BinaryTree.incomparable_leafAddr_of_ne`,
  `BinaryTree.incomparable_of_mem_leaves`, `BinaryTree.addrLt_leafAddr_iff`,
  `BinaryTree.const_false_mem_wordCylinder_leafAddr_zero`,
  `BinaryTree.const_true_mem_wordCylinder_leafAddr_last`.
- `BinaryTree.leafIdx`, `BinaryTree.leafTail`, `BinaryTree.prependWord_leafAddr_leafTail`,
  `BinaryTree.mem_wordCylinder_leafAddr_iff`, `BinaryTree.leafIdx_prependWord`,
  `BinaryTree.leafTail_prependWord`, `BinaryTree.iUnion_wordCylinder_leafAddr`,
  `BinaryTree.pairwise_disjoint_wordCylinder_leafAddr`, `BinaryTree.isClopen_preimage_leafIdx`,
  `BinaryTree.continuous_leafIdx`, `BinaryTree.continuous_leafTail`.
- `BinaryTree.graftAtLeaf`, `BinaryTree.splitLeaf`, `BinaryTree.numLeaves_graftAtLeaf`,
  `BinaryTree.numLeaves_splitLeaf`, `BinaryTree.leaves_graftAtLeaf`, `BinaryTree.leaves_splitLeaf`,
  `BinaryTree.leafAddr_splitLeaf_of_lt`, `BinaryTree.leafAddr_splitLeaf_left`,
  `BinaryTree.leafAddr_splitLeaf_right`, `BinaryTree.leafAddr_splitLeaf_of_gt`.
- `BinaryTree.IsRefinement`, `BinaryTree.SplitStar`, `BinaryTree.isRefinement_iff_splitStar`,
  `BinaryTree.supTree`, `BinaryTree.supTree_minimal`,
  `BinaryTree.exists_tree_of_pairwise_incomparable`,
  `BinaryTree.exists_unique_tree_of_cone_partition`.

## References

* James Belk, Collin Bleak, Martyn Quick, Rachel Skipper, *The Maximality of $T$ in Thompson's
  group $V$*, arXiv:2409.12621 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Function Topology

/-! ### Prefix-incomparability and strict horizontal order on binary addresses -/

namespace PiNat

/-- Two binary addresses `u, v : List Bool` are prefix-incomparable if neither is a prefix of the
other. -/
def Incomparable (u v : List Bool) : Prop := ¬ u <+: v ∧ ¬ v <+: u

/-- Definitional expansion of `PiNat.Incomparable`. -/
theorem incomparable_def (u v : List Bool) : Incomparable u v = (¬ u <+: v ∧ ¬ v <+: u) := rfl

/-- Logical equivalence unfolding `PiNat.Incomparable`. -/
@[simp, grind =] theorem incomparable_iff {u v : List Bool} :
    Incomparable u v ↔ ¬ u <+: v ∧ ¬ v <+: u := Iff.rfl

/-- Decidability of prefix-incomparability `PiNat.Incomparable` on binary words. -/
instance instDecidableRelIncomparable : DecidableRel Incomparable :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- Prefix-incomparability `PiNat.Incomparable` is symmetric. -/
theorem Incomparable.symm {u v : List Bool} (h : Incomparable u v) : Incomparable v u := ⟨h.2, h.1⟩

/-- Symmetry equivalence for `PiNat.Incomparable`. -/
theorem incomparable_comm {u v : List Bool} : Incomparable u v ↔ Incomparable v u :=
  ⟨Incomparable.symm, Incomparable.symm⟩

/-- No binary address is prefix-incomparable with itself. -/
theorem not_incomparable_self (u : List Bool) : ¬ Incomparable u u := by simp

/-- Prefix-incomparable binary addresses are distinct. -/
theorem Incomparable.ne {u v : List Bool} (h : Incomparable u v) : u ≠ v := by
  rintro rfl; exact not_incomparable_self u h

/-- Two Cantor cones `wordCylinder u` and `wordCylinder v` in `ℕ → Bool` are disjoint if and only
if their binary addresses `u` and `v` are prefix-incomparable. -/
theorem disjoint_wordCylinder_iff_incomparable {u v : List Bool} :
    Disjoint (wordCylinder u) (wordCylinder v) ↔ Incomparable u v := by
  rw [disjoint_wordCylinder_iff, not_or, incomparable_iff]

/-- Prepending a common prefix `w` preserves and reflects `PiNat.Incomparable`. -/
theorem incomparable_append_left {w u v : List Bool} :
    Incomparable (w ++ u) (w ++ v) ↔ Incomparable u v := by simp

/-- Appending arbitrary suffixes preserves `PiNat.Incomparable`. -/
theorem incomparable_append_of_incomparable {u v u' v' : List Bool} (h : Incomparable u v) :
    Incomparable (u ++ u') (v ++ v') := by
  induction u generalizing v with
  | nil => exact False.elim (h.1 List.nil_prefix)
  | cons a u₁ ih =>
    cases v with
    | nil => exact False.elim (h.2 List.nil_prefix)
    | cons b v₁ =>
      rcases eq_or_ne a b with rfl | hab
      · exact by simpa using ih (by simpa using h)
      · simp [hab, Ne.symm hab]

/-- Addresses starting with `false` and `true` respectively are prefix-incomparable. -/
theorem incomparable_false_cons_true_cons (u v : List Bool) :
    Incomparable (false :: u) (true :: v) := by simp

/-- The left and right child extensions `w ++ [false]` and `w ++ [true]` of `w` are
prefix-incomparable. -/
theorem incomparable_append_false_true (w : List Bool) :
    Incomparable (w ++ [false]) (w ++ [true]) :=
  incomparable_append_left.mpr (incomparable_false_cons_true_cons [] [])

/-- The strict horizontal ("left-of") partial order on binary addresses: `AddrLt u v` holds when `u`
and `v` share a common prefix `p` at whose next bit `u` branches left (`false`) and `v` branches
right (`true`). -/
def AddrLt (u v : List Bool) : Prop := ∃ p u' v', u = p ++ false :: u' ∧ v = p ++ true :: v'

/-- Definitional expansion of `PiNat.AddrLt`. -/
theorem addrLt_def (u v : List Bool) :
    AddrLt u v = ∃ p u' v', u = p ++ false :: u' ∧ v = p ++ true :: v' := rfl

/-- Logical equivalence unfolding `PiNat.AddrLt`. -/
@[grind =] theorem addrLt_iff {u v : List Bool} :
    AddrLt u v ↔ ∃ p u' v', u = p ++ false :: u' ∧ v = p ++ true :: v' := Iff.rfl

/-- Any address starting with `false` lies strictly left of any address starting with `true`. -/
@[simp] theorem addrLt_false_cons_true_cons (u v : List Bool) : AddrLt (false :: u) (true :: v) :=
  ⟨[], u, v, rfl, rfl⟩

private lemma not_addrLt_nil_left (v : List Bool) : ¬ AddrLt [] v := by
  rintro ⟨_ | ⟨b, p⟩, _, _, h, _⟩ <;> simp at h

private lemma not_addrLt_nil_right (u : List Bool) : ¬ AddrLt u [] := by
  rintro ⟨_ | ⟨b, p⟩, _, _, _, h⟩ <;> simp at h

private lemma not_addrLt_true_cons_false_cons (u v : List Bool) :
    ¬ AddrLt (true :: u) (false :: v) := by
  rintro ⟨_ | ⟨b, p⟩, _, _, hu, hv⟩
  · simp at hu
  · simp only [List.cons_append, List.cons.injEq] at hu hv
    exact Bool.false_ne_true (hv.1.trans hu.1.symm)

private lemma addrLt_cons_same_iff (b : Bool) (u v : List Bool) :
    AddrLt (b :: u) (b :: v) ↔ AddrLt u v := by
  refine ⟨?_, fun ⟨p, u', v', hu, hv⟩ ↦ ⟨b :: p, u', v', by simp [hu], by simp [hv]⟩⟩
  rintro ⟨_ | ⟨c, p⟩, u', v', hu, hv⟩
  · simp only [List.nil_append, List.cons.injEq] at hu hv
    exact False.elim (Bool.false_ne_true (hu.1.symm.trans hv.1))
  · simp only [List.cons_append, List.cons.injEq] at hu hv
    exact ⟨p, u', v', hu.2, hv.2⟩

/-- Prepending a common prefix `w` preserves and reflects `PiNat.AddrLt`. -/
@[simp] theorem addrLt_append_left {w u v : List Bool} : AddrLt (w ++ u) (w ++ v) ↔ AddrLt u v := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [List.cons_append, addrLt_cons_same_iff, ih]

/-- Appending arbitrary suffixes preserves `PiNat.AddrLt`. -/
theorem addrLt_append_of_addrLt {u v u' v' : List Bool} (h : AddrLt u v) :
    AddrLt (u ++ u') (v ++ v') := by
  obtain ⟨p, u₁, v₁, rfl, rfl⟩ := h; exact ⟨p, u₁ ++ u', v₁ ++ v', by simp, by simp⟩

/-- Strictly horizontally ordered binary addresses are prefix-incomparable. -/
theorem AddrLt.incomparable {u v : List Bool} (h : AddrLt u v) : Incomparable u v := by
  obtain ⟨p, u', v', rfl, rfl⟩ := h
  exact incomparable_append_left.mpr (incomparable_false_cons_true_cons u' v')

/-- The strict horizontal order `PiNat.AddrLt` is irreflexive. -/
theorem AddrLt.irrefl (u : List Bool) : ¬ AddrLt u u :=
  fun h ↦ not_incomparable_self u h.incomparable

/-- Strictly horizontally ordered binary addresses are distinct. -/
theorem AddrLt.ne {u v : List Bool} (h : AddrLt u v) : u ≠ v := h.incomparable.ne

/-- The strict horizontal order `PiNat.AddrLt` is asymmetric. -/
theorem AddrLt.asymm {u v : List Bool} (huv : AddrLt u v) : ¬ AddrLt v u := by
  induction u generalizing v with
  | nil => exact False.elim (not_addrLt_nil_left v huv)
  | cons a u₁ ih =>
    cases v with
    | nil => exact False.elim (not_addrLt_nil_right _ huv)
    | cons b v₁ =>
      rcases eq_or_ne a b with rfl | hab
      · rw [addrLt_cons_same_iff] at huv ⊢; exact ih huv
      · cases a <;> cases b <;> simp_all [not_addrLt_true_cons_false_cons]

/-- The strict horizontal order `PiNat.AddrLt` is transitive. -/
theorem AddrLt.trans {u v w : List Bool} (huv : AddrLt u v) (hvw : AddrLt v w) : AddrLt u w := by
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
        · rw [addrLt_cons_same_iff] at huv
          rcases eq_or_ne a c with rfl | hac
          · rw [addrLt_cons_same_iff] at hvw ⊢; exact ih huv hvw
          · cases a <;> cases c <;> simp_all [not_addrLt_true_cons_false_cons]
        · cases a <;> cases b <;> cases c <;> simp_all [not_addrLt_true_cons_false_cons]

/-- Two binary addresses are prefix-incomparable if and only if one lies strictly left of the other
under `PiNat.AddrLt`. -/
theorem incomparable_iff_addrLt_or_addrLt {u v : List Bool} :
    Incomparable u v ↔ AddrLt u v ∨ AddrLt v u := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim AddrLt.incomparable fun hvu ↦ hvu.incomparable.symm⟩
  induction u generalizing v with
  | nil => exact False.elim (h.1 List.nil_prefix)
  | cons a u₁ ih =>
    cases v with
    | nil => exact False.elim (h.2 List.nil_prefix)
    | cons b v₁ =>
      rcases eq_or_ne a b with rfl | hab
      · simpa [addrLt_cons_same_iff] using ih (by simpa using h)
      · cases a <;> cases b <;> simp_all

/-- `PiNat.AddrLt u v` implies lexicographic order `List.Lex (· < ·) u v`. -/
theorem AddrLt.lex {u v : List Bool} (h : AddrLt u v) : List.Lex (· < ·) u v := by
  obtain ⟨p, u', v', rfl, rfl⟩ := h
  exact List.Lex.append_left (· < ·) (List.Lex.rel Bool.false_lt_true) p

/-- On prefix-incomparable binary addresses, `PiNat.AddrLt` coincides with `List.Lex (· < ·)`. -/
theorem addrLt_iff_lex_of_incomparable {u v : List Bool} (h : Incomparable u v) :
    AddrLt u v ↔ List.Lex (· < ·) u v :=
  ⟨AddrLt.lex, fun hlex ↦ (incomparable_iff_addrLt_or_addrLt.mp h).elim id
    fun hvu ↦ False.elim (asymm hlex hvu.lex)⟩

/-- Exact characterization of `PiNat.AddrLt` as prefix-incomparability plus `List.Lex (· < ·)`. -/
theorem addrLt_iff_incomparable_and_lex {u v : List Bool} :
    AddrLt u v ↔ Incomparable u v ∧ List.Lex (· < ·) u v :=
  ⟨fun h ↦ ⟨h.incomparable, h.lex⟩, fun ⟨hinc, hlex⟩ ↦
    (addrLt_iff_lex_of_incomparable hinc).mpr hlex⟩

/-- Decidability of the strict horizontal order `PiNat.AddrLt`. -/
instance instDecidableRelAddrLt : DecidableRel AddrLt :=
  fun _ _ ↦ decidable_of_iff _ addrLt_iff_incomparable_and_lex.symm

private lemma AddrLt.piLex {u v : List Bool} (h : AddrLt u v) {x y : ℕ → Bool}
    (hx : x ∈ wordCylinder u) (hy : y ∈ wordCylinder v) : Pi.Lex (· < ·) (· < ·) x y := by
  obtain ⟨p, u', v', rfl, rfl⟩ := h; rw [mem_wordCylinder_iff] at hx hy
  refine ⟨p.length, fun j hj ↦ ?_, ?_⟩
  · rw [hx j (by simp; omega), hy j (by simp; omega),
      List.getElem_append_left hj, List.getElem_append_left hj]
  · rw [hx p.length (by simp), hy p.length (by simp),
      List.getElem_append_right le_rfl, List.getElem_append_right le_rfl]; simp

/-- Conewise lexicographic characterization of `PiNat.AddrLt`: `AddrLt u v` holds if and only if
every sequence in `wordCylinder u` precedes every sequence in `wordCylinder v` under
`Pi.Lex (· < ·) (· < ·)` on `ℕ → Bool`. -/
theorem addrLt_iff_forall_mem_wordCylinder_piLex {u v : List Bool} :
    AddrLt u v ↔ ∀ x ∈ wordCylinder u, ∀ y ∈ wordCylinder v, Pi.Lex (· < ·) (· < ·) x y := by
  refine ⟨fun h _ hx _ hy ↦ h.piLex hx hy, fun H ↦ ?_⟩
  have hinc : Incomparable u v := ⟨fun huv ↦ by
      obtain ⟨y, hy⟩ := wordCylinder_nonempty (α := Bool) v
      exact lt_irrefl (toLex y) (H y (huv.wordCylinder_subset hy) y hy),
    fun hvu ↦ by
      obtain ⟨x, hx⟩ := wordCylinder_nonempty (α := Bool) u
      exact lt_irrefl (toLex x) (H x hx x (hvu.wordCylinder_subset hx))⟩
  rcases incomparable_iff_addrLt_or_addrLt.mp hinc with huv | hvu
  · exact huv
  · obtain ⟨x, hx⟩ := wordCylinder_nonempty (α := Bool) u
    obtain ⟨y, hy⟩ := wordCylinder_nonempty (α := Bool) v
    exact False.elim (lt_asymm (a := toLex x) (b := toLex y) (H x hx y hy) (hvu.piLex hy hx))

/-- Conewise `toLex` formulation of `PiNat.addrLt_iff_forall_mem_wordCylinder_piLex`. -/
theorem addrLt_iff_forall_mem_wordCylinder_toLex_lt {u v : List Bool} :
    AddrLt u v ↔ ∀ x ∈ wordCylinder u, ∀ y ∈ wordCylinder v, toLex x < toLex y :=
  addrLt_iff_forall_mem_wordCylinder_piLex

end PiNat

/-! ### Planar binary trees, ordered leaf addresses, and extreme leaves -/

namespace BinaryTree

open scoped BinaryTree

/-- The ordered list of binary leaf addresses of a planar binary tree `t : BinaryTree Unit`, read
from left to right (`false` for left branches, `true` for right branches). -/
def leaves : BinaryTree Unit → List (List Bool)
  | .nil => [[]]
  | .node _ l r => l.leaves.map (false :: ·) ++ r.leaves.map (true :: ·)

/-- Structural recursion equation for `BinaryTree.leaves`. -/
theorem leaves_def (t : BinaryTree Unit) :
    t.leaves = match t with
      | .nil => [[]]
      | .node _ l r => l.leaves.map (false :: ·) ++ r.leaves.map (true :: ·) := by
  cases t <;> rfl

/-- The single-leaf tree `.nil` has leaf list `[[]]`. -/
@[simp, grind =] theorem leaves_nil : (.nil : BinaryTree Unit).leaves = [[]] := rfl

/-- The leaf list of `l △ r` prepends `false` to `l.leaves` followed by `true` to `r.leaves`. -/
@[simp, grind =] theorem leaves_node (l r : BinaryTree Unit) :
    (l △ r).leaves = l.leaves.map (false :: ·) ++ r.leaves.map (true :: ·) := rfl

/-- The number of binary leaf addresses in `t.leaves` equals `t.numLeaves`. -/
@[simp, grind =] theorem length_leaves (t : BinaryTree Unit) : t.leaves.length = t.numLeaves := by
  induction t using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl ihr => simp [ihl, ihr]

/-- Every planar binary tree has a nonempty leaf list. -/
theorem leaves_ne_nil (t : BinaryTree Unit) : t.leaves ≠ [] := by
  intro h; have hpos := t.numLeaves_pos; rw [← t.length_leaves, h] at hpos; simp at hpos

/-- The empty word `[]` is a leaf address of `t` if and only if `t = .nil`. -/
@[simp] theorem nil_mem_leaves_iff {t : BinaryTree Unit} : [] ∈ t.leaves ↔ t = .nil := by
  rcases t with _ | ⟨⟨⟩, l, r⟩ <;> simp

/-- An address `false :: u` belongs to `t.leaves` if and only if `t = l △ r` with `u ∈ l.leaves`. -/
theorem cons_false_mem_leaves_iff {t : BinaryTree Unit} {u : List Bool} :
    (false :: u) ∈ t.leaves ↔ ∃ l r : BinaryTree Unit, t = l △ r ∧ u ∈ l.leaves := by
  rcases t with _ | ⟨⟨⟩, l, r⟩ <;> simp

/-- An address `true :: u` belongs to `t.leaves` if and only if `t = l △ r` with `u ∈ r.leaves`. -/
theorem cons_true_mem_leaves_iff {t : BinaryTree Unit} {u : List Bool} :
    (true :: u) ∈ t.leaves ↔ ∃ l r : BinaryTree Unit, t = l △ r ∧ u ∈ r.leaves := by
  rcases t with _ | ⟨⟨⟩, l, r⟩ <;> simp

/-- The leaf addresses of `t` are strictly ordered from left to right under `PiNat.AddrLt`. -/
theorem pairwise_addrLt_leaves (t : BinaryTree Unit) : t.leaves.Pairwise PiNat.AddrLt := by
  induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr =>
    rw [leaves_node, List.pairwise_append]
    refine ⟨List.pairwise_map.mpr ?_, List.pairwise_map.mpr ?_, fun a ha b hb ↦ ?_⟩
    · exact ihl.imp fun h ↦ by simpa using PiNat.addrLt_append_left (w := [false]).mpr h
    · exact ihr.imp fun h ↦ by simpa using PiNat.addrLt_append_left (w := [true]).mpr h
    · obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha; obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
      exact PiNat.addrLt_false_cons_true_cons u v

/-- The leaf list `t.leaves` contains no duplicate addresses. -/
theorem nodup_leaves (t : BinaryTree Unit) : t.leaves.Nodup :=
  t.pairwise_addrLt_leaves.imp PiNat.AddrLt.ne

/-- The `i`-th leaf address of `t : BinaryTree Unit` in left-to-right order. -/
def leafAddr (t : BinaryTree Unit) (i : Fin t.numLeaves) : List Bool :=
  t.leaves[i.val]'(by rw [t.length_leaves]; exact i.isLt)

/-- Definitional expansion of `BinaryTree.leafAddr`. -/
theorem leafAddr_def (t : BinaryTree Unit) (i : Fin t.numLeaves) :
    t.leafAddr i = t.leaves[i.val]'(by rw [t.length_leaves]; exact i.isLt) := rfl

/-- The unique leaf of `.nil` has empty address `[]`. -/
@[simp, grind =] theorem leafAddr_nil (i : Fin (.nil : BinaryTree Unit).numLeaves) :
    (.nil : BinaryTree Unit).leafAddr i = [] := by
  rcases i with ⟨i, hi⟩; obtain rfl : i = 0 := by simpa using hi
  rfl

/-- For `i < l.numLeaves`, leaf `i` of `l △ r` prepends `false` to leaf `i` of `l`. -/
theorem leafAddr_node_left {l r : BinaryTree Unit} {i : Fin (l △ r).numLeaves}
    (hi : i.val < l.numLeaves) : (l △ r).leafAddr i = false :: l.leafAddr ⟨i.val, hi⟩ := by
  have hlen : i.val < (l.leaves.map (false :: ·)).length := by simp [hi]
  simp only [leafAddr, leaves_node]; rw [List.getElem_append_left hlen, List.getElem_map]

/-- For `l.numLeaves ≤ i`, leaf `i` of `l △ r` prepends `true` to leaf `i - l.numLeaves` of `r`. -/
theorem leafAddr_node_right {l r : BinaryTree Unit} {i : Fin (l △ r).numLeaves}
    (hi : l.numLeaves ≤ i.val) : (l △ r).leafAddr i =
      true :: r.leafAddr ⟨i.val - l.numLeaves, by have := i.isLt; simp at this; omega⟩ := by
  have hlen : (l.leaves.map (false :: ·)).length ≤ i.val := by simp [hi]
  simp only [leafAddr, leaves_node]; rw [List.getElem_append_right hlen, List.getElem_map]; simp

/-- Left-subtree `Fin.castAdd` specialization of `BinaryTree.leafAddr_node_left`. -/
@[simp] theorem leafAddr_node_castAdd (l r : BinaryTree Unit) (i : Fin l.numLeaves) :
    (l △ r).leafAddr (Fin.castAdd r.numLeaves i) = false :: l.leafAddr i :=
      leafAddr_node_left i.isLt

/-- Right-subtree `Fin.natAdd` specialization of `BinaryTree.leafAddr_node_right`. -/
@[simp] theorem leafAddr_node_natAdd (l r : BinaryTree Unit) (j : Fin r.numLeaves) :
    (l △ r).leafAddr (Fin.natAdd l.numLeaves j) = true :: r.leafAddr j := by
  simpa using leafAddr_node_right (l := l) (r := r) (i := Fin.natAdd l.numLeaves j)
    (Nat.le_add_right l.numLeaves j.val)

/-- Every `t.leafAddr i` belongs to `t.leaves`. -/
theorem leafAddr_mem_leaves (t : BinaryTree Unit) (i : Fin t.numLeaves) :
    t.leafAddr i ∈ t.leaves := List.getElem_mem _

/-- A binary word belongs to `t.leaves` if and only if it equals `t.leafAddr i` for some `i`. -/
theorem mem_leaves_iff_exists_leafAddr {t : BinaryTree Unit} {u : List Bool} :
    u ∈ t.leaves ↔ ∃ i : Fin t.numLeaves, t.leafAddr i = u := by
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨n, hn, hnu⟩ ↦ ⟨⟨n, t.length_leaves ▸ hn⟩, hnu⟩,
    fun ⟨⟨n, hn⟩, hnu⟩ ↦ ⟨n, by simpa using hn, hnu⟩⟩

/-- `BinaryTree.leafAddr t` is injective. -/
theorem leafAddr_injective (t : BinaryTree Unit) : Function.Injective t.leafAddr :=
  fun _ _ hij ↦ Fin.ext (t.nodup_leaves.getElem_inj_iff.mp hij)

/-- Equality of leaf addresses in `t` is equivalent to equality of leaf indices. -/
@[simp, grind =] theorem leafAddr_inj {t : BinaryTree Unit} {i j : Fin t.numLeaves} :
    t.leafAddr i = t.leafAddr j ↔ i = j := t.leafAddr_injective.eq_iff

/-- `BinaryTree.leafAddr` is strictly order-preserving and order-reflecting between the canonical
order on `Fin t.numLeaves` and `PiNat.AddrLt`. -/
@[simp] theorem addrLt_leafAddr_iff {t : BinaryTree Unit} {i j : Fin t.numLeaves} :
    PiNat.AddrLt (t.leafAddr i) (t.leafAddr j) ↔ i < j := by
  have hlt : ∀ {a b : Fin t.numLeaves}, a < b → PiNat.AddrLt (t.leafAddr a) (t.leafAddr b) :=
    fun {a b} hab ↦ List.pairwise_iff_getElem.mp t.pairwise_addrLt_leaves a.val b.val
      (by simp [a.isLt]) (by simp [b.isLt]) hab
  refine ⟨fun h ↦ ?_, hlt⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hij
  · exact False.elim (PiNat.AddrLt.irrefl _ h)
  · exact False.elim (PiNat.AddrLt.asymm h (hlt hji))

/-- Distinct leaf indices of `t` yield prefix-incomparable leaf addresses. -/
theorem incomparable_leafAddr_of_ne {t : BinaryTree Unit} {i j : Fin t.numLeaves} (hij : i ≠ j) :
    PiNat.Incomparable (t.leafAddr i) (t.leafAddr j) :=
  (lt_or_gt_of_ne hij).elim (fun h ↦ (addrLt_leafAddr_iff.mpr h).incomparable)
    (fun h ↦ (addrLt_leafAddr_iff.mpr h).incomparable.symm)

/-- Distinct binary words in `t.leaves` are prefix-incomparable. -/
theorem incomparable_of_mem_leaves {t : BinaryTree Unit} {u v : List Bool}
    (hu : u ∈ t.leaves) (hv : v ∈ t.leaves) (huv : u ≠ v) : PiNat.Incomparable u v := by
  obtain ⟨i, rfl⟩ := mem_leaves_iff_exists_leafAddr.mp hu
  obtain ⟨j, rfl⟩ := mem_leaves_iff_exists_leafAddr.mp hv
  exact incomparable_leafAddr_of_ne fun hij ↦ huv (congrArg t.leafAddr hij)

/-- Every bit of the leftmost leaf address `t.leafAddr ⟨0, t.numLeaves_pos⟩` equals `false`. -/
theorem eq_false_of_mem_leafAddr_zero (t : BinaryTree Unit) {b : Bool}
    (hb : b ∈ t.leafAddr ⟨0, t.numLeaves_pos⟩) : b = false := by
  induction t using BinaryTree.unitRecOn with
  | base => rw [leafAddr_nil] at hb; simp at hb
  | ind l r ihl _ =>
    rw [leafAddr_node_left l.numLeaves_pos] at hb; exact (List.mem_cons.mp hb).elim id ihl

/-- The all-`false` sequence `fun _ ↦ false` lies in the Cantor cone of leaf `0` of `t`. -/
theorem const_false_mem_wordCylinder_leafAddr_zero (t : BinaryTree Unit) :
    (fun _ ↦ false) ∈ PiNat.wordCylinder (t.leafAddr ⟨0, t.numLeaves_pos⟩) :=
  PiNat.mem_wordCylinder_iff.mpr fun _ hk ↦
    (t.eq_false_of_mem_leafAddr_zero (List.getElem_mem hk)).symm

/-- Every bit of the rightmost leaf address `t.leafAddr ⟨t.numLeaves - 1, _⟩` equals `true`. -/
theorem eq_true_of_mem_leafAddr_last (t : BinaryTree Unit) {b : Bool}
    (hb : b ∈ t.leafAddr ⟨t.numLeaves - 1, Nat.sub_lt t.numLeaves_pos Nat.one_pos⟩) :
    b = true := by
  induction t using BinaryTree.unitRecOn with
  | base => rw [leafAddr_nil] at hb; simp at hb
  | ind l r _ ihr =>
    have hr_pos := r.numLeaves_pos
    have hle : l.numLeaves ≤ (l △ r).numLeaves - 1 := by simp; omega
    rw [leafAddr_node_right hle] at hb
    have hidx : (l △ r).numLeaves - 1 - l.numLeaves = r.numLeaves - 1 := by simp; omega
    rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · refine ihr ?_; convert hb' using 2; ext; exact hidx.symm

/-- The all-`true` sequence `fun _ ↦ true` lies in the Cantor cone of the last leaf of `t`. -/
theorem const_true_mem_wordCylinder_leafAddr_last (t : BinaryTree Unit) :
    (fun _ ↦ true) ∈
      PiNat.wordCylinder (t.leafAddr ⟨t.numLeaves - 1, Nat.sub_lt t.numLeaves_pos Nat.one_pos⟩) :=
  PiNat.mem_wordCylinder_iff.mpr fun _ hk ↦
    (t.eq_true_of_mem_leafAddr_last (List.getElem_mem hk)).symm

/-! ### Canonical Cantor-space decomposition along a planar binary tree -/

/-- The index in `Fin t.numLeaves` of the unique leaf of `t` whose Cantor cone contains `x`. -/
def leafIdx : (t : BinaryTree Unit) → (ℕ → Bool) → Fin t.numLeaves
  | .nil, _ => ⟨0, Nat.zero_lt_one⟩
  | .node _ l r, x => match x 0 with
    | false => Fin.castAdd r.numLeaves (l.leafIdx fun n ↦ x (n + 1))
    | true => Fin.natAdd l.numLeaves (r.leafIdx fun n ↦ x (n + 1))

/-- Definitional expansion of `BinaryTree.leafIdx`. -/
theorem leafIdx_def (t : BinaryTree Unit) (x : ℕ → Bool) :
    t.leafIdx x = match t with
      | .nil => ⟨0, Nat.zero_lt_one⟩
      | .node _ l r => match x 0 with
        | false => Fin.castAdd r.numLeaves (l.leafIdx fun n ↦ x (n + 1))
        | true => Fin.natAdd l.numLeaves (r.leafIdx fun n ↦ x (n + 1)) := by
  cases t <;> rfl

/-- On `.nil`, `BinaryTree.leafIdx` is identically `0`. -/
@[simp, grind =] theorem leafIdx_nil (x : ℕ → Bool) :
    (.nil : BinaryTree Unit).leafIdx x = ⟨0, Nat.zero_lt_one⟩ := rfl

/-- When `x 0 = false`, `BinaryTree.leafIdx (l △ r) x` descends into `l`. -/
@[simp, grind =] theorem leafIdx_node_of_false {l r : BinaryTree Unit} {x : ℕ → Bool}
    (hx : x 0 = false) :
    (l △ r).leafIdx x = Fin.castAdd r.numLeaves (l.leafIdx fun n ↦ x (n + 1)) := by
  simp [leafIdx, hx]

/-- When `x 0 = true`, `BinaryTree.leafIdx (l △ r) x` descends into `r`. -/
@[simp, grind =] theorem leafIdx_node_of_true {l r : BinaryTree Unit} {x : ℕ → Bool}
    (hx : x 0 = true) :
    (l △ r).leafIdx x = Fin.natAdd l.numLeaves (r.leafIdx fun n ↦ x (n + 1)) := by
  simp [leafIdx, hx]

/-- The infinite binary tail remaining after stripping `t.leafAddr (t.leafIdx x)` from `x`. -/
def leafTail : BinaryTree Unit → (ℕ → Bool) → (ℕ → Bool)
  | .nil, x => x
  | .node _ l r, x => match x 0 with
    | false => l.leafTail fun n ↦ x (n + 1)
    | true => r.leafTail fun n ↦ x (n + 1)

/-- Definitional expansion of `BinaryTree.leafTail`. -/
theorem leafTail_def (t : BinaryTree Unit) (x : ℕ → Bool) :
    t.leafTail x = match t with
      | .nil => x
      | .node _ l r => match x 0 with
        | false => l.leafTail fun n ↦ x (n + 1)
        | true => r.leafTail fun n ↦ x (n + 1) := by
  cases t <;> rfl

/-- On `.nil`, `BinaryTree.leafTail` is the identity map on `ℕ → Bool`. -/
@[simp, grind =] theorem leafTail_nil (x : ℕ → Bool) : (.nil : BinaryTree Unit).leafTail x = x :=
  rfl

/-- When `x 0 = false`, `BinaryTree.leafTail (l △ r) x` shifts `x` into `l.leafTail`. -/
@[simp, grind =] theorem leafTail_node_of_false {l r : BinaryTree Unit} {x : ℕ → Bool}
    (hx : x 0 = false) : (l △ r).leafTail x = l.leafTail fun n ↦ x (n + 1) := by simp [leafTail, hx]

/-- When `x 0 = true`, `BinaryTree.leafTail (l △ r) x` shifts `x` into `r.leafTail`. -/
@[simp, grind =] theorem leafTail_node_of_true {l r : BinaryTree Unit} {x : ℕ → Bool}
    (hx : x 0 = true) : (l △ r).leafTail x = r.leafTail fun n ↦ x (n + 1) := by simp [leafTail, hx]

private lemma prependWord_singleton_shift {b : Bool} {x : ℕ → Bool} (hx : x 0 = b) :
    PiNat.prependWord [b] (fun n ↦ x (n + 1)) = x := by
  ext (_ | m)
  · simpa [hx] using PiNat.prependWord_apply_of_lt (w := [b])
      (x := fun n ↦ x (n + 1)) (n := 0) (by simp)
  · simpa [Nat.add_comm] using PiNat.prependWord_apply_length_add [b] (fun n ↦ x (n + 1)) m

/-- Prepending `t.leafAddr (t.leafIdx x)` to `t.leafTail x` recovers `x` for every
`x : ℕ → Bool`. -/
@[simp, grind =] theorem prependWord_leafAddr_leafTail (t : BinaryTree Unit) (x : ℕ → Bool) :
    PiNat.prependWord (t.leafAddr (t.leafIdx x)) (t.leafTail x) = x := by
  induction t using BinaryTree.unitRecOn generalizing x with
  | base => rw [leafAddr_nil, leafTail_nil, PiNat.prependWord_nil]
  | ind l r ihl ihr =>
    cases hx : x 0
    · rw [leafIdx_node_of_false hx, leafTail_node_of_false hx,
        show (l △ r).leafAddr _ = false :: _ from leafAddr_node_castAdd l r _,
        ← List.singleton_append, PiNat.prependWord_append, ihl, prependWord_singleton_shift hx]
    · rw [leafIdx_node_of_true hx, leafTail_node_of_true hx,
        show (l △ r).leafAddr _ = true :: _ from leafAddr_node_natAdd l r _,
        ← List.singleton_append, PiNat.prependWord_append, ihr, prependWord_singleton_shift hx]

/-- Every point `x : ℕ → Bool` lies in `PiNat.wordCylinder (t.leafAddr (t.leafIdx x))`. -/
theorem mem_wordCylinder_leafAddr_leafIdx (t : BinaryTree Unit) (x : ℕ → Bool) :
    x ∈ PiNat.wordCylinder (t.leafAddr (t.leafIdx x)) := by
  have h := PiNat.prependWord_mem_wordCylinder (t.leafAddr (t.leafIdx x)) (t.leafTail x)
  rwa [t.prependWord_leafAddr_leafTail x] at h

/-- Distinct leaves of `t` determine pairwise disjoint Cantor cones in `ℕ → Bool`. -/
theorem pairwise_disjoint_wordCylinder_leafAddr (t : BinaryTree Unit) :
    Pairwise fun i j : Fin t.numLeaves ↦
      Disjoint (PiNat.wordCylinder (t.leafAddr i)) (PiNat.wordCylinder (t.leafAddr j)) :=
  fun _ _ hij ↦ PiNat.disjoint_wordCylinder_iff_incomparable.mpr (t.incomparable_leafAddr_of_ne hij)

/-- A point `x : ℕ → Bool` belongs to `PiNat.wordCylinder (t.leafAddr i)` iff `t.leafIdx x = i`. -/
theorem mem_wordCylinder_leafAddr_iff (t : BinaryTree Unit) (i : Fin t.numLeaves) (x : ℕ → Bool) :
    x ∈ PiNat.wordCylinder (t.leafAddr i) ↔ t.leafIdx x = i := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ t.mem_wordCylinder_leafAddr_leafIdx x⟩
  by_contra hne
  exact Set.disjoint_left.mp (t.pairwise_disjoint_wordCylinder_leafAddr hne)
    (t.mem_wordCylinder_leafAddr_leafIdx x) hx

/-- `BinaryTree.leafIdx` recovers `i` on any sequence starting with `t.leafAddr i`. -/
@[simp, grind =] theorem leafIdx_prependWord (t : BinaryTree Unit) (i : Fin t.numLeaves)
    (w : ℕ → Bool) : t.leafIdx (PiNat.prependWord (t.leafAddr i) w) = i :=
  (t.mem_wordCylinder_leafAddr_iff i _).mp (PiNat.prependWord_mem_wordCylinder _ _)

/-- `BinaryTree.leafTail` recovers the suffix `w` on `PiNat.prependWord (t.leafAddr i) w`. -/
@[simp, grind =] theorem leafTail_prependWord (t : BinaryTree Unit) (i : Fin t.numLeaves)
    (w : ℕ → Bool) : t.leafTail (PiNat.prependWord (t.leafAddr i) w) = w := by
  apply PiNat.prependWord_injective (t.leafAddr i)
  have h := t.prependWord_leafAddr_leafTail (PiNat.prependWord (t.leafAddr i) w)
  rwa [t.leafIdx_prependWord i w] at h

/-- Coordinatewise formula for `BinaryTree.leafTail` in terms of the leaf-address length. -/
theorem leafTail_apply (t : BinaryTree Unit) (x : ℕ → Bool) (n : ℕ) :
    t.leafTail x n = x ((t.leafAddr (t.leafIdx x)).length + n) := by
  simpa using congrFun (t.prependWord_leafAddr_leafTail x) ((t.leafAddr (t.leafIdx x)).length + n)

/-- The Cantor cones of the leaves of `t` cover all of `ℕ → Bool`. -/
theorem iUnion_wordCylinder_leafAddr (t : BinaryTree Unit) :
    (⋃ i : Fin t.numLeaves, PiNat.wordCylinder (t.leafAddr i)) = Set.univ :=
  Set.eq_univ_of_forall fun x ↦
    Set.mem_iUnion.mpr ⟨t.leafIdx x, t.mem_wordCylinder_leafAddr_leafIdx x⟩

/-- The fiber `t.leafIdx ⁻¹' {i}` is the Cantor cone `PiNat.wordCylinder (t.leafAddr i)`. -/
@[simp] theorem preimage_leafIdx_singleton (t : BinaryTree Unit) (i : Fin t.numLeaves) :
    t.leafIdx ⁻¹' {i} = PiNat.wordCylinder (t.leafAddr i) := by
  ext x; simp [t.mem_wordCylinder_leafAddr_iff]

/-- Every singleton fiber `t.leafIdx ⁻¹' {i}` is clopen in `ℕ → Bool`. -/
theorem isClopen_preimage_leafIdx (t : BinaryTree Unit) (i : Fin t.numLeaves) :
    IsClopen (t.leafIdx ⁻¹' {i}) :=
  t.preimage_leafIdx_singleton i ▸ PiNat.isClopen_wordCylinder (t.leafAddr i)

/-- The leaf-index map `BinaryTree.leafIdx t` is continuous from `ℕ → Bool` to `Fin t.numLeaves`. -/
@[continuity, fun_prop] theorem continuous_leafIdx (t : BinaryTree Unit) : Continuous t.leafIdx :=
  IsLocallyConstant.continuous <| IsLocallyConstant.iff_isOpen_fiber.mpr fun i ↦
    (t.isClopen_preimage_leafIdx i).isOpen

/-- The leaf-tail map `BinaryTree.leafTail t` is continuous on `ℕ → Bool`. -/
@[continuity, fun_prop] theorem continuous_leafTail (t : BinaryTree Unit) : Continuous t.leafTail :=
  continuous_iff_continuousAt.mpr fun x ↦ by
    let i := t.leafIdx x
    have hcont : Continuous (fun y : ℕ → Bool ↦ fun n ↦ y ((t.leafAddr i).length + n)) :=
      continuous_pi fun _ ↦ continuous_apply _
    refine hcont.continuousAt.congr ?_
    filter_upwards [(PiNat.isOpen_wordCylinder (t.leafAddr i)).mem_nhds
      (t.mem_wordCylinder_leafAddr_leafIdx x)] with y hy
    have hyi : t.leafIdx y = i := (t.mem_wordCylinder_leafAddr_iff i y).mp hy
    ext n; rw [t.leafTail_apply y n, hyi]

/-! ### Grafting, caret splitting, refinement, common refinement, and cone partitions -/

/-- Replace the `i`-th leaf of `t` (in left-to-right order) with the subtree `sub`. -/
def graftAtLeaf : (t : BinaryTree Unit) → Fin t.numLeaves → BinaryTree Unit → BinaryTree Unit
  | .nil, _, sub => sub
  | .node _ l r, i, sub =>
    if h : i.val < l.numLeaves then (l.graftAtLeaf ⟨i.val, h⟩ sub) △ r
    else l △ (r.graftAtLeaf ⟨i.val - l.numLeaves, by have := i.isLt; simp at this; omega⟩ sub)

/-- Definitional expansion of `BinaryTree.graftAtLeaf`. -/
theorem graftAtLeaf_def (t : BinaryTree Unit) (i : Fin t.numLeaves) (sub : BinaryTree Unit) :
    t.graftAtLeaf i sub = match t, i with
      | .nil, _ => sub
      | .node _ l r, i =>
        if h : i.val < l.numLeaves then (l.graftAtLeaf ⟨i.val, h⟩ sub) △ r
        else l △ (r.graftAtLeaf
          ⟨i.val - l.numLeaves, by have := i.isLt; simp at this; omega⟩ sub) := by
  cases t <;> rfl

/-- Grafting `sub` at the unique leaf of `.nil` returns `sub`. -/
@[simp, grind =] theorem graftAtLeaf_nil (i : Fin (.nil : BinaryTree Unit).numLeaves)
    (sub : BinaryTree Unit) : (.nil : BinaryTree Unit).graftAtLeaf i sub = sub := rfl

/-- Grafting at a leaf index `i < l.numLeaves` of `l △ r` grafts inside `l`. -/
theorem graftAtLeaf_node_left {l r : BinaryTree Unit} {i : Fin (l △ r).numLeaves}
    (hi : i.val < l.numLeaves) (sub : BinaryTree Unit) :
    (l △ r).graftAtLeaf i sub = (l.graftAtLeaf ⟨i.val, hi⟩ sub) △ r := dite_eq_left hi

/-- Grafting at a leaf index `l.numLeaves ≤ i` of `l △ r` grafts inside `r`. -/
theorem graftAtLeaf_node_right {l r : BinaryTree Unit} {i : Fin (l △ r).numLeaves}
    (hi : l.numLeaves ≤ i.val) (sub : BinaryTree Unit) : (l △ r).graftAtLeaf i sub =
      l △ (r.graftAtLeaf ⟨i.val - l.numLeaves, by have := i.isLt; simp at this; omega⟩ sub) :=
  dite_eq_right (not_lt.mpr hi)

/-- `Fin.castAdd` specialization of `BinaryTree.graftAtLeaf_node_left`. -/
@[simp] theorem graftAtLeaf_node_castAdd (l r : BinaryTree Unit) (i : Fin l.numLeaves)
    (sub : BinaryTree Unit) :
    (l △ r).graftAtLeaf (Fin.castAdd r.numLeaves i) sub = (l.graftAtLeaf i sub) △ r :=
  graftAtLeaf_node_left i.isLt sub

/-- `Fin.natAdd` specialization of `BinaryTree.graftAtLeaf_node_right`. -/
@[simp] theorem graftAtLeaf_node_natAdd (l r : BinaryTree Unit) (j : Fin r.numLeaves)
    (sub : BinaryTree Unit) :
    (l △ r).graftAtLeaf (Fin.natAdd l.numLeaves j) sub = l △ (r.graftAtLeaf j sub) := by
  simpa using graftAtLeaf_node_right (l := l) (r := r) (i := Fin.natAdd l.numLeaves j)
    (Nat.le_add_right l.numLeaves j.val) sub

/-- Grafting `.nil` at any leaf of `t` leaves `t` unchanged. -/
@[simp] theorem graftAtLeaf_nil_right (t : BinaryTree Unit) (i : Fin t.numLeaves) :
    t.graftAtLeaf i .nil = t := by
  induction t using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl ihr =>
    by_cases h : i.val < l.numLeaves
    · simp [graftAtLeaf_node_left h, ihl]
    · simp [graftAtLeaf_node_right (le_of_not_gt h), ihr]

/-- Grafting `sub` at any leaf of `t` replaces one leaf with `sub.numLeaves` leaves. -/
@[simp, grind =] theorem numLeaves_graftAtLeaf (t : BinaryTree Unit) (i : Fin t.numLeaves)
    (sub : BinaryTree Unit) :
    (t.graftAtLeaf i sub).numLeaves = t.numLeaves - 1 + sub.numLeaves := by
  induction t using BinaryTree.unitRecOn with
  | base => simp
  | ind l r ihl ihr =>
    have hl_pos := l.numLeaves_pos; have hr_pos := r.numLeaves_pos
    by_cases h : i.val < l.numLeaves
    · rw [graftAtLeaf_node_left h, numLeaves, ihl]; simp only [numLeaves]; omega
    · rw [graftAtLeaf_node_right (le_of_not_gt h), numLeaves, ihr]; simp only [numLeaves]; omega

/-- Subtraction-free form of `BinaryTree.numLeaves_graftAtLeaf` via `sub.numNodes`. -/
theorem numLeaves_graftAtLeaf_eq_add_numNodes (t : BinaryTree Unit) (i : Fin t.numLeaves)
    (sub : BinaryTree Unit) : (t.graftAtLeaf i sub).numLeaves = t.numLeaves + sub.numNodes := by
  have ht := t.numLeaves_pos; have hsub := sub.numLeaves_eq_numNodes_succ
  rw [numLeaves_graftAtLeaf, hsub]; omega

/-- Explicit leaf-list formula for `BinaryTree.graftAtLeaf`: leaf `i` is replaced in-place by
`sub.leaves` prefixed with `t.leafAddr i`. -/
theorem leaves_graftAtLeaf (t : BinaryTree Unit) (i : Fin t.numLeaves) (sub : BinaryTree Unit) :
    (t.graftAtLeaf i sub).leaves =
      t.leaves.take i.val ++ sub.leaves.map (t.leafAddr i ++ ·) ++ t.leaves.drop (i.val + 1) := by
  induction t using BinaryTree.unitRecOn with
  | base =>
    have hi0 : i.val = 0 := by simpa using i.isLt
    rw [graftAtLeaf_nil, leafAddr_nil, leaves_nil, hi0]; simp
  | ind l r ihl ihr =>
    by_cases h : i.val < l.numLeaves
    · rw [graftAtLeaf_node_left h, leaves_node, ihl, leafAddr_node_left h]
      have hlen_le : i.val ≤ (l.leaves.map (false :: ·)).length := by simp [h.le]
      have hlen_succ : i.val + 1 ≤ (l.leaves.map (false :: ·)).length := by simp; omega
      simp only [leaves_node]
      rw [List.take_append_of_le_length hlen_le, List.drop_append_of_le_length hlen_succ,
        ← List.map_take, ← List.map_drop]
      simp [List.map_append, List.map_map, List.append_assoc, Function.comp_def]
    · have hle : l.numLeaves ≤ i.val := le_of_not_gt h
      rw [graftAtLeaf_node_right hle, leaves_node, ihr, leafAddr_node_right hle]
      have htake_eq : (l △ r).leaves.take i.val =
          l.leaves.map (false :: ·) ++ (r.leaves.take (i.val - l.numLeaves)).map (true :: ·) := by
        have hk : i.val = (l.leaves.map (false :: ·)).length + (i.val - l.numLeaves) := by
          simp; omega
        conv_lhs => rw [leaves_node, hk]
        simp [List.take_append, List.map_take]
      have hdrop_eq : (l △ r).leaves.drop (i.val + 1) =
          (r.leaves.drop (i.val - l.numLeaves + 1)).map (true :: ·) := by
        have hk : i.val + 1 = (l.leaves.map (false :: ·)).length + (i.val - l.numLeaves + 1) := by
          simp; omega
        conv_lhs => rw [leaves_node, hk]
        simp [List.drop_append, List.map_drop]
      rw [htake_eq, hdrop_eq]
      simp [List.map_append, List.map_map, List.append_assoc, Function.comp_def]

/-- Split the `i`-th leaf of `t` into a two-leaf caret `.nil △ .nil`. -/
def splitLeaf (t : BinaryTree Unit) (i : Fin t.numLeaves) : BinaryTree Unit :=
  t.graftAtLeaf i (.nil △ .nil)

/-- Definitional expansion of `BinaryTree.splitLeaf`. -/
theorem splitLeaf_def (t : BinaryTree Unit) (i : Fin t.numLeaves) :
    t.splitLeaf i = t.graftAtLeaf i (.nil △ .nil) := rfl

/-- Splitting a single leaf increases `numLeaves` by `1`. -/
@[simp, grind =] theorem numLeaves_splitLeaf (t : BinaryTree Unit) (i : Fin t.numLeaves) :
    (t.splitLeaf i).numLeaves = t.numLeaves + 1 := by
  rw [splitLeaf, numLeaves_graftAtLeaf_eq_add_numNodes]; simp

/-- Explicit leaf-list formula for `BinaryTree.splitLeaf`: leaf `i` is replaced by the pair
`t.leafAddr i ++ [false]` and `t.leafAddr i ++ [true]`. -/
theorem leaves_splitLeaf (t : BinaryTree Unit) (i : Fin t.numLeaves) :
    (t.splitLeaf i).leaves = t.leaves.take i.val ++
      [t.leafAddr i ++ [false], t.leafAddr i ++ [true]] ++ t.leaves.drop (i.val + 1) := by
  simpa [splitLeaf] using t.leaves_graftAtLeaf i (.nil △ .nil)

/-- Strictly before the split index `i`, `t.splitLeaf i` preserves leaf addresses. -/
theorem leafAddr_splitLeaf_of_lt {t : BinaryTree Unit} {i : Fin t.numLeaves}
    {k : Fin (t.splitLeaf i).numLeaves} (hk : k.val < i.val) :
    (t.splitLeaf i).leafAddr k = t.leafAddr ⟨k.val, lt_trans hk i.isLt⟩ := by
  have htake_len : (t.leaves.take i.val).length = i.val :=
    List.length_take_of_le (by rw [t.length_leaves]; exact i.isLt.le)
  rw [leafAddr_def]; simp only [leaves_splitLeaf, List.append_assoc]
  rw [List.getElem_append_left (by omega), List.getElem_take]; rfl

/-- At the split index `i`, `t.splitLeaf i` has left child address `t.leafAddr i ++ [false]`. -/
@[simp] theorem leafAddr_splitLeaf_left (t : BinaryTree Unit) (i : Fin t.numLeaves)
    (h : i.val < (t.splitLeaf i).numLeaves) :
    (t.splitLeaf i).leafAddr ⟨i.val, h⟩ = t.leafAddr i ++ [false] := by
  have htake_len : (t.leaves.take i.val).length = i.val :=
    List.length_take_of_le (by rw [t.length_leaves]; exact i.isLt.le)
  rw [leafAddr_def]; simp only [leaves_splitLeaf, List.append_assoc]
  rw [List.getElem_append_right (by omega)]; simp [htake_len]

/-- At index `i + 1`, `t.splitLeaf i` has right child address `t.leafAddr i ++ [true]`. -/
@[simp] theorem leafAddr_splitLeaf_right (t : BinaryTree Unit) (i : Fin t.numLeaves)
    (h : i.val + 1 < (t.splitLeaf i).numLeaves) :
    (t.splitLeaf i).leafAddr ⟨i.val + 1, h⟩ = t.leafAddr i ++ [true] := by
  have htake_len : (t.leaves.take i.val).length = i.val :=
    List.length_take_of_le (by rw [t.length_leaves]; exact i.isLt.le)
  rw [leafAddr_def]; simp only [leaves_splitLeaf, List.append_assoc]
  rw [List.getElem_append_right (by omega)]; simp

/-- Strictly above `i + 1`, `t.splitLeaf i` shifts leaf indices up by `1`. -/
theorem leafAddr_splitLeaf_of_gt {t : BinaryTree Unit} {i : Fin t.numLeaves}
    {k : Fin (t.splitLeaf i).numLeaves} (hk : i.val + 1 < k.val) : (t.splitLeaf i).leafAddr k =
      t.leafAddr ⟨k.val - 1, by have hk2 := k.isLt.trans_eq (t.numLeaves_splitLeaf i); omega⟩ := by
  have htake_len : (t.leaves.take i.val).length = i.val :=
    List.length_take_of_le (by rw [t.length_leaves]; exact i.isLt.le)
  have hleft_len : (t.leaves.take i.val ++
      [t.leafAddr i ++ [false], t.leafAddr i ++ [true]]).length = i.val + 2 := by simp [htake_len]
  rw [leafAddr_def]; simp only [leaves_splitLeaf]
  rw [List.getElem_append_right (by omega), List.getElem_drop]
  dsimp only [leafAddr] at hleft_len ⊢; congr 1; omega

/-- Planar binary tree refinement: `IsRefinement t₁ t₂` holds when every leaf address of `t₂`
extends some leaf address of `t₁`. -/
def IsRefinement (t₁ t₂ : BinaryTree Unit) : Prop := ∀ v ∈ t₂.leaves, ∃ u ∈ t₁.leaves, u <+: v

/-- Definitional expansion of `BinaryTree.IsRefinement`. -/
theorem isRefinement_def (t₁ t₂ : BinaryTree Unit) :
    IsRefinement t₁ t₂ = ∀ v ∈ t₂.leaves, ∃ u ∈ t₁.leaves, u <+: v := rfl

/-- Logical equivalence unfolding `BinaryTree.IsRefinement`. -/
@[grind =] theorem isRefinement_iff {t₁ t₂ : BinaryTree Unit} :
    IsRefinement t₁ t₂ ↔ ∀ v ∈ t₂.leaves, ∃ u ∈ t₁.leaves, u <+: v := Iff.rfl

/-- Tree refinement `BinaryTree.IsRefinement` is reflexive. -/
theorem IsRefinement.refl (t : BinaryTree Unit) : IsRefinement t t :=
  fun v hv ↦ ⟨v, hv, List.prefix_refl v⟩

/-- Tree refinement `BinaryTree.IsRefinement` is transitive. -/
theorem IsRefinement.trans {t₁ t₂ t₃ : BinaryTree Unit}
    (h₁₂ : IsRefinement t₁ t₂) (h₂₃ : IsRefinement t₂ t₃) : IsRefinement t₁ t₃ :=
  fun w hw ↦ let ⟨v, hv, hvw⟩ := h₂₃ w hw; let ⟨u, hu, huv⟩ := h₁₂ v hv; ⟨u, hu, huv.trans hvw⟩

/-- Every planar binary tree refines `.nil`. -/
@[simp] theorem isRefinement_nil_left (t : BinaryTree Unit) : IsRefinement .nil t :=
  fun _ _ ↦ ⟨[], by simp, List.nil_prefix⟩

/-- Only `.nil` is refined by `.nil`. -/
@[simp] theorem isRefinement_nil_right_iff {t : BinaryTree Unit} : IsRefinement t .nil ↔ t = .nil :=
  ⟨fun h ↦ let ⟨_, hu, hpre⟩ := h [] (by simp)
    nil_mem_leaves_iff.mp ((List.prefix_nil.mp hpre) ▸ hu),
   fun h ↦ h ▸ IsRefinement.refl .nil⟩

/-- Nodewise decomposition of `BinaryTree.IsRefinement`: `l₁ △ r₁` is refined by `l₂ △ r₂` if and
only if `l₂` refines `l₁` and `r₂` refines `r₁`. -/
@[simp] theorem isRefinement_node_node_iff {l₁ r₁ l₂ r₂ : BinaryTree Unit} :
    IsRefinement (l₁ △ r₁) (l₂ △ r₂) ↔ IsRefinement l₁ l₂ ∧ IsRefinement r₁ r₂ := by
  constructor
  · refine fun h ↦ ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
    · obtain ⟨u, hu, huv⟩ := h (false :: v) (by simp [hv])
      rcases (by simpa using hu : (∃ u' ∈ l₁.leaves, false :: u' = u) ∨
          ∃ u' ∈ r₁.leaves, true :: u' = u) with ⟨u', hu', rfl⟩ | ⟨u', _, rfl⟩
      · exact ⟨u', hu', by simpa using huv⟩
      · simp at huv
    · obtain ⟨u, hu, huv⟩ := h (true :: v) (by simp [hv])
      rcases (by simpa using hu : (∃ u' ∈ l₁.leaves, false :: u' = u) ∨
          ∃ u' ∈ r₁.leaves, true :: u' = u) with ⟨u', _, rfl⟩ | ⟨u', hu', rfl⟩
      · simp at huv
      · exact ⟨u', hu', by simpa using huv⟩
  · rintro ⟨hl, hr⟩ w hw
    rcases (by simpa using hw : (∃ v ∈ l₂.leaves, false :: v = w) ∨
        ∃ v ∈ r₂.leaves, true :: v = w) with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · obtain ⟨u, hu, huv⟩ := hl v hv; exact ⟨false :: u, by simp [hu], by simpa using huv⟩
    · obtain ⟨u, hu, huv⟩ := hr v hv; exact ⟨true :: u, by simp [hu], by simpa using huv⟩

/-- Tree refinement `BinaryTree.IsRefinement` is antisymmetric. -/
theorem IsRefinement.antisymm {t₁ t₂ : BinaryTree Unit}
    (h₁₂ : IsRefinement t₁ t₂) (h₂₁ : IsRefinement t₂ t₁) : t₁ = t₂ := by
  induction t₁ using BinaryTree.unitRecOn generalizing t₂ with
  | base => exact (isRefinement_nil_right_iff.mp h₂₁).symm
  | ind l₁ r₁ ihl ihr =>
    rcases t₂ with _ | ⟨⟨⟩, l₂, r₂⟩
    · exact isRefinement_nil_right_iff.mp h₁₂
    · obtain ⟨hl₁₂, hr₁₂⟩ := isRefinement_node_node_iff.mp h₁₂
      obtain ⟨hl₂₁, hr₂₁⟩ := isRefinement_node_node_iff.mp h₂₁
      rw [ihl hl₁₂ hl₂₁, ihr hr₁₂ hr₂₁]

/-- Grafting any subtree `sub` at leaf `i` of `t` yields a refinement of `t`. -/
theorem isRefinement_graftAtLeaf (t : BinaryTree Unit) (i : Fin t.numLeaves)
    (sub : BinaryTree Unit) : IsRefinement t (t.graftAtLeaf i sub) := by
  intro v hv; rw [leaves_graftAtLeaf] at hv; simp only [List.mem_append, List.mem_map] at hv
  rcases hv with (hv | ⟨_, _, rfl⟩) | hv
  · exact ⟨v, List.mem_of_mem_take hv, List.prefix_refl v⟩
  · exact ⟨t.leafAddr i, t.leafAddr_mem_leaves i, List.prefix_append _ _⟩
  · exact ⟨v, List.mem_of_mem_drop hv, List.prefix_refl v⟩

/-- Splitting leaf `i` of `t` via `BinaryTree.splitLeaf` yields a refinement of `t`. -/
theorem isRefinement_splitLeaf (t : BinaryTree Unit) (i : Fin t.numLeaves) :
    IsRefinement t (t.splitLeaf i) := t.isRefinement_graftAtLeaf i (.nil △ .nil)

/-- Multi-step caret-splitting relation on planar binary trees: `SplitStar t₁ t₂` holds when `t₂`
is obtained from `t₁` by zero or more single-leaf splits `BinaryTree.splitLeaf`. -/
inductive SplitStar (t₁ : BinaryTree Unit) : BinaryTree Unit → Prop
  | refl : SplitStar t₁ t₁
  | step {t₂ : BinaryTree Unit} :
      SplitStar t₁ t₂ → (i : Fin t₂.numLeaves) → SplitStar t₁ (t₂.splitLeaf i)

/-- Multi-step caret splitting `BinaryTree.SplitStar` is transitive. -/
theorem SplitStar.trans {t₁ t₂ t₃ : BinaryTree Unit}
    (h₁₂ : SplitStar t₁ t₂) (h₂₃ : SplitStar t₂ t₃) : SplitStar t₁ t₃ := by
  induction h₂₃ with
  | refl => exact h₁₂
  | step _ i ih => exact ih.step i

private lemma SplitStar.node_left {l₁ l₂ : BinaryTree Unit} (r : BinaryTree Unit)
    (h : SplitStar l₁ l₂) : SplitStar (l₁ △ r) (l₂ △ r) := by
  induction h with
  | refl => exact .refl
  | @step l' _ i ih =>
    have heq : (l'.splitLeaf i) △ r = (l' △ r).splitLeaf (Fin.castAdd r.numLeaves i) := by
      simp [splitLeaf]
    exact heq ▸ ih.step (Fin.castAdd r.numLeaves i)

private lemma SplitStar.node_right (l : BinaryTree Unit) {r₁ r₂ : BinaryTree Unit}
    (h : SplitStar r₁ r₂) : SplitStar (l △ r₁) (l △ r₂) := by
  induction h with
  | refl => exact .refl
  | @step r' _ j ih =>
    have heq : l △ (r'.splitLeaf j) = (l △ r').splitLeaf (Fin.natAdd l.numLeaves j) := by
      simp [splitLeaf]
    exact heq ▸ ih.step (Fin.natAdd l.numLeaves j)

private lemma splitStar_nil_left (t : BinaryTree Unit) : SplitStar .nil t := by
  induction t using BinaryTree.unitRecOn with
  | base => exact .refl
  | ind l r ihl ihr =>
    exact (SplitStar.refl.step ⟨0, (.nil : BinaryTree Unit).numLeaves_pos⟩).trans
      ((ihl.node_left .nil).trans (ihr.node_right l))

/-- A tree `t₂` refines `t₁` (`BinaryTree.IsRefinement t₁ t₂`) if and only if `t₂` is obtained from
`t₁` by a finite sequence of single-leaf splits (`BinaryTree.SplitStar t₁ t₂`). -/
theorem isRefinement_iff_splitStar {t₁ t₂ : BinaryTree Unit} :
    IsRefinement t₁ t₂ ↔ SplitStar t₁ t₂ := by
  constructor
  · intro h
    induction t₁ using BinaryTree.unitRecOn generalizing t₂ with
    | base => exact splitStar_nil_left t₂
    | ind l₁ r₁ ihl ihr =>
      rcases t₂ with _ | ⟨⟨⟩, l₂, r₂⟩
      · exact False.elim (by simpa using isRefinement_nil_right_iff.mp h)
      · obtain ⟨hl, hr⟩ := isRefinement_node_node_iff.mp h
        exact ((ihl hl).node_left r₁).trans ((ihr hr).node_right l₂)
  · intro h; induction h with
    | refl => exact IsRefinement.refl _
    | step _ i ih => exact ih.trans (isRefinement_splitLeaf _ i)

/-- Every refinement increases or preserves `numLeaves`. -/
theorem IsRefinement.numLeaves_le {t₁ t₂ : BinaryTree Unit} (h : IsRefinement t₁ t₂) :
    t₁.numLeaves ≤ t₂.numLeaves := by
  have hstar := isRefinement_iff_splitStar.mp h; clear h
  induction hstar with
  | refl => exact le_rfl
  | step _ i ih => rw [numLeaves_splitLeaf]; exact Nat.le_succ_of_le ih

/-- The least common refinement (superposition) of two planar binary trees `t₁` and `t₂`. -/
def supTree : BinaryTree Unit → BinaryTree Unit → BinaryTree Unit
  | .nil, t => t
  | .node _ l r, .nil => l △ r
  | .node _ l₁ r₁, .node _ l₂ r₂ => (supTree l₁ l₂) △ (supTree r₁ r₂)

/-- Definitional expansion of `BinaryTree.supTree`. -/
theorem supTree_def (t₁ t₂ : BinaryTree Unit) :
    supTree t₁ t₂ = match t₁, t₂ with
      | .nil, t => t
      | .node _ l r, .nil => l △ r
      | .node _ l₁ r₁, .node _ l₂ r₂ => (supTree l₁ l₂) △ (supTree r₁ r₂) := by
  cases t₁ <;> cases t₂ <;> rfl

/-- `.nil` is a left identity for `BinaryTree.supTree`. -/
@[simp, grind =] theorem supTree_nil_left (t : BinaryTree Unit) : supTree .nil t = t := rfl

/-- `.nil` is a right identity for `BinaryTree.supTree`. -/
@[simp, grind =] theorem supTree_nil_right (t : BinaryTree Unit) : supTree t .nil = t := by
  rcases t with _ | ⟨⟨⟩, _, _⟩ <;> rfl

/-- Nodewise recursion rule for `BinaryTree.supTree`. -/
@[simp, grind =] theorem supTree_node_node (l₁ r₁ l₂ r₂ : BinaryTree Unit) :
    supTree (l₁ △ r₁) (l₂ △ r₂) = (supTree l₁ l₂) △ (supTree r₁ r₂) := rfl

/-- Superposition `BinaryTree.supTree` is commutative. -/
theorem supTree_comm (t₁ t₂ : BinaryTree Unit) : supTree t₁ t₂ = supTree t₂ t₁ := by
  induction t₁ using BinaryTree.unitRecOn generalizing t₂ with
  | base => simp
  | ind l₁ r₁ ihl ihr => rcases t₂ with _ | ⟨⟨⟩, l₂, r₂⟩ <;> simp [ihl, ihr]

/-- Superposition `BinaryTree.supTree` is idempotent. -/
@[simp] theorem supTree_idem (t : BinaryTree Unit) : supTree t t = t := by
  induction t using BinaryTree.unitRecOn with
  | base => rfl
  | ind l r ihl ihr => simp [ihl, ihr]

/-- `BinaryTree.supTree t₁ t₂` refines `t₁`. -/
theorem isRefinement_supTree_left (t₁ t₂ : BinaryTree Unit) : IsRefinement t₁ (supTree t₁ t₂) := by
  induction t₁ using BinaryTree.unitRecOn generalizing t₂ with
  | base => exact isRefinement_nil_left _
  | ind l₁ r₁ ihl ihr =>
    rcases t₂ with _ | ⟨⟨⟩, l₂, r₂⟩
    · exact IsRefinement.refl _
    · exact isRefinement_node_node_iff.mpr ⟨ihl l₂, ihr r₂⟩

/-- `BinaryTree.supTree t₁ t₂` refines `t₂`. -/
theorem isRefinement_supTree_right (t₁ t₂ : BinaryTree Unit) : IsRefinement t₂ (supTree t₁ t₂) :=
  supTree_comm t₁ t₂ ▸ isRefinement_supTree_left t₂ t₁

/-- `BinaryTree.supTree t₁ t₂` is the least upper bound of `t₁` and `t₂` under
`BinaryTree.IsRefinement`. -/
theorem supTree_minimal {t₁ t₂ t₃ : BinaryTree Unit}
    (h₁ : IsRefinement t₁ t₃) (h₂ : IsRefinement t₂ t₃) : IsRefinement (supTree t₁ t₂) t₃ := by
  induction t₁ using BinaryTree.unitRecOn generalizing t₂ t₃ with
  | base => simpa using h₂
  | ind l₁ r₁ ihl ihr =>
    rcases t₂ with _ | ⟨⟨⟩, l₂, r₂⟩
    · simpa using h₁
    · rcases t₃ with _ | ⟨⟨⟩, l₃, r₃⟩
      · exact False.elim (by simpa using isRefinement_nil_right_iff.mp h₁)
      · obtain ⟨hl₁, hr₁⟩ := isRefinement_node_node_iff.mp h₁
        obtain ⟨hl₂, hr₂⟩ := isRefinement_node_node_iff.mp h₂
        exact isRefinement_node_node_iff.mpr ⟨ihl hl₁ hl₂, ihr hr₁ hr₂⟩

private lemma exists_tree_of_pairwise_incomparable_aux (N : ℕ) (S : Finset (List Bool))
    (hS : (S : Set (List Bool)).Pairwise PiNat.Incomparable) (hN : ∀ u ∈ S, u.length ≤ N) :
    ∃ t : BinaryTree Unit, ∀ u ∈ S, u ∈ t.leaves := by
  induction N generalizing S with
  | zero =>
    refine ⟨.nil, fun u hu ↦ ?_⟩
    have hlen := hN u hu; rw [Nat.le_zero, List.length_eq_zero_iff] at hlen; simp [hlen]
  | succ N ih =>
    by_cases hnil : [] ∈ S
    · refine ⟨.nil, fun u hu ↦ ?_⟩
      by_cases hu_nil : u = []
      · simp [hu_nil]
      · exact False.elim ((hS hu hnil hu_nil).2 List.nil_prefix)
    · have hpre_inc (b : Bool) :
          ((S.preimage (b :: ·) List.cons_injective.injOn : Finset (List Bool)) :
            Set (List Bool)).Pairwise PiNat.Incomparable := fun u hu v hv huv ↦ by
        have hbu : (b :: u) ∈ S := Finset.mem_preimage.mp hu
        have hbv : (b :: v) ∈ S := Finset.mem_preimage.mp hv
        have hbne : (b :: u) ≠ (b :: v) := fun h ↦ huv (List.cons.inj h).2
        simpa using PiNat.incomparable_append_left (w := [b]).mp (hS hbu hbv hbne)
      obtain ⟨l, hl⟩ := ih _ (hpre_inc false) fun u hu ↦ by
        have hlen := hN (false :: u) (Finset.mem_preimage.mp hu); simp at hlen; omega
      obtain ⟨r, hr⟩ := ih _ (hpre_inc true) fun u hu ↦ by
        have hlen := hN (true :: u) (Finset.mem_preimage.mp hu); simp at hlen; omega
      refine ⟨l △ r, fun u hu ↦ ?_⟩
      rcases u with _ | ⟨_ | _, u'⟩
      · exact False.elim (hnil hu)
      · simp [hl u' (Finset.mem_preimage.mpr hu)]
      · simp [hr u' (Finset.mem_preimage.mpr hu)]

/-- **Antichain completion**: any finite set `S : Finset (List Bool)` of pairwise
prefix-incomparable binary addresses can be extended to the leaf set of some planar binary tree
`t : BinaryTree Unit`. -/
theorem exists_tree_of_pairwise_incomparable {S : Finset (List Bool)}
    (hS : (S : Set (List Bool)).Pairwise PiNat.Incomparable) :
    ∃ t : BinaryTree Unit, ∀ u ∈ S, u ∈ t.leaves :=
  exists_tree_of_pairwise_incomparable_aux (S.sup List.length) S hS fun _ hu ↦
    Finset.le_sup (f := List.length) hu

/-- A planar binary tree is uniquely determined by the `Finset` of its leaf addresses. -/
theorem leaves_toFinset_injective :
    Function.Injective fun t : BinaryTree Unit ↦ t.leaves.toFinset := by
  intro t₁ t₂ h; change t₁.leaves.toFinset = t₂.leaves.toFinset at h
  refine IsRefinement.antisymm (fun v hv ↦ ⟨v, ?_, List.prefix_refl v⟩)
    (fun u hu ↦ ⟨u, ?_, List.prefix_refl u⟩)
  · exact List.mem_toFinset.mp (h ▸ List.mem_toFinset.mpr hv)
  · exact List.mem_toFinset.mp (h.symm ▸ List.mem_toFinset.mpr hu)

/-- The cardinality of `t.leaves.toFinset` equals `t.numLeaves`. -/
@[simp] theorem card_leaves_toFinset (t : BinaryTree Unit) :
    t.leaves.toFinset.card = t.numLeaves := by
  rw [List.toFinset_card_of_nodup t.nodup_leaves, t.length_leaves]

/-- **Cone-partition reconstruction**: every finite set `S : Finset (List Bool)` of pairwise
prefix-incomparable binary addresses whose Cantor cones cover `ℕ → Bool` is the leaf-address set of
a unique planar binary tree `t : BinaryTree Unit`. -/
theorem exists_unique_tree_of_cone_partition {S : Finset (List Bool)}
    (hS : (S : Set (List Bool)).Pairwise PiNat.Incomparable)
    (hcov : (⋃ u ∈ S, PiNat.wordCylinder u) = Set.univ) :
    ∃! t : BinaryTree Unit, t.leaves.toFinset = S := by
  obtain ⟨t, ht⟩ := exists_tree_of_pairwise_incomparable hS
  have ht_eq : t.leaves.toFinset = S := by
    ext v; rw [List.mem_toFinset]; refine ⟨fun hv ↦ ?_, fun hv ↦ ht v hv⟩
    obtain ⟨x, hx⟩ := PiNat.wordCylinder_nonempty (α := Bool) v
    have hx_univ : x ∈ ⋃ u ∈ S, PiNat.wordCylinder u := hcov ▸ Set.mem_univ x
    obtain ⟨u, huS, hxu⟩ := Set.mem_iUnion₂.mp hx_univ
    by_cases huv : v = u
    · exact huv ▸ huS
    · have hdisj := PiNat.disjoint_wordCylinder_iff_incomparable.mpr
        (t.incomparable_of_mem_leaves hv (ht u huS) huv)
      exact False.elim (Set.disjoint_left.mp hdisj hx hxu)
  exact ⟨t, ht_eq, fun _ ht' ↦ leaves_toFinset_injective (ht'.trans ht_eq.symm)⟩

end BinaryTree
