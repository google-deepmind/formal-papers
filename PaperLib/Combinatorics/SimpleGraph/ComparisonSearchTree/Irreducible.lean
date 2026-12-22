/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.ComparisonSearchTree.Basic

/-!
# Irreducibility, Key Normalization, and Optimal Two-Way Comparison Search Trees

This module develops irreducibility (`PaperLib.TwoWaySearchTree.IsIrreducibleOn`),
redundant-branch splicing (`PaperLib.TwoWaySearchTree.spliceRedundant`), key normalization
(`PaperLib.TwoWaySearchTree.IsNormalOn`, `PaperLib.TwoWaySearchTree.normalizeKeys`), the finite
constructible family of normal trees (`PaperLib.TwoWaySearchTree.normalTreesOn`), existence of
optimal trees (`PaperLib.TwoWaySearchTree.IsOptimalOn`), subtree optimality, and preservation
under order isomorphisms and order-dual reflection.

## Main declarations

- `PaperLib.TwoWaySearchTree.IsIrreducibleOn`: recursive invariant prohibiting empty query
  branches.
- `PaperLib.TwoWaySearchTree.spliceRedundant`: redundant-branch elimination preserving search
  validity and never increasing query depths.
- `PaperLib.TwoWaySearchTree.IsNormalOn`, `PaperLib.TwoWaySearchTree.normalizeKeys`:
  key-normalized trees whose less-than split keys all belong to the active key set.
- `PaperLib.TwoWaySearchTree.normalTreesOn`: finite nonempty `Finset` of all normal trees on a
  nonempty finite key set `s`.
- `PaperLib.TwoWaySearchTree.IsOptimalOn`: minimum-cost valid search trees, existence of normal
  optimal trees, subtree optimality, and invariance under order isomorphisms and order-dual
  reflection.

## References

- T. C. Hu and A. C. Tucker, *Optimal Computer Search Trees and Variable-Length Alphabetical
  Codes*, SIAM J. Appl. Math. (1971), `doi:10.1137/0121057`.
- T. C. Hu and K. C. Tan, *Path Length of Binary Search Trees*, SIAM J. Appl. Math. (1972),
  `doi:10.1137/0122024`.
- M. Grötschel, L. Lovász, and A. Schrijver, *Geometric Algorithms and Combinatorial
  Optimization*, Springer (1993), `doi:10.1007/978-3-642-78240-4`.
- C. Martínez and S. Roura, *Randomized binary search trees*, J. ACM (1998),
  `doi:10.1145/274787.274812`.
* Sunny Atalig, Marek Chrobak, *A Tight Threshold Bound for Search Trees with 2-way
  Comparisons*, arXiv:2312.03896 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace TwoWaySearchTree

section IrreducibleAndNormal
variable {α : Type*} [LinearOrder α]

/-- `T.IsIrreducibleOn s` holds when every internal comparison splits the active subset of `s`
into two nonempty branch subsets and every leaf matches a singleton subset `{k}`. -/
def IsIrreducibleOn (T : TwoWaySearchTree α) (s : Finset α) : Prop :=
  match T with
  | .leaf k => s = {k}
  | .eqNode k l r =>
      k ∈ s ∧ (s.erase k).Nonempty ∧ l.IsIrreducibleOn {k} ∧ r.IsIrreducibleOn (s.erase k)
  | .ltNode k l r =>
      (s.filter (· < k)).Nonempty ∧ (s.filter (k ≤ ·)).Nonempty ∧
        l.IsIrreducibleOn (s.filter (· < k)) ∧ r.IsIrreducibleOn (s.filter (k ≤ ·))

lemma isIrreducibleOn_def (T : TwoWaySearchTree α) (s : Finset α) :
    T.IsIrreducibleOn s =
      match T with
      | .leaf k => s = {k}
      | .eqNode k l r =>
          k ∈ s ∧ (s.erase k).Nonempty ∧ l.IsIrreducibleOn {k} ∧ r.IsIrreducibleOn (s.erase k)
      | .ltNode k l r =>
          (s.filter (· < k)).Nonempty ∧ (s.filter (k ≤ ·)).Nonempty ∧
            l.IsIrreducibleOn (s.filter (· < k)) ∧ r.IsIrreducibleOn (s.filter (k ≤ ·)) := by
  cases T <;> rfl

@[simp, grind =]
theorem isIrreducibleOn_leaf (k : α) (s : Finset α) :
    (TwoWaySearchTree.leaf k).IsIrreducibleOn s ↔ s = {k} := Iff.rfl

@[grind =]
theorem isIrreducibleOn_eqNode_iff {k : α} {l r : TwoWaySearchTree α} {s : Finset α} :
    (TwoWaySearchTree.eqNode k l r).IsIrreducibleOn s ↔
      k ∈ s ∧ (s.erase k).Nonempty ∧ l.IsIrreducibleOn {k} ∧ r.IsIrreducibleOn (s.erase k) :=
  Iff.rfl

@[grind =]
theorem isIrreducibleOn_ltNode_iff {k : α} {l r : TwoWaySearchTree α} {s : Finset α} :
    (TwoWaySearchTree.ltNode k l r).IsIrreducibleOn s ↔
      (s.filter (· < k)).Nonempty ∧ (s.filter (k ≤ ·)).Nonempty ∧
        l.IsIrreducibleOn (s.filter (· < k)) ∧ r.IsIrreducibleOn (s.filter (k ≤ ·)) :=
  Iff.rfl

theorem isIrreducibleOn_mkNode_iff {kind : TestKind} {k : α} {eqGe neLt : TwoWaySearchTree α}
    {s : Finset α} :
    (mkNode kind k eqGe neLt).IsIrreducibleOn s ↔
      (eqGeKeys kind k s).Nonempty ∧ (neLtKeys kind k s).Nonempty ∧
        eqGe.IsIrreducibleOn (eqGeKeys kind k s) ∧ neLt.IsIrreducibleOn (neLtKeys kind k s) := by
  cases kind
  · rw [mkNode_eq, isIrreducibleOn_eqNode_iff (α := α), eqGeKeys_eq, neLtKeys_eq]
    by_cases hk : k ∈ s
    · simp [hk]
    · simp [hk]
  · rw [mkNode_lt, isIrreducibleOn_ltNode_iff (α := α), eqGeKeys_lt, neLtKeys_lt]
    tauto

/-- Every key set admitting an irreducible search tree is nonempty. -/
theorem IsIrreducibleOn.nonempty {T : TwoWaySearchTree α} {s : Finset α}
    (h : T.IsIrreducibleOn s) : s.Nonempty := by
  cases T with
  | leaf k =>
      rw [isIrreducibleOn_leaf] at h
      subst h
      exact Finset.singleton_nonempty k
  | eqNode k l r => exact ⟨k, (isIrreducibleOn_eqNode_iff.mp h).1⟩
  | ltNode k l r =>
      obtain ⟨x, hx⟩ := (isIrreducibleOn_ltNode_iff.mp h).1
      exact ⟨x, (Finset.mem_filter.mp hx).1⟩

/-- Any key set admitting an irreducible equal-to-rooted tree `eqNode k l r` has size at least
`2`. -/
theorem IsIrreducibleOn.two_le_card_eqNode {k : α} {l r : TwoWaySearchTree α} {s : Finset α}
    (h : (TwoWaySearchTree.eqNode k l r).IsIrreducibleOn s) : 2 ≤ s.card := by
  obtain ⟨hk, ⟨y, hy⟩, -, -⟩ := isIrreducibleOn_eqNode_iff.mp h
  obtain ⟨hyk, hys⟩ := Finset.mem_erase.mp hy
  exact Finset.one_lt_card.mpr ⟨k, hk, y, hys, hyk.symm⟩

/-- Any key set admitting an irreducible less-than-rooted tree `ltNode k l r` has size at least
`2`. -/
theorem IsIrreducibleOn.two_le_card_ltNode {k : α} {l r : TwoWaySearchTree α} {s : Finset α}
    (h : (TwoWaySearchTree.ltNode k l r).IsIrreducibleOn s) : 2 ≤ s.card := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, -, -⟩ := isIrreducibleOn_ltNode_iff.mp h
  obtain ⟨hxs, hxlt⟩ := Finset.mem_filter.mp hx
  obtain ⟨hys, hyle⟩ := Finset.mem_filter.mp hy
  exact Finset.one_lt_card.mpr ⟨x, hxs, y, hys, ne_of_lt (lt_of_lt_of_le hxlt hyle)⟩

/-- The unique irreducible tree on a singleton `{k}` is `leaf k`. -/
theorem IsIrreducibleOn.eq_leaf_singleton {T : TwoWaySearchTree α} {k : α}
    (h : T.IsIrreducibleOn {k}) : T = .leaf k := by
  cases T with
  | leaf j =>
      rw [isIrreducibleOn_leaf] at h
      have hjk : j = k := Finset.singleton_injective h.symm
      subst hjk
      rfl
  | eqNode j l r =>
      have h2 := h.two_le_card_eqNode
      simp at h2
  | ltNode j l r =>
      have h2 := h.two_le_card_ltNode
      simp at h2

/-- The `=`-branch child `l` of any irreducible equal-to node `eqNode k l r` equals `leaf k`. -/
theorem IsIrreducibleOn.left_eq_leaf_of_eqNode {k : α} {l r : TwoWaySearchTree α} {s : Finset α}
    (h : (TwoWaySearchTree.eqNode k l r).IsIrreducibleOn s) : l = .leaf k :=
  (isIrreducibleOn_eqNode_iff.mp h).2.2.1.eq_leaf_singleton

/-- Every tree irreducible on `s` is a valid search tree on `s`. -/
theorem IsIrreducibleOn.isSearchTreeOn {T : TwoWaySearchTree α} {s : Finset α}
    (h : T.IsIrreducibleOn s) : T.IsSearchTreeOn s := by
  induction T generalizing s with
  | leaf k =>
      rw [isIrreducibleOn_leaf] at h
      subst h
      exact isSearchTreeOn_singleton_leaf k
  | eqNode k l r ihl ihr =>
      obtain ⟨hk, -, hl, hr⟩ := isIrreducibleOn_eqNode_iff.mp h
      rw [isSearchTreeOn_eqNode_iff, ite_eq_left_iff.mpr (fun h' ↦ absurd hk h')]
      exact ⟨ihl hl, ihr hr⟩
  | ltNode k l r ihl ihr =>
      obtain ⟨-, -, hl, hr⟩ := isIrreducibleOn_ltNode_iff.mp h
      rw [isSearchTreeOn_ltNode_iff]
      exact ⟨ihl hl, ihr hr⟩

/-- The leaf key set `T.leafKeys` of any tree irreducible on `s` equals `s`. -/
theorem IsIrreducibleOn.leafKeys_eq {T : TwoWaySearchTree α} {s : Finset α}
    (h : T.IsIrreducibleOn s) : T.leafKeys = s := by
  induction T generalizing s with
  | leaf k =>
      rw [isIrreducibleOn_leaf] at h
      simp [h]
  | eqNode k l r ihl ihr =>
      obtain ⟨hk, -, hl, hr⟩ := isIrreducibleOn_eqNode_iff.mp h
      rw [leafKeys_eqNode, ihl hl, ihr hr]
      simpa using Finset.insert_erase hk
  | ltNode k l r ihl ihr =>
      obtain ⟨-, -, hl, hr⟩ := isIrreducibleOn_ltNode_iff.mp h
      rw [leafKeys_ltNode, ihl hl, ihr hr]
      ext q
      simp only [Finset.mem_union, Finset.mem_filter]
      exact ⟨fun hq ↦ by rcases hq with ⟨h, _⟩ | ⟨h, _⟩ <;> exact h,
        fun hq ↦ (lt_or_ge q k).elim (fun h ↦ Or.inl ⟨hq, h⟩) (fun h ↦ Or.inr ⟨hq, h⟩)⟩

/-- Splice out internal comparisons having an empty active key branch with respect to `s`. -/
@[expose]
def spliceRedundant : TwoWaySearchTree α → Finset α → TwoWaySearchTree α
  | .leaf k, _ => .leaf k
  | .eqNode k l r, s =>
      if k ∈ s then
        if (s.erase k).Nonempty then
          .eqNode k (l.spliceRedundant {k}) (r.spliceRedundant (s.erase k))
        else
          l.spliceRedundant {k}
      else
        r.spliceRedundant s
  | .ltNode k l r, s =>
      if (s.filter (· < k)).Nonempty then
        if (s.filter (k ≤ ·)).Nonempty then
          .ltNode k (l.spliceRedundant (s.filter (· < k)))
            (r.spliceRedundant (s.filter (k ≤ ·)))
        else
          l.spliceRedundant (s.filter (· < k))
      else
        r.spliceRedundant (s.filter (k ≤ ·))

@[simp]
theorem spliceRedundant_leaf (k : α) (s : Finset α) :
    (TwoWaySearchTree.leaf k).spliceRedundant s = .leaf k := rfl

/-- Splicing preserves a root equal-to test `eqNode k` whenever `k ∈ s` and `s.erase k` is
nonempty. -/
theorem spliceRedundant_root_eqNode {k : α} {l r : TwoWaySearchTree α} {s : Finset α}
    (hk : k ∈ s) (hne : (s.erase k).Nonempty) :
    (TwoWaySearchTree.eqNode k l r).spliceRedundant s =
      .eqNode k (l.spliceRedundant {k}) (r.spliceRedundant (s.erase k)) := by
  dsimp only [spliceRedundant]
  split_ifs
  rfl

/-- Redundant-branch splicing converts any valid search tree on a nonempty finite key set `s` into
an irreducible tree on `s`. -/
theorem spliceRedundant_isIrreducibleOn {T : TwoWaySearchTree α} {s : Finset α}
    (hT : T.IsSearchTreeOn s) (hs : s.Nonempty) :
    (T.spliceRedundant s).IsIrreducibleOn s := by
  induction T generalizing s with
  | leaf k =>
      obtain ⟨x, hx⟩ := hs
      have huniq : ∀ y ∈ s, y = k := fun y hy ↦ ((isSearchTreeOn_leaf k s).mp hT y hy).symm
      have hs_eq : s = {k} := Finset.eq_singleton_iff_unique_mem.mpr ⟨(huniq x hx) ▸ hx, huniq⟩
      simp [hs_eq]
  | eqNode k l r ihl ihr =>
      rw [isSearchTreeOn_eqNode_iff] at hT
      dsimp only [spliceRedundant]
      split_ifs with hk hne
      · rw [isIrreducibleOn_eqNode_iff]
        have hl : l.IsSearchTreeOn {k} := by
          simpa [ite_eq_left_iff.mpr (fun h ↦ absurd hk h)] using hT.1
        exact ⟨hk, hne, ihl hl (Finset.singleton_nonempty k), ihr hT.2 hne⟩
      · have he : s.erase k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hs_eq : s = {k} := by
          ext q
          simp only [Finset.mem_singleton]
          constructor
          · intro hq
            by_contra hne_q
            have hmem : q ∈ s.erase k := Finset.mem_erase.mpr ⟨hne_q, hq⟩
            rw [he] at hmem
            exact Finset.notMem_empty q hmem
          · intro hq; exact hq ▸ hk
        subst hs_eq
        have hl : l.IsSearchTreeOn {k} := by simpa using hT.1
        exact ihl hl (Finset.singleton_nonempty k)
      · have hs_er : s.erase k = s := Finset.erase_eq_of_notMem hk
        have hr : r.IsSearchTreeOn s := by simpa [hs_er] using hT.2
        exact ihr hr hs
  | ltNode k l r ihl ihr =>
      rw [isSearchTreeOn_ltNode_iff] at hT
      dsimp only [spliceRedundant]
      split_ifs with hlt hge
      · rw [isIrreducibleOn_ltNode_iff]
        exact ⟨hlt, hge, ihl hT.1 hlt, ihr hT.2 hge⟩
      · have he : s.filter (k ≤ ·) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hge
        have hsub : s.filter (· < k) = s := by
          ext q
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hq
          by_contra hnk
          have hmem : q ∈ s.filter (k ≤ ·) := Finset.mem_filter.mpr ⟨hq, le_of_not_gt hnk⟩
          rw [he] at hmem
          exact Finset.notMem_empty q hmem
        have hl := ihl hT.1 hlt
        rw [hsub] at hl ⊢
        exact hl
      · have he : s.filter (· < k) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hlt
        have hsub : s.filter (k ≤ ·) = s := by
          ext q
          simp only [Finset.mem_filter, and_iff_left_iff_imp]
          intro hq
          by_contra hnk
          have hmem : q ∈ s.filter (· < k) := Finset.mem_filter.mpr ⟨hq, lt_of_not_ge hnk⟩
          rw [he] at hmem
          exact Finset.notMem_empty q hmem
        have hge : (s.filter (k ≤ ·)).Nonempty := by rwa [hsub]
        have hr := ihr hT.2 hge
        rw [hsub] at hr ⊢
        exact hr

/-- Redundant-branch splicing does not increase query depth for any `q ∈ s`. -/
theorem spliceRedundant_depthOf_le (T : TwoWaySearchTree α) (s : Finset α) {q : α} (hq : q ∈ s) :
    (T.spliceRedundant s).depthOf q ≤ T.depthOf q := by
  induction T generalizing s with
  | leaf _ => simp
  | eqNode k l r ihl ihr =>
      dsimp only [spliceRedundant]
      split_ifs with hk hne
      · rw [depthOf_eqNode, depthOf_eqNode]
        by_cases hqk : q = k
        · subst hqk
          simp only [↓reduceIte, add_le_add_iff_left]
          exact ihl {q} (Finset.mem_singleton_self q)
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hqk),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hqk), add_le_add_iff_left]
          exact ihr (s.erase k) (Finset.mem_erase.mpr ⟨hqk, hq⟩)
      · have he : s.erase k = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        have hqk : q = k := by
          by_contra hne_q
          have hmem : q ∈ s.erase k := Finset.mem_erase.mpr ⟨hne_q, hq⟩
          rw [he] at hmem
          exact Finset.notMem_empty q hmem
        subst hqk
        simp only [depthOf_eqNode, ↓reduceIte]
        exact le_trans (ihl {q} (Finset.mem_singleton_self q)) (Nat.le_add_left _ 1)
      · have hne_q : q ≠ k := fun h ↦ hk (h ▸ hq)
        rw [depthOf_eqNode, ite_eq_right_iff.mpr (fun h ↦ absurd h hne_q)]
        exact le_trans (ihr s hq) (Nat.le_add_left _ 1)
  | ltNode k l r ihl ihr =>
      dsimp only [spliceRedundant]
      split_ifs with hlt hge
      · rw [depthOf_ltNode, depthOf_ltNode]
        rcases lt_or_ge q k with hqk | hkq
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hqk h),
            ite_eq_left_iff.mpr (fun h ↦ absurd hqk h), add_le_add_iff_left]
          exact ihl (s.filter (· < k)) (Finset.mem_filter.mpr ⟨hq, hqk⟩)
        · have hnl : ¬ q < k := not_lt_of_ge hkq
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hnl),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hnl), add_le_add_iff_left]
          exact ihr (s.filter (k ≤ ·)) (Finset.mem_filter.mpr ⟨hq, hkq⟩)
      · have he : s.filter (k ≤ ·) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hge
        have hqk : q < k := by
          by_contra hnl
          have hmem : q ∈ s.filter (k ≤ ·) := Finset.mem_filter.mpr ⟨hq, le_of_not_gt hnl⟩
          rw [he] at hmem
          exact Finset.notMem_empty q hmem
        rw [depthOf_ltNode, ite_eq_left_iff.mpr (fun h ↦ absurd hqk h)]
        exact le_trans (ihl (s.filter (· < k)) (Finset.mem_filter.mpr ⟨hq, hqk⟩))
          (Nat.le_add_left _ 1)
      · have he : s.filter (· < k) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hlt
        have hnl : ¬ q < k := fun h ↦
          Finset.notMem_empty q (he ▸ Finset.mem_filter.mpr ⟨hq, h⟩)
        rw [depthOf_ltNode, ite_eq_right_iff.mpr (fun h ↦ absurd h hnl)]
        exact le_trans (ihr (s.filter (k ≤ ·)) (Finset.mem_filter.mpr ⟨hq, le_of_not_gt hnl⟩))
          (Nat.le_add_left _ 1)

/-- Redundant-branch splicing does not increase weighted search cost on nonnegative weights. -/
theorem spliceRedundant_cost_le (T : TwoWaySearchTree α) {w : α → ℝ} {s : Finset α}
    (hw : ∀ q ∈ s, 0 ≤ w q) :
    (T.spliceRedundant s).cost w s ≤ T.cost w s :=
  cost_le_cost_of_depthOf_le hw (fun _ hq ↦ T.spliceRedundant_depthOf_le s hq)

/-- `T.IsNormalOn s` holds when `T` is irreducible on `s` and every less-than test key `k`
belongs to the active key set at that node. -/
def IsNormalOn (T : TwoWaySearchTree α) (s : Finset α) : Prop :=
  match T with
  | .leaf k => s = {k}
  | .eqNode k l r =>
      k ∈ s ∧ (s.erase k).Nonempty ∧ l.IsNormalOn {k} ∧ r.IsNormalOn (s.erase k)
  | .ltNode k l r =>
      k ∈ s ∧ (s.filter (· < k)).Nonempty ∧ (s.filter (k ≤ ·)).Nonempty ∧
        l.IsNormalOn (s.filter (· < k)) ∧ r.IsNormalOn (s.filter (k ≤ ·))

lemma isNormalOn_def (T : TwoWaySearchTree α) (s : Finset α) :
    T.IsNormalOn s =
      match T with
      | .leaf k => s = {k}
      | .eqNode k l r =>
          k ∈ s ∧ (s.erase k).Nonempty ∧ l.IsNormalOn {k} ∧ r.IsNormalOn (s.erase k)
      | .ltNode k l r =>
          k ∈ s ∧ (s.filter (· < k)).Nonempty ∧ (s.filter (k ≤ ·)).Nonempty ∧
            l.IsNormalOn (s.filter (· < k)) ∧ r.IsNormalOn (s.filter (k ≤ ·)) := by
  cases T <;> rfl

@[simp, grind =]
theorem isNormalOn_leaf (k : α) (s : Finset α) :
    (TwoWaySearchTree.leaf k).IsNormalOn s ↔ s = {k} := Iff.rfl

@[grind =]
theorem isNormalOn_eqNode_iff {k : α} {l r : TwoWaySearchTree α} {s : Finset α} :
    (TwoWaySearchTree.eqNode k l r).IsNormalOn s ↔
      k ∈ s ∧ (s.erase k).Nonempty ∧ l.IsNormalOn {k} ∧ r.IsNormalOn (s.erase k) :=
  Iff.rfl

@[grind =]
theorem isNormalOn_ltNode_iff {k : α} {l r : TwoWaySearchTree α} {s : Finset α} :
    (TwoWaySearchTree.ltNode k l r).IsNormalOn s ↔
      k ∈ s ∧ (s.filter (· < k)).Nonempty ∧ (s.filter (k ≤ ·)).Nonempty ∧
        l.IsNormalOn (s.filter (· < k)) ∧ r.IsNormalOn (s.filter (k ≤ ·)) :=
  Iff.rfl

/-- Every key-normalized tree on `s` is irreducible on `s`. -/
theorem IsNormalOn.isIrreducibleOn {T : TwoWaySearchTree α} {s : Finset α}
    (h : T.IsNormalOn s) : T.IsIrreducibleOn s := by
  induction T generalizing s with
  | leaf k => exact h
  | eqNode k l r ihl ihr =>
      obtain ⟨hk, hne, hl, hr⟩ := isNormalOn_eqNode_iff.mp h
      exact ⟨hk, hne, ihl hl, ihr hr⟩
  | ltNode k l r ihl ihr =>
      obtain ⟨-, hlt, hge, hl, hr⟩ := isNormalOn_ltNode_iff.mp h
      exact ⟨hlt, hge, ihl hl, ihr hr⟩

/-- Every key-normalized tree on `s` is a valid search tree on `s`. -/
theorem IsNormalOn.isSearchTreeOn {T : TwoWaySearchTree α} {s : Finset α}
    (h : T.IsNormalOn s) : T.IsSearchTreeOn s :=
  h.isIrreducibleOn.isSearchTreeOn

/-- The unique key-normalized tree on a singleton `{k}` is `leaf k`. -/
theorem IsNormalOn.eq_leaf_singleton {T : TwoWaySearchTree α} {k : α}
    (h : T.IsNormalOn {k}) : T = .leaf k :=
  h.isIrreducibleOn.eq_leaf_singleton

/-- Normalize less-than comparison keys of an irreducible tree so every less-than test key lies in
its active key set without altering branch partitions or query depths on `s`. -/
@[expose]
def normalizeKeys : TwoWaySearchTree α → Finset α → TwoWaySearchTree α
  | .leaf k, _ => .leaf k
  | .eqNode k l r, s => .eqNode k (l.normalizeKeys {k}) (r.normalizeKeys (s.erase k))
  | .ltNode k l r, s =>
      if h : (s.filter (k ≤ ·)).Nonempty then
        .ltNode ((s.filter (k ≤ ·)).min' h)
          (l.normalizeKeys (s.filter (· < k))) (r.normalizeKeys (s.filter (k ≤ ·)))
      else
        .ltNode k (l.normalizeKeys (s.filter (· < k))) (r.normalizeKeys (s.filter (k ≤ ·)))

@[simp]
theorem normalizeKeys_leaf (k : α) (s : Finset α) :
    (TwoWaySearchTree.leaf k).normalizeKeys s = .leaf k := rfl

@[simp]
theorem normalizeKeys_eqNode (k : α) (l r : TwoWaySearchTree α) (s : Finset α) :
    (TwoWaySearchTree.eqNode k l r).normalizeKeys s =
      .eqNode k (l.normalizeKeys {k}) (r.normalizeKeys (s.erase k)) := rfl

private theorem lt_min'_ge_iff {s : Finset α} {k : α} (h : (s.filter (k ≤ ·)).Nonempty)
    {q : α} (hq : q ∈ s) :
    q < (s.filter (k ≤ ·)).min' h ↔ q < k := by
  have hk_le : k ≤ (s.filter (k ≤ ·)).min' h :=
    (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  constructor
  · intro hlt
    by_contra hnk
    have hmem : q ∈ s.filter (k ≤ ·) := Finset.mem_filter.mpr ⟨hq, le_of_not_gt hnk⟩
    exact not_lt_of_ge (Finset.min'_le _ _ hmem) hlt
  · intro hqk
    exact lt_of_lt_of_le hqk hk_le

/-- Key normalization maps any irreducible tree on `s` to a key-normalized tree on `s`. -/
theorem normalizeKeys_isNormalOn {T : TwoWaySearchTree α} {s : Finset α}
    (h : T.IsIrreducibleOn s) : (T.normalizeKeys s).IsNormalOn s := by
  induction T generalizing s with
  | leaf _ => exact h
  | eqNode k l r ihl ihr =>
      obtain ⟨hk, hne, hl, hr⟩ := isIrreducibleOn_eqNode_iff.mp h
      exact ⟨hk, hne, ihl hl, ihr hr⟩
  | ltNode k l r ihl ihr =>
      obtain ⟨hlt, hge, hl, hr⟩ := isIrreducibleOn_ltNode_iff.mp h
      dsimp only [normalizeKeys]
      split_ifs
      rw [isNormalOn_ltNode_iff]
      set k' := (s.filter (k ≤ ·)).min' hge
      have hk'_mem : k' ∈ s := (Finset.mem_filter.mp (Finset.min'_mem _ hge)).1
      have hflt : s.filter (· < k') = s.filter (· < k) := by
        ext q
        simp only [Finset.mem_filter]
        exact ⟨fun ⟨hq, hq'⟩ ↦ ⟨hq, (lt_min'_ge_iff hge hq).mp hq'⟩,
          fun ⟨hq, hq'⟩ ↦ ⟨hq, (lt_min'_ge_iff hge hq).mpr hq'⟩⟩
      have hfge : s.filter (k' ≤ ·) = s.filter (k ≤ ·) := by
        ext q
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hq, hq'⟩
          exact ⟨hq, le_of_not_gt (fun hqlt ↦ not_lt_of_ge hq' ((lt_min'_ge_iff hge hq).mpr hqlt))⟩
        · rintro ⟨hq, hq'⟩
          exact ⟨hq, le_of_not_gt (fun hqlt ↦ not_lt_of_ge hq' ((lt_min'_ge_iff hge hq).mp hqlt))⟩
      rw [hflt, hfge]
      exact ⟨hk'_mem, hlt, hge, ihl hl, ihr hr⟩

/-- Key normalization of an irreducible tree preserves exact query depths for all `q ∈ s`. -/
theorem normalizeKeys_depthOf {T : TwoWaySearchTree α} {s : Finset α}
    (h : T.IsIrreducibleOn s) {q : α} (hq : q ∈ s) :
    (T.normalizeKeys s).depthOf q = T.depthOf q := by
  induction T generalizing s with
  | leaf _ => rfl
  | eqNode k l r ihl ihr =>
      obtain ⟨_, -, hl, hr⟩ := isIrreducibleOn_eqNode_iff.mp h
      rw [normalizeKeys_eqNode, depthOf_eqNode, depthOf_eqNode]
      by_cases hqk : q = k
      · subst hqk
        simp only [↓reduceIte, add_right_inj]
        exact ihl hl (Finset.mem_singleton_self q)
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hqk),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' hqk), add_right_inj]
        exact ihr hr (Finset.mem_erase.mpr ⟨hqk, hq⟩)
  | ltNode k l r ihl ihr =>
      obtain ⟨_, hge, hl, hr⟩ := isIrreducibleOn_ltNode_iff.mp h
      dsimp only [normalizeKeys]
      split_ifs
      simp only [depthOf_ltNode, lt_min'_ge_iff hge hq]
      by_cases hqk : q < k
      · rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hqk h'),
          ite_eq_left_iff.mpr (fun h' ↦ absurd hqk h'), add_right_inj]
        exact ihl hl (Finset.mem_filter.mpr ⟨hq, hqk⟩)
      · rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hqk),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' hqk), add_right_inj]
        exact ihr hr (Finset.mem_filter.mpr ⟨hq, le_of_not_gt hqk⟩)

/-- Key normalization of an irreducible tree preserves weighted search cost on `s`. -/
theorem normalizeKeys_cost {T : TwoWaySearchTree α} {s : Finset α}
    (h : T.IsIrreducibleOn s) (w : α → ℝ) :
    (T.normalizeKeys s).cost w s = T.cost w s :=
  cost_congr_depthOf (fun _ hq ↦ normalizeKeys_depthOf h hq)

private theorem card_filter_lt_lt {s : Finset α} {k : α} (hk : k ∈ s) :
    (s.filter (· < k)).card < s.card :=
  Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ by
        have hmem : k ∈ s.filter (· < k) := heq.symm ▸ hk
        exact lt_irrefl k (Finset.mem_filter.mp hmem).2⟩)

private theorem card_filter_le_lt {s : Finset α} {k : α} (hne : (s.filter (· < k)).Nonempty) :
    (s.filter (k ≤ ·)).card < s.card := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨hxs, hxlt⟩ := Finset.mem_filter.mp hx
  exact Finset.card_lt_card
    (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.filter_subset _ _, fun heq ↦ by
        have hmem : x ∈ s.filter (k ≤ ·) := heq.symm ▸ hxs
        exact not_le_of_gt hxlt (Finset.mem_filter.mp hmem).2⟩)

/-- Explicit finite set of all key-normalized 2-way comparison search trees on `s`. -/
@[expose]
def normalTreesOn (s : Finset α) : Finset (TwoWaySearchTree α) :=
  if _ : s.card ≤ 1 then
    s.image TwoWaySearchTree.leaf
  else
    (s.attach.biUnion fun p ↦
      (normalTreesOn (s.erase p.val)).image (fun r ↦ .eqNode p.val (.leaf p.val) r)) ∪
    (s.attach.biUnion fun p ↦
      if _ : (s.filter (· < p.val)).Nonempty then
        (normalTreesOn (s.filter (· < p.val)) ×ˢ normalTreesOn (s.filter (p.val ≤ ·))).image
          fun lr ↦ .ltNode p.val lr.1 lr.2
      else ∅)
termination_by s.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem p.property
  · exact card_filter_lt_lt p.property
  · exact card_filter_le_lt (by assumption)

private theorem normalTreesOn_of_card_le_one {s : Finset α} (hs : s.card ≤ 1) :
    normalTreesOn s = s.image TwoWaySearchTree.leaf := by
  rw [normalTreesOn]
  exact dite_eq_left_iff.mpr (fun h ↦ absurd hs h)

private theorem normalTreesOn_of_one_lt_card {s : Finset α} (hs : 1 < s.card) :
    normalTreesOn s =
      (s.attach.biUnion fun p ↦
        (normalTreesOn (s.erase p.val)).image (fun r ↦ .eqNode p.val (.leaf p.val) r)) ∪
      (s.attach.biUnion fun p ↦
        if _ : (s.filter (· < p.val)).Nonempty then
          (normalTreesOn (s.filter (· < p.val)) ×ˢ normalTreesOn (s.filter (p.val ≤ ·))).image
            fun lr ↦ .ltNode p.val lr.1 lr.2
        else ∅) := by
  have hn : ¬ s.card ≤ 1 := not_le_of_gt hs
  rw [normalTreesOn]
  exact dite_eq_right_iff.mpr (fun h ↦ absurd h hn)

/-- Membership in `normalTreesOn s` characterizes key-normalized trees `IsNormalOn s`. -/
theorem mem_normalTreesOn_iff {s : Finset α} {T : TwoWaySearchTree α} :
    T ∈ normalTreesOn s ↔ T.IsNormalOn s := by
  suffices h : ∀ n (s : Finset α), s.card = n → ∀ T : TwoWaySearchTree α,
      T ∈ normalTreesOn s ↔ T.IsNormalOn s from
    h s.card s rfl T
  intro n
  refine Nat.strong_induction_on n (fun n ih s hcard T ↦ ?_)
  by_cases hs1 : s.card ≤ 1
  · rw [normalTreesOn_of_card_le_one hs1, Finset.mem_image]
    constructor
    · rintro ⟨k, hk, rfl⟩
      have huniq : ∀ x ∈ s, x = k :=
        fun x hx ↦ Finset.card_le_one.mp hs1 x hx k hk
      exact Finset.eq_singleton_iff_unique_mem.mpr ⟨hk, huniq⟩
    · intro hnorm
      cases T with
      | leaf k =>
          rw [isNormalOn_leaf] at hnorm
          subst hnorm
          exact ⟨k, Finset.mem_singleton_self k, rfl⟩
      | eqNode k l r =>
          have h2 := hnorm.isIrreducibleOn.two_le_card_eqNode
          omega
      | ltNode k l r =>
          have h2 := hnorm.isIrreducibleOn.two_le_card_ltNode
          omega
  · have hlt1 : 1 < s.card := lt_of_not_ge hs1
    rw [normalTreesOn_of_one_lt_card hlt1, Finset.mem_union]
    cases T with
    | leaf k =>
        constructor
        · rintro (h | h) <;> simp only [Finset.mem_biUnion, Finset.mem_attach, true_and,
            Subtype.exists, Finset.mem_image] at h
          · obtain ⟨_, _, _, _, heq⟩ := h
            cases heq
          · obtain ⟨_, _, h2⟩ := h
            split_ifs at h2
            · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
              cases heq
            · exact absurd h2 (Finset.notMem_empty _)
        · intro hnorm
          rw [isNormalOn_leaf] at hnorm
          subst hnorm
          simp at hlt1
    | eqNode k l r =>
        constructor
        · rintro (h | h)
          · simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
              Finset.mem_image, TwoWaySearchTree.eqNode.injEq] at h
            obtain ⟨k', hk', r', hr', rfl, rfl, rfl⟩ := h
            have he_lt : (s.erase k').card < n := hcard ▸ Finset.card_erase_lt_of_mem hk'
            have hrnorm := (ih _ he_lt _ rfl r').mp hr'
            have hne : (s.erase k').Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem hk']
              omega
            exact ⟨hk', hne, rfl, hrnorm⟩
          · simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at h
            obtain ⟨_, _, h2⟩ := h
            split_ifs at h2
            · obtain ⟨_, _, heq⟩ := Finset.mem_image.mp h2
              cases heq
            · exact absurd h2 (Finset.notMem_empty _)
        · intro hnorm
          obtain ⟨hk, -, hl, hr⟩ := isNormalOn_eqNode_iff.mp hnorm
          have hl_eq : l = .leaf k := hl.eq_leaf_singleton
          subst hl_eq
          refine Or.inl ?_
          simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
            Finset.mem_image, TwoWaySearchTree.eqNode.injEq]
          have he_lt : (s.erase k).card < n := hcard ▸ Finset.card_erase_lt_of_mem hk
          exact ⟨k, hk, r, (ih _ he_lt _ rfl r).mpr hr, rfl, rfl, rfl⟩
    | ltNode k l r =>
        constructor
        · rintro (h | h)
          · simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
              Finset.mem_image] at h
            obtain ⟨_, _, _, _, heq⟩ := h
            cases heq
          · simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists] at h
            obtain ⟨k', hk', h2⟩ := h
            split_ifs at h2 with hne
            · obtain ⟨⟨l', r'⟩, hlr, heq⟩ := Finset.mem_image.mp h2
              cases heq
              obtain ⟨hlmem, hrmem⟩ := Finset.mem_product.mp hlr
              have hlt_lt : (s.filter (· < k)).card < n := hcard ▸ card_filter_lt_lt hk'
              have hge_lt : (s.filter (k ≤ ·)).card < n := hcard ▸ card_filter_le_lt hne
              have hlnorm := (ih _ hlt_lt _ rfl l').mp hlmem
              have hrnorm := (ih _ hge_lt _ rfl r').mp hrmem
              have hge : (s.filter (k ≤ ·)).Nonempty := ⟨k, Finset.mem_filter.mpr ⟨hk', le_rfl⟩⟩
              exact ⟨hk', hne, hge, hlnorm, hrnorm⟩
            · exact absurd h2 (Finset.notMem_empty _)
        · intro hnorm
          obtain ⟨hk, hlt, -, hl, hr⟩ := isNormalOn_ltNode_iff.mp hnorm
          refine Or.inr ?_
          simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists]
          refine ⟨k, hk, ?_⟩
          rw [dite_eq_left_iff.mpr (fun h ↦ absurd hlt h)]
          refine Finset.mem_image.mpr ⟨⟨l, r⟩, Finset.mem_product.mpr ⟨?_, ?_⟩, rfl⟩
          · exact (ih _ (hcard ▸ card_filter_lt_lt hk) _ rfl l).mpr hl
          · exact (ih _ (hcard ▸ card_filter_le_lt hlt) _ rfl r).mpr hr

/-- The finite set `normalTreesOn s` is nonempty whenever `s` is nonempty. -/
theorem normalTreesOn_nonempty {s : Finset α} (hs : s.Nonempty) :
    (normalTreesOn s).Nonempty := by
  suffices h : ∀ n (s : Finset α), s.card = n → s.Nonempty → (normalTreesOn s).Nonempty from
    h s.card s rfl hs
  intro n
  refine Nat.strong_induction_on n (fun n ih s hcard hs ↦ ?_)
  obtain ⟨k, hk⟩ := hs
  by_cases hs1 : s.card ≤ 1
  · rw [normalTreesOn_of_card_le_one hs1]
    exact ⟨.leaf k, Finset.mem_image_of_mem _ hk⟩
  · have hlt1 : 1 < s.card := lt_of_not_ge hs1
    have hne : (s.erase k).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem hk]
      omega
    have he_lt : (s.erase k).card < n := hcard ▸ Finset.card_erase_lt_of_mem hk
    obtain ⟨r, hr⟩ := ih _ he_lt _ rfl hne
    rw [normalTreesOn_of_one_lt_card hlt1]
    refine ⟨.eqNode k (.leaf k) r, Finset.mem_union.mpr (Or.inl ?_)⟩
    simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists, Finset.mem_image]
    exact ⟨k, hk, r, hr, rfl⟩

end IrreducibleAndNormal

section Optimal
variable {α : Type*} [LinearOrder α]

/-- `T.IsOptimalOn w s` holds when `T` is a valid search tree on `s` minimizing weighted cost
`T.cost w s` among all valid 2-way comparison search trees on `s`. -/
def IsOptimalOn (T : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) : Prop :=
  T.IsSearchTreeOn s ∧
    ∀ T' : TwoWaySearchTree α, T'.IsSearchTreeOn s → T.cost w s ≤ T'.cost w s

lemma isOptimalOn_def (T : TwoWaySearchTree α) (w : α → ℝ) (s : Finset α) :
    T.IsOptimalOn w s =
      (T.IsSearchTreeOn s ∧
        ∀ T' : TwoWaySearchTree α, T'.IsSearchTreeOn s → T.cost w s ≤ T'.cost w s) := by
  dsimp only [IsOptimalOn]

theorem isOptimalOn_iff {T : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α} :
    T.IsOptimalOn w s ↔
      T.IsSearchTreeOn s ∧
        ∀ T' : TwoWaySearchTree α, T'.IsSearchTreeOn s → T.cost w s ≤ T'.cost w s :=
  Iff.rfl

/-- An optimal tree on `(s, w)` is a valid search tree on `s`. -/
theorem IsOptimalOn.isSearchTreeOn {T : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (h : T.IsOptimalOn w s) : T.IsSearchTreeOn s := h.1

/-- An optimal tree on `(s, w)` has cost at most that of any valid search tree `T'` on `s`. -/
theorem IsOptimalOn.cost_le {T T' : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (h : T.IsOptimalOn w s) (hT' : T'.IsSearchTreeOn s) : T.cost w s ≤ T'.cost w s :=
  h.2 T' hT'

/-- Any valid search tree `T₂` on `s` having the same cost as an optimal tree `T₁` on `(s, w)` is
also optimal on `(s, w)`. -/
theorem IsOptimalOn.of_cost_eq {T₁ T₂ : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (h₁ : T₁.IsOptimalOn w s) (hT₂ : T₂.IsSearchTreeOn s) (hcost : T₂.cost w s = T₁.cost w s) :
    T₂.IsOptimalOn w s :=
  ⟨hT₂, fun _ hT' ↦ hcost.symm ▸ h₁.cost_le hT'⟩

/-- Every nonempty finite weighted key set with nonnegative weights admits a key-normalized
optimal 2-way comparison search tree. -/
theorem exists_optimal_isNormalOn {w : α → ℝ} {s : Finset α}
    (hw : ∀ q ∈ s, 0 ≤ w q) (hs : s.Nonempty) :
    ∃ T : TwoWaySearchTree α, T.IsNormalOn s ∧ T.IsOptimalOn w s := by
  obtain ⟨Topt, hmem, hmin⟩ :=
    Finset.exists_min_image (normalTreesOn s) (fun T ↦ T.cost w s) (normalTreesOn_nonempty hs)
  have hnorm : Topt.IsNormalOn s := mem_normalTreesOn_iff.mp hmem
  refine ⟨Topt, hnorm, hnorm.isSearchTreeOn, fun T' hT' ↦ ?_⟩
  have hnorm' : ((T'.spliceRedundant s).normalizeKeys s).IsNormalOn s :=
    normalizeKeys_isNormalOn (spliceRedundant_isIrreducibleOn hT' hs)
  have hmem' : (T'.spliceRedundant s).normalizeKeys s ∈ normalTreesOn s :=
    mem_normalTreesOn_iff.mpr hnorm'
  calc
    Topt.cost w s ≤ ((T'.spliceRedundant s).normalizeKeys s).cost w s := hmin _ hmem'
    _ = (T'.spliceRedundant s).cost w s :=
        normalizeKeys_cost (spliceRedundant_isIrreducibleOn hT' hs) w
    _ ≤ T'.cost w s := T'.spliceRedundant_cost_le hw

/-- Every nonempty finite weighted key set with nonnegative weights admits an irreducible optimal
2-way comparison search tree. -/
theorem exists_optimal_isIrreducibleOn {w : α → ℝ} {s : Finset α}
    (hw : ∀ q ∈ s, 0 ≤ w q) (hs : s.Nonempty) :
    ∃ T : TwoWaySearchTree α, T.IsIrreducibleOn s ∧ T.IsOptimalOn w s := by
  obtain ⟨T, hnorm, hopt⟩ := exists_optimal_isNormalOn hw hs
  exact ⟨T, hnorm.isIrreducibleOn, hopt⟩

/-- The `≠`-branch of an optimal equal-to-rooted tree `eqNode k l r` is optimal on `s.erase k`. -/
theorem IsOptimalOn.right_of_eqNode {k : α} {l r : TwoWaySearchTree α} {w : α → ℝ}
    {s : Finset α} (h : (TwoWaySearchTree.eqNode k l r).IsOptimalOn w s) :
    r.IsOptimalOn w (s.erase k) := by
  obtain ⟨hl, hr⟩ := isSearchTreeOn_eqNode_iff.mp h.isSearchTreeOn
  refine ⟨hr, fun r' hr' ↦ ?_⟩
  have htree : (TwoWaySearchTree.eqNode k l r').IsSearchTreeOn s :=
    isSearchTreeOn_eqNode_iff.mpr ⟨hl, hr'⟩
  have hle := h.cost_le htree
  rw [cost_eqNode, cost_eqNode] at hle
  exact le_of_add_le_add_left hle

/-- The `<`-branch of an optimal less-than-rooted tree `ltNode k l r` is optimal on
`s.filter (· < k)`. -/
theorem IsOptimalOn.left_of_ltNode {k : α} {l r : TwoWaySearchTree α} {w : α → ℝ}
    {s : Finset α} (h : (TwoWaySearchTree.ltNode k l r).IsOptimalOn w s) :
    l.IsOptimalOn w (s.filter (· < k)) := by
  obtain ⟨hl, hr⟩ := isSearchTreeOn_ltNode_iff.mp h.isSearchTreeOn
  refine ⟨hl, fun l' hl' ↦ ?_⟩
  have htree : (TwoWaySearchTree.ltNode k l' r).IsSearchTreeOn s :=
    isSearchTreeOn_ltNode_iff.mpr ⟨hl', hr⟩
  have hle := h.cost_le htree
  rw [cost_ltNode, cost_ltNode] at hle
  exact le_of_add_le_add_left (le_of_add_le_add_right hle)

/-- The `≥`-branch of an optimal less-than-rooted tree `ltNode k l r` is optimal on
`s.filter (k ≤ ·)`. -/
theorem IsOptimalOn.right_of_ltNode {k : α} {l r : TwoWaySearchTree α} {w : α → ℝ}
    {s : Finset α} (h : (TwoWaySearchTree.ltNode k l r).IsOptimalOn w s) :
    r.IsOptimalOn w (s.filter (k ≤ ·)) := by
  obtain ⟨hl, hr⟩ := isSearchTreeOn_ltNode_iff.mp h.isSearchTreeOn
  refine ⟨hr, fun r' hr' ↦ ?_⟩
  have htree : (TwoWaySearchTree.ltNode k l r').IsSearchTreeOn s :=
    isSearchTreeOn_ltNode_iff.mpr ⟨hl, hr'⟩
  have hle := h.cost_le htree
  rw [cost_ltNode, cost_ltNode] at hle
  exact le_of_add_le_add_left hle

/-- The `= / ≥` child `eqGe` of an optimal unspecified-comparison node `mkNode kind k eqGe neLt`
is optimal on `eqGeKeys kind k s`. -/
theorem IsOptimalOn.eqGe_of_mkNode {kind : TestKind} {k : α} {eqGe neLt : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α} (h : (mkNode kind k eqGe neLt).IsOptimalOn w s) :
    eqGe.IsOptimalOn w (eqGeKeys kind k s) := by
  cases kind
  · obtain ⟨hl, hr⟩ := isSearchTreeOn_eqNode_iff.mp h.isSearchTreeOn
    refine ⟨hl, fun l' hl' ↦ ?_⟩
    have htree : (TwoWaySearchTree.eqNode k l' neLt).IsSearchTreeOn s :=
      isSearchTreeOn_eqNode_iff.mpr ⟨hl', hr⟩
    have hle := h.cost_le htree
    rw [mkNode_eq, cost_eqNode, cost_eqNode] at hle
    rw [eqGeKeys_eq]
    exact le_of_add_le_add_left (le_of_add_le_add_right hle)
  · exact h.right_of_ltNode

/-- The `≠ / <` child `neLt` of an optimal unspecified-comparison node `mkNode kind k eqGe neLt`
is optimal on `neLtKeys kind k s`. -/
theorem IsOptimalOn.neLt_of_mkNode {kind : TestKind} {k : α} {eqGe neLt : TwoWaySearchTree α}
    {w : α → ℝ} {s : Finset α} (h : (mkNode kind k eqGe neLt).IsOptimalOn w s) :
    neLt.IsOptimalOn w (neLtKeys kind k s) := by
  cases kind
  · exact h.right_of_eqNode
  · exact h.left_of_ltNode

/-- Splicing redundant branches of an optimal tree on a nonempty key set `s` with nonnegative
weights preserves optimality while producing an irreducible tree on `s`. -/
theorem IsOptimalOn.spliceRedundant {T : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (h : T.IsOptimalOn w s) (hw : ∀ q ∈ s, 0 ≤ w q) (hs : s.Nonempty) :
    (T.spliceRedundant s).IsIrreducibleOn s ∧ (T.spliceRedundant s).IsOptimalOn w s := by
  have hirr : (T.spliceRedundant s).IsIrreducibleOn s :=
    spliceRedundant_isIrreducibleOn h.isSearchTreeOn hs
  refine ⟨hirr, hirr.isSearchTreeOn, fun T' hT' ↦ ?_⟩
  exact le_trans (T.spliceRedundant_cost_le hw) (h.cost_le hT')

/-- Key normalization of an irreducible optimal tree yields a key-normalized optimal tree of the
same cost. -/
theorem IsOptimalOn.normalizeKeys {T : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (hopt : T.IsOptimalOn w s) (hirr : T.IsIrreducibleOn s) :
    (T.normalizeKeys s).IsNormalOn s ∧ (T.normalizeKeys s).IsOptimalOn w s := by
  have hnorm : (T.normalizeKeys s).IsNormalOn s := normalizeKeys_isNormalOn hirr
  exact ⟨hnorm, hopt.of_cost_eq hnorm.isSearchTreeOn (normalizeKeys_cost hirr w)⟩

end Optimal

section Symmetry
variable {α β : Type*} [LinearOrder α] [LinearOrder β]

/-- Transport along an order isomorphism `e : α ≃o β` preserves irreducibility on `s`. -/
theorem isIrreducibleOn_mapOrderIso_iff (e : α ≃o β) (T : TwoWaySearchTree α) (s : Finset α) :
    (T.mapOrderIso e).IsIrreducibleOn (s.map e.toEmbedding) ↔ T.IsIrreducibleOn s := by
  induction T generalizing s with
  | leaf k =>
      have hsing : ({e k} : Finset β) = ({k} : Finset α).map e.toEmbedding := by
        simp
      rw [mapOrderIso_leaf, isIrreducibleOn_leaf, isIrreducibleOn_leaf, hsing, Finset.map_inj]
  | eqNode k l r ihl ihr =>
      have her : (s.map e.toEmbedding).erase (e k) = (s.erase k).map e.toEmbedding := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_map]
        constructor
        · rintro ⟨hne, x, hxs, hxk⟩
          exact ⟨x, ⟨fun heq ↦ hne (by rw [← hxk, heq]; rfl), hxs⟩, hxk⟩
        · rintro ⟨x, ⟨hne, hxs⟩, hxk⟩
          exact ⟨fun heq ↦ hne (e.injective (hxk.trans heq)), x, hxs, hxk⟩
      have hsing : ({e k} : Finset β) = ({k} : Finset α).map e.toEmbedding := by
        simp
      simp only [mapOrderIso_eqNode, isIrreducibleOn_eqNode_iff, her, Finset.mem_map,
        Finset.map_nonempty]
      constructor
      · rintro ⟨⟨x, hxs, hxk⟩, hne, hl, hr⟩
        have hxk' : x = k := e.injective hxk
        subst hxk'
        rw [hsing, ihl {x}] at hl
        rw [ihr (s.erase x)] at hr
        exact ⟨hxs, hne, hl, hr⟩
      · rintro ⟨hk, hne, hl, hr⟩
        refine ⟨⟨k, hk, rfl⟩, hne, ?_, ?_⟩
        · rwa [hsing, ihl {k}]
        · rwa [ihr (s.erase k)]
  | ltNode k l r ihl ihr =>
      have hflt : (s.map e.toEmbedding).filter (· < e k) =
          (s.filter (· < k)).map e.toEmbedding := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_map]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hlt⟩
          exact ⟨x, ⟨hx, e.lt_iff_lt.mp hlt⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hlt⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, e.lt_iff_lt.mpr hlt⟩
      have hfge : (s.map e.toEmbedding).filter (e k ≤ ·) =
          (s.filter (k ≤ ·)).map e.toEmbedding := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_map]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, hle⟩
          exact ⟨x, ⟨hx, e.le_iff_le.mp hle⟩, rfl⟩
        · rintro ⟨x, ⟨hx, hle⟩, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, e.le_iff_le.mpr hle⟩
      simp only [mapOrderIso_ltNode, isIrreducibleOn_ltNode_iff, hflt, hfge,
        Finset.map_nonempty, ihl, ihr]

/-- Transport along an order isomorphism `e : α ≃o β` preserves optimality on `(s, w ∘ e)`. -/
theorem isOptimalOn_mapOrderIso_iff (e : α ≃o β) (T : TwoWaySearchTree α) (w : β → ℝ)
    (s : Finset α) :
    (T.mapOrderIso e).IsOptimalOn w (s.map e.toEmbedding) ↔
      T.IsOptimalOn (fun q ↦ w (e q)) s := by
  simp only [isOptimalOn_iff, mapOrderIso_isSearchTreeOn_iff, mapOrderIso_cost]
  constructor
  · rintro ⟨hT, hmin⟩
    refine ⟨hT, fun T' hT' ↦ ?_⟩
    have hle := hmin (T'.mapOrderIso e) ((mapOrderIso_isSearchTreeOn_iff e T' s).mpr hT')
    rwa [mapOrderIso_cost] at hle
  · rintro ⟨hT, hmin⟩
    refine ⟨hT, fun T' hT' ↦ ?_⟩
    have hmap : (s.map e.toEmbedding).map e.symm.toEmbedding = s := by
      ext q
      simp only [Finset.mem_map]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hq⟩
        have hqx : x = q := by
          change e.symm (e x) = q at hq
          rwa [e.symm_apply_apply] at hq
        exact hqx ▸ hx
      · intro hq
        exact ⟨e q, ⟨q, hq, rfl⟩, e.symm_apply_apply q⟩
    have hsub : (T'.mapOrderIso e.symm).IsSearchTreeOn s := by
      have h' := (mapOrderIso_isSearchTreeOn_iff e.symm T' (s.map e.toEmbedding)).mpr hT'
      rwa [hmap] at h'
    have hcost : (T'.mapOrderIso e.symm).cost (fun q ↦ w (e q)) s =
        T'.cost w (s.map e.toEmbedding) := by
      conv_lhs => rw [← hmap, mapOrderIso_cost]
      rw [cost_def, cost_def]
      refine Finset.sum_congr rfl (fun y _ ↦ ?_)
      change w (e (e.symm y)) * ↑(T'.depthOf y) = w y * ↑(T'.depthOf y)
      rw [e.apply_symm_apply]
    have hle := hmin _ hsub
    rwa [hcost] at hle

private theorem max'_lt_iff_le_symm {s : Finset α} {k : α}
    (h : (s.filter (· < k)).Nonempty) {q : α} (hq : q ∈ s) :
    (s.filter (· < k)).max' h < q ↔ k ≤ q := by
  have hm_lt : (s.filter (· < k)).max' h < k :=
    (Finset.mem_filter.mp (Finset.max'_mem _ h)).2
  constructor
  · intro hlt
    by_contra hnk
    have hq_lt : q < k := lt_of_not_ge hnk
    have hle : q ≤ (s.filter (· < k)).max' h :=
      Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hq, hq_lt⟩)
    exact not_lt_of_ge hle hlt
  · intro hkq
    exact lt_of_lt_of_le hm_lt hkq

/-- Order-dual reflection maps any irreducible tree on `s` to an irreducible tree on
`s.map OrderDual.toDual`. -/
theorem IsIrreducibleOn.dualTree {T : TwoWaySearchTree α} {s : Finset α}
    (h : T.IsIrreducibleOn s) :
    (T.dualTree s).IsIrreducibleOn
      (s.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩) := by
  let emb : α ↪ αᵒᵈ := ⟨OrderDual.toDual, OrderDual.toDual.injective⟩
  change (T.dualTree s).IsIrreducibleOn (s.map emb)
  induction T generalizing s with
  | leaf k =>
      rw [isIrreducibleOn_leaf] at h
      subst h
      simp [emb]
  | eqNode k l r ihl ihr =>
      obtain ⟨hk, hne, hl, hr⟩ := isIrreducibleOn_eqNode_iff.mp h
      rw [dualTree_eqNode, isIrreducibleOn_eqNode_iff]
      have her : (s.map emb).erase (OrderDual.toDual k) = (s.erase k).map emb := by
        ext y
        simp only [Finset.mem_erase, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        exact ⟨fun ⟨hne', x, hxs, hx⟩ ↦ ⟨x, ⟨fun hxk ↦ hne' (hxk ▸ hx.symm), hxs⟩, hx⟩,
          fun ⟨x, ⟨hne', hxs⟩, hx⟩ ↦ ⟨fun h' ↦ hne' (OrderDual.toDual.injective (hx.trans h')),
            x, hxs, hx⟩⟩
      have hsing : ({OrderDual.toDual k} : Finset αᵒᵈ) = ({k} : Finset α).map emb := by
        simp [Finset.map_singleton, emb]
      rw [her]
      refine ⟨Finset.mem_map_of_mem emb hk, Finset.map_nonempty.mpr hne, ?_, ihr hr⟩
      rw [hsing]
      exact ihl hl
  | ltNode k l r ihl ihr =>
      obtain ⟨hlt, hge, hl, hr⟩ := isIrreducibleOn_ltNode_iff.mp h
      rw [dualTree_ltNode_of_nonempty l r hlt, isIrreducibleOn_ltNode_iff]
      set m := (s.filter (· < k)).max' hlt
      have hflt : (s.map emb).filter (· < OrderDual.toDual m) =
          (s.filter (k ≤ ·)).map emb := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨x, hxs, rfl⟩, hxy⟩
          refine ⟨x, ⟨hxs, (max'_lt_iff_le_symm hlt hxs).mp ?_⟩, rfl⟩
          exact OrderDual.toDual_lt_toDual.mp hxy
        · rintro ⟨x, ⟨hxs, hxk⟩, rfl⟩
          refine ⟨⟨x, hxs, rfl⟩, ?_⟩
          exact OrderDual.toDual_lt_toDual.mpr ((max'_lt_iff_le_symm hlt hxs).mpr hxk)
      have hfge : (s.map emb).filter (OrderDual.toDual m ≤ ·) =
          (s.filter (· < k)).map emb := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_map, emb, Function.Embedding.coeFn_mk]
        constructor
        · rintro ⟨⟨x, hxs, rfl⟩, hxy⟩
          refine ⟨x, ⟨hxs, ?_⟩, rfl⟩
          by_contra hnl
          have hxm : m < x := (max'_lt_iff_le_symm hlt hxs).mpr (le_of_not_gt hnl)
          exact not_lt_of_ge (OrderDual.toDual_le_toDual.mp hxy) hxm
        · rintro ⟨x, ⟨hxs, hxk⟩, rfl⟩
          refine ⟨⟨x, hxs, rfl⟩, ?_⟩
          exact OrderDual.toDual_le_toDual.mpr
            (Finset.le_max' _ _ (Finset.mem_filter.mpr ⟨hxs, hxk⟩))
      rw [hflt, hfge]
      exact ⟨Finset.map_nonempty.mpr hge, Finset.map_nonempty.mpr hlt, ihr hr, ihl hl⟩

/-- Order-dual reflection of an irreducible tree preserves exact query depths on `s`. -/
theorem dualTree_depthOf_of_isIrreducibleOn {T : TwoWaySearchTree α} {s : Finset α}
    (h : T.IsIrreducibleOn s) {q : α} (hq : q ∈ s) :
    (T.dualTree s).depthOf (OrderDual.toDual q) = T.depthOf q := by
  induction T generalizing s with
  | leaf _ => rfl
  | eqNode k l r ihl ihr =>
      obtain ⟨_, -, hl, hr⟩ := isIrreducibleOn_eqNode_iff.mp h
      rw [dualTree_eqNode, depthOf_eqNode, depthOf_eqNode]
      by_cases hqk : q = k
      · subst hqk
        simp only [↓reduceIte, add_right_inj]
        exact ihl hl (Finset.mem_singleton_self q)
      · have hne : OrderDual.toDual q ≠ OrderDual.toDual k :=
          fun h' ↦ hqk (OrderDual.toDual.injective h')
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hqk),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' hne), add_right_inj]
        exact ihr hr (Finset.mem_erase.mpr ⟨hqk, hq⟩)
  | ltNode k l r ihl ihr =>
      obtain ⟨hlt, _, hl, hr⟩ := isIrreducibleOn_ltNode_iff.mp h
      rw [dualTree_ltNode_of_nonempty l r hlt]
      have hlt_iff : OrderDual.toDual q < OrderDual.toDual ((s.filter (· < k)).max' hlt) ↔
          k ≤ q := by
        simpa [OrderDual.toDual_lt_toDual] using max'_lt_iff_le_symm hlt hq
      simp only [depthOf_ltNode, hlt_iff]
      rcases lt_or_ge q k with hqk | hkq
      · have hnk : ¬ k ≤ q := not_le_of_gt hqk
        rw [ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnk),
          ite_eq_left_iff.mpr (fun h' ↦ absurd hqk h'), add_right_inj]
        exact ihl hl (Finset.mem_filter.mpr ⟨hq, hqk⟩)
      · have hnl : ¬ q < k := not_lt_of_ge hkq
        rw [ite_eq_left_iff.mpr (fun h' ↦ absurd hkq h'),
          ite_eq_right_iff.mpr (fun h' ↦ absurd h' hnl), add_right_inj]
        exact ihr hr (Finset.mem_filter.mpr ⟨hq, hkq⟩)

/-- Order-dual reflection of an irreducible tree preserves exact weighted search cost on `s`. -/
theorem dualTree_cost_of_isIrreducibleOn {T : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (h : T.IsIrreducibleOn s) :
    (T.dualTree s).cost (fun x ↦ w (OrderDual.ofDual x))
        (s.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩) =
      T.cost w s := by
  simp only [cost_def, Finset.sum_map, Function.Embedding.coeFn_mk]
  refine Finset.sum_congr rfl (fun q hq ↦ ?_)
  rw [dualTree_depthOf_of_isIrreducibleOn h hq]
  rfl

/-- Order-dual reflection preserves optimality on any nonnegative weighted key set. -/
theorem IsOptimalOn.dualTree {T : TwoWaySearchTree α} {w : α → ℝ} {s : Finset α}
    (hopt : T.IsOptimalOn w s) (hw : ∀ q ∈ s, 0 ≤ w q) :
    (T.dualTree s).IsOptimalOn (fun x ↦ w (OrderDual.ofDual x))
      (s.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩) := by
  let emb : α ↪ αᵒᵈ := ⟨OrderDual.toDual, OrderDual.toDual.injective⟩
  let sDual : Finset αᵒᵈ := s.map emb
  let wDual : αᵒᵈ → ℝ := fun x ↦ w (OrderDual.ofDual x)
  refine ⟨dualTree_isSearchTreeOn hopt.isSearchTreeOn, fun T' hT' ↦ ?_⟩
  have hwDual : ∀ x ∈ sDual, 0 ≤ wDual x := by
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨q, hq, rfl⟩
    exact hw q hq
  let e : αᵒᵈᵒᵈ ≃o α :=
    ⟨⟨fun x ↦ OrderDual.ofDual (OrderDual.ofDual x),
      fun x ↦ OrderDual.toDual (OrderDual.toDual x),
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ Iff.rfl⟩
  let sDD : Finset αᵒᵈᵒᵈ := sDual.map ⟨OrderDual.toDual, OrderDual.toDual.injective⟩
  let T₀ : TwoWaySearchTree α := (T'.dualTree sDual).mapOrderIso e
  have hsDD : sDD.map e.toEmbedding = s := by
    ext q
    simp only [Finset.mem_map, sDD, sDual, emb, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, hx'⟩
      change x = q at hx'
      exact hx' ▸ hx
    · intro hq
      exact ⟨OrderDual.toDual (OrderDual.toDual q),
        ⟨OrderDual.toDual q, ⟨q, hq, rfl⟩, rfl⟩, rfl⟩
  have hT₀ : T₀.IsSearchTreeOn s := by
    rw [← hsDD]
    exact (mapOrderIso_isSearchTreeOn_iff e (T'.dualTree sDual) sDD).mpr
      (dualTree_isSearchTreeOn hT')
  have hcost₀ : T₀.cost w s = (T'.dualTree sDual).cost (fun x ↦ w (e x)) sDD := by
    conv_lhs => rw [← hsDD]
    exact mapOrderIso_cost e (T'.dualTree sDual) w sDD
  have hwe : (fun x : αᵒᵈᵒᵈ ↦ w (e x)) = fun x ↦ wDual (OrderDual.ofDual x) := rfl
  calc
    (T.dualTree s).cost wDual sDual ≤ T.cost w s := dualTree_cost_le T hw
    _ ≤ T₀.cost w s := hopt.cost_le hT₀
    _ = (T'.dualTree sDual).cost (fun x ↦ wDual (OrderDual.ofDual x)) sDD := by rw [hcost₀, hwe]
    _ ≤ T'.cost wDual sDual := dualTree_cost_le T' hwDual

end Symmetry

end TwoWaySearchTree

end PaperLib
