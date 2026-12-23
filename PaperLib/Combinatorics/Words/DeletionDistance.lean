module

public import PaperLib.Combinatorics.Words.UlamMetric
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import TauCeti.Data.Finset.Inversions

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Symbol Deletion Distance, Permutation Inversion Graphs, and Vertex Cover

This module formalizes the symbol-deletion operation `List.del` and symbol-deletion distance
`List.delDist` on finite words over an arbitrary decidable alphabet, the metric carrier
`List.WithDelDist`, permutation deletion `Equiv.Perm.del` and `Equiv.Perm.delDist`, the exact
cylinder-cardinality formula `Nat.descFactorial`, the inversion graph `SimpleGraph.inversionGraph`
and order-disagreement graph `SimpleGraph.orderDisagreementGraph`, and the vertex-cover
characterization of permutation deletion distance.

## Main declarations

- `List.del`, `List.del_eq_iff_sublist_of_nodup`, `List.del_union_sdiff_of_sublist_of_nodup`,
  `List.del_eq_del_iff_of_nodup`: symbol deletion on finite words, subsequence characterization,
  and relative-order equality on duplicate-free words.
- `List.delDist`, `List.isLeast_delDist`, `List.delDist_le_iff`,
  `List.delDist_add_lcsLength_eq_of_nodup`,
  `List.delDist_eq_length_sub_lcsLength_of_nodup_of_toFinset_eq`,
  `List.lcsLength_reverse_of_nodup`, `List.delDistReal`, `List.WithDelDist`,
  `List.WithDelDist.instMetricSpace`: symbol-deletion distance, LCS duality on duplicate-free
  words, and the `List.WithDelDist` metric space.
- `Equiv.Perm.del`, `Equiv.Perm.del_eq_iff_forall_lt`, `Equiv.Perm.card_filter_del_eq`,
  `Equiv.Perm.delDist`, `Equiv.Perm.delDist_le_iff_exists_card_eq`,
  `Equiv.Perm.delDist_le_sub_one`, `Equiv.Perm.delDist_add_lcsLength_eq`,
  `Equiv.Perm.ulamDist_mem_Icc_delDist`, `Equiv.Perm.delDist_mul_revPerm`: deletion distance, its
  comparison with Levenshtein distance, order characterization, exact
  `Nat.descFactorial` cylinder counting, and diameter realization by `Fin.revPerm`.
- `SimpleGraph.inversionGraph`, `SimpleGraph.card_edgeFinset_inversionGraph`,
  `SimpleGraph.orderDisagreementGraph`,
  `SimpleGraph.orderDisagreementGraph_eq_symmDiff_inversionGraph`,
  `Equiv.Perm.del_eq_iff_isVertexCover_orderDisagreementGraph`,
  `Equiv.Perm.delDist_eq_vertexCoverNum_orderDisagreementGraph`,
  `Equiv.Perm.delDist_eq_vertexCoverNum_symmDiff_inversionGraph`: inversion graphs, symmetric
  difference identity `I_{\sigma^{-1}} \triangle I_{\gamma^{-1}}`, and vertex-cover equality.
- `Equiv.Perm.delDist_cycle3_one`, `SimpleGraph.orderDisagreementGraph_cycle3_one_adj`,
  `Equiv.Perm.card_filter_del_cycle3_singleton`, `List.delDist_ne_editDist_singleton_fin2`,
  `List.delDist_ne_editDist_pair_fin2`, `Equiv.Perm.delDist_revPerm_one_fin3`: concrete
  nontrivial witnesses separating `List.delDist` from `List.editDist` and illustrating
  inversion-graph vertex covers, cylinder counts, and reversal diameter.

## References

* M. Charikar, O. Geri, M. P. Kim and W. Kuszmaul, *On Estimating Edit Distance: Alignment,
  Dimension Reduction, and Embeddings*, ICALP 2018, §2, p. 34:4 and §4.1, p. 34:10.
  DOI: 10.4230/LIPIcs.ICALP.2018.34 (CC BY 3.0).
* K. Cheng et al., *Streaming and Small Space Approximation Algorithms for Edit Distance and
  Longest Common Subsequence*, ICALP 2021, §4, p. 54:9. DOI: 10.4230/LIPIcs.ICALP.2021.54
  (CC BY 4.0).
* Pat Devlin, Leo Douhovnikoff, *Diametric problem for permutations with the Ulam metric
  (optimal anticodes)*, arXiv:2403.02276 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

section ListDeletion

namespace List

section PureNodup

variable {α : Type*}

/-- Two subsequences of a duplicate-free list `u` having the same elements are equal. -/
theorem eq_of_sublist_of_nodup_of_mem_iff {u w₁ w₂ : List α} (hu : u.Nodup)
    (h₁ : w₁ <+ u) (h₂ : w₂ <+ u) (hmem : ∀ x, x ∈ w₁ ↔ x ∈ w₂) : w₁ = w₂ := by
  induction u generalizing w₁ w₂ with
  | nil => rw [List.sublist_nil.mp h₁, List.sublist_nil.mp h₂]
  | cons a u ih =>
    rcases List.nodup_cons.mp hu with ⟨hau, hu'⟩
    rcases List.sublist_cons_iff.mp h₁ with h₁' | ⟨r₁, hr₁, h₁'⟩ <;>
      rcases List.sublist_cons_iff.mp h₂ with h₂' | ⟨r₂, hr₂, h₂'⟩
    · exact ih hu' h₁' h₂' hmem
    · have ha : a ∈ w₂ := hr₂ ▸ List.mem_cons_self
      rw [← hmem] at ha
      exact False.elim (hau (h₁'.subset ha))
    · have ha : a ∈ w₁ := hr₁ ▸ List.mem_cons_self
      rw [hmem] at ha
      exact False.elim (hau (h₂'.subset ha))
    · subst hr₁ hr₂
      congr 1
      refine ih hu' h₁' h₂' fun x ↦ ?_
      have hx := hmem x
      simp only [List.mem_cons] at hx
      constructor <;> intro hxr
      · exact (hx.mp (Or.inr hxr)).resolve_left fun hxa ↦ hau (hxa ▸ h₁'.subset hxr)
      · exact (hx.mpr (Or.inr hxr)).resolve_left fun hxa ↦ hau (hxa ▸ h₂'.subset hxr)

end PureNodup

variable {α : Type*} [DecidableEq α]

/-- Delete all occurrences of symbols in a finite set $A$ from a word $l \in \alpha^*$. -/
def del (l : List α) (A : Finset α) : List α :=
  l.filter fun x ↦ decide (x ∉ A)

/-- Definitional unfolding of `List.del`. -/
lemma del_def (l : List α) (A : Finset α) :
    l.del A = l.filter fun x ↦ decide (x ∉ A) := rfl

/-- Membership in `l.del A` holds iff an element lies in `l` and not in `A`. -/
@[simp, grind =] lemma mem_del {x : α} {l : List α} {A : Finset α} :
    x ∈ l.del A ↔ x ∈ l ∧ x ∉ A := by
  simp [del_def]

/-- Deleting any symbol set from the empty list gives the empty list. -/
@[simp, grind =] lemma del_nil (A : Finset α) : ([] : List α).del A = [] := rfl

/-- Deleting the empty set of symbols leaves any word unchanged. -/
@[simp, grind =] lemma del_empty (l : List α) : l.del ∅ = l := by
  simp [del_def]

/-- Deleting a set containing the head symbol `a` drops `a` and recurses on the tail. -/
@[simp] lemma del_cons_of_mem {a : α} (l : List α) {A : Finset α} (ha : a ∈ A) :
    (a :: l).del A = l.del A := by
  simp [del_def, ha]

/-- Deleting a set not containing the head symbol `a` preserves `a` at the front. -/
@[simp] lemma del_cons_of_notMem {a : α} (l : List α) {A : Finset α} (ha : a ∉ A) :
    (a :: l).del A = a :: l.del A := by
  simp [del_def, ha]

/-- Symbol deletion distributes over list concatenation. -/
@[simp, grind =] lemma del_append (u v : List α) (A : Finset α) :
    (u ++ v).del A = u.del A ++ v.del A := by
  simp [del_def, List.filter_append]

/-- Sequential symbol deletions compose as deletion of the union of the symbol sets. -/
@[simp, grind =] lemma del_del (l : List α) (A B : Finset α) :
    (l.del A).del B = l.del (A ∪ B) := by
  rw [del_def, del_def, del_def, List.filter_filter]
  refine List.filter_congr fun x _ ↦ ?_
  by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B <;> simp [hxA, hxB]

/-- Deleting symbols produces a subsequence (`List.Sublist`) of the original list. -/
theorem del_sublist (l : List α) (A : Finset α) : l.del A <+ l :=
  List.filter_sublist

/-- Deleting symbols preserves `List.Nodup`. -/
theorem nodup_del {l : List α} (A : Finset α) (hl : l.Nodup) : (l.del A).Nodup :=
  hl.filter _

/-- The finite set of symbols in `l.del A` is `l.toFinset \ A`. -/
@[simp, grind =] theorem toFinset_del (l : List α) (A : Finset α) :
    (l.del A).toFinset = l.toFinset \ A := by
  ext x; simp

/-- For a duplicate-free word `l`, the length of `l.del A` is `(l.toFinset \ A).card`. -/
theorem length_del_of_nodup {l : List α} (A : Finset α) (hl : l.Nodup) :
    (l.del A).length = (l.toFinset \ A).card := by
  rw [← List.toFinset_card_of_nodup (nodup_del A hl), toFinset_del]

/-- If two words agree after deleting `A`, they agree after deleting any superset `B ⊇ A`. -/
theorem del_eq_of_subset {u v : List α} {A B : Finset α} (hAB : A ⊆ B)
    (h : u.del A = v.del A) : u.del B = v.del B := by
  rw [← Finset.union_eq_right.mpr hAB, ← del_del, h, del_del]

/-- Deletion produces the empty list iff every symbol of the word lies in `A`. -/
lemma del_eq_nil_iff {l : List α} {A : Finset α} : l.del A = [] ↔ l.toFinset ⊆ A := by
  rw [List.eq_nil_iff_forall_not_mem]
  simp [Finset.subset_iff]

/-- For a duplicate-free word `u`, `u.del A = w` iff `w <+ u` and `w.toFinset = u.toFinset \ A`. -/
theorem del_eq_iff_sublist_of_nodup {u w : List α} (hu : u.Nodup) {A : Finset α} :
    u.del A = w ↔ w <+ u ∧ w.toFinset = u.toFinset \ A := by
  constructor
  · rintro rfl; exact ⟨del_sublist u A, toFinset_del u A⟩
  · rintro ⟨hwu, hwset⟩
    refine eq_of_sublist_of_nodup_of_mem_iff hu (del_sublist u A) hwu fun x ↦ ?_
    rw [← List.mem_toFinset, ← List.mem_toFinset, toFinset_del, hwset]

/-- If `w` is a common subsequence of duplicate-free words `u` and `v`, deleting
`A := (u.toFinset ∪ v.toFinset) \ w.toFinset` reduces both `u` and `v` to `w`, with
`A.card = (u.toFinset ∪ v.toFinset).card - w.length`. -/
theorem del_union_sdiff_of_sublist_of_nodup {u v w : List α} (hu : u.Nodup) (hv : v.Nodup)
    (hwu : w <+ u) (hwv : w <+ v) :
    u.del ((u.toFinset ∪ v.toFinset) \ w.toFinset) = w ∧
      v.del ((u.toFinset ∪ v.toFinset) \ w.toFinset) = w ∧
      ((u.toFinset ∪ v.toFinset) \ w.toFinset).card =
        (u.toFinset ∪ v.toFinset).card - w.length := by
  have hw_nodup : w.Nodup := hwu.nodup hu
  have hwu_set : w.toFinset ⊆ u.toFinset := fun x hx ↦
    List.mem_toFinset.mpr (hwu.subset (List.mem_toFinset.mp hx))
  have hsub_u : u.del ((u.toFinset ∪ v.toFinset) \ w.toFinset) = w := by
    refine (del_eq_iff_sublist_of_nodup hu).mpr ⟨hwu, ?_⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
    exact ⟨fun hx ↦ ⟨hwu.subset hx, fun ⟨_, hxw⟩ ↦ hxw hx⟩,
      fun ⟨hx, hnot⟩ ↦ Classical.byContradiction fun hxw ↦ hnot ⟨Or.inl hx, hxw⟩⟩
  have hsub_v : v.del ((u.toFinset ∪ v.toFinset) \ w.toFinset) = w := by
    refine (del_eq_iff_sublist_of_nodup hv).mpr ⟨hwv, ?_⟩
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_union, List.mem_toFinset]
    exact ⟨fun hx ↦ ⟨hwv.subset hx, fun ⟨_, hxw⟩ ↦ hxw hx⟩,
      fun ⟨hx, hnot⟩ ↦ Classical.byContradiction fun hxw ↦ hnot ⟨Or.inr hx, hxw⟩⟩
  have hcard : ((u.toFinset ∪ v.toFinset) \ w.toFinset).card =
      (u.toFinset ∪ v.toFinset).card - w.length := by
    rw [Finset.card_sdiff_of_subset (hwu_set.trans Finset.subset_union_left),
      List.toFinset_card_of_nodup hw_nodup]
  exact ⟨hsub_u, hsub_v, hcard⟩

/-- Two duplicate-free lists are equal iff they have the same elements and identical pairwise
`List.idxOf` order. -/
theorem eq_iff_idxOf_lt_of_nodup {l₁ l₂ : List α} (h₁ : l₁.Nodup) (h₂ : l₂.Nodup) :
    l₁ = l₂ ↔ (∀ x, x ∈ l₁ ↔ x ∈ l₂) ∧
      ∀ x y, x ∈ l₁ → y ∈ l₁ → (l₁.idxOf x < l₁.idxOf y ↔ l₂.idxOf x < l₂.idxOf y) := by
  constructor
  · rintro rfl; exact ⟨fun _ ↦ Iff.rfl, fun _ _ _ _ ↦ Iff.rfl⟩
  · rintro ⟨hmem, hord⟩
    induction l₁ generalizing l₂ with
    | nil =>
      cases l₂ with
      | nil => rfl
      | cons b _ => exact absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
    | cons a l₁ ih =>
      rcases List.nodup_cons.mp h₁ with ⟨ha₁, hl₁⟩
      cases l₂ with
      | nil => exact absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
      | cons b l₂ =>
        rcases List.nodup_cons.mp h₂ with ⟨hb₂, hl₂⟩
        have hab : a = b := by
          by_contra hne
          have hb_mem : b ∈ l₁ :=
            (List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne)
          have hlt₁ : (a :: l₁).idxOf a < (a :: l₁).idxOf b := by simp [hne]
          have hlt₂ := (hord a b List.mem_cons_self (List.mem_cons_of_mem _ hb_mem)).mp hlt₁
          simp [Ne.symm hne] at hlt₂
        subst hab
        congr 1
        refine ih hl₁ hl₂ ?_ ?_
        · intro x
          have hx := hmem x
          simp only [List.mem_cons] at hx
          exact ⟨fun hxm ↦ (hx.mp (Or.inr hxm)).resolve_left fun hxa ↦ ha₁ (hxa ▸ hxm),
            fun hxm ↦ (hx.mpr (Or.inr hxm)).resolve_left fun hxa ↦ hb₂ (hxa ▸ hxm)⟩
        · intro x y hx hy
          have hax : a ≠ x := fun h ↦ ha₁ (h ▸ hx)
          have hay : a ≠ y := fun h ↦ ha₁ (h ▸ hy)
          simpa [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay] using
            hord x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)

/-- Deleting symbols from a duplicate-free list preserves the relative `List.idxOf` order of
surviving elements. -/
theorem idxOf_del_lt_iff_of_nodup {l : List α} (hl : l.Nodup) {A : Finset α} {x y : α}
    (hx : x ∈ l.del A) (hy : y ∈ l.del A) :
    (l.del A).idxOf x < (l.del A).idxOf y ↔ l.idxOf x < l.idxOf y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨_, hl'⟩
    by_cases ha : a ∈ A
    · rw [del_cons_of_mem l ha] at hx hy ⊢
      have hax : a ≠ x := fun h ↦ (mem_del.mp hx).2 (h ▸ ha)
      have hay : a ≠ y := fun h ↦ (mem_del.mp hy).2 (h ▸ ha)
      rw [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay]
      simpa using ih hl' hx hy
    · rw [del_cons_of_notMem l ha] at hx hy ⊢
      rcases eq_or_ne a x with hax | hax <;> rcases eq_or_ne a y with hay | hay
      · subst hax hay; simp
      · subst hax; simp [hay]
      · subst hay; simp [hax]
      · have hx' : x ∈ l.del A := (List.mem_cons.mp hx).resolve_left hax.symm
        have hy' : y ∈ l.del A := (List.mem_cons.mp hy).resolve_left hay.symm
        rw [List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay,
          List.idxOf_cons_ne _ hax, List.idxOf_cons_ne _ hay]
        simpa using ih hl' hx' hy'

/-- Two duplicate-free lists agree after deleting `A` iff they share the same surviving elements
outside `A` and place every pair of surviving elements in the same relative order. -/
theorem del_eq_del_iff_of_nodup {u v : List α} (hu : u.Nodup) (hv : v.Nodup) {A : Finset α} :
    u.del A = v.del A ↔ (∀ x, x ∉ A → (x ∈ u ↔ x ∈ v)) ∧
      ∀ x y, x ∈ u → y ∈ u → x ∉ A → y ∉ A → (u.idxOf x < u.idxOf y ↔ v.idxOf x < v.idxOf y) := by
  rw [eq_iff_idxOf_lt_of_nodup (nodup_del A hu) (nodup_del A hv)]
  constructor
  · rintro ⟨hmem, hord⟩
    refine ⟨fun x hxA ↦ by simpa [mem_del, hxA] using hmem x, fun x y hxu hyu hxA hyA ↦ ?_⟩
    have hx_del : x ∈ u.del A := mem_del.mpr ⟨hxu, hxA⟩
    have hy_del : y ∈ u.del A := mem_del.mpr ⟨hyu, hyA⟩
    rw [← idxOf_del_lt_iff_of_nodup hu hx_del hy_del,
      ← idxOf_del_lt_iff_of_nodup hv ((hmem x).mp hx_del) ((hmem y).mp hy_del)]
    exact hord x y hx_del hy_del
  · rintro ⟨hmem, hord⟩
    have hmem_del : ∀ x, x ∈ u.del A ↔ x ∈ v.del A := fun x ↦ by
      simp only [mem_del]
      exact ⟨fun ⟨hx, hxA⟩ ↦ ⟨(hmem x hxA).mp hx, hxA⟩,
        fun ⟨hx, hxA⟩ ↦ ⟨(hmem x hxA).mpr hx, hxA⟩⟩
    refine ⟨hmem_del, fun x y hx_del hy_del ↦ ?_⟩
    rw [idxOf_del_lt_iff_of_nodup hu hx_del hy_del,
      idxOf_del_lt_iff_of_nodup hv ((hmem_del x).mp hx_del) ((hmem_del y).mp hy_del)]
    exact hord x y (mem_del.mp hx_del).1 (mem_del.mp hy_del).1
      (mem_del.mp hx_del).2 (mem_del.mp hy_del).2

end List

end ListDeletion

section ListDeletionDistance

namespace List

section PureReversal

variable {α : Type*}

private lemma sublist_append_singleton_of_notMem {a : α} {w r : List α}
    (har : a ∉ r) (h : a :: w <+ r ++ [a]) : w = [] := by
  induction r with
  | nil =>
    have hlen := h.length_le
    simp only [List.nil_append, List.length_cons, List.length_nil] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  | cons b r ih =>
    have hab : a ≠ b := fun hba ↦ har (hba ▸ List.mem_cons_self)
    have har' : a ∉ r := fun har' ↦ har (List.mem_cons_of_mem _ har')
    exact ih har' (List.Sublist.of_cons_of_ne hab (by simpa using h))

end PureReversal

variable {α : Type*} [DecidableEq α]

/-- Any two words can be made identical by deleting `u.toFinset ∪ v.toFinset`. -/
theorem exists_card_del_eq (u v : List α) :
    ∃ k : ℕ, ∃ A : Finset α, A.card = k ∧ u.del A = v.del A := by
  refine ⟨(u.toFinset ∪ v.toFinset).card, u.toFinset ∪ v.toFinset, rfl, ?_⟩
  rw [del_eq_nil_iff.mpr Finset.subset_union_left, del_eq_nil_iff.mpr Finset.subset_union_right]

/-- The symbol-deletion distance $d_{\mathrm{del}}(u, v) \in \mathbb{N}$ between two finite words
$u, v \in \alpha^*$: the minimum cardinality of a symbol set $A$ such that $u$ and $v$ become
equal after deleting all symbols in $A$. -/
noncomputable def delDist (u v : List α) : ℕ := by
  classical exact Nat.find (exists_card_del_eq u v)

/-- Definitional unfolding of `List.delDist`. -/
lemma delDist_def (u v : List α) :
    delDist u v = @Nat.find _ (Classical.decPred _) (exists_card_del_eq u v) := rfl

/-- `List.delDist u v` is the least cardinality of a symbol set `A` equating `u.del A` and
`v.del A`. -/
theorem isLeast_delDist (u v : List α) :
    IsLeast {k : ℕ | ∃ A : Finset α, A.card = k ∧ u.del A = v.del A} (delDist u v) := by
  classical
  exact ⟨Nat.find_spec (exists_card_del_eq u v), fun _ hk ↦ Nat.find_min' _ hk⟩

/-- Upper-bound characterization: `delDist u v ≤ k` iff there exists a symbol set `A` of
cardinality at most `k` such that `u.del A = v.del A`. -/
theorem delDist_le_iff {u v : List α} {k : ℕ} :
    delDist u v ≤ k ↔ ∃ A : Finset α, A.card ≤ k ∧ u.del A = v.del A := by
  constructor
  · intro hk
    obtain ⟨A, hAcard, hAeq⟩ := (isLeast_delDist u v).1
    exact ⟨A, hAcard ▸ hk, hAeq⟩
  · rintro ⟨A, hAcard, hAeq⟩
    exact ((isLeast_delDist u v).2 ⟨A, rfl, hAeq⟩).trans hAcard

/-- Existence of an optimal deleted symbol set achieving `List.delDist u v`. -/
theorem exists_del_eq_card_eq_delDist (u v : List α) :
    ∃ A : Finset α, A.card = delDist u v ∧ u.del A = v.del A :=
  (isLeast_delDist u v).1

/-- The deletion distance from any word to itself is $0$. -/
@[simp, grind =] theorem delDist_self (u : List α) : delDist u u = 0 :=
  Nat.eq_zero_of_le_zero (delDist_le_iff.mpr ⟨∅, by simp⟩)

/-- The deletion distance between $u$ and $v$ vanishes if and only if $u = v$. -/
@[simp, grind =] theorem delDist_eq_zero {u v : List α} : delDist u v = 0 ↔ u = v := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ delDist_self u⟩
  obtain ⟨A, hAcard, hAeq⟩ := delDist_le_iff.mp h.le
  have hAe : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hAcard)
  subst hAe
  simpa using hAeq

/-- The deletion distance between $u$ and $v$ is strictly positive iff $u \ne v$. -/
theorem delDist_pos {u v : List α} : 0 < delDist u v ↔ u ≠ v :=
  Nat.pos_iff_ne_zero.trans (not_congr delDist_eq_zero)

/-- Any two distinct words have deletion distance at least $1$. -/
theorem one_le_delDist_of_ne {u v : List α} (h : u ≠ v) : 1 ≤ delDist u v :=
  delDist_pos.mpr h

/-- Symbol deletion distance is symmetric: `delDist u v = delDist v u`. -/
theorem delDist_comm (u v : List α) : delDist u v = delDist v u := by
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hAcard, hAeq⟩ := exists_del_eq_card_eq_delDist v u
    exact delDist_le_iff.mpr ⟨A, hAcard.le, hAeq.symm⟩
  · obtain ⟨A, hAcard, hAeq⟩ := exists_del_eq_card_eq_delDist u v
    exact delDist_le_iff.mpr ⟨A, hAcard.le, hAeq.symm⟩

/-- Symbol deletion distance satisfies the triangle inequality. -/
theorem delDist_triangle (u v w : List α) : delDist u w ≤ delDist u v + delDist v w := by
  obtain ⟨A, hAcard, hAeq⟩ := exists_del_eq_card_eq_delDist u v
  obtain ⟨B, hBcard, hBeq⟩ := exists_del_eq_card_eq_delDist v w
  refine delDist_le_iff.mpr ⟨A ∪ B, (Finset.card_union_le A B).trans (by omega), ?_⟩
  calc
    u.del (A ∪ B) = (u.del A).del B := (del_del u A B).symm
    _ = (v.del A).del B := by rw [hAeq]
    _ = v.del (A ∪ B) := del_del v A B
    _ = v.del (B ∪ A) := by rw [Finset.union_comm]
    _ = (v.del B).del A := (del_del v B A).symm
    _ = (w.del B).del A := by rw [hBeq]
    _ = w.del (B ∪ A) := del_del w B A
    _ = w.del (A ∪ B) := by rw [Finset.union_comm]

/-- Trivial upper bound: `delDist u v ≤ (u.toFinset ∪ v.toFinset).card`. -/
theorem delDist_le_card_toFinset_union (u v : List α) :
    delDist u v ≤ (u.toFinset ∪ v.toFinset).card := by
  refine delDist_le_iff.mpr ⟨u.toFinset ∪ v.toFinset, le_rfl, ?_⟩
  rw [del_eq_nil_iff.mpr Finset.subset_union_left, del_eq_nil_iff.mpr Finset.subset_union_right]

/-- **LCS duality on duplicate-free words**: for `u.Nodup` and `v.Nodup`,
`delDist u v + lcsLength u v = (u.toFinset ∪ v.toFinset).card`. -/
theorem delDist_add_lcsLength_eq_of_nodup {u v : List α} (hu : u.Nodup) (hv : v.Nodup) :
    delDist u v + lcsLength u v = (u.toFinset ∪ v.toFinset).card := by
  apply le_antisymm
  · obtain ⟨Aeq_u, Aeq_v, hcard⟩ :=
      del_union_sdiff_of_sublist_of_nodup hu hv (lcs_sublist_left u v) (lcs_sublist_right u v)
    have hdel_le : delDist u v ≤ ((u.toFinset ∪ v.toFinset) \ (lcs u v).toFinset).card :=
      delDist_le_iff.mpr ⟨_, le_rfl, Aeq_u.trans Aeq_v.symm⟩
    have hlcs_le : lcsLength u v ≤ (u.toFinset ∪ v.toFinset).card := by
      calc
        lcsLength u v ≤ u.length := lcsLength_le_length_left u v
        _ = u.toFinset.card := (List.toFinset_card_of_nodup hu).symm
        _ ≤ (u.toFinset ∪ v.toFinset).card := Finset.card_le_card Finset.subset_union_left
    rw [hcard, length_lcs] at hdel_le
    omega
  · obtain ⟨B, hBcard, hBeq⟩ := exists_del_eq_card_eq_delDist u v
    set w := u.del B
    have hwu : w <+ u := del_sublist u B
    have hwv : w <+ v := hBeq ▸ del_sublist v B
    have hwu_set : w.toFinset ⊆ u.toFinset := fun x hx ↦
      List.mem_toFinset.mpr (hwu.subset (List.mem_toFinset.mp hx))
    have hsub : (u.toFinset ∪ v.toFinset) \ w.toFinset ⊆ B := by
      intro x hx
      rcases Finset.mem_sdiff.mp hx with ⟨hxuv, hxw⟩
      rcases Finset.mem_union.mp hxuv with hxu | hxv
      · exact Classical.byContradiction fun hxB ↦ hxw <| by
          simpa [w, toFinset_del] using ⟨List.mem_toFinset.mp hxu, hxB⟩
      · exact Classical.byContradiction fun hxB ↦ hxw <| by
          have : x ∈ v.del B := mem_del.mpr ⟨List.mem_toFinset.mp hxv, hxB⟩
          rw [← hBeq] at this
          exact List.mem_toFinset.mpr this
    have hcard_le : (u.toFinset ∪ v.toFinset).card - w.length ≤ B.card := by
      rw [← List.toFinset_card_of_nodup (nodup_del B hu),
        ← Finset.card_sdiff_of_subset (hwu_set.trans Finset.subset_union_left)]
      exact Finset.card_le_card hsub
    have hw_lcs : w.length ≤ lcsLength u v := length_le_lcsLength_of_sublist hwu hwv
    omega

/-- For duplicate-free words over the same symbol set (`u.toFinset = v.toFinset`),
`delDist u v + lcsLength u v = u.length`. -/
theorem delDist_eq_length_sub_lcsLength_of_nodup_of_toFinset_eq {u v : List α}
    (hu : u.Nodup) (hv : v.Nodup) (huv : u.toFinset = v.toFinset) :
    delDist u v + lcsLength u v = u.length := by
  rw [delDist_add_lcsLength_eq_of_nodup hu hv, ← huv, Finset.union_self,
    List.toFinset_card_of_nodup hu]

/-- Any common subsequence of a duplicate-free word `l` and its reversal `l.reverse` has
length at most `1`. -/
theorem lcsLength_reverse_le_one_of_nodup {l : List α} (hl : l.Nodup) :
    lcsLength l l.reverse ≤ 1 := by
  rw [← length_lcs]
  set w := lcs l l.reverse
  have hwl : w <+ l := lcs_sublist_left l l.reverse
  have hwr : w <+ l.reverse := lcs_sublist_right l l.reverse
  clear_value w
  induction l generalizing w with
  | nil => rw [List.sublist_nil.mp hwl]; simp
  | cons a l ih =>
    rcases List.nodup_cons.mp hl with ⟨hal, hl'⟩
    rw [List.reverse_cons] at hwr
    rcases List.sublist_cons_iff.mp hwl with hwl' | ⟨w', rfl, _⟩
    · have ha_w : a ∉ w := fun haw ↦ hal (hwl'.subset haw)
      have hwr' : w <+ l.reverse := by
        rcases List.sublist_append_iff.mp hwr with ⟨u₁, u₂, rfl, hu₁, hu₂⟩
        rcases List.sublist_cons_iff.mp hu₂ with hu₂' | ⟨r, hr, _⟩
        · rw [List.sublist_nil.mp hu₂', List.append_nil]
          exact hu₁
        · exact absurd (List.mem_append_right u₁ (hr ▸ List.mem_cons_self)) ha_w
      exact ih hl' w hwl' hwr'
    · have har : a ∉ l.reverse := by simpa using hal
      rw [sublist_append_singleton_of_notMem har hwr]
      simp

/-- Exact reversal LCS identity: for a duplicate-free word `l` of length at least `1`,
`lcsLength l l.reverse = 1`. -/
theorem lcsLength_reverse_of_nodup {l : List α} (hl : l.Nodup) (hlen : 1 ≤ l.length) :
    lcsLength l l.reverse = 1 := by
  apply le_antisymm (lcsLength_reverse_le_one_of_nodup hl)
  cases l with
  | nil => simp at hlen
  | cons a l =>
    have h1 : [a] <+ a :: l := List.singleton_sublist.mpr List.mem_cons_self
    have h2 : [a] <+ (a :: l).reverse :=
      List.singleton_sublist.mpr (List.mem_reverse.mpr List.mem_cons_self)
    simpa using length_le_lcsLength_of_sublist h1 h2

/-- Real-valued symbol-deletion distance $d_{\mathrm{del},\mathbb{R}}(u, v) \in \mathbb{R}$. -/
noncomputable def delDistReal (u v : List α) : ℝ := (delDist u v : ℝ)

/-- Definitional unfolding of `List.delDistReal`. -/
@[grind =] lemma delDistReal_def (u v : List α) : delDistReal u v = (delDist u v : ℝ) := rfl

/-- The real-valued deletion distance is nonnegative. -/
lemma delDistReal_nonneg (u v : List α) : 0 ≤ delDistReal u v := Nat.cast_nonneg (delDist u v)

/-- The real-valued deletion distance from a word to itself is $0$. -/
@[simp, grind =] lemma delDistReal_self (u : List α) : delDistReal u u = 0 := by
  rw [delDistReal_def, delDist_self, Nat.cast_zero]

/-- The real-valued deletion distance vanishes iff the two words are equal. -/
@[simp, grind =] lemma delDistReal_eq_zero {u v : List α} : delDistReal u v = 0 ↔ u = v :=
  Nat.cast_eq_zero.trans delDist_eq_zero

/-- The real-valued deletion distance is strictly positive iff the two words are distinct. -/
lemma delDistReal_pos {u v : List α} : 0 < delDistReal u v ↔ u ≠ v :=
  Nat.cast_pos.trans delDist_pos

/-- Any two distinct words have real-valued deletion distance at least $1$. -/
lemma one_le_delDistReal_of_ne {u v : List α} (h : u ≠ v) : 1 ≤ delDistReal u v :=
  Nat.one_le_cast.mpr (one_le_delDist_of_ne h)

/-- The real-valued deletion distance is symmetric. -/
lemma delDistReal_comm (u v : List α) : delDistReal u v = delDistReal v u :=
  congrArg Nat.cast (delDist_comm u v)

/-- The real-valued deletion distance satisfies the triangle inequality. -/
lemma delDistReal_triangle (u v w : List α) :
    delDistReal u w ≤ delDistReal u v + delDistReal v w := by
  rw [delDistReal_def, delDistReal_def, delDistReal_def]
  exact_mod_cast delDist_triangle u v w

end List

end ListDeletionDistance

section WithDelDistCarrier

namespace List

/-- Type synonym around `List` equipping finite words over $\alpha$ with the symbol-deletion
metric (`MetricSpace`). -/
def WithDelDist (α : Type*) : Type _ := List α

namespace WithDelDist

variable {α : Type*}

/-- The empty word inhabits `List.WithDelDist`. -/
instance instInhabited : Inhabited (WithDelDist α) := ⟨([] : List α)⟩

/-- Over any nonempty alphabet $\alpha$, `List.WithDelDist` is nontrivial. -/
instance instNontrivial [Nonempty α] : Nontrivial (WithDelDist α) := by
  obtain ⟨a⟩ := ‹Nonempty α›
  exact ⟨([] : List α), ([a] : List α), (List.cons_ne_nil a []).symm⟩

/-- Equivalence wrapping a word `List` into `List.WithDelDist`. -/
@[match_pattern] def toWithDelDist : List α ≃ WithDelDist α := Equiv.refl _

/-- Equivalence unwrapping a `List.WithDelDist` word back to `List`. -/
@[match_pattern] def ofWithDelDist : WithDelDist α ≃ List α := Equiv.refl _

/-- Inverse of `List.WithDelDist.toWithDelDist`. -/
@[simp, grind =] theorem toWithDelDist_symm_eq : (@toWithDelDist α).symm = ofWithDelDist := rfl

/-- Inverse of `List.WithDelDist.ofWithDelDist`. -/
@[simp, grind =] theorem ofWithDelDist_symm_eq : (@ofWithDelDist α).symm = toWithDelDist := rfl

/-- Wrapping after unwrapping on `List.WithDelDist` is the identity. -/
@[simp, grind =] theorem toWithDelDist_ofWithDelDist (x : WithDelDist α) :
    toWithDelDist (ofWithDelDist x) = x := rfl

/-- Unwrapping after wrapping on `List.WithDelDist` is the identity. -/
@[simp, grind =] theorem ofWithDelDist_toWithDelDist (x : List α) :
    ofWithDelDist (toWithDelDist x) = x := rfl

/-- Injectivity equivalence for `List.WithDelDist.toWithDelDist`. -/
theorem toWithDelDist_inj {x y : List α} :
    toWithDelDist x = toWithDelDist y ↔ x = y := Iff.rfl

/-- Injectivity equivalence for `List.WithDelDist.ofWithDelDist`. -/
theorem ofWithDelDist_inj {x y : WithDelDist α} :
    ofWithDelDist x = ofWithDelDist y ↔ x = y :=
  Iff.rfl

/-- Decidable equality on `List.WithDelDist` inherited from `List`. -/
instance instDecidableEq [DecidableEq α] : DecidableEq (WithDelDist α) :=
  fun x y ↦ decidable_of_iff (ofWithDelDist x = ofWithDelDist y) ofWithDelDist_inj

/-- Distance on `List.WithDelDist` given by `List.delDistReal` on underlying words. -/
noncomputable instance instDist [DecidableEq α] : Dist (WithDelDist α) where
  dist x y := List.delDistReal (ofWithDelDist x) (ofWithDelDist y)

/-- Distance on `List.WithDelDist` unfolds to `List.delDistReal` on the underlying `List` words. -/
@[simp, grind =] lemma dist_eq [DecidableEq α] (x y : WithDelDist α) :
    dist x y = List.delDistReal (ofWithDelDist x) (ofWithDelDist y) := rfl

/-- Pseudo-metric space structure on `List.WithDelDist`. -/
noncomputable instance instPseudoMetricSpace [DecidableEq α] :
    PseudoMetricSpace (WithDelDist α) where
  dist_self x := List.delDistReal_self (ofWithDelDist x)
  dist_comm x y := List.delDistReal_comm (ofWithDelDist x) (ofWithDelDist y)
  dist_triangle x y z :=
    List.delDistReal_triangle (ofWithDelDist x) (ofWithDelDist y) (ofWithDelDist z)

/-- Metric space structure on `List.WithDelDist`. -/
noncomputable instance instMetricSpace [DecidableEq α] : MetricSpace (WithDelDist α) where
  eq_of_dist_eq_zero h := ofWithDelDist_inj.mp (List.delDistReal_eq_zero.mp h)

end WithDelDist

end List

end WithDelDistCarrier

section PermutationDeletion

namespace Equiv.Perm

/-- Delete the symbol set `A` from the one-line notation `(List.finRange n).map σ` of a
permutation `σ : Equiv.Perm (Fin n)`. -/
def del {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : List (Fin n) :=
  ((List.finRange n).map σ).del A

/-- Definitional unfolding of `Equiv.Perm.del`. -/
lemma del_def {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    σ.del A = ((List.finRange n).map σ).del A := rfl

/-- Bridge to `Equiv.Perm.toUlamString`: `σ.del A = (σ.toUlamString n).toList.del A`. -/
theorem del_eq_toUlamString_del {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    σ.del A = (σ.toUlamString n).toList.del A := rfl

/-- An element `x : Fin n` lies in `σ.del A` iff `x ∉ A`. -/
@[simp, grind =] theorem mem_del {n : ℕ} {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)}
    {x : Fin n} : x ∈ σ.del A ↔ x ∉ A := by
  simp only [del_def, List.mem_del, List.mem_map, List.mem_finRange, true_and,
    and_iff_right_iff_imp]
  exact fun _ ↦ ⟨σ.symm x, σ.apply_symm_apply x⟩

/-- Deleting the empty set from `σ` recovers its one-line list `(List.finRange n).map σ`. -/
@[simp, grind =] theorem del_empty {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    σ.del ∅ = (List.finRange n).map σ :=
  List.del_empty _

/-- Sequential permutation deletions compose via union of the deleted sets. -/
@[simp, grind =] theorem del_del {n : ℕ} (σ : Equiv.Perm (Fin n)) (A B : Finset (Fin n)) :
    (σ.del A).del B = σ.del (A ∪ B) :=
  List.del_del _ A B

/-- Any deleted permutation word `σ.del A` is duplicate-free (`List.Nodup`). -/
theorem nodup_del {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) : (σ.del A).Nodup :=
  List.nodup_del A ((List.nodup_finRange n).map σ.injective)

/-- The length of `σ.del A` equals `n - A.card`. -/
theorem length_del {n : ℕ} (σ : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    (σ.del A).length = n - A.card := by
  have hto : ((List.finRange n).map σ).toFinset = Finset.univ := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and, Finset.mem_univ,
      iff_true]
    exact ⟨σ.symm x, σ.apply_symm_apply x⟩
  rw [del_def, List.length_del_of_nodup A ((List.nodup_finRange n).map σ.injective), hto,
    Finset.card_sdiff_of_subset (Finset.subset_univ A), Finset.card_univ, Fintype.card_fin]

/-- Monotonicity of equality under passing to a superset of deleted symbols. -/
theorem del_eq_of_subset {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {A B : Finset (Fin n)}
    (hAB : A ⊆ B) (h : σ.del A = τ.del A) : σ.del B = τ.del B :=
  List.del_eq_of_subset hAB h

private lemma idxOf_map_finRange {n : ℕ} (τ : Equiv.Perm (Fin n)) (x : Fin n) :
    ((List.finRange n).map τ).idxOf x = (τ.symm x).val := by
  have hnd : ((List.finRange n).map τ).Nodup := (List.nodup_finRange n).map τ.injective
  have hlt : (τ.symm x).val < ((List.finRange n).map τ).length := by simp
  have hget : ((List.finRange n).map τ)[(τ.symm x).val]'hlt = x := by simp
  conv_lhs => rw [← hget]
  exact List.Nodup.idxOf_getElem hnd (τ.symm x).val hlt

/-- For surviving symbols `x ∉ A` and `y ∉ A`, `x` precedes `y` in `σ.del A` iff
`σ.symm x < σ.symm y`. -/
theorem idxOf_del_lt_iff {n : ℕ} {σ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} {x y : Fin n}
    (hx : x ∉ A) (hy : y ∉ A) :
    (σ.del A).idxOf x < (σ.del A).idxOf y ↔ σ.symm x < σ.symm y := by
  have hx_del : x ∈ ((List.finRange n).map σ).del A := del_def σ A ▸ mem_del.mpr hx
  have hy_del : y ∈ ((List.finRange n).map σ).del A := del_def σ A ▸ mem_del.mpr hy
  rw [del_def,
    List.idxOf_del_lt_iff_of_nodup ((List.nodup_finRange n).map σ.injective) hx_del hy_del,
    idxOf_map_finRange, idxOf_map_finRange, ← Fin.lt_def]

/-- **Relative-order characterization**: `σ.del A = γ.del A` iff `σ.symm` and `γ.symm` induce
the same strict order on all surviving symbols outside `A`. -/
theorem del_eq_iff_forall_lt {n : ℕ} {σ γ : Equiv.Perm (Fin n)} {A : Finset (Fin n)} :
    σ.del A = γ.del A ↔
      ∀ x y : Fin n, x ∉ A → y ∉ A → (σ.symm x < σ.symm y ↔ γ.symm x < γ.symm y) := by
  have hu : ((List.finRange n).map σ).Nodup := (List.nodup_finRange n).map σ.injective
  have hv : ((List.finRange n).map γ).Nodup := (List.nodup_finRange n).map γ.injective
  have hmem_s : ∀ x : Fin n, x ∈ (List.finRange n).map σ := fun x ↦ by
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨σ.symm x, σ.apply_symm_apply x⟩
  have hmem_g : ∀ x : Fin n, x ∈ (List.finRange n).map γ := fun x ↦ by
    simp only [List.mem_map, List.mem_finRange, true_and]
    exact ⟨γ.symm x, γ.apply_symm_apply x⟩
  rw [del_def, del_def, List.del_eq_del_iff_of_nodup hu hv]
  constructor
  · rintro ⟨_, hord⟩ x y hx hy
    have h := hord x y (hmem_s x) (hmem_s y) hx hy
    rw [idxOf_map_finRange, idxOf_map_finRange, idxOf_map_finRange, idxOf_map_finRange,
      ← Fin.lt_def, ← Fin.lt_def] at h
    exact h
  · intro hord
    refine ⟨fun x _ ↦ ⟨fun _ ↦ hmem_g x, fun _ ↦ hmem_s x⟩, fun x y _ _ hx hy ↦ ?_⟩
    rw [idxOf_map_finRange, idxOf_map_finRange, idxOf_map_finRange, idxOf_map_finRange,
      ← Fin.lt_def, ← Fin.lt_def]
    exact hord x y hx hy

private lemma dite_pos' {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α}
    (h : c) : (if h' : c then t h' else e h') = t h := by
  split_ifs
  rfl

private lemma dite_neg' {α : Sort*} {c : Prop} [Decidable c] {t : c → α} {e : ¬ c → α}
    (h : ¬ c) : (if h' : c then t h' else e h') = e h := by
  split_ifs
  rfl

private noncomputable def cylinderPerm {n : ℕ} (α : Equiv.Perm (Fin n)) (A P : Finset (Fin n))
    (ψ : ↥P ≃o ↥(Finset.univ.filter fun i : Fin n ↦ α i ∉ A))
    (e : ↥(Pᶜ) ≃ ↥A) : Equiv.Perm (Fin n) where
  toFun i := if hi : i ∈ P then α (ψ ⟨i, hi⟩).val else (e ⟨i, Finset.mem_compl.mpr hi⟩).val
  invFun x :=
    if hx : x ∈ A then (e.symm ⟨x, hx⟩).val
    else (ψ.symm ⟨α.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩⟩).val
  left_inv i := by
    dsimp only
    by_cases hi : i ∈ P
    · rw [dite_pos' hi]
      have hnot : α (ψ ⟨i, hi⟩).val ∉ A := (Finset.mem_filter.mp (ψ ⟨i, hi⟩).property).2
      rw [dite_neg' hnot]
      have hsub : (⟨α.symm (α (ψ ⟨i, hi⟩).val),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hnot]⟩⟩ :
          ↥(Finset.univ.filter fun k : Fin n ↦ α k ∉ A)) = ψ ⟨i, hi⟩ := Subtype.ext (by simp)
      rw [hsub, ψ.symm_apply_apply]
    · rw [dite_neg' hi]
      have hmem : (e ⟨i, Finset.mem_compl.mpr hi⟩).val ∈ A := (e ⟨i, _⟩).property
      rw [dite_pos' hmem]
      exact congrArg Subtype.val (e.symm_apply_apply ⟨i, Finset.mem_compl.mpr hi⟩)
  right_inv x := by
    dsimp only
    by_cases hx : x ∈ A
    · rw [dite_pos' hx]
      have hnot : (e.symm ⟨x, hx⟩).val ∉ P := Finset.mem_compl.mp (e.symm ⟨x, hx⟩).property
      rw [dite_neg' hnot]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
    · rw [dite_neg' hx]
      have hin : (ψ.symm ⟨α.symm x,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩⟩).val ∈ P :=
        (ψ.symm _).property
      rw [dite_pos' hin]
      have hsub : (⟨(ψ.symm ⟨α.symm x,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩⟩).val, hin⟩ : ↥P) =
          ψ.symm ⟨α.symm x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hx]⟩⟩ :=
        rfl
      rw [hsub, ψ.apply_symm_apply]
      exact α.apply_symm_apply x

private noncomputable def cylinderFiberEquiv {n : ℕ} (α : Equiv.Perm (Fin n))
    (A P : Finset (Fin n))
    (hP : P.card = (Finset.univ.filter fun i : Fin n ↦ α i ∉ A).card) :
    (↥(Pᶜ) ≃ ↥A) ≃
      {γ : Equiv.Perm (Fin n) // γ.del A = α.del A ∧ ∀ i : Fin n, γ i ∉ A ↔ i ∈ P} :=
  let Q := Finset.univ.filter fun i : Fin n ↦ α i ∉ A
  let ψ : ↥P ≃o ↥Q := (P.orderIsoOfFin hP).symm.trans (Q.orderIsoOfFin rfl)
  { toFun := fun e ↦
      ⟨cylinderPerm α A P ψ e, by
        refine ⟨del_eq_iff_forall_lt.mpr fun x y hx hy ↦ ?_, fun i ↦ ?_⟩
        · have hsymm (z : Fin n) (hz : z ∉ A) :
              (cylinderPerm α A P ψ e).symm z =
                (ψ.symm ⟨α.symm z, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hz]⟩⟩).val :=
            dite_neg' hz
          rw [hsymm x hx, hsymm y hy]
          rw [Subtype.coe_lt_coe, OrderIso.lt_iff_lt, Subtype.mk_lt_mk]
        · by_cases hi : i ∈ P
          · have hval : cylinderPerm α A P ψ e i = α (ψ ⟨i, hi⟩).val := dite_pos' hi
            rw [hval]
            exact ⟨fun _ ↦ hi, fun _ ↦ (Finset.mem_filter.mp (ψ ⟨i, hi⟩).property).2⟩
          · have hval : cylinderPerm α A P ψ e i = (e ⟨i, Finset.mem_compl.mpr hi⟩).val :=
              dite_neg' hi
            rw [hval]
            exact ⟨fun hnot ↦ absurd (e ⟨i, Finset.mem_compl.mpr hi⟩).property hnot,
              fun h ↦ absurd h hi⟩⟩
    invFun := fun ⟨γ, _, hpos⟩ ↦
      { toFun := fun i ↦ ⟨γ i.val,
        not_not.mp ((hpos i.val).not.mpr (Finset.mem_compl.mp i.property))⟩
        invFun := fun x ↦ ⟨γ.symm x.val, Finset.mem_compl.mpr
          fun hmem ↦ ((hpos (γ.symm x.val)).mpr hmem) (by simp)⟩
        left_inv := fun i ↦ Subtype.ext (γ.symm_apply_apply i.val)
        right_inv := fun x ↦ Subtype.ext (γ.apply_symm_apply x.val) }
    left_inv := fun e ↦ by
      apply _root_.Equiv.ext
      rintro ⟨i, hi⟩
      apply Subtype.ext
      change (if h : i ∈ P then _ else (e ⟨i, Finset.mem_compl.mpr h⟩).val) = (e ⟨i, hi⟩).val
      rw [dite_neg' (Finset.mem_compl.mp hi)]
    right_inv := fun ⟨γ, hγ, hpos⟩ ↦ by
      apply Subtype.ext
      apply Equiv.Perm.ext
      intro i
      by_cases hi : i ∈ P
      · change (if h : i ∈ P then α (ψ ⟨i, h⟩).val else _) = γ i
        rw [dite_pos' hi]
        let θ : ↥P ≃o ↥Q :=
          { toFun := fun j ↦ ⟨α.symm (γ j.val),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (hpos j.val).mpr j.property⟩⟩
            invFun := fun k ↦ ⟨γ.symm (α k.val), (hpos (γ.symm (α k.val))).mp
              (by simpa using (Finset.mem_filter.mp k.property).2)⟩
            left_inv := fun j ↦ Subtype.ext (by simp)
            right_inv := fun k ↦ Subtype.ext (by simp)
            map_rel_iff' := fun {j₁ j₂} ↦ by
              rcases eq_or_ne j₁ j₂ with rfl | hne
              · simp
              · have hj₁ : γ j₁.val ∉ A := (hpos j₁.val).mpr j₁.property
                have hj₂ : γ j₂.val ∉ A := (hpos j₂.val).mpr j₂.property
                have hord := (del_eq_iff_forall_lt.mp hγ) (γ j₁.val) (γ j₂.val) hj₁ hj₂
                simp only [Equiv.symm_apply_apply] at hord
                have hne_val : j₁.val ≠ j₂.val := fun h ↦ hne (Subtype.ext h)
                have hne_img : α.symm (γ j₁.val) ≠ α.symm (γ j₂.val) :=
                  α.symm.injective.ne (γ.injective.ne hne_val)
                simp only [Equiv.coe_fn_mk, Subtype.mk_le_mk]
                rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
                simp only [hne_img, hne, or_false]
                exact hord.symm.trans Subtype.coe_lt_coe }
        have hθ : θ = ψ := Subsingleton.elim θ ψ
        have hpt : (ψ ⟨i, hi⟩).val = α.symm (γ i) := by rw [← hθ]; rfl
        rw [hpt, α.apply_symm_apply]
      · exact dite_neg' hi }

/-- **Cylinder cardinality**: for any permutation `α : Equiv.Perm (Fin n)` and deleted symbol
set `A : Finset (Fin n)`, the number of permutations `γ` satisfying `γ.del A = α.del A` is the
falling factorial `Nat.descFactorial n A.card`. -/
theorem card_filter_del_eq {n : ℕ} (α : Equiv.Perm (Fin n)) (A : Finset (Fin n)) :
    (Finset.univ.filter fun γ : Equiv.Perm (Fin n) ↦ γ.del A = α.del A).card =
      Nat.descFactorial n A.card := by
  classical
  let Q : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ α i ∉ A
  have hQ_eq : Q = (Finset.univ \ A).map α.symm.toEmbedding := by ext i; simp [Q]
  have hQ_card : Q.card = n - A.card := by
    rw [hQ_eq, Finset.card_map, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin]
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun γ ↦ γ.del A = α.del A
  let posSet : Equiv.Perm (Fin n) → Finset (Fin n) :=
    fun γ ↦ Finset.univ.filter fun i : Fin n ↦ γ i ∉ A
  have hmaps : ∀ γ ∈ S, posSet γ ∈ (Finset.univ : Finset (Fin n)).powersetCard Q.card := by
    intro γ _
    rw [Finset.mem_powersetCard]
    refine ⟨Finset.subset_univ _, ?_⟩
    have hpos_eq : posSet γ = (Finset.univ \ A).map γ.symm.toEmbedding := by
      ext i; simp [posSet]
    rw [hpos_eq, Finset.card_map, hQ_eq, Finset.card_map]
  change S.card = Nat.descFactorial n A.card
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hAle : A.card ≤ n := by simpa using Finset.card_le_univ A
  have hfiber : ∀ P ∈ (Finset.univ : Finset (Fin n)).powersetCard Q.card,
      (S.filter fun γ ↦ posSet γ = P).card = Nat.factorial A.card := by
    intro P hP
    have hPcard : P.card = Q.card := (Finset.mem_powersetCard.mp hP).2
    have hcard_eq : (S.filter fun γ ↦ posSet γ = P).card =
        Fintype.card {γ : Equiv.Perm (Fin n) //
          γ.del A = α.del A ∧ ∀ i : Fin n, γ i ∉ A ↔ i ∈ P} := by
      rw [← Fintype.card_coe]
      refine Fintype.card_congr
        { toFun := fun ⟨γ, hγ⟩ ↦
            ⟨γ, (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2, fun i ↦ by
              have h := Finset.ext_iff.mp (Finset.mem_filter.mp hγ).2 i
              simpa [posSet] using h⟩
          invFun := fun ⟨γ, h1, h2⟩ ↦
            ⟨γ, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩,
              by ext i; simpa [posSet] using h2 i⟩⟩
          left_inv := fun ⟨_, _⟩ ↦ rfl
          right_inv := fun ⟨_, _, _⟩ ↦ rfl }
    rw [hcard_eq, ← Fintype.card_congr (cylinderFiberEquiv α A P hPcard)]
    have hPc_card : Fintype.card ↥(Pᶜ) = Fintype.card ↥A := by
      simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, hPcard, hQ_card]
      omega
    let e0 : ↥(Pᶜ) ≃ ↥A := Fintype.equivOfCardEq hPc_card
    rw [Fintype.card_congr (_root_.Equiv.equivCongr e0 (_root_.Equiv.refl ↥A))]
    change Fintype.card (_root_.Equiv.Perm ↥A) = Nat.factorial A.card
    rw [Fintype.card_perm, Fintype.card_coe]
  rw [Finset.sum_congr rfl hfiber, Finset.sum_const, Finset.card_powersetCard,
    Finset.card_univ, Fintype.card_fin, hQ_card, smul_eq_mul,
    Nat.choose_symm hAle, mul_comm, Nat.descFactorial_eq_factorial_mul_choose]

/-- The symbol-deletion distance `σ.delDist τ` between permutations `σ, τ : Equiv.Perm (Fin n)`
via their one-line lists. -/
noncomputable def delDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : ℕ :=
  List.delDist ((List.finRange n).map σ) ((List.finRange n).map τ)

/-- Definitional unfolding of `Equiv.Perm.delDist`. -/
lemma delDist_def {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    σ.delDist τ = List.delDist ((List.finRange n).map σ) ((List.finRange n).map τ) := rfl

/-- Bridge to `Equiv.Perm.toUlamString`: `σ.delDist τ` equals `List.delDist` on their
`toUlamString` lists. -/
theorem delDist_eq_toList_toUlamString {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    σ.delDist τ = List.delDist (σ.toUlamString n).toList (τ.toUlamString n).toList := rfl

/-- Permutation deletion distance from `σ` to itself is `0`. -/
@[simp, grind =] theorem delDist_self {n : ℕ} (σ : Equiv.Perm (Fin n)) : σ.delDist σ = 0 :=
  List.delDist_self _

/-- Permutation deletion distance vanishes iff the two permutations are equal. -/
@[simp, grind =] theorem delDist_eq_zero {n : ℕ} {σ τ : Equiv.Perm (Fin n)} :
    σ.delDist τ = 0 ↔ σ = τ := by
  rw [delDist_def, List.delDist_eq_zero]
  exact ⟨fun h ↦ (Equiv.Perm.toUlamString_injective n) (UlamString.ext h), fun h ↦ h ▸ rfl⟩

/-- Permutation deletion distance is strictly positive iff `σ ≠ τ`. -/
theorem delDist_pos {n : ℕ} {σ τ : Equiv.Perm (Fin n)} : 0 < σ.delDist τ ↔ σ ≠ τ :=
  Nat.pos_iff_ne_zero.trans (not_congr delDist_eq_zero)

/-- Any two distinct permutations have deletion distance at least `1`. -/
theorem one_le_delDist_of_ne {n : ℕ} {σ τ : Equiv.Perm (Fin n)} (h : σ ≠ τ) :
    1 ≤ σ.delDist τ :=
  delDist_pos.mpr h

/-- Permutation deletion distance is symmetric. -/
theorem delDist_comm {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : σ.delDist τ = τ.delDist σ :=
  List.delDist_comm _ _

/-- Permutation deletion distance satisfies the triangle inequality. -/
theorem delDist_triangle {n : ℕ} (σ τ ρ : Equiv.Perm (Fin n)) :
    σ.delDist ρ ≤ σ.delDist τ + τ.delDist ρ :=
  List.delDist_triangle _ _ _

/-- Upper-bound characterization for permutation deletion distance. -/
theorem delDist_le_iff {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {k : ℕ} :
    σ.delDist τ ≤ k ↔ ∃ A : Finset (Fin n), A.card ≤ k ∧ σ.del A = τ.del A :=
  List.delDist_le_iff

/-- For `k ≤ n`, `σ.delDist τ ≤ k` iff there exists a symbol set `A` of exact cardinality
`A.card = k` with `σ.del A = τ.del A`. -/
theorem delDist_le_iff_exists_card_eq {n : ℕ} {σ τ : Equiv.Perm (Fin n)} {k : ℕ} (hk : k ≤ n) :
    σ.delDist τ ≤ k ↔ ∃ A : Finset (Fin n), A.card = k ∧ σ.del A = τ.del A := by
  constructor
  · intro hle
    obtain ⟨A₀, hA₀card, hA₀eq⟩ := delDist_le_iff.mp hle
    have hrem : k - A₀.card ≤ (Finset.univ \ A₀).card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ A₀), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨B, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hrem
    have hdisj : _root_.Disjoint A₀ B :=
      Finset.disjoint_left.mpr fun x hxA hxB ↦ (Finset.mem_sdiff.mp (hBsub hxB)).2 hxA
    refine ⟨A₀ ∪ B, ?_, del_eq_of_subset Finset.subset_union_left hA₀eq⟩
    rw [Finset.card_union_of_disjoint hdisj, hBcard]
    omega
  · rintro ⟨A, hAcard, hAeq⟩
    exact delDist_le_iff.mpr ⟨A, hAcard.le, hAeq⟩

/-- **Diameter bound**: any two permutations of `Fin n` have deletion distance at most `n - 1`. -/
theorem delDist_le_sub_one {n : ℕ} (σ τ : Equiv.Perm (Fin n)) : σ.delDist τ ≤ n - 1 := by
  by_cases hn : n = 0
  · subst hn; simp [Subsingleton.elim σ τ]
  · let x₀ : Fin n := ⟨0, Nat.pos_of_ne_zero hn⟩
    let A : Finset (Fin n) := ({x₀} : Finset (Fin n))ᶜ
    refine delDist_le_iff.mpr ⟨A, ?_, ?_⟩
    · rw [Finset.card_compl, Fintype.card_fin, Finset.card_singleton]
    · rw [del_eq_iff_forall_lt]
      intro x y hx hy
      have hx0 : x = x₀ := by simpa [A] using hx
      have hy0 : y = x₀ := by simpa [A] using hy
      subst hx0 hy0; simp

/-- **Permutation LCS identity**: `σ.delDist τ + lcsLength (map σ) (map τ) = n`. -/
theorem delDist_add_lcsLength_eq {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    σ.delDist τ + List.lcsLength ((List.finRange n).map σ) ((List.finRange n).map τ) = n := by
  have hu : ((List.finRange n).map σ).Nodup := (List.nodup_finRange n).map σ.injective
  have hv : ((List.finRange n).map τ).Nodup := (List.nodup_finRange n).map τ.injective
  have hto : ((List.finRange n).map σ).toFinset = ((List.finRange n).map τ).toFinset := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, List.mem_finRange, true_and]
    exact ⟨fun _ ↦ ⟨τ.symm x, τ.apply_symm_apply x⟩, fun _ ↦ ⟨σ.symm x, σ.apply_symm_apply x⟩⟩
  rw [delDist_def]
  simpa using List.delDist_eq_length_sub_lcsLength_of_nodup_of_toFinset_eq hu hv hto

private theorem editDist_lcsLength_bounds {α : Type*} [DecidableEq α] (u v : List α) :
    u.length ≤ List.editDist u v + List.lcsLength u v ∧
      List.editDist u v + 2 * List.lcsLength u v ≤ u.length + v.length := by
  have mono {s t x y : List α} (hs : s.Sublist x) (ht : t.Sublist y) :
      List.lcsLength s t ≤ List.lcsLength x y := by
    rw [← List.length_lcs s t]
    exact List.length_le_lcsLength_of_sublist ((List.lcs_sublist_left s t).trans hs)
      ((List.lcs_sublist_right s t).trans ht)
  induction u generalizing v with
  | nil => simp
  | cons a u ihu =>
    induction v with
    | nil => simp
    | cons b v ihv =>
      have hd := ihu v
      have hl := ihu (b :: v)
      have hl' := mono (List.sublist_cons_self a u) (List.Sublist.refl (b :: v))
      have hr' := mono (List.Sublist.refl (a :: u)) (List.sublist_cons_self b v)
      have hd' := mono (List.sublist_cons_self a u) (List.sublist_cons_self b v)
      simp only [List.length_cons] at hl ihv ⊢
      rw [List.editDist_cons_cons, List.lcsLength_cons_cons]
      rw [List.lcsLength_cons_cons] at hl' hr' hd'
      by_cases hab : a = b <;> simp only [hab, ↓reduceIte] at * <;> constructor <;> omega

/-- On permutations of the same symbols, the Levenshtein distance lies between the symbol-deletion
distance and twice that distance. Insertion/deletion distance is twice the deficit in longest
common subsequence length (Cheng et al., §4); a substitution costs at most two such edits
(Charikar et al., §4.1). For permutations, `delDist_add_lcsLength_eq` identifies the deficit. -/
theorem ulamDist_mem_Icc_delDist {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    Equiv.Perm.ulamDist n σ τ ∈ Set.Icc (σ.delDist τ : ℝ) (2 * (σ.delDist τ : ℝ)) := by
  have h := editDist_lcsLength_bounds ((List.finRange n).map σ) ((List.finRange n).map τ)
  simp only [List.length_map, List.length_finRange] at h
  have heq := delDist_add_lcsLength_eq σ τ
  rw [Equiv.Perm.ulamDist_def, UlamString.ulamDist_apply, toList_toUlamString, toList_toUlamString]
  have hn :
      σ.delDist τ ≤ List.editDist ((List.finRange n).map σ) ((List.finRange n).map τ) ∧
      List.editDist ((List.finRange n).map σ) ((List.finRange n).map τ) ≤ 2 * σ.delDist τ := by
    omega
  exact ⟨by exact_mod_cast hn.1, by exact_mod_cast hn.2⟩

/-- **Diameter realization by reversal**: for `1 ≤ n`, reversing a permutation realizes the
maximum deletion distance `n - 1`. -/
theorem delDist_mul_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) (hn : 1 ≤ n) :
    (σ * Fin.revPerm).delDist σ = n - 1 := by
  have hrev :
      (List.finRange n).map (σ * (Fin.revPerm : Equiv.Perm (Fin n))) =
        ((List.finRange n).map σ).reverse := by
    rw [← List.map_reverse]
    have hfin : (List.finRange n).reverse = (List.finRange n).map Fin.rev := by
      refine List.ext_getElem (by simp) fun i h₁ h₂ ↦ ?_
      simp [Fin.rev]
      omega
    rw [hfin, List.map_map]
    refine List.map_congr_left fun i _ ↦ ?_
    rfl
  have hlcs : List.lcsLength ((List.finRange n).map (σ * (Fin.revPerm : Equiv.Perm (Fin n))))
      ((List.finRange n).map σ) = 1 := by
    rw [hrev, List.lcsLength_comm]
    exact List.lcsLength_reverse_of_nodup ((List.nodup_finRange n).map σ.injective) (by simpa)
  have hsum := delDist_add_lcsLength_eq (σ * (Fin.revPerm : Equiv.Perm (Fin n))) σ
  rw [hlcs] at hsum
  omega

end Equiv.Perm

end PermutationDeletion

section InversionAndOrderDisagreementGraphs

open scoped symmDiff

namespace SimpleGraph

/-- The inversion graph $I_\sigma$ of a permutation $\sigma \in \mathfrak{S}_n$: vertices
$x, y \in \mathrm{Fin}\,n$ are adjacent iff $(x < y \land \sigma(y) < \sigma(x))$ or
$(y < x \land \sigma(x) < \sigma(y))$. -/
def inversionGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj x y := (x < y ∧ σ y < σ x) ∨ (y < x ∧ σ x < σ y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun x h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl x h⟩

/-- Adjacency characterization for `SimpleGraph.inversionGraph`. -/
@[simp, grind =] lemma inversionGraph_adj {n : ℕ} (σ : Equiv.Perm (Fin n)) (x y : Fin n) :
    (inversionGraph σ).Adj x y ↔ (x < y ∧ σ y < σ x) ∨ (y < x ∧ σ x < σ y) :=
  Iff.rfl

/-- Decidable adjacency on `SimpleGraph.inversionGraph`. -/
instance instDecidableRelInversionGraphAdj {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    DecidableRel (inversionGraph σ).Adj :=
  fun x y ↦ inferInstanceAs (Decidable ((x < y ∧ σ y < σ x) ∨ (y < x ∧ σ x < σ y)))

/-- The inversion graph of the identity permutation is empty (`⊥`). -/
@[simp, grind =] theorem inversionGraph_one {n : ℕ} :
    inversionGraph (1 : Equiv.Perm (Fin n)) = ⊥ := by
  ext x y
  simp only [inversionGraph_adj, Equiv.Perm.coe_one, id_eq, bot_adj]
  exact ⟨fun h ↦ by rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact lt_asymm h₁ h₂, False.elim⟩

/-- `inversionGraph σ` is empty iff `Finset.univ.inversions σ = ∅`. -/
theorem inversionGraph_eq_bot_iff {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    inversionGraph σ = ⊥ ↔ Finset.univ.inversions σ = ∅ := by
  rw [eq_bot_iff_forall_not_adj, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h p hp
    rw [Finset.mem_inversions] at hp
    exact h p.1 p.2 (Or.inl hp.2.2)
  · intro h x y hxy
    rcases hxy with hlt | hlt
    · exact h (x, y) (Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hlt⟩)
    · exact h (y, x) (Finset.mem_inversions.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hlt⟩)

/-- The edge count of `SimpleGraph.inversionGraph σ` equals `(Finset.univ.inversions σ).card`. -/
theorem card_edgeFinset_inversionGraph {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (inversionGraph σ).edgeFinset.card = (Finset.univ.inversions σ).card := by
  have htwo := two_mul_card_edgeFinset (inversionGraph σ)
  have hpart : (Finset.univ.filter fun p : Fin n × Fin n ↦ (inversionGraph σ).Adj p.1 p.2) =
      Finset.univ.inversions σ ∪ (Finset.univ.inversions σ).image Prod.swap := by
    ext ⟨x, y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, inversionGraph_adj,
      Finset.mem_union, Finset.mem_inversions, Finset.mem_image, Prod.exists, Prod.swap_prod_mk,
      Prod.mk.injEq]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr ⟨y, x, h, rfl, rfl⟩
    · rintro (h | ⟨a, b, h, rfl, rfl⟩)
      · exact Or.inl h
      · exact Or.inr h
  have hdisj : Disjoint (Finset.univ.inversions σ)
      ((Finset.univ.inversions σ).image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h₁ h₂
    rw [Finset.mem_inversions] at h₁
    rcases Finset.mem_image.mp h₂ with ⟨⟨a, b⟩, hab, heq⟩
    rw [Finset.mem_inversions] at hab
    simp only [Prod.swap_prod_mk, Prod.mk.injEq] at heq
    rcases heq with ⟨rfl, rfl⟩
    exact lt_asymm h₁.2.2.1 hab.2.2.1
  rw [hpart, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Prod.swap_injective] at htwo
  omega

/-- The order-disagreement graph $D_{\sigma, \gamma}$ of permutations $\sigma, \gamma \in
\mathfrak{S}_n$: vertices $x, y \in \mathrm{Fin}\,n$ are adjacent iff $\sigma^{-1}$ and
$\gamma^{-1}$ place $x$ and $y$ in opposite relative order. -/
def orderDisagreementGraph {n : ℕ} (σ γ : Equiv.Perm (Fin n)) : SimpleGraph (Fin n) where
  Adj x y :=
    (σ.symm x < σ.symm y ∧ γ.symm y < γ.symm x) ∨
      (σ.symm y < σ.symm x ∧ γ.symm x < γ.symm y)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> exact lt_irrefl _ h⟩

/-- Adjacency characterization for `SimpleGraph.orderDisagreementGraph`. -/
@[simp, grind =] lemma orderDisagreementGraph_adj {n : ℕ} (σ γ : Equiv.Perm (Fin n))
    (x y : Fin n) :
    (orderDisagreementGraph σ γ).Adj x y ↔
      (σ.symm x < σ.symm y ∧ γ.symm y < γ.symm x) ∨
        (σ.symm y < σ.symm x ∧ γ.symm x < γ.symm y) :=
  Iff.rfl

/-- The order-disagreement graph of a permutation with itself is empty. -/
@[simp, grind =] theorem orderDisagreementGraph_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    orderDisagreementGraph σ σ = ⊥ := by
  ext x y
  simp only [orderDisagreementGraph_adj, bot_adj]
  exact ⟨fun h ↦ by rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> exact lt_asymm h₁ h₂, False.elim⟩

/-- The order-disagreement graph is symmetric in `σ` and `γ`. -/
theorem orderDisagreementGraph_comm {n : ℕ} (σ γ : Equiv.Perm (Fin n)) :
    orderDisagreementGraph σ γ = orderDisagreementGraph γ σ := by
  ext x y
  simp only [orderDisagreementGraph_adj]
  tauto

/-- **Key symmetric-difference identity**: `orderDisagreementGraph σ γ` equals the symmetric
difference `inversionGraph σ.symm ∆ inversionGraph γ.symm` of the inverse-permutation inversion
graphs. -/
theorem orderDisagreementGraph_eq_symmDiff_inversionGraph {n : ℕ}
    (σ γ : Equiv.Perm (Fin n)) :
    orderDisagreementGraph σ γ = inversionGraph σ.symm ∆ inversionGraph γ.symm := by
  ext x y
  simp only [orderDisagreementGraph_adj, symmDiff_def, sup_adj, sdiff_adj, inversionGraph_adj]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have hσ_ne : σ.symm x ≠ σ.symm y := σ.symm.injective.ne hxy.ne
    have hγ_ne : γ.symm x ≠ γ.symm y := γ.symm.injective.ne hxy.ne
    have hxy' : ¬ y < x := lt_asymm hxy
    constructor
    · rintro (⟨hσ, hγ⟩ | ⟨hσ, hγ⟩)
      · exact Or.inr ⟨Or.inl ⟨hxy, hγ⟩, fun h ↦ by
          rcases h with ⟨_, hσ'⟩ | ⟨h, _⟩
          · exact lt_asymm hσ hσ'
          · exact hxy' h⟩
      · exact Or.inl ⟨Or.inl ⟨hxy, hσ⟩, fun h ↦ by
          rcases h with ⟨_, hγ'⟩ | ⟨h, _⟩
          · exact lt_asymm hγ hγ'
          · exact hxy' h⟩
    · rintro (⟨hσ, nhγ⟩ | ⟨hγ, nhσ⟩)
      · rcases hσ with ⟨_, hσlt⟩ | ⟨hyx, _⟩
        · exact Or.inr ⟨hσlt, lt_of_le_of_ne (le_of_not_gt fun h ↦ nhγ (Or.inl ⟨hxy, h⟩)) hγ_ne⟩
        · exact absurd hyx hxy'
      · rcases hγ with ⟨_, hγlt⟩ | ⟨hyx, _⟩
        · exact Or.inl ⟨lt_of_le_of_ne (le_of_not_gt fun h ↦ nhσ (Or.inl ⟨hxy, h⟩)) hσ_ne, hγlt⟩
        · exact absurd hyx hxy'
  · simp
  · have hσ_ne : σ.symm y ≠ σ.symm x := σ.symm.injective.ne hyx.ne
    have hγ_ne : γ.symm y ≠ γ.symm x := γ.symm.injective.ne hyx.ne
    have hyx' : ¬ x < y := lt_asymm hyx
    constructor
    · rintro (⟨hσ, hγ⟩ | ⟨hσ, hγ⟩)
      · exact Or.inl ⟨Or.inr ⟨hyx, hσ⟩, fun h ↦ by
          rcases h with ⟨h, _⟩ | ⟨_, hγ'⟩
          · exact hyx' h
          · exact lt_asymm hγ hγ'⟩
      · exact Or.inr ⟨Or.inr ⟨hyx, hγ⟩, fun h ↦ by
          rcases h with ⟨h, _⟩ | ⟨_, hσ'⟩
          · exact hyx' h
          · exact lt_asymm hσ hσ'⟩
    · rintro (⟨hσ, nhγ⟩ | ⟨hγ, nhσ⟩)
      · rcases hσ with ⟨hxy, _⟩ | ⟨_, hσlt⟩
        · exact absurd hxy hyx'
        · exact Or.inl ⟨hσlt, lt_of_le_of_ne (le_of_not_gt fun h ↦ nhγ (Or.inr ⟨hyx, h⟩)) hγ_ne⟩
      · rcases hγ with ⟨hxy, _⟩ | ⟨_, hγlt⟩
        · exact absurd hxy hyx'
        · exact Or.inr ⟨lt_of_le_of_ne (le_of_not_gt fun h ↦ nhσ (Or.inr ⟨hyx, h⟩)) hσ_ne, hγlt⟩

/-- Comparing `σ` against the identity permutation gives `inversionGraph σ.symm`. -/
@[simp, grind =] theorem orderDisagreementGraph_one_right {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    orderDisagreementGraph σ 1 = inversionGraph σ.symm := by
  have hone : (1 : Equiv.Perm (Fin n)).symm = 1 := rfl
  rw [orderDisagreementGraph_eq_symmDiff_inversionGraph, hone, inversionGraph_one, symmDiff_bot]

/-- Comparing the identity permutation against `σ` gives `inversionGraph σ.symm`. -/
@[simp, grind =] theorem orderDisagreementGraph_one_left {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    orderDisagreementGraph 1 σ = inversionGraph σ.symm := by
  rw [orderDisagreementGraph_comm, orderDisagreementGraph_one_right]

end SimpleGraph

namespace Equiv.Perm

open scoped symmDiff

/-- **Vertex cover characterization**: `σ.del A = γ.del A` iff `A` is a vertex cover of
`SimpleGraph.orderDisagreementGraph σ γ`. -/
theorem del_eq_iff_isVertexCover_orderDisagreementGraph {n : ℕ} {σ γ : Equiv.Perm (Fin n)}
    {A : Finset (Fin n)} :
    σ.del A = γ.del A ↔
      (SimpleGraph.orderDisagreementGraph σ γ).IsVertexCover (A : Set (Fin n)) := by
  rw [del_eq_iff_forall_lt]
  constructor
  · intro hord x y hadj
    by_contra! hnot
    rcases hnot with ⟨hx, hy⟩
    have hx' : x ∉ A := by simpa using hx
    have hy' : y ∉ A := by simpa using hy
    rcases (SimpleGraph.orderDisagreementGraph_adj σ γ x y).mp hadj with
        ⟨hσ, hγ⟩ | ⟨hσ, hγ⟩
    · exact lt_asymm hγ ((hord x y hx' hy').mp hσ)
    · exact lt_asymm hγ ((hord y x hy' hx').mp hσ)
  · intro hvc x y hx hy
    by_cases hxy : x = y
    · subst hxy; simp
    · have hσ_ne : σ.symm x ≠ σ.symm y := σ.symm.injective.ne hxy
      have hγ_ne : γ.symm x ≠ γ.symm y := γ.symm.injective.ne hxy
      have hnadj : ¬ (SimpleGraph.orderDisagreementGraph σ γ).Adj x y := fun hadj ↦
        (hvc hadj).elim (fun hxA ↦ hx (by simpa using hxA)) (fun hyA ↦ hy (by simpa using hyA))
      rw [SimpleGraph.orderDisagreementGraph_adj] at hnadj
      push Not at hnadj
      exact ⟨fun hlt ↦ lt_of_le_of_ne (hnadj.1 hlt) hγ_ne,
        fun hlt ↦ lt_of_le_of_ne (le_of_not_gt fun h ↦ (hnadj.2 h).not_gt hlt) hσ_ne⟩

/-- **Vertex cover / deletion distance equality**:
`(σ.delDist γ : ℕ∞) = (SimpleGraph.orderDisagreementGraph σ γ).vertexCoverNum`. -/
theorem delDist_eq_vertexCoverNum_orderDisagreementGraph {n : ℕ}
    (σ γ : Equiv.Perm (Fin n)) :
    (σ.delDist γ : ℕ∞) = (SimpleGraph.orderDisagreementGraph σ γ).vertexCoverNum := by
  apply le_antisymm
  · obtain ⟨s, hs_card, hs_vc⟩ :=
      SimpleGraph.vertexCoverNum_exists (SimpleGraph.orderDisagreementGraph σ γ)
    have hs_fin : s.Finite := Set.toFinite s
    let A : Finset (Fin n) := hs_fin.toFinset
    have hA_coe : (A : Set (Fin n)) = s := Set.Finite.coe_toFinset hs_fin
    have hvc : (SimpleGraph.orderDisagreementGraph σ γ).IsVertexCover (A : Set (Fin n)) :=
      hA_coe ▸ hs_vc
    have hdel : σ.del A = γ.del A :=
      del_eq_iff_isVertexCover_orderDisagreementGraph.mpr hvc
    have hle : σ.delDist γ ≤ A.card := delDist_le_iff.mpr ⟨A, le_rfl, hdel⟩
    calc
      (σ.delDist γ : ℕ∞) ≤ (A.card : ℕ∞) := Nat.cast_le.mpr hle
      _ = s.encard := by rw [← Set.encard_coe_eq_coe_finsetCard, hA_coe]
      _ = (SimpleGraph.orderDisagreementGraph σ γ).vertexCoverNum := hs_card
  · obtain ⟨A, hA_card, hA_del⟩ := List.exists_del_eq_card_eq_delDist
      ((List.finRange n).map σ) ((List.finRange n).map γ)
    have hvc : (SimpleGraph.orderDisagreementGraph σ γ).IsVertexCover (A : Set (Fin n)) :=
      del_eq_iff_isVertexCover_orderDisagreementGraph.mp hA_del
    calc
      (SimpleGraph.orderDisagreementGraph σ γ).vertexCoverNum ≤ (A : Set (Fin n)).encard :=
        hvc.vertexCoverNum_le
      _ = (A.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard A
      _ = (σ.delDist γ : ℕ∞) := by rw [delDist_def, hA_card]

/-- **Symmetric-difference vertex cover formula**: `σ.delDist γ` equals the vertex cover
number of `SimpleGraph.inversionGraph σ.symm ∆ SimpleGraph.inversionGraph γ.symm`. -/
theorem delDist_eq_vertexCoverNum_symmDiff_inversionGraph {n : ℕ}
    (σ γ : Equiv.Perm (Fin n)) :
    (σ.delDist γ : ℕ∞) =
      (SimpleGraph.inversionGraph σ.symm ∆ SimpleGraph.inversionGraph γ.symm).vertexCoverNum := by
  rw [delDist_eq_vertexCoverNum_orderDisagreementGraph,
    SimpleGraph.orderDisagreementGraph_eq_symmDiff_inversionGraph]

/-- Specializing to the identity permutation expresses `σ.delDist 1` as the vertex cover
number of `SimpleGraph.inversionGraph σ.symm`. -/
theorem delDist_one_eq_vertexCoverNum {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.delDist 1 : ℕ∞) = (SimpleGraph.inversionGraph σ.symm).vertexCoverNum := by
  rw [delDist_eq_vertexCoverNum_orderDisagreementGraph,
    SimpleGraph.orderDisagreementGraph_one_right]

end Equiv.Perm

end InversionAndOrderDisagreementGraphs

section Witnesses

open scoped symmDiff

namespace Equiv.Perm

/-- Positive and exact distance witness on `Fin 3`: the 3-cycle `c[0, 1, 2]` has deletion
distance `1` from the identity, and `(SimpleGraph.inversionGraph c[0, 1, 2].symm).vertexCoverNum`
equals `1`. -/
theorem delDist_cycle3_one :
    (c[0, 1, 2] : Equiv.Perm (Fin 3)).delDist 1 = 1 ∧
      (SimpleGraph.inversionGraph (c[0, 1, 2] : Equiv.Perm (Fin 3)).symm).vertexCoverNum = 1 := by
  let σ : Equiv.Perm (Fin 3) := c[0, 1, 2]
  have hge : 1 ≤ σ.delDist 1 := one_le_delDist_of_ne (by decide)
  have hdel : σ.del ({0} : Finset (Fin 3)) = (1 : Equiv.Perm (Fin 3)).del {0} := by decide
  have hdist : σ.delDist 1 = 1 := le_antisymm (delDist_le_iff.mpr ⟨{0}, le_rfl, hdel⟩) hge
  have hvc : (SimpleGraph.inversionGraph σ.symm).vertexCoverNum = 1 := by
    rw [← delDist_one_eq_vertexCoverNum, hdist, Nat.cast_one]
  exact ⟨hdist, hvc⟩

/-- Cylinder cardinality witness on `Fin 3`: exactly `3` permutations agree with `1` after
deleting `{0}`, matching `Nat.descFactorial 3 1 = 3`. -/
theorem card_filter_del_cycle3_singleton :
    (Finset.univ.filter fun γ : Equiv.Perm (Fin 3) ↦
      γ.del {0} = (1 : Equiv.Perm (Fin 3)).del {0}).card = 3 := by
  rw [card_filter_del_eq]
  simp

/-- Reversal diameter witness on `Fin 3`: `(Fin.revPerm : Equiv.Perm (Fin 3)).delDist 1 = 2`,
attaining `3 - 1`. -/
theorem delDist_revPerm_one_fin3 :
    (Fin.revPerm : Equiv.Perm (Fin 3)).delDist 1 = 2 := by
  simpa using delDist_mul_revPerm (1 : Equiv.Perm (Fin 3)) (by omega : 1 ≤ 3)

end Equiv.Perm

namespace SimpleGraph

/-- Graph-adjacency and inverse-direction witness on `Fin 3`: for `σ = c[0, 1, 2]`,
`orderDisagreementGraph σ 1` has edges `(0, 2)` and `(0, 1)`, whereas
`inversionGraph σ ∆ inversionGraph 1` lacks edge `(0, 1)`. -/
theorem orderDisagreementGraph_cycle3_one_adj :
    (orderDisagreementGraph (c[0, 1, 2] : Equiv.Perm (Fin 3)) 1).Adj 0 2 ∧
      (orderDisagreementGraph (c[0, 1, 2] : Equiv.Perm (Fin 3)) 1).Adj 0 1 ∧
      ¬ (inversionGraph (c[0, 1, 2] : Equiv.Perm (Fin 3)) ∆ inversionGraph 1).Adj 0 1 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [orderDisagreementGraph_one_right, inversionGraph_adj]; decide
  · rw [orderDisagreementGraph_one_right, inversionGraph_adj]; decide
  · simp only [inversionGraph_one, symmDiff_bot, inversionGraph_adj]; decide

end SimpleGraph

namespace List

/-- Separation witness 1 over `Fin 2`: `delDist [0] [1] = 2` whereas `editDist [0] [1] = 1`
because single-character substitution costs `1` while symbol deletion removes both `0` and `1`. -/
theorem delDist_ne_editDist_singleton_fin2 :
    delDist ([0] : List (Fin 2)) [1] = 2 ∧ editDist ([0] : List (Fin 2)) [1] = 1 := by
  have hlcs : lcsLength ([0] : List (Fin 2)) [1] = 0 := by
    simp only [lcsLength_cons_cons, lcsLength_nil_left, lcsLength_nil_right]
    decide
  have hdel : delDist ([0] : List (Fin 2)) [1] = 2 := by
    have hsum := delDist_add_lcsLength_eq_of_nodup (by decide : ([0] : List (Fin 2)).Nodup)
      (by decide : ([1] : List (Fin 2)).Nodup)
    rw [hlcs] at hsum
    have hcard : (([0] : List (Fin 2)).toFinset ∪ ([1] : List (Fin 2)).toFinset).card = 2 := by
      decide
    omega
  have hed : editDist ([0] : List (Fin 2)) [1] = 1 := by
    simp only [editDist_cons_cons, editDist_nil_left, editDist_nil_right,
      List.length_nil, List.length_singleton]
    decide
  exact ⟨hdel, hed⟩

/-- Separation witness 2 over `Fin 2`: `delDist [0, 1] [1, 0] = 1` whereas
`editDist [0, 1] [1, 0] = 2`, establishing strict non-equivalence of `delDist` and `editDist`
in both directions. -/
theorem delDist_ne_editDist_pair_fin2 :
    delDist ([0, 1] : List (Fin 2)) [1, 0] = 1 ∧ editDist ([0, 1] : List (Fin 2)) [1, 0] = 2 := by
  have hge : 1 ≤ delDist ([0, 1] : List (Fin 2)) [1, 0] := one_le_delDist_of_ne (by decide)
  have hdelA : ([0, 1] : List (Fin 2)).del ({0} : Finset (Fin 2)) = [1, 0].del {0} := by decide
  have hdel : delDist ([0, 1] : List (Fin 2)) [1, 0] = 1 :=
    le_antisymm (delDist_le_iff.mpr ⟨{0}, le_rfl, hdelA⟩) hge
  have hed : editDist ([0, 1] : List (Fin 2)) [1, 0] = 2 := by
    simp only [editDist_cons_cons, editDist_nil_left, editDist_nil_right,
      List.length_nil, List.length_cons]
    decide
  exact ⟨hdel, hed⟩

end List

end Witnesses
