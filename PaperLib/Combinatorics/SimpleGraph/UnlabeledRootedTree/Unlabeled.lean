module

public import PaperLib.Combinatorics.LabeledTree.RootedCanonLabel
public import Mathlib.Data.Fintype.Quotient

import PaperLib.Combinatorics.LabeledTree.RootedForest

/-!
# Unlabeled Unordered Rooted Trees, Edmonds Canonical Bijection, and Enumeration Bounds

This module develops unlabeled unordered rooted finite trees via Edmonds' canonical nested
sorted-list trees (`SimpleGraph.CanonTree`), their constructive graph realization, Edmonds'
bijection with isomorphism classes of finite rooted trees on `Fin n`, exact small values of
OEIS A000081 (`n ≤ 4`), and an exponential lower bound:

1. **Decidable canonicality and subtree size**:
   `PaperLib.SimpleGraph.CanonTree.isCanonBool`, `PaperLib.SimpleGraph.isCanonBool_eq_true_iff`,
   computable
   `DecidablePred SimpleGraph.CanonTree.IsCanon`, `PaperLib.SimpleGraph.size_canonLabel_eq_ncard`,
   and
   `PaperLib.SimpleGraph.size_canonLabel_root`.
2. **Constructive realization (`CanonTree → SimpleGraph`)**:
   the prefix-address list `PaperLib.SimpleGraph.CanonTree.addrList`, the tree
   `PaperLib.SimpleGraph.CanonTree.addrGraph` with `PaperLib.SimpleGraph.isTree_addrGraph` and
   `PaperLib.SimpleGraph.canonLabel_addrGraph_eq_self`, and the transported `Fin t.size` tree
   `PaperLib.SimpleGraph.CanonTree.toTreeGraph` with `PaperLib.SimpleGraph.isTree_toTreeGraph` and
   `PaperLib.SimpleGraph.canonLabel_toTreeGraph_zero`.
3. **Unlabeled rooted trees and Edmonds' canonical bijection**:
   `PaperLib.SimpleGraph.UnlabeledRootedTree`, `Fintype (SimpleGraph.UnlabeledRootedTree n)` via
   balanced-parenthesis encoding, `PaperLib.SimpleGraph.unlabeledRootedTreeCount`,
   `PaperLib.SimpleGraph.rootedTreeIsoFinSetoid`, and the canonical equivalence
   `PaperLib.SimpleGraph.unlabeledRootedTreeEquivQuotient`.
4. **Small exact values (OEIS A000081) and exponential lower bound**:
   `PaperLib.SimpleGraph.unlabeledRootedTreeCount_zero` through
   `PaperLib.SimpleGraph.unlabeledRootedTreeCount_four`,
   `PaperLib.SimpleGraph.one_le_unlabeledRootedTreeCount` via `PaperLib.SimpleGraph.pathCanonTree`,
   and
   `PaperLib.SimpleGraph.two_pow_le_unlabeledRootedTreeCount_three_mul_add_two`.

## Main declarations

- `PaperLib.SimpleGraph.CanonTree.isCanonBool`, `PaperLib.SimpleGraph.isCanonBool_eq_true_iff`,
  `PaperLib.SimpleGraph.size_canonLabel_eq_ncard`, `PaperLib.SimpleGraph.size_canonLabel_root`
- `PaperLib.SimpleGraph.CanonTree.addrList`, `PaperLib.SimpleGraph.nil_mem_addrList`,
  `PaperLib.SimpleGraph.nodup_addrList`, `PaperLib.SimpleGraph.length_addrList`,
  `PaperLib.SimpleGraph.CanonTree.addrGraph`, `PaperLib.SimpleGraph.isTree_addrGraph`,
  `PaperLib.SimpleGraph.canonLabel_addrGraph_eq_self`, `PaperLib.SimpleGraph.CanonTree.toTreeGraph`,
  `PaperLib.SimpleGraph.isTree_toTreeGraph`, `PaperLib.SimpleGraph.canonLabel_toTreeGraph_zero`
- `PaperLib.SimpleGraph.UnlabeledRootedTree`, `PaperLib.SimpleGraph.finite_unlabeledRootedTree`,
  `PaperLib.SimpleGraph.unlabeledRootedTreeCount`,
  `PaperLib.SimpleGraph.unlabeledRootedTreeCount_def`,
  `PaperLib.SimpleGraph.rootedTreeIsoFinSetoid`,
  `PaperLib.SimpleGraph.unlabeledRootedTreeEquivQuotient`
- `PaperLib.SimpleGraph.unlabeledRootedTreeCount_zero`,
  `PaperLib.SimpleGraph.unlabeledRootedTreeCount_one`,
  `PaperLib.SimpleGraph.unlabeledRootedTreeCount_two`,
  `PaperLib.SimpleGraph.unlabeledRootedTreeCount_three`,
  `PaperLib.SimpleGraph.unlabeledRootedTreeCount_four`, `PaperLib.SimpleGraph.pathCanonTree`,
  `PaperLib.SimpleGraph.one_le_unlabeledRootedTreeCount`,
  `PaperLib.SimpleGraph.two_pow_le_unlabeledRootedTreeCount_three_mul_add_two`
## References

* G. Pólya, *Kombinatorische Anzahlbestimmungen für Gruppen, Graphen und chemische Verbindungen*,
  Acta Math. 68 (1937), 145–254, `doi:10.1007/bf02546665`.
* R. Otter, *The number of trees*, Ann. of Math. (2) 49 (1948), 583–599,
  `doi:10.2307/1969046`.
* F. Harary and E. M. Palmer, *Graphical Enumeration*, Academic Press, 1973,
  `doi:10.1016/c2013-0-10826-4`.
* F. Bergeron, G. Labelle, and P. Leroux, *Combinatorial Species and Tree-like Structures*,
  Cambridge University Press, 1997, `doi:10.1017/cbo9781107325913`.
* Amirmohammad Farzaneh, Mihai-Alin Badiu, Justin P. Coon, *TreeExplorer: a coding algorithm for
  rooted trees with application to wireless and ad hoc routing*, arXiv:2207.05626 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Decidable Canonicality and Canonical Label Size -/

section DecidableAndSize

/-- Decidable boolean predicate testing `CanonTree.IsCanon`. -/
@[expose] def CanonTree.isCanonBool : CanonTree → Bool
  | .node cs => pairwiseLeBool cs && listCanonBool cs
where
  /-- Boolean test for `cs.Pairwise (· ≤ ·)`. -/
  pairwiseLeBool : List CanonTree → Bool
    | [] => true
    | c :: cs => cs.all (fun x ↦ decide (c ≤ x)) && pairwiseLeBool cs
  /-- Recursive boolean test for `CanonTree.IsCanon` across a list of children. -/
  listCanonBool : List CanonTree → Bool
    | [] => true
    | c :: cs => (CanonTree.isCanonBool c) && listCanonBool cs

private lemma pairwiseLeBool_eq_true_iff (cs : List CanonTree) :
    CanonTree.isCanonBool.pairwiseLeBool cs = true ↔ cs.Pairwise (· ≤ ·) := by
  induction cs with
  | nil => simp [CanonTree.isCanonBool.pairwiseLeBool]
  | cons c cs ih =>
    simp [CanonTree.isCanonBool.pairwiseLeBool, List.pairwise_cons, ih]

private lemma listCanonBool_eq_true_iff (cs : List CanonTree) :
    CanonTree.isCanonBool.listCanonBool cs = true ↔ ∀ c ∈ cs, (CanonTree.isCanonBool c) = true := by
  induction cs with
  | nil => simp [CanonTree.isCanonBool.listCanonBool]
  | cons c cs ih => simp [CanonTree.isCanonBool.listCanonBool, ih]

/-- Equivalence between `CanonTree.isCanonBool` and `CanonTree.IsCanon`. -/
theorem isCanonBool_eq_true_iff (t : CanonTree) : (CanonTree.isCanonBool t) = true ↔ t.IsCanon := by
  suffices h : ∀ n (u : CanonTree), u.size ≤ n → ((CanonTree.isCanonBool u) = true ↔ u.IsCanon) from
    h t.size t le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    cases u with | node cs =>
    rw [CanonTree.isCanonBool, Bool.and_eq_true, pairwiseLeBool_eq_true_iff,
      listCanonBool_eq_true_iff, CanonTree.isCanon_node]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h c hc
      have hlt : c.size < n := by
        have hmem : c.size ≤ (cs.map CanonTree.size).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hc)
        simp only [CanonTree.size_node] at hu
        omega
      exact (ih c.size hlt c le_rfl).mp (h c hc)
    · intro h c hc
      have hlt : c.size < n := by
        have hmem : c.size ≤ (cs.map CanonTree.size).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hc)
        simp only [CanonTree.size_node] at hu
        omega
      exact (ih c.size hlt c le_rfl).mpr (h c hc)

/-- Computable `DecidablePred` instance for `CanonTree.IsCanon` via `CanonTree.isCanonBool`. -/
instance instDecidablePredCanonTreeIsCanon : DecidablePred CanonTree.IsCanon :=
  fun t ↦ decidable_of_iff ((CanonTree.isCanonBool t) = true) (isCanonBool_eq_true_iff t)

private lemma subtreeVerts_ncard_lt_of_isChild {V : Type*} [Finite V] {T : SimpleGraph V}
    (hT : T.IsTree) {r v c : V} (hvc : hT.IsChild r v c) :
    (subtreeVerts T hT r c).ncard < (subtreeVerts T hT r v).ncard := by
  refine Set.ncard_lt_ncard ⟨fun _ hw ↦ hT.isAncestor_trans hvc.isAncestor hw, fun hsub ↦ ?_⟩
    (Set.toFinite _)
  exact hT.notMem_sector_of_isChild hvc (hsub (self_mem_subtreeVerts hT r v))

/-- The size of the canonical label of vertex `v` in `(T, r)` equals the cardinality of the
rooted subtree below `v`. -/
theorem size_canonLabel_eq_ncard {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r v : V) : (canonLabel T hT r v).size = (subtreeVerts T hT r v).ncard := by
  classical
  let _ := Fintype.ofFinite V
  suffices h : ∀ n (v : V), (subtreeVerts T hT r v).ncard ≤ n →
      (canonLabel T hT r v).size = (subtreeVerts T hT r v).ncard from h _ v le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hle
    rw [canonLabel_eq_node_sort T hT r v, CanonTree.size_node]
    have hsort :
        ((Multiset.sort ((hT.children r v).toFinset.val.map (canonLabel T hT r)) (· ≤ ·)).map
          CanonTree.size).sum =
        ∑ c : hT.children r v, (canonLabel T hT r c.val).size := by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Multiset.sort_eq, Multiset.map_map]
      change ∑ c ∈ (hT.children r v).toFinset, (canonLabel T hT r c).size = _
      rw [← Finset.sum_coe_sort ((hT.children r v).toFinset)]
      exact Fintype.sum_equiv (Equiv.subtypeEquivRight (fun _ ↦ Set.mem_toFinset)) _ _
        (fun _ ↦ rfl)
    have hsum : ∑ c : hT.children r v, (canonLabel T hT r c.val).size =
        ∑ c : hT.children r v, (subtreeVerts T hT r c.val).ncard := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      have hchild : hT.IsChild r v c.val := (hT.mem_children_iff).mp c.property
      exact ih _ (lt_of_lt_of_le (subtreeVerts_ncard_lt_of_isChild hT hchild) hle) c.val le_rfl
    have heqv : {w : V // w ∈ subtreeVerts T hT r v ∧ w ≠ v} ≃
        (Σ c : hT.children r v, subtreeVerts T hT r c.val) :=
      (hT.sigmaChildrenSectorEquiv r v).symm
    have hcard_sub : Fintype.card {w : V // w ∈ subtreeVerts T hT r v ∧ w ≠ v} =
        ∑ c : hT.children r v, (subtreeVerts T hT r c.val).ncard := by
      rw [Fintype.card_congr heqv, Fintype.card_sigma]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
    let eSplit : subtreeVerts T hT r v ≃
        Option {w : V // w ∈ subtreeVerts T hT r v ∧ w ≠ v} :=
      { toFun := fun w ↦ if hw : w.val = v then none else some ⟨w.val, w.property, hw⟩
        invFun := fun
          | none => ⟨v, self_mem_subtreeVerts hT r v⟩
          | some w => ⟨w.val, w.property.1⟩
        left_inv := fun ⟨w, hw⟩ ↦ by
          by_cases hwv : w = v
          · subst hwv; simp
          · simp [hwv]
        right_inv := fun
          | none => by simp
          | some ⟨w, hw, hwv⟩ => by simp [hwv] }
    have hncard_v : (subtreeVerts T hT r v).ncard =
        1 + Fintype.card {w : V // w ∈ subtreeVerts T hT r v ∧ w ≠ v} := by
      rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_congr eSplit,
        Fintype.card_option]
      omega
    rw [hsort, hsum, ← hcard_sub, hncard_v]

/-- At the root `r`, `(canonLabel T hT r r).size = Nat.card V`. -/
theorem size_canonLabel_root {V : Type*} [Finite V] (T : SimpleGraph V) (hT : T.IsTree)
    (r : V) : (canonLabel T hT r r).size = Nat.card V := by
  rw [size_canonLabel_eq_ncard, subtreeVerts_root, Set.ncard_univ]

end DecidableAndSize

/-! ### 2. Constructive Graph Realization of `CanonTree` -/

section Realization

/-- Preorder list of root-to-node child-index paths in a `CanonTree`. -/
@[expose] def CanonTree.addrList : CanonTree → List (List ℕ)
  | .node cs => [] :: listAddrList cs 0
where
  /-- Child-indexed preorder address lists across a list of child subtrees. -/
  listAddrList : List CanonTree → ℕ → List (List ℕ)
    | [], _ => []
    | c :: cs, i => (CanonTree.addrList c).map (i :: ·) ++ listAddrList cs (i + 1)

private lemma listAddrList_eq_flatMap (cs : List CanonTree) (k : ℕ) :
    CanonTree.addrList.listAddrList cs k =
      ((cs.zipIdx k).flatMap fun (c, i) ↦ (CanonTree.addrList c).map (i :: ·)) := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    simp [CanonTree.addrList.listAddrList, List.zipIdx_cons, ih (k + 1)]

/-- Expansion of `CanonTree.addrList` on `CanonTree.node cs` in terms of `List.zipIdx`. -/
theorem addrList_node (cs : List CanonTree) :
    CanonTree.addrList (.node cs) =
      [] :: (cs.zipIdx.flatMap fun (c, i) ↦ (CanonTree.addrList c).map (i :: ·)) := by
  rw [CanonTree.addrList, listAddrList_eq_flatMap]

/-- The empty path `[]` (the root address) belongs to `t.addrList`. -/
theorem nil_mem_addrList (t : CanonTree) : [] ∈ (CanonTree.addrList t) := by
  cases t
  exact List.mem_cons_self

private lemma mem_listAddrList_iff {cs : List CanonTree} {k : ℕ} {p : List ℕ} :
    p ∈ CanonTree.addrList.listAddrList cs k ↔
      ∃ (j : Fin cs.length) (q : List ℕ),
        q ∈ CanonTree.addrList cs[j.val] ∧ p = (k + j.val) :: q := by
  induction cs generalizing k with
  | nil => simp [CanonTree.addrList.listAddrList]
  | cons c cs ih =>
    rw [CanonTree.addrList.listAddrList, List.mem_append, List.mem_map, ih (k := k + 1)]
    constructor
    · rintro (⟨q, hq, rfl⟩ | ⟨j, q, hq, rfl⟩)
      · exact ⟨⟨0, Nat.zero_lt_succ _⟩, q, hq, rfl⟩
      · exact ⟨j.succ, q, hq, by simp only [Fin.val_succ, List.cons.injEq, and_true]; omega⟩
    · rintro ⟨j, q, hq, rfl⟩
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
      · left; exact ⟨q, hq, rfl⟩
      · right; exact ⟨j', q, hq, by simp only [Fin.val_succ, List.cons.injEq, and_true]; omega⟩

private lemma mem_addrList_cons_iff {cs : List CanonTree} {i : ℕ} {q : List ℕ} :
    (i :: q) ∈ CanonTree.addrList (.node cs) ↔
      ∃ h : i < cs.length, q ∈ CanonTree.addrList cs[i] := by
  rw [CanonTree.addrList, List.mem_cons, mem_listAddrList_iff]
  constructor
  · rintro (h | ⟨j, q', hq', heq⟩)
    · exact absurd h (by simp)
    · obtain ⟨hi, rfl⟩ := List.cons.inj heq
      simp only [Nat.zero_add] at hi
      subst hi
      exact ⟨j.isLt, hq'⟩
  · rintro ⟨hi, hq⟩
    right
    exact ⟨⟨i, hi⟩, q, hq, by simp⟩

private lemma mem_addrList_singleton_iff {cs : List CanonTree} {i : ℕ} :
    [i] ∈ CanonTree.addrList (.node cs) ↔ i < cs.length := by
  rw [mem_addrList_cons_iff]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, nil_mem_addrList cs[i]⟩⟩

private lemma nodup_listAddrList (cs : List CanonTree) (k : ℕ)
    (hn : ∀ c ∈ cs, (CanonTree.addrList c).Nodup) :
    (CanonTree.addrList.listAddrList cs k).Nodup := by
  induction cs generalizing k with
  | nil => simp [CanonTree.addrList.listAddrList]
  | cons c cs ih =>
    rw [CanonTree.addrList.listAddrList, List.nodup_append]
    refine ⟨(hn c (by simp)).map List.cons_injective,
      ih (k + 1) fun x hx ↦ hn x (by simp [hx]), fun x hx y hy hxy ↦ ?_⟩
    subst hxy
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, q', _, heq⟩ := mem_listAddrList_iff.mp hy
    have h1 := (List.cons.inj heq).1
    omega

/-- Every `t.addrList` is duplicate-free. -/
theorem nodup_addrList (t : CanonTree) : (CanonTree.addrList t).Nodup := by
  suffices h : ∀ n (u : CanonTree), u.size ≤ n → (CanonTree.addrList u).Nodup from h t.size t le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    cases u with | node cs =>
    rw [CanonTree.addrList, List.nodup_cons]
    refine ⟨?_, nodup_listAddrList cs 0 fun c hc ↦ ?_⟩
    · intro hmem
      obtain ⟨_, _, _, h⟩ := mem_listAddrList_iff.mp hmem
      exact absurd h (by simp)
    · have hlt : c.size < n := by
        have hle : c.size ≤ (cs.map CanonTree.size).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hc)
        simp only [CanonTree.size_node] at hu
        omega
      exact ih _ hlt c le_rfl

private lemma length_listAddrList (cs : List CanonTree) (k : ℕ) :
    (CanonTree.addrList.listAddrList cs k).length =
      (cs.map (fun c ↦ (CanonTree.addrList c).length)).sum := by
  induction cs generalizing k with
  | nil => simp [CanonTree.addrList.listAddrList]
  | cons c cs ih => simp [CanonTree.addrList.listAddrList, ih (k + 1)]

/-- The length of `t.addrList` equals `t.size`. -/
theorem length_addrList (t : CanonTree) : (CanonTree.addrList t).length = t.size := by
  suffices h : ∀ n (u : CanonTree), u.size ≤ n → (CanonTree.addrList u).length = u.size from
    h t.size t le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    cases u with | node cs =>
    rw [CanonTree.addrList, List.length_cons, length_listAddrList, CanonTree.size_node]
    have hmap : cs.map (fun c ↦ (CanonTree.addrList c).length) = cs.map CanonTree.size := by
      refine List.map_congr_left fun c hc ↦ ?_
      have hlt : c.size < n := by
        have hle : c.size ≤ (cs.map CanonTree.size).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem hc)
        simp only [CanonTree.size_node] at hu
        omega
      exact ih _ hlt c le_rfl
    rw [hmap]
    omega

/-- Constructive tree realization of a `CanonTree` on the subtype `{p : List ℕ // p ∈ t.addrList}`,
connecting each non-root address `p` to its parent `p.dropLast`. -/
@[expose] def CanonTree.addrGraph (t : CanonTree) :
    SimpleGraph {p : List ℕ // p ∈ CanonTree.addrList t} where
  Adj p q := (p.val ≠ [] ∧ q.val = p.val.dropLast) ∨ (q.val ≠ [] ∧ p.val = q.val.dropLast)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun p hp ↦ by
    rcases hp with ⟨hne, h⟩ | ⟨hne, h⟩ <;>
    · have hpos : 0 < p.val.length := List.length_pos_of_ne_nil hne
      have hlen := congrArg List.length h
      simp only [List.length_dropLast] at hlen
      omega⟩

@[simp, grind =]
theorem addrGraph_adj_iff (t : CanonTree) (p q : {p : List ℕ // p ∈ (CanonTree.addrList t)}) :
    (CanonTree.addrGraph t).Adj p q ↔
      (p.val ≠ [] ∧ q.val = p.val.dropLast) ∨ (q.val ≠ [] ∧ p.val = q.val.dropLast) :=
  Iff.rfl

private lemma dropLast_mem_addrList (t : CanonTree) :
    ∀ {p : List ℕ}, p ∈ (CanonTree.addrList t) → p.dropLast ∈ (CanonTree.addrList t) := by
  suffices h : ∀ n (u : CanonTree), u.size ≤ n →
      ∀ p : List ℕ, p ∈ (CanonTree.addrList u) → p.dropLast ∈ (CanonTree.addrList u) from
    fun {p} hp ↦ h t.size t le_rfl p hp
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu p hp
    cases u with | node cs =>
    cases p with
    | nil => exact nil_mem_addrList (CanonTree.node cs)
    | cons i q =>
      obtain ⟨hi, hq⟩ := mem_addrList_cons_iff.mp hp
      cases q with
      | nil => exact nil_mem_addrList (CanonTree.node cs)
      | cons j q' =>
        rw [List.dropLast_cons_of_ne_nil (by simp)]
        refine mem_addrList_cons_iff.mpr ⟨hi, ?_⟩
        have hlt : cs[i].size < n := by
          have hle : cs[i].size ≤ (cs.map CanonTree.size).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem hi))
          simp only [CanonTree.size_node] at hu
          omega
        exact ih _ hlt cs[i] le_rfl (j :: q') hq

/-- Every `t.addrGraph` is a tree. -/
theorem isTree_addrGraph (t : CanonTree) : ((CanonTree.addrGraph t)).IsTree := by
  let par : {p : List ℕ // p ∈ CanonTree.addrList t} → {p : List ℕ // p ∈ CanonTree.addrList t} :=
    fun p ↦ ⟨p.val.dropLast, dropLast_mem_addrList t p.property⟩
  let r : {p : List ℕ // p ∈ (CanonTree.addrList t)} := ⟨[], nil_mem_addrList t⟩
  have hpar0 : par r = r := rfl
  have hpar_reach : ∀ v : {p : List ℕ // p ∈ (CanonTree.addrList t)}, ∃ k, par^[k] v = r := by
    intro v
    refine ⟨v.val.length, Subtype.ext ?_⟩
    suffices hlen : ∀ (k : ℕ) (w : {p : List ℕ // p ∈ (CanonTree.addrList t)}),
        w.val.length ≤ k → (par^[k] w).val = [] from hlen v.val.length v le_rfl
    intro k
    induction k with
    | zero =>
      intro w hw
      exact List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    | succ k ih =>
      intro w hw
      rw [Function.iterate_succ_apply]
      refine ih (par w) ?_
      simp only [par, List.length_dropLast]
      omega
  have hgraph : (CanonTree.addrGraph t) = graphOfParentMap par := by
    ext p q
    rw [addrGraph_adj_iff, graphOfParentMap_adj]
    constructor
    · rintro (⟨hp, hq⟩ | ⟨hq, hp⟩)
      · refine ⟨fun heq ↦ ?_, Or.inl (Subtype.ext hq.symm)⟩
        have hl := congrArg (fun x : {p : List ℕ // p ∈ (CanonTree.addrList t)} ↦ x.val.length) heq
        have hlen := congrArg List.length hq
        simp only [List.length_dropLast] at hlen
        have hppos : 0 < p.val.length := List.length_pos_of_ne_nil hp
        omega
      · refine ⟨fun heq ↦ ?_, Or.inr (Subtype.ext hp.symm)⟩
        have hl := congrArg (fun x : {p : List ℕ // p ∈ (CanonTree.addrList t)} ↦ x.val.length) heq
        have hlen := congrArg List.length hp
        simp only [List.length_dropLast] at hlen
        have hqpos : 0 < q.val.length := List.length_pos_of_ne_nil hq
        omega
    · rintro ⟨hne, hpq | hqp⟩
      · have hp : p.val ≠ [] := by
          intro hnil
          apply hne
          apply Subtype.ext
          have heq := congrArg Subtype.val hpq
          simp only [par, hnil, List.dropLast_nil] at heq
          exact hnil.trans heq
        exact Or.inl ⟨hp, (congrArg Subtype.val hpq).symm⟩
      · have hq : q.val ≠ [] := by
          intro hnil
          apply hne
          apply Subtype.ext
          have heq := congrArg Subtype.val hqp
          simp only [par, hnil, List.dropLast_nil] at heq
          exact heq.symm.trans hnil.symm
        exact Or.inr ⟨hq, (congrArg Subtype.val hqp).symm⟩
  rw [hgraph]
  exact isTree_graphOfParentMap hpar0 hpar_reach

private def addrWalk (t : CanonTree) :
    ∀ (n : ℕ) (p : List ℕ) (hp : p ∈ (CanonTree.addrList t)), p.length ≤ n →
      (CanonTree.addrGraph t).Walk ⟨[], nil_mem_addrList t⟩ ⟨p, hp⟩
  | 0, [], _, _ => Walk.nil
  | 0, _ :: _, _, hle => by simp at hle
  | _n + 1, [], _, _ => Walk.nil
  | n + 1, a :: as, hp, hle =>
    have hdl : (a :: as).dropLast ∈ (CanonTree.addrList t) := dropLast_mem_addrList t hp
    have hlen : (a :: as).dropLast.length ≤ n := by simp at hle ⊢; omega
    have hadj : (CanonTree.addrGraph t).Adj ⟨(a :: as).dropLast, hdl⟩ ⟨a :: as, hp⟩ :=
      (addrGraph_adj_iff t _ _).mpr (Or.inr ⟨by simp, rfl⟩)
    (addrWalk t n (a :: as).dropLast hdl hlen).concat hadj

private lemma support_map_length_addrWalk (t : CanonTree) :
    ∀ (n : ℕ) (p : List ℕ) (hp : p ∈ (CanonTree.addrList t)) (hle : p.length ≤ n),
      (addrWalk t n p hp hle).support.map (fun x ↦ x.val.length) = List.range (p.length + 1) := by
  intro n
  induction n with
  | zero =>
    intro p hp hle
    cases p with
    | nil => simp [addrWalk, List.range_succ]
    | cons _ _ => simp at hle
  | succ n ih =>
    intro p hp hle
    cases p with
    | nil => simp [addrWalk, List.range_succ]
    | cons a as =>
      simp only [addrWalk, Walk.support_concat, List.map_append, List.map_singleton]
      rw [ih (a :: as).dropLast _ (by simp at hle ⊢; omega)]
      have hlen : (a :: as).dropLast.length = as.length := by simp
      rw [hlen, List.length_cons, ← List.range_succ]

private lemma addrWalk_isPath (t : CanonTree) :
    ∀ (n : ℕ) (p : List ℕ) (hp : p ∈ (CanonTree.addrList t)) (hle : p.length ≤ n),
      (addrWalk t n p hp hle).IsPath := by
  intro n
  induction n with
  | zero =>
    intro p hp hle
    cases p with
    | nil => exact Walk.IsPath.nil
    | cons _ _ => simp at hle
  | succ n ih =>
    intro p hp hle
    cases p with
    | nil => exact Walk.IsPath.nil
    | cons a as =>
      rw [addrWalk]
      exact (ih (a :: as).dropLast _ (by simp at hle ⊢; omega)).concat (fun hmem ↦ by
        have hmap := support_map_length_addrWalk t n (a :: as).dropLast
          (dropLast_mem_addrList t hp) (by simp at hle ⊢; omega)
        have hlen_in : (a :: as).length ∈ List.range ((a :: as).dropLast.length + 1) := by
          rw [← hmap]
          exact List.mem_map_of_mem hmem
        rw [List.mem_range, List.length_dropLast, List.length_cons] at hlen_in
        omega) _

private lemma isPrefix_append_singleton_iff {α : Type*} (q l : List α) (z : α) :
    q <+: l ++ [z] ↔ q <+: l ∨ q = l ++ [z] := by
  constructor
  · rintro ⟨t, ht⟩
    rcases eq_or_ne t [] with rfl | htne
    · right; simpa using ht
    · left
      have hdl := congrArg List.dropLast ht
      rw [List.dropLast_append_of_ne_nil htne, List.dropLast_concat] at hdl
      exact ⟨t.dropLast, hdl⟩
  · rintro (h | rfl)
    · exact h.trans (List.prefix_append l [z])
    · exact List.prefix_rfl

private lemma mem_support_addrWalk_iff (t : CanonTree) :
    ∀ (n : ℕ) (p : List ℕ) (hp : p ∈ (CanonTree.addrList t)) (hle : p.length ≤ n)
      (x : {p : List ℕ // p ∈ (CanonTree.addrList t)}),
      x ∈ (addrWalk t n p hp hle).support ↔ x.val <+: p := by
  intro n
  induction n with
  | zero =>
    intro p hp hle x
    cases p with
    | nil => simp [addrWalk, Subtype.ext_iff, List.prefix_nil]
    | cons _ _ => simp at hle
  | succ n ih =>
    intro p hp hle x
    cases p with
    | nil => simp [addrWalk, Subtype.ext_iff, List.prefix_nil]
    | cons a as =>
      simp only [addrWalk, Walk.support_concat, List.mem_append, List.mem_singleton]
      rw [ih (a :: as).dropLast _ (by simp at hle ⊢; omega) x, Subtype.ext_iff]
      have hdecomp : (a :: as) = (a :: as).dropLast ++ [(a :: as).getLast (by simp)] :=
        (List.dropLast_append_getLast (by simp)).symm
      conv_rhs => rw [hdecomp, isPrefix_append_singleton_iff]
      rw [← hdecomp]

private lemma mem_subtreeVerts_addrGraph_iff (t : CanonTree) (i : ℕ)
    (hi : [i] ∈ (CanonTree.addrList t)) (x : {p : List ℕ // p ∈ (CanonTree.addrList t)}) :
    x ∈ subtreeVerts (CanonTree.addrGraph t) (isTree_addrGraph t)
      ⟨[], nil_mem_addrList t⟩ ⟨[i], hi⟩ ↔
      [i] <+: x.val := by
  rw [mem_subtreeVerts_iff,
    ← (isTree_addrGraph t).uniquePath_eq_of_isPath
      (addrWalk_isPath t x.val.length x.val x.property le_rfl),
    mem_support_addrWalk_iff]

private lemma addr_adj_cons_iff (i : ℕ) (p q : List ℕ) :
    ((i :: p ≠ [] ∧ i :: q = (i :: p).dropLast) ∨
      (i :: q ≠ [] ∧ i :: p = (i :: q).dropLast)) ↔
      ((p ≠ [] ∧ q = p.dropLast) ∨ (q ≠ [] ∧ p = q.dropLast)) := by
  cases p <;> cases q <;> simp [List.dropLast_cons_of_ne_nil]

/-- The canonical label of the root `⟨[], _⟩` of `t.addrGraph` recovers `t` whenever
`t.IsCanon`. -/
theorem canonLabel_addrGraph_eq_self {t : CanonTree} (ht : t.IsCanon) :
    canonLabel (CanonTree.addrGraph t) (isTree_addrGraph t)
      ⟨[], nil_mem_addrList t⟩ ⟨[], nil_mem_addrList t⟩ = t := by
  suffices h : ∀ n (u : CanonTree), u.size ≤ n → u.IsCanon →
      canonLabel (CanonTree.addrGraph u) (isTree_addrGraph u)
        ⟨[], nil_mem_addrList u⟩ ⟨[], nil_mem_addrList u⟩ = u from h t.size t le_rfl ht
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu huc
    cases u with | node cs =>
    classical
    let T := CanonTree.addrGraph (.node cs)
    let hT := isTree_addrGraph (CanonTree.node cs)
    let r : {p : List ℕ // p ∈ CanonTree.addrList (.node cs)} :=
      ⟨[], nil_mem_addrList (CanonTree.node cs)⟩
    let _ := Fintype.ofFinite {p : List ℕ // p ∈ CanonTree.addrList (.node cs)}
    rw [canonLabel_eq_node_sort T hT r r]
    congr 1
    have hchild_eq : (hT.children r r).toFinset = T.neighborFinset r := by
      ext c
      simp only [Set.mem_toFinset, IsTree.mem_children_iff, mem_neighborFinset]
      exact hT.isChild_root_iff_mem_neighborSet
    let eNeigh : Fin cs.length ≃ T.neighborFinset r :=
      { toFun := fun i ↦
          ⟨⟨[i.val], mem_addrList_singleton_iff.mpr i.isLt⟩,
            (mem_neighborFinset T r _).mpr ((addrGraph_adj_iff _ _ _).mpr (Or.inr ⟨by simp, rfl⟩))⟩
        invFun := fun ⟨⟨q, hq⟩, hqr⟩ ↦
          ⟨q.head (by
              have hadj := (mem_neighborFinset T r _).mp hqr
              rcases (addrGraph_adj_iff _ _ _).mp hadj with ⟨hne, _⟩ | ⟨hne, _⟩
              · exact False.elim (hne rfl)
              · exact hne),
            by
              have hadj := (mem_neighborFinset T r _).mp hqr
              rcases (addrGraph_adj_iff _ _ _).mp hadj with ⟨hne, _⟩ | ⟨hqne, hdl⟩
              · exact False.elim (hne rfl)
              · cases q with
                | nil => exact False.elim (hqne rfl)
                | cons a as =>
                  cases as with
                  | nil => exact mem_addrList_singleton_iff.mp hq
                  | cons _ _ => simp at hdl⟩
        left_inv := fun i ↦ Fin.ext rfl
        right_inv := fun ⟨⟨q, hq⟩, hqr⟩ ↦ by
          have hadj := (mem_neighborFinset T r _).mp hqr
          rcases (addrGraph_adj_iff _ _ _).mp hadj with ⟨hne, _⟩ | ⟨hqne, hdl⟩
          · exact False.elim (hne rfl)
          · cases q with
            | nil => exact False.elim (hqne rfl)
            | cons a as =>
              cases as with
              | nil => rfl
              | cons _ _ => simp at hdl }
    have hsub_iso : ∀ i : Fin cs.length,
        canonLabel T hT r ⟨[i.val], mem_addrList_singleton_iff.mpr i.isLt⟩ = cs[i.val] := by
      intro i
      have hi : [i.val] ∈ CanonTree.addrList (.node cs) := mem_addrList_singleton_iff.mpr i.isLt
      let c₀ : {p : List ℕ // p ∈ CanonTree.addrList (.node cs)} := ⟨[i.val], hi⟩
      let S := subtreeVerts T hT r c₀
      let s₀ : S := ⟨c₀, self_mem_subtreeVerts hT r c₀⟩
      let φ : RootedTreeIso (CanonTree.addrGraph cs[i.val]) ⟨[], nil_mem_addrList cs[i.val]⟩
          (subtreeGraph T hT r c₀) s₀ :=
        { val :=
            { toFun := fun q ↦
                ⟨⟨i.val :: q.val, mem_addrList_cons_iff.mpr ⟨i.isLt, q.property⟩⟩,
                  (mem_subtreeVerts_addrGraph_iff _ i.val hi _).mpr ⟨q.val, rfl⟩⟩
              invFun := fun x ↦
                ⟨x.val.val.tail, by
                  have hpre := (mem_subtreeVerts_addrGraph_iff _ i.val hi x.val).mp x.property
                  obtain ⟨q, hq⟩ := hpre
                  have hmem := mem_addrList_cons_iff.mp (hq ▸ x.val.property)
                  simpa [← hq] using hmem.2⟩
              left_inv := fun q ↦ Subtype.ext rfl
              right_inv := fun x ↦ by
                have hpre := (mem_subtreeVerts_addrGraph_iff _ i.val hi x.val).mp x.property
                obtain ⟨q, hq⟩ := hpre
                exact Subtype.ext (Subtype.ext (by simp [← hq]))
              map_rel_iff' := by
                intro a b
                change T.Adj ⟨i.val :: a.val, _⟩ ⟨i.val :: b.val, _⟩ ↔
                  (CanonTree.addrGraph cs[i.val]).Adj a b
                rw [addrGraph_adj_iff, addrGraph_adj_iff]
                exact addr_adj_cons_iff i.val a.val b.val }
          property := Subtype.ext (Subtype.ext rfl) }
      have hiso := canonLabel_map_rootedTreeIso (isTree_addrGraph cs[i.val])
        (hT.isTree_subtreeGraph r c₀) φ ⟨[], nil_mem_addrList cs[i.val]⟩
      rw [φ.map_root, canonLabel_subtreeGraph] at hiso
      change T.canonLabel hT r ⟨[i.val], hi⟩ =
        (CanonTree.addrGraph cs[i.val]).canonLabel (isTree_addrGraph cs[i.val])
          ⟨[], nil_mem_addrList cs[i.val]⟩ ⟨[], nil_mem_addrList cs[i.val]⟩ at hiso
      have hcs_lt : cs[i.val].size < n := by
        have hle : cs[i.val].size ≤ (cs.map CanonTree.size).sum :=
          List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem i.isLt))
        simp only [CanonTree.size_node] at hu
        omega
      have hcs_canon : cs[i.val].IsCanon :=
        (CanonTree.isCanon_node.mp huc).2 cs[i.val] (List.getElem_mem i.isLt)
      rw [hiso]
      exact ih _ hcs_lt cs[i.val] le_rfl hcs_canon
    have hms : (hT.children r r).toFinset.val.map (canonLabel T hT r) =
        (cs : Multiset CanonTree) := by
      rw [hchild_eq]
      have huniv : (T.neighborFinset r).val =
          (Finset.univ : Finset (Fin cs.length)).val.map (fun i ↦ (eNeigh i).val) := by
        have hmap : T.neighborFinset r = (Finset.univ : Finset (Fin cs.length)).map
            ⟨fun i ↦ (eNeigh i).val, fun i j h ↦ eNeigh.injective (Subtype.ext h)⟩ := by
          ext x
          simp only [Finset.mem_map, Finset.mem_univ, true_and]
          constructor
          · intro hx
            exact ⟨eNeigh.symm ⟨x, hx⟩, congrArg Subtype.val (eNeigh.apply_symm_apply ⟨x, hx⟩)⟩
          · rintro ⟨i, rfl⟩
            exact (eNeigh i).property
        exact congrArg Finset.val hmap
      rw [huniv, Multiset.map_map]
      have hfin : (Finset.univ : Finset (Fin cs.length)).val =
          (List.finRange cs.length : Multiset (Fin cs.length)) := rfl
      rw [hfin]
      change (((List.finRange cs.length).map (canonLabel T hT r ∘ fun i ↦ (eNeigh i).val) :
          List CanonTree) : Multiset CanonTree) = (cs : Multiset CanonTree)
      congr 1
      refine List.ext_getElem (by simp) fun k hk1 hk2 ↦ ?_
      simp only [List.getElem_map, List.getElem_finRange, Function.comp_apply]
      dsimp only [eNeigh]
      exact hsub_iso ⟨k, hk2⟩
    rw [hms]
    have hperm : List.Perm (Multiset.sort (cs : Multiset CanonTree) (· ≤ ·)) cs := by
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    exact hperm.eq_of_pairwise' (Multiset.pairwise_sort _ _) (CanonTree.isCanon_node.mp huc).1

/-- Canonical index equivalence `Fin t.size ≃ {p : List ℕ // p ∈ t.addrList}` given by
`t.addrList`. -/
@[expose] def CanonTree.finEquivAddrList (t : CanonTree) :
    Fin t.size ≃ {p : List ℕ // p ∈ CanonTree.addrList t} where
  toFun i := ⟨(CanonTree.addrList t)[i.val]'((length_addrList t).symm ▸ i.isLt), List.getElem_mem _⟩
  invFun p := ⟨(CanonTree.addrList t).idxOf p.val,
    (length_addrList t) ▸ List.idxOf_lt_length_iff.mpr p.property⟩
  left_inv i := by
    apply Fin.ext
    have hlt : (CanonTree.addrList t).idxOf
        ((CanonTree.addrList t)[i.val]'((length_addrList t).symm ▸ i.isLt)) <
        (CanonTree.addrList t).length := List.idxOf_lt_length_iff.mpr (List.getElem_mem _)
    exact (nodup_addrList t).getElem_inj_iff.mp (List.getElem_idxOf hlt)
  right_inv p := Subtype.ext (List.getElem_idxOf _)

@[simp]
theorem finEquivAddrList_zero (t : CanonTree) :
    (CanonTree.finEquivAddrList t) ⟨0, t.size_pos⟩ = ⟨[], nil_mem_addrList t⟩ := by
  apply Subtype.ext
  cases t
  rfl

/-- Constructive tree realization of `t : CanonTree` on `Fin t.size` obtained by transporting
`t.addrGraph` along `t.finEquivAddrList`. -/
@[expose] def CanonTree.toTreeGraph (t : CanonTree) : SimpleGraph (Fin t.size) :=
  (CanonTree.addrGraph t).comap (CanonTree.finEquivAddrList t)

@[simp, grind =]
theorem toTreeGraph_adj_iff (t : CanonTree) (i j : Fin t.size) :
    (CanonTree.toTreeGraph t).Adj i j ↔
      (CanonTree.addrGraph t).Adj (CanonTree.finEquivAddrList t i)
        (CanonTree.finEquivAddrList t j) :=
  Iff.rfl

/-- Graph isomorphism between `t.toTreeGraph` and `t.addrGraph`. -/
@[expose] def CanonTree.toTreeGraphIsoAddrGraph (t : CanonTree) :
    CanonTree.toTreeGraph t ≃g CanonTree.addrGraph t where
  toEquiv := (CanonTree.finEquivAddrList t)
  map_rel_iff' := Iff.rfl

/-- Every `t.toTreeGraph` is a tree. -/
theorem isTree_toTreeGraph (t : CanonTree) : ((CanonTree.toTreeGraph t)).IsTree :=
  ((CanonTree.toTreeGraphIsoAddrGraph t).isTree_iff).mpr (isTree_addrGraph t)

/-- The canonical label of root `0` in `t.toTreeGraph` recovers `t` whenever `t.IsCanon`. -/
theorem canonLabel_toTreeGraph_zero {t : CanonTree} (ht : t.IsCanon) :
    canonLabel (CanonTree.toTreeGraph t) (isTree_toTreeGraph t)
      ⟨0, t.size_pos⟩ ⟨0, t.size_pos⟩ = t := by
  let φ : RootedTreeIso (CanonTree.toTreeGraph t) ⟨0, t.size_pos⟩
      (CanonTree.addrGraph t) ⟨[], nil_mem_addrList t⟩ :=
    ⟨(CanonTree.toTreeGraphIsoAddrGraph t), finEquivAddrList_zero t⟩
  have h := canonLabel_map_rootedTreeIso (isTree_toTreeGraph t) (isTree_addrGraph t) φ
    ⟨0, t.size_pos⟩
  rw [φ.map_root] at h
  rw [← h]
  exact canonLabel_addrGraph_eq_self ht

end Realization

/-! ### 3. Unlabeled Rooted Trees and Edmonds' Canonical Bijection -/

section UnlabeledAndBijection

private def encodeParens : CanonTree → List Bool
  | .node cs => true :: (listEncodeParens cs ++ [false])
where
  listEncodeParens : List CanonTree → List Bool
    | [] => []
    | c :: cs => encodeParens c ++ listEncodeParens cs

private lemma listEncodeParens_eq_flatMap (cs : List CanonTree) :
    encodeParens.listEncodeParens cs = cs.flatMap encodeParens := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [encodeParens.listEncodeParens, ih]

private lemma length_encodeParens (t : CanonTree) : (encodeParens t).length = 2 * t.size := by
  suffices h : ∀ n (u : CanonTree), u.size ≤ n → (encodeParens u).length = 2 * u.size from
    h t.size t le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro u hu
    cases u with | node cs =>
    rw [encodeParens, listEncodeParens_eq_flatMap, List.length_cons, List.length_append,
      List.length_singleton, List.length_flatMap, CanonTree.size_node]
    have hmap : (cs.map (fun c ↦ (encodeParens c).length)).sum =
        2 * (cs.map CanonTree.size).sum := by
      have hlist : cs.map (fun c ↦ (encodeParens c).length) = cs.map (fun c ↦ 2 * c.size) := by
        refine List.map_congr_left fun c hc ↦ ?_
        have hlt : c.size < n := by
          have hle : c.size ≤ (cs.map CanonTree.size).sum :=
            List.le_sum_of_mem (List.mem_map_of_mem hc)
          simp only [CanonTree.size_node] at hu
          omega
        exact ih _ hlt c le_rfl
      rw [hlist]
      clear hlist hu
      induction cs with
      | nil => simp
      | cons a as iha =>
        simp only [List.map_cons, List.sum_cons]
        omega
    rw [hmap]
    omega

private def parseParensStack : List Bool → List (List CanonTree) → Option (List CanonTree)
  | [], [acc] => some acc.reverse
  | [], _ => none
  | true :: rest, stk => parseParensStack rest ([] :: stk)
  | false :: rest, cs :: parent :: stk =>
    parseParensStack rest ((CanonTree.node cs.reverse :: parent) :: stk)
  | false :: _, _ => none

private lemma parseParensStack_encodeParens (n : ℕ) :
    ∀ (t : CanonTree), t.size ≤ n →
      ∀ (acc : List CanonTree) (stk : List (List CanonTree)) (rest : List Bool),
        parseParensStack (encodeParens t ++ rest) (acc :: stk) =
          parseParensStack rest ((t :: acc) :: stk) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t ht acc stk rest
    cases t with | node cs =>
    rw [encodeParens, listEncodeParens_eq_flatMap, List.cons_append, List.append_assoc,
      List.singleton_append]
    dsimp only [parseParensStack]
    have hforest : ∀ (l : List CanonTree), (∀ c ∈ l, c.size < n) →
        ∀ (acc' : List CanonTree) (stk' : List (List CanonTree)) (rest' : List Bool),
          parseParensStack (l.flatMap encodeParens ++ rest') (acc' :: stk') =
            parseParensStack rest' ((l.reverse ++ acc') :: stk') := by
      intro l hl
      induction l with
      | nil => intro acc' stk' rest'; rfl
      | cons c cs' ihc =>
        intro acc' stk' rest'
        rw [List.flatMap_cons, List.append_assoc,
          ih c.size (hl c (by simp)) c le_rfl acc' stk' _,
          ihc (fun x hx ↦ hl x (by simp [hx])) (c :: acc') stk' rest']
        simp [List.reverse_cons, List.append_assoc]
    have hcs : ∀ c ∈ cs, c.size < n := fun c hc ↦ by
      have hle : c.size ≤ (cs.map CanonTree.size).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hc)
      simp only [CanonTree.size_node] at ht
      omega
    rw [hforest cs hcs [] (acc :: stk) (false :: rest), List.append_nil]
    dsimp only [parseParensStack]
    rw [List.reverse_reverse]

private lemma encodeParens_injective : Function.Injective encodeParens := by
  intro t₁ t₂ h
  have h1 := parseParensStack_encodeParens t₁.size t₁ le_rfl [] [] []
  have h2 := parseParensStack_encodeParens t₂.size t₂ le_rfl [] [] []
  rw [List.append_nil] at h1 h2
  have heq : parseParensStack (encodeParens t₁) [[]] = parseParensStack (encodeParens t₂) [[]] :=
    congrArg (fun l ↦ parseParensStack l [[]]) h
  rw [h1, h2] at heq
  simpa [parseParensStack] using heq

/-- The type of unlabeled unordered finite rooted trees on `n` vertices, modeled by `CanonTree`
canonical shapes of size `n`. -/
abbrev UnlabeledRootedTree (n : ℕ) : Type :=
  {t : CanonTree // t.size = n ∧ t.IsCanon}

/-- Finiteness of `UnlabeledRootedTree n` via injective balanced-parenthesis encoding into
`Fin (2 * n) → Bool`. -/
theorem finite_unlabeledRootedTree (n : ℕ) : Finite (UnlabeledRootedTree n) := by
  let enc : UnlabeledRootedTree n → (Fin (2 * n) → Bool) := fun t i ↦
    (encodeParens t.val)[i.val]'(by rw [length_encodeParens, t.property.1]; exact i.isLt)
  refine Finite.of_injective enc fun t₁ t₂ h ↦ ?_
  apply Subtype.ext
  apply encodeParens_injective
  refine List.ext_getElem
    (by rw [length_encodeParens, length_encodeParens, t₁.property.1, t₂.property.1])
    fun k hk1 hk2 ↦ ?_
  have hk : k < 2 * n := by rw [length_encodeParens, t₁.property.1] at hk1; exact hk1
  exact congrFun h ⟨k, hk⟩

/-- `Fintype` instance on `UnlabeledRootedTree n` via the bounded `OrderedRootedTree` embedding. -/
noncomputable instance instFintypeUnlabeledRootedTree (n : ℕ) :
    Fintype (UnlabeledRootedTree n) :=
  let _ := finite_unlabeledRootedTree n
  Fintype.ofFinite (UnlabeledRootedTree n)

/-- Number of unlabeled unordered rooted trees on `n` vertices (OEIS A000081). -/
@[expose] noncomputable def unlabeledRootedTreeCount (n : ℕ) : ℕ :=
  Fintype.card (UnlabeledRootedTree n)

/-- Definitional characterization of `unlabeledRootedTreeCount`. -/
theorem unlabeledRootedTreeCount_def (n : ℕ) :
    unlabeledRootedTreeCount n = Fintype.card (UnlabeledRootedTree n) :=
  rfl

/-- Rooted tree isomorphism equivalence relation on finite rooted trees on `Fin n`. -/
@[expose] def rootedTreeIsoFinSetoid (n : ℕ) :
    Setoid ({T : SimpleGraph (Fin n) // T.IsTree} × Fin n) where
  r p q := Nonempty (RootedTreeIso p.1.val p.2 q.1.val q.2)
  iseqv :=
    { refl := fun p ↦ ⟨RootedTreeIso.refl p.1.val p.2⟩
      symm := fun ⟨φ⟩ ↦ ⟨φ.symm⟩
      trans := fun ⟨φ⟩ ⟨ψ⟩ ↦ ⟨φ.trans ψ⟩ }

/-- Characterization of the equivalence relation `rootedTreeIsoFinSetoid`. -/
theorem rootedTreeIsoFinSetoid_r_iff (n : ℕ)
    (p q : {T : SimpleGraph (Fin n) // T.IsTree} × Fin n) :
    (rootedTreeIsoFinSetoid n).r p q ↔ Nonempty (RootedTreeIso p.1.val p.2 q.1.val q.2) :=
  Iff.rfl

/-- Canonical realization of an `UnlabeledRootedTree n` as a rooted tree on `Fin n`. -/
@[expose] def unlabeledRootedTreeToFin {n : ℕ} (t : UnlabeledRootedTree n) :
    {T : SimpleGraph (Fin n) // T.IsTree} × Fin n :=
  let e : Fin t.val.size ≃ Fin n :=
    { toFun := Fin.cast t.property.1
      invFun := Fin.cast t.property.1.symm
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl }
  let φ : (CanonTree.toTreeGraph t.val).comap e.symm ≃g (CanonTree.toTreeGraph t.val) :=
    { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  (⟨(CanonTree.toTreeGraph t.val).comap e.symm, (φ.isTree_iff).mpr (isTree_toTreeGraph t.val)⟩,
    ⟨0, t.property.1 ▸ t.val.size_pos⟩)

/-- Recovering the canonical tree from its `Fin n` realization `unlabeledRootedTreeToFin`. -/
theorem canonLabel_unlabeledRootedTreeToFin {n : ℕ} (t : UnlabeledRootedTree n) :
    canonLabel (unlabeledRootedTreeToFin t).1.val (unlabeledRootedTreeToFin t).1.property
      (unlabeledRootedTreeToFin t).2 (unlabeledRootedTreeToFin t).2 = t.val := by
  let e : Fin t.val.size ≃ Fin n :=
    { toFun := Fin.cast t.property.1
      invFun := Fin.cast t.property.1.symm
      left_inv := fun _ ↦ Fin.ext rfl
      right_inv := fun _ ↦ Fin.ext rfl }
  let φ : (unlabeledRootedTreeToFin t).1.val ≃g (CanonTree.toTreeGraph t.val) :=
    { toEquiv := e.symm, map_rel_iff' := Iff.rfl }
  let ψ : RootedTreeIso (unlabeledRootedTreeToFin t).1.val (unlabeledRootedTreeToFin t).2
      (CanonTree.toTreeGraph t.val) ⟨0, t.val.size_pos⟩ := ⟨φ, Fin.ext rfl⟩
  have h := canonLabel_map_rootedTreeIso (unlabeledRootedTreeToFin t).1.property
    (isTree_toTreeGraph t.val) ψ (unlabeledRootedTreeToFin t).2
  rw [ψ.map_root, canonLabel_toTreeGraph_zero t.property.2] at h
  exact h.symm

/-- **Edmonds' Canonical Bijection**: canonical nested sorted-list trees of size `n` are in
canonical bijection with rooted-isomorphism classes of trees on `Fin n`. -/
@[expose] noncomputable def unlabeledRootedTreeEquivQuotient (n : ℕ) :
    UnlabeledRootedTree n ≃ Quotient (rootedTreeIsoFinSetoid n) where
  toFun t := Quotient.mk (rootedTreeIsoFinSetoid n) (unlabeledRootedTreeToFin t)
  invFun := Quotient.lift
    (fun p ↦ ⟨canonLabel p.1.val p.1.property p.2 p.2,
      (size_canonLabel_root p.1.val p.1.property p.2).trans (Nat.card_fin n),
      isCanon_canonLabel p.1.val p.1.property p.2 p.2⟩)
    fun p q hpq ↦ Subtype.ext
      ((canonLabel_eq_iff_nonempty_rootedTreeIso p.1.property q.1.property).mpr hpq)
  left_inv t := Subtype.ext (canonLabel_unlabeledRootedTreeToFin t)
  right_inv q := by
    refine Quotient.inductionOn q fun p ↦ Quotient.sound ?_
    let t : UnlabeledRootedTree n :=
      ⟨canonLabel p.1.val p.1.property p.2 p.2,
        (size_canonLabel_root p.1.val p.1.property p.2).trans (Nat.card_fin n),
        isCanon_canonLabel p.1.val p.1.property p.2 p.2⟩
    exact (canonLabel_eq_iff_nonempty_rootedTreeIso
        (unlabeledRootedTreeToFin t).1.property p.1.property).mp
      (canonLabel_unlabeledRootedTreeToFin t)

@[simp, grind =]
theorem unlabeledRootedTreeEquivQuotient_apply (n : ℕ) (t : UnlabeledRootedTree n) :
    unlabeledRootedTreeEquivQuotient n t =
      Quotient.mk (rootedTreeIsoFinSetoid n) (unlabeledRootedTreeToFin t) :=
  rfl

@[simp, grind =]
theorem unlabeledRootedTreeEquivQuotient_symm_apply_mk (n : ℕ)
    (p : {T : SimpleGraph (Fin n) // T.IsTree} × Fin n) :
    ((unlabeledRootedTreeEquivQuotient n).symm
      (Quotient.mk (rootedTreeIsoFinSetoid n) p)).val =
      canonLabel p.1.val p.1.property p.2 p.2 :=
  rfl

end UnlabeledAndBijection

/-! ### 4. Small Exact Values (OEIS A000081) and Exponential Lower Bound -/

section EnumerationBounds

private lemma leaf_le (t : CanonTree) : CanonTree.node [] ≤ t := by
  cases t with
  | node cs =>
    cases cs with
    | nil => exact le_rfl
    | cons _ _ => exact Or.inr rfl

private lemma cherry_le_of_two_le_size {t : CanonTree} (ht : 2 ≤ t.size) :
    CanonTree.node [CanonTree.node []] ≤ t := by
  rcases t with ⟨cs⟩
  cases cs with
  | nil => simp at ht
  | cons c cs =>
    rcases eq_or_ne c (CanonTree.node []) with rfl | hne
    · cases cs with
      | nil => exact le_rfl
      | cons d ds =>
        right
        change CanonTree.ltAux.listLtAux [CanonTree.node []]
          (CanonTree.node [] :: d :: ds) = true
        simp [CanonTree.ltAux.listLtAux, CanonTree.beqAux_eq_true_iff]
    · have hlt : CanonTree.node [] < c := lt_of_le_of_ne (leaf_le c) (Ne.symm hne)
      right
      change CanonTree.ltAux.listLtAux [CanonTree.node []] (c :: cs) = true
      have hb : CanonTree.beqAux (CanonTree.node []) c = false :=
        Bool.eq_false_iff.mpr fun h ↦
          hne ((CanonTree.beqAux_eq_true_iff _ _).mp h).symm
      simp only [CanonTree.ltAux.listLtAux, hb, Bool.false_eq_true, ↓reduceIte]
      exact hlt

private lemma list_sum_size_ge_length (cs : List CanonTree) :
    cs.length ≤ (cs.map CanonTree.size).sum := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc : 1 ≤ c.size := c.size_pos
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    omega

private lemma mem_unlabeledRootedTree_one {t : CanonTree} (hsz : t.size = 1) :
    t = CanonTree.node [] := by
  rcases t with ⟨cs⟩
  simp only [CanonTree.size_node] at hsz
  have hlen := list_sum_size_ge_length cs
  cases cs with
  | nil => rfl
  | cons _ _ => simp only [List.length_cons] at hlen; omega

private lemma mem_unlabeledRootedTree_two {t : CanonTree} (hsz : t.size = 2) :
    t = CanonTree.node [CanonTree.node []] := by
  rcases t with ⟨cs⟩
  simp only [CanonTree.size_node] at hsz
  cases cs with
  | nil => simp at hsz
  | cons c cs =>
    have hlen := list_sum_size_ge_length cs
    cases cs with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsz
      have hc := mem_unlabeledRootedTree_one (t := c) (by omega)
      subst hc; rfl
    | cons _ _ =>
      have hc : 1 ≤ c.size := c.size_pos
      simp only [List.length_cons, List.map_cons, List.sum_cons] at hlen hsz
      omega

private lemma mem_unlabeledRootedTree_three {t : CanonTree} (hsz : t.size = 3)
    (hc : t.IsCanon) :
    t = CanonTree.node [CanonTree.node [CanonTree.node []]] ∨
      t = CanonTree.node [CanonTree.node [], CanonTree.node []] := by
  rcases t with ⟨cs⟩
  simp only [CanonTree.size_node] at hsz
  cases cs with
  | nil => simp at hsz
  | cons c₁ cs =>
    cases cs with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsz
      have h1 := mem_unlabeledRootedTree_two (t := c₁) (by omega)
      subst h1; exact Or.inl rfl
    | cons c₂ cs =>
      have hlen := list_sum_size_ge_length cs
      cases cs with
      | nil =>
        have h1 : 1 ≤ c₁.size := c₁.size_pos
        have h2 : 1 ≤ c₂.size := c₂.size_pos
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsz
        have hc1 := mem_unlabeledRootedTree_one (t := c₁) (by omega)
        have hc2 := mem_unlabeledRootedTree_one (t := c₂) (by omega)
        subst hc1; subst hc2; exact Or.inr rfl
      | cons _ _ =>
        have h1 : 1 ≤ c₁.size := c₁.size_pos
        have h2 : 1 ≤ c₂.size := c₂.size_pos
        simp only [List.length_cons, List.map_cons, List.sum_cons] at hlen hsz
        omega

private lemma mem_unlabeledRootedTree_four {t : CanonTree} (hsz : t.size = 4)
    (hc : t.IsCanon) :
    t = CanonTree.node [CanonTree.node [CanonTree.node [CanonTree.node []]]] ∨
      t = CanonTree.node [CanonTree.node [CanonTree.node [], CanonTree.node []]] ∨
      t = CanonTree.node [CanonTree.node [], CanonTree.node [CanonTree.node []]] ∨
      t = CanonTree.node [CanonTree.node [], CanonTree.node [], CanonTree.node []] := by
  rcases t with ⟨cs⟩
  rw [CanonTree.isCanon_node] at hc
  simp only [CanonTree.size_node] at hsz
  cases cs with
  | nil => simp at hsz
  | cons c₁ cs =>
    cases cs with
    | nil =>
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsz
      have hc1 : c₁.IsCanon := hc.2 c₁ (by simp)
      rcases mem_unlabeledRootedTree_three (by omega) hc1 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    | cons c₂ cs =>
      cases cs with
      | nil =>
        have h1 : 1 ≤ c₁.size := c₁.size_pos
        have h2 : 1 ≤ c₂.size := c₂.size_pos
        simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsz
        have hle : c₁ ≤ c₂ := (List.pairwise_cons.mp hc.1).1 c₂ (by simp)
        rcases (by omega : c₁.size = 1 ∧ c₂.size = 2 ∨ c₁.size = 2 ∧ c₂.size = 1) with
          ⟨hs1, hs2⟩ | ⟨hs1, hs2⟩
        · have hc1 := mem_unlabeledRootedTree_one hs1
          have hc2 := mem_unlabeledRootedTree_two hs2
          subst hc1; subst hc2; exact Or.inr (Or.inr (Or.inl rfl))
        · exfalso
          have hc1 := mem_unlabeledRootedTree_two hs1
          have hc2 := mem_unlabeledRootedTree_one hs2
          subst hc1; subst hc2
          exact absurd hle (by decide)
      | cons c₃ cs =>
        have hlen := list_sum_size_ge_length cs
        cases cs with
        | nil =>
          have h1 : 1 ≤ c₁.size := c₁.size_pos
          have h2 : 1 ≤ c₂.size := c₂.size_pos
          have h3 : 1 ≤ c₃.size := c₃.size_pos
          simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero] at hsz
          have hc1 := mem_unlabeledRootedTree_one (t := c₁) (by omega)
          have hc2 := mem_unlabeledRootedTree_one (t := c₂) (by omega)
          have hc3 := mem_unlabeledRootedTree_one (t := c₃) (by omega)
          subst hc1; subst hc2; subst hc3
          exact Or.inr (Or.inr (Or.inr rfl))
        | cons _ _ =>
          have h1 : 1 ≤ c₁.size := c₁.size_pos
          have h2 : 1 ≤ c₂.size := c₂.size_pos
          have h3 : 1 ≤ c₃.size := c₃.size_pos
          simp only [List.length_cons, List.map_cons, List.sum_cons] at hlen hsz
          omega

/-- There are `0` unlabeled rooted trees on `0` vertices. -/
theorem unlabeledRootedTreeCount_zero : unlabeledRootedTreeCount 0 = 0 := by
  rw [unlabeledRootedTreeCount_def, Fintype.card_eq_zero_iff]
  exact ⟨fun t ↦ absurd t.property.1 (Nat.ne_of_gt t.val.size_pos)⟩

/-- There is `1` unlabeled rooted tree on `1` vertex. -/
theorem unlabeledRootedTreeCount_one : unlabeledRootedTreeCount 1 = 1 := by
  rw [unlabeledRootedTreeCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨CanonTree.node [], by decide, by decide⟩, fun t ↦ ?_⟩
  exact Subtype.ext (mem_unlabeledRootedTree_one t.property.1)

/-- There is `1` unlabeled rooted tree on `2` vertices. -/
theorem unlabeledRootedTreeCount_two : unlabeledRootedTreeCount 2 = 1 := by
  rw [unlabeledRootedTreeCount_def, Fintype.card_eq_one_iff]
  refine ⟨⟨CanonTree.node [CanonTree.node []], by decide, by decide⟩, fun t ↦ ?_⟩
  exact Subtype.ext (mem_unlabeledRootedTree_two t.property.1)

/-- There are `2` unlabeled rooted trees on `3` vertices. -/
theorem unlabeledRootedTreeCount_three : unlabeledRootedTreeCount 3 = 2 := by
  let a : UnlabeledRootedTree 3 :=
    ⟨CanonTree.node [CanonTree.node [CanonTree.node []]], by decide, by decide⟩
  let b : UnlabeledRootedTree 3 :=
    ⟨CanonTree.node [CanonTree.node [], CanonTree.node []], by decide, by decide⟩
  have hne : a ≠ b := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have huniv : (Finset.univ : Finset (UnlabeledRootedTree 3)) = {a, b} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases mem_unlabeledRootedTree_three t.property.1 t.property.2 with h | h
    · left; exact Subtype.ext h
    · right; exact Subtype.ext h
  rw [unlabeledRootedTreeCount_def, ← Finset.card_univ, huniv,
    Finset.card_insert_of_notMem (by simp [hne]), Finset.card_singleton]

/-- There are `4` unlabeled rooted trees on `4` vertices. -/
theorem unlabeledRootedTreeCount_four : unlabeledRootedTreeCount 4 = 4 := by
  let a₀ : UnlabeledRootedTree 4 :=
    ⟨CanonTree.node [CanonTree.node [CanonTree.node [CanonTree.node []]]], by decide, by decide⟩
  let a₁ : UnlabeledRootedTree 4 :=
    ⟨CanonTree.node [CanonTree.node [CanonTree.node [], CanonTree.node []]], by decide, by decide⟩
  let a₂ : UnlabeledRootedTree 4 :=
    ⟨CanonTree.node [CanonTree.node [], CanonTree.node [CanonTree.node []]], by decide, by decide⟩
  let a₃ : UnlabeledRootedTree 4 :=
    ⟨CanonTree.node [CanonTree.node [], CanonTree.node [], CanonTree.node []],
      by decide, by decide⟩
  have huniv : (Finset.univ : Finset (UnlabeledRootedTree 4)) = {a₀, a₁, a₂, a₃} := by
    ext t
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases mem_unlabeledRootedTree_four t.property.1 t.property.2 with h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Subtype.ext h)))
  have h01 : a₀ ≠ a₁ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have h02 : a₀ ≠ a₂ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have h03 : a₀ ≠ a₃ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have h12 : a₁ ≠ a₂ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have h13 : a₁ ≠ a₃ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  have h23 : a₂ ≠ a₃ := fun h ↦ absurd (congrArg Subtype.val h) (by decide)
  rw [unlabeledRootedTreeCount_def, ← Finset.card_univ, huniv,
    Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]),
    Finset.card_singleton]

/-- Canonical path tree on `n` vertices (for `1 ≤ n`), and `CanonTree.node []` for `n = 0`. -/
@[expose] def pathCanonTree : ℕ → CanonTree
  | 0 => CanonTree.node []
  | 1 => CanonTree.node []
  | k + 2 => CanonTree.node [pathCanonTree (k + 1)]

/-- Every `pathCanonTree n` is canonical. -/
theorem isCanon_pathCanonTree (n : ℕ) : (pathCanonTree n).IsCanon := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | k + 2 =>
      rw [pathCanonTree, CanonTree.isCanon_node]
      exact ⟨List.pairwise_singleton _ _, fun c hc ↦ by
        simp only [List.mem_singleton] at hc
        subst hc
        exact ih (k + 1) (by omega)⟩

/-- For `1 ≤ n`, `pathCanonTree n` has size `n`. -/
theorem size_pathCanonTree {n : ℕ} (hn : 1 ≤ n) : (pathCanonTree n).size = n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    match n with
    | 0 => omega
    | 1 => rfl
    | k + 2 =>
      rw [pathCanonTree, CanonTree.size_node, List.map_singleton, List.sum_singleton,
        ih (k + 1) (by omega) (by omega)]
      omega

/-- For every `n ≥ 1`, there exists at least one unlabeled rooted tree on `n` vertices. -/
theorem one_le_unlabeledRootedTreeCount {n : ℕ} (hn : 1 ≤ n) :
    1 ≤ unlabeledRootedTreeCount n := by
  rw [unlabeledRootedTreeCount_def]
  have _ : Nonempty (UnlabeledRootedTree n) :=
    ⟨⟨pathCanonTree n, size_pathCanonTree hn, isCanon_pathCanonTree n⟩⟩
  exact Fintype.card_pos

private def expStep (b : Bool) (rest : CanonTree) : CanonTree :=
  if b then CanonTree.node [CanonTree.node [CanonTree.node []], rest]
  else CanonTree.node [CanonTree.node [], CanonTree.node [], rest]

private lemma expStep_size (b : Bool) (rest : CanonTree) :
    (expStep b rest).size = rest.size + 3 := by
  cases b <;> simp [expStep] <;> omega

private lemma expStep_isCanon (b : Bool) {rest : CanonTree} (hsz : 2 ≤ rest.size)
    (hc : rest.IsCanon) : (expStep b rest).IsCanon := by
  have hcher : CanonTree.node [CanonTree.node []] ≤ rest := cherry_le_of_two_le_size hsz
  have hleaf_cher : CanonTree.node [] ≤ CanonTree.node [CanonTree.node []] := by decide
  have hleaf_rest : CanonTree.node [] ≤ rest := hleaf_cher.trans hcher
  cases b
  · simp only [expStep, Bool.false_eq_true, ↓reduceIte, CanonTree.isCanon_node]
    refine ⟨?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_cons.mpr
        ⟨fun y hy ↦ ?_, List.pairwise_singleton _ _⟩⟩
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact le_rfl
        · exact hleaf_rest
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        subst hy
        exact hleaf_rest
    · intro c hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · decide
      · decide
      · exact hc
  · simp only [expStep, ↓reduceIte, CanonTree.isCanon_node]
    refine ⟨?_, ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_singleton _ _⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      subst hy
      exact hcher
    · intro c hmem
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl
      · decide
      · exact hc

private lemma expStep_injective {b₁ b₂ : Bool} {r₁ r₂ : CanonTree}
    (h : expStep b₁ r₁ = expStep b₂ r₂) : b₁ = b₂ ∧ r₁ = r₂ := by
  cases b₁ <;> cases b₂ <;> simp only [expStep, Bool.false_eq_true, ↓reduceIte] at h
  · have hc := CanonTree.node.inj h
    simp only [List.cons.injEq, true_and, and_true] at hc
    exact ⟨rfl, hc⟩
  · have hc := CanonTree.node.inj h
    simp only [List.cons.injEq] at hc
    exact absurd hc.1 (by decide)
  · have hc := CanonTree.node.inj h
    simp only [List.cons.injEq] at hc
    exact absurd hc.1 (by decide)
  · have hc := CanonTree.node.inj h
    simp only [List.cons.injEq, true_and, and_true] at hc
    exact ⟨rfl, hc⟩

private def expTree : ∀ k : ℕ, (Fin k → Bool) → CanonTree
  | 0, _ => CanonTree.node [CanonTree.node []]
  | k + 1, f => expStep (f 0) (expTree k (fun i ↦ f i.succ))

private lemma expTree_size (k : ℕ) (f : Fin k → Bool) :
    (expTree k f).size = 3 * k + 2 := by
  induction k with
  | zero => simp [expTree]
  | succ k ih =>
    rw [expTree, expStep_size, ih (fun i ↦ f i.succ)]
    omega

private lemma expTree_isCanon (k : ℕ) (f : Fin k → Bool) : (expTree k f).IsCanon := by
  induction k with
  | zero =>
    rw [expTree]
    decide
  | succ k ih =>
    refine expStep_isCanon (f 0) ?_ (ih (fun i ↦ f i.succ))
    rw [expTree_size]
    omega

private lemma expTree_injective (k : ℕ) : Function.Injective (expTree k) := by
  induction k with
  | zero =>
    intro f g _
    ext i
    exact Fin.elim0 i
  | succ k ih =>
    intro f g h
    obtain ⟨hb, hr⟩ := expStep_injective h
    have htail := ih hr
    ext i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · exact hb
    · exact congrFun htail j

/-- Exponential lower bound on the number of unlabeled rooted trees: `2^k ≤ a(3k + 2)`. -/
theorem two_pow_le_unlabeledRootedTreeCount_three_mul_add_two (k : ℕ) :
    2 ^ k ≤ unlabeledRootedTreeCount (3 * k + 2) := by
  rw [unlabeledRootedTreeCount_def]
  let inj : (Fin k → Bool) → UnlabeledRootedTree (3 * k + 2) :=
    fun f ↦ ⟨expTree k f, expTree_size k f, expTree_isCanon k f⟩
  have hinj : Function.Injective inj := fun f g h ↦ expTree_injective k (congrArg Subtype.val h)
  have hle := Fintype.card_le_of_injective inj hinj
  simpa using hle

end EnumerationBounds

end PaperLib.SimpleGraph
