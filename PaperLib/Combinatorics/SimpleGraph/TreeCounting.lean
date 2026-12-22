module

public import PaperLib.Probability.Percolation.Isoperimetry
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

import PaperLib.Combinatorics.SimpleGraph.RootedTree

/-!
# Rooted Subtree Counting and Expansion-Based Vertex Connectivity

This module develops two combinatorial tools used in percolation and random-graph connectivity:

1. **Rooted subtree enumeration** (Beveridge–Frieze–McDiarmid, 1998): for any simple graph `G`,
   vertex `v`, and
   order `m : ℕ`, `SimpleGraph.rootedSubtrees G v m` is the set of tree subgraphs `T : G.Subgraph`
   containing `v` with `T.verts.ncard = m`. Over finite graphs of maximum degree at most `d`,
   a canonical BFS/lexicographic exploration encodes each rooted tree of order `m ≥ 1` injectively
   into `(m - 1)`-element subsets of `Fin m × Fin d`, yielding
   `SimpleGraph.ncard_rootedSubtrees_le_choose` (`≤ (d * m).choose (m - 1)`) and the exponential
   bound `SimpleGraph.ncard_rootedSubtrees_le_exp_mul_pow` (`≤ (Real.exp 1 * d) ^ (m - 1)`).
2. **Vertex-connectivity gluing and edge-expansion criteria**:
   - `SimpleGraph.isVertexConnected_of_induce_subset`: if `G.induce C₀` is `k`-vertex-connected
     and every vertex outside `C₀` has at least `k` neighbors in `C₀`, then `G` is
     `k`-vertex-connected;
   - `SimpleGraph.isVertexConnected_of_edgeBoundary_expansion`: a finite `d`-regular graph
     satisfying a global edge-expansion lower bound `c * |U|` for `2 * |U| ≤ |V|` and a local
     near-regular expansion lower bound `(1 - ε) * d * |U|` for `|U| ≤ L` (with `0 ≤ ε < 1/2`,
     `3 * k ≤ d`, `k * d < c * L`, and `2 * k < |V|`) is `k`-vertex-connected.
3. **Concrete `[Nontrivial]` witnesses**: exact rooted-subtree evaluation on
   `⊤ : SimpleGraph (Fin 3)`, positive and negative `2`-connectivity gluing witnesses on `Fin 4`,
   and a full joint-hypothesis witness for the expansion criterion on `⊤ : SimpleGraph (Fin 7)`.

## Main declarations

- `SimpleGraph.rootedSubtrees`, `SimpleGraph.rootedSubtrees_def`, `SimpleGraph.mem_rootedSubtrees`,
  `SimpleGraph.finite_rootedSubtrees`, `SimpleGraph.rootedSubtrees_zero`,
  `SimpleGraph.ncard_rootedSubtrees_zero`, `SimpleGraph.rootedSubtrees_one`,
  `SimpleGraph.ncard_rootedSubtrees_one`
- `SimpleGraph.ncard_rootedSubtrees_le_choose`, `SimpleGraph.ncard_rootedSubtrees_le_exp_mul_pow`
- `SimpleGraph.isVertexConnected_of_induce_subset`,
  `SimpleGraph.isVertexConnected_of_edgeBoundary_expansion`
- `SimpleGraph.rootedSubtrees_top_fin_three`, `SimpleGraph.ncard_rootedSubtrees_top_fin_three`,
  `SimpleGraph.ncard_rootedSubtrees_top_fin_three_le_exp`,
  `SimpleGraph.k3PlusDegTwoGraph`, `SimpleGraph.isVertexConnected_k3PlusDegTwoGraph_two`,
  `SimpleGraph.k3PlusDegOneGraph`, `SimpleGraph.not_isVertexConnected_k3PlusDegOneGraph_two`,
  `SimpleGraph.isVertexConnected_top_fin_seven_via_expansion`

## References

* Sahar Diskin, Anna Geisler, *Minimum degree $k$ and $k$-connectedness usually arrive
  together*, arXiv:2409.14398 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Rooted Subtrees of Prescribed Order -/

section RootedSubtrees

variable {V : Type*}

/-- The set of subtrees of `G` containing a root vertex `v` and having exactly `m` vertices. -/
def rootedSubtrees (G : SimpleGraph V) (v : V) (m : ℕ) : Set G.Subgraph :=
  {T : G.Subgraph | v ∈ T.verts ∧ T.verts.ncard = m ∧ T.coe.IsTree}

/-- Definitional characterization of `SimpleGraph.rootedSubtrees`. -/
theorem rootedSubtrees_def (G : SimpleGraph V) (v : V) (m : ℕ) :
    G.rootedSubtrees v m = {T : G.Subgraph | v ∈ T.verts ∧ T.verts.ncard = m ∧ T.coe.IsTree} :=
  rfl

@[simp, grind =]
theorem mem_rootedSubtrees (G : SimpleGraph V) (v : V) (m : ℕ) (T : G.Subgraph) :
    T ∈ G.rootedSubtrees v m ↔ v ∈ T.verts ∧ T.verts.ncard = m ∧ T.coe.IsTree :=
  Iff.rfl

/-- Over a finite vertex type, `G.rootedSubtrees v m` is finite. -/
theorem finite_rootedSubtrees [Finite V] (G : SimpleGraph V) (v : V) (m : ℕ) :
    (G.rootedSubtrees v m).Finite :=
  Set.toFinite _

/-- Over a finite vertex type, there are no rooted subtrees of order `0`. -/
theorem rootedSubtrees_zero [Finite V] (G : SimpleGraph V) (v : V) :
    G.rootedSubtrees v 0 = ∅ := by
  ext T
  simp only [mem_rootedSubtrees, Set.mem_empty_iff_false, iff_false, not_and]
  intro hv hcard _
  rw [Set.ncard_eq_zero (Set.toFinite T.verts)] at hcard
  exact (hcard ▸ hv : v ∈ (∅ : Set V))

@[simp]
theorem ncard_rootedSubtrees_zero [Finite V] (G : SimpleGraph V) (v : V) :
    (G.rootedSubtrees v 0).ncard = 0 := by
  rw [rootedSubtrees_zero, Set.ncard_empty]

/-- The unique rooted subtree of order `1` at `v` is the singleton subgraph at `v`. -/
theorem rootedSubtrees_one (G : SimpleGraph V) (v : V) :
    G.rootedSubtrees v 1 = {G.singletonSubgraph v} := by
  ext T
  simp only [mem_rootedSubtrees, Set.mem_singleton_iff]
  constructor
  · rintro ⟨hv, hcard, _⟩
    obtain ⟨w, hw⟩ := Set.ncard_eq_one.mp hcard
    have hvw : v = w := by simpa [hw] using hv
    subst hvw
    exact (eq_singletonSubgraph_iff_verts_eq T).mpr hw
  · rintro rfl
    exact ⟨Set.mem_singleton v, Set.ncard_singleton v, IsTree.coe_singletonSubgraph G v⟩

@[simp]
theorem ncard_rootedSubtrees_one (G : SimpleGraph V) (v : V) :
    (G.rootedSubtrees v 1).ncard = 1 := by
  rw [rootedSubtrees_one, Set.ncard_singleton]

end RootedSubtrees

/-! ### 2. Canonical BFS/Lexicographic Encoding and Upper Bounds -/

section RootedSubtreeBounds

section BfsHelpers

variable {V : Type*} [Fintype V] [LinearOrder V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def nbrList (u : V) : List V :=
  (G.neighborFinset u).sort (· ≤ ·)

private lemma mem_nbrList {u w : V} : w ∈ nbrList G u ↔ G.Adj u w := by
  simp [nbrList, Finset.mem_sort]

private lemma nodup_nbrList (u : V) : (nbrList G u).Nodup :=
  Finset.sort_nodup _ _

private lemma length_nbrList (u : V) : (nbrList G u).length = G.degree u := by
  rw [nbrList, Finset.length_sort, G.card_neighborFinset_eq_degree]

private noncomputable def treeChildrenList {v : V} (T : G.Subgraph) (hv : v ∈ T.verts)
    (hT : T.coe.IsTree) (u : V) : List V := by
  classical
  exact (nbrList G u).filter fun w ↦
    decide (∃ (hu : u ∈ T.verts) (hw : w ∈ T.verts), hT.IsChild ⟨v, hv⟩ ⟨u, hu⟩ ⟨w, hw⟩)

private lemma mem_treeChildrenList {v : V} {T : G.Subgraph} {hv : v ∈ T.verts}
    {hT : T.coe.IsTree} {u w : V} :
    w ∈ treeChildrenList G T hv hT u ↔
      ∃ (hu : u ∈ T.verts) (hw : w ∈ T.verts), hT.IsChild ⟨v, hv⟩ ⟨u, hu⟩ ⟨w, hw⟩ := by
  classical
  simp only [treeChildrenList, List.mem_filter, mem_nbrList, decide_eq_true_eq,
    and_iff_right_iff_imp]
  rintro ⟨hu, hw, hch⟩
  exact T.adj_sub hch.adj

private lemma nodup_treeChildrenList {v : V} (T : G.Subgraph) (hv : v ∈ T.verts)
    (hT : T.coe.IsTree) (u : V) : (treeChildrenList G T hv hT u).Nodup :=
  (nodup_nbrList G u).filter _

private noncomputable def bfsPrefix (v : V) (T : G.Subgraph) (hv : v ∈ T.verts)
    (hT : T.coe.IsTree) : ℕ → List V
  | 0 => [v]
  | k + 1 =>
    let L := bfsPrefix v T hv hT k
    if hk : k < L.length then
      L ++ treeChildrenList G T hv hT L[k]
    else L

private lemma bfsPrefix_isPrefix_succ (v : V) (T : G.Subgraph) (hv : v ∈ T.verts)
    (hT : T.coe.IsTree) (k : ℕ) :
    bfsPrefix G v T hv hT k <+: bfsPrefix G v T hv hT (k + 1) := by
  dsimp only [bfsPrefix]; split_ifs
  · exact List.prefix_append _ _
  · exact List.prefix_refl _

private lemma bfsPrefix_isPrefix_of_le (v : V) (T : G.Subgraph) (hv : v ∈ T.verts)
    (hT : T.coe.IsTree) {a b : ℕ} (hab : a ≤ b) :
    bfsPrefix G v T hv hT a <+: bfsPrefix G v T hv hT b := by
  induction hab with
  | refl => exact List.prefix_refl _
  | step _ ih => exact ih.trans (bfsPrefix_isPrefix_succ G v T hv hT _)

private lemma mem_bfsPrefix_zero {v : V} {T : G.Subgraph} {hv : v ∈ T.verts}
    {hT : T.coe.IsTree} (k : ℕ) : v ∈ bfsPrefix G v T hv hT k :=
  (bfsPrefix_isPrefix_of_le G v T hv hT (Nat.zero_le k)).subset (by simp [bfsPrefix])

private structure BfsPrefixInv (v : V) (T : G.Subgraph) (hv : v ∈ T.verts)
    (hT : T.coe.IsTree) (k : ℕ) (L : List V) : Prop where
  sub_verts : ∀ x ∈ L, x ∈ T.verts
  nodup : L.Nodup
  origin : ∀ x ∈ L, x = v ∨ ∃ p < k, ∃ (_ : p < L.length), x ∈ treeChildrenList G T hv hT L[p]
  expanded : ∀ p < k, ∃ (_ : p < L.length), ∀ w, w ∈ treeChildrenList G T hv hT L[p] → w ∈ L

private lemma bfsPrefixInv_zero (v : V) (T : G.Subgraph) (hv : v ∈ T.verts)
    (hT : T.coe.IsTree) : BfsPrefixInv G v T hv hT 0 (bfsPrefix G v T hv hT 0) where
  sub_verts x hx := by simp only [bfsPrefix, List.mem_singleton] at hx; exact hx ▸ hv
  nodup := List.nodup_singleton v
  origin x hx := by simp only [bfsPrefix, List.mem_singleton] at hx; exact Or.inl hx
  expanded p hp := (Nat.not_lt_zero p hp).elim

private lemma bfsPrefixInv_succ {v : V} {T : G.Subgraph} {hv : v ∈ T.verts}
    {hT : T.coe.IsTree} {k : ℕ} (hkInv : BfsPrefixInv G v T hv hT k (bfsPrefix G v T hv hT k))
    (hk : k < (bfsPrefix G v T hv hT k).length) :
    BfsPrefixInv G v T hv hT (k + 1) (bfsPrefix G v T hv hT (k + 1)) := by
  set L := bfsPrefix G v T hv hT k
  set C := treeChildrenList G T hv hT L[k]
  have hdef : bfsPrefix G v T hv hT (k + 1) = L ++ C := by
    dsimp only [bfsPrefix]
    split_ifs with hcond
    · rfl
    · exact absurd hk hcond
  rw [hdef]
  have hdisj : List.Disjoint L C := by
    intro w hwL hwC
    obtain ⟨hu, hw, hch⟩ := (mem_treeChildrenList G).mp hwC
    rcases hkInv.origin w hwL with rfl | ⟨p, hp, hpL, hwp⟩
    · exact hch.ne_root rfl
    · obtain ⟨_, _, hchp⟩ := (mem_treeChildrenList G).mp hwp
      have heq := hchp.unique_parent hch
      have hidx : L[p] = L[k] := congrArg Subtype.val heq
      have hpk : p = k := (hkInv.nodup.getElem_inj_iff (hi := hpL) (hj := hk)).mp hidx
      omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hx; rcases List.mem_append.mp hx with hxL | hxC
    · exact hkInv.sub_verts x hxL
    · obtain ⟨_, hxT, _⟩ := (mem_treeChildrenList G).mp hxC; exact hxT
  · exact List.nodup_append.mpr ⟨hkInv.nodup, nodup_treeChildrenList G T hv hT L[k],
      fun a ha b hb heq ↦ hdisj ha (heq ▸ hb)⟩
  · intro x hx; rcases List.mem_append.mp hx with hxL | hxC
    · rcases hkInv.origin x hxL with rfl | ⟨p, hp, hpL, hxp⟩
      · exact Or.inl rfl
      · refine Or.inr ⟨p, Nat.lt_succ_of_lt hp, hpL.trans_le (by simp), ?_⟩
        simpa [List.getElem_append_left hpL] using hxp
    · refine Or.inr ⟨k, Nat.lt_succ_self k, hk.trans_le (by simp), ?_⟩
      simpa [List.getElem_append_left hk] using hxC
  · intro p hp; rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hpk | rfl
    · obtain ⟨hpL, hpw⟩ := hkInv.expanded p hpk
      refine ⟨hpL.trans_le (by simp), fun w hw ↦ List.mem_append_left _ (hpw w ?_)⟩
      simpa [List.getElem_append_left hpL] using hw
    · refine ⟨hk.trans_le (by simp), fun w hw ↦ List.mem_append_right _ ?_⟩
      simpa [List.getElem_append_left hk] using hw

private lemma length_gt_of_lt_ncard {v : V} {T : G.Subgraph} {hv : v ∈ T.verts}
    {hT : T.coe.IsTree} {k : ℕ} (hk : k < T.verts.ncard) :
    k < (bfsPrefix G v T hv hT k).length ∧
      BfsPrefixInv G v T hv hT k (bfsPrefix G v T hv hT k) := by
  induction k with
  | zero => exact ⟨by simp [bfsPrefix], bfsPrefixInv_zero G v T hv hT⟩
  | succ k ih =>
    obtain ⟨hklen, hkInv⟩ := ih (Nat.lt_of_succ_lt hk)
    have hInv : BfsPrefixInv G v T hv hT (k + 1) (bfsPrefix G v T hv hT (k + 1)) :=
      bfsPrefixInv_succ G hkInv hklen
    refine ⟨?_, hInv⟩
    set L := bfsPrefix G v T hv hT (k + 1)
    by_contra hle
    push Not at hle
    have hcard_lt : L.length < T.verts.ncard := lt_of_le_of_lt hle hk
    have hex_y : ∃ y ∈ T.verts, y ∉ L := by
      by_contra! hall
      have hsub : T.verts ⊆ (L.toFinset : Set V) := fun z hz ↦
        Finset.mem_coe.mpr (List.mem_toFinset.mpr (hall z hz))
      have hle_ncard : T.verts.ncard ≤ (L.toFinset : Set V).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet L.toFinset)
      rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hInv.nodup] at hle_ncard
      exact hcard_lt.not_ge hle_ncard
    obtain ⟨y, hyV, hy_not⟩ := hex_y
    obtain ⟨p⟩ := hT.connected ⟨v, hv⟩ ⟨y, hyV⟩
    have hvL : v ∈ L := mem_bfsPrefix_zero G (k + 1)
    have hbd : ∃ (a b : T.verts), T.coe.Adj a b ∧ a.val ∈ L ∧ b.val ∉ L := by
      have : ∀ {u w : T.verts} (q : T.coe.Walk u w), u.val ∈ L → w.val ∉ L →
          ∃ a b : T.verts, T.coe.Adj a b ∧ a.val ∈ L ∧ b.val ∉ L := by
        intro u w q huL hwL
        induction q with
        | nil => exact (hwL huL).elim
        | @cons u z w huz q' ihq =>
          by_cases hzL : z.val ∈ L
          · exact ihq hzL hwL
          · exact ⟨u, z, huz, huL, hzL⟩
      exact this p hvL hy_not
    obtain ⟨⟨a, haV⟩, ⟨b, hbV⟩, hab, haL, hbL⟩ := hbd
    rcases (hT.adj_iff_isChild_or_isChild (o := ⟨v, hv⟩)).mp hab with hch | hch
    · obtain ⟨i, hiL, rfl⟩ := List.mem_iff_getElem.mp haL
      have hik : i < k + 1 := lt_of_lt_of_le hiL hle
      obtain ⟨_, hiexp⟩ := hInv.expanded i hik
      exact hbL (hiexp b ((mem_treeChildrenList G).mpr ⟨haV, hbV, hch⟩))
    · rcases hInv.origin a haL with rfl | ⟨p', hp', hp'L, hap'⟩
      · exact hch.ne_root rfl
      · obtain ⟨_, _, hch'⟩ := (mem_treeChildrenList G).mp hap'
        have heq : L[p'] = b := congrArg Subtype.val (hch'.unique_parent hch)
        exact hbL (heq ▸ List.getElem_mem hp'L)

private lemma bfsPrefix_length_eq (v : V) (T : G.Subgraph) (hv : v ∈ T.verts)
    (hT : T.coe.IsTree) {m : ℕ} (hm : 1 ≤ m) (hcard : T.verts.ncard = m) :
    (bfsPrefix G v T hv hT m).length = m ∧
      (∀ x, x ∈ bfsPrefix G v T hv hT m ↔ x ∈ T.verts) ∧
      (bfsPrefix G v T hv hT m).Nodup := by
  have hm1 : m - 1 < T.verts.ncard := by omega
  obtain ⟨hlen_pred, hInv_pred⟩ := length_gt_of_lt_ncard G (v := v) (T := T) hm1
  have hInv : BfsPrefixInv G v T hv hT m (bfsPrefix G v T hv hT m) := by
    rw [show m = (m - 1) + 1 by omega]
    exact bfsPrefixInv_succ G hInv_pred hlen_pred
  have hm_le : m ≤ (bfsPrefix G v T hv hT m).length := by
    have hpref := bfsPrefix_isPrefix_succ G v T hv hT (m - 1)
    have hstep : m - 1 + 1 ≤ (bfsPrefix G v T hv hT (m - 1 + 1)).length := by
      have := hlen_pred
      have hle_len := hpref.length_le
      omega
    rwa [show m - 1 + 1 = m by omega] at hstep
  have hle_m : (bfsPrefix G v T hv hT m).length ≤ m := by
    let L := bfsPrefix G v T hv hT m
    have hsub : (L.toFinset : Set V) ⊆ T.verts := fun x hx ↦
      hInv.sub_verts x (List.mem_toFinset.mp (Finset.mem_coe.mp hx))
    calc L.length = L.toFinset.card := (List.toFinset_card_of_nodup hInv.nodup).symm
      _ = (L.toFinset : Set V).ncard := (Set.ncard_coe_finset L.toFinset).symm
      _ ≤ T.verts.ncard := Set.ncard_le_ncard hsub (Set.toFinite T.verts)
      _ = m := hcard
  have hlen : (bfsPrefix G v T hv hT m).length = m := le_antisymm hle_m hm_le
  refine ⟨hlen, fun x ↦ ⟨hInv.sub_verts x, fun hx ↦ ?_⟩, hInv.nodup⟩
  by_contra hxL
  let L := bfsPrefix G v T hv hT m
  have hssub : (L.toFinset : Set V) ⊂ T.verts :=
    ⟨fun z hz ↦ hInv.sub_verts z (List.mem_toFinset.mp (Finset.mem_coe.mp hz)), fun hsup ↦
      hxL (List.mem_toFinset.mp (Finset.mem_coe.mp (hsup hx)))⟩
  have hlt := Set.ncard_lt_ncard hssub (Set.toFinite T.verts)
  rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hInv.nodup, hlen, hcard] at hlt
  exact (lt_irrefl m) hlt

private noncomputable def encodeSubtree {v : V} (d : ℕ) {m : ℕ} (T : G.Subgraph)
    (hv : v ∈ T.verts) (hT : T.coe.IsTree) (hm : 1 ≤ m) (hcard : T.verts.ncard = m) :
    Finset (Fin m × Fin d) := by
  classical
  have hlen : (bfsPrefix G v T hv hT m).length = m := (bfsPrefix_length_eq G v T hv hT hm hcard).1
  exact Finset.univ.filter fun p : Fin m × Fin d ↦
    ∃ (hp : p.2.val <
        (nbrList G ((bfsPrefix G v T hv hT m)[p.1.val]'(p.1.isLt.trans_eq hlen.symm))).length),
      (nbrList G ((bfsPrefix G v T hv hT m)[p.1.val]'(p.1.isLt.trans_eq hlen.symm)))[p.2.val] ∈
        treeChildrenList G T hv hT
          ((bfsPrefix G v T hv hT m)[p.1.val]'(p.1.isLt.trans_eq hlen.symm))

private lemma mem_encodeSubtree_iff {v : V} (d : ℕ) {m : ℕ} {T : G.Subgraph} {hv : v ∈ T.verts}
    {hT : T.coe.IsTree} {hm : 1 ≤ m} {hcard : T.verts.ncard = m} {p : Fin m × Fin d} :
    p ∈ encodeSubtree G d T hv hT hm hcard ↔
      ∃ (hi : p.1.val < (bfsPrefix G v T hv hT m).length)
        (hj : p.2.val < (nbrList G (bfsPrefix G v T hv hT m)[p.1.val]).length),
        (nbrList G (bfsPrefix G v T hv hT m)[p.1.val])[p.2.val] ∈
          treeChildrenList G T hv hT (bfsPrefix G v T hv hT m)[p.1.val] := by
  classical
  have hlen : (bfsPrefix G v T hv hT m).length = m := (bfsPrefix_length_eq G v T hv hT hm hcard).1
  dsimp only [encodeSubtree]
  rw [Finset.mem_filter]
  exact ⟨fun ⟨_, hj, hmem⟩ ↦ ⟨p.1.isLt.trans_eq hlen.symm, hj, hmem⟩,
    fun ⟨_, hj, hmem⟩ ↦ ⟨Finset.mem_univ p, hj, hmem⟩⟩

private lemma card_encodeSubtree {v : V} {d m : ℕ} (hd : ∀ u : V, G.degree u ≤ d)
    (T : G.Subgraph) (hv : v ∈ T.verts) (hT : T.coe.IsTree) (hm : 1 ≤ m)
    (hcard : T.verts.ncard = m) :
    (encodeSubtree G d T hv hT hm hcard).card = m - 1 := by
  classical
  let L := bfsPrefix G v T hv hT m
  obtain ⟨hlen, hmemL, hnodupL⟩ := bfsPrefix_length_eq G v T hv hT hm hcard
  let Tdiff : Finset V := (Set.toFinite (T.verts \ {v})).toFinset
  have hTdiff : Tdiff.card = m - 1 := by
    rw [← Set.ncard_eq_toFinset_card _ (Set.toFinite _),
      Set.ncard_sdiff_singleton_of_mem hv, hcard]
  rw [← hTdiff]
  refine Finset.card_bij
    (fun p hp ↦
      have hp' := (mem_encodeSubtree_iff G d).mp hp
      (nbrList G (L[p.1.val]'hp'.1))[p.2.val]'hp'.2.1)
    (fun p hp ↦ by
      have hp' := (mem_encodeSubtree_iff G d).mp hp
      obtain ⟨_, hw, hch⟩ := (mem_treeChildrenList G).mp hp'.2.2
      exact (Set.Finite.mem_toFinset _).mpr
        ⟨hw, fun h ↦ hch.ne_root (Subtype.ext (Set.mem_singleton_iff.mp h))⟩)
    (fun p₁ hp₁ p₂ hp₂ heq ↦ by
      obtain ⟨hi₁, hj₁, hmem₁⟩ := (mem_encodeSubtree_iff G d).mp hp₁
      obtain ⟨hi₂, hj₂, hmem₂⟩ := (mem_encodeSubtree_iff G d).mp hp₂
      obtain ⟨_, hw₁, hch₁⟩ := (mem_treeChildrenList G).mp hmem₁
      obtain ⟨hu₂, _, hch₂⟩ := (mem_treeChildrenList G).mp hmem₂
      have hch₂' : hT.IsChild ⟨v, hv⟩ ⟨L[p₂.1.val]'hi₂, hu₂⟩
          ⟨(nbrList G (L[p₁.1.val]'hi₁))[p₁.2.val]'hj₁, hw₁⟩ := by
        convert hch₂ using 2
      have hpar : L[p₁.1.val]'hi₁ = L[p₂.1.val]'hi₂ :=
        congrArg Subtype.val (hch₁.unique_parent hch₂')
      have hi : p₁.1 = p₂.1 :=
        Fin.ext ((hnodupL.getElem_inj_iff (hi := hi₁) (hj := hi₂)).mp hpar)
      have heq' : (nbrList G (L[p₁.1.val]'hi₁))[p₁.2.val]'hj₁ =
          (nbrList G (L[p₁.1.val]'hi₁))[p₂.2.val]'(by simpa [hi] using hj₂) := by
        simpa [hi] using heq
      have hj : p₁.2 = p₂.2 := Fin.ext
        (((nodup_nbrList G _).getElem_inj_iff (hi := hj₁)
          (hj := by simpa [hi] using hj₂)).mp heq')
      exact Prod.ext hi hj)
    (fun w hw ↦ by
      obtain ⟨hwV, hwne⟩ := (Set.Finite.mem_toFinset _).mp hw
      obtain ⟨⟨u, huV⟩, hch, -⟩ :=
        hT.existsUnique_parent ⟨v, hv⟩ (fun h : (⟨w, hwV⟩ : T.verts) = ⟨v, hv⟩ ↦
          hwne (Set.mem_singleton_iff.mpr (congrArg Subtype.val h)))
      obtain ⟨i, hiL, hiu⟩ := List.mem_iff_getElem.mp ((hmemL u).mpr huV)
      have hch' : hT.IsChild ⟨v, hv⟩ ⟨L[i], hiu ▸ huV⟩ ⟨w, hwV⟩ := by convert hch using 2
      obtain ⟨j, hjN, hjw⟩ :=
        List.mem_iff_getElem.mp ((mem_nbrList G).mpr (T.adj_sub hch'.adj))
      have hjd : j < d := hjN.trans_le ((length_nbrList G L[i]).symm ▸ hd L[i])
      refine ⟨(⟨i, hiL.trans_eq hlen⟩, ⟨j, hjd⟩),
        (mem_encodeSubtree_iff G d).mpr ⟨hiL, hjN, ?_⟩, hjw⟩
      exact (mem_treeChildrenList G).mpr ⟨hiu ▸ huV, hjw ▸ hwV, by convert hch' using 2⟩)

private lemma filterMap_zipIdx_eq_filter {α : Type*} :
    ∀ (xs : List α) (offset : ℕ) (p : α → Bool) (f : α → ℕ → Option α),
      (∀ (i : Fin xs.length), f xs[i] (offset + i.val) = if p xs[i] then some xs[i] else none) →
      (xs.zipIdx offset).filterMap (fun x ↦ f x.1 x.2) = xs.filter p
  | [], _, _, _, _ => rfl
  | a :: xs, offset, p, f, hf => by
    have h0 : f a offset = if p a then some a else none := by simpa using hf ⟨0, by simp⟩
    have hrest : ∀ (i : Fin xs.length),
        f xs[i] ((offset + 1) + i.val) = if p xs[i] then some xs[i] else none := fun i ↦ by
      have hi := hf ⟨i.val + 1, Nat.succ_lt_succ i.isLt⟩
      simpa [add_assoc, add_left_comm, add_comm] using hi
    have ih := filterMap_zipIdx_eq_filter xs (offset + 1) p f hrest
    rw [List.zipIdx_cons, List.filterMap_cons]
    dsimp only
    rw [h0, List.filter_cons]
    cases p a <;> simp [ih]

private def decodePrefix (d : ℕ) {m : ℕ} (v : V) (S : Finset (Fin m × Fin d)) : ℕ → List V
  | 0 => [v]
  | k + 1 =>
    let L := decodePrefix d v S k
    if hk : k < L.length ∧ k < m then
      L ++ ((nbrList G L[k]).zipIdx.filterMap fun x ↦
        if hj : x.2 < d then
          if (⟨k, hk.2⟩, ⟨x.2, hj⟩) ∈ S then some x.1 else none
        else none)
    else L

private lemma decodePrefix_encodeSubtree {v : V} {d m : ℕ} (hd : ∀ u : V, G.degree u ≤ d)
    (T : G.Subgraph) (hv : v ∈ T.verts) (hT : T.coe.IsTree) (hm : 1 ≤ m)
    (hcard : T.verts.ncard = m) :
    ∀ k ≤ m, decodePrefix G d v (encodeSubtree G d T hv hT hm hcard) k =
      bfsPrefix G v T hv hT k := by
  classical
  obtain ⟨hlen_m, -, -⟩ := bfsPrefix_length_eq G v T hv hT hm hcard
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk; have hk_lt : k < m := hk
    have ihk : decodePrefix G d v (encodeSubtree G d T hv hT hm hcard) k =
        bfsPrefix G v T hv hT k := ih (Nat.le_of_lt hk_lt)
    obtain ⟨hk_len, -⟩ := length_gt_of_lt_ncard G (v := v) (T := T) (hcard ▸ hk_lt)
    have hk_dec : k < (decodePrefix G d v (encodeSubtree G d T hv hT hm hcard) k).length ∧ k < m :=
      ⟨ihk.symm ▸ hk_len, hk_lt⟩
    have hpref_k := bfsPrefix_isPrefix_of_le G v T hv hT (Nat.le_of_lt hk_lt)
    have hget_eq :
        (bfsPrefix G v T hv hT k)[k] =
          (bfsPrefix G v T hv hT m)[k]'(hk_lt.trans_eq hlen_m.symm) :=
      hpref_k.getElem hk_len
    have hstep_dec :
        decodePrefix G d v (encodeSubtree G d T hv hT hm hcard) (k + 1) =
          bfsPrefix G v T hv hT k ++
            ((nbrList G (bfsPrefix G v T hv hT k)[k]).zipIdx.filterMap fun x ↦
              if hj : x.2 < d then
                if (⟨k, hk_lt⟩, ⟨x.2, hj⟩) ∈ encodeSubtree G d T hv hT hm hcard then
                  some x.1
                else none
              else none) := by
      dsimp only [decodePrefix]
      split_ifs
      simp only [ihk]
    have hstep_bfs :
        bfsPrefix G v T hv hT (k + 1) =
          bfsPrefix G v T hv hT k ++
            treeChildrenList G T hv hT (bfsPrefix G v T hv hT k)[k] := by
      dsimp only [bfsPrefix]
      simp only [hk_len, ↓reduceDIte]
    rw [hstep_dec, hstep_bfs]
    congr 1
    let xs := nbrList G (bfsPrefix G v T hv hT k)[k]
    let p : V → Bool := fun w ↦
      decide (∃ (hu : (bfsPrefix G v T hv hT k)[k] ∈ T.verts) (hw : w ∈ T.verts),
        hT.IsChild ⟨v, hv⟩ ⟨(bfsPrefix G v T hv hT k)[k], hu⟩ ⟨w, hw⟩)
    let f : V → ℕ → Option V := fun w j ↦
      if hj : j < d then
        if (⟨k, hk_lt⟩, ⟨j, hj⟩) ∈ encodeSubtree G d T hv hT hm hcard then some w else none
      else none
    refine (filterMap_zipIdx_eq_filter xs 0 p f fun i ↦ ?_).trans rfl
    have hi_len : i.val < xs.length := i.isLt
    have hi_d : i.val < d := hi_len.trans_le ((length_nbrList G _).symm ▸ hd _)
    have hmem_iff :
        (⟨k, hk_lt⟩, ⟨i.val, hi_d⟩) ∈ encodeSubtree G d T hv hT hm hcard ↔ p xs[i.val] = true := by
      rw [mem_encodeSubtree_iff]
      simp only [p, decide_eq_true_eq]
      constructor
      · rintro ⟨_, _, hw⟩
        exact (mem_treeChildrenList G).mp (by simpa [xs, hget_eq] using hw)
      · intro hch
        refine ⟨hk_lt.trans_eq hlen_m.symm, by simpa [xs, hget_eq] using hi_len, ?_⟩
        simpa [xs, hget_eq] using (mem_treeChildrenList G).mpr hch
    dsimp only [f]
    simp only [zero_add, hi_d, ↓reduceDIte]
    by_cases h1 : (⟨k, hk_lt⟩, ⟨i.val, hi_d⟩) ∈ encodeSubtree G d T hv hT hm hcard
    · have hp1 : p xs[i.val] = true := hmem_iff.mp h1
      simp [h1, hp1]
    · have hp0 : p xs[i.val] = false := Bool.eq_false_iff.mpr (mt hmem_iff.mpr h1)
      simp [h1, hp0]

private lemma encodeSubtree_inj {v : V} {d m : ℕ} (hd : ∀ u : V, G.degree u ≤ d)
    (hm : 1 ≤ m) {T₁ T₂ : G.Subgraph}
    (hv₁ : v ∈ T₁.verts) (hcard₁ : T₁.verts.ncard = m) (hT₁ : T₁.coe.IsTree)
    (hv₂ : v ∈ T₂.verts) (hcard₂ : T₂.verts.ncard = m) (hT₂ : T₂.coe.IsTree)
    (heq : encodeSubtree G d T₁ hv₁ hT₁ hm hcard₁ = encodeSubtree G d T₂ hv₂ hT₂ hm hcard₂) :
    T₁ = T₂ := by
  have hbfs : bfsPrefix G v T₁ hv₁ hT₁ m = bfsPrefix G v T₂ hv₂ hT₂ m := by
    rw [← decodePrefix_encodeSubtree G hd T₁ hv₁ hT₁ hm hcard₁ m le_rfl, heq,
      decodePrefix_encodeSubtree G hd T₂ hv₂ hT₂ hm hcard₂ m le_rfl]
  obtain ⟨_, hmem₁, -⟩ := bfsPrefix_length_eq G v T₁ hv₁ hT₁ hm hcard₁
  obtain ⟨_, hmem₂, -⟩ := bfsPrefix_length_eq G v T₂ hv₂ hT₂ hm hcard₂
  have hverts : T₁.verts = T₂.verts := by ext x; rw [← hmem₁, hbfs, hmem₂]
  have hchild_iff : ∀ {a b : V} (ha₁ : a ∈ T₁.verts) (hb₁ : b ∈ T₁.verts)
      (ha₂ : a ∈ T₂.verts) (hb₂ : b ∈ T₂.verts),
      hT₁.IsChild ⟨v, hv₁⟩ ⟨a, ha₁⟩ ⟨b, hb₁⟩ ↔ hT₂.IsChild ⟨v, hv₂⟩ ⟨a, ha₂⟩ ⟨b, hb₂⟩ := by
    intro a b ha₁ hb₁ ha₂ hb₂
    have hchar : ∀ {T : G.Subgraph} (hv : v ∈ T.verts) (hT : T.coe.IsTree)
        (hcard : T.verts.ncard = m) (ha : a ∈ T.verts) (hb : b ∈ T.verts),
        hT.IsChild ⟨v, hv⟩ ⟨a, ha⟩ ⟨b, hb⟩ ↔
          ∃ (i : Fin m) (j : Fin d), (i, j) ∈ encodeSubtree G d T hv hT hm hcard ∧
            ∃ (hi : i.val < (bfsPrefix G v T hv hT m).length)
              (hj : j.val < (nbrList G (bfsPrefix G v T hv hT m)[i.val]).length),
              (bfsPrefix G v T hv hT m)[i.val] = a ∧
                (nbrList G (bfsPrefix G v T hv hT m)[i.val])[j.val] = b := by
      intro T hv hT hcard ha hb
      obtain ⟨hlen, hmem, -⟩ := bfsPrefix_length_eq G v T hv hT hm hcard
      constructor
      · intro hch
        obtain ⟨i, hiL, hia⟩ := List.mem_iff_getElem.mp ((hmem a).mpr ha)
        have ha' : (bfsPrefix G v T hv hT m)[i] ∈ T.verts := hia ▸ ha
        have hch' : hT.IsChild ⟨v, hv⟩ ⟨(bfsPrefix G v T hv hT m)[i], ha'⟩ ⟨b, hb⟩ := by
          convert hch using 2
        obtain ⟨j, hjN, hjb⟩ :=
          List.mem_iff_getElem.mp ((mem_nbrList G).mpr (T.adj_sub hch'.adj))
        have hjd : j < d := hjN.trans_le ((length_nbrList G _).symm ▸ hd _)
        refine ⟨⟨i, hiL.trans_eq hlen⟩, ⟨j, hjd⟩, (mem_encodeSubtree_iff G d).mpr ⟨hiL, hjN, ?_⟩,
          hiL, hjN, hia, hjb⟩
        exact (mem_treeChildrenList G).mpr ⟨ha', hjb ▸ hb, by convert hch' using 2⟩
      · rintro ⟨i, j, hij, _, _, hia, hjb⟩
        obtain ⟨_, _, hmemc⟩ := (mem_encodeSubtree_iff G d).mp hij
        obtain ⟨huV, hwV, hch⟩ := (mem_treeChildrenList G).mp hmemc
        have hu_eq : (⟨(bfsPrefix G v T hv hT m)[i.val], huV⟩ : T.verts) = ⟨a, ha⟩ :=
          Subtype.ext hia
        have hw_eq :
            (⟨(nbrList G (bfsPrefix G v T hv hT m)[i.val])[j.val], hwV⟩ : T.verts) = ⟨b, hb⟩ :=
          Subtype.ext hjb
        rwa [← hu_eq, ← hw_eq]
    rw [hchar hv₁ hT₁ hcard₁ ha₁ hb₁, hchar hv₂ hT₂ hcard₂ ha₂ hb₂, heq, hbfs]
  refine Subgraph.ext hverts (funext₂ fun x y ↦ propext ?_)
  by_cases hx : x ∈ T₁.verts
  · by_cases hy : y ∈ T₁.verts
    · have hx₂ : x ∈ T₂.verts := hverts ▸ hx
      have hy₂ : y ∈ T₂.verts := hverts ▸ hy
      change T₁.coe.Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ T₂.coe.Adj ⟨x, hx₂⟩ ⟨y, hy₂⟩
      rw [hT₁.adj_iff_isChild_or_isChild (o := ⟨v, hv₁⟩),
        hT₂.adj_iff_isChild_or_isChild (o := ⟨v, hv₂⟩),
        hchild_iff hx hy hx₂ hy₂, hchild_iff hy hx hy₂ hx₂]
    · exact ⟨fun h ↦ (hy h.snd_mem).elim, fun h ↦ (hy (hverts ▸ h.snd_mem)).elim⟩
  · exact ⟨fun h ↦ (hx h.fst_mem).elim, fun h ↦ (hx (hverts ▸ h.fst_mem)).elim⟩

end BfsHelpers

/-- **Rooted subtree binomial upper bound**: on a finite locally finite graph with all degrees at
most `d`, the number of rooted subtrees of order `m ≥ 1` at `v` is at most
`(d * m).choose (m - 1)`. -/
theorem ncard_rootedSubtrees_le_choose {V : Type*} [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (v : V) {d m : ℕ} (hd : ∀ u : V, G.degree u ≤ d) (hm : 1 ≤ m) :
    (G.rootedSubtrees v m).ncard ≤ (d * m).choose (m - 1) := by
  classical
  have _ : Fintype V := Fintype.ofFinite V
  let eV := Fintype.equivFin V
  let _ : LinearOrder V := LinearOrder.lift' eV eV.injective
  have hd' : ∀ u : V, @degree V G u (Subtype.fintype (· ∈ G.neighborSet u)) ≤ d := fun u ↦ by
    convert hd u
  let Target := (Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin m × Fin d)))
  let enc : G.rootedSubtrees v m → Target := fun ⟨T, hT⟩ ↦
    ⟨encodeSubtree G d T hT.1 hT.2.2 hm hT.2.1,
      Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, card_encodeSubtree G hd' T hT.1 hT.2.2 hm hT.2.1⟩⟩
  have hinj : Function.Injective enc := fun ⟨T₁, hT₁⟩ ⟨T₂, hT₂⟩ h ↦
    Subtype.ext (encodeSubtree_inj G hd' hm hT₁.1 hT₁.2.1 hT₁.2.2 hT₂.1 hT₂.2.1 hT₂.2.2
      (congrArg Subtype.val h))
  calc (G.rootedSubtrees v m).ncard
      = Nat.card (G.rootedSubtrees v m) := (Nat.card_coe_set_eq _).symm
    _ ≤ Nat.card Target := Nat.card_le_card_of_injective enc hinj
    _ = Fintype.card Target := Nat.card_eq_fintype_card
    _ = Target.card := Fintype.card_coe Target
    _ = (Fintype.card (Fin m × Fin d)).choose (m - 1) := Finset.card_powersetCard _ _
    _ = (d * m).choose (m - 1) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

private lemma pow_div_factorial_le_exp_pow (k : ℕ) :
    ((k + 1 : ℝ) ^ k / (k.factorial : ℝ)) ≤ (Real.exp 1) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hkfac : (k.factorial : ℝ) ≠ 0 := by positivity
    have hstep : (k + 2 : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) =
        ((k + 1 : ℝ) ^ k / (k.factorial : ℝ)) * (((k + 2 : ℝ) / (k + 1 : ℝ)) ^ (k + 1)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_pow,
        pow_succ' (k + 1 : ℝ) k]; field_simp [hk1, hkfac]
    have hexp_step : ((k + 2 : ℝ) / (k + 1 : ℝ)) ^ (k + 1) ≤ Real.exp 1 := by
      have h1 : (k + 2 : ℝ) / (k + 1 : ℝ) = 1 / (k + 1 : ℝ) + 1 := by field_simp [hk1]; ring
      have h2 : (k + 2 : ℝ) / (k + 1 : ℝ) ≤ Real.exp (1 / (k + 1 : ℝ)) := by
        rw [h1]; exact Real.add_one_le_exp (1 / (k + 1 : ℝ))
      have h3 := pow_le_pow_left₀ (by positivity) h2 (k + 1)
      rw [← Real.exp_natCast_mul] at h3
      have h4 : ((k + 1 : ℕ) : ℝ) * (1 / (k + 1 : ℝ)) = 1 := by push_cast; field_simp [hk1]
      rwa [h4] at h3
    rw [show ((k + 1 : ℕ) : ℝ) + 1 = (k : ℝ) + 2 by push_cast; ring, hstep, pow_succ (Real.exp 1)]
    exact mul_le_mul ih hexp_step (by positivity) (by positivity)

/-- **Rooted subtree exponential upper bound**: on a finite locally finite graph with all degrees
at most `d`, for `1 ≤ m`, the number of rooted subtrees of order `m` at `v` satisfies
`|(G.rootedSubtrees v m)| ≤ (e * d) ^ (m - 1)`. -/
theorem ncard_rootedSubtrees_le_exp_mul_pow {V : Type*} [Finite V] (G : SimpleGraph V)
    [G.LocallyFinite] (v : V) {d m : ℕ} (hd : ∀ u : V, G.degree u ≤ d) (hm : 1 ≤ m) :
    ((G.rootedSubtrees v m).ncard : ℝ) ≤ (Real.exp 1 * (d : ℝ)) ^ (m - 1) := by
  have hchoose : ((G.rootedSubtrees v m).ncard : ℝ) ≤ ((d * m).choose (m - 1) : ℝ) := by
    exact_mod_cast G.ncard_rootedSubtrees_le_choose v hd hm
  have hpow :
      ((d * m).choose (m - 1) : ℝ) ≤ ((d * m : ℕ) : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) :=
    Nat.choose_le_pow_div (m - 1) (d * m)
  have hexp := pow_div_factorial_le_exp_pow (m - 1)
  have hm_eq : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel hm
  rw [hm_eq] at hexp
  calc ((G.rootedSubtrees v m).ncard : ℝ)
      ≤ ((d * m : ℕ) : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ) := hchoose.trans hpow
    _ = ((m : ℝ) ^ (m - 1) / ((m - 1).factorial : ℝ)) * (d : ℝ) ^ (m - 1) := by
        rw [Nat.cast_mul]; ring
    _ ≤ (Real.exp 1) ^ (m - 1) * (d : ℝ) ^ (m - 1) :=
        mul_le_mul_of_nonneg_right hexp (by positivity)
    _ = (Real.exp 1 * (d : ℝ)) ^ (m - 1) := (mul_pow _ _ _).symm

end RootedSubtreeBounds

/-! ### 3. Deterministic `k`-Connectivity Gluing and Edge-Boundary Expansion Criteria -/

section ConnectivityCriteria

/-- **Gluing criterion for `k`-vertex-connectivity**: if `G.induce C₀` is `k`-vertex-connected and
every vertex outside `C₀` has at least `k` neighbors in `C₀`, then `G` is `k`-vertex-connected. -/
theorem isVertexConnected_of_induce_subset {V : Type*} {G : SimpleGraph V} {C₀ : Set V} {k : ℕ}
    (hC₀ : (G.induce C₀).IsVertexConnected k)
    (hdeg : ∀ v ∉ C₀, (k : ℕ∞) ≤ (G.neighborSet v ∩ C₀).encard) :
    G.IsVertexConnected k := by
  rw [isVertexConnected_iff]
  refine ⟨hC₀.add_one_le_card.trans (ENat.card_le_card_of_injective Subtype.val_injective),
    fun s hs ↦ ?_⟩
  let s₀ : Set C₀ := Subtype.val ⁻¹' s
  have hs₀ : s₀.encard < (k : ℕ∞) :=
    (Set.encard_le_encard_of_injOn (Set.mapsTo_preimage Subtype.val s)
      Subtype.val_injective.injOn).trans_lt hs
  have hpre₀ : ((G.induce C₀).induce s₀ᶜ).Preconnected :=
    (isVertexConnected_iff.mp hC₀).2 hs₀
  let φ : (G.induce C₀).induce s₀ᶜ →g G.induce sᶜ :=
    { toFun := fun x ↦ ⟨x.val.val, x.property⟩
      map_rel' := id }
  have hjoin : ∀ u : (sᶜ : Set V),
      ∃ w : (sᶜ : Set V), w.val ∈ C₀ ∧ (G.induce sᶜ).Reachable u w := by
    intro u
    by_cases huC : u.val ∈ C₀
    · exact ⟨u, huC, Reachable.refl u⟩
    · have hlt : s.encard < (G.neighborSet u.val ∩ C₀).encard := hs.trans_le (hdeg u.val huC)
      have hnsub : ¬ (G.neighborSet u.val ∩ C₀ ⊆ s) := fun hsub ↦
        hlt.not_ge (Set.encard_le_encard hsub)
      obtain ⟨w, ⟨hwN, hwC⟩, hws⟩ := Set.not_subset.mp hnsub
      exact ⟨⟨w, hws⟩, hwC, (show (G.induce sᶜ).Adj u ⟨w, hws⟩ from hwN).reachable⟩
  intro u v
  obtain ⟨u', hu'C, huu'⟩ := hjoin u
  obtain ⟨v', hv'C, hvv'⟩ := hjoin v
  have hu'v' : (G.induce sᶜ).Reachable u' v' :=
    (hpre₀ ⟨⟨u'.val, hu'C⟩, u'.property⟩ ⟨⟨v'.val, hv'C⟩, v'.property⟩).map φ
  exact huu'.trans (hu'v'.trans hvv'.symm)

/-- **Expansion criterion for `k`-vertex-connectivity**: a finite `d`-regular graph satisfying a
global edge-expansion bound `c * |U|` for `2 * |U| ≤ |V|` and a local near-regular expansion bound
`(1 - ε) * d * |U|` for `|U| ≤ L` (with `ε < 1/2`, `0 < c`, `3 * k ≤ d`, `k * d < c * L`, and
`2 * k < |V|`) is `k`-vertex-connected. -/
theorem isVertexConnected_of_edgeBoundary_expansion {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] {d k : ℕ} (hd : G.IsRegularOfDegree d) {ε c L : ℝ}
    (hε : ε < 1 / 2) (hc : 0 < c)
    (hglob : ∀ U : Set V, U.Finite → 2 * U.ncard ≤ Fintype.card V →
      c * (U.ncard : ℝ) ≤ ((G.edgeBoundarySet U).ncard : ℝ))
    (hloc : ∀ U : Set V, U.Finite → (U.ncard : ℝ) ≤ L →
      (1 - ε) * (d : ℝ) * (U.ncard : ℝ) ≤ ((G.edgeBoundarySet U).ncard : ℝ))
    (hkd : 3 * k ≤ d) (hkL : (k : ℝ) * (d : ℝ) < c * L) (hkn : 2 * k < Fintype.card V) :
    G.IsVertexConnected k := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    have _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    exact isVertexConnected_zero.mpr inferInstance
  have hkpos : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
  rw [isVertexConnected_iff]
  refine ⟨?_, fun s hs ↦ ?_⟩
  · rw [ENat.card_eq_coe_fintype_card]
    exact_mod_cast (by omega : k + 1 ≤ Fintype.card V)
  have hscard : s.ncard < k := by
    rw [← (Set.toFinite s).cast_ncard_eq] at hs; exact_mod_cast hs
  by_contra hnot
  rw [SimpleGraph.Preconnected] at hnot
  push Not at hnot
  obtain ⟨x, y, hxy⟩ := hnot
  let A : Set V := {u : V | ∃ hu : u ∉ s, (G.induce sᶜ).Reachable x ⟨u, hu⟩}
  let B : Set V := sᶜ \ A
  have hAsub : A ⊆ sᶜ := fun _ ⟨hu, _⟩ ↦ hu
  have hno_edge : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b := fun a ⟨ha, hra⟩ b ⟨hb, hnb⟩ hadj ↦
    hnb ⟨hb, hra.trans (show (G.induce sᶜ).Adj ⟨a, ha⟩ ⟨b, hb⟩ from hadj).reachable⟩
  let U : Set V := if A.ncard ≤ B.ncard then A else B
  let U' : Set V := if A.ncard ≤ B.ncard then B else A
  have hU_pos : 0 < U.ncard := (Set.ncard_pos (Set.toFinite U)).mpr <| by
    dsimp only [U]; split_ifs
    · exact ⟨x.val, x.property, Reachable.refl x⟩
    · exact ⟨y.val, y.property, fun ⟨_, hr⟩ ↦ hxy hr⟩
  have hU_sub : U ⊆ sᶜ := by dsimp only [U]; split_ifs <;> [exact hAsub; exact Set.sdiff_subset]
  have hUU'_disj : Disjoint U U' := by
    dsimp only [U, U']; split_ifs <;>
      [exact disjoint_sdiff_self_right; exact disjoint_sdiff_self_right.symm]
  have hUU'_union : U ∪ U' = sᶜ := by
    dsimp only [U, U']; split_ifs
    · exact Set.union_sdiff_cancel hAsub
    · exact (Set.union_comm B A).trans (Set.union_sdiff_cancel hAsub)
  have hU_no_edge : ∀ u ∈ U, ∀ w ∈ U', ¬G.Adj u w := by
    dsimp only [U, U']; split_ifs
    · exact hno_edge
    · exact fun u hu w hw hadj ↦ hno_edge w hw u hu hadj.symm
  have h2U : 2 * U.ncard ≤ Fintype.card V := by
    have hle : U.ncard ≤ U'.ncard := by dsimp only [U, U']; split_ifs with h <;> omega
    have hsum : U.ncard + U'.ncard = (sᶜ : Set V).ncard := by
      rw [← Set.ncard_union_eq hUU'_disj (Set.toFinite U) (Set.toFinite U'), hUU'_union]
    have hcompl : (sᶜ : Set V).ncard ≤ Fintype.card V := by
      rw [Fintype.card_eq_nat_card, ← Set.ncard_univ V]
      exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    omega
  have hbd_cross_s : ∀ e ∈ G.edgeBoundarySet U, ∃ u ∈ U, ∃ w ∈ s, e = s(u, w) := by
    intro e he; refine Sym2.ind (fun a b hmem ↦ ?_) e he
    rw [mem_edgeBoundarySet_mk] at hmem
    have hstep : ∀ {u w : V}, G.Adj u w → u ∈ U → w ∉ U → w ∈ s := by
      intro u w hadj hu hw
      by_contra hws
      rcases (hUU'_union.symm ▸ hws : w ∈ U ∪ U') with hwU | hwU'
      · exact hw hwU
      · exact hU_no_edge u hu w hwU' hadj
    rcases hmem with ⟨hadj, ⟨ha, hb⟩ | ⟨hb, ha⟩⟩
    · exact ⟨a, ha, b, hstep hadj ha hb, rfl⟩
    · exact ⟨b, hb, a, hstep hadj.symm hb ha, Sym2.eq_swap⟩
  have hbd_sub_s : G.edgeBoundarySet U ⊆ G.edgeBoundarySet s := fun e he ↦ by
    obtain ⟨u, hu, w, hw, rfl⟩ := hbd_cross_s e he
    exact (G.mem_edgeBoundarySet_mk s u w).mpr ⟨G.mem_edgeSet.mp he.1, Or.inr ⟨hw, hU_sub hu⟩⟩
  have hbd_le_d_s : (G.edgeBoundarySet U).ncard ≤ d * s.ncard :=
    (Set.ncard_le_ncard hbd_sub_s (G.finite_edgeBoundarySet_of_finite (Set.toFinite s))).trans
      (G.ncard_edgeBoundarySet_le_mul_degree (fun v ↦ (hd.degree_eq v).le) (Set.toFinite s))
  have hbd_le_U_s : (G.edgeBoundarySet U).ncard ≤ U.ncard * s.ncard := by
    let P : Finset (Sym2 V) :=
      ((Set.toFinite U).toFinset ×ˢ (Set.toFinite s).toFinset).image fun p ↦ s(p.1, p.2)
    have hsubP : G.edgeBoundarySet U ⊆ (P : Set (Sym2 V)) := fun e he ↦ by
      obtain ⟨u, hu, w, hw, rfl⟩ := hbd_cross_s e he
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(u, w), Finset.mem_product.mpr
        ⟨(Set.Finite.mem_toFinset _).mpr hu, (Set.Finite.mem_toFinset _).mpr hw⟩, rfl⟩)
    calc (G.edgeBoundarySet U).ncard
        ≤ (P : Set (Sym2 V)).ncard := Set.ncard_le_ncard hsubP (Finset.finite_toSet P)
      _ = P.card := Set.ncard_coe_finset P
      _ ≤ ((Set.toFinite U).toFinset ×ˢ (Set.toFinite s).toFinset).card := Finset.card_image_le
      _ = U.ncard * s.ncard := by
          rw [Finset.card_product, ← Set.ncard_eq_toFinset_card U (Set.toFinite U),
            ← Set.ncard_eq_toFinset_card s (Set.toFinite s)]
  have hU_le_L : (U.ncard : ℝ) ≤ L := by
    have h1 := hglob U (Set.toFinite U) h2U
    have h2 : ((G.edgeBoundarySet U).ncard : ℝ) ≤ (d : ℝ) * (k : ℝ) := by
      exact_mod_cast hbd_le_d_s.trans (Nat.mul_le_mul_left d hscard.le)
    have h3 : c * (U.ncard : ℝ) < c * L :=
      lt_of_le_of_lt (h1.trans h2) (by simpa [mul_comm] using hkL)
    exact (mul_lt_mul_iff_right₀ hc).mp h3 |>.le
  have hloc_U := hloc U (Set.toFinite U) hU_le_L
  have hU_prod : ((G.edgeBoundarySet U).ncard : ℝ) ≤ (U.ncard : ℝ) * (s.ncard : ℝ) := by
    exact_mod_cast hbd_le_U_s
  have hU_pos_r : (0 : ℝ) < (U.ncard : ℝ) := by exact_mod_cast hU_pos
  have hcut : (1 - ε) * (d : ℝ) ≤ (s.ncard : ℝ) :=
    le_of_mul_le_mul_right (by linarith [hloc_U, hU_prod]) hU_pos_r
  have hs_lt_k : (s.ncard : ℝ) < (k : ℝ) := by exact_mod_cast hscard
  have hkd_r : 3 * (k : ℝ) ≤ (d : ℝ) := by exact_mod_cast hkd
  have hk_pos_r : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hkpos
  have hhalf_d : (1 / 2 : ℝ) * (d : ℝ) < (1 - ε) * (d : ℝ) :=
    mul_lt_mul_of_pos_right (by linarith) (by linarith)
  linarith

end ConnectivityCriteria

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Exact classification of `2`-vertex rooted subtrees of `K₃` rooted at `0`. -/
theorem rootedSubtrees_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).rootedSubtrees 0 2 =
      {(⊤ : SimpleGraph (Fin 3)).subgraphOfAdj (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1),
       (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj
         (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)} := by
  ext T
  simp only [mem_rootedSubtrees, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h0, hcard, hT⟩
    obtain ⟨a, b, hab, hverts⟩ := Set.ncard_eq_two.mp hcard
    have h0ab : (0 : Fin 3) = a ∨ (0 : Fin 3) = b := by simpa [hverts] using h0
    have exists_ne_vert : ∃ x : Fin 3, x ≠ 0 ∧ T.verts = {0, x} := by
      rcases h0ab with rfl | rfl
      · exact ⟨b, hab.symm, hverts⟩
      · exact ⟨a, hab, hverts.trans (Set.pair_comm a 0)⟩
    obtain ⟨x, hx0, hxverts⟩ := exists_ne_vert
    have hxT : x ∈ T.verts := hxverts ▸ Set.mem_insert_of_mem 0 (Set.mem_singleton x)
    have hadj : T.Adj 0 x := by
      obtain ⟨p⟩ := hT.connected ⟨0, h0⟩ ⟨x, hxT⟩
      cases p with
      | nil => exact (hx0 rfl).elim
      | @cons _ w _ h0w _ =>
        rcases (hxverts ▸ w.property : w.val ∈ ({0, x} : Set (Fin 3))) with hw0 | rfl
        · exact ((T.coe.ne_of_adj h0w) (Subtype.ext hw0.symm)).elim
        · exact h0w
    have hTeq : ∀ {z : Fin 3} (hzverts : T.verts = {0, z}) (hTz : T.Adj 0 z)
        (hGz : (⊤ : SimpleGraph (Fin 3)).Adj 0 z),
        T = (⊤ : SimpleGraph (Fin 3)).subgraphOfAdj hGz := by
      intro z hzverts hTz _
      refine Subgraph.ext hzverts (funext₂ fun u v ↦ propext ?_)
      simp only [subgraphOfAdj_adj, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk]
      constructor
      · intro huv
        have hu : u = 0 ∨ u = z := by simpa [hzverts] using huv.fst_mem
        have hv : v = 0 ∨ v = z := by simpa [hzverts] using huv.snd_mem
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
          first | exact (huv.ne rfl).elim | exact Or.inl ⟨rfl, rfl⟩ | exact Or.inr ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [exact hTz; exact hTz.symm]
    fin_cases x
    · exact (hx0 rfl).elim
    · exact Or.inl (hTeq hxverts hadj (by decide))
    · exact Or.inr (hTeq hxverts hadj (by decide))
  · rintro (rfl | rfl) <;>
      exact ⟨by simp, by rw [subgraphOfAdj_verts, Set.ncard_pair (by decide)],
        IsTree.coe_subgraphOfAdj _⟩

/-- Concrete cardinality witness: `(⊤ : SimpleGraph (Fin 3)).rootedSubtrees 0 2` has `ncard = 2`. -/
theorem ncard_rootedSubtrees_top_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).rootedSubtrees 0 2).ncard = 2 := by
  rw [rootedSubtrees_top_fin_three, Set.ncard_pair]
  intro heq
  have h1 : (1 : Fin 3) ∈ ((⊤ : SimpleGraph (Fin 3)).subgraphOfAdj
      (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)).verts := by simp
  rw [heq] at h1; simp at h1

/-- Concrete exponential-bound witness on `K₃`: `ncard = 2 ≤ (2 * Real.exp 1) ^ 1`. -/
theorem ncard_rootedSubtrees_top_fin_three_le_exp :
    (((⊤ : SimpleGraph (Fin 3)).rootedSubtrees 0 2).ncard : ℝ) ≤ (2 * Real.exp 1) ^ 1 := by
  have h := (⊤ : SimpleGraph (Fin 3)).ncard_rootedSubtrees_le_exp_mul_pow (0 : Fin 3)
    (d := 2) (m := 2) (fun u ↦ by simp) (by decide)
  simpa [mul_comm] using h

/-- Concrete `Fin 4` positive witness graph for `2`-connectivity gluing: `K₃` on `{0, 1, 2}`
plus vertex `3` adjacent to `0` and `1` (degree `2`). -/
def k3PlusDegTwoGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(3, 0), s(3, 1)}

/-- Definitional expansion of `SimpleGraph.k3PlusDegTwoGraph`. -/
theorem k3PlusDegTwoGraph_def :
    k3PlusDegTwoGraph = SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(3, 0), s(3, 1)} := rfl

/-- Decidability of adjacency in `SimpleGraph.k3PlusDegTwoGraph`. -/
instance instDecidableRelK3PlusDegTwoGraph : DecidableRel k3PlusDegTwoGraph.Adj := fun _ _ ↦ by
  rw [k3PlusDegTwoGraph_def, fromEdgeSet_adj]; infer_instance

/-- Positive witness for `SimpleGraph.isVertexConnected_of_induce_subset`: `k3PlusDegTwoGraph`
is `2`-vertex-connected, obtained by gluing `3` (with `2` neighbors in `{0, 1, 2}`) to the
`2`-vertex-connected triangle `K₃`. -/
theorem isVertexConnected_k3PlusDegTwoGraph_two : k3PlusDegTwoGraph.IsVertexConnected 2 := by
  let C₀ : Set (Fin 4) := {0, 1, 2}
  have hC₀_iso : k3PlusDegTwoGraph.induce C₀ ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x.val, by rcases hx with rfl | rfl | rfl <;> decide⟩
      invFun := fun i ↦ ⟨⟨i.val, by omega⟩, by fin_cases i <;> simp [C₀]⟩
      left_inv := fun _ ↦ Subtype.ext (Fin.ext rfl)
      right_inv := fun _ ↦ Fin.ext rfl
      map_rel_iff' := by
        rintro ⟨a, ha⟩ ⟨b, hb⟩
        rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;> decide }
  have hC₀_conn : (k3PlusDegTwoGraph.induce C₀).IsVertexConnected 2 :=
    hC₀_iso.isVertexConnected_iff.mp (isVertexConnected_top_iff.mpr (by
      rw [ENat.card_eq_coe_fintype_card, Fintype.card_fin]; norm_num))
  refine isVertexConnected_of_induce_subset hC₀_conn fun v hv ↦ ?_
  have hv3 : v = 3 := by fin_cases v <;> simp [C₀] at hv ⊢
  subst hv3
  have hsub : ({0, 1} : Set (Fin 4)) ⊆ k3PlusDegTwoGraph.neighborSet 3 ∩ C₀ := by
    rintro x (rfl | rfl) <;> exact ⟨by decide, by simp [C₀]⟩
  calc ((2 : ℕ) : ℕ∞) = ({0, 1} : Set (Fin 4)).encard := (Set.encard_pair (by decide)).symm
    _ ≤ (k3PlusDegTwoGraph.neighborSet 3 ∩ C₀).encard := Set.encard_le_encard hsub

/-- Concrete `Fin 4` negative witness graph: `K₃` on `{0, 1, 2}` plus vertex `3` adjacent only to
`0` (degree `1`). -/
def k3PlusDegOneGraph : SimpleGraph (Fin 4) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(3, 0)}

/-- Definitional expansion of `SimpleGraph.k3PlusDegOneGraph`. -/
theorem k3PlusDegOneGraph_def :
    k3PlusDegOneGraph = SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(1, 2), s(3, 0)} := rfl

/-- Decidability of adjacency in `SimpleGraph.k3PlusDegOneGraph`. -/
instance instDecidableRelK3PlusDegOneGraph : DecidableRel k3PlusDegOneGraph.Adj := fun _ _ ↦ by
  rw [k3PlusDegOneGraph_def, fromEdgeSet_adj]; infer_instance

/-- Negative sharpness witness for `SimpleGraph.isVertexConnected_of_induce_subset`: in
`k3PlusDegOneGraph`, the induced subgraph on `{0, 1, 2}` is `2`-vertex-connected, yet vertex `3`
has only `1 < 2` neighbor in `{0, 1, 2}`, and `k3PlusDegOneGraph` is not `2`-vertex-connected. -/
theorem not_isVertexConnected_k3PlusDegOneGraph_two :
    ¬k3PlusDegOneGraph.IsVertexConnected 2 := by
  intro h
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp (h.isVertexReachable 3 1)
    (s := {0}) (by simp) (by decide) (by decide)
  cases p with
  | @cons _ w _ h3w q =>
    have hw : w = 0 := by
      fin_cases w
      · rfl
      all_goals exact absurd h3w (by decide)
    subst hw; exact hp 0 (List.mem_cons_of_mem 3 q.start_mem_support) rfl

/-- Joint-hypothesis witness for `SimpleGraph.isVertexConnected_of_edgeBoundary_expansion`:
`K₇` (`⊤ : SimpleGraph (Fin 7)`, `6`-regular) satisfies all hypotheses for `k = 2`,
`ε = 1 / 3`, `c = 4`, and `L = 7 / 2`, hence is `2`-vertex-connected. -/
theorem isVertexConnected_top_fin_seven_via_expansion :
    (⊤ : SimpleGraph (Fin 7)).IsVertexConnected 2 := by
  have hbd : ∀ U : Set (Fin 7),
      ((⊤ : SimpleGraph (Fin 7)).edgeBoundarySet U).ncard = U.ncard * (7 - U.ncard) := by
    intro U
    let B : Finset (Fin 7 × Fin 7) := (Set.toFinite U).toFinset ×ˢ (Set.toFinite Uᶜ).toFinset
    let P : Finset (Sym2 (Fin 7)) := B.image fun p ↦ s(p.1, p.2)
    have hP : (⊤ : SimpleGraph (Fin 7)).edgeBoundarySet U = (P : Set (Sym2 (Fin 7))) := by
      ext e; refine Sym2.ind (fun u v ↦ ?_) e; rw [mem_edgeBoundarySet_mk, top_adj]
      simp only [P, B, Finset.mem_coe, Finset.mem_image, Finset.mem_product,
        Set.Finite.mem_toFinset, Set.mem_compl_iff, Prod.exists]
      constructor
      · rintro ⟨_, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
        · exact ⟨u, v, ⟨hu, hv⟩, rfl⟩
        · exact ⟨v, u, ⟨hv, hu⟩, Sym2.eq_swap⟩
      · rintro ⟨a, b, ⟨ha, hb⟩, heq⟩
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨fun h ↦ hb (h ▸ ha), Or.inl ⟨ha, hb⟩⟩
        · exact ⟨fun h ↦ hb (h.symm ▸ ha), Or.inr ⟨ha, hb⟩⟩
    have hinj : Set.InjOn (fun p : Fin 7 × Fin 7 ↦ s(p.1, p.2)) (B : Set (Fin 7 × Fin 7)) := by
      rintro ⟨a₁, b₁⟩ h₁ ⟨a₂, b₂⟩ h₂ heq
      simp only [B, Finset.mem_coe, Finset.mem_product, Set.Finite.mem_toFinset,
        Set.mem_compl_iff] at h₁ h₂
      rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rfl
      · exact (h₁.2 h₂.1).elim
    rw [hP, Set.ncard_coe_finset, Finset.card_image_of_injOn hinj, Finset.card_product,
      ← Set.ncard_eq_toFinset_card U (Set.toFinite U),
      ← Set.ncard_eq_toFinset_card Uᶜ (Set.toFinite Uᶜ)]
    have hsum : U.ncard + Uᶜ.ncard = 7 := by
      rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite U) (Set.toFinite Uᶜ),
        Set.union_compl_self, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]
    rw [show Uᶜ.ncard = 7 - U.ncard by omega]
  have h4 : ∀ n : ℕ, n ≤ 3 → 4 * n ≤ n * (7 - n) := fun n hn ↦ by
    have := Nat.mul_le_mul_left n (by omega : 4 ≤ 7 - n); omega
  refine isVertexConnected_of_edgeBoundary_expansion (d := 6) (k := 2)
    (by simpa using IsRegularOfDegree.top (V := Fin 7))
    (ε := 1 / 3) (c := 4) (L := 7 / 2) (by norm_num) (by norm_num)
    ?_ ?_ (by decide) (by norm_num) (by decide)
  · intro U _ hU; rw [Fintype.card_fin] at hU; rw [hbd U]
    exact_mod_cast h4 U.ncard (by omega)
  · intro U _ hU
    have hU3 : U.ncard ≤ 3 := by
      by_contra! hgt
      have hgt_r : (4 : ℝ) ≤ (U.ncard : ℝ) := by exact_mod_cast (by omega : 4 ≤ U.ncard)
      linarith
    rw [hbd U]
    have hle : (4 : ℝ) * (U.ncard : ℝ) ≤ ((U.ncard * (7 - U.ncard) : ℕ) : ℝ) := by
      exact_mod_cast h4 U.ncard hU3
    linarith

end Witnesses

end SimpleGraph
