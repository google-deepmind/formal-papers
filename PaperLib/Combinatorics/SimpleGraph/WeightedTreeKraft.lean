module

public import PaperLib.Combinatorics.SimpleGraph.RootedTreeAut
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Weighted Trees, Path Products, Kraft's Inequality, and Prefix Trees

This module develops multiplicative edge-weight products along walks and rooted trees, proves the
weighted Kraft inequality and its classical $q$-ary specialization on finite rooted trees, provides
a height-graded unique-parent tree constructor together with its instantiation on finite
prefix-closed word sets, and records concrete witnesses and sharpness counterexamples.

1. **Multiplicative walk products (`SimpleGraph.Walk.edgeProd`)**:
   product of directed step weights `p x y` along `w : G.Walk u v`, with `nil`, `cons`, `append`,
   `concat`, `copy`, constant-weight, reversal, and real nonnegativity lemmas.
2. **Rooted leaves and leaf finsets (`SimpleGraph.IsTree.leavesFinset`,
   `SimpleGraph.IsTree.sectorLeavesFinset`)**:
   characterizations of `SimpleGraph.IsTree.IsLeaf` via `children`, `childrenFinset`, and
   singleton `sector`, finset membership API, and nonemptiness on finite trees.
3. **Root-to-vertex path weights (`SimpleGraph.IsTree.pathWeight`)**:
   `hG.pathWeight o p u = (hG.uniquePath o u).edgeProd p`, root normalization, one-step child
   recursion, ancestor multiplicativity, nonnegativity under child-nonnegative weights, and
   constant-weight power reduction.
4. **Weighted and $q$-ary Kraft inequalities
   (`SimpleGraph.IsTree.sum_leavesFinset_pathWeight_le_one`,
   `SimpleGraph.IsTree.sum_leavesFinset_inv_pow_le_one`)**:
   inductive subtree bound `sum_sectorLeavesFinset_pathWeight_le` over sectors, weighted Kraft's
   inequality under nonnegative child weights summing to at most `1` at every vertex, and the
   classical $q$-ary Kraft inequality.
5. **Height-graded unique-parent trees and finite prefix trees
   (`SimpleGraph.isTree_of_height_unique_parent`, `SimpleGraph.prefixTreeGraph`)**:
   general tree criterion from height-grading and unique lower neighbors, exact depth and child
   characterizations, and prefix trees on finite prefix-closed sets of words over an arbitrary root
   prefix, including letter-based path-weight factorizations and word-level Kraft inequalities.
6. **Witnesses and sharpness counterexamples**:
   positive witnesses on `pathGraph 3` and a binary variable-depth prefix tree, and sharpness
   counterexamples showing failure of `≤ 1` when either the child-sum bound `≤ 1` or the
   nonnegativity hypothesis is dropped.

## Main declarations

- `SimpleGraph.Walk.edgeProd`, `SimpleGraph.walk_edgeProd_nil`, `SimpleGraph.walk_edgeProd_cons`,
  `SimpleGraph.walk_edgeProd_append`, `SimpleGraph.walk_edgeProd_concat`,
  `SimpleGraph.walk_edgeProd_const`, `SimpleGraph.walk_edgeProd_nonneg`.
- `SimpleGraph.IsTree.isLeaf_iff_children_eq_empty`,
  `SimpleGraph.IsTree.isLeaf_iff_childrenFinset_eq_empty`,
  `SimpleGraph.IsTree.isLeaf_iff_sector_eq_singleton`, `SimpleGraph.IsTree.leavesFinset`,
  `SimpleGraph.IsTree.mem_leavesFinset_iff`, `SimpleGraph.IsTree.leavesFinset_nonempty`,
  `SimpleGraph.IsTree.sectorLeavesFinset`.
- `SimpleGraph.IsTree.pathWeight`, `SimpleGraph.IsTree.pathWeight_def`,
  `SimpleGraph.IsTree.pathWeight_root`, `SimpleGraph.IsTree.pathWeight_of_isChild`,
  `SimpleGraph.IsTree.pathWeight_append_of_isAncestor`, `SimpleGraph.IsTree.pathWeight_nonneg`,
  `SimpleGraph.IsTree.pathWeight_const`.
- `SimpleGraph.IsTree.sum_sectorLeavesFinset_pathWeight_le`,
  `SimpleGraph.IsTree.sum_leavesFinset_pathWeight_le_one`,
  `SimpleGraph.IsTree.sum_leavesFinset_inv_pow_le_one`.
- `SimpleGraph.isTree_of_height_unique_parent`,
  `SimpleGraph.vertexLength_of_height_unique_parent`,
  `SimpleGraph.isChild_of_height_unique_parent`.
- `SimpleGraph.prefixTreeGraph`, `SimpleGraph.prefixTreeGraph_adj`,
  `SimpleGraph.isTree_prefixTreeGraph`, `SimpleGraph.isChild_prefixTreeGraph_iff`,
  `SimpleGraph.isLeaf_prefixTreeGraph_iff`, `SimpleGraph.vertexLength_prefixTreeGraph`,
  `SimpleGraph.pathWeight_prefixTreeGraph_eq_prod`,
  `SimpleGraph.sum_leavesFinset_prefixTreeGraph_letter_le_one`,
  `SimpleGraph.sum_leavesFinset_prefixTreeGraph_inv_pow_le_one`.
- `SimpleGraph.kraft_witness_pathGraph_three`, `SimpleGraph.kraft_witness_prefixTree_binary`,
  `SimpleGraph.kraft_sharp_sum_gt_one_pathGraph_two`,
  `SimpleGraph.kraft_sharp_neg_weight_pathGraph_three`,
  `SimpleGraph.kraft_sharp_single_neg_branch`.

## References

* André Hisatsuga, Griffin Johnston, Rafael Miyazaki, *A base-$8$ upper bound for planar peeling
  sequences*, arXiv:2609.13122 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### Multiplicative Walk Products -/

section WalkEdgeProd

/-- Product of directed step weights `p x y` along a walk `w : G.Walk u v`. -/
def Walk.edgeProd {V α : Type*} [CommMonoid α] {G : SimpleGraph V} (p : V → V → α) :
    ∀ {u v : V}, G.Walk u v → α
  | _, _, .nil => 1
  | x, _, .cons (v := y) _ w => p x y * w.edgeProd p

@[simp]
theorem walk_edgeProd_nil {V α : Type*} [CommMonoid α] {G : SimpleGraph V} (p : V → V → α)
    (u : V) : (Walk.nil : G.Walk u u).edgeProd p = 1 :=
  rfl

@[simp]
theorem walk_edgeProd_cons {V α : Type*} [CommMonoid α] {G : SimpleGraph V} (p : V → V → α)
    {u v z : V} (h : G.Adj u v) (w : G.Walk v z) :
    (Walk.cons h w).edgeProd p = p u v * w.edgeProd p :=
  rfl

@[simp]
theorem walk_edgeProd_append {V α : Type*} [CommMonoid α] {G : SimpleGraph V} (p : V → V → α)
    {u v z : V} (w₁ : G.Walk u v) (w₂ : G.Walk v z) :
    (w₁.append w₂).edgeProd p = w₁.edgeProd p * w₂.edgeProd p := by
  induction w₁ with
  | nil => simp
  | cons hadj tail ih => simp [ih, mul_assoc]

@[simp]
theorem walk_edgeProd_concat {V α : Type*} [CommMonoid α] {G : SimpleGraph V} (p : V → V → α)
    {u v z : V} (w : G.Walk u v) (h : G.Adj v z) :
    (w.concat h).edgeProd p = w.edgeProd p * p v z := by
  rw [Walk.concat_eq_append, walk_edgeProd_append, walk_edgeProd_cons, walk_edgeProd_nil, mul_one]

@[simp]
theorem walk_edgeProd_copy {V α : Type*} [CommMonoid α] {G : SimpleGraph V} (p : V → V → α)
    {u v u' v' : V} (w : G.Walk u v) (hu : u = u') (hv : v = v') :
    (w.copy hu hv).edgeProd p = w.edgeProd p := by
  subst hu hv
  rfl

/-- Along any walk, the edge product of a constant weight `c` is `c ^ w.length`. -/
theorem walk_edgeProd_const {V α : Type*} [CommMonoid α] {G : SimpleGraph V} (c : α) :
    ∀ {u v : V} (w : G.Walk u v), (w.edgeProd fun _ _ ↦ c) = c ^ w.length
  | _, _, .nil => by simp
  | _, _, .cons _ w => by simp [walk_edgeProd_const c w, pow_succ']

/-- Reversing a walk preserves its edge product when the weight function is symmetric. -/
theorem walk_edgeProd_reverse {V α : Type*} [CommMonoid α] {G : SimpleGraph V} {p : V → V → α}
    (hp : ∀ x y, p x y = p y x) :
    ∀ {u v : V} (w : G.Walk u v), w.reverse.edgeProd p = w.edgeProd p
  | _, _, .nil => by simp
  | _, _, .cons hadj w => by
    simp [Walk.reverse_cons, walk_edgeProd_reverse hp w, hp, mul_comm]

/-- A real-valued edge product along a walk is nonnegative whenever all edge weights are
nonnegative on edges of `G`. -/
theorem walk_edgeProd_nonneg {V : Type*} {G : SimpleGraph V} {p : V → V → ℝ}
    (hp : ∀ ⦃x y : V⦄, G.Adj x y → 0 ≤ p x y) {u v : V} (w : G.Walk u v) :
    0 ≤ w.edgeProd p := by
  induction w with
  | nil => simp
  | cons hadj tail ih => exact mul_nonneg (hp hadj) ih

end WalkEdgeProd

/-! ### Rooted Leaves and Path Weights -/

section LeavesAndPathWeight

variable {V : Type*} {G : SimpleGraph V}

theorem IsTree.isLeaf_iff_children_eq_empty (hG : G.IsTree) (o v : V) :
    hG.IsLeaf o v ↔ hG.children o v = ∅ := by
  simp [IsTree.isLeaf_iff, Set.eq_empty_iff_forall_notMem]

theorem IsTree.isLeaf_iff_childrenFinset_eq_empty (hG : G.IsTree) [G.LocallyFinite] (o v : V) :
    hG.IsLeaf o v ↔ hG.childrenFinset o v = ∅ := by
  simp [IsTree.isLeaf_iff, Finset.eq_empty_iff_forall_notMem]

theorem IsTree.isLeaf_iff_sector_eq_singleton (hG : G.IsTree) (o v : V) :
    hG.IsLeaf o v ↔ hG.sector o v = {v} := by
  constructor
  · intro hv
    rw [hG.sector_eq_insert_biUnion_children, (hG.isLeaf_iff_children_eq_empty o v).mp hv]
    simp
  · intro hs
    rw [IsTree.isLeaf_iff]
    intro w hw
    have hmem : w ∈ hG.sector o v := hw.isAncestor
    rw [hs, Set.mem_singleton_iff] at hmem
    exact hw.ne hmem.symm

/-- The finset of leaves of a finite rooted tree `(G, o)`. -/
noncomputable def IsTree.leavesFinset (hG : G.IsTree) [Fintype V] [DecidableEq V] (o : V) :
    Finset V :=
  Finset.univ \ (Finset.univ.erase o).image (hG.treeParent o)

theorem IsTree.leavesFinset_def (hG : G.IsTree) [Fintype V] [DecidableEq V] (o : V) :
    hG.leavesFinset o = Finset.univ \ (Finset.univ.erase o).image (hG.treeParent o) :=
  rfl

@[simp, grind =]
theorem IsTree.mem_leavesFinset_iff (hG : G.IsTree) [Fintype V] [DecidableEq V] {o v : V} :
    v ∈ hG.leavesFinset o ↔ hG.IsLeaf o v := by
  simp only [IsTree.leavesFinset_def, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_image, Finset.mem_erase, ne_eq, and_true, not_exists, not_and, IsTree.isLeaf_iff]
  constructor
  · intro hv w hvw
    exact hv w hvw.ne_root (hG.isAncestor_treeParent_of_isChild hvw)
  · intro hv w hw hpar
    exact hv w ((hG.treeParent_eq_iff hw).mp hpar)

/-- Every finite rooted tree has at least one leaf. -/
theorem IsTree.leavesFinset_nonempty (hG : G.IsTree) [Fintype V] [DecidableEq V] (o : V) :
    (hG.leavesFinset o).Nonempty := by
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ (G.vertexLength o) ⟨o, Finset.mem_univ o⟩
  refine ⟨v, hG.mem_leavesFinset_iff.mpr (hG.isLeaf_iff.mpr fun w hvw ↦ ?_)⟩
  have hle := hv w (Finset.mem_univ w)
  have hlen := hvw.vertexLength_eq
  omega

/-- The finset of leaves lying in the rooted sector `hG.sector o v`. -/
noncomputable def IsTree.sectorLeavesFinset (hG : G.IsTree) [Fintype V] [DecidableEq V]
    (o v : V) : Finset V := by
  classical
  exact (hG.leavesFinset o).filter (· ∈ hG.sector o v)

@[simp, grind =]
theorem IsTree.mem_sectorLeavesFinset_iff (hG : G.IsTree) [Fintype V] [DecidableEq V]
    {o v u : V} :
    u ∈ hG.sectorLeavesFinset o v ↔ hG.IsLeaf o u ∧ hG.IsAncestor o v u := by
  classical
  simp [IsTree.sectorLeavesFinset]

@[simp]
theorem IsTree.sectorLeavesFinset_root (hG : G.IsTree) [Fintype V] [DecidableEq V] (o : V) :
    hG.sectorLeavesFinset o o = hG.leavesFinset o := by
  ext u
  simp

/-- The multiplicative path weight from root `o` to vertex `u` along `hG.uniquePath o u`. -/
noncomputable def IsTree.pathWeight (hG : G.IsTree) (o : V) (p : V → V → ℝ) (u : V) : ℝ :=
  (hG.uniquePath o u).edgeProd p

theorem IsTree.pathWeight_def (hG : G.IsTree) (o : V) (p : V → V → ℝ) (u : V) :
    hG.pathWeight o p u = (hG.uniquePath o u).edgeProd p :=
  rfl

@[simp, grind =]
theorem IsTree.pathWeight_root (hG : G.IsTree) (o : V) (p : V → V → ℝ) :
    hG.pathWeight o p o = 1 := by
  simp [IsTree.pathWeight_def]

/-- One-step recursion for `IsTree.pathWeight` along a parent-to-child edge. -/
theorem IsTree.pathWeight_of_isChild (hG : G.IsTree) (o : V) (p : V → V → ℝ) {v w : V}
    (h : hG.IsChild o v w) :
    hG.pathWeight o p w = hG.pathWeight o p v * p v w := by
  have hconcat : hG.uniquePath o w = (hG.uniquePath o v).concat h.adj :=
    hG.isAcyclic.path_concat (hG.uniquePath_isPath o v) (hG.uniquePath_isPath o w)
      h.adj h.isAncestor
  rw [IsTree.pathWeight_def, IsTree.pathWeight_def, hconcat, walk_edgeProd_concat]

/-- Multiplicative splitting of `IsTree.pathWeight` at any ancestor vertex. -/
theorem IsTree.pathWeight_append_of_isAncestor (hG : G.IsTree) (o : V) (p : V → V → ℝ) {v w : V}
    (h : hG.IsAncestor o v w) :
    hG.pathWeight o p w = hG.pathWeight o p v * hG.pathWeight v p w := by
  rw [IsTree.pathWeight_def, IsTree.pathWeight_def, IsTree.pathWeight_def,
    ← hG.uniquePath_append_of_mem_support h, walk_edgeProd_append]

/-- `IsTree.pathWeight` is nonnegative whenever `p` is nonnegative on child edges. -/
theorem IsTree.pathWeight_nonneg (hG : G.IsTree) (o : V) (p : V → V → ℝ)
    (hp : ∀ v w, hG.IsChild o v w → 0 ≤ p v w) (u : V) :
    0 ≤ hG.pathWeight o p u := by
  suffices h : ∀ (n : ℕ) (x : V), G.vertexLength o x = n → 0 ≤ hG.pathWeight o p x from
    h (G.vertexLength o u) u rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [hG.vertexLength_eq_zero_iff.mp hx, hG.pathWeight_root]
    exact zero_le_one
  | succ n ih =>
    intro x hx
    have hne : x ≠ o := by
      rintro rfl
      rw [vertexLength_self] at hx
      omega
    have hpar := hG.isChild_treeParent hne
    have hlen : G.vertexLength o (hG.treeParent o x) = n := by
      have h1 := hG.vertexLength_treeParent_add_one hne
      omega
    rw [hG.pathWeight_of_isChild o p hpar]
    exact mul_nonneg (ih _ hlen) (hp _ _ hpar)

/-- Path weight of a constant weight `c` at `u` equals `c ^ G.vertexLength o u`. -/
theorem IsTree.pathWeight_const (hG : G.IsTree) (o : V) (c : ℝ) (u : V) :
    hG.pathWeight o (fun _ _ ↦ c) u = c ^ G.vertexLength o u := by
  rw [IsTree.pathWeight_def, walk_edgeProd_const, hG.uniquePath_length_eq_dist, vertexLength_def]

end LeavesAndPathWeight

/-! ### Weighted Kraft's Inequality and $q$-ary Specialization -/

section KraftInequality

variable {V : Type*} {G : SimpleGraph V}

private theorem IsTree.vertexLength_lt_card [Fintype V] (hG : G.IsTree) (o v : V) :
    G.vertexLength o v < Fintype.card V := by
  classical
  have hnodup := (hG.uniquePath_isPath o v).support_nodup
  have hlen : (hG.uniquePath o v).support.length ≤ Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_univ _
  rw [Walk.length_support, hG.uniquePath_length_eq_dist, ← vertexLength_def] at hlen
  omega

/-- Inductive subtree bound for the weighted Kraft inequality: the sum of path weights over all
leaves in the sector below `v` is at most `hG.pathWeight o p v`. -/
theorem IsTree.sum_sectorLeavesFinset_pathWeight_le
    [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (hG : G.IsTree) (o : V) (p : V → V → ℝ)
    (hp_nonneg : ∀ v w, hG.IsChild o v w → 0 ≤ p v w)
    (hp_sum : ∀ v : V, ∑ w ∈ hG.childrenFinset o v, p v w ≤ 1) (v : V) :
    ∑ u ∈ hG.sectorLeavesFinset o v, hG.pathWeight o p u ≤ hG.pathWeight o p v := by
  suffices h : ∀ (d : ℕ) (x : V), Fintype.card V - G.vertexLength o x = d →
      ∑ u ∈ hG.sectorLeavesFinset o x, hG.pathWeight o p u ≤ hG.pathWeight o p x from
    h (Fintype.card V - G.vertexLength o v) v rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro x hx
    by_cases hxleaf : hG.IsLeaf o x
    · have hset : hG.sectorLeavesFinset o x = {x} := by
        ext u
        rw [IsTree.mem_sectorLeavesFinset_iff, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hanc⟩
          have hu : u ∈ hG.sector o x := hanc
          rwa [(hG.isLeaf_iff_sector_eq_singleton o x).mp hxleaf, Set.mem_singleton_iff] at hu
        · rintro rfl
          exact ⟨hxleaf, hG.isAncestor_refl o u⟩
      rw [hset, Finset.sum_singleton]
    · have hdisj :
          (hG.childrenFinset o x : Set V).PairwiseDisjoint (hG.sectorLeavesFinset o) := by
        intro w₁ hw₁ w₂ hw₂ hne
        rw [Finset.mem_coe, hG.mem_childrenFinset_iff] at hw₁ hw₂
        refine Finset.disjoint_left.mpr fun u hu₁ hu₂ ↦ ?_
        rw [IsTree.mem_sectorLeavesFinset_iff] at hu₁ hu₂
        exact Set.disjoint_left.mp (hG.disjoint_sector_of_isChild_ne hw₁ hw₂ hne) hu₁.2 hu₂.2
      have hpart :
          hG.sectorLeavesFinset o x =
            (hG.childrenFinset o x).disjiUnion (hG.sectorLeavesFinset o) hdisj := by
        ext u
        rw [IsTree.mem_sectorLeavesFinset_iff, Finset.mem_disjiUnion]
        constructor
        · rintro ⟨huleaf, huanc⟩
          have hne : u ≠ x := by
            rintro rfl
            exact hxleaf huleaf
          obtain ⟨w, ⟨hxw, huw⟩, -⟩ :=
            (hG.mem_sector_ne_iff_existsUnique_child (o := o) (u := x) (v := u)).mp ⟨huanc, hne⟩
          exact ⟨w, hG.mem_childrenFinset_iff.mpr hxw,
            hG.mem_sectorLeavesFinset_iff.mpr ⟨huleaf, huw⟩⟩
        · rintro ⟨w, hw, hu⟩
          rw [hG.mem_childrenFinset_iff] at hw
          rw [IsTree.mem_sectorLeavesFinset_iff] at hu
          exact ⟨hu.1, hG.isAncestor_trans hw.isAncestor hu.2⟩
      rw [hpart, Finset.sum_disjiUnion]
      have hchild_le :
          ∀ w ∈ hG.childrenFinset o x,
            ∑ u ∈ hG.sectorLeavesFinset o w, hG.pathWeight o p u ≤
              hG.pathWeight o p x * p x w := by
        intro w hw
        have hxw : hG.IsChild o x w := hG.mem_childrenFinset_iff.mp hw
        have hlt_card : G.vertexLength o w < Fintype.card V := hG.vertexLength_lt_card o w
        have hlen_w : G.vertexLength o w = G.vertexLength o x + 1 := hxw.vertexLength_eq
        have hd_lt : Fintype.card V - G.vertexLength o w < d := by omega
        have hsub := ih (Fintype.card V - G.vertexLength o w) hd_lt w rfl
        rwa [hG.pathWeight_of_isChild o p hxw] at hsub
      calc
        ∑ w ∈ hG.childrenFinset o x,
            ∑ u ∈ hG.sectorLeavesFinset o w, hG.pathWeight o p u
          ≤ ∑ w ∈ hG.childrenFinset o x, hG.pathWeight o p x * p x w :=
            Finset.sum_le_sum hchild_le
        _ = hG.pathWeight o p x * ∑ w ∈ hG.childrenFinset o x, p x w :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ hG.pathWeight o p x * 1 :=
            mul_le_mul_of_nonneg_left (hp_sum x) (hG.pathWeight_nonneg o p hp_nonneg x)
        _ = hG.pathWeight o p x := mul_one _

/-- **Weighted Kraft's Inequality**: in a finite rooted tree `(G, o)` with nonnegative child
weights `p v w` whose sum over children at every vertex `v` is at most `1`, the sum of
`hG.pathWeight o p u` over all leaves `u` is at most `1`. -/
theorem IsTree.sum_leavesFinset_pathWeight_le_one
    [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (hG : G.IsTree) (o : V) (p : V → V → ℝ)
    (hp_nonneg : ∀ v w, hG.IsChild o v w → 0 ≤ p v w)
    (hp_sum : ∀ v : V, ∑ w ∈ hG.childrenFinset o v, p v w ≤ 1) :
    ∑ u ∈ hG.leavesFinset o, hG.pathWeight o p u ≤ 1 := by
  simpa only [IsTree.sectorLeavesFinset_root, IsTree.pathWeight_root] using
    hG.sum_sectorLeavesFinset_pathWeight_le o p hp_nonneg hp_sum o

/-- **Classical $q$-ary Kraft Inequality**: in a finite rooted tree `(G, o)` where every vertex has
at most `q` children (`0 < q`), `∑ u ∈ hG.leavesFinset o, ((q : ℝ)⁻¹) ^ G.vertexLength o u ≤ 1`.
-/
theorem IsTree.sum_leavesFinset_inv_pow_le_one
    [Fintype V] [DecidableEq V] [G.LocallyFinite]
    (hG : G.IsTree) (o : V) {q : ℕ} (hq : 0 < q)
    (hdeg : ∀ v : V, (hG.childrenFinset o v).card ≤ q) :
    ∑ u ∈ hG.leavesFinset o, ((q : ℝ)⁻¹) ^ G.vertexLength o u ≤ 1 := by
  have hkraft := hG.sum_leavesFinset_pathWeight_le_one o (fun _ _ ↦ (q : ℝ)⁻¹)
    (fun _ _ _ ↦ by positivity) fun v ↦ by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
      calc
        ((hG.childrenFinset o v).card : ℝ) * (q : ℝ)⁻¹ ≤ (q : ℝ) * (q : ℝ)⁻¹ := by
          gcongr
          exact Nat.cast_le.mpr (hdeg v)
        _ = 1 := mul_inv_cancel₀ hq_pos.ne'
  simpa [IsTree.pathWeight_const] using hkraft

end KraftInequality

/-! ### Height-Graded Unique-Parent Trees and Finite Prefix Trees -/

section HeightGradedAndPrefixTrees

private theorem height_graded_reachable {V : Type*} {G : SimpleGraph V} (r : V) (h : V → ℕ)
    (hr : ∀ v : V, h r ≤ h v) (hpar : ∀ v : V, v ≠ r → ∃ u : V, G.Adj u v ∧ h u + 1 = h v) :
    ∀ v : V, G.Reachable r v := by
  intro v
  suffices hrec : ∀ (n : ℕ) (x : V), h x = n → G.Reachable r x from hrec (h v) v rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx
    by_cases hxr : x = r
    · subst hxr
      exact Reachable.rfl
    · obtain ⟨u, hadj, hu⟩ := hpar x hxr
      have hlt : h u < n := by omega
      exact (ih (h u) hlt u rfl).trans hadj.reachable

/-- **Height-graded unique-parent tree constructor**: if `h : V → ℕ` attains its global minimum at
`r`, every edge changes `h` by `±1`, and every vertex `v ≠ r` has a unique neighbor `u` with
`h u + 1 = h v`, then `G` is a tree. -/
theorem isTree_of_height_unique_parent {V : Type*} {G : SimpleGraph V} (r : V) (h : V → ℕ)
    (hadj : ∀ {u v : V}, G.Adj u v → h u + 1 = h v ∨ h v + 1 = h u)
    (hr : ∀ v : V, h r ≤ h v)
    (hpar : ∀ v : V, v ≠ r → ∃ u : V, G.Adj u v ∧ h u + 1 = h v)
    (huniq : ∀ {u₁ u₂ v : V}, G.Adj u₁ v → h u₁ + 1 = h v → G.Adj u₂ v → h u₂ + 1 = h v →
      u₁ = u₂) :
    G.IsTree := by
  classical
  have _ : Nonempty V := ⟨r⟩
  refine ⟨Connected.mk fun u v ↦ ?_, fun v c hc ↦ ?_⟩
  · exact (height_graded_reachable r h hr hpar u).symm.trans
      (height_graded_reachable r h hr hpar v)
  · obtain ⟨m, hm_mem, hm_max⟩ :=
      Finset.exists_max_image c.support.toFinset h ⟨v, List.mem_toFinset.mpr c.start_mem_support⟩
    have hm_supp : m ∈ c.support := List.mem_toFinset.mp hm_mem
    let c' : G.Walk m m := c.rotate m hm_supp
    have hc' : c'.IsCycle := hc.rotate hm_supp
    have hnot_nil : ¬c'.Nil := hc'.not_nil
    let u₁ : V := c'.snd
    let u₂ : V := c'.penultimate
    have hadj₁ : G.Adj u₁ m := (c'.adj_snd hnot_nil).symm
    have hadj₂ : G.Adj u₂ m := c'.adj_penultimate hnot_nil
    have hu₁_supp : u₁ ∈ c'.support := c'.getVert_mem_support 1
    have hu₂_supp : u₂ ∈ c'.support := c'.getVert_mem_support (c'.length - 1)
    have hm_u₁ : h u₁ ≤ h m :=
      hm_max u₁ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff m hm_supp).mp hu₁_supp))
    have hm_u₂ : h u₂ ≤ h m :=
      hm_max u₂ (List.mem_toFinset.mpr ((c.mem_support_rotate_iff m hm_supp).mp hu₂_supp))
    have hh₁ : h u₁ + 1 = h m := by
      rcases hadj hadj₁ with h1 | h2
      · exact h1
      · omega
    have hh₂ : h u₂ + 1 = h m := by
      rcases hadj hadj₂ with h1 | h2
      · exact h1
      · omega
    exact hc'.snd_ne_penultimate (huniq hadj₁ hh₁ hadj₂ hh₂)

/-- Exact root distance in a height-graded unique-parent tree: `G.vertexLength r v = h v - h r`. -/
theorem vertexLength_of_height_unique_parent {V : Type*} {G : SimpleGraph V} (r : V) (h : V → ℕ)
    (hadj : ∀ {u v : V}, G.Adj u v → h u + 1 = h v ∨ h v + 1 = h u)
    (hr : ∀ v : V, h r ≤ h v)
    (hpar : ∀ v : V, v ≠ r → ∃ u : V, G.Adj u v ∧ h u + 1 = h v) (v : V) :
    G.vertexLength r v = h v - h r := by
  have hwalk_le : ∀ {a b : V} (p : G.Walk a b), h b - h a ≤ p.length := by
    intro a b p
    induction p with
    | nil => simp
    | @cons x y z hxy tail ih =>
      rcases hadj hxy with hup | hdn <;> rw [Walk.length_cons] <;> omega
  have hlower : h v - h r ≤ G.dist r v := by
    obtain ⟨p, hp⟩ := (height_graded_reachable r h hr hpar v).exists_walk_length_eq_dist
    rw [← hp]
    exact hwalk_le p
  have hupper : G.dist r v ≤ h v - h r := by
    suffices hrec : ∀ (n : ℕ) (x : V), h x = n → G.dist r x ≤ h x - h r from hrec (h v) v rfl
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro x hx
      by_cases hxr : x = r
      · subst hxr
        simp
      · obtain ⟨u, hadj_ux, hu⟩ := hpar x hxr
        have hlt : h u < n := by omega
        have ih_u := ih (h u) hlt u rfl
        have htri : G.dist r x ≤ G.dist r u + G.dist u x :=
          (height_graded_reachable r h hr hpar u).dist_triangle_left x
        have hux : G.dist u x = 1 := dist_eq_one_iff_adj.mpr hadj_ux
        have hru : h r ≤ h u := hr u
        omega
  rw [vertexLength_def]
  exact le_antisymm hupper hlower

/-- Characterization of the rooted child relation in a height-graded unique-parent tree. -/
theorem isChild_of_height_unique_parent {V : Type*} {G : SimpleGraph V} (r : V) (h : V → ℕ)
    (hadj : ∀ {u v : V}, G.Adj u v → h u + 1 = h v ∨ h v + 1 = h u)
    (hr : ∀ v : V, h r ≤ h v)
    (hpar : ∀ v : V, v ≠ r → ∃ u : V, G.Adj u v ∧ h u + 1 = h v)
    (huniq : ∀ {u₁ u₂ v : V}, G.Adj u₁ v → h u₁ + 1 = h v → G.Adj u₂ v → h u₂ + 1 = h v →
      u₁ = u₂)
    {u v : V} :
    (isTree_of_height_unique_parent r h hadj hr hpar huniq).IsChild r u v ↔
      G.Adj u v ∧ h u + 1 = h v := by
  have hT := isTree_of_height_unique_parent r h hadj hr hpar huniq
  rw [hT.isChild_iff_adj_and_dist_eq]
  have hdu : G.dist r u = h u - h r := by
    rw [← vertexLength_def]
    exact vertexLength_of_height_unique_parent r h hadj hr hpar u
  have hdv : G.dist r v = h v - h r := by
    rw [← vertexLength_def]
    exact vertexLength_of_height_unique_parent r h hadj hr hpar v
  have hru := hr u
  have hrv := hr v
  constructor
  · rintro ⟨huv, hdist⟩
    refine ⟨huv, ?_⟩
    rw [hdu, hdv] at hdist
    omega
  · rintro ⟨huv, hstep⟩
    refine ⟨huv, ?_⟩
    rw [hdu, hdv]
    omega

/-- The simple graph on a finite set of words `W : Finset (List α)` in which two words are
adjacent if one extends the other by appending a single letter. -/
def prefixTreeGraph {α : Type*} (W : Finset (List α)) : SimpleGraph W where
  Adj u v := (∃ a : α, u.val ++ [a] = v.val) ∨ (∃ a : α, v.val ++ [a] = u.val)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨a, ha⟩ | ⟨a, ha⟩ <;>
      have hlen := congrArg List.length ha <;>
      simp at hlen⟩

@[simp]
theorem prefixTreeGraph_adj {α : Type*} (W : Finset (List α)) {u v : W} :
    (prefixTreeGraph W).Adj u v ↔
      (∃ a : α, u.val ++ [a] = v.val) ∨ (∃ a : α, v.val ++ [a] = u.val) :=
  Iff.rfl

private theorem exists_append_singleton_iff {α : Type*} {u v : List α} :
    (∃ a : α, u ++ [a] = v) ↔ v.length = u.length + 1 ∧ v.take u.length = u := by
  constructor
  · rintro ⟨a, rfl⟩
    simp
  · rintro ⟨hlen, htake⟩
    have hvne : v ≠ [] := by
      intro hv
      rw [hv, List.length_nil] at hlen
      omega
    refine ⟨v.getLast hvne, ?_⟩
    have hdl : v.dropLast = u := by
      rw [List.dropLast_eq_take, hlen]
      simpa using htake
    rw [← hdl, List.dropLast_append_getLast hvne]

instance instDecidableRelPrefixTreeGraphAdj {α : Type*} [DecidableEq α] (W : Finset (List α)) :
    DecidableRel (prefixTreeGraph W).Adj := fun u v ↦
  decidable_of_iff
    ((v.val.length = u.val.length + 1 ∧ v.val.take u.val.length = u.val) ∨
      (u.val.length = v.val.length + 1 ∧ u.val.take v.val.length = v.val)) <| by
    rw [prefixTreeGraph_adj, exists_append_singleton_iff, exists_append_singleton_iff]

private theorem prefixTreeGraph_parent_step {α : Type*} (W : Finset (List α)) (r : List α)
    (hr : r ∈ W) (hpref : ∀ w ∈ W, r <+: w)
    (hdrop : ∀ w a, w ++ [a] ∈ W → r.length ≤ w.length → w ∈ W)
    (v : W) (hne : v ≠ ⟨r, hr⟩) :
    ∃ u : W, (prefixTreeGraph W).Adj u v ∧ u.val.length + 1 = v.val.length := by
  have hv_ne_r : v.val ≠ r := fun h ↦ hne (Subtype.ext h)
  have hlt : r.length < v.val.length := by
    rcases hpref v.val v.property with ⟨t, ht⟩
    cases t with
    | nil =>
      exfalso
      apply hv_ne_r
      simpa using ht.symm
    | cons a ts =>
      have hlen := congrArg List.length ht
      simp only [List.length_append, List.length_cons] at hlen
      omega
  have hv_ne_nil : v.val ≠ [] := fun hv ↦ by simp [hv] at hlt
  have hv_eq : v.val.dropLast ++ [v.val.getLast hv_ne_nil] = v.val :=
    List.dropLast_append_getLast hv_ne_nil
  have hlen_dl : v.val.dropLast.length + 1 = v.val.length := by
    have hlen := congrArg List.length hv_eq
    simpa using hlen
  have hu_mem : v.val.dropLast ∈ W :=
    hdrop v.val.dropLast (v.val.getLast hv_ne_nil) (by rw [hv_eq]; exact v.property) (by omega)
  exact ⟨⟨v.val.dropLast, hu_mem⟩,
    (prefixTreeGraph_adj W).mpr (Or.inl ⟨v.val.getLast hv_ne_nil, hv_eq⟩), hlen_dl⟩

private theorem prefixTreeGraph_adj_height {α : Type*} (W : Finset (List α)) {u v : W}
    (huv : (prefixTreeGraph W).Adj u v) :
    u.val.length + 1 = v.val.length ∨ v.val.length + 1 = u.val.length := by
  rcases (prefixTreeGraph_adj W).mp huv with ⟨a, ha⟩ | ⟨a, ha⟩
  · left; have := congrArg List.length ha; simpa using this
  · right; have := congrArg List.length ha; simpa using this

private theorem prefixTreeGraph_unique_parent {α : Type*} (W : Finset (List α)) {u₁ u₂ v : W}
    (hu₁ : (prefixTreeGraph W).Adj u₁ v) (hlen₁ : u₁.val.length + 1 = v.val.length)
    (hu₂ : (prefixTreeGraph W).Adj u₂ v) (hlen₂ : u₂.val.length + 1 = v.val.length) :
    u₁ = u₂ := by
  have h1 : ∃ a₁ : α, u₁.val ++ [a₁] = v.val := by
    rcases (prefixTreeGraph_adj W).mp hu₁ with h | ⟨a, ha⟩
    · exact h
    · have hlen := congrArg List.length ha
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
  have h2 : ∃ a₂ : α, u₂.val ++ [a₂] = v.val := by
    rcases (prefixTreeGraph_adj W).mp hu₂ with h | ⟨a, ha⟩
    · exact h
    · have hlen := congrArg List.length ha
      simp only [List.length_append, List.length_cons, List.length_nil] at hlen
      omega
  rcases h1 with ⟨a₁, ha₁⟩
  rcases h2 with ⟨a₂, ha₂⟩
  exact Subtype.ext (List.append_inj_left (ha₁.trans ha₂.symm) (by omega))

/-- Every finite set of words `W` containing a root prefix `r` and closed under dropping trailing
letters above `r` forms a tree under `prefixTreeGraph W`. -/
theorem isTree_prefixTreeGraph {α : Type*} (W : Finset (List α)) (r : List α) (hr : r ∈ W)
    (hpref : ∀ w ∈ W, r <+: w)
    (hdrop : ∀ w a, w ++ [a] ∈ W → r.length ≤ w.length → w ∈ W) :
    (prefixTreeGraph W).IsTree :=
  isTree_of_height_unique_parent (⟨r, hr⟩ : W) (fun u ↦ u.val.length)
    (prefixTreeGraph_adj_height W)
    (fun v ↦ (hpref v.val v.property).length_le)
    (prefixTreeGraph_parent_step W r hr hpref hdrop)
    (prefixTreeGraph_unique_parent W)

/-- Characterization of the child relation in `prefixTreeGraph W` rooted at `r`. -/
theorem isChild_prefixTreeGraph_iff {α : Type*} (W : Finset (List α)) (r : List α) (hr : r ∈ W)
    (hpref : ∀ w ∈ W, r <+: w)
    (hdrop : ∀ w a, w ++ [a] ∈ W → r.length ≤ w.length → w ∈ W) {u v : W} :
    (isTree_prefixTreeGraph W r hr hpref hdrop).IsChild ⟨r, hr⟩ u v ↔
      ∃ a : α, u.val ++ [a] = v.val := by
  have hchild := isChild_of_height_unique_parent (⟨r, hr⟩ : W) (fun x ↦ x.val.length)
    (prefixTreeGraph_adj_height W)
    (fun x ↦ (hpref x.val x.property).length_le)
    (prefixTreeGraph_parent_step W r hr hpref hdrop)
    (prefixTreeGraph_unique_parent W) (u := u) (v := v)
  change (isTree_prefixTreeGraph W r hr hpref hdrop).IsChild ⟨r, hr⟩ u v ↔ _ at hchild
  rw [hchild]
  constructor
  · rintro ⟨hadj, hlen⟩
    rcases (prefixTreeGraph_adj W).mp hadj with h | ⟨a, ha⟩
    · exact h
    · have := congrArg List.length ha
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
  · rintro ⟨a, ha⟩
    refine ⟨(prefixTreeGraph_adj W).mpr (Or.inl ⟨a, ha⟩), ?_⟩
    have := congrArg List.length ha
    simpa using this

/-- Characterization of leaves in `prefixTreeGraph W` rooted at `r`: `u` is a leaf iff no
one-letter extension `u.1 ++ [a]` lies in `W`. -/
theorem isLeaf_prefixTreeGraph_iff {α : Type*} (W : Finset (List α)) (r : List α) (hr : r ∈ W)
    (hpref : ∀ w ∈ W, r <+: w)
    (hdrop : ∀ w a, w ++ [a] ∈ W → r.length ≤ w.length → w ∈ W) (u : W) :
    (isTree_prefixTreeGraph W r hr hpref hdrop).IsLeaf ⟨r, hr⟩ u ↔
      ∀ a : α, u.val ++ [a] ∉ W := by
  rw [IsTree.isLeaf_iff]
  constructor
  · intro hleaf a hmem
    exact hleaf ⟨u.val ++ [a], hmem⟩
      ((isChild_prefixTreeGraph_iff W r hr hpref hdrop).mpr ⟨a, rfl⟩)
  · intro hno v hchild
    obtain ⟨a, ha⟩ := (isChild_prefixTreeGraph_iff W r hr hpref hdrop).mp hchild
    exact hno a (ha ▸ v.property)

/-- Exact root distance in `prefixTreeGraph W` rooted at `r`:
`(prefixTreeGraph W).vertexLength ⟨r, hr⟩ u = u.1.length - r.length`. -/
theorem vertexLength_prefixTreeGraph {α : Type*} (W : Finset (List α)) (r : List α) (hr : r ∈ W)
    (hpref : ∀ w ∈ W, r <+: w)
    (hdrop : ∀ w a, w ++ [a] ∈ W → r.length ≤ w.length → w ∈ W) (u : W) :
    (prefixTreeGraph W).vertexLength ⟨r, hr⟩ u = u.val.length - r.length :=
  vertexLength_of_height_unique_parent (⟨r, hr⟩ : W) (fun x ↦ x.val.length)
    (prefixTreeGraph_adj_height W)
    (fun x ↦ (hpref x.val x.property).length_le)
    (prefixTreeGraph_parent_step W r hr hpref hdrop) u

/-- Factorization of `pathWeight` along `prefixTreeGraph W` for letter-based edge weights:
if every child extension `v.1 ++ [a] = w.1` carries weight `q a`, then the path weight of `u`
equals `((u.1.drop r.length).map q).prod`. -/
theorem pathWeight_prefixTreeGraph_eq_prod {α : Type*} (W : Finset (List α)) (r : List α)
    (hr : r ∈ W) (hpref : ∀ w ∈ W, r <+: w)
    (hdrop : ∀ w a, w ++ [a] ∈ W → r.length ≤ w.length → w ∈ W)
    (q : α → ℝ) (p : W → W → ℝ)
    (hp : ∀ (v w : W) (a : α), v.val ++ [a] = w.val → p v w = q a) (u : W) :
    (isTree_prefixTreeGraph W r hr hpref hdrop).pathWeight ⟨r, hr⟩ p u =
      ((u.val.drop r.length).map q).prod := by
  have hT := isTree_prefixTreeGraph W r hr hpref hdrop
  suffices h : ∀ (n : ℕ) (x : W), (prefixTreeGraph W).vertexLength ⟨r, hr⟩ x = n →
      hT.pathWeight ⟨r, hr⟩ p x = ((x.val.drop r.length).map q).prod from
    h ((prefixTreeGraph W).vertexLength ⟨r, hr⟩ u) u rfl
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [hT.vertexLength_eq_zero_iff.mp hx, hT.pathWeight_root]
    simp
  | succ n ih =>
    intro x hx
    have hne : x ≠ ⟨r, hr⟩ := by
      rintro rfl
      rw [vertexLength_self] at hx
      omega
    have hpar := hT.isChild_treeParent hne
    have hlen_p : (prefixTreeGraph W).vertexLength ⟨r, hr⟩ (hT.treeParent ⟨r, hr⟩ x) = n := by
      have h1 := hT.vertexLength_treeParent_add_one hne
      omega
    obtain ⟨a, ha⟩ := (isChild_prefixTreeGraph_iff W r hr hpref hdrop).mp hpar
    have hrp : r.length ≤ (hT.treeParent ⟨r, hr⟩ x).val.length :=
      (hpref _ (hT.treeParent ⟨r, hr⟩ x).property).length_le
    rw [hT.pathWeight_of_isChild ⟨r, hr⟩ p hpar, ih _ hlen_p, hp _ _ a ha, ← ha,
      List.drop_append_of_le_length hrp, List.map_append, List.prod_append]
    simp

/-- Canonical directed edge weight on `prefixTreeGraph W` induced by a letter weight `q : α → ℝ`.
-/
def prefixTreeLetterWeight {α : Type*} {W : Finset (List α)} (q : α → ℝ) (_ v : W) : ℝ :=
  v.val.getLast?.elim 0 q

/-- Evaluating `prefixTreeLetterWeight q u v` when `v` extends `u` by a single letter `a`. -/
theorem prefixTreeLetterWeight_append {α : Type*} {W : Finset (List α)} (q : α → ℝ)
    (u v : W) (a : α) (ha : u.val ++ [a] = v.val) :
    prefixTreeLetterWeight q u v = q a := by
  simp [prefixTreeLetterWeight, ← ha]

private theorem prefixTreeGraph_getLast?_injOn {α : Type*} [DecidableEq α]
    (W : Finset (List α)) (r : List α) (hr : r ∈ W)
    (hpref : ∀ w ∈ W, r <+: w)
    (hdrop : ∀ w a, w ++ [a] ∈ W → r.length ≤ w.length → w ∈ W) (v : W) :
    Set.InjOn (fun w : W ↦ w.val.getLast?)
      ((isTree_prefixTreeGraph W r hr hpref hdrop).childrenFinset ⟨r, hr⟩ v : Set W) := by
  have hT := isTree_prefixTreeGraph W r hr hpref hdrop
  intro w₁ hw₁ w₂ hw₂ heq
  dsimp only at heq
  obtain ⟨a₁, ha₁⟩ :=
    (isChild_prefixTreeGraph_iff W r hr hpref hdrop).mp (hT.mem_childrenFinset_iff.mp hw₁)
  obtain ⟨a₂, ha₂⟩ :=
    (isChild_prefixTreeGraph_iff W r hr hpref hdrop).mp (hT.mem_childrenFinset_iff.mp hw₂)
  have hgl1 : w₁.val.getLast? = some a₁ := by rw [← ha₁]; simp
  have hgl2 : w₂.val.getLast? = some a₂ := by rw [← ha₂]; simp
  rw [hgl1, hgl2] at heq
  exact Subtype.ext (ha₁.symm.trans ((Option.some.inj heq) ▸ ha₂))

private theorem prefixTreeGraph_image_getLast?_subset {α : Type*} [Fintype α] [DecidableEq α]
    (W : Finset (List α)) (r : List α) (hr : r ∈ W)
    (hpref : ∀ w ∈ W, r <+: w)
    (hdrop : ∀ w a, w ++ [a] ∈ W → r.length ≤ w.length → w ∈ W) (v : W) :
    ((isTree_prefixTreeGraph W r hr hpref hdrop).childrenFinset ⟨r, hr⟩ v).image
        (fun w : W ↦ w.val.getLast?) ⊆
      Finset.univ.image Option.some := by
  have hT := isTree_prefixTreeGraph W r hr hpref hdrop
  intro x hx
  obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨a, ha⟩ :=
    (isChild_prefixTreeGraph_iff W r hr hpref hdrop).mp (hT.mem_childrenFinset_iff.mp hw)
  exact Finset.mem_image.mpr ⟨a, Finset.mem_univ a, by rw [← ha]; simp⟩

private theorem card_childrenFinset_prefixTreeGraph_le {α : Type*} [Fintype α] [DecidableEq α]
    (W : Finset (List α)) (r : List α) (hr : r ∈ W)
    (hpref : ∀ w ∈ W, r <+: w)
    (hdrop : ∀ w a, w ++ [a] ∈ W → r.length ≤ w.length → w ∈ W) (v : W) :
    ((isTree_prefixTreeGraph W r hr hpref hdrop).childrenFinset ⟨r, hr⟩ v).card ≤
      Fintype.card α := by
  have hT := isTree_prefixTreeGraph W r hr hpref hdrop
  have hinj := prefixTreeGraph_getLast?_injOn W r hr hpref hdrop v
  have hsub := prefixTreeGraph_image_getLast?_subset W r hr hpref hdrop v
  rw [← Finset.card_image_of_injOn hinj]
  calc
    ((hT.childrenFinset ⟨r, hr⟩ v).image (fun w : W ↦ w.val.getLast?)).card
      ≤ (Finset.univ.image (Option.some : α → Option α)).card := Finset.card_le_card hsub
    _ = Fintype.card α := by
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ Option.some.inj h), Finset.card_univ]

/-- Weighted Kraft inequality on `prefixTreeGraph W` for letter weights `q : α → ℝ` summing to at
most `1` over a finite alphabet `α`. -/
theorem sum_leavesFinset_prefixTreeGraph_letter_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (W : Finset (List α)) (r : List α) (hr : r ∈ W)
    (hpref : ∀ w ∈ W, r <+: w)
    (hdrop : ∀ w a, w ++ [a] ∈ W → r.length ≤ w.length → w ∈ W)
    (q : α → ℝ) (hq_nonneg : ∀ a : α, 0 ≤ q a) (hq_sum : ∑ a : α, q a ≤ 1) :
    ∑ u ∈ (isTree_prefixTreeGraph W r hr hpref hdrop).leavesFinset ⟨r, hr⟩,
      ((u.val.drop r.length).map q).prod ≤ 1 := by
  have hT := isTree_prefixTreeGraph W r hr hpref hdrop
  have hterm :
      ∀ u ∈ hT.leavesFinset ⟨r, hr⟩,
        ((u.val.drop r.length).map q).prod =
          hT.pathWeight ⟨r, hr⟩ (prefixTreeLetterWeight q) u := fun u _ ↦
    (pathWeight_prefixTreeGraph_eq_prod W r hr hpref hdrop q (prefixTreeLetterWeight q)
      (fun v w a ha ↦ prefixTreeLetterWeight_append q v w a ha) u).symm
  rw [Finset.sum_congr rfl hterm]
  refine hT.sum_leavesFinset_pathWeight_le_one ⟨r, hr⟩ (prefixTreeLetterWeight q) ?_ ?_
  · intro v w hvw
    obtain ⟨a, ha⟩ := (isChild_prefixTreeGraph_iff W r hr hpref hdrop).mp hvw
    rw [prefixTreeLetterWeight_append q v w a ha]
    exact hq_nonneg a
  · intro v
    have hinj := prefixTreeGraph_getLast?_injOn W r hr hpref hdrop v
    have hsub := prefixTreeGraph_image_getLast?_subset W r hr hpref hdrop v
    have hsum_img :
        ∑ w ∈ hT.childrenFinset ⟨r, hr⟩ v, prefixTreeLetterWeight q v w =
          ∑ x ∈ (hT.childrenFinset ⟨r, hr⟩ v).image (fun w : W ↦ w.val.getLast?),
            x.elim 0 q := by
      rw [Finset.sum_image hinj]
      rfl
    have hnonneg_opt : ∀ x : Option α, x ∈ Finset.univ.image Option.some → 0 ≤ x.elim 0 q := by
      rintro x hx
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      exact hq_nonneg a
    calc
      ∑ w ∈ hT.childrenFinset ⟨r, hr⟩ v, prefixTreeLetterWeight q v w
        = ∑ x ∈ (hT.childrenFinset ⟨r, hr⟩ v).image (fun w : W ↦ w.val.getLast?),
            x.elim 0 q := hsum_img
      _ ≤ ∑ x ∈ Finset.univ.image (Option.some : α → Option α), x.elim 0 q :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun x hx _ ↦ hnonneg_opt x hx
      _ = ∑ a : α, q a := by
          rw [Finset.sum_image (fun a _ b _ h ↦ Option.some.inj h)]
          simp
      _ ≤ 1 := hq_sum

/-- Classical `|α|`-ary Kraft inequality on `prefixTreeGraph W` over a nonempty finite alphabet. -/
theorem sum_leavesFinset_prefixTreeGraph_inv_pow_le_one {α : Type*} [Fintype α] [DecidableEq α]
    (hα : 0 < Fintype.card α) (W : Finset (List α)) (r : List α) (hr : r ∈ W)
    (hpref : ∀ w ∈ W, r <+: w)
    (hdrop : ∀ w a, w ++ [a] ∈ W → r.length ≤ w.length → w ∈ W) :
    ∑ u ∈ (isTree_prefixTreeGraph W r hr hpref hdrop).leavesFinset ⟨r, hr⟩,
      ((Fintype.card α : ℝ)⁻¹) ^ (u.val.length - r.length) ≤ 1 := by
  have hT := isTree_prefixTreeGraph W r hr hpref hdrop
  have hkraft := hT.sum_leavesFinset_inv_pow_le_one ⟨r, hr⟩ hα
    (card_childrenFinset_prefixTreeGraph_le W r hr hpref hdrop)
  have hterm :
      ∀ u ∈ hT.leavesFinset ⟨r, hr⟩,
        ((Fintype.card α : ℝ)⁻¹) ^ (u.val.length - r.length) =
          ((Fintype.card α : ℝ)⁻¹) ^ (prefixTreeGraph W).vertexLength ⟨r, hr⟩ u :=
    fun u _ ↦ by rw [vertexLength_prefixTreeGraph W r hr hpref hdrop u]
  rw [Finset.sum_congr rfl hterm]
  exact hkraft

end HeightGradedAndPrefixTrees

/-! ### Concrete Witnesses and Sharpness Counterexamples -/

section Witnesses

private theorem isChild_pathGraph_add_one_iff {m : ℕ} {u v : Fin (m + 1)} :
    (isTree_pathGraph_add_one m).IsChild 0 u v ↔ u.val + 1 = v.val := by
  have hchild := isChild_of_height_unique_parent (G := pathGraph (m + 1)) (0 : Fin (m + 1)) Fin.val
    (fun {a b} hab ↦ pathGraph_adj.mp hab)
    (fun x ↦ Nat.zero_le x.val)
    (fun x hx ↦ by
      have hx0 : x.val ≠ 0 := fun h ↦ hx (Fin.ext h)
      refine ⟨⟨x.val - 1, by omega⟩, pathGraph_adj.mpr (Or.inl ?_), ?_⟩ <;>
        dsimp only <;> omega)
    (fun {a₁ a₂ b} _ h1 _ h2 ↦ Fin.ext (by omega)) (u := u) (v := v)
  change (isTree_pathGraph_add_one m).IsChild 0 u v ↔ _ at hchild
  rw [hchild]
  exact ⟨And.right, fun h ↦ ⟨pathGraph_adj.mpr (Or.inl h), h⟩⟩

private theorem leavesFinset_pathGraph_three :
    (isTree_pathGraph_add_one 2).leavesFinset 0 = {2} := by
  ext u
  rw [IsTree.mem_leavesFinset_iff, IsTree.isLeaf_iff, Finset.mem_singleton]
  simp only [isChild_pathGraph_add_one_iff]
  fin_cases u <;> decide

private theorem childrenFinset_pathGraph_three (v : Fin 3) :
    (isTree_pathGraph_add_one 2).childrenFinset 0 v =
      if v = 0 then {1} else if v = 1 then {2} else ∅ := by
  ext w
  rw [IsTree.mem_childrenFinset_iff, isChild_pathGraph_add_one_iff]
  fin_cases v <;> fin_cases w <;> simp

private theorem leavesFinset_pathGraph_two :
    (isTree_pathGraph_add_one 1).leavesFinset 0 = {1} := by
  ext u
  rw [IsTree.mem_leavesFinset_iff, IsTree.isLeaf_iff, Finset.mem_singleton]
  simp only [isChild_pathGraph_add_one_iff]
  fin_cases u <;> simp

private theorem childrenFinset_pathGraph_two (v : Fin 2) :
    (isTree_pathGraph_add_one 1).childrenFinset 0 v = if v = 0 then {1} else ∅ := by
  ext w
  rw [IsTree.mem_childrenFinset_iff, isChild_pathGraph_add_one_iff]
  fin_cases v <;> fin_cases w <;> simp

/-- Positive witness on `pathGraph 3` rooted at `0` with constant weight `1 / 2`: all hypotheses
of weighted Kraft's inequality hold, and the leaf path-weight sum equals `1 / 4 ≤ 1`. -/
theorem kraft_witness_pathGraph_three :
    let hG := isTree_pathGraph_add_one 2
    let p : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ 1 / 2
    (∀ v w, hG.IsChild 0 v w → 0 ≤ p v w) ∧
      (∀ v : Fin 3, ∑ w ∈ hG.childrenFinset 0 v, p v w ≤ 1) ∧
      ∑ u ∈ hG.leavesFinset 0, hG.pathWeight 0 p u = 1 / 4 ∧
      ∑ u ∈ hG.leavesFinset 0, hG.pathWeight 0 p u ≤ 1 := by
  intro hG p
  have hnonneg : ∀ v w, hG.IsChild 0 v w → 0 ≤ p v w := fun _ _ _ ↦ by norm_num [p]
  have hsum : ∀ v : Fin 3, ∑ w ∈ hG.childrenFinset 0 v, p v w ≤ 1 := fun v ↦ by
    rw [childrenFinset_pathGraph_three v]
    fin_cases v <;> norm_num [p]
  have hc01 : hG.IsChild 0 0 1 := isChild_pathGraph_add_one_iff.mpr rfl
  have hc12 : hG.IsChild 0 1 2 := isChild_pathGraph_add_one_iff.mpr rfl
  have hval : ∑ u ∈ hG.leavesFinset 0, hG.pathWeight 0 p u = 1 / 4 := by
    rw [leavesFinset_pathGraph_three, Finset.sum_singleton,
      hG.pathWeight_of_isChild 0 p hc12, hG.pathWeight_of_isChild 0 p hc01,
      hG.pathWeight_root]
    norm_num [p]
  exact ⟨hnonneg, hsum, hval, by linarith⟩

/-- Concrete variable-depth binary prefix tree `{[], [false], [true], [true, false], [true, true]}`.
-/
def kraftSampleWords : Finset (List Bool) :=
  {[], [false], [true], [true, false], [true, true]}

private theorem kraftSampleWords_drop_aux :
    ∀ u ∈ kraftSampleWords, u ≠ [] → u.dropLast ∈ kraftSampleWords := by
  decide

private theorem kraftSampleWords_leaf_aux :
    ∀ u ∈ kraftSampleWords,
      (∀ a : Bool, u ++ [a] ∉ kraftSampleWords) ↔
        u = [false] ∨ u = [true, false] ∨ u = [true, true] := by
  decide

/-- Positive witness on the variable-depth binary prefix tree `kraftSampleWords`: its leaves are
`[false]`, `[true, false]`, `[true, true]` (depths `1, 2, 2`), and the binary Kraft sum equals `1`
with equality. -/
theorem kraft_witness_prefixTree_binary :
    let hmem : ([] : List Bool) ∈ kraftSampleWords := by decide
    let hpref : ∀ w ∈ kraftSampleWords, ([] : List Bool) <+: w := fun _ _ ↦ List.nil_prefix
    let hdrop : ∀ (w : List Bool) (a : Bool), w ++ [a] ∈ kraftSampleWords →
        ([] : List Bool).length ≤ w.length → w ∈ kraftSampleWords := by
      intro w a hmem_wa _
      have hdl : w = (w ++ [a]).dropLast := by simp
      rw [hdl]
      exact kraftSampleWords_drop_aux (w ++ [a]) hmem_wa (by simp)
    let hT := isTree_prefixTreeGraph kraftSampleWords [] hmem hpref hdrop
    let root : kraftSampleWords := ⟨[], hmem⟩
    ∑ u ∈ hT.leavesFinset root,
        ((2 : ℝ)⁻¹) ^ (prefixTreeGraph kraftSampleWords).vertexLength root u = 1 := by
  intro hmem hpref hdrop hT root
  let wF : kraftSampleWords := ⟨[false], by decide⟩
  let wTF : kraftSampleWords := ⟨[true, false], by decide⟩
  let wTT : kraftSampleWords := ⟨[true, true], by decide⟩
  have hleaves : hT.leavesFinset root = {wF, wTF, wTT} := by
    ext u
    rw [IsTree.mem_leavesFinset_iff,
      isLeaf_prefixTreeGraph_iff kraftSampleWords [] hmem hpref hdrop]
    rcases u with ⟨u, hu⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, wF, wTF, wTT]
    exact kraftSampleWords_leaf_aux u hu
  have h12 : wF ≠ wTF := by decide
  have h13 : wF ≠ wTT := by decide
  have h23 : wTF ≠ wTT := by decide
  rw [hleaves, Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
    Finset.sum_singleton]
  rw [vertexLength_prefixTreeGraph kraftSampleWords [] hmem hpref hdrop wF]
  rw [vertexLength_prefixTreeGraph kraftSampleWords [] hmem hpref hdrop wTF]
  rw [vertexLength_prefixTreeGraph kraftSampleWords [] hmem hpref hdrop wTT]
  norm_num [wF, wTF, wTT]

/-- Sharpness counterexample for the child-sum bound `∑ w, p v w ≤ 1`: on `pathGraph 2` rooted
at `0` with constant weight `2`, all weights are nonnegative, yet the leaf sum is `2 > 1`. -/
theorem kraft_sharp_sum_gt_one_pathGraph_two :
    let hG := isTree_pathGraph_add_one 1
    let p : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 2
    (∀ v w, hG.IsChild 0 v w → 0 ≤ p v w) ∧
      ¬ (∀ v : Fin 2, ∑ w ∈ hG.childrenFinset 0 v, p v w ≤ 1) ∧
      ∑ u ∈ hG.leavesFinset 0, hG.pathWeight 0 p u = 2 ∧
      ¬ (∑ u ∈ hG.leavesFinset 0, hG.pathWeight 0 p u ≤ 1) := by
  intro hG p
  have hnonneg : ∀ v w, hG.IsChild 0 v w → 0 ≤ p v w := fun _ _ _ ↦ by norm_num [p]
  have hnot_sum : ¬ (∀ v : Fin 2, ∑ w ∈ hG.childrenFinset 0 v, p v w ≤ 1) := by
    intro h
    have h0 := h 0
    rw [childrenFinset_pathGraph_two 0] at h0
    norm_num [p] at h0
  have hc01 : hG.IsChild 0 0 1 := isChild_pathGraph_add_one_iff.mpr rfl
  have hval : ∑ u ∈ hG.leavesFinset 0, hG.pathWeight 0 p u = 2 := by
    rw [leavesFinset_pathGraph_two, Finset.sum_singleton, hG.pathWeight_of_isChild 0 p hc01,
      hG.pathWeight_root]
    norm_num [p]
  exact ⟨hnonneg, hnot_sum, hval, by linarith⟩

/-- Sharpness counterexample for nonnegativity (`∀ v w, IsChild o v w → 0 ≤ p v w`): on
`pathGraph 3` rooted at `0` with constant weight `-2`, the child-sum bound `∑ w, p v w ≤ 1` holds
at every vertex, yet the leaf sum is `(-2) * (-2) = 4 > 1`. -/
theorem kraft_sharp_neg_weight_pathGraph_three :
    let hG := isTree_pathGraph_add_one 2
    let p : Fin 3 → Fin 3 → ℝ := fun _ _ ↦ -2
    (∀ v : Fin 3, ∑ w ∈ hG.childrenFinset 0 v, p v w ≤ 1) ∧
      ¬ (∀ v w, hG.IsChild 0 v w → 0 ≤ p v w) ∧
      ∑ u ∈ hG.leavesFinset 0, hG.pathWeight 0 p u = 4 ∧
      ¬ (∑ u ∈ hG.leavesFinset 0, hG.pathWeight 0 p u ≤ 1) := by
  intro hG p
  have hsum : ∀ v : Fin 3, ∑ w ∈ hG.childrenFinset 0 v, p v w ≤ 1 := fun v ↦ by
    rw [childrenFinset_pathGraph_three v]
    fin_cases v <;> norm_num [p]
  have hc01 : hG.IsChild 0 0 1 := isChild_pathGraph_add_one_iff.mpr rfl
  have hc12 : hG.IsChild 0 1 2 := isChild_pathGraph_add_one_iff.mpr rfl
  have hnot_nonneg : ¬ (∀ v w, hG.IsChild 0 v w → 0 ≤ p v w) := by
    intro h
    have h01 := h 0 1 hc01
    norm_num [p] at h01
  have hval : ∑ u ∈ hG.leavesFinset 0, hG.pathWeight 0 p u = 4 := by
    rw [leavesFinset_pathGraph_three, Finset.sum_singleton,
      hG.pathWeight_of_isChild 0 p hc12, hG.pathWeight_of_isChild 0 p hc01,
      hG.pathWeight_root]
    norm_num [p]
  exact ⟨hsum, hnot_nonneg, hval, by linarith⟩

/-- Prefix-closed depth-2 word set `{[], [false], [true], [true, false]}` used to exhibit a
single negative-weight branch violating Kraft's inequality. -/
def kraftNegBranchWords : Finset (List Bool) :=
  {[], [false], [true], [true, false]}

private theorem kraftNegBranchWords_drop_aux :
    ∀ u ∈ kraftNegBranchWords, u ≠ [] → u.dropLast ∈ kraftNegBranchWords := by
  decide

private theorem kraftNegBranchWords_ch_root_aux :
    ∀ w ∈ kraftNegBranchWords, (∃ a : Bool, [] ++ [a] = w) ↔ w = [false] ∨ w = [true] := by
  decide

private theorem kraftNegBranchWords_ch_F_aux :
    ∀ w ∈ kraftNegBranchWords, ¬ ∃ a : Bool, [false] ++ [a] = w := by
  decide

private theorem kraftNegBranchWords_ch_T_aux :
    ∀ w ∈ kraftNegBranchWords, (∃ a : Bool, [true] ++ [a] = w) ↔ w = [true, false] := by
  decide

private theorem kraftNegBranchWords_ch_TF_aux :
    ∀ w ∈ kraftNegBranchWords, ¬ ∃ a : Bool, [true, false] ++ [a] = w := by
  decide

private theorem kraftNegBranchWords_cases_aux :
    ∀ v ∈ kraftNegBranchWords,
      v = [] ∨ v = [false] ∨ v = [true] ∨ v = [true, false] := by
  decide

private theorem kraftNegBranchWords_leaf_aux :
    ∀ u ∈ kraftNegBranchWords,
      (∀ a : Bool, u ++ [a] ∉ kraftNegBranchWords) ↔ u = [false] ∨ u = [true, false] := by
  decide

/-- Single-negative-branch sharpness counterexample on `kraftNegBranchWords`: assigning weights
`[] ⟶ [false]` weight `2`, `[] ⟶ [true]` weight `-1`, and `[true] ⟶ [true, false]` weight `0`
satisfies `∑ w, p v w ≤ 1` at every vertex (and fails nonnegativity on only one edge), yet the
leaf sum equals `2 > 1`. -/
theorem kraft_sharp_single_neg_branch :
    let hmem : ([] : List Bool) ∈ kraftNegBranchWords := by decide
    let hpref : ∀ w ∈ kraftNegBranchWords, ([] : List Bool) <+: w := fun _ _ ↦ List.nil_prefix
    let hdrop : ∀ (w : List Bool) (a : Bool), w ++ [a] ∈ kraftNegBranchWords →
        ([] : List Bool).length ≤ w.length → w ∈ kraftNegBranchWords := by
      intro w a hmem_wa _
      have hdl : w = (w ++ [a]).dropLast := by simp
      rw [hdl]
      exact kraftNegBranchWords_drop_aux (w ++ [a]) hmem_wa (by simp)
    let hT := isTree_prefixTreeGraph kraftNegBranchWords [] hmem hpref hdrop
    let root : kraftNegBranchWords := ⟨[], hmem⟩
    let p : kraftNegBranchWords → kraftNegBranchWords → ℝ := fun _ w ↦
      if w.val = [false] then 2 else if w.val = [true] then -1 else 0
    (∀ v : kraftNegBranchWords, ∑ w ∈ hT.childrenFinset root v, p v w ≤ 1) ∧
      ¬ (∀ v w, hT.IsChild root v w → 0 ≤ p v w) ∧
      ∑ u ∈ hT.leavesFinset root, hT.pathWeight root p u = 2 ∧
      ¬ (∑ u ∈ hT.leavesFinset root, hT.pathWeight root p u ≤ 1) := by
  intro hmem hpref hdrop hT root p
  let wF : kraftNegBranchWords := ⟨[false], by decide⟩
  let wT : kraftNegBranchWords := ⟨[true], by decide⟩
  let wTF : kraftNegBranchWords := ⟨[true, false], by decide⟩
  have hch_root : hT.childrenFinset root root = {wF, wT} := by
    ext w
    rw [hT.mem_childrenFinset_iff,
      isChild_prefixTreeGraph_iff kraftNegBranchWords [] hmem hpref hdrop]
    rcases w with ⟨w, hw⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, root, wF, wT]
    exact kraftNegBranchWords_ch_root_aux w hw
  have hch_F : hT.childrenFinset root wF = ∅ := by
    ext w
    rw [hT.mem_childrenFinset_iff,
      isChild_prefixTreeGraph_iff kraftNegBranchWords [] hmem hpref hdrop]
    rcases w with ⟨w, hw⟩
    simp only [Finset.notMem_empty, iff_false, wF]
    exact kraftNegBranchWords_ch_F_aux w hw
  have hch_T : hT.childrenFinset root wT = {wTF} := by
    ext w
    rw [hT.mem_childrenFinset_iff,
      isChild_prefixTreeGraph_iff kraftNegBranchWords [] hmem hpref hdrop]
    rcases w with ⟨w, hw⟩
    simp only [Finset.mem_singleton, Subtype.mk.injEq, wT, wTF]
    exact kraftNegBranchWords_ch_T_aux w hw
  have hch_TF : hT.childrenFinset root wTF = ∅ := by
    ext w
    rw [hT.mem_childrenFinset_iff,
      isChild_prefixTreeGraph_iff kraftNegBranchWords [] hmem hpref hdrop]
    rcases w with ⟨w, hw⟩
    simp only [Finset.notMem_empty, iff_false, wTF]
    exact kraftNegBranchWords_ch_TF_aux w hw
  have hFT : wF ≠ wT := by decide
  have hsum : ∀ v : kraftNegBranchWords, ∑ w ∈ hT.childrenFinset root v, p v w ≤ 1 := by
    rintro ⟨v, hv⟩
    rcases kraftNegBranchWords_cases_aux v hv with rfl | rfl | rfl | rfl
    · change ∑ w ∈ hT.childrenFinset root root, p root w ≤ 1
      rw [hch_root, Finset.sum_pair hFT]
      norm_num [p, wF, wT]
    · change ∑ w ∈ hT.childrenFinset root wF, p wF w ≤ 1
      rw [hch_F]
      norm_num
    · change ∑ w ∈ hT.childrenFinset root wT, p wT w ≤ 1
      rw [hch_T, Finset.sum_singleton]
      norm_num [p, wTF]
    · change ∑ w ∈ hT.childrenFinset root wTF, p wTF w ≤ 1
      rw [hch_TF]
      norm_num
  have hc_root_T : hT.IsChild root root wT :=
    (isChild_prefixTreeGraph_iff kraftNegBranchWords [] hmem hpref hdrop).mpr ⟨true, rfl⟩
  have hc_root_F : hT.IsChild root root wF :=
    (isChild_prefixTreeGraph_iff kraftNegBranchWords [] hmem hpref hdrop).mpr ⟨false, rfl⟩
  have hc_T_TF : hT.IsChild root wT wTF :=
    (isChild_prefixTreeGraph_iff kraftNegBranchWords [] hmem hpref hdrop).mpr ⟨false, rfl⟩
  have hnot_nonneg : ¬ (∀ v w, hT.IsChild root v w → 0 ≤ p v w) := by
    intro h
    have hneg := h root wT hc_root_T
    norm_num [p, wT] at hneg
  have hleaves : hT.leavesFinset root = {wF, wTF} := by
    ext u
    rw [IsTree.mem_leavesFinset_iff,
      isLeaf_prefixTreeGraph_iff kraftNegBranchWords [] hmem hpref hdrop]
    rcases u with ⟨u, hu⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq, wF, wTF]
    exact kraftNegBranchWords_leaf_aux u hu
  have hFTF : wF ≠ wTF := by decide
  have hval : ∑ u ∈ hT.leavesFinset root, hT.pathWeight root p u = 2 := by
    rw [hleaves, Finset.sum_pair hFTF,
      hT.pathWeight_of_isChild root p hc_root_F,
      hT.pathWeight_of_isChild root p hc_T_TF,
      hT.pathWeight_of_isChild root p hc_root_T,
      hT.pathWeight_root]
    norm_num [p, wF, wT, wTF]
  exact ⟨hsum, hnot_nonneg, hval, by linarith⟩

end Witnesses

end SimpleGraph
