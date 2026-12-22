module

public import Mathlib.Data.Matrix.Block

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Binary Cluster Trees and Hierarchical Matrix Tessellations

Reusable foundations for binary cluster trees on finite index sets `Fin N` with `L + 1` levels
(`0, 1, ..., L`), induced level partitions, sibling-pair off-diagonal block tessellations, and
uniform power-of-two cluster trees:

1. **Binary tree navigation (`leftChild`, `rightChild`, `parentNode`, `siblingNode`)**:
   level-indexed node navigation on `Fin (2 ^ ℓ)` with involution, distinctness, and
   parent-child characterization lemmas.
2. **Cluster trees (`Matrix.ClusterTree`)**: binary trees of depth `L` over `Fin N` in which
   every node owns a nonempty consecutive interval subset of `Fin N`, the root owns `Finset.univ`,
   and each parent splits into the disjoint union of its two children.
3. **Level partitions and tessellation**: proofs that the `2 ^ ℓ` nodes at every level `ℓ` form
   a pairwise disjoint partition of `Fin N`, yielding `2 ^ L ≤ N`, the exact off-diagonal block
   count `2 ^ (L + 1) - 2`, a mutually exclusive entrywise tessellation of `Fin N × Fin N` into
   leaf diagonal blocks and sibling off-diagonal blocks, and canonical `Equiv` bridges
   `ClusterTree.childrenEquiv`, `ClusterTree.levelEquiv`, and `ClusterTree.rootEquiv`.
4. **Uniform cluster trees (`Matrix.uniformClusterTree`)**: canonical equal-sized partitioning
   of `Fin (m * 2 ^ L)` (`0 < m`) into consecutive intervals of size `m * 2 ^ (L - ℓ)`.

## Main declarations

- `Matrix.leftChild`, `Matrix.rightChild`, `Matrix.parentNode`, `Matrix.siblingNode`.
- `Matrix.IsConsecutiveSubset`, `Matrix.ClusterTree`.
- `Matrix.ClusterTree.level_pairwiseDisjoint`, `Matrix.ClusterTree.level_biUnion_eq_univ`,
  `Matrix.ClusterTree.existsUnique_node_at_level`, `Matrix.ClusterTree.two_pow_le`,
  `Matrix.ClusterTree.card_sibling_pairs_eq`, `Matrix.ClusterTree.tessellation_dichotomy`.
- `Matrix.ClusterTree.nodeSubmatrix`, `Matrix.ClusterTree.leafBlock`,
  `Matrix.ClusterTree.offDiagBlock`, `Matrix.ClusterTree.childrenEquiv`,
  `Matrix.ClusterTree.levelEquiv`, `Matrix.ClusterTree.rootEquiv`,
  `Matrix.ClusterTree.nodeSubmatrix_submatrix_childrenEquiv`.
- `Matrix.uniformClusterTree`, `Matrix.uniformClusterTree_nodes_card`.

## References

* Chao Chen, Per-Gunnar Martinsson, *Solving Linear Systems on a GPU with Hierarchically
  Off-Diagonal Low-Rank Approximations*, arXiv:2208.06290 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace Matrix

/-! ### 1. Binary tree node navigation on `Fin (2 ^ ℓ)` -/

section TreeNavigation

/-- Left child index `2 * j` at level `ℓ + 1` of node `j` at level `ℓ`. -/
def leftChild {ℓ : ℕ} (j : Fin (2 ^ ℓ)) : Fin (2 ^ (ℓ + 1)) :=
  ⟨2 * j.val, by rw [pow_succ']; omega⟩

/-- Right child index `2 * j + 1` at level `ℓ + 1` of node `j` at level `ℓ`. -/
def rightChild {ℓ : ℕ} (j : Fin (2 ^ ℓ)) : Fin (2 ^ (ℓ + 1)) :=
  ⟨2 * j.val + 1, by rw [pow_succ']; omega⟩

/-- Parent index `j / 2` at level `ℓ` of node `j` at level `ℓ + 1`. -/
def parentNode {ℓ : ℕ} (j : Fin (2 ^ (ℓ + 1))) : Fin (2 ^ ℓ) :=
  ⟨j.val / 2, Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact j.isLt)⟩

/-- Sibling index at level `ℓ + 1`, exchanging `leftChild k` and `rightChild k`. -/
def siblingNode {ℓ : ℕ} (j : Fin (2 ^ (ℓ + 1))) : Fin (2 ^ (ℓ + 1)) :=
  if hmod : j.val % 2 = 0 then
    ⟨j.val + 1, by
      have hlt : j.val < 2 * 2 ^ ℓ := by rw [← pow_succ']; exact j.isLt
      calc j.val + 1 < 2 * 2 ^ ℓ := by omega
        _ = 2 ^ (ℓ + 1) := (pow_succ' 2 ℓ).symm⟩
  else
    ⟨j.val - 1, by omega⟩

@[simp, grind =]
theorem leftChild_val {ℓ : ℕ} (j : Fin (2 ^ ℓ)) : (leftChild j).val = 2 * j.val := by rfl

@[simp, grind =]
theorem rightChild_val {ℓ : ℕ} (j : Fin (2 ^ ℓ)) : (rightChild j).val = 2 * j.val + 1 := by rfl

@[simp, grind =]
theorem parentNode_val {ℓ : ℕ} (j : Fin (2 ^ (ℓ + 1))) : (parentNode j).val = j.val / 2 := by rfl

@[simp, grind =]
theorem parentNode_leftChild {ℓ : ℕ} (j : Fin (2 ^ ℓ)) :
    parentNode (leftChild j) = j := by ext; simp

@[simp, grind =]
theorem parentNode_rightChild {ℓ : ℕ} (j : Fin (2 ^ ℓ)) :
    parentNode (rightChild j) = j := by ext; simp; omega

@[simp, grind =]
theorem siblingNode_leftChild {ℓ : ℕ} (j : Fin (2 ^ ℓ)) :
    siblingNode (leftChild j) = rightChild j := by
  ext; have hmod : (leftChild j).val % 2 = 0 := by simp
  rw [siblingNode]; split_ifs; rfl

@[simp, grind =]
theorem siblingNode_rightChild {ℓ : ℕ} (j : Fin (2 ^ ℓ)) :
    siblingNode (rightChild j) = leftChild j := by
  ext; have hmod : ¬ (rightChild j).val % 2 = 0 := by simp
  rw [siblingNode]; split_ifs; simp

/-- The left and right children of any parent node are distinct. -/
theorem leftChild_ne_rightChild {ℓ : ℕ} (j : Fin (2 ^ ℓ)) :
    leftChild j ≠ rightChild j := by
  intro h; have hv := congrArg Fin.val h; simp at hv

/-- Left-child indexing is injective. -/
theorem leftChild_inj {ℓ : ℕ} {j₁ j₂ : Fin (2 ^ ℓ)}
    (h : leftChild j₁ = leftChild j₂) : j₁ = j₂ := by
  ext; have hv := congrArg Fin.val h; simp at hv; omega

/-- Right-child indexing is injective. -/
theorem rightChild_inj {ℓ : ℕ} {j₁ j₂ : Fin (2 ^ ℓ)}
    (h : rightChild j₁ = rightChild j₂) : j₁ = j₂ := by
  ext; have hv := congrArg Fin.val h; simp at hv; omega

/-- No left child equals any right child at the same tree level. -/
theorem leftChild_ne_rightChild_of_any {ℓ : ℕ} (j₁ j₂ : Fin (2 ^ ℓ)) :
    leftChild j₁ ≠ rightChild j₂ := by
  intro h; have hv := congrArg Fin.val h; simp at hv; omega

/-- Every node at level `ℓ + 1` is either the left or right child of its `parentNode`. -/
theorem eq_leftChild_or_rightChild {ℓ : ℕ} (k : Fin (2 ^ (ℓ + 1))) :
    k = leftChild (parentNode k) ∨ k = rightChild (parentNode k) := by
  by_cases hpar : k.val % 2 = 0
  · left; ext; simp; omega
  · right; ext; simp; omega

@[simp, grind =]
theorem siblingNode_siblingNode {ℓ : ℕ} (k : Fin (2 ^ (ℓ + 1))) :
    siblingNode (siblingNode k) = k := by
  rcases eq_leftChild_or_rightChild k with h | h <;> rw [h] <;> simp

/-- Every node at level `ℓ + 1` is distinct from its sibling. -/
theorem siblingNode_ne {ℓ : ℕ} (k : Fin (2 ^ (ℓ + 1))) : siblingNode k ≠ k := by
  rcases eq_leftChild_or_rightChild k with h | h <;> rw [h]
  · simp [(leftChild_ne_rightChild _).symm]
  · simp [leftChild_ne_rightChild]

@[simp, grind =]
theorem parentNode_siblingNode {ℓ : ℕ} (k : Fin (2 ^ (ℓ + 1))) :
    parentNode (siblingNode k) = parentNode k := by
  rcases eq_leftChild_or_rightChild k with h | h <;> rw [h] <;> simp

end TreeNavigation

/-! ### 2. Binary cluster trees (`Matrix.ClusterTree`) and level partitions -/

section ClusterTreeDef

/-- A finite subset `s : Finset (Fin N)` is *consecutive* if it is closed under order intervals
`a ≤ b ≤ c` with `a, c ∈ s`. -/
def IsConsecutiveSubset {N : ℕ} (s : Finset (Fin N)) : Prop :=
  ∀ a ∈ s, ∀ c ∈ s, ∀ b : Fin N, a ≤ b → b ≤ c → b ∈ s

theorem isConsecutiveSubset_def {N : ℕ} (s : Finset (Fin N)) :
    IsConsecutiveSubset s ↔ ∀ a ∈ s, ∀ c ∈ s, ∀ b : Fin N, a ≤ b → b ≤ c → b ∈ s :=
  by rfl

/-- The full index set `Finset.univ` is consecutive. -/
theorem isConsecutiveSubset_univ {N : ℕ} : IsConsecutiveSubset (Finset.univ : Finset (Fin N)) := by
  exact fun _ _ _ _ b _ _ ↦ Finset.mem_univ b

/-- Any half-open coordinate interval `{i : Fin N | lo ≤ i.val ∧ i.val < hi}` is consecutive. -/
theorem isConsecutiveSubset_Ico {N : ℕ} (lo hi : ℕ) :
    IsConsecutiveSubset (Finset.univ.filter fun i : Fin N ↦ lo ≤ i.val ∧ i.val < hi) := by
  intro a ha c hc b hab hbc
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hc ⊢
  exact ⟨le_trans ha.1 hab, lt_of_le_of_lt hbc hc.2⟩

/-- A nonempty subset of `Fin N` is consecutive if and only if it is an order interval
`{x : Fin N | lo ≤ x ∧ x ≤ hi}`. -/
theorem isConsecutiveSubset_iff_exists_interval {N : ℕ} {s : Finset (Fin N)} (hs : s.Nonempty) :
    IsConsecutiveSubset s ↔
      ∃ lo hi : Fin N, s = Finset.univ.filter (fun x : Fin N ↦ lo ≤ x ∧ x ≤ hi) := by
  refine ⟨fun h ↦ ⟨s.min' hs, s.max' hs, Finset.ext fun x ↦ ?_⟩, ?_⟩
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hx ↦ ⟨s.min'_le x hx, s.le_max' x hx⟩,
      fun ⟨h1, h2⟩ ↦ h _ (s.min'_mem hs) _ (s.max'_mem hs) x h1 h2⟩
  · rintro ⟨lo, hi, rfl⟩ a ha c hc b hab hbc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hc ⊢
    exact ⟨le_trans ha.1 hab, le_trans hbc hc.2⟩

/-- A binary cluster tree of depth `L` over index set `Fin N`. There are `L + 1` levels
`0, 1, ..., L`, with `2 ^ ℓ` nodes at level `ℓ`. Every node owns a nonempty consecutive subset
of `Fin N`, the root owns all of `Fin N`, and every parent equals the disjoint union of its two
children. -/
@[ext]
structure ClusterTree (N L : ℕ) where
  /-- Index subset `nodes ℓ j` owned by node `j` at level `ℓ`. -/
  nodes : (ℓ : Fin (L + 1)) → Fin (2 ^ ℓ.val) → Finset (Fin N)
  /-- Every node owns a nonempty index subset. -/
  nonempty : ∀ ℓ j, (nodes ℓ j).Nonempty
  /-- Every node owns a consecutive subset of `Fin N`. -/
  consecutive : ∀ ℓ j, IsConsecutiveSubset (nodes ℓ j)
  /-- The root node at level `0` owns the entire index set `Fin N`. -/
  root_eq : nodes ⟨0, Nat.zero_lt_succ L⟩ ⟨0, by simp⟩ = Finset.univ
  /-- Each parent node's subset is the union of its two children's subsets. -/
  union_children : ∀ (ℓ : ℕ) (hℓ : ℓ < L) (j : Fin (2 ^ ℓ)),
    nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (leftChild j) ∪
      nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (rightChild j) =
      nodes ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩ j
  /-- Sibling children of the same parent own disjoint subsets. -/
  disjoint_children : ∀ (ℓ : ℕ) (hℓ : ℓ < L) (j : Fin (2 ^ ℓ)),
    Disjoint (nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (leftChild j))
      (nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (rightChild j))

end ClusterTreeDef

namespace ClusterTree

section PartitionProperties

variable {N L : ℕ} (T : ClusterTree N L)

/-- Every index in a child node belongs to its parent node. -/
theorem subset_parent {ℓ : ℕ} (hℓ : ℓ < L) (k : Fin (2 ^ (ℓ + 1))) :
    T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ k ⊆
      T.nodes ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩ (parentNode k) := by
  rcases eq_leftChild_or_rightChild k with hk | hk
  · rw [← T.union_children ℓ hℓ (parentNode k)]
    nth_rw 1 [hk]
    exact Finset.subset_union_left
  · rw [← T.union_children ℓ hℓ (parentNode k)]
    nth_rw 1 [hk]
    exact Finset.subset_union_right

/-- Any two distinct nodes at level `ℓ` own disjoint index subsets. -/
theorem level_pairwiseDisjoint :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L),
      (Set.univ : Set (Fin (2 ^ ℓ))).PairwiseDisjoint (T.nodes ⟨ℓ, Nat.lt_succ_of_le hℓ⟩)
  | 0, _ => by
      intro j₁ _ j₂ _ hne
      exfalso; apply hne; ext; omega
  | ℓ + 1, hℓ => by
      have hℓ' : ℓ ≤ L := Nat.le_of_succ_le hℓ
      have hℓ_lt : ℓ < L := hℓ
      have ih := level_pairwiseDisjoint ℓ hℓ'
      intro k₁ _ k₂ _ hne
      by_cases hp : parentNode k₁ = parentNode k₂
      · rcases eq_leftChild_or_rightChild k₁ with hk₁ | hk₁ <;>
          rcases eq_leftChild_or_rightChild k₂ with hk₂ | hk₂
        · exfalso; apply hne; rw [hk₁, hk₂, hp]
        · rw [hk₁, hk₂, hp]; exact T.disjoint_children ℓ hℓ_lt (parentNode k₂)
        · rw [hk₁, hk₂, hp]; exact (T.disjoint_children ℓ hℓ_lt (parentNode k₂)).symm
        · exfalso; apply hne; rw [hk₁, hk₂, hp]
      · have hpar_disj := ih (Set.mem_univ (parentNode k₁)) (Set.mem_univ (parentNode k₂)) hp
        exact Finset.disjoint_of_subset_left (T.subset_parent hℓ_lt k₁)
          (Finset.disjoint_of_subset_right (T.subset_parent hℓ_lt k₂) hpar_disj)

/-- At every level `ℓ`, the subsets owned by all `2 ^ ℓ` nodes cover `Fin N`. -/
theorem level_biUnion_eq_univ :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L),
      Finset.univ.biUnion (T.nodes ⟨ℓ, Nat.lt_succ_of_le hℓ⟩) = (Finset.univ : Finset (Fin N))
  | 0, hℓ => by
      have h0 : (⟨0, Nat.lt_succ_of_le hℓ⟩ : Fin (L + 1)) = ⟨0, Nat.zero_lt_succ L⟩ := by rfl
      rw [h0]
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨0, by simp⟩, ?_⟩⟩
      rw [T.root_eq]
      exact Finset.mem_univ i
  | ℓ + 1, hℓ => by
      have hℓ_lt : ℓ < L := hℓ
      have ih := level_biUnion_eq_univ ℓ (Nat.le_of_succ_le hℓ)
      ext i
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · intro _; trivial
      · intro _
        have hi : i ∈ Finset.univ.biUnion (T.nodes ⟨ℓ, Nat.lt_succ_of_lt hℓ_lt⟩) := by
          rw [ih]; exact Finset.mem_univ i
        rw [Finset.mem_biUnion] at hi
        rcases hi with ⟨j, _, hij⟩
        rw [← T.union_children ℓ hℓ_lt j, Finset.mem_union] at hij
        rcases hij with hij | hij
        · exact ⟨leftChild j, hij⟩
        · exact ⟨rightChild j, hij⟩

/-- Every index `i : Fin N` belongs to a unique node at every level `ℓ`. -/
theorem existsUnique_node_at_level (ℓ : Fin (L + 1)) (i : Fin N) :
    ∃! j : Fin (2 ^ ℓ.val), i ∈ T.nodes ℓ j := by
  have hcover := T.level_biUnion_eq_univ ℓ.val (Nat.le_of_lt_succ ℓ.isLt)
  have hmem : i ∈ Finset.univ.biUnion (T.nodes ℓ) := by
    rw [hcover]; exact Finset.mem_univ i
  rw [Finset.mem_biUnion] at hmem
  rcases hmem with ⟨j, _, hij⟩
  refine ⟨j, hij, fun j' hij' ↦ ?_⟩
  by_contra hne
  have hdisj := T.level_pairwiseDisjoint ℓ.val (Nat.le_of_lt_succ ℓ.isLt)
    (Set.mem_univ j') (Set.mem_univ j) hne
  exact (Finset.disjoint_left.mp hdisj hij') hij

/-- The unique node at level `ℓ` containing index `i : Fin N`. -/
noncomputable def nodeAt (ℓ : Fin (L + 1)) (i : Fin N) : Fin (2 ^ ℓ.val) :=
  Classical.choose (T.existsUnique_node_at_level ℓ i)

@[simp]
theorem mem_nodes_nodeAt (ℓ : Fin (L + 1)) (i : Fin N) :
    i ∈ T.nodes ℓ (T.nodeAt ℓ i) := by
  exact (Classical.choose_spec (T.existsUnique_node_at_level ℓ i)).1

theorem nodeAt_eq_iff {ℓ : Fin (L + 1)} {i : Fin N} {j : Fin (2 ^ ℓ.val)} :
    T.nodeAt ℓ i = j ↔ i ∈ T.nodes ℓ j := by
  exact ⟨fun h ↦ h ▸ T.mem_nodes_nodeAt ℓ i,
    fun h ↦ ((Classical.choose_spec (T.existsUnique_node_at_level ℓ i)).2 j h).symm⟩

@[simp, grind =]
theorem parentNode_nodeAt {ℓ : ℕ} (hℓ : ℓ < L) (i : Fin N) :
    parentNode (T.nodeAt ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ i) =
      T.nodeAt ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩ i := by
  symm
  rw [T.nodeAt_eq_iff]
  exact T.subset_parent hℓ _ (T.mem_nodes_nodeAt ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ i)

/-- Sum of node subset cardinalities at any level `ℓ` equals `N`. -/
theorem sum_nodes_card_eq (ℓ : Fin (L + 1)) :
    (∑ j : Fin (2 ^ ℓ.val), (T.nodes ℓ j).card) = N := by
  have hdisj := T.level_pairwiseDisjoint ℓ.val (Nat.le_of_lt_succ ℓ.isLt)
  rw [← Finset.card_biUnion (fun a _ b _ hab ↦ hdisj (Set.mem_univ a) (Set.mem_univ b) hab),
    T.level_biUnion_eq_univ ℓ.val (Nat.le_of_lt_succ ℓ.isLt), Finset.card_univ, Fintype.card_fin]

/-- Parent node cardinality equals the sum of its two children's cardinalities. -/
theorem nodes_card_eq_sum_children {ℓ : ℕ} (hℓ : ℓ < L) (j : Fin (2 ^ ℓ)) :
    (T.nodes ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩ j).card =
      (T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (leftChild j)).card +
        (T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (rightChild j)).card := by
  rw [← T.union_children ℓ hℓ j, Finset.card_union_of_disjoint (T.disjoint_children ℓ hℓ j)]

/-- A cluster tree of depth `L` over `Fin N` forces `2 ^ L ≤ N`. -/
theorem two_pow_le (T : ClusterTree N L) : 2 ^ L ≤ N := by
  have h1 : 2 ^ L = ∑ _j : Fin (2 ^ L), 1 := by simp
  calc 2 ^ L = ∑ _j : Fin (2 ^ L), 1 := h1
    _ ≤ ∑ j : Fin (2 ^ L), (T.nodes ⟨L, Nat.lt_succ_self L⟩ j).card := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact Nat.succ_le_of_lt (Finset.card_pos.mpr (T.nonempty ⟨L, Nat.lt_succ_self L⟩ j))
    _ = N := T.sum_nodes_card_eq ⟨L, Nat.lt_succ_self L⟩

/-- There are exactly `2 ^ L` leaf nodes in a depth-`L` cluster tree. -/
theorem card_leaves_eq : Fintype.card (Fin (2 ^ L)) = 2 ^ L := by
  exact Fintype.card_fin (2 ^ L)

/-- There are `2 ^ (L + 1) - 2` ordered sibling pairs across levels `1, ..., L`. -/
theorem card_sibling_pairs_eq (L : ℕ) : (∑ ℓ : Fin L, 2 * 2 ^ ℓ.val) = 2 ^ (L + 1) - 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      have hpow : 2 ≤ 2 ^ (L + 1) := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by omega) (Nat.succ_pos L)
      rw [pow_succ (2 : ℕ) (L + 1)]
      omega

private lemma climb_ancestors (T : ClusterTree N L) (i j : Fin N) :
    ∀ (d : ℕ) {a : ℕ} (had : a + d ≤ L) (kd : Fin (2 ^ (a + d))),
      i ∈ T.nodes ⟨a + d, Nat.lt_succ_of_le had⟩ kd →
      j ∈ T.nodes ⟨a + d, Nat.lt_succ_of_le had⟩ kd →
      ∃ ka : Fin (2 ^ a),
        i ∈ T.nodes ⟨a, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a d) had)⟩ ka ∧
        j ∈ T.nodes ⟨a, Nat.lt_succ_of_le (Nat.le_trans (Nat.le_add_right a d) had)⟩ ka := by
  intro d
  induction d with
  | zero =>
      intro a _ kd hi hj
      exact ⟨kd, hi, hj⟩
  | succ d ihd =>
      intro a had kd hi hj
      have had' : a + d < L := by omega
      exact ihd had'.le (parentNode kd) (T.subset_parent had' kd hi)
        (T.subset_parent had' kd hj)

private lemma mem_nodes_cast_level {a b : ℕ} (hab : a = b) (ha : a ≤ L) (hb : b ≤ L)
    (k : Fin (2 ^ a)) {x : Fin N}
    (hx : x ∈ T.nodes ⟨a, Nat.lt_succ_of_le ha⟩ k) :
    x ∈ T.nodes ⟨b, Nat.lt_succ_of_le hb⟩ (Fin.cast (congrArg (fun t ↦ 2 ^ t) hab) k) := by
  subst hab; exact hx

/-- **Tessellation dichotomy**: every matrix coordinate `(i, j) : Fin N × Fin N` belongs either
to a unique leaf diagonal block at level `L`, or to a unique ordered sibling off-diagonal block
at some level `ℓ + 1` (`ℓ < L`), and never both. -/
theorem tessellation_dichotomy (i j : Fin N) :
    Xor
      (∃! α : Fin (2 ^ L),
        i ∈ T.nodes ⟨L, Nat.lt_succ_self L⟩ α ∧ j ∈ T.nodes ⟨L, Nat.lt_succ_self L⟩ α)
      (∃! p : Σ (ℓ : Fin L), Fin (2 ^ (ℓ.val + 1)),
        i ∈ T.nodes ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ p.2 ∧
          j ∈ T.nodes ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ (siblingNode p.2)) := by
  have hleaf : ∀ (α₁ α₂ : Fin (2 ^ L)),
      i ∈ T.nodes ⟨L, Nat.lt_succ_self L⟩ α₁ → j ∈ T.nodes ⟨L, Nat.lt_succ_self L⟩ α₁ →
      i ∈ T.nodes ⟨L, Nat.lt_succ_self L⟩ α₂ → j ∈ T.nodes ⟨L, Nat.lt_succ_self L⟩ α₂ →
      α₁ = α₂ := by
    intro α₁ α₂ hi₁ _ hi₂ _
    exact (T.existsUnique_node_at_level ⟨L, Nat.lt_succ_self L⟩ i).unique hi₁ hi₂
  have hsib_uniq : ∀ (p₁ p₂ : Σ (ℓ : Fin L), Fin (2 ^ (ℓ.val + 1))),
      i ∈ T.nodes ⟨p₁.1.val + 1, Nat.succ_lt_succ p₁.1.isLt⟩ p₁.2 →
      j ∈ T.nodes ⟨p₁.1.val + 1, Nat.succ_lt_succ p₁.1.isLt⟩ (siblingNode p₁.2) →
      i ∈ T.nodes ⟨p₂.1.val + 1, Nat.succ_lt_succ p₂.1.isLt⟩ p₂.2 →
      j ∈ T.nodes ⟨p₂.1.val + 1, Nat.succ_lt_succ p₂.1.isLt⟩ (siblingNode p₂.2) →
      p₁ = p₂ := by
    have hstep_down : ∀ {ℓ₁ ℓ₂ : Fin L} (k₁ : Fin (2 ^ (ℓ₁.val + 1)))
        (k₂ : Fin (2 ^ (ℓ₂.val + 1))),
        ℓ₁.val < ℓ₂.val →
        i ∈ T.nodes ⟨ℓ₁.val + 1, Nat.succ_lt_succ ℓ₁.isLt⟩ k₁ →
        j ∈ T.nodes ⟨ℓ₁.val + 1, Nat.succ_lt_succ ℓ₁.isLt⟩ (siblingNode k₁) →
        i ∈ T.nodes ⟨ℓ₂.val + 1, Nat.succ_lt_succ ℓ₂.isLt⟩ k₂ →
        j ∈ T.nodes ⟨ℓ₂.val + 1, Nat.succ_lt_succ ℓ₂.isLt⟩ (siblingNode k₂) →
        False := by
      intro ℓ₁ ℓ₂ k₁ k₂ hlt hi₁ hj₁ hi₂ hj₂
      have hpar_i := T.subset_parent ℓ₂.isLt k₂ hi₂
      have hpar_j := T.subset_parent ℓ₂.isLt (siblingNode k₂) hj₂
      rw [parentNode_siblingNode] at hpar_j
      have hdiff : ℓ₂.val = ℓ₁.val + 1 + (ℓ₂.val - (ℓ₁.val + 1)) := by omega
      have hdi := mem_nodes_cast_level T hdiff ℓ₂.isLt.le (by omega) (parentNode k₂) hpar_i
      have hdj := mem_nodes_cast_level T hdiff ℓ₂.isLt.le (by omega) (parentNode k₂) hpar_j
      obtain ⟨k', hk'i, hk'j⟩ :=
        climb_ancestors T i j (ℓ₂.val - (ℓ₁.val + 1)) (a := ℓ₁.val + 1) (by omega) _ hdi hdj
      have hk'_eq : k' = k₁ :=
        (T.existsUnique_node_at_level ⟨ℓ₁.val + 1, Nat.succ_lt_succ ℓ₁.isLt⟩ i).unique hk'i hi₁
      rw [hk'_eq] at hk'j
      have hdisj := T.level_pairwiseDisjoint (ℓ₁.val + 1) (Nat.succ_le_of_lt ℓ₁.isLt)
        (Set.mem_univ k₁) (Set.mem_univ (siblingNode k₁)) (siblingNode_ne k₁).symm
      exact (Finset.disjoint_left.mp hdisj hk'j) hj₁
    intro ⟨ℓ₁, k₁⟩ ⟨ℓ₂, k₂⟩ hi₁ hj₁ hi₂ hj₂
    rcases lt_trichotomy ℓ₁.val ℓ₂.val with hlt | heq | hgt
    · exact (hstep_down k₁ k₂ hlt hi₁ hj₁ hi₂ hj₂).elim
    · have hℓ_eq : ℓ₁ = ℓ₂ := Fin.ext heq
      subst hℓ_eq
      have hk_eq : k₁ = k₂ := (T.existsUnique_node_at_level _ i).unique hi₁ hi₂
      subst hk_eq
      rfl
    · exact (hstep_down k₂ k₁ hgt hi₂ hj₂ hi₁ hj₁).elim
  obtain ⟨αi, hαi⟩ := (T.existsUnique_node_at_level ⟨L, Nat.lt_succ_self L⟩ i).exists
  obtain ⟨αj, hαj⟩ := (T.existsUnique_node_at_level ⟨L, Nat.lt_succ_self L⟩ j).exists
  by_cases hsame : αi = αj
  · left
    refine ⟨⟨αi, ⟨hαi, hsame ▸ hαj⟩, fun α' ⟨hi', hj'⟩ ↦ hleaf α' αi hi' hj' hαi (hsame ▸ hαj)⟩,
      ?_⟩
    rintro ⟨⟨ℓ, k⟩, ⟨hik, hjk⟩, _⟩
    have hdiff : L = ℓ.val + 1 + (L - (ℓ.val + 1)) := by omega
    have hdi := mem_nodes_cast_level T hdiff le_rfl (by omega) αi hαi
    have hdj := mem_nodes_cast_level T hdiff le_rfl (by omega) αi (hsame ▸ hαj)
    obtain ⟨k', hk'i, hk'j⟩ :=
      climb_ancestors T i j (L - (ℓ.val + 1)) (a := ℓ.val + 1) (by omega) _ hdi hdj
    have hk'_eq : k' = k := (T.existsUnique_node_at_level _ i).unique hk'i hik
    rw [hk'_eq] at hk'j
    have hdisj := T.level_pairwiseDisjoint (ℓ.val + 1) (Nat.succ_le_of_lt ℓ.isLt)
      (Set.mem_univ k) (Set.mem_univ (siblingNode k)) (siblingNode_ne k).symm
    exact (Finset.disjoint_left.mp hdisj hk'j) hjk
  · right
    have hex_sib :
        ∀ (m : ℕ) (hm : m ≤ L) (am₁ am₂ : Fin (2 ^ m)),
          am₁ ≠ am₂ →
          i ∈ T.nodes ⟨m, Nat.lt_succ_of_le hm⟩ am₁ →
          j ∈ T.nodes ⟨m, Nat.lt_succ_of_le hm⟩ am₂ →
          ∃ p : Σ (ℓ : Fin L), Fin (2 ^ (ℓ.val + 1)),
            i ∈ T.nodes ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ p.2 ∧
              j ∈ T.nodes ⟨p.1.val + 1, Nat.succ_lt_succ p.1.isLt⟩ (siblingNode p.2) := by
      intro m
      induction m with
      | zero =>
          intro _ am₁ am₂ hne _ _
          exfalso; apply hne; ext; omega
      | succ m ihm =>
          intro hm am₁ am₂ hne hi hj
          by_cases hpar : parentNode am₁ = parentNode am₂
          · have hsib_eq : am₂ = siblingNode am₁ := by
              rcases eq_leftChild_or_rightChild am₁ with h1 | h1 <;>
                rcases eq_leftChild_or_rightChild am₂ with h2 | h2
              · exfalso; apply hne; rw [h1, h2, hpar]
              · rw [h1, h2, hpar, siblingNode_leftChild]
              · rw [h1, h2, hpar, siblingNode_rightChild]
              · exfalso; apply hne; rw [h1, h2, hpar]
            refine ⟨⟨⟨m, hm⟩, am₁⟩, hi, ?_⟩
            simpa [hsib_eq] using hj
          · have hm_lt : m < L := hm
            exact ihm (Nat.le_of_succ_le hm) (parentNode am₁) (parentNode am₂) hpar
              (T.subset_parent hm_lt am₁ hi) (T.subset_parent hm_lt am₂ hj)
    obtain ⟨p, hpi, hpj⟩ := hex_sib L le_rfl αi αj hsame hαi hαj
    refine ⟨⟨p, ⟨hpi, hpj⟩, fun p' ⟨hp'i, hp'j⟩ ↦ hsib_uniq p' p hp'i hp'j hpi hpj⟩, ?_⟩
    rintro ⟨α, ⟨hαi', hαj'⟩, _⟩
    have h1 : α = αi := (T.existsUnique_node_at_level ⟨L, Nat.lt_succ_self L⟩ i).unique hαi' hαi
    have h2 : α = αj := (T.existsUnique_node_at_level ⟨L, Nat.lt_succ_self L⟩ j).unique hαj' hαj
    exact hsame (h1.symm.trans h2)

end PartitionProperties

/-! ### 3. Submatrix extraction and canonical block equivalences -/

section MatrixBlocks

variable {N L : ℕ} (T : ClusterTree N L)

/-- Submatrix `A(I_γ, I_γ)` associated with node `(ℓ, j)` of `T`. -/
def nodeSubmatrix {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    (ℓ : Fin (L + 1)) (j : Fin (2 ^ ℓ.val)) :
    Matrix (T.nodes ℓ j) (T.nodes ℓ j) R :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `ClusterTree.nodeSubmatrix`. -/
theorem nodeSubmatrix_def {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    (ℓ : Fin (L + 1)) (j : Fin (2 ^ ℓ.val)) :
    T.nodeSubmatrix A ℓ j = A.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =]
theorem nodeSubmatrix_apply {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    (ℓ : Fin (L + 1)) (j : Fin (2 ^ ℓ.val))
    (x y : T.nodes ℓ j) : T.nodeSubmatrix A ℓ j x y = A x.val y.val := by rfl

/-- Diagonal block `D_α = A(I_α, I_α)` associated with a leaf node `α` at level `L`. -/
def leafBlock {R : Type*} (A : Matrix (Fin N) (Fin N) R) (α : Fin (2 ^ L)) :
    Matrix (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) (T.nodes ⟨L, Nat.lt_succ_self L⟩ α) R :=
  T.nodeSubmatrix A ⟨L, Nat.lt_succ_self L⟩ α

/-- Definitional expansion of `ClusterTree.leafBlock`. -/
theorem leafBlock_def {R : Type*} (A : Matrix (Fin N) (Fin N) R) (α : Fin (2 ^ L)) :
    T.leafBlock A α = T.nodeSubmatrix A ⟨L, Nat.lt_succ_self L⟩ α := by rfl

@[simp, grind =]
theorem leafBlock_apply {R : Type*} (A : Matrix (Fin N) (Fin N) R) (α : Fin (2 ^ L))
    (x y : T.nodes ⟨L, Nat.lt_succ_self L⟩ α) : T.leafBlock A α x y = A x.val y.val := by rfl

/-- Off-diagonal block `A(I_α, I_β)` between nodes `α, β` at level `ℓ + 1`. -/
def offDiagBlock {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    {ℓ : ℕ} (hℓ : ℓ < L) (α β : Fin (2 ^ (ℓ + 1))) :
    Matrix (T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ α)
      (T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ β) R :=
  A.submatrix Subtype.val Subtype.val

/-- Definitional expansion of `ClusterTree.offDiagBlock`. -/
theorem offDiagBlock_def {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    {ℓ : ℕ} (hℓ : ℓ < L) (α β : Fin (2 ^ (ℓ + 1))) :
    T.offDiagBlock A hℓ α β = A.submatrix Subtype.val Subtype.val := by rfl

@[simp, grind =]
theorem offDiagBlock_apply {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    {ℓ : ℕ} (hℓ : ℓ < L) (α β : Fin (2 ^ (ℓ + 1)))
    (x : T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ α)
    (y : T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ β) :
    T.offDiagBlock A hℓ α β x y = A x.val y.val := by rfl

/-- Canonical equivalence splitting a parent node's index subset into the disjoint sum of its
left and right children's subsets. -/
noncomputable def childrenEquiv {ℓ : ℕ} (hℓ : ℓ < L) (j : Fin (2 ^ ℓ)) :
    T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (leftChild j) ⊕
      T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (rightChild j) ≃
      T.nodes ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩ j where
  toFun := Sum.elim
    (fun x ↦ ⟨x.val, by rw [← T.union_children ℓ hℓ j]; exact Finset.mem_union_left _ x.property⟩)
    (fun y ↦ ⟨y.val, by rw [← T.union_children ℓ hℓ j]; exact Finset.mem_union_right _ y.property⟩)
  invFun z := by
    classical
    exact if hL : z.val ∈ T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (leftChild j) then
      Sum.inl ⟨z.val, hL⟩
    else
      Sum.inr ⟨z.val, by
        have hz : z.val ∈ T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (leftChild j) ∪
            T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (rightChild j) := by
          rw [T.union_children ℓ hℓ j]; exact z.property
        rw [Finset.mem_union] at hz
        exact hz.resolve_left hL⟩
  left_inv x := by
    classical
    rcases x with x | y
    · simp [x.property]
    · have hy : y.val ∉ T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (leftChild j) :=
        Finset.disjoint_right.mp (T.disjoint_children ℓ hℓ j) y.property
      simp [hy]
  right_inv z := by
    classical
    by_cases hL : z.val ∈ T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (leftChild j) <;>
      simp [hL]

@[simp, grind =]
theorem childrenEquiv_inl_val {ℓ : ℕ} (hℓ : ℓ < L) (j : Fin (2 ^ ℓ))
    (x : T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (leftChild j)) :
    (T.childrenEquiv hℓ j (Sum.inl x)).val = x.val := by rfl

@[simp, grind =]
theorem childrenEquiv_inr_val {ℓ : ℕ} (hℓ : ℓ < L) (j : Fin (2 ^ ℓ))
    (y : T.nodes ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (rightChild j)) :
    (T.childrenEquiv hℓ j (Sum.inr y)).val = y.val := by rfl

@[simp, grind =]
theorem childrenEquiv_symm_val {ℓ : ℕ} (hℓ : ℓ < L) (j : Fin (2 ^ ℓ))
    (z : T.nodes ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩ j) :
    Sum.elim Subtype.val Subtype.val ((T.childrenEquiv hℓ j).symm z) = z.val := by
  have hz := (T.childrenEquiv hℓ j).apply_symm_apply z
  cases h : (T.childrenEquiv hℓ j).symm z with
  | inl x => simpa [h] using congrArg Subtype.val hz
  | inr y => simpa [h] using congrArg Subtype.val hz

/-- Reindexing a parent node's submatrix by `childrenEquiv` yields the `2 × 2` block matrix
built from its two children's diagonal submatrices and sibling off-diagonal blocks. -/
theorem nodeSubmatrix_submatrix_childrenEquiv {R : Type*} (A : Matrix (Fin N) (Fin N) R)
    {ℓ : ℕ} (hℓ : ℓ < L) (j : Fin (2 ^ ℓ)) :
    (T.nodeSubmatrix A ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩ j).submatrix
        (T.childrenEquiv hℓ j) (T.childrenEquiv hℓ j) =
      fromBlocks
        (T.nodeSubmatrix A ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (leftChild j))
        (T.offDiagBlock A hℓ (leftChild j) (rightChild j))
        (T.offDiagBlock A hℓ (rightChild j) (leftChild j))
        (T.nodeSubmatrix A ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (rightChild j)) := by
  ext (x | x) (y | y) <;> rfl

/-- Canonical bijection between the root node subset `T.nodes 0 0` and `Fin N`. -/
def rootEquiv : T.nodes 0 0 ≃ Fin N where
  toFun := Subtype.val
  invFun i := ⟨i, by
    have h0 : T.nodes 0 0 = Finset.univ := T.root_eq
    rw [h0]
    exact Finset.mem_univ i⟩
  left_inv _ := by rfl
  right_inv _ := by rfl

@[simp, grind =]
theorem rootEquiv_apply (x : T.nodes 0 0) :
    T.rootEquiv x = x.val := by rfl

@[simp, grind =]
theorem rootEquiv_symm_val (i : Fin N) : (T.rootEquiv.symm i).val = i := by rfl

/-- Reindexing the root submatrix by `rootEquiv.symm` recovers `A`. -/
theorem nodeSubmatrix_root_submatrix_rootEquiv {R : Type*} (A : Matrix (Fin N) (Fin N) R) :
    (T.nodeSubmatrix A 0 0).submatrix T.rootEquiv.symm T.rootEquiv.symm = A := by
  ext i j; rfl

/-- Canonical bijection between the sigma-sum of node subsets at level `ℓ` and `Fin N`. -/
noncomputable def levelEquiv (ℓ : Fin (L + 1)) :
    (Σ j : Fin (2 ^ ℓ.val), T.nodes ℓ j) ≃ Fin N where
  toFun p := p.2.val
  invFun i := ⟨T.nodeAt ℓ i, ⟨i, T.mem_nodes_nodeAt ℓ i⟩⟩
  left_inv p := by
    rcases p with ⟨j, ⟨i, hij⟩⟩
    have hj : T.nodeAt ℓ i = j := (T.nodeAt_eq_iff).mpr hij
    cases hj
    rfl
  right_inv i := by rfl

@[simp, grind =]
theorem levelEquiv_apply (ℓ : Fin (L + 1)) (p : Σ j : Fin (2 ^ ℓ.val), T.nodes ℓ j) :
    T.levelEquiv ℓ p = p.2.val := by rfl

@[simp, grind =]
theorem levelEquiv_symm_fst (ℓ : Fin (L + 1)) (i : Fin N) :
    ((T.levelEquiv ℓ).symm i).1 = T.nodeAt ℓ i := by rfl

@[simp, grind =]
theorem levelEquiv_symm_val (ℓ : Fin (L + 1)) (i : Fin N) :
    ((T.levelEquiv ℓ).symm i).2.val = i := by rfl

end MatrixBlocks

end ClusterTree

/-! ### 4. Uniform binary cluster tree on `Fin (m * 2 ^ L)` -/

section UniformClusterTree

/-- Consecutive index subset assigned to node `j` at level `ℓ` in `uniformClusterTree m L hm`. -/
def uniformClusterNodes (m L : ℕ) (ℓ : Fin (L + 1)) (j : Fin (2 ^ ℓ.val)) :
    Finset (Fin (m * 2 ^ L)) :=
  Finset.univ.filter fun i : Fin (m * 2 ^ L) ↦
    j.val * (m * 2 ^ (L - ℓ.val)) ≤ i.val ∧ i.val < (j.val + 1) * (m * 2 ^ (L - ℓ.val))

@[simp, grind =]
theorem mem_uniformClusterNodes_iff {m L : ℕ} {ℓ : Fin (L + 1)} {j : Fin (2 ^ ℓ.val)}
    {i : Fin (m * 2 ^ L)} :
    i ∈ uniformClusterNodes m L ℓ j ↔
      j.val * (m * 2 ^ (L - ℓ.val)) ≤ i.val ∧ i.val < (j.val + 1) * (m * 2 ^ (L - ℓ.val)) := by
  simp [uniformClusterNodes]

private theorem uniformClusterNodes_union_children (m L : ℕ) {ℓ : ℕ} (hℓ : ℓ < L)
    (j : Fin (2 ^ ℓ)) :
    uniformClusterNodes m L ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (leftChild j) ∪
      uniformClusterNodes m L ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (rightChild j) =
      uniformClusterNodes m L ⟨ℓ, Nat.lt_succ_of_lt hℓ⟩ j := by
  have hpow : 2 ^ (L - ℓ) = 2 * 2 ^ (L - (ℓ + 1)) := by
    have hsub : L - ℓ = (L - (ℓ + 1)) + 1 := by omega
    rw [hsub, pow_succ']
  have hblock : m * 2 ^ (L - ℓ) = 2 * (m * 2 ^ (L - (ℓ + 1))) := by
    rw [hpow]; ring
  ext i
  simp only [Finset.mem_union, mem_uniformClusterNodes_iff, leftChild_val, rightChild_val]
  rw [hblock]
  set b := m * 2 ^ (L - (ℓ + 1))
  have h1 : j.val * (2 * b) = (2 * j.val) * b := by ring
  have h2 : (j.val + 1) * (2 * b) = (2 * j.val + 1 + 1) * b := by ring
  have hle1 : (2 * j.val) * b ≤ (2 * j.val + 1) * b := Nat.mul_le_mul_right b (by omega)
  have hle2 : (2 * j.val + 1) * b ≤ (2 * j.val + 1 + 1) * b := Nat.mul_le_mul_right b (by omega)
  rw [h1, h2]
  omega

private theorem uniformClusterNodes_disjoint_children (m L : ℕ) {ℓ : ℕ} (hℓ : ℓ < L)
    (j : Fin (2 ^ ℓ)) :
    Disjoint (uniformClusterNodes m L ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (leftChild j))
      (uniformClusterNodes m L ⟨ℓ + 1, Nat.succ_lt_succ hℓ⟩ (rightChild j)) := by
  rw [Finset.disjoint_left]
  intro i hi₁ hi₂
  simp only [mem_uniformClusterNodes_iff, leftChild_val, rightChild_val] at hi₁ hi₂
  exact absurd (lt_of_le_of_lt hi₂.1 hi₁.2) (lt_irrefl _)

private theorem uniformClusterNodes_nonempty (m L : ℕ) (hm : 0 < m)
    (ℓ : Fin (L + 1)) (j : Fin (2 ^ ℓ.val)) :
    (uniformClusterNodes m L ℓ j).Nonempty := by
  have hpow_le : 2 ^ ℓ.val * 2 ^ (L - ℓ.val) = 2 ^ L := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ ℓ.isLt)]
  have hpos : 0 < m * 2 ^ (L - ℓ.val) := Nat.mul_pos hm (pow_pos (by omega) _)
  have hub : j.val * (m * 2 ^ (L - ℓ.val)) < m * 2 ^ L := by
    have hj1 : j.val + 1 ≤ 2 ^ ℓ.val := j.isLt
    calc j.val * (m * 2 ^ (L - ℓ.val))
        < (j.val + 1) * (m * 2 ^ (L - ℓ.val)) := by nlinarith
      _ ≤ 2 ^ ℓ.val * (m * 2 ^ (L - ℓ.val)) := Nat.mul_le_mul_right _ hj1
      _ = m * (2 ^ ℓ.val * 2 ^ (L - ℓ.val)) := by ring
      _ = m * 2 ^ L := by rw [hpow_le]
  refine ⟨⟨j.val * (m * 2 ^ (L - ℓ.val)), hub⟩, ?_⟩
  rw [mem_uniformClusterNodes_iff]
  exact ⟨le_rfl, by nlinarith⟩

/-- Canonical uniform binary cluster tree of depth `L` over `Fin (m * 2 ^ L)` (`0 < m`),
assigning each node `j` at level `ℓ` the consecutive interval of length `m * 2 ^ (L - ℓ)`. -/
def uniformClusterTree (m L : ℕ) (hm : 0 < m) : ClusterTree (m * 2 ^ L) L where
  nodes := uniformClusterNodes m L
  nonempty := uniformClusterNodes_nonempty m L hm
  consecutive _ _ := isConsecutiveSubset_Ico _ _
  root_eq := by
    ext i
    rw [mem_uniformClusterNodes_iff]
    simp
  union_children _ hℓ j := uniformClusterNodes_union_children m L hℓ j
  disjoint_children _ hℓ j := uniformClusterNodes_disjoint_children m L hℓ j

/-- Node subset expansion of `uniformClusterTree`. -/
theorem uniformClusterTree_nodes (m L : ℕ) (hm : 0 < m)
    (ℓ : Fin (L + 1)) (j : Fin (2 ^ ℓ.val)) :
    (uniformClusterTree m L hm).nodes ℓ j = uniformClusterNodes m L ℓ j := by
  rfl

@[simp, grind =]
theorem uniformClusterTree_nodes_card (m L : ℕ) (hm : 0 < m)
    (ℓ : Fin (L + 1)) (j : Fin (2 ^ ℓ.val)) :
    ((uniformClusterTree m L hm).nodes ℓ j).card = m * 2 ^ (L - ℓ.val) := by
  have hpow : 2 ^ ℓ.val * 2 ^ (L - ℓ.val) = 2 ^ L := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ ℓ.isLt)]
  let b := m * 2 ^ (L - ℓ.val)
  have hub : (j.val + 1) * b ≤ m * 2 ^ L := by
    calc (j.val + 1) * b ≤ 2 ^ ℓ.val * b := Nat.mul_le_mul_right b j.isLt
      _ = m * (2 ^ ℓ.val * 2 ^ (L - ℓ.val)) := by dsimp [b]; ring
      _ = m * 2 ^ L := by rw [hpow]
  have hbij :
      ((uniformClusterTree m L hm).nodes ℓ j).card =
        (Finset.Ico (j.val * b) ((j.val + 1) * b)).card := by
    refine Finset.card_bij (fun x _ ↦ x.val) (fun x hx ↦ ?_) (fun _ _ _ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_)
    · exact Finset.mem_Ico.mpr (mem_uniformClusterNodes_iff.mp hx)
    · rw [Finset.mem_Ico] at hk
      refine ⟨⟨k, lt_of_lt_of_le hk.2 hub⟩, ?_, rfl⟩
      exact mem_uniformClusterNodes_iff.mpr hk
  rw [hbij, Nat.card_Ico]
  rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel_left]

/-- Every leaf block of `uniformClusterTree m L hm` has cardinality `m`. -/
theorem uniformClusterTree_leaf_card (m L : ℕ) (hm : 0 < m) (α : Fin (2 ^ L)) :
    ((uniformClusterTree m L hm).nodes ⟨L, Nat.lt_succ_self L⟩ α).card = m := by
  simp

end UniformClusterTree

end Matrix
