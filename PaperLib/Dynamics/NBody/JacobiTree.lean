module

public import PaperLib.Combinatorics.PhylogeneticTree.Shape
public import PaperLib.Dynamics.NBody.Basic

/-!
# Binary Jacobi Trees, Lim's Orthogonal Decompositions, and Smith's Reduced Mass

Coordinate-free theory of binary Jacobi coordinate trees for the $N$-body problem over real
modules, normed spaces, and inner-product spaces, building on `BinaryTreeShape` and
`Dynamics.totalMass`, `Dynamics.barycenter`, `Dynamics.massInner`, `Dynamics.massNormSq`.

## Main declarations

- `BinaryTreeShape`: `LeafNode`, `leafEquivSum`, `card_leafNode`, `leafLabel`, `leafEquivOfNodup`,
  `leafEquivFin`, `InternalNode`, `internalEquivUnitSum`, `card_internalNode`, `leftSubtree`,
  `rightSubtree`, `leafLeftAncestors`, `leafRightAncestors`, `nodeLeftAncestors`,
  `nodeRightAncestors`, `leftLeaves`, `rightLeaves`, `subtreeLeaves`.
- `Dynamics`: `clusterMass`, `clusterBarycenter`, `jacobiLeftMass`, `jacobiRightMass`,
  `jacobiReducedMass`, `jacobiCoord`, `jacobiMomentum`, `jacobiLinearEquiv`,
  `sum_bilinear_eq_jacobi`, `sum_mul_inner_eq_jacobi`, `sum_mul_norm_sq_eq_jacobi`,
  `sum_norm_sq_div_two_mul_mass_eq_jacobi`, `prod_jacobiReducedMass`, `treeReducedMass`,
  `smithReducedMass`, `massWeightedJacobiCoord`, `massWeightedJacobiMomentum`,
  `caterpillarFourTree`, `balancedFourTree`.

## References

* Zhongqi Liang, Jesús Pérez-Ríos, *Classical Grand Angular Momentum in N-Body Problems*,
  arXiv:2405.05233 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section
namespace BinaryTreeShape

/-! ### 1. Leaf Positions, Sum Decomposition, and Label Bijections -/

section LeafNode
variable {α : Type*}

/-- Leaf positions in `t : BinaryTreeShape α`, indexed by root-to-leaf paths. -/
inductive LeafNode : BinaryTreeShape α → Type _ where
  | here {a : α} : LeafNode (.leaf a)
  | left {l r : BinaryTreeShape α} (i : LeafNode l) : LeafNode (.branch l r)
  | right {l r : BinaryTreeShape α} (j : LeafNode r) : LeafNode (.branch l r)

/-- A single-leaf tree has a unique leaf position `.here`. -/
instance instUniqueLeafNodeLeaf (a : α) : Unique (LeafNode (leaf a)) :=
  ⟨⟨.here⟩, fun ℓ ↦ by cases ℓ; rfl⟩

/-- Equivalence splitting `LeafNode (branch l r)` into `LeafNode l ⊕ LeafNode r`. -/
def leafEquivSum (l r : BinaryTreeShape α) : LeafNode (branch l r) ≃ LeafNode l ⊕ LeafNode r where
  toFun | .left i => .inl i | .right j => .inr j
  invFun | .inl i => .left i | .inr j => .right j
  left_inv ℓ := by cases ℓ <;> rfl
  right_inv s := by cases s <;> rfl

/-- `LeafNode.left` is injective without any decidability assumption on `α`. -/
theorem LeafNode.left_injective {l r : BinaryTreeShape α} :
    Function.Injective (LeafNode.left (l := l) (r := r)) :=
  fun _ _ h ↦ Sum.inl.inj (congrArg (leafEquivSum l r) h)

/-- `LeafNode.right` is injective without any decidability assumption on `α`. -/
theorem LeafNode.right_injective {l r : BinaryTreeShape α} :
    Function.Injective (LeafNode.right (l := l) (r := r)) :=
  fun _ _ h ↦ Sum.inr.inj (congrArg (leafEquivSum l r) h)

/-- Decidable equality on `t.LeafNode` for every `t : BinaryTreeShape α`. -/
instance instDecidableEqLeafNode : (t : BinaryTreeShape α) → DecidableEq t.LeafNode
  | .leaf a => inferInstanceAs (DecidableEq (LeafNode (leaf a)))
  | .branch l r =>
    let _ := instDecidableEqLeafNode l; let _ := instDecidableEqLeafNode r
    Equiv.decidableEq (leafEquivSum l r)

/-- Fintype structure on `t.LeafNode` for every `t : BinaryTreeShape α`. -/
instance instFintypeLeafNode : (t : BinaryTreeShape α) → Fintype t.LeafNode
  | .leaf _ => Unique.fintype
  | .branch l r =>
    let _ := instFintypeLeafNode l; let _ := instFintypeLeafNode r
    Fintype.ofEquiv (l.LeafNode ⊕ r.LeafNode) (leafEquivSum l r).symm

/-- Every binary tree shape has at least one leaf position. -/
instance instNonemptyLeafNode : (t : BinaryTreeShape α) → Nonempty t.LeafNode
  | .leaf _ => ⟨.here⟩ | .branch l _ => let ⟨i⟩ := instNonemptyLeafNode l; ⟨.left i⟩

/-- The number of leaf positions of `t` equals `t.numBranches + 1`. -/
@[simp, grind =] theorem card_leafNode (t : BinaryTreeShape α) :
    Fintype.card t.LeafNode = t.numBranches + 1 := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    rw [Fintype.card_congr (leafEquivSum l r), Fintype.card_sum, ihl, ihr, numBranches_branch]
    omega

/-- Label in `α` carried by a leaf position `ℓ : t.LeafNode`. -/
def leafLabel {t : BinaryTreeShape α} : t.LeafNode → α
  | .here (a := a) => a | .left i => leafLabel i | .right j => leafLabel j

@[simp, grind =] theorem leafLabel_here (a : α) : (leaf a).leafLabel .here = a := rfl

@[simp, grind =] theorem leafLabel_left (l r : BinaryTreeShape α) (i : l.LeafNode) :
    (branch l r).leafLabel (.left i) = l.leafLabel i := rfl

@[simp, grind =] theorem leafLabel_right (l r : BinaryTreeShape α) (j : r.LeafNode) :
    (branch l r).leafLabel (.right j) = r.leafLabel j := rfl

/-- Every leaf position's label belongs to `t.leafLabels`. -/
theorem leafLabel_mem_leafLabels {t : BinaryTreeShape α} (ℓ : t.LeafNode) :
    t.leafLabel ℓ ∈ t.leafLabels := by
  induction t with
  | leaf _ => cases ℓ; simp
  | branch _ _ ihl ihr =>
    cases ℓ <;> [exact List.mem_append_left _ (ihl _); exact List.mem_append_right _ (ihr _)]

/-- Equivalence `t.LeafNode ≃ {x : α // x ∈ t.leafLabels}` for duplicate-free `t`. -/
noncomputable def leafEquivOfNodup {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    t.LeafNode ≃ {x : α // x ∈ t.leafLabels} :=
  Equiv.ofBijective (fun ℓ ↦ ⟨t.leafLabel ℓ, t.leafLabel_mem_leafLabels ℓ⟩) ⟨by
    induction t with
    | leaf _ => intro ℓ₁ ℓ₂ _; exact Subsingleton.elim ℓ₁ ℓ₂
    | branch _ _ ihl ihr =>
      rcases List.nodup_append.mp hd with ⟨hdl, hdr, hdisj⟩
      intro ℓ₁ ℓ₂ h; have hv := congrArg Subtype.val h; cases ℓ₁ <;> cases ℓ₂
      · exact congrArg LeafNode.left (ihl hdl (Subtype.ext hv))
      · exact absurd hv (hdisj _ (leafLabel_mem_leafLabels _) _ (leafLabel_mem_leafLabels _))
      · exact absurd hv.symm (hdisj _ (leafLabel_mem_leafLabels _) _ (leafLabel_mem_leafLabels _))
      · exact congrArg LeafNode.right (ihr hdr (Subtype.ext hv)), by
    rintro ⟨x, hx⟩; suffices ∃ ℓ : t.LeafNode, t.leafLabel ℓ = x from
      let ⟨ℓ, hℓ⟩ := this; ⟨ℓ, Subtype.ext hℓ⟩
    clear hd; induction t with
    | leaf _ => simp only [leafLabels_leaf, List.mem_singleton] at hx; exact ⟨.here, hx.symm⟩
    | branch _ _ ihl ihr =>
      exact (List.mem_append.mp hx).elim (fun h ↦ let ⟨i, hi⟩ := ihl h; ⟨.left i, hi⟩)
        (fun h ↦ let ⟨j, hj⟩ := ihr h; ⟨.right j, hj⟩)⟩

@[simp, grind =] theorem coe_leafEquivOfNodup_apply {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) (ℓ : t.LeafNode) :
    (t.leafEquivOfNodup hd ℓ : α) = t.leafLabel ℓ := rfl

@[simp, grind =] theorem leafLabel_leafEquivOfNodup_symm {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) (x : {x : α // x ∈ t.leafLabels}) :
    t.leafLabel ((t.leafEquivOfNodup hd).symm x) = x.val :=
  congrArg Subtype.val ((t.leafEquivOfNodup hd).apply_symm_apply x)

/-- Equivalence `t.LeafNode ≃ Fin N` when `t` enumerates `Fin N` without repetition. -/
noncomputable def leafEquivFin {N : ℕ} {t : BinaryTreeShape (Fin N)} (hd : t.leafLabels.Nodup)
    (hmem : ∀ i : Fin N, i ∈ t.leafLabels) : t.LeafNode ≃ Fin N :=
  (t.leafEquivOfNodup hd).trans ⟨Subtype.val, fun i ↦ ⟨i, hmem i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

@[simp, grind =] theorem leafEquivFin_apply {N : ℕ} {t : BinaryTreeShape (Fin N)}
    (hd : t.leafLabels.Nodup) (hmem : ∀ i : Fin N, i ∈ t.leafLabels) (ℓ : t.LeafNode) :
    t.leafEquivFin hd hmem ℓ = t.leafLabel ℓ := rfl

@[simp, grind =] theorem leafLabel_leafEquivFin_symm {N : ℕ} {t : BinaryTreeShape (Fin N)}
    (hd : t.leafLabels.Nodup) (hmem : ∀ i : Fin N, i ∈ t.leafLabels) (i : Fin N) :
    t.leafLabel ((t.leafEquivFin hd hmem).symm i) = i := (t.leafEquivFin hd hmem).apply_symm_apply i
end LeafNode

/-! ### 2. Internal Vertices, Sum Decomposition, and Subtrees -/

section InternalNode
variable {α : Type*}

/-- Internal binary branch vertices of `t : BinaryTreeShape α`. -/
inductive InternalNode : BinaryTreeShape α → Type _ where
  | root {l r : BinaryTreeShape α} : InternalNode (.branch l r)
  | left {l r : BinaryTreeShape α} (u : InternalNode l) : InternalNode (.branch l r)
  | right {l r : BinaryTreeShape α} (w : InternalNode r) : InternalNode (.branch l r)

/-- A single-leaf tree has no internal vertices. -/
instance instIsEmptyInternalNodeLeaf (a : α) : IsEmpty (InternalNode (leaf a)) :=
  ⟨fun v ↦ by cases v⟩

/-- Equivalence splitting `InternalNode (branch l r)` into `Unit`, left, and right. -/
def internalEquivUnitSum (l r : BinaryTreeShape α) :
    InternalNode (branch l r) ≃ Unit ⊕ InternalNode l ⊕ InternalNode r where
  toFun | .root => .inl () | .left u => .inr (.inl u) | .right w => .inr (.inr w)
  invFun | .inl () => .root | .inr (.inl u) => .left u | .inr (.inr w) => .right w
  left_inv v := by cases v <;> rfl
  right_inv s := by rcases s with ⟨⟩ | u | w <;> rfl

/-- `InternalNode.left` is injective without any decidability assumption on `α`. -/
theorem InternalNode.left_injective {l r : BinaryTreeShape α} :
    Function.Injective (InternalNode.left (l := l) (r := r)) :=
  fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj (congrArg (internalEquivUnitSum l r) h))

/-- `InternalNode.right` is injective without any decidability assumption on `α`. -/
theorem InternalNode.right_injective {l r : BinaryTreeShape α} :
    Function.Injective (InternalNode.right (l := l) (r := r)) :=
  fun _ _ h ↦ Sum.inr.inj (Sum.inr.inj (congrArg (internalEquivUnitSum l r) h))

/-- Decidable equality on `t.InternalNode` for every `t : BinaryTreeShape α`. -/
instance instDecidableEqInternalNode : (t : BinaryTreeShape α) → DecidableEq t.InternalNode
  | .leaf a => inferInstanceAs (DecidableEq (InternalNode (leaf a)))
  | .branch l r =>
    let _ := instDecidableEqInternalNode l; let _ := instDecidableEqInternalNode r
    Equiv.decidableEq (internalEquivUnitSum l r)

/-- Fintype structure on `t.InternalNode` for every `t : BinaryTreeShape α`. -/
instance instFintypeInternalNode : (t : BinaryTreeShape α) → Fintype t.InternalNode
  | .leaf _ => Fintype.ofIsEmpty
  | .branch l r =>
    let _ := instFintypeInternalNode l; let _ := instFintypeInternalNode r
    Fintype.ofEquiv (Unit ⊕ l.InternalNode ⊕ r.InternalNode) (internalEquivUnitSum l r).symm

/-- The number of internal vertices of `t` equals `t.numBranches`. -/
@[simp, grind =] theorem card_internalNode (t : BinaryTreeShape α) :
    Fintype.card t.InternalNode = t.numBranches := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    rw [Fintype.card_congr (internalEquivUnitSum l r), Fintype.card_sum, Fintype.card_sum,
      Fintype.card_unit, ihl, ihr, numBranches_branch]; omega

/-- Left child subtree attached to `v : t.InternalNode`. -/
def leftSubtree {t : BinaryTreeShape α} : t.InternalNode → BinaryTreeShape α
  | .root (l := l) => l | .left u => leftSubtree u | .right w => leftSubtree w

/-- Right child subtree attached to `v : t.InternalNode`. -/
def rightSubtree {t : BinaryTreeShape α} : t.InternalNode → BinaryTreeShape α
  | .root (r := r) => r | .left u => rightSubtree u | .right w => rightSubtree w
section SubtreeSimp
variable (l r : BinaryTreeShape α)
@[simp, grind =] theorem leftSubtree_root : (branch l r).leftSubtree .root = l := rfl

@[simp, grind =] theorem leftSubtree_left (u : l.InternalNode) :
    (branch l r).leftSubtree (.left u) = l.leftSubtree u := rfl

@[simp, grind =] theorem leftSubtree_right (w : r.InternalNode) :
    (branch l r).leftSubtree (.right w) = r.leftSubtree w := rfl

@[simp, grind =] theorem rightSubtree_root : (branch l r).rightSubtree .root = r := rfl

@[simp, grind =] theorem rightSubtree_left (u : l.InternalNode) :
    (branch l r).rightSubtree (.left u) = l.rightSubtree u := rfl

@[simp, grind =] theorem rightSubtree_right (w : r.InternalNode) :
    (branch l r).rightSubtree (.right w) = r.rightSubtree w := rfl
end SubtreeSimp
end InternalNode

/-! ### 3. Directional Ancestors and Subtree Leaf Clusters -/

section AncestorsAndClusters
variable {α : Type*}

@[to_additive] private theorem prod_leafNode_branch {M : Type*} [CommMonoid M]
    (l r : BinaryTreeShape α) (f : LeafNode (branch l r) → M) :
    ∏ ℓ, f ℓ = (∏ i : l.LeafNode, f (.left i)) * ∏ j : r.LeafNode, f (.right j) := by
  rw [← (leafEquivSum l r).symm.prod_comp, Fintype.prod_sum_type]; rfl

@[to_additive] private theorem prod_internalNode_branch {M : Type*} [CommMonoid M]
    (l r : BinaryTreeShape α) (g : InternalNode (branch l r) → M) :
    ∏ v, g v = g .root * (∏ u : l.InternalNode, g (.left u)) *
      ∏ w : r.InternalNode, g (.right w) := by
  rw [← (internalEquivUnitSum l r).symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type,
    Fintype.prod_unique, mul_assoc]; rfl

private theorem map_univ_val_internalNode_branch {β : Type*} (l r : BinaryTreeShape α)
    (g : InternalNode (branch l r) → β) :
    (Finset.univ : Finset (InternalNode (branch l r))).val.map g =
      g .root ::ₘ ((Finset.univ : Finset l.InternalNode).val.map (g ∘ .left) +
        (Finset.univ : Finset r.InternalNode).val.map (g ∘ .right)) := by
  let eL : l.InternalNode ↪ InternalNode (branch l r) := ⟨_, InternalNode.left_injective⟩
  let eR : r.InternalNode ↪ InternalNode (branch l r) := ⟨_, InternalNode.right_injective⟩
  have hd : Disjoint (Finset.univ.map eL) (Finset.univ.map eR) := by
    simp [eL, eR, Finset.disjoint_left]
  have huniv : (Finset.univ : Finset (InternalNode (branch l r))) =
      insert .root ((Finset.univ.map eL).disjUnion (Finset.univ.map eR) hd) := by
    ext v; cases v <;> simp [eL, eR]
  rw [huniv, Finset.insert_val_of_notMem (by simp [eL, eR]), Finset.disjUnion_val]
  simp [eL, eR, Multiset.map_add]

/-- Internal vertices reached from their left child along the path from leaf `ℓ` to the root. -/
def leafLeftAncestors {t : BinaryTreeShape α} : t.LeafNode → Finset t.InternalNode
  | .here => ∅ | .right (r := r) j => (r.leafLeftAncestors j).map ⟨_, InternalNode.right_injective⟩
  | .left (l := l) i => insert .root ((l.leafLeftAncestors i).map ⟨_, InternalNode.left_injective⟩)

/-- Internal vertices reached from their right child along the path from leaf `ℓ` to the root. -/
def leafRightAncestors {t : BinaryTreeShape α} : t.LeafNode → Finset t.InternalNode
  | .here => ∅ | .left (l := l) i => (l.leafRightAncestors i).map ⟨_, InternalNode.left_injective⟩
  | .right (r := r) j =>
    insert .root ((r.leafRightAncestors j).map ⟨_, InternalNode.right_injective⟩)

/-- Strict ancestors reached from their left child along the path from `v` to the root. -/
def nodeLeftAncestors {t : BinaryTreeShape α} : t.InternalNode → Finset t.InternalNode
  | .root => ∅ | .right (r := r) w => (r.nodeLeftAncestors w).map ⟨_, InternalNode.right_injective⟩
  | .left (l := l) u => insert .root ((l.nodeLeftAncestors u).map ⟨_, InternalNode.left_injective⟩)

/-- Strict ancestors reached from their right child along the path from `v` to the root. -/
def nodeRightAncestors {t : BinaryTreeShape α} : t.InternalNode → Finset t.InternalNode
  | .root => ∅ | .left (l := l) u => (l.nodeRightAncestors u).map ⟨_, InternalNode.left_injective⟩
  | .right (r := r) w =>
    insert .root ((r.nodeRightAncestors w).map ⟨_, InternalNode.right_injective⟩)

/-- Finset of leaf positions in the left child subtree of internal vertex `v`. -/
def leftLeaves {t : BinaryTreeShape α} : t.InternalNode → Finset t.LeafNode
  | .root => Finset.univ.map ⟨_, LeafNode.left_injective⟩
  | .left (l := l) u => (l.leftLeaves u).map ⟨_, LeafNode.left_injective⟩
  | .right (r := r) w => (r.leftLeaves w).map ⟨_, LeafNode.right_injective⟩

/-- Finset of leaf positions in the right child subtree of internal vertex `v`. -/
def rightLeaves {t : BinaryTreeShape α} : t.InternalNode → Finset t.LeafNode
  | .root => Finset.univ.map ⟨_, LeafNode.right_injective⟩
  | .left (l := l) u => (l.rightLeaves u).map ⟨_, LeafNode.left_injective⟩
  | .right (r := r) w => (r.rightLeaves w).map ⟨_, LeafNode.right_injective⟩

/-- Finset of all leaf positions descending from internal vertex `v`. -/
def subtreeLeaves {t : BinaryTreeShape α} (v : t.InternalNode) : Finset t.LeafNode :=
  t.leftLeaves v ∪ t.rightLeaves v

theorem subtreeLeaves_def {t : BinaryTreeShape α} (v : t.InternalNode) :
    t.subtreeLeaves v = t.leftLeaves v ∪ t.rightLeaves v := rfl
section AncestorSimp
variable (l r : BinaryTreeShape α)
@[simp, grind =] theorem leafLeftAncestors_here (a : α) :
    (leaf a).leafLeftAncestors .here = ∅ := rfl

@[simp, grind =] theorem leafLeftAncestors_left (i : l.LeafNode) :
    (branch l r).leafLeftAncestors (.left i) =
      insert .root ((l.leafLeftAncestors i).map ⟨_, InternalNode.left_injective⟩) := rfl

@[simp, grind =] theorem leafLeftAncestors_right (j : r.LeafNode) :
    (branch l r).leafLeftAncestors (.right j) =
      (r.leafLeftAncestors j).map ⟨_, InternalNode.right_injective⟩ := rfl

@[simp, grind =] theorem leafRightAncestors_here (a : α) :
    (leaf a).leafRightAncestors .here = ∅ := rfl

@[simp, grind =] theorem leafRightAncestors_left (i : l.LeafNode) :
    (branch l r).leafRightAncestors (.left i) =
      (l.leafRightAncestors i).map ⟨_, InternalNode.left_injective⟩ := rfl

@[simp, grind =] theorem leafRightAncestors_right (j : r.LeafNode) :
    (branch l r).leafRightAncestors (.right j) =
      insert .root ((r.leafRightAncestors j).map ⟨_, InternalNode.right_injective⟩) := rfl

@[simp, grind =] theorem nodeLeftAncestors_root : (branch l r).nodeLeftAncestors .root = ∅ := rfl

@[simp, grind =] theorem nodeLeftAncestors_left (u : l.InternalNode) :
    (branch l r).nodeLeftAncestors (.left u) =
      insert .root ((l.nodeLeftAncestors u).map ⟨_, InternalNode.left_injective⟩) := rfl

@[simp, grind =] theorem nodeLeftAncestors_right (w : r.InternalNode) :
    (branch l r).nodeLeftAncestors (.right w) =
      (r.nodeLeftAncestors w).map ⟨_, InternalNode.right_injective⟩ := rfl

@[simp, grind =] theorem nodeRightAncestors_root : (branch l r).nodeRightAncestors .root = ∅ := rfl

@[simp, grind =] theorem nodeRightAncestors_left (u : l.InternalNode) :
    (branch l r).nodeRightAncestors (.left u) =
      (l.nodeRightAncestors u).map ⟨_, InternalNode.left_injective⟩ := rfl

@[simp, grind =] theorem nodeRightAncestors_right (w : r.InternalNode) :
    (branch l r).nodeRightAncestors (.right w) =
      insert .root ((r.nodeRightAncestors w).map ⟨_, InternalNode.right_injective⟩) := rfl

@[simp, grind =] theorem leftLeaves_root :
    (branch l r).leftLeaves .root = Finset.univ.map ⟨_, LeafNode.left_injective⟩ := rfl

@[simp, grind =] theorem leftLeaves_left (u : l.InternalNode) :
    (branch l r).leftLeaves (.left u) = (l.leftLeaves u).map ⟨_, LeafNode.left_injective⟩ := rfl

@[simp, grind =] theorem leftLeaves_right (w : r.InternalNode) :
    (branch l r).leftLeaves (.right w) = (r.leftLeaves w).map ⟨_, LeafNode.right_injective⟩ := rfl

@[simp, grind =] theorem rightLeaves_root :
    (branch l r).rightLeaves .root = Finset.univ.map ⟨_, LeafNode.right_injective⟩ := rfl

@[simp, grind =] theorem rightLeaves_left (u : l.InternalNode) :
    (branch l r).rightLeaves (.left u) = (l.rightLeaves u).map ⟨_, LeafNode.left_injective⟩ := rfl

@[simp, grind =] theorem rightLeaves_right (w : r.InternalNode) :
    (branch l r).rightLeaves (.right w) = (r.rightLeaves w).map ⟨_, LeafNode.right_injective⟩ := rfl

@[simp, grind =] theorem subtreeLeaves_root :
    (branch l r).subtreeLeaves .root = Finset.univ := by ext ℓ; cases ℓ <;> simp [subtreeLeaves]
end AncestorSimp

/-- For every leaf `ℓ`, its left-ancestor and right-ancestor finsets are disjoint. -/
theorem disjoint_leafLeftAncestors_leafRightAncestors {t : BinaryTreeShape α} (ℓ : t.LeafNode) :
    Disjoint (t.leafLeftAncestors ℓ) (t.leafRightAncestors ℓ) := by
  induction t with | leaf _ => cases ℓ; simp | branch _ _ ihl ihr => cases ℓ <;>
    simp [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_map, ihl, ihr]

/-- For every internal vertex `v`, its strict left- and right-ancestor finsets are disjoint. -/
theorem disjoint_nodeLeftAncestors_nodeRightAncestors {t : BinaryTreeShape α}
    (v : t.InternalNode) : Disjoint (t.nodeLeftAncestors v) (t.nodeRightAncestors v) := by
  induction t with | leaf _ => exact isEmptyElim v | branch _ _ ihl ihr => cases v <;>
    simp [Finset.disjoint_insert_left, Finset.disjoint_insert_right, Finset.disjoint_map, ihl, ihr]

/-- For every internal vertex `v`, its left-leaf and right-leaf clusters are disjoint. -/
theorem disjoint_leftLeaves_rightLeaves {t : BinaryTreeShape α} (v : t.InternalNode) :
    Disjoint (t.leftLeaves v) (t.rightLeaves v) := by
  induction t with | leaf _ => exact isEmptyElim v | branch _ _ ihl ihr =>
    cases v <;> [simp [Finset.disjoint_left]; exact (Finset.disjoint_map _).mpr (ihl _);
      exact (Finset.disjoint_map _).mpr (ihr _)]

/-- Every internal vertex has a nonempty left leaf cluster. -/
theorem leftLeaves_nonempty {t : BinaryTreeShape α} (v : t.InternalNode) :
    (t.leftLeaves v).Nonempty := by
  induction t with | leaf _ => exact isEmptyElim v | branch _ _ ihl ihr =>
    cases v <;> [exact Finset.univ_nonempty.map; exact (ihl _).map; exact (ihr _).map]

/-- Every internal vertex has a nonempty right leaf cluster. -/
theorem rightLeaves_nonempty {t : BinaryTreeShape α} (v : t.InternalNode) :
    (t.rightLeaves v).Nonempty := by
  induction t with | leaf _ => exact isEmptyElim v | branch _ _ ihl ihr =>
    cases v <;> [exact Finset.univ_nonempty.map; exact (ihl _).map; exact (ihr _).map]

/-- Leaf-ancestor incidence on the left: `ℓ ∈ t.leftLeaves v ↔ v ∈ t.leafLeftAncestors ℓ`. -/
theorem mem_leftLeaves_iff {t : BinaryTreeShape α} {ℓ : t.LeafNode} {v : t.InternalNode} :
    ℓ ∈ t.leftLeaves v ↔ v ∈ t.leafLeftAncestors ℓ := by
  induction t with
  | leaf _ => exact isEmptyElim v | branch _ _ ihl ihr => cases ℓ <;> cases v <;> simp [ihl, ihr]

/-- Leaf-ancestor incidence on the right: `ℓ ∈ t.rightLeaves v ↔ v ∈ t.leafRightAncestors ℓ`. -/
theorem mem_rightLeaves_iff {t : BinaryTreeShape α} {ℓ : t.LeafNode} {v : t.InternalNode} :
    ℓ ∈ t.rightLeaves v ↔ v ∈ t.leafRightAncestors ℓ := by
  induction t with
  | leaf _ => exact isEmptyElim v | branch _ _ ihl ihr => cases ℓ <;> cases v <;> simp [ihl, ihr]
end AncestorsAndClusters
end BinaryTreeShape
end

public section
namespace Dynamics
open scoped InnerProductSpace

/-! ### 4. Cluster Masses, Cluster Barycenters, and Node Reduced Masses -/

section ClusterMassAndBarycenter
variable {α : Type*}

/-- Total mass $\sum_{\ell \in s} m_\ell$ of a leaf cluster `s : Finset t.LeafNode`. -/
def clusterMass {t : BinaryTreeShape α} (s : Finset t.LeafNode) (m : t.LeafNode → ℝ) : ℝ :=
  ∑ ℓ ∈ s, m ℓ

theorem clusterMass_def {t : BinaryTreeShape α} (s : Finset t.LeafNode) (m : t.LeafNode → ℝ) :
    clusterMass s m = ∑ ℓ ∈ s, m ℓ := by rfl

private theorem clusterMass_univ_branch (l r : BinaryTreeShape α)
    (m : (BinaryTreeShape.branch l r).LeafNode → ℝ) : clusterMass Finset.univ m =
      clusterMass Finset.univ (m ∘ .left) + clusterMass Finset.univ (m ∘ .right) :=
  BinaryTreeShape.sum_leafNode_branch l r m

/-- Strict positivity of `clusterMass s m` for any nonempty leaf cluster under positive masses. -/
theorem clusterMass_pos {t : BinaryTreeShape α} {s : Finset t.LeafNode} (hs : s.Nonempty)
    {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ) : 0 < clusterMass s m :=
  Finset.sum_pos (fun ℓ _ ↦ hm ℓ) hs

/-- Strict positivity of total tree mass `clusterMass Finset.univ m` under positive masses. -/
theorem clusterMass_univ_pos (t : BinaryTreeShape α) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ) :
    0 < clusterMass Finset.univ m := clusterMass_pos Finset.univ_nonempty hm

@[simp, grind =] theorem clusterMass_univ_comp_equiv {t : BinaryTreeShape α} {N : ℕ}
    (e : t.LeafNode ≃ Fin N) (m : Fin N → ℝ) : clusterMass Finset.univ (m ∘ e) = totalMass m := by
  simpa [clusterMass_def, totalMass_def] using Equiv.sum_comp e m

section Monoid
variable {E : Type*} [AddCommMonoid E] [Module ℝ E]
/-- Barycenter $(M_s)^{-1} \sum_{\ell \in s} m_\ell q_\ell$ of a leaf cluster `s`. -/
noncomputable def clusterBarycenter {t : BinaryTreeShape α} (s : Finset t.LeafNode)
    (m : t.LeafNode → ℝ) (q : t.LeafNode → E) : E := (clusterMass s m)⁻¹ • ∑ ℓ ∈ s, m ℓ • q ℓ

theorem clusterBarycenter_def {t : BinaryTreeShape α} (s : Finset t.LeafNode)
    (m : t.LeafNode → ℝ) (q : t.LeafNode → E) :
    clusterBarycenter s m q = (clusterMass s m)⁻¹ • ∑ ℓ ∈ s, m ℓ • q ℓ := by rfl

@[simp, grind =] theorem clusterBarycenter_add {t : BinaryTreeShape α} (s : Finset t.LeafNode)
    (m : t.LeafNode → ℝ) (q₁ q₂ : t.LeafNode → E) :
    clusterBarycenter s m (q₁ + q₂) = clusterBarycenter s m q₁ + clusterBarycenter s m q₂ := by
  simp only [clusterBarycenter_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

@[simp, grind =] theorem clusterBarycenter_smul {t : BinaryTreeShape α} (s : Finset t.LeafNode)
    (m : t.LeafNode → ℝ) (c : ℝ) (q : t.LeafNode → E) :
    clusterBarycenter s m (c • q) = c • clusterBarycenter s m q := by
  simp only [clusterBarycenter_def, Pi.smul_apply]
  rw [show (∑ ℓ ∈ s, m ℓ • c • q ℓ) = c • ∑ ℓ ∈ s, m ℓ • q ℓ by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_smul, smul_smul, mul_comm],
    smul_smul, smul_smul, mul_comm]

private theorem clusterMass_smul_clusterBarycenter {t : BinaryTreeShape α} {s : Finset t.LeafNode}
    {m : t.LeafNode → ℝ} (hm : clusterMass s m ≠ 0) (q : t.LeafNode → E) :
    clusterMass s m • clusterBarycenter s m q = ∑ ℓ ∈ s, m ℓ • q ℓ := smul_inv_smul₀ hm _

private theorem clusterBarycenter_univ_leaf {a : α} {m : (BinaryTreeShape.leaf a).LeafNode → ℝ}
    (hm : m .here ≠ 0) (q : (BinaryTreeShape.leaf a).LeafNode → E) :
    clusterBarycenter Finset.univ m q = q .here := by
  simp only [clusterBarycenter_def, clusterMass_def, Finset.univ_unique, Finset.sum_singleton]
  exact inv_smul_smul₀ hm _

private theorem clusterBarycenter_univ_branch {l r : BinaryTreeShape α}
    {m : (BinaryTreeShape.branch l r).LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (q : (BinaryTreeShape.branch l r).LeafNode → E) : clusterBarycenter Finset.univ m q =
      (clusterMass Finset.univ (m ∘ .left) + clusterMass Finset.univ (m ∘ .right))⁻¹ •
        (clusterMass Finset.univ (m ∘ .left) •
            clusterBarycenter Finset.univ (m ∘ .left) (q ∘ .left) +
          clusterMass Finset.univ (m ∘ .right) •
            clusterBarycenter Finset.univ (m ∘ .right) (q ∘ .right)) := by
  have hL := (clusterMass_univ_pos l (m := m ∘ .left) fun i ↦ hm (.left i)).ne'
  have hR := (clusterMass_univ_pos r (m := m ∘ .right) fun j ↦ hm (.right j)).ne'
  rw [clusterBarycenter_def, clusterMass_univ_branch,
    BinaryTreeShape.sum_leafNode_branch l r (fun ℓ ↦ m ℓ • q ℓ),
    show (∑ i : l.LeafNode, m (.left i) • q (.left i)) = ∑ i, (m ∘ .left) i • (q ∘ .left) i
      from rfl,
    show (∑ j : r.LeafNode, m (.right j) • q (.right j)) = ∑ j, (m ∘ .right) j • (q ∘ .right) j
      from rfl,
    ← clusterMass_smul_clusterBarycenter hL (q ∘ .left),
    ← clusterMass_smul_clusterBarycenter hR (q ∘ .right)]

@[simp, grind =] theorem clusterBarycenter_univ_comp_equiv {t : BinaryTreeShape α} {N : ℕ}
    (e : t.LeafNode ≃ Fin N) (m : Fin N → ℝ) (q : Fin N → E) :
    clusterBarycenter Finset.univ (m ∘ e) (q ∘ e) = barycenter m q := by
  rw [clusterBarycenter_def, barycenter_def, clusterMass_univ_comp_equiv]; congr 1
  simpa [Function.comp_apply] using Equiv.sum_comp e (fun i ↦ m i • q i)
end Monoid

/-- Left-cluster mass $M_L(t, m, v)$ at an internal vertex `v : t.InternalNode`. -/
def jacobiLeftMass (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (v : t.InternalNode) : ℝ :=
  clusterMass (t.leftLeaves v) m

/-- Right-cluster mass $M_R(t, m, v)$ at an internal vertex `v : t.InternalNode`. -/
def jacobiRightMass (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (v : t.InternalNode) : ℝ :=
  clusterMass (t.rightLeaves v) m

/-- Node reduced mass $\mu_v = M_L(v) M_R(v) / (M_L(v) + M_R(v))$ at `v : t.InternalNode`. -/
noncomputable def jacobiReducedMass (t : BinaryTreeShape α) (m : t.LeafNode → ℝ)
    (v : t.InternalNode) : ℝ :=
  jacobiLeftMass t m v * jacobiRightMass t m v / (jacobiLeftMass t m v + jacobiRightMass t m v)

theorem jacobiLeftMass_def (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (v : t.InternalNode) :
    jacobiLeftMass t m v = clusterMass (t.leftLeaves v) m := by rfl

theorem jacobiRightMass_def (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (v : t.InternalNode) :
    jacobiRightMass t m v = clusterMass (t.rightLeaves v) m := by rfl

theorem jacobiReducedMass_def (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (v : t.InternalNode) :
    jacobiReducedMass t m v = jacobiLeftMass t m v * jacobiRightMass t m v /
      (jacobiLeftMass t m v + jacobiRightMass t m v) := by rfl

section BranchMassSimp
open BinaryTreeShape
variable (l r : BinaryTreeShape α) (m : (branch l r).LeafNode → ℝ)
@[simp, grind =] theorem jacobiLeftMass_root :
    jacobiLeftMass (branch l r) m .root = clusterMass Finset.univ (m ∘ .left) := by
  simp [jacobiLeftMass_def, clusterMass_def, Function.comp_def]

@[simp, grind =] theorem jacobiLeftMass_left (u : l.InternalNode) :
    jacobiLeftMass (branch l r) m (.left u) = jacobiLeftMass l (m ∘ .left) u := by
  simp [jacobiLeftMass_def, clusterMass_def, Function.comp_def]

@[simp, grind =] theorem jacobiLeftMass_right (w : r.InternalNode) :
    jacobiLeftMass (branch l r) m (.right w) = jacobiLeftMass r (m ∘ .right) w := by
  simp [jacobiLeftMass_def, clusterMass_def, Function.comp_def]

@[simp, grind =] theorem jacobiRightMass_root :
    jacobiRightMass (branch l r) m .root = clusterMass Finset.univ (m ∘ .right) := by
  simp [jacobiRightMass_def, clusterMass_def, Function.comp_def]

@[simp, grind =] theorem jacobiRightMass_left (u : l.InternalNode) :
    jacobiRightMass (branch l r) m (.left u) = jacobiRightMass l (m ∘ .left) u := by
  simp [jacobiRightMass_def, clusterMass_def, Function.comp_def]

@[simp, grind =] theorem jacobiRightMass_right (w : r.InternalNode) :
    jacobiRightMass (branch l r) m (.right w) = jacobiRightMass r (m ∘ .right) w := by
  simp [jacobiRightMass_def, clusterMass_def, Function.comp_def]

@[simp, grind =] theorem jacobiReducedMass_root : jacobiReducedMass (branch l r) m .root =
    clusterMass Finset.univ (m ∘ .left) * clusterMass Finset.univ (m ∘ .right) /
      (clusterMass Finset.univ (m ∘ .left) + clusterMass Finset.univ (m ∘ .right)) := by
  simp [jacobiReducedMass_def]

@[simp, grind =] theorem jacobiReducedMass_left (u : l.InternalNode) :
    jacobiReducedMass (branch l r) m (.left u) = jacobiReducedMass l (m ∘ .left) u := by
  simp [jacobiReducedMass_def]

@[simp, grind =] theorem jacobiReducedMass_right (w : r.InternalNode) :
    jacobiReducedMass (branch l r) m (.right w) = jacobiReducedMass r (m ∘ .right) w := by
  simp [jacobiReducedMass_def]
end BranchMassSimp

/-- `jacobiLeftMass` is strictly positive whenever all leaf masses are strictly positive. -/
theorem jacobiLeftMass_pos (t : BinaryTreeShape α) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (v : t.InternalNode) : 0 < jacobiLeftMass t m v := clusterMass_pos (t.leftLeaves_nonempty v) hm

/-- `jacobiRightMass` is strictly positive whenever all leaf masses are strictly positive. -/
theorem jacobiRightMass_pos (t : BinaryTreeShape α) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (v : t.InternalNode) : 0 < jacobiRightMass t m v :=
  clusterMass_pos (t.rightLeaves_nonempty v) hm

/-- `jacobiReducedMass` is strictly positive whenever all leaf masses are strictly positive. -/
theorem jacobiReducedMass_pos (t : BinaryTreeShape α) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (v : t.InternalNode) : 0 < jacobiReducedMass t m v :=
  div_pos (mul_pos (jacobiLeftMass_pos t hm v) (jacobiRightMass_pos t hm v))
    (add_pos (jacobiLeftMass_pos t hm v) (jacobiRightMass_pos t hm v))
end ClusterMassAndBarycenter

/-! ### 5. Tree Jacobi Coordinates, Conjugate Momenta, and Linear Isomorphism -/

section JacobiCoordsAndEquiv
variable {α E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Relative Jacobi coordinate $\boldsymbol{\rho}_v = \boldsymbol{R}_R(v) - \boldsymbol{R}_L(v)$. -/
noncomputable def jacobiCoord (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (q : t.LeafNode → E)
    (v : t.InternalNode) : E :=
  clusterBarycenter (t.rightLeaves v) m q - clusterBarycenter (t.leftLeaves v) m q

/-- Conjugate Jacobi momentum $\boldsymbol{\pi}_v = (M_L + M_R)^{-1}(M_L P_R - M_R P_L)$. -/
noncomputable def jacobiMomentum (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (p : t.LeafNode → E)
    (v : t.InternalNode) : E := (jacobiLeftMass t m v + jacobiRightMass t m v)⁻¹ •
      (jacobiLeftMass t m v • ∑ ℓ ∈ t.rightLeaves v, p ℓ -
        jacobiRightMass t m v • ∑ ℓ ∈ t.leftLeaves v, p ℓ)

theorem jacobiCoord_def (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (q : t.LeafNode → E)
    (v : t.InternalNode) : jacobiCoord t m q v =
      clusterBarycenter (t.rightLeaves v) m q - clusterBarycenter (t.leftLeaves v) m q := by rfl

theorem jacobiMomentum_def (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (p : t.LeafNode → E)
    (v : t.InternalNode) : jacobiMomentum t m p v =
      (jacobiLeftMass t m v + jacobiRightMass t m v)⁻¹ •
        (jacobiLeftMass t m v • ∑ ℓ ∈ t.rightLeaves v, p ℓ -
          jacobiRightMass t m v • ∑ ℓ ∈ t.leftLeaves v, p ℓ) := by rfl

section BranchCoordSimp
open BinaryTreeShape
variable (l r : BinaryTreeShape α) (m : (branch l r).LeafNode → ℝ)
@[simp, grind =] theorem jacobiCoord_root (q : (branch l r).LeafNode → E) :
    jacobiCoord (branch l r) m q .root = clusterBarycenter Finset.univ (m ∘ .right) (q ∘ .right) -
      clusterBarycenter Finset.univ (m ∘ .left) (q ∘ .left) := by
  simp [jacobiCoord_def, clusterBarycenter_def, clusterMass_def, Function.comp_def]

@[simp, grind =] theorem jacobiCoord_left (q : (branch l r).LeafNode → E) (u : l.InternalNode) :
    jacobiCoord (branch l r) m q (.left u) = jacobiCoord l (m ∘ .left) (q ∘ .left) u := by
  simp [jacobiCoord_def, clusterBarycenter_def, clusterMass_def, Function.comp_def]

@[simp, grind =] theorem jacobiCoord_right (q : (branch l r).LeafNode → E) (w : r.InternalNode) :
    jacobiCoord (branch l r) m q (.right w) = jacobiCoord r (m ∘ .right) (q ∘ .right) w := by
  simp [jacobiCoord_def, clusterBarycenter_def, clusterMass_def, Function.comp_def]

@[simp, grind =] theorem jacobiMomentum_root (p : (branch l r).LeafNode → E) :
    jacobiMomentum (branch l r) m p .root =
      (clusterMass Finset.univ (m ∘ .left) + clusterMass Finset.univ (m ∘ .right))⁻¹ •
        (clusterMass Finset.univ (m ∘ .left) • ∑ j : r.LeafNode, p (.right j) -
          clusterMass Finset.univ (m ∘ .right) • ∑ i : l.LeafNode, p (.left i)) := by
  simp [jacobiMomentum_def]

@[simp, grind =] theorem jacobiMomentum_left (p : (branch l r).LeafNode → E) (u : l.InternalNode) :
    jacobiMomentum (branch l r) m p (.left u) = jacobiMomentum l (m ∘ .left) (p ∘ .left) u := by
  simp [jacobiMomentum_def, Function.comp_def]

@[simp, grind =] theorem jacobiMomentum_right (p : (branch l r).LeafNode → E) (w : r.InternalNode) :
    jacobiMomentum (branch l r) m p (.right w) = jacobiMomentum r (m ∘ .right) (p ∘ .right) w := by
  simp [jacobiMomentum_def, Function.comp_def]
end BranchCoordSimp

@[simp, grind =] theorem jacobiCoord_add (t : BinaryTreeShape α) (m : t.LeafNode → ℝ)
    (q₁ q₂ : t.LeafNode → E) (v : t.InternalNode) :
    jacobiCoord t m (q₁ + q₂) v = jacobiCoord t m q₁ v + jacobiCoord t m q₂ v := by
  simp only [jacobiCoord_def, clusterBarycenter_add]; abel

@[simp, grind =] theorem jacobiCoord_smul (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (c : ℝ)
    (q : t.LeafNode → E) (v : t.InternalNode) :
    jacobiCoord t m (c • q) v = c • jacobiCoord t m q v := by
  simp only [jacobiCoord_def, clusterBarycenter_smul, smul_sub]

/-- **Velocity–momentum relation**: $\boldsymbol{\pi}_v(m u) = \mu_v \boldsymbol{\rho}_v(u)$. -/
theorem jacobiMomentum_velocity (t : BinaryTreeShape α) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (u : t.LeafNode → E) (v : t.InternalNode) :
    jacobiMomentum t m (fun ℓ ↦ m ℓ • u ℓ) v = jacobiReducedMass t m v • jacobiCoord t m u v := by
  rw [jacobiMomentum_def, jacobiReducedMass_def, jacobiCoord_def,
    ← clusterMass_smul_clusterBarycenter (jacobiRightMass_pos t hm v).ne',
    ← clusterMass_smul_clusterBarycenter (jacobiLeftMass_pos t hm v).ne',
    ← jacobiRightMass_def, ← jacobiLeftMass_def, smul_smul, smul_smul,
    mul_comm (jacobiRightMass t m v) (jacobiLeftMass t m v), ← smul_sub, smul_smul, div_eq_inv_mul]

private noncomputable def jacobiInverse :
    (t : BinaryTreeShape α) → (t.LeafNode → ℝ) → E × (t.InternalNode → E) → t.LeafNode → E
  | .leaf _, _, ⟨c, _⟩, .here => c
  | .branch l _, m, ⟨c, ρ⟩, .left i =>
    let mL := clusterMass Finset.univ (m ∘ .left); let mR := clusterMass Finset.univ (m ∘ .right)
    jacobiInverse l (m ∘ .left) (c - (mR / (mL + mR)) • ρ .root, ρ ∘ .left) i
  | .branch _ r, m, ⟨c, ρ⟩, .right j =>
    let mL := clusterMass Finset.univ (m ∘ .left); let mR := clusterMass Finset.univ (m ∘ .right)
    jacobiInverse r (m ∘ .right) (c + (mL / (mL + mR)) • ρ .root, ρ ∘ .right) j

private lemma two_bary_left {mL mR : ℝ} (h : mL + mR ≠ 0) (bL bR : E) :
    (mL + mR)⁻¹ • (mL • bL + mR • bR) - (mR / (mL + mR)) • (bR - bL) = bL := by
  rw [div_eq_inv_mul, mul_smul, ← smul_sub, show (mL • bL + mR • bR) - mR • (bR - bL) =
    (mL + mR) • bL by module, inv_smul_smul₀ h]

private lemma two_bary_right {mL mR : ℝ} (h : mL + mR ≠ 0) (bL bR : E) :
    (mL + mR)⁻¹ • (mL • bL + mR • bR) + (mL / (mL + mR)) • (bR - bL) = bR := by
  rw [div_eq_inv_mul, mul_smul, ← smul_add, show (mL • bL + mR • bR) + mL • (bR - bL) =
    (mL + mR) • bR by module, inv_smul_smul₀ h]

private theorem jacobiInverse_left_inv (t : BinaryTreeShape α) {m : t.LeafNode → ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (q : t.LeafNode → E) :
    jacobiInverse t m (clusterBarycenter Finset.univ m q, jacobiCoord t m q) = q := by
  induction t with
  | leaf _ => ext ℓ; cases ℓ; rw [jacobiInverse, clusterBarycenter_univ_leaf (hm .here).ne']
  | branch l r ihl ihr =>
    have hLR := (add_pos (clusterMass_univ_pos l (m := m ∘ .left) fun i ↦ hm (.left i))
      (clusterMass_univ_pos r (m := m ∘ .right) fun j ↦ hm (.right j))).ne'
    ext ℓ; cases ℓ with
    | left i =>
      simp only [jacobiInverse]; rw [clusterBarycenter_univ_branch hm, jacobiCoord_root,
        two_bary_left hLR, show (jacobiCoord (.branch l r) m q ∘ .left) =
          jacobiCoord l (m ∘ .left) (q ∘ .left) from funext (jacobiCoord_left l r m q)]
      exact congr_fun (ihl (m := m ∘ .left) (fun i' ↦ hm (.left i')) (q ∘ .left)) i
    | right j =>
      simp only [jacobiInverse]; rw [clusterBarycenter_univ_branch hm, jacobiCoord_root,
        two_bary_right hLR, show (jacobiCoord (.branch l r) m q ∘ .right) =
          jacobiCoord r (m ∘ .right) (q ∘ .right) from funext (jacobiCoord_right l r m q)]
      exact congr_fun (ihr (m := m ∘ .right) (fun j' ↦ hm (.right j')) (q ∘ .right)) j

private theorem jacobiInverse_right_inv (t : BinaryTreeShape α) {m : t.LeafNode → ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (x : E × (t.InternalNode → E)) :
    (clusterBarycenter Finset.univ m (jacobiInverse t m x),
        jacobiCoord t m (jacobiInverse t m x)) = x := by
  induction t with
  | leaf _ =>
    rcases x with ⟨c, _⟩; refine Prod.ext ?_ (funext isEmptyElim)
    rw [show jacobiInverse _ m _ = fun _ ↦ c from funext fun | .here => rfl]
    exact clusterBarycenter_univ_leaf (hm .here).ne' (fun _ ↦ c)
  | branch l r ihl ihr =>
    rcases x with ⟨c, ρ⟩
    set mL := clusterMass Finset.univ (m ∘ .left); set mR := clusterMass Finset.univ (m ∘ .right)
    have hLR : mL + mR ≠ 0 := (add_pos (clusterMass_univ_pos l fun i ↦ hm (.left i))
      (clusterMass_univ_pos r fun j ↦ hm (.right j))).ne'
    set cL := c - (mR / (mL + mR)) • ρ .root; set cR := c + (mL / (mL + mR)) • ρ .root
    have hL := ihl (m := m ∘ .left) (fun i ↦ hm (.left i)) (cL, ρ ∘ .left)
    have hR := ihr (m := m ∘ .right) (fun j ↦ hm (.right j)) (cR, ρ ∘ .right)
    have hbL : clusterBarycenter Finset.univ (m ∘ .left)
        (jacobiInverse (.branch l r) m (c, ρ) ∘ .left) = cL := congrArg Prod.fst hL
    have hbR : clusterBarycenter Finset.univ (m ∘ .right)
        (jacobiInverse (.branch l r) m (c, ρ) ∘ .right) = cR := congrArg Prod.fst hR
    refine Prod.ext (by
      dsimp only; rw [clusterBarycenter_univ_branch hm, hbL, hbR, show mL • cL + mR • cR =
        (mL + mR) • c by dsimp only [cL, cR]; rw [smul_sub, smul_add, smul_smul, smul_smul,
          show mL * (mR / (mL + mR)) = mR * (mL / (mL + mR)) by ring, add_smul]; abel,
        inv_smul_smul₀ hLR]) (funext fun v ↦ ?_)
    dsimp only; cases v with
    | root =>
      rw [jacobiCoord_root, hbL, hbR]; dsimp only [cL, cR]
      rw [show (c + (mL / (mL + mR)) • ρ .root) - (c - (mR / (mL + mR)) • ρ .root) =
        ((mL + mR) / (mL + mR)) • ρ .root by rw [add_div]; module, div_self hLR, one_smul]
    | left u => rw [jacobiCoord_left]; exact congr_fun (congrArg Prod.snd hL) u
    | right w => rw [jacobiCoord_right]; exact congr_fun (congrArg Prod.snd hR) w

/-- **Tree Jacobi linear isomorphism** `(t.LeafNode → E) ≃ₗ[ℝ] E × (t.InternalNode → E)`. -/
noncomputable def jacobiLinearEquiv (t : BinaryTreeShape α) {m : t.LeafNode → ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) : (t.LeafNode → E) ≃ₗ[ℝ] E × (t.InternalNode → E) where
  toFun q := (clusterBarycenter Finset.univ m q, jacobiCoord t m q)
  map_add' q₁ q₂ := Prod.ext (clusterBarycenter_add _ _ _ _) (funext (jacobiCoord_add t m q₁ q₂))
  map_smul' c q := Prod.ext (clusterBarycenter_smul _ _ _ _) (funext (jacobiCoord_smul t m c q))
  invFun := jacobiInverse t m
  left_inv := jacobiInverse_left_inv t hm
  right_inv := jacobiInverse_right_inv t hm

@[simp, grind =] theorem jacobiLinearEquiv_apply (t : BinaryTreeShape α) {m : t.LeafNode → ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (q : t.LeafNode → E) :
    jacobiLinearEquiv t hm q = (clusterBarycenter Finset.univ m q, jacobiCoord t m q) := by rfl

/-- Explicit path-to-root ancestor reconstruction formula for `(jacobiLinearEquiv t hm).symm`. -/
theorem jacobiLinearEquiv_symm_apply (t : BinaryTreeShape α) {m : t.LeafNode → ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (c : E) (ρ : t.InternalNode → E) (ℓ : t.LeafNode) :
    (jacobiLinearEquiv t hm).symm (c, ρ) ℓ =
      c - (∑ v ∈ t.leafLeftAncestors ℓ,
          (jacobiRightMass t m v / (jacobiLeftMass t m v + jacobiRightMass t m v)) • ρ v) +
        ∑ v ∈ t.leafRightAncestors ℓ,
          (jacobiLeftMass t m v / (jacobiLeftMass t m v + jacobiRightMass t m v)) • ρ v := by
  change jacobiInverse t m (c, ρ) ℓ = _; induction t generalizing c with
  | leaf _ => cases ℓ; simp [jacobiInverse]
  | branch l r ihl ihr =>
    cases ℓ with
    | left i =>
      simp only [jacobiInverse]; rw [ihl (m := m ∘ .left) (fun i' ↦ hm (.left i')),
        BinaryTreeShape.leafLeftAncestors_left, BinaryTreeShape.leafRightAncestors_left,
        Finset.sum_insert (by simp), Finset.sum_map, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, jacobiLeftMass_root, jacobiRightMass_root,
        jacobiLeftMass_left, jacobiRightMass_left, Function.comp_apply]; abel
    | right j =>
      simp only [jacobiInverse]; rw [ihr (m := m ∘ .right) (fun j' ↦ hm (.right j')),
        BinaryTreeShape.leafLeftAncestors_right, BinaryTreeShape.leafRightAncestors_right,
        Finset.sum_insert (by simp), Finset.sum_map, Finset.sum_map]
      simp only [Function.Embedding.coeFn_mk, jacobiLeftMass_root, jacobiRightMass_root,
        jacobiLeftMass_right, jacobiRightMass_right, Function.comp_apply]; abel
end JacobiCoordsAndEquiv

/-! ### 6. Lim's Orthogonal Decompositions -/

section LimOrthogonal
variable {α : Type*}

private lemma two_cluster_bilinear {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] E →ₗ[ℝ] F) {mL mR : ℝ} (hLR : mL + mR ≠ 0)
    (bL bR pL pR : E) : B ((mL + mR)⁻¹ • (mL • bL + mR • bR)) (pL + pR) +
      B (bR - bL) ((mL + mR)⁻¹ • (mL • pR - mR • pL)) = B bL pL + B bR pR := by
  calc B ((mL + mR)⁻¹ • (mL • bL + mR • bR)) (pL + pR) +
        B (bR - bL) ((mL + mR)⁻¹ • (mL • pR - mR • pL))
      = (mL + mR)⁻¹ • ((mL • B bL pL + mR • B bR pL + (mL • B bL pR + mR • B bR pR)) +
          (mL • (B bR pR - B bL pR) - mR • (B bR pL - B bL pL))) := by
        simp only [map_smul, map_add, map_sub, LinearMap.smul_apply, LinearMap.add_apply,
          LinearMap.sub_apply, smul_add]
    _ = (mL + mR)⁻¹ • ((mL + mR) • (B bL pL + B bR pR)) := by congr 1; module
    _ = B bL pL + B bR pR := inv_smul_smul₀ hLR _

/-- **Lim's bilinear pairing decomposition** for any ℝ-bilinear map `B : E →ₗ[ℝ] E →ₗ[ℝ] F`. -/
theorem sum_bilinear_eq_jacobi {E F : Type*} [AddCommGroup E] [Module ℝ E]
    [AddCommGroup F] [Module ℝ F] (B : E →ₗ[ℝ] E →ₗ[ℝ] F) (t : BinaryTreeShape α)
    {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ) (q p : t.LeafNode → E) :
    ∑ ℓ, B (q ℓ) (p ℓ) = B (clusterBarycenter Finset.univ m q) (∑ ℓ, p ℓ) +
      ∑ v, B (jacobiCoord t m q v) (jacobiMomentum t m p v) := by
  induction t with
  | leaf _ =>
    rw [clusterBarycenter_univ_leaf (hm .here).ne']
    simp only [Finset.univ_unique, Finset.sum_singleton, Finset.univ_eq_empty, Finset.sum_empty,
      add_zero]; rfl
  | branch l r ihl ihr =>
    have hLR := (add_pos (clusterMass_univ_pos l (m := m ∘ .left) fun i ↦ hm (.left i))
      (clusterMass_univ_pos r (m := m ∘ .right) fun j ↦ hm (.right j))).ne'
    have hL_ih := ihl (m := m ∘ .left) (fun i ↦ hm (.left i)) (q ∘ .left) (p ∘ .left)
    have hR_ih := ihr (m := m ∘ .right) (fun j ↦ hm (.right j)) (q ∘ .right) (p ∘ .right)
    simp only [Function.comp_apply] at hL_ih hR_ih
    rw [BinaryTreeShape.sum_leafNode_branch l r (fun ℓ ↦ B (q ℓ) (p ℓ)), hL_ih, hR_ih,
      BinaryTreeShape.sum_internalNode_branch l r, clusterBarycenter_univ_branch hm,
      BinaryTreeShape.sum_leafNode_branch l r p, jacobiCoord_root, jacobiMomentum_root]
    simp only [jacobiCoord_left, jacobiMomentum_left, jacobiCoord_right, jacobiMomentum_right]
    rw [add_add_add_comm, ← two_cluster_bilinear B hLR]; abel

section InnerProduct
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
/-- **Lim's mass inner-product orthogonal splitting** along any binary Jacobi tree. -/
theorem sum_mul_inner_eq_jacobi (t : BinaryTreeShape α) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (u w : t.LeafNode → E) : ∑ ℓ, m ℓ * ⟪u ℓ, w ℓ⟫_ℝ = clusterMass Finset.univ m *
      ⟪clusterBarycenter Finset.univ m u, clusterBarycenter Finset.univ m w⟫_ℝ +
      ∑ v, jacobiReducedMass t m v * ⟪jacobiCoord t m u v, jacobiCoord t m w v⟫_ℝ := by
  have hbil := sum_bilinear_eq_jacobi (innerₗ E) t hm u (fun ℓ ↦ m ℓ • w ℓ)
  simp only [innerₗ_apply_apply, real_inner_smul_right] at hbil
  rw [hbil, ← clusterMass_smul_clusterBarycenter (clusterMass_univ_pos t hm).ne' w,
    real_inner_smul_right]; congr 1
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [jacobiMomentum_velocity t hm w v, real_inner_smul_right]

/-- **Lim's velocity kinetic / moment-of-inertia norm-squared splitting**. -/
theorem sum_mul_norm_sq_eq_jacobi (t : BinaryTreeShape α) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    (u : t.LeafNode → E) : ∑ ℓ, m ℓ * ‖u ℓ‖ ^ 2 =
      clusterMass Finset.univ m * ‖clusterBarycenter Finset.univ m u‖ ^ 2 +
      ∑ v, jacobiReducedMass t m v * ‖jacobiCoord t m u v‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using sum_mul_inner_eq_jacobi t hm u u

/-- Bridge rewriting `Dynamics.massInner` along any leaf bijection `e : t.LeafNode ≃ Fin N`. -/
theorem massInner_comp_equiv_eq_jacobi (t : BinaryTreeShape α) {N : ℕ} (e : t.LeafNode ≃ Fin N)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) (u w : Fin N → E) :
    massInner m u w = totalMass m * ⟪barycenter m u, barycenter m w⟫_ℝ +
      ∑ v, jacobiReducedMass t (m ∘ e) v *
        ⟪jacobiCoord t (m ∘ e) (u ∘ e) v, jacobiCoord t (m ∘ e) (w ∘ e) v⟫_ℝ := by
  have hsum : massInner m u w = ∑ ℓ, (m ∘ e) ℓ * ⟪(u ∘ e) ℓ, (w ∘ e) ℓ⟫_ℝ := by
    simpa [massInner_def, Function.comp_apply] using
      (Equiv.sum_comp e (fun i ↦ m i * ⟪u i, w i⟫_ℝ)).symm
  rw [hsum, sum_mul_inner_eq_jacobi t (m := m ∘ e) (fun ℓ ↦ hm (e ℓ)), clusterMass_univ_comp_equiv,
    clusterBarycenter_univ_comp_equiv, clusterBarycenter_univ_comp_equiv]

/-- Bridge rewriting `Dynamics.massNormSq` along any leaf bijection `e : t.LeafNode ≃ Fin N`. -/
theorem massNormSq_comp_equiv_eq_jacobi (t : BinaryTreeShape α) {N : ℕ} (e : t.LeafNode ≃ Fin N)
    {m : Fin N → ℝ} (hm : ∀ i, 0 < m i) (u : Fin N → E) :
    massNormSq m u = totalMass m * ‖barycenter m u‖ ^ 2 +
      ∑ v, jacobiReducedMass t (m ∘ e) v * ‖jacobiCoord t (m ∘ e) (u ∘ e) v‖ ^ 2 := by
  rw [massNormSq_def, massInner_comp_equiv_eq_jacobi t e hm u u]
  simp only [real_inner_self_eq_norm_sq]

/-- **Lim's conjugate-momentum kinetic energy splitting** for positive leaf masses. -/
theorem sum_norm_sq_div_two_mul_mass_eq_jacobi (t : BinaryTreeShape α) {m : t.LeafNode → ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (p : t.LeafNode → E) :
    ∑ ℓ, ‖p ℓ‖ ^ 2 / (2 * m ℓ) = ‖∑ ℓ, p ℓ‖ ^ 2 / (2 * clusterMass Finset.univ m) +
      ∑ v, ‖jacobiMomentum t m p v‖ ^ 2 / (2 * jacobiReducedMass t m v) := by
  set u : t.LeafNode → E := fun ℓ ↦ (m ℓ)⁻¹ • p ℓ
  have hmu : (fun ℓ ↦ m ℓ • u ℓ) = p := funext fun ℓ ↦ smul_inv_smul₀ (hm ℓ).ne' (p ℓ)
  have hM0 := (clusterMass_univ_pos t hm).ne'
  have hlhs : ∑ ℓ, ‖p ℓ‖ ^ 2 / (2 * m ℓ) = (1 / 2) * ∑ ℓ, m ℓ * ‖u ℓ‖ ^ 2 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    have hm0 := (hm ℓ).ne'; simp only [u, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hm0]
  have hbary : clusterBarycenter Finset.univ m u = (clusterMass Finset.univ m)⁻¹ • ∑ ℓ, p ℓ :=
    congrArg ((clusterMass Finset.univ m)⁻¹ • ·) (congrArg (∑ ℓ, · ℓ) hmu)
  have hcm : (1 / 2) * (clusterMass Finset.univ m * ‖clusterBarycenter Finset.univ m u‖ ^ 2) =
      ‖∑ ℓ, p ℓ‖ ^ 2 / (2 * clusterMass Finset.univ m) := by
    rw [hbary, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; field_simp [hM0]
  have hint : (1 / 2) * (∑ v, jacobiReducedMass t m v * ‖jacobiCoord t m u v‖ ^ 2) =
      ∑ v, ‖jacobiMomentum t m p v‖ ^ 2 / (2 * jacobiReducedMass t m v) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hμv := (jacobiReducedMass_pos t hm v).ne'
    rw [show jacobiMomentum t m p v = jacobiReducedMass t m v • jacobiCoord t m u v by
      rw [← hmu, jacobiMomentum_velocity t hm u v], norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    field_simp [hμv]
  rw [hlhs, sum_mul_norm_sq_eq_jacobi t hm u, mul_add, hcm, hint]
end InnerProduct
end LimOrthogonal

/-! ### 7. Telescoping Reduced-Mass Product, Smith's Reduced Mass, and Mass-Weighted Scaling -/

section SmithReducedMass
variable {α : Type*}

/-- **Telescoping product of node reduced masses**: $\prod_v \mu_v = (\prod_\ell m_\ell) / M$. -/
theorem prod_jacobiReducedMass (t : BinaryTreeShape α) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ) :
    ∏ v : t.InternalNode, jacobiReducedMass t m v =
      (∏ ℓ : t.LeafNode, m ℓ) / clusterMass Finset.univ m := by
  induction t with
  | leaf _ =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.univ_unique, Finset.prod_singleton,
      clusterMass_def, Finset.sum_singleton]; exact (div_self (hm .here).ne').symm
  | branch l r ihl ihr =>
    have hL := (clusterMass_univ_pos l (m := m ∘ .left) fun i ↦ hm (.left i)).ne'
    have hR := (clusterMass_univ_pos r (m := m ∘ .right) fun j ↦ hm (.right j)).ne'
    have hLR := (add_pos (clusterMass_univ_pos l (m := m ∘ .left) fun i ↦ hm (.left i))
      (clusterMass_univ_pos r (m := m ∘ .right) fun j ↦ hm (.right j))).ne'
    rw [BinaryTreeShape.prod_internalNode_branch l r, jacobiReducedMass_root]
    simp only [jacobiReducedMass_left, jacobiReducedMass_right]
    rw [ihl (m := m ∘ .left) (fun i ↦ hm (.left i)), ihr (m := m ∘ .right) (fun j ↦ hm (.right j)),
      BinaryTreeShape.prod_leafNode_branch l r, clusterMass_univ_branch]
    have hpL : (∏ ℓ, (m ∘ .left) ℓ) = ∏ i : l.LeafNode, m (.left i) := rfl
    have hpR : (∏ ℓ, (m ∘ .right) ℓ) = ∏ j : r.LeafNode, m (.right j) := rfl
    rw [hpL, hpR]; field_simp [hL, hR, hLR]

/-- Tree reduced mass $((\prod_\ell m_\ell) / M_{\mathrm{tot}})^{1 / b(t)}$ on `t`. -/
noncomputable def treeReducedMass (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) : ℝ :=
  ((∏ ℓ, m ℓ) / clusterMass Finset.univ m) ^ ((1 : ℝ) / (t.numBranches : ℝ))

/-- **Smith's reduced mass** $((\prod_i m_i) / M(m))^{1 / (N - 1)}$ of `m : Fin N → ℝ`. -/
noncomputable def smithReducedMass {N : ℕ} (m : Fin N → ℝ) : ℝ :=
  ((∏ i, m i) / totalMass m) ^ ((1 : ℝ) / ((N - 1 : ℕ) : ℝ))

theorem treeReducedMass_def (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) : treeReducedMass t m =
    ((∏ ℓ, m ℓ) / clusterMass Finset.univ m) ^ ((1 : ℝ) / (t.numBranches : ℝ)) := by rfl

theorem smithReducedMass_def {N : ℕ} (m : Fin N → ℝ) : smithReducedMass m =
    ((∏ i, m i) / totalMass m) ^ ((1 : ℝ) / ((N - 1 : ℕ) : ℝ)) := by rfl

/-- `treeReducedMass t m` is strictly positive whenever all leaf masses are strictly positive. -/
theorem treeReducedMass_pos (t : BinaryTreeShape α) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ) :
    0 < treeReducedMass t m :=
  Real.rpow_pos_of_pos (div_pos (Finset.prod_pos fun ℓ _ ↦ hm ℓ) (clusterMass_univ_pos t hm)) _

/-- When `0 < t.numBranches` and leaf masses are positive, `(treeReducedMass t m) ^ t.numBranches`
recovers $\prod_v \mu_v$. -/
theorem treeReducedMass_pow_numBranches (t : BinaryTreeShape α) {m : t.LeafNode → ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) (hb : 0 < t.numBranches) :
    (treeReducedMass t m) ^ t.numBranches = ∏ v, jacobiReducedMass t m v := by
  have hbase : 0 ≤ (∏ ℓ, m ℓ) / clusterMass Finset.univ m :=
    (div_pos (Finset.prod_pos fun ℓ _ ↦ hm ℓ) (clusterMass_univ_pos t hm)).le
  rw [treeReducedMass_def, ← Real.rpow_natCast, ← Real.rpow_mul hbase,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hb.ne'), Real.rpow_one, prod_jacobiReducedMass t hm]

/-- Reindexing along any bijection `e : t.LeafNode ≃ Fin N` identifies `treeReducedMass` with
`smithReducedMass`, independently of the binary tree topology `t`. -/
@[simp, grind =] theorem treeReducedMass_comp_equiv (t : BinaryTreeShape α) {N : ℕ}
    (e : t.LeafNode ≃ Fin N) (m : Fin N → ℝ) : treeReducedMass t (m ∘ e) = smithReducedMass m := by
  have hcard : t.numBranches + 1 = N := by
    rw [← t.card_leafNode, Fintype.card_congr e, Fintype.card_fin]
  rw [treeReducedMass_def, smithReducedMass_def, clusterMass_univ_comp_equiv,
    show t.numBranches = N - 1 by omega]
  exact congrArg (fun x ↦ (x / totalMass m) ^ ((1 : ℝ) / ((N - 1 : ℕ) : ℝ))) (Equiv.prod_comp e m)

/-- For any tree `t : BinaryTreeShape (Fin N)` whose leaves bijectively index `Fin N`,
`treeReducedMass t (m ∘ t.leafLabel)` equals `smithReducedMass m`. -/
theorem treeReducedMass_eq_smithReducedMass {N : ℕ} {t : BinaryTreeShape (Fin N)}
    (hd : t.leafLabels.Nodup) (hmem : ∀ i : Fin N, i ∈ t.leafLabels) (m : Fin N → ℝ) :
    treeReducedMass t (m ∘ t.leafLabel) = smithReducedMass m :=
  treeReducedMass_comp_equiv t (t.leafEquivFin hd hmem) m

section MassWeighted
variable {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Mass-weighted Jacobi coordinate $\sqrt{\mu_v / \mu}\,\boldsymbol{\rho}_v$. -/
noncomputable def massWeightedJacobiCoord (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (μ : ℝ)
    (q : t.LeafNode → E) (v : t.InternalNode) : E :=
  Real.sqrt (jacobiReducedMass t m v / μ) • jacobiCoord t m q v

/-- Mass-weighted conjugate Jacobi momentum $\sqrt{\mu / \mu_v}\,\boldsymbol{\pi}_v$. -/
noncomputable def massWeightedJacobiMomentum (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (μ : ℝ)
    (p : t.LeafNode → E) (v : t.InternalNode) : E :=
  Real.sqrt (μ / jacobiReducedMass t m v) • jacobiMomentum t m p v

theorem massWeightedJacobiCoord_def (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (μ : ℝ)
    (q : t.LeafNode → E) (v : t.InternalNode) : massWeightedJacobiCoord t m μ q v =
      Real.sqrt (jacobiReducedMass t m v / μ) • jacobiCoord t m q v := by rfl

theorem massWeightedJacobiMomentum_def (t : BinaryTreeShape α) (m : t.LeafNode → ℝ) (μ : ℝ)
    (p : t.LeafNode → E) (v : t.InternalNode) : massWeightedJacobiMomentum t m μ p v =
      Real.sqrt (μ / jacobiReducedMass t m v) • jacobiMomentum t m p v := by rfl

/-- **Uniformized kinematic velocity–momentum relation** for `0 < μ` and positive leaf masses. -/
theorem massWeightedJacobiMomentum_velocity (t : BinaryTreeShape α) {m : t.LeafNode → ℝ}
    (hm : ∀ ℓ, 0 < m ℓ) {μ : ℝ} (hμ : 0 < μ) (u : t.LeafNode → E) (v : t.InternalNode) :
    massWeightedJacobiMomentum t m μ (fun ℓ ↦ m ℓ • u ℓ) v =
      μ • massWeightedJacobiCoord t m μ u v := by
  have hμv := jacobiReducedMass_pos t hm v
  rw [massWeightedJacobiMomentum_def, massWeightedJacobiCoord_def,
    jacobiMomentum_velocity t hm u v, smul_smul, smul_smul]; congr 1
  rw [Real.sqrt_div hμ.le, Real.sqrt_div hμv.le]
  have hsμ := (Real.sqrt_pos.mpr hμ).ne'; have hsμv := (Real.sqrt_pos.mpr hμv).ne'
  field_simp [hsμ, hsμv]; nlinarith [Real.sq_sqrt hμ.le, Real.sq_sqrt hμv.le]

/-- **Symplectic / bilinear pairing invariance** of mass-weighted Jacobi coordinates and momenta. -/
theorem bilinear_massWeightedJacobiCoord_eq {F : Type*} [AddCommGroup F] [Module ℝ F]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] F) (t : BinaryTreeShape α) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    {μ : ℝ} (hμ : 0 < μ) (q p : t.LeafNode → E) (v : t.InternalNode) :
    B (massWeightedJacobiCoord t m μ q v) (massWeightedJacobiMomentum t m μ p v) =
      B (jacobiCoord t m q v) (jacobiMomentum t m p v) := by
  have hμv := jacobiReducedMass_pos t hm v
  rw [massWeightedJacobiCoord_def, massWeightedJacobiMomentum_def, map_smul, map_smul,
    LinearMap.smul_apply, smul_smul, ← Real.sqrt_mul (div_pos hμ hμv).le,
    show μ / jacobiReducedMass t m v * (jacobiReducedMass t m v / μ) = 1 by
      field_simp [hμ.ne', hμv.ne'], Real.sqrt_one, one_smul]
end MassWeighted
/-- **Mass-weighted kinetic-energy uniformization** on any real normed space. -/
theorem sum_norm_sq_div_two_mul_jacobiReducedMass_eq {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (t : BinaryTreeShape α) {m : t.LeafNode → ℝ} (hm : ∀ ℓ, 0 < m ℓ)
    {μ : ℝ} (hμ : 0 < μ) (p : t.LeafNode → E) :
    ∑ v, ‖jacobiMomentum t m p v‖ ^ 2 / (2 * jacobiReducedMass t m v) =
      (∑ v, ‖massWeightedJacobiMomentum t m μ p v‖ ^ 2) / (2 * μ) := by
  rw [Finset.sum_div]; refine Finset.sum_congr rfl fun v _ ↦ ?_
  have hμv := jacobiReducedMass_pos t hm v
  rw [massWeightedJacobiMomentum_def, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (div_pos hμ hμv).le]
  have hμ0 := hμ.ne'; have hμv0 := hμv.ne'; field_simp [hμ0, hμv0]
end SmithReducedMass

/-! ### 8. Concrete Four-Leaf Separation Witness: Caterpillar vs Balanced Binary Tree -/

section FourBodyWitness
open BinaryTreeShape
/-- Four-leaf left-comb (caterpillar) binary tree `(((0, 1), 2), 3)` on `Fin 4`. -/
abbrev caterpillarFourTree : BinaryTreeShape (Fin 4) :=
  branch (branch (branch (leaf 0) (leaf 1)) (leaf 2)) (leaf 3)

/-- Four-leaf balanced (double-binary) tree `((0, 1), (2, 3))` on `Fin 4`. -/
abbrev balancedFourTree : BinaryTreeShape (Fin 4) :=
  branch (branch (leaf 0) (leaf 1)) (branch (leaf 2) (leaf 3))

/-- Under equal unit masses, the product of reduced masses on `caterpillarFourTree` is `1 / 4`. -/
theorem prod_jacobiReducedMass_caterpillarFourTree :
    ∏ v, jacobiReducedMass caterpillarFourTree (fun _ ↦ 1) v = 1 / 4 := by
  rw [prod_jacobiReducedMass _ (fun _ ↦ one_pos)]; simp [clusterMass_def]

/-- Under equal unit masses, the product of reduced masses on `balancedFourTree` is `1 / 4`. -/
theorem prod_jacobiReducedMass_balancedFourTree :
    ∏ v, jacobiReducedMass balancedFourTree (fun _ ↦ 1) v = 1 / 4 := by
  rw [prod_jacobiReducedMass _ (fun _ ↦ one_pos)]; simp [clusterMass_def]

/-- Multiset of node reduced masses of `caterpillarFourTree` under unit masses. -/
theorem multiset_jacobiReducedMass_caterpillarFourTree :
    Finset.univ.val.map (jacobiReducedMass caterpillarFourTree (fun _ ↦ 1)) =
      ({1 / 2, 2 / 3, 3 / 4} : Multiset ℝ) := by
  rw [map_univ_val_internalNode_branch, map_univ_val_internalNode_branch,
    map_univ_val_internalNode_branch]
  simp only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero, add_zero,
    Function.comp_apply, jacobiReducedMass_root, jacobiReducedMass_left,
    clusterMass_def, Finset.univ_unique, Finset.sum_singleton]; norm_num
  rw [← Multiset.cons_zero, Multiset.cons_swap (3 / 4 : ℝ) (2 / 3 : ℝ),
    Multiset.cons_swap (3 / 4 : ℝ) (1 / 2 : ℝ) 0, Multiset.cons_swap (2 / 3 : ℝ) (1 / 2 : ℝ)]; rfl

/-- Multiset of node reduced masses of `balancedFourTree` under unit masses. -/
theorem multiset_jacobiReducedMass_balancedFourTree :
    Finset.univ.val.map (jacobiReducedMass balancedFourTree (fun _ ↦ 1)) =
      ({1 / 2, 1 / 2, 1} : Multiset ℝ) := by
  rw [map_univ_val_internalNode_branch, map_univ_val_internalNode_branch,
    map_univ_val_internalNode_branch]
  simp only [Finset.univ_eq_empty, Finset.empty_val, Multiset.map_zero, add_zero,
    Function.comp_apply, jacobiReducedMass_root, jacobiReducedMass_left, jacobiReducedMass_right,
    clusterMass_def, Finset.univ_unique, Finset.sum_singleton]; norm_num
  rw [← Multiset.cons_zero, Multiset.cons_swap (1 : ℝ) (1 / 2 : ℝ),
    Multiset.cons_swap (1 : ℝ) (1 / 2 : ℝ) 0]; rfl

/-- Finset of node reduced masses of `caterpillarFourTree` under unit masses. -/
theorem image_jacobiReducedMass_caterpillarFourTree :
    Finset.univ.image (jacobiReducedMass caterpillarFourTree (fun _ ↦ 1)) =
      {1 / 2, 2 / 3, 3 / 4} := by
  change (Finset.univ.val.map _).toFinset = _
  rw [multiset_jacobiReducedMass_caterpillarFourTree]; ext x; simp

/-- Finset of node reduced masses of `balancedFourTree` under unit masses. -/
theorem image_jacobiReducedMass_balancedFourTree :
    Finset.univ.image (jacobiReducedMass balancedFourTree (fun _ ↦ 1)) = {1 / 2, 1} := by
  change (Finset.univ.val.map _).toFinset = _
  rw [multiset_jacobiReducedMass_balancedFourTree]; ext x; simp

/-- Caterpillar and balanced four-leaf trees have distinct multisets of node reduced masses. -/
theorem multiset_jacobiReducedMass_caterpillar_ne_balanced :
    Finset.univ.val.map (jacobiReducedMass caterpillarFourTree (fun _ ↦ 1)) ≠
      Finset.univ.val.map (jacobiReducedMass balancedFourTree (fun _ ↦ 1)) := by
  rw [multiset_jacobiReducedMass_caterpillarFourTree, multiset_jacobiReducedMass_balancedFourTree]
  intro h; have hm : (2 / 3 : ℝ) ∈ ({1 / 2, 1 / 2, 1} : Multiset ℝ) := by rw [← h]; simp
  norm_num at hm

/-- Caterpillar and balanced four-leaf trees have distinct sets of node reduced masses. -/
theorem image_jacobiReducedMass_caterpillar_ne_balanced :
    Finset.univ.image (jacobiReducedMass caterpillarFourTree (fun _ ↦ 1)) ≠
      Finset.univ.image (jacobiReducedMass balancedFourTree (fun _ ↦ 1)) := by
  rw [image_jacobiReducedMass_caterpillarFourTree, image_jacobiReducedMass_balancedFourTree]
  intro h; have hm : (2 / 3 : ℝ) ∈ ({1 / 2, 1} : Finset ℝ) := by rw [← h]; simp
  norm_num at hm
end FourBodyWitness
end Dynamics
end
