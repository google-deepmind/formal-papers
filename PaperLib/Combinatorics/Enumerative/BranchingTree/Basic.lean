module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Tree.Basic

import Mathlib.Tactic.FinCases

/-!
# Uniform-Arity Branching Trees, Internal Paths, LCA Trichotomy, and Branch Pruning

This module develops rooted trees `PaperLib.ArityTree ι` with uniform branching indexed by an
arbitrary type `ι : Type*`, together with internal-vertex and leaf enumerations, equivalence
transport and bridges to `BinaryTree Unit`, subtree extraction, internal-node prefix paths with
the lowest common ancestor (LCA) trichotomy, and branch-subset pruning onto subtypes `F : Set ι`.

## Main definitions

* `PaperLib.ArityTree`, `PaperLib.ArityTree.corolla`, `PaperLib.ArityTree.instDecidableEq`,
  `PaperLib.ArityTree.instInhabited`, `PaperLib.ArityTree.instNontrivial`: uniform `ι`-ary rooted
  trees, decidable equality over finite branching alphabets, and basic instances.
* `PaperLib.ArityTree.numInternal`, `PaperLib.ArityTree.numLeaves`: internal-vertex and leaf
  counts for finite branching alphabets.
* `PaperLib.ArityTree.map`, `PaperLib.ArityTree.mapEquiv`, `PaperLib.ArityTree.equivBinaryTree`,
  `PaperLib.ArityTree.boolEquivBinaryTree`: contravariant reindexing, equivalence transport, and
  identifications between `PaperLib.ArityTree (Fin 2)`, `PaperLib.ArityTree Bool`, and
  `BinaryTree Unit`.
* `PaperLib.ArityTree.subtreeAt?`, `PaperLib.ArityTree.isInternalPathBool`,
  `PaperLib.ArityTree.IsInternalPath`, `PaperLib.ArityTree.internalPaths`: subtree addressing and
  decidable internal-node paths.
* `PaperLib.ArityTree.AllBranchesIn`, `PaperLib.ArityTree.pruneTo`, `PaperLib.ArityTree.pruneOf`,
  `PaperLib.ArityTree.pruneEquiv`, `PaperLib.ArityTree.pruneSizedEquiv`: branch-subset restriction
  and internal-vertex-preserving pruning equivalences.

## Main results

* `PaperLib.ArityTree.numInternal_child_lt`, `PaperLib.ArityTree.numLeaves_add_numInternal`,
  `PaperLib.ArityTree.numLeaves_pos`: child-size strict descent and the handshake identity
  `L + I = |ι| * I + 1`.
* `PaperLib.ArityTree.numInternal_mapEquiv`, `PaperLib.ArityTree.numLeaves_mapEquiv`,
  `PaperLib.ArityTree.numNodes_equivBinaryTree`, `PaperLib.ArityTree.numNodes_boolEquivBinaryTree`:
  count preservation under arity transport and binary-tree isomorphisms.
* `PaperLib.ArityTree.lca_branch_unique`, `PaperLib.ArityTree.lca_trichotomy`,
  `PaperLib.ArityTree.card_internalPaths`: LCA trichotomy with branch uniqueness and finite
  path-set cardinality.
* `PaperLib.ArityTree.allBranchesIn_iff_forall_isInternalPath`,
  `PaperLib.ArityTree.allBranchesIn_iff_no_prefix_outside`,
  `PaperLib.ArityTree.numInternal_pruneEquiv`: path characterizations of branch restriction and
  internal-vertex preservation under pruning.

## References

* G. N. Raney, *Functional composition patterns and power series reversion*,
  Trans. Amer. Math. Soc. **94** (1960), 441–451,
  DOI: `10.1090/s0002-9947-1960-0114765-9`.
* R. P. Stanley, *Enumerative Combinatorics, Volume 1*, 2nd ed.,
  Cambridge University Press, 2012, ISBN: `978-1-107-60262-5`.
* R. P. Stanley, *Catalan Numbers*, Cambridge University Press, 2015,
  DOI: `10.1017/cbo9781139871495`.
* Thomas Muller, *Max-tree for d-permutations and pattern avoidance*, arXiv:2605.18274 (2026)
  (source licensed under CC0 1.0).
-/

public section

namespace PaperLib

/-- A rooted tree with uniform branching indexed by `ι`.
Every vertex is either a `.leaf` or an internal `.node` equipped with a child family
`ι → ArityTree ι`. -/
inductive ArityTree (ι : Type*) : Type _ where
  | leaf : ArityTree ι
  | node (children : ι → ArityTree ι) : ArityTree ι

namespace ArityTree

section Basic

variable {ι : Type*}

/-- Default inhabitant of `ArityTree ι`, given by `.leaf`. -/
instance instInhabited : Inhabited (ArityTree ι) :=
  ⟨.leaf⟩

/-- `ArityTree ι` is nontrivial for every branching type `ι`, witnessed by `.leaf` and a single
internal node whose children are all leaves. -/
@[expose] instance instNontrivial : Nontrivial (ArityTree ι) :=
  ⟨⟨.leaf, .node (fun _ ↦ .leaf), fun h ↦ by cases h⟩⟩

/-- Structural decision procedure for equality on `ArityTree ι` when `ι` is finite. -/
@[expose] def decEq [Fintype ι] : (t₁ t₂ : ArityTree ι) → Decidable (t₁ = t₂)
  | .leaf, .leaf => isTrue rfl
  | .leaf, .node _ => isFalse (by intro h; cases h)
  | .node _, .leaf => isFalse (by intro h; cases h)
  | .node c₁, .node c₂ =>
    have : ∀ i, Decidable (c₁ i = c₂ i) := fun i ↦ decEq (c₁ i) (c₂ i)
    decidable_of_iff (∀ i, c₁ i = c₂ i)
      ⟨fun h ↦ congrArg ArityTree.node (funext h),
       fun h i ↦ congrFun (ArityTree.node.inj h) i⟩

/-- Computable decidable equality on `ArityTree ι` whenever `ι` is finite. -/
instance instDecidableEq [Fintype ι] : DecidableEq (ArityTree ι) :=
  decEq

/-- The single-vertex corolla whose children are all leaves. -/
@[expose] def corolla : ArityTree ι :=
  .node (fun _ ↦ .leaf)

theorem corolla_def : (corolla : ArityTree ι) = .node (fun _ ↦ .leaf) := rfl

@[simp] theorem corolla_ne_leaf : (corolla : ArityTree ι) ≠ .leaf := by intro h; cases h

@[simp] theorem leaf_ne_node (c : ι → ArityTree ι) : (.leaf : ArityTree ι) ≠ .node c := by
  intro h; cases h

@[simp] theorem node_ne_leaf (c : ι → ArityTree ι) : .node c ≠ (.leaf : ArityTree ι) := by
  intro h; cases h

@[simp] theorem node_injective : Function.Injective (node : (ι → ArityTree ι) → ArityTree ι) :=
  fun _ _ h ↦ node.inj h

end Basic

section Counts

variable {ι : Type*} [Fintype ι]

/-- Number of internal vertices (`.node` constructors) in an `ArityTree ι`. -/
@[expose] def numInternal : ArityTree ι → ℕ
  | .leaf => 0
  | .node c => (∑ i : ι, (c i).numInternal) + 1

/-- Number of leaves (`.leaf` constructors) in an `ArityTree ι`. -/
@[expose] def numLeaves : ArityTree ι → ℕ
  | .leaf => 1
  | .node c => ∑ i : ι, (c i).numLeaves

@[simp, grind =] theorem numInternal_leaf : (.leaf : ArityTree ι).numInternal = 0 := rfl

@[simp, grind =] theorem numInternal_node (c : ι → ArityTree ι) :
    (node c).numInternal = (∑ i : ι, (c i).numInternal) + 1 := rfl

@[simp, grind =] theorem numLeaves_leaf : (.leaf : ArityTree ι).numLeaves = 1 := rfl

@[simp, grind =] theorem numLeaves_node (c : ι → ArityTree ι) :
    (node c).numLeaves = ∑ i : ι, (c i).numLeaves := rfl

@[simp, grind =] theorem numInternal_corolla : (corolla : ArityTree ι).numInternal = 1 := by
  simp [corolla]

@[simp, grind =] theorem numLeaves_corolla :
    (corolla : ArityTree ι).numLeaves = Fintype.card ι := by simp [corolla]

@[simp, grind =]
theorem numInternal_eq_zero_iff {t : ArityTree ι} : t.numInternal = 0 ↔ t = .leaf := by
  cases t <;> simp

@[simp, grind =]
theorem numInternal_pos_iff {t : ArityTree ι} : 0 < t.numInternal ↔ t ≠ .leaf := by
  rw [Nat.pos_iff_ne_zero, ne_eq, numInternal_eq_zero_iff]

/-- Every child subtree has strictly fewer internal vertices than its parent internal node. -/
theorem numInternal_child_lt (c : ι → ArityTree ι) (i : ι) :
    (c i).numInternal < (node c).numInternal := by
  classical
  have hsum := Finset.add_sum_erase (Finset.univ : Finset ι) (fun j ↦ (c j).numInternal)
    (Finset.mem_univ i)
  rw [numInternal_node]
  omega

/-- Handshake identity relating leaf count, internal-vertex count, and branching arity. -/
theorem numLeaves_add_numInternal (t : ArityTree ι) :
    t.numLeaves + t.numInternal = Fintype.card ι * t.numInternal + 1 := by
  induction t with
  | leaf => simp
  | node c ih =>
    simp only [numLeaves_node, numInternal_node]
    have hsum : ∑ i : ι, ((c i).numLeaves + (c i).numInternal) =
        ∑ i : ι, (Fintype.card ι * (c i).numInternal + 1) :=
      Finset.sum_congr rfl fun i _ ↦ ih i
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Nat.nsmul_eq_mul, mul_one, ← Finset.mul_sum] at hsum
    rw [← Nat.add_assoc, hsum, Nat.mul_add, Nat.mul_one]

/-- Every `ArityTree ι` has at least one leaf whenever the branching type `ι` is nonempty. -/
theorem numLeaves_pos [Nonempty ι] (t : ArityTree ι) : 0 < t.numLeaves := by
  have h := t.numLeaves_add_numInternal
  have hle : t.numInternal ≤ Fintype.card ι * t.numInternal :=
    Nat.le_mul_of_pos_left t.numInternal Fintype.card_pos
  omega

end Counts

section Transport

/-- Contravariant functorial map on `ArityTree` along a reindexing map `f : ι₂ → ι₁`. -/
@[expose] def map {ι₁ ι₂ : Type*} (f : ι₂ → ι₁) : ArityTree ι₁ → ArityTree ι₂
  | .leaf => .leaf
  | .node c => .node (fun j ↦ map f (c (f j)))

@[simp] theorem map_leaf {ι₁ ι₂ : Type*} (f : ι₂ → ι₁) : map f .leaf = .leaf := rfl

@[simp] theorem map_node {ι₁ ι₂ : Type*} (f : ι₂ → ι₁) (c : ι₁ → ArityTree ι₁) :
    map f (.node c) = .node (fun j ↦ map f (c (f j))) := rfl

@[simp] theorem map_id {ι : Type*} (t : ArityTree ι) : map id t = t := by
  induction t with
  | leaf => rfl
  | node c ih => simp [map_node, ih]

/-- Functorial contravariant composition law for `ArityTree.map`. -/
theorem map_comp {ι₁ ι₂ ι₃ : Type*} (f : ι₂ → ι₁) (g : ι₃ → ι₂) (t : ArityTree ι₁) :
    map (f ∘ g) t = map g (map f t) := by
  induction t with
  | leaf => rfl
  | node c ih => simp [map_node, ih]

/-- Transport equivalence on `ArityTree` induced by an equivalence `e : ι₁ ≃ ι₂` of branching
alphabets. -/
@[expose] def mapEquiv {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) : ArityTree ι₁ ≃ ArityTree ι₂ where
  toFun := map e.symm
  invFun := map e
  left_inv t := by
    induction t with
    | leaf => rfl
    | node c ih =>
      simp only [map_node]
      exact congrArg node (funext fun i ↦ by simpa using ih i)
  right_inv t := by
    induction t with
    | leaf => rfl
    | node c ih =>
      simp only [map_node]
      exact congrArg node (funext fun j ↦ by simpa using ih j)

@[simp] theorem mapEquiv_leaf {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) : mapEquiv e .leaf = .leaf := rfl

@[simp] theorem mapEquiv_node {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) (c : ι₁ → ArityTree ι₁) :
    mapEquiv e (.node c) = .node (fun j ↦ mapEquiv e (c (e.symm j))) := rfl

@[simp] theorem mapEquiv_symm {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    (mapEquiv e).symm = mapEquiv e.symm := rfl

@[simp] theorem mapEquiv_refl {ι : Type*} :
    mapEquiv (Equiv.refl ι) = Equiv.refl (ArityTree ι) := by ext t; exact map_id t

@[simp] theorem mapEquiv_trans {ι₁ ι₂ ι₃ : Type*} (e₁ : ι₁ ≃ ι₂) (e₂ : ι₂ ≃ ι₃) :
    (mapEquiv e₁).trans (mapEquiv e₂) = mapEquiv (e₁.trans e₂) := by
  ext t; exact (map_comp e₁.symm e₂.symm t).symm

@[simp] theorem mapEquiv_mapEquiv {ι₁ ι₂ ι₃ : Type*} (e₁ : ι₁ ≃ ι₂) (e₂ : ι₂ ≃ ι₃)
    (t : ArityTree ι₁) : mapEquiv e₂ (mapEquiv e₁ t) = mapEquiv (e₁.trans e₂) t :=
  (map_comp e₁.symm e₂.symm t).symm

@[simp] theorem mapEquiv_corolla {ι₁ ι₂ : Type*} (e : ι₁ ≃ ι₂) :
    mapEquiv e (corolla : ArityTree ι₁) = (corolla : ArityTree ι₂) := rfl

@[simp, grind =]
theorem numInternal_mapEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (t : ArityTree ι₁) : (mapEquiv e t).numInternal = t.numInternal := by
  induction t with
  | leaf => rfl
  | node c ih =>
    simp only [mapEquiv_node, numInternal_node]
    rw [Fintype.sum_equiv e.symm _ (fun i ↦ (c i).numInternal) (fun j ↦ ih (e.symm j))]

@[simp, grind =]
theorem numLeaves_mapEquiv {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (e : ι₁ ≃ ι₂) (t : ArityTree ι₁) : (mapEquiv e t).numLeaves = t.numLeaves := by
  induction t with
  | leaf => rfl
  | node c ih =>
    simp only [mapEquiv_node, numLeaves_node]
    rw [Fintype.sum_equiv e.symm _ (fun i ↦ (c i).numLeaves) (fun j ↦ ih (e.symm j))]

/-- Forward conversion from `ArityTree (Fin 2)` to Mathlib's `BinaryTree Unit`. -/
@[expose] def toBinaryTree : ArityTree (Fin 2) → BinaryTree Unit
  | .leaf => .nil
  | .node c => .node () (toBinaryTree (c 0)) (toBinaryTree (c 1))

/-- Backward conversion from Mathlib's `BinaryTree Unit` to `ArityTree (Fin 2)`. -/
@[expose] def ofBinaryTree : BinaryTree Unit → ArityTree (Fin 2)
  | .nil => .leaf
  | .node _ l r => .node (fun i ↦ if i = 0 then ofBinaryTree l else ofBinaryTree r)

/-- Equivalence between `ArityTree (Fin 2)` and Mathlib's unlabelled `BinaryTree Unit`. -/
@[expose] def equivBinaryTree : ArityTree (Fin 2) ≃ BinaryTree Unit where
  toFun := toBinaryTree
  invFun := ofBinaryTree
  left_inv t := by
    induction t with
    | leaf => rfl
    | node c ih =>
      simp only [toBinaryTree, ofBinaryTree]
      apply congrArg node
      ext i
      fin_cases i
      · exact ih 0
      · exact ih 1
  right_inv b := by
    induction b with
    | nil => rfl
    | node u l r ihl ihr =>
      cases u
      simp [ofBinaryTree, toBinaryTree, ihl, ihr]

@[simp] theorem equivBinaryTree_leaf : equivBinaryTree .leaf = .nil := rfl

@[simp] theorem equivBinaryTree_node (c : Fin 2 → ArityTree (Fin 2)) :
    equivBinaryTree (.node c) = .node () (equivBinaryTree (c 0)) (equivBinaryTree (c 1)) := rfl

@[simp] theorem equivBinaryTree_symm_nil : equivBinaryTree.symm .nil = .leaf := rfl

@[simp] theorem equivBinaryTree_symm_node (l r : BinaryTree Unit) :
    equivBinaryTree.symm (.node () l r) =
      .node (fun i ↦ if i = 0 then equivBinaryTree.symm l else equivBinaryTree.symm r) := rfl

@[simp, grind =]
theorem numNodes_equivBinaryTree (t : ArityTree (Fin 2)) :
    (equivBinaryTree t).numNodes = t.numInternal := by
  induction t with
  | leaf => rfl
  | node c ih =>
    simp [equivBinaryTree_node, BinaryTree.numNodes, numInternal_node, Fin.sum_univ_two, ih 0, ih 1]

@[simp, grind =]
theorem numLeaves_equivBinaryTree (t : ArityTree (Fin 2)) :
    (equivBinaryTree t).numLeaves = t.numLeaves := by
  induction t with
  | leaf => rfl
  | node c ih =>
    simp [equivBinaryTree_node, BinaryTree.numLeaves, numLeaves_node, Fin.sum_univ_two, ih 0, ih 1]

/-- Forward conversion from `ArityTree Bool` to Mathlib's `BinaryTree Unit`. -/
@[expose] def boolToBinaryTree : ArityTree Bool → BinaryTree Unit
  | .leaf => .nil
  | .node c => .node () (boolToBinaryTree (c false)) (boolToBinaryTree (c true))

/-- Backward conversion from Mathlib's `BinaryTree Unit` to `ArityTree Bool`. -/
@[expose] def ofBinaryTreeBool : BinaryTree Unit → ArityTree Bool
  | .nil => .leaf
  | .node _ l r => .node (fun b ↦ cond b (ofBinaryTreeBool r) (ofBinaryTreeBool l))

/-- Equivalence between `ArityTree Bool` and Mathlib's unlabelled `BinaryTree Unit`, sending
`false` to the left child and `true` to the right child. -/
@[expose] def boolEquivBinaryTree : ArityTree Bool ≃ BinaryTree Unit where
  toFun := boolToBinaryTree
  invFun := ofBinaryTreeBool
  left_inv t := by
    induction t with
    | leaf => rfl
    | node c ih =>
      simp only [boolToBinaryTree, ofBinaryTreeBool]
      apply congrArg node
      ext b
      cases b
      · exact ih false
      · exact ih true
  right_inv b := by
    induction b with
    | nil => rfl
    | node u l r ihl ihr =>
      cases u
      simp [ofBinaryTreeBool, boolToBinaryTree, ihl, ihr]

@[simp] theorem boolEquivBinaryTree_leaf : boolEquivBinaryTree .leaf = .nil := rfl

@[simp] theorem boolEquivBinaryTree_node (c : Bool → ArityTree Bool) :
    boolEquivBinaryTree (.node c) =
      .node () (boolEquivBinaryTree (c false)) (boolEquivBinaryTree (c true)) := rfl

@[simp] theorem boolEquivBinaryTree_symm_nil : boolEquivBinaryTree.symm .nil = .leaf := rfl

@[simp] theorem boolEquivBinaryTree_symm_node (l r : BinaryTree Unit) :
    boolEquivBinaryTree.symm (.node () l r) =
      .node (fun b ↦ cond b (boolEquivBinaryTree.symm r) (boolEquivBinaryTree.symm l)) := rfl

@[simp, grind =]
theorem numNodes_boolEquivBinaryTree (t : ArityTree Bool) :
    (boolEquivBinaryTree t).numNodes = t.numInternal := by
  induction t with
  | leaf => rfl
  | node c ih =>
    simp [boolEquivBinaryTree_node, BinaryTree.numNodes, numInternal_node, ih false, ih true,
      Nat.add_comm]

@[simp, grind =]
theorem numLeaves_boolEquivBinaryTree (t : ArityTree Bool) :
    (boolEquivBinaryTree t).numLeaves = t.numLeaves := by
  induction t with
  | leaf => rfl
  | node c ih =>
    simp [boolEquivBinaryTree_node, BinaryTree.numLeaves, numLeaves_node, ih false, ih true,
      Nat.add_comm]

end Transport

section Paths

variable {ι : Type*}

/-- Subtree rooted at path `w : List ι`, or `none` if `w` passes past a leaf. -/
@[expose] def subtreeAt? (t : ArityTree ι) : List ι → Option (ArityTree ι)
  | [] => some t
  | i :: w =>
    match t with
    | .leaf => none
    | .node c => (c i).subtreeAt? w

@[simp, grind =] theorem subtreeAt?_nil (t : ArityTree ι) : t.subtreeAt? [] = some t := by
  cases t <;> rfl

@[simp, grind =] theorem subtreeAt?_leaf_cons (i : ι) (w : List ι) :
    (.leaf : ArityTree ι).subtreeAt? (i :: w) = none := rfl

@[simp, grind =] theorem subtreeAt?_node_cons (c : ι → ArityTree ι) (i : ι) (w : List ι) :
    (node c).subtreeAt? (i :: w) = (c i).subtreeAt? w := rfl

/-- Iterated subtree addressing along concatenated paths. -/
theorem subtreeAt?_append (t : ArityTree ι) (w₁ w₂ : List ι) :
    t.subtreeAt? (w₁ ++ w₂) = (t.subtreeAt? w₁).bind (·.subtreeAt? w₂) := by
  induction w₁ generalizing t with
  | nil => simp
  | cons i w₁ ih =>
    cases t with
    | leaf => simp
    | node c => simpa using ih (c i)

/-- Boolean decision procedure testing whether `w : List ι` addresses an internal node of `t`. -/
@[expose] def isInternalPathBool : ArityTree ι → List ι → Bool
  | .leaf, _ => false
  | .node _, [] => true
  | .node c, i :: w => (c i).isInternalPathBool w

@[simp, grind =] theorem isInternalPathBool_leaf (w : List ι) :
    (.leaf : ArityTree ι).isInternalPathBool w = false := rfl

@[simp, grind =] theorem isInternalPathBool_node_nil (c : ι → ArityTree ι) :
    (node c).isInternalPathBool [] = true := rfl

@[simp, grind =] theorem isInternalPathBool_node_cons (c : ι → ArityTree ι) (i : ι)
    (w : List ι) : (node c).isInternalPathBool (i :: w) = (c i).isInternalPathBool w := rfl

/-- Proposition that `w : List ι` addresses an internal node (`.node`) of `t`. -/
@[expose] def IsInternalPath (t : ArityTree ι) (w : List ι) : Prop :=
  t.isInternalPathBool w = true

/-- Decidability of `IsInternalPath` inherited from `isInternalPathBool`. -/
instance instDecidablePredIsInternalPath (t : ArityTree ι) : DecidablePred t.IsInternalPath :=
  fun w ↦ inferInstanceAs (Decidable (t.isInternalPathBool w = true))

theorem isInternalPath_def (t : ArityTree ι) (w : List ι) :
    t.IsInternalPath w = (t.isInternalPathBool w = true) := rfl

@[simp] theorem isInternalPath_leaf (w : List ι) : ¬ (.leaf : ArityTree ι).IsInternalPath w := by
  simp [IsInternalPath]

@[simp] theorem isInternalPath_node_nil (c : ι → ArityTree ι) : (node c).IsInternalPath [] := by
  simp [IsInternalPath]

@[simp, grind =] theorem isInternalPath_node_cons (c : ι → ArityTree ι) (i : ι) (w : List ι) :
    (node c).IsInternalPath (i :: w) ↔ (c i).IsInternalPath w := Iff.rfl

theorem isInternalPath_nil_iff {t : ArityTree ι} : t.IsInternalPath [] ↔ t ≠ .leaf := by
  cases t <;> simp

@[simp]
theorem isInternalPath_corolla_iff {w : List ι} :
    (corolla : ArityTree ι).IsInternalPath w ↔ w = [] := by
  cases w with
  | nil => simp [corolla]
  | cons i w' => simp [corolla]

/-- A path `w` is an internal-node path of `t` if and only if `t.subtreeAt? w` is an internal
node. -/
theorem isInternalPath_iff_exists_node {t : ArityTree ι} {w : List ι} :
    t.IsInternalPath w ↔ ∃ c, t.subtreeAt? w = some (.node c) := by
  induction w generalizing t with
  | nil => cases t <;> simp
  | cons i w ih =>
    cases t with
    | leaf => simp
    | node c => simpa using ih (t := c i)

/-- Prefix-closure of internal-node paths: every prefix of an internal path is an internal path. -/
theorem IsInternalPath.of_prefix {t : ArityTree ι} {w₁ w₂ : List ι}
    (hp : w₁ <+: w₂) (hw₂ : t.IsInternalPath w₂) : t.IsInternalPath w₁ := by
  induction w₁ generalizing t w₂ with
  | nil =>
    cases t with
    | leaf => simp at hw₂
    | node c => simp
  | cons i w₁ ih =>
    rcases hp with ⟨r, rfl⟩
    cases t with
    | leaf => simp at hw₂
    | node c => exact ih (List.prefix_append w₁ r) hw₂

/-- Every left-append factor of an internal path is an internal path. -/
theorem IsInternalPath.of_append_left {t : ArityTree ι} {u v : List ι}
    (h : t.IsInternalPath (u ++ v)) : t.IsInternalPath u :=
  h.of_prefix (List.prefix_append u v)

/-- Every internal-node path has length strictly smaller than `t.numInternal`. -/
theorem length_lt_numInternal [Fintype ι] {t : ArityTree ι} {w : List ι}
    (hw : t.IsInternalPath w) : w.length < t.numInternal := by
  induction t generalizing w with
  | leaf => simp at hw
  | node c ih =>
    cases w with
    | nil => simp
    | cons i w' =>
      have hsub : w'.length < (c i).numInternal := ih i hw
      have hlt : (c i).numInternal < (node c).numInternal := numInternal_child_lt c i
      simp only [List.length_cons]
      omega

/-- A proper extension `w ++ f :: u` is never a prefix of `w`. -/
theorem not_prefix_of_cons_prefix (w : List ι) (f : ι) (u : List ι) : ¬ (w ++ f :: u <+: w) := by
  intro hp
  have hlen := hp.length_le
  simp only [List.length_append, List.length_cons] at hlen
  omega

/-- No list equals a proper extension of itself. -/
theorem ne_append_cons (w : List ι) (f : ι) (u : List ι) : w ≠ w ++ f :: u := by
  intro h
  have hlen := congrArg List.length h
  simp only [List.length_append, List.length_cons] at hlen
  omega

/-- Disjointness between strict extension and branching at a distinct first mismatch. -/
theorem lca_disjoint_prefix_of_branch {p : List ι} {f₁ f₂ : ι} {u₁ u₂ : List ι} (hf : f₁ ≠ f₂) :
    ¬ (∃ f u, p ++ f₂ :: u₂ = (p ++ f₁ :: u₁) ++ f :: u) := by
  rintro ⟨f, u, heq⟩
  rw [List.append_assoc] at heq
  have hcons := List.append_cancel_left heq
  exact hf (List.cons.inj hcons).1.symm

/-- Uniqueness of the lowest common ancestor `p` and immediate branch directions `f₁, f₂` for
two paths diverging at `p`. -/
theorem lca_branch_unique {p q : List ι} {f₁ f₂ g₁ g₂ : ι} {u₁ u₂ v₁ v₂ : List ι}
    (hf : f₁ ≠ g₁) (hg : f₂ ≠ g₂)
    (h₁ : p ++ f₁ :: u₁ = q ++ f₂ :: u₂)
    (h₂ : p ++ g₁ :: v₁ = q ++ g₂ :: v₂) :
    p = q ∧ f₁ = f₂ ∧ g₁ = g₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h₁ h₂
      exact ⟨rfl, h₁.1, h₂.1, h₁.2, h₂.2⟩
    | cons a q' =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h₁ h₂
      exact False.elim (hf (h₁.1.trans h₂.1.symm))
  | cons a p ih =>
    cases q with
    | nil =>
      simp only [List.cons_append, List.nil_append, List.cons.injEq] at h₁ h₂
      exact False.elim (hg (h₁.1.symm.trans h₂.1))
    | cons b q' =>
      simp only [List.cons_append, List.cons.injEq] at h₁ h₂
      rcases h₁ with ⟨rfl, h₁'⟩
      rcases h₂ with ⟨_, h₂'⟩
      rcases ih h₁' h₂' with ⟨rfl, hf₁, hg₁, hu, hv⟩
      exact ⟨rfl, hf₁, hg₁, hu, hv⟩

/-- Lowest common ancestor (LCA) trichotomy: any two distinct internal paths of `t` satisfy
exactly one of: `w₁` is a strict prefix of `w₂`, `w₂` is a strict prefix of `w₁`, or they
diverge at an internal node `p` along distinct children `f₁ ≠ f₂`. -/
theorem lca_trichotomy {t : ArityTree ι} {w₁ w₂ : List ι}
    (hw₁ : t.IsInternalPath w₁) (hw₂ : t.IsInternalPath w₂) (hne : w₁ ≠ w₂) :
    (∃ f u, w₂ = w₁ ++ f :: u) ∨
    (∃ f u, w₁ = w₂ ++ f :: u) ∨
    (∃ p f₁ f₂ u₁ u₂, f₁ ≠ f₂ ∧ t.IsInternalPath p ∧ w₁ = p ++ f₁ :: u₁ ∧ w₂ = p ++ f₂ :: u₂) := by
  classical
  induction t generalizing w₁ w₂ with
  | leaf => simp at hw₁
  | node c ih =>
    cases w₁ with
    | nil =>
      cases w₂ with
      | nil => exact False.elim (hne rfl)
      | cons f u => exact Or.inl ⟨f, u, rfl⟩
    | cons i₁ u₁ =>
      cases w₂ with
      | nil => exact Or.inr (Or.inl ⟨i₁, u₁, rfl⟩)
      | cons i₂ u₂ =>
        by_cases hi : i₁ = i₂
        · subst hi
          have hu : u₁ ≠ u₂ := fun h ↦ hne (congrArg (i₁ :: ·) h)
          rcases ih i₁ hw₁ hw₂ hu with ⟨f, v, h⟩ | ⟨f, v, h⟩ |
              ⟨p, f₁, f₂, v₁, v₂, hne_f, hp, h₁, h₂⟩
          · exact Or.inl ⟨f, v, by simp [h]⟩
          · exact Or.inr (Or.inl ⟨f, v, by simp [h]⟩)
          · exact Or.inr (Or.inr ⟨i₁ :: p, f₁, f₂, v₁, v₂, hne_f, hp,
              by simp [h₁], by simp [h₂]⟩)
        · exact Or.inr (Or.inr ⟨[], i₁, i₂, u₁, u₂, hi, isInternalPath_node_nil c, rfl, rfl⟩)

/-- Finite set of all internal-node paths of `t` when `ι` is finite with decidable equality. -/
@[expose] def internalPaths [Fintype ι] [DecidableEq ι] : ArityTree ι → Finset (List ι)
  | .leaf => ∅
  | .node c => insert [] (Finset.univ.biUnion fun i ↦ (c i).internalPaths.image (i :: ·))

@[simp, grind =]
theorem internalPaths_leaf [Fintype ι] [DecidableEq ι] :
    (.leaf : ArityTree ι).internalPaths = ∅ :=
  rfl

@[simp, grind =]
theorem internalPaths_node [Fintype ι] [DecidableEq ι] (c : ι → ArityTree ι) :
    (node c).internalPaths =
      insert [] (Finset.univ.biUnion fun i ↦ (c i).internalPaths.image (i :: ·)) :=
  rfl

@[simp, grind =]
theorem mem_internalPaths [Fintype ι] [DecidableEq ι] {t : ArityTree ι} {w : List ι} :
    w ∈ t.internalPaths ↔ t.IsInternalPath w := by
  induction t generalizing w with
  | leaf => simp
  | node c ih =>
    cases w with
    | nil => simp
    | cons i w' =>
      simp only [internalPaths_node, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ,
        true_and, Finset.mem_image, isInternalPath_node_cons]
      constructor
      · rintro (h | ⟨j, x, hx, hcons⟩)
        · cases h
        · rcases List.cons.inj hcons with ⟨rfl, rfl⟩
          exact (ih j).mp hx
      · intro hw'
        exact Or.inr ⟨i, w', (ih i).mpr hw', rfl⟩

@[simp, grind =]
theorem card_internalPaths [Fintype ι] [DecidableEq ι] (t : ArityTree ι) :
    t.internalPaths.card = t.numInternal := by
  induction t with
  | leaf => simp
  | node c ih =>
    rw [internalPaths_node, Finset.card_insert_of_notMem (by simp), Finset.card_biUnion]
    · simp only [Finset.card_image_of_injective _ (fun _ _ h ↦ (List.cons.inj h).2), ih,
        numInternal_node, Nat.add_comm]
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro w hwi hwj
      simp only [Finset.mem_image] at hwi hwj
      rcases hwi with ⟨u, _, rfl⟩
      rcases hwj with ⟨v, _, hv⟩
      exact hij (List.cons.inj hv).1.symm

end Paths

section Pruning

variable {ι : Type*}

/-- Predicate asserting that every internal node of `t` branches only along indices in `F : Set ι`,
i.e., all children outside `F` are leaves and all children inside `F` satisfy `AllBranchesIn F`. -/
@[expose] def AllBranchesIn (F : Set ι) : ArityTree ι → Prop
  | .leaf => True
  | .node c => ∀ i, (i ∈ F → AllBranchesIn F (c i)) ∧ (i ∉ F → c i = .leaf)

@[simp]
theorem allBranchesIn_leaf (F : Set ι) : (.leaf : ArityTree ι).AllBranchesIn F :=
  trivial

@[simp, grind =]
theorem allBranchesIn_node (F : Set ι) (c : ι → ArityTree ι) :
    (node c).AllBranchesIn F ↔ ∀ i, (i ∈ F → (c i).AllBranchesIn F) ∧ (i ∉ F → c i = .leaf) :=
  Iff.rfl

@[simp]
theorem allBranchesIn_corolla (F : Set ι) : (corolla : ArityTree ι).AllBranchesIn F := by
  simp [corolla]

/-- Characterization of `AllBranchesIn F` in terms of internal-node paths: every step along an
internal path uses an index in `F`. -/
theorem allBranchesIn_iff_forall_isInternalPath {F : Set ι} {t : ArityTree ι} :
    t.AllBranchesIn F ↔ ∀ w i, t.IsInternalPath (w ++ [i]) → i ∈ F := by
  induction t with
  | leaf => simp
  | node c ih =>
    rw [allBranchesIn_node]
    constructor
    · intro h w i hp
      cases w with
      | nil =>
        simp only [List.nil_append, isInternalPath_node_cons] at hp
        by_contra hi
        rw [(h i).2 hi] at hp
        simp at hp
      | cons j w' =>
        simp only [List.cons_append, isInternalPath_node_cons] at hp
        have hj : j ∈ F := by
          by_contra hnj
          rw [(h j).2 hnj] at hp
          simp at hp
        exact (ih j).mp ((h j).1 hj) w' i hp
    · intro h i
      constructor
      · intro _
        exact (ih i).mpr fun w j hp ↦ h (i :: w) j hp
      · intro hi
        cases hci : c i with
        | leaf => rfl
        | node c' =>
          have hp : (node c).IsInternalPath ([] ++ [i]) := by simp [hci]
          exact False.elim (hi (h [] i hp))

/-- Prefix formulation of `AllBranchesIn F`: no internal path extends another by an index outside
`F`. -/
theorem allBranchesIn_iff_no_prefix_outside {F : Set ι} {t : ArityTree ι} :
    t.AllBranchesIn F ↔
      ∀ w₁ w₂ i, t.IsInternalPath w₁ → t.IsInternalPath w₂ → w₁ ++ [i] <+: w₂ → i ∈ F := by
  rw [allBranchesIn_iff_forall_isInternalPath]
  constructor
  · intro h w₁ w₂ i _ hw₂ hp
    exact h w₁ i (hw₂.of_prefix hp)
  · intro h w i hw
    exact h w (w ++ [i]) i (hw.of_append_left) hw (List.prefix_refl _)

/-- Forward pruning map sending an `ArityTree ι` whose branches lie in `F` to `ArityTree F`. -/
@[expose] def pruneTo (F : Set ι) : (t : ArityTree ι) → t.AllBranchesIn F → ArityTree F
  | .leaf, _ => .leaf
  | .node c, h => .node (fun i : F ↦ pruneTo F (c i.val) ((h i.val).1 i.property))

/-- Inverse embedding from `ArityTree F` into `ArityTree ι`, padding indices outside `F` with
`.leaf`. -/
@[expose] noncomputable def pruneOf (F : Set ι) : ArityTree F → ArityTree ι
  | .leaf => .leaf
  | .node c => by
    classical
    exact .node (fun i ↦ if hi : i ∈ F then pruneOf F (c ⟨i, hi⟩) else .leaf)

/-- Every tree embedded from `ArityTree F` via `pruneOf` has all internal branches inside `F`. -/
theorem pruneOf_allBranchesIn (F : Set ι) (s : ArityTree F) :
    (pruneOf F s).AllBranchesIn F := by
  classical
  induction s with
  | leaf => simp [pruneOf]
  | node c ih =>
    rw [pruneOf, allBranchesIn_node]
    intro i
    constructor
    · intro hi
      simp [hi, ih ⟨i, hi⟩]
    · intro hi
      simp [hi]

/-- Equivalence between `ArityTree ι` trees whose internal branches lie in `F : Set ι` and
unconstrained trees `ArityTree F`. -/
@[expose] noncomputable def pruneEquiv (F : Set ι) :
    {t : ArityTree ι // t.AllBranchesIn F} ≃ ArityTree F where
  toFun t := pruneTo F t.val t.property
  invFun s := ⟨pruneOf F s, pruneOf_allBranchesIn F s⟩
  left_inv t := by
    classical
    rcases t with ⟨t, ht⟩
    apply Subtype.ext
    induction t with
    | leaf => rfl
    | node c ih =>
      simp only [pruneTo, pruneOf]
      apply congrArg node
      ext i
      by_cases hi : i ∈ F
      · simpa [hi] using ih i ((ht i).1 hi)
      · simpa [hi] using ((ht i).2 hi).symm
  right_inv s := by
    classical
    induction s with
    | leaf => rfl
    | node c ih =>
      simp only [pruneTo, pruneOf]
      apply congrArg node
      ext i
      simpa [i.property] using ih i

@[simp]
theorem pruneEquiv_leaf (F : Set ι) : pruneEquiv F ⟨.leaf, allBranchesIn_leaf F⟩ = .leaf :=
  rfl

@[simp]
theorem pruneEquiv_node (F : Set ι) (c : ι → ArityTree ι) (hc : (node c).AllBranchesIn F) :
    pruneEquiv F ⟨.node c, hc⟩ =
      .node (fun i : F ↦ pruneEquiv F ⟨c i.val, (hc i.val).1 i.property⟩) :=
  rfl

@[simp]
theorem pruneEquiv_symm_leaf (F : Set ι) :
    (pruneEquiv F).symm .leaf = ⟨.leaf, allBranchesIn_leaf F⟩ :=
  rfl

@[simp]
theorem coe_pruneEquiv_symm_leaf (F : Set ι) : ((pruneEquiv F).symm .leaf).val = .leaf :=
  rfl

@[simp]
theorem coe_pruneEquiv_symm_node (F : Set ι) [DecidablePred (· ∈ F)] (c : F → ArityTree F) :
    ((pruneEquiv F).symm (.node c)).val =
      .node (fun i ↦ if hi : i ∈ F then ((pruneEquiv F).symm (c ⟨i, hi⟩)).val else .leaf) := by
  classical
  change pruneOf F (.node c) = _
  rw [pruneOf]
  apply congrArg node
  ext i
  split_ifs <;> rfl

@[simp]
theorem subtreeAt?_coe_pruneEquiv_symm_node_of_mem {F : Set ι} (c : F → ArityTree F)
    {i : ι} (hi : i ∈ F) (w : List ι) :
    ((pruneEquiv F).symm (.node c)).val.subtreeAt? (i :: w) =
      ((pruneEquiv F).symm (c ⟨i, hi⟩)).val.subtreeAt? w := by
  classical
  rw [coe_pruneEquiv_symm_node, subtreeAt?_node_cons]
  simp [hi]

@[simp]
theorem subtreeAt?_coe_pruneEquiv_symm_node_of_not_mem {F : Set ι} (c : F → ArityTree F)
    {i : ι} (hi : i ∉ F) (w : List ι) :
    ((pruneEquiv F).symm (.node c)).val.subtreeAt? (i :: w) =
      (.leaf : ArityTree ι).subtreeAt? w := by
  classical
  rw [coe_pruneEquiv_symm_node, subtreeAt?_node_cons]
  simp [hi]

@[simp]
theorem isInternalPath_pruneEquiv {F : Set ι}
    (t : {t : ArityTree ι // t.AllBranchesIn F}) (w : List F) :
    (pruneEquiv F t).IsInternalPath w ↔ t.val.IsInternalPath (w.map Subtype.val) := by
  rcases t with ⟨t, ht⟩
  induction t generalizing w with
  | leaf => simp
  | node c ih =>
    cases w with
    | nil => simp
    | cons i w' => simpa using ih i.val w' ((ht i.val).1 i.property)

/-- Pruning preserves the number of internal vertices. -/
@[simp, grind =]
theorem numInternal_pruneEquiv [Fintype ι] (F : Set ι) [Fintype F]
    (t : {t : ArityTree ι // t.AllBranchesIn F}) :
    (pruneEquiv F t).numInternal = t.val.numInternal := by
  classical
  rcases t with ⟨t, ht⟩
  induction t with
  | leaf => rfl
  | node c ih =>
    simp only [pruneEquiv_node, numInternal_node]
    have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset ι)
      (· ∈ F) (fun i ↦ (c i).numInternal)
    have hzero : ∑ i ∈ Finset.univ.filter (· ∉ F), (c i).numInternal = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        rw [(ht i).2 (Finset.mem_filter.mp hi).2, numInternal_leaf]
    have hF : ∑ i : F, (pruneEquiv F ⟨c i.val, (ht i.val).1 i.property⟩).numInternal =
        ∑ i : F, (c i.val).numInternal :=
      Finset.sum_congr rfl fun i _ ↦ ih i.val ((ht i.val).1 i.property)
    have hbij : ∑ i : F, (c i.val).numInternal =
        ∑ i ∈ Finset.univ.filter (· ∈ F), (c i).numInternal :=
      Finset.sum_bij (fun (i : F) _ ↦ i.val)
        (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.property⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun b hb ↦ ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_univ _, rfl⟩)
        (fun _ _ ↦ rfl)
    omega

@[simp, grind =]
theorem numInternal_pruneEquiv_symm [Fintype ι] (F : Set ι) [Fintype F] (s : ArityTree F) :
    ((pruneEquiv F).symm s).val.numInternal = s.numInternal := by
  have h := numInternal_pruneEquiv F ((pruneEquiv F).symm s)
  simpa using h.symm

/-- Size-indexed pruning equivalence preserving `numInternal = n`. -/
@[expose] noncomputable def pruneSizedEquiv [Fintype ι] (F : Set ι) [Fintype F] (n : ℕ) :
    {t : ArityTree ι // t.AllBranchesIn F ∧ t.numInternal = n} ≃
      {s : ArityTree F // s.numInternal = n} where
  toFun t := ⟨pruneEquiv F ⟨t.val, t.property.1⟩, by simpa using t.property.2⟩
  invFun s := ⟨((pruneEquiv F).symm s.val).val, ((pruneEquiv F).symm s.val).property,
    by simpa using s.property⟩
  left_inv t := by
    apply Subtype.ext
    simp
  right_inv s := by
    apply Subtype.ext
    simp

@[simp]
theorem coe_pruneSizedEquiv [Fintype ι] (F : Set ι) [Fintype F] (n : ℕ)
    (t : {t : ArityTree ι // t.AllBranchesIn F ∧ t.numInternal = n}) :
    (pruneSizedEquiv F n t).val = pruneEquiv F ⟨t.val, t.property.1⟩ :=
  rfl

@[simp]
theorem coe_pruneSizedEquiv_symm [Fintype ι] (F : Set ι) [Fintype F] (n : ℕ)
    (s : {s : ArityTree F // s.numInternal = n}) :
    (pruneSizedEquiv F n |>.symm s).val = ((pruneEquiv F).symm s.val).val :=
  rfl

end Pruning

section Witnesses

/-- Concrete count witness for the ternary corolla: `1` internal node and `3` leaves. -/
theorem corolla_fin3_counts :
    (corolla : ArityTree (Fin 3)).numInternal = 1 ∧
      (corolla : ArityTree (Fin 3)).numLeaves = 3 := by
  simp

/-- Concrete witness on `Fin 3` exhibiting internal paths, cardinality `3`, handshake count
`7 + 3 = 3 * 3 + 1`, and LCA branching at the root between `[0]` and `[1]`. -/
private theorem witness_fin3_tree_lca_and_counts :
    let t : ArityTree (Fin 3) :=
      .node (fun i ↦ if i = 2 then .leaf else corolla)
    t.numInternal = 3 ∧
      t.numLeaves = 7 ∧
      t.internalPaths = {[], [0], [1]} ∧
      t.IsInternalPath [0] ∧
      t.IsInternalPath [1] := by
  intro t
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- Concrete branch-pruning witness from `Fin 3` to `F = {0, 1} ≃ Fin 2`, alongside a negative
witness showing that an internal node at child `2 ∉ F` violates `AllBranchesIn F`. -/
private theorem witness_fin3_prune_to_fin2 :
    let F : Set (Fin 3) := {0, 1}
    let e : F ≃ Fin 2 :=
      { toFun := fun ⟨i, hi⟩ ↦
          ⟨i.val, by
            simp only [F, Set.mem_insert_iff, Set.mem_singleton_iff] at hi
            rcases hi with rfl | rfl <;> omega⟩
        invFun := fun j ↦ ⟨⟨j.val, by omega⟩, by fin_cases j <;> simp [F]⟩
        left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (Fin.ext rfl)
        right_inv := fun ⟨j, _⟩ ↦ Fin.ext rfl }
    let tGood : ArityTree (Fin 3) := .node (fun i ↦ if i = 0 then corolla else .leaf)
    let tBad : ArityTree (Fin 3) := .node (fun i ↦ if i = 2 then corolla else .leaf)
    tGood.AllBranchesIn F ∧
      ¬ tBad.AllBranchesIn F ∧
      (∀ (ht : tGood.AllBranchesIn F),
        let tPruned : ArityTree (Fin 2) := mapEquiv e (pruneEquiv F ⟨tGood, ht⟩)
        tPruned = .node (fun j ↦ if j = 0 then corolla else .leaf) ∧
          tPruned.numInternal = 2 ∧
          tPruned.numLeaves = 3 ∧
          tGood.numLeaves = 5) := by
  intro F e tGood tBad
  refine ⟨?_, ?_, ?_⟩
  · rw [allBranchesIn_node]
    intro i
    fin_cases i <;> simp [F, corolla]
  · intro hbad
    have h2 := (allBranchesIn_node F _ |>.mp hbad 2).2 (by simp [F])
    have hne : (corolla : ArityTree (Fin 3)) = .leaf := by simp at h2
    exact corolla_ne_leaf hne
  · intro ht
    have hpruned : mapEquiv e (pruneEquiv F ⟨tGood, ht⟩) =
        .node (fun j ↦ if j = 0 then corolla else .leaf) := by
      simp only [tGood, pruneEquiv_node, mapEquiv_node]
      apply congrArg node
      ext j
      fin_cases j <;> simp [e, corolla]
    refine ⟨hpruned, ?_, ?_, ?_⟩
    · rw [hpruned]
      simp [Fin.sum_univ_two]
    · rw [hpruned]
      simp [Fin.sum_univ_two]
    · simp [tGood, Fin.sum_univ_three]

end Witnesses

end ArityTree

end PaperLib
