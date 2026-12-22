module

public import PaperLib.Combinatorics.SimpleGraph.TreeGluing
public import PaperLib.Combinatorics.SimpleGraph.SubtreeHull
public import Mathlib.Order.Partition.Finpartition

/-!
# Unrooted Phylogenetic X-Trees, Convex Characters, and Edge-Cut Partitions

This module develops foundational definitions and structural APIs for unrooted phylogenetic
`X`-trees, convex characters, and edge-cut partitions on canonical `SimpleGraph V` trees with a
leaf-labeling embedding `leaf : X ↪ V`:

1. **Unrooted phylogenetic `X`-trees (`SimpleGraph.IsPhylogeneticXTree`,
   `SimpleGraph.IsBinaryPhylogeneticXTree`, `SimpleGraph.XTreeIso`)**:
   trees whose terminal (unique-neighbor) vertices coincide with `Set.range leaf` and whose internal
   vertices all have degree at least `3` (respectively equal to `3` in the binary case), together
   with label-preserving graph isomorphisms `XTreeIso`, internal vertex/tree/edge sets
   (`SimpleGraph.internalVertices`, `SimpleGraph.internalTree`, `SimpleGraph.internalEdgeSet`),
   leaf reachability in every split branch (`IsPhylogeneticXTree.exists_leaf_mem_splitSide`), and
   binary vertex and internal-edge counting identities.
2. **Convex characters and edge-cut partitions (`SimpleGraph.IsConvexCharacter`,
   `SimpleGraph.edgeCutCharacter`, `SimpleGraph.DefinesByCharacters`)**:
   partitions `χ : Finpartition (Finset.univ : Finset X)` whose parts have vertex-disjoint
   subtree hulls, their characterization via connected vertex colorings
   (`isConvexCharacter_iff_exists_connected_extension`), edge-cut partitions induced by deleting
   an edge subset `B`, and character-definability up to `XTreeIso`.
3. **Concrete witnesses**:
   `clawGraph 3` as a binary phylogenetic `Fin 3`-tree and `clawGraph 4` as a non-binary
   phylogenetic `Fin 4`-tree.

## Main declarations

* `SimpleGraph.IsPhylogeneticXTree`, `SimpleGraph.isPhylogeneticXTree_def`,
  `SimpleGraph.IsPhylogeneticXTree.isTerminalVertex_leaf`,
  `SimpleGraph.IsPhylogeneticXTree.not_isTerminalVertex_of_three_le`,
  `SimpleGraph.IsPhylogeneticXTree.leaf_not_adj_leaf`
* `SimpleGraph.IsBinaryPhylogeneticXTree`, `SimpleGraph.isBinaryPhylogeneticXTree_def`,
  `SimpleGraph.XTreeIso`, `SimpleGraph.XTreeIso.refl`, `SimpleGraph.XTreeIso.symm`,
  `SimpleGraph.XTreeIso.trans`
* `SimpleGraph.internalVertices`, `SimpleGraph.internalTree`, `SimpleGraph.internalEdgeSet`,
  `SimpleGraph.internalEdgeSetEquivInternalTreeEdgeSet`,
  `SimpleGraph.IsPhylogeneticXTree.exists_leaf_mem_splitSide`,
  `SimpleGraph.IsPhylogeneticXTree.nonempty_internalVertices`,
  `SimpleGraph.IsPhylogeneticXTree.isTree_internalTree`,
  `SimpleGraph.IsBinaryPhylogeneticXTree.ncard_internalVertices_add_two`,
  `SimpleGraph.IsBinaryPhylogeneticXTree.ncard_internalEdgeSet_add_three`,
  `SimpleGraph.IsBinaryPhylogeneticXTree.ncard_edgeSet_internalTree_add_three`
* `SimpleGraph.IsConvexCharacter`, `SimpleGraph.isConvexCharacter_def`,
  `SimpleGraph.isConvexCharacter_iff_exists_connected_extension`,
  `SimpleGraph.edgeCutCharacter`, `SimpleGraph.isConvexCharacter_edgeCutCharacter`,
  `SimpleGraph.card_parts_edgeCutCharacter_le`, `SimpleGraph.DefinesByCharacters`,
  `SimpleGraph.XTreeIso.definesByCharacters_iff`
* `SimpleGraph.clawLeaf`, `SimpleGraph.isBinaryPhylogeneticXTree_clawGraph_three`,
  `SimpleGraph.isPhylogeneticXTree_clawGraph_four`,
  `SimpleGraph.not_isBinaryPhylogeneticXTree_clawGraph_four`

## Source correspondence

Foundational unrooted phylogenetic `X`-tree and convex character definitions built over
`PaperLib.Combinatorics.SimpleGraph.TreeGluing` and
`PaperLib.Combinatorics.SimpleGraph.SubtreeHull`.

## References

* Peng Li, Yangjing Long, *An Explicit $O(r\log r)$ Threshold for Attaining the Semple--Steel
  Bound with $r$-State Characters*, arXiv:2606.06905 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Unrooted Phylogenetic X-Trees, Isomorphisms, and Internal Structure -/

section PhylogeneticXTree

/-- An unrooted phylogenetic `X`-tree: a tree `T` equipped with a leaf-labeling embedding
`leaf : X ↪ V` whose image is the set of terminal vertices of `T` and in which every non-terminal
vertex has at least `3` neighbors. -/
structure IsPhylogeneticXTree {V X : Type*} (T : SimpleGraph V) (leaf : X ↪ V) : Prop where
  /-- The underlying graph `T` is a tree. -/
  isTree : T.IsTree
  /-- Terminal vertices of `T` are precisely the labeled leaves. -/
  isTerminalVertex_iff_mem_range (v : V) : T.IsTerminalVertex v ↔ v ∈ Set.range leaf
  /-- Every non-terminal vertex has at least `3` neighbors. -/
  three_le_ncard_neighborSet_of_not_terminal (v : V) (hv : ¬T.IsTerminalVertex v) :
    3 ≤ (T.neighborSet v).ncard

/-- Definitional characterization of `SimpleGraph.IsPhylogeneticXTree`. -/
theorem isPhylogeneticXTree_def {V X : Type*} (T : SimpleGraph V) (leaf : X ↪ V) :
    T.IsPhylogeneticXTree leaf ↔
      T.IsTree ∧ (∀ v : V, T.IsTerminalVertex v ↔ v ∈ Set.range leaf) ∧
        (∀ v : V, ¬T.IsTerminalVertex v → 3 ≤ (T.neighborSet v).ncard) :=
  ⟨fun h ↦ ⟨h.isTree, h.isTerminalVertex_iff_mem_range,
      h.three_le_ncard_neighborSet_of_not_terminal⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- A terminal vertex of any simple graph has at most one neighbor. -/
theorem IsTerminalVertex.subsingleton_neighborSet {V : Type*} {T : SimpleGraph V} {v : V}
    (h : T.IsTerminalVertex v) : (T.neighborSet v).Subsingleton := by
  obtain ⟨u, -, huniq⟩ := h
  intro x hx y hy
  exact (huniq x hx).trans (huniq y hy).symm

/-- A terminal vertex of any simple graph has exactly one neighbor. -/
theorem IsTerminalVertex.ncard_neighborSet_eq_one {V : Type*} {T : SimpleGraph V} {v : V}
    (h : T.IsTerminalVertex v) : (T.neighborSet v).ncard = 1 := by
  obtain ⟨u, huv, huniq⟩ := h
  have hset : T.neighborSet v = {u} := Set.ext fun w ↦ ⟨fun hw ↦ huniq w hw, fun hw ↦ hw ▸ huv⟩
  rw [hset, Set.ncard_singleton]

namespace IsPhylogeneticXTree

variable {V X : Type*} {T : SimpleGraph V} {leaf : X ↪ V}

/-- Every labeled leaf of a phylogenetic `X`-tree is a terminal vertex. -/
@[simp]
theorem isTerminalVertex_leaf (hT : T.IsPhylogeneticXTree leaf) (x : X) :
    T.IsTerminalVertex (leaf x) :=
  (hT.isTerminalVertex_iff_mem_range (leaf x)).mpr ⟨x, rfl⟩

/-- Every labeled leaf of a phylogenetic `X`-tree has neighbor set cardinality `1`. -/
@[simp]
theorem ncard_neighborSet_leaf (hT : T.IsPhylogeneticXTree leaf) (x : X) :
    (T.neighborSet (leaf x)).ncard = 1 :=
  (hT.isTerminalVertex_leaf x).ncard_neighborSet_eq_one

/-- Any vertex with at least `3` neighbors is not a terminal vertex. -/
@[simp]
theorem not_isTerminalVertex_of_three_le {v : V} (hv : 3 ≤ (T.neighborSet v).ncard) :
    ¬T.IsTerminalVertex v := fun h ↦ by
  have := h.ncard_neighborSet_eq_one
  omega

/-- Any vertex in a phylogenetic `X`-tree with at least `3` neighbors is not a labeled leaf. -/
theorem not_mem_range_of_three_le (hT : T.IsPhylogeneticXTree leaf) {v : V}
    (hv : 3 ≤ (T.neighborSet v).ncard) : v ∉ Set.range leaf := by
  rw [← hT.isTerminalVertex_iff_mem_range]
  exact not_isTerminalVertex_of_three_le hv

/-- In a phylogenetic `X`-tree, non-terminal vertices are precisely those with degree at least `3`.
-/
theorem not_isTerminalVertex_iff_three_le_ncard_neighborSet (hT : T.IsPhylogeneticXTree leaf)
    (v : V) : ¬T.IsTerminalVertex v ↔ 3 ≤ (T.neighborSet v).ncard :=
  ⟨hT.three_le_ncard_neighborSet_of_not_terminal v, not_isTerminalVertex_of_three_le⟩

/-- In a phylogenetic `X`-tree with at least `3` leaves, no two leaves are adjacent. -/
@[simp]
theorem leaf_not_adj_leaf [Fintype X] (hT : T.IsPhylogeneticXTree leaf)
    (hcard : 3 ≤ Fintype.card X) (x y : X) : ¬T.Adj (leaf x) (leaf y) := by
  classical
  intro hadj
  obtain ⟨z, -, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({x, y} : Finset X)) (t := Finset.univ)
    (by have := Finset.card_le_two (a := x) (b := y); rw [Finset.card_univ]; omega)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  have hxz : leaf x ≠ leaf z := fun h ↦ hz.1 (leaf.injective h.symm)
  have hyz : leaf y ≠ leaf z := fun h ↦ hz.2 (leaf.injective h.symm)
  set p := hT.isTree.uniquePath (leaf x) (leaf z)
  have hp_ne : ¬p.Nil := Walk.not_nil_of_ne hxz
  obtain ⟨_, -, hqx⟩ := hT.isTerminalVertex_leaf x
  have hsnd : p.snd = leaf y := (hqx p.snd (p.adj_snd hp_ne)).trans (hqx (leaf y) hadj).symm
  have hpt_ne : ¬p.tail.Nil := Walk.not_nil_of_ne (hsnd ▸ hyz)
  obtain ⟨_, -, hqy⟩ := hT.isTerminalVertex_leaf y
  have htsnd : p.tail.snd = leaf x :=
    (hqy p.tail.snd (hsnd ▸ p.tail.adj_snd hpt_ne)).trans (hqy (leaf x) hadj.symm).symm
  have hnodup : p.support.Nodup := (hT.isTree.uniquePath_isPath (leaf x) (leaf z)).support_nodup
  rw [← Walk.cons_tail_eq p hp_ne, Walk.support_cons, List.nodup_cons] at hnodup
  have hmem : p.tail.snd ∈ p.tail.support := p.tail.getVert_mem_support 1
  rw [htsnd] at hmem
  exact hnodup.1 hmem

end IsPhylogeneticXTree

/-- A binary unrooted phylogenetic `X`-tree: a phylogenetic `X`-tree in which every non-terminal
vertex has degree exactly `3`. -/
structure IsBinaryPhylogeneticXTree {V X : Type*} (T : SimpleGraph V) (leaf : X ↪ V) : Prop
    extends T.IsPhylogeneticXTree leaf where
  /-- Every non-terminal vertex has exactly `3` neighbors. -/
  ncard_neighborSet_eq_three_of_not_terminal (v : V) (hv : ¬T.IsTerminalVertex v) :
    (T.neighborSet v).ncard = 3

/-- Definitional characterization of `SimpleGraph.IsBinaryPhylogeneticXTree`. -/
theorem isBinaryPhylogeneticXTree_def {V X : Type*} (T : SimpleGraph V) (leaf : X ↪ V) :
    T.IsBinaryPhylogeneticXTree leaf ↔
      T.IsPhylogeneticXTree leaf ∧
        (∀ v : V, ¬T.IsTerminalVertex v → (T.neighborSet v).ncard = 3) :=
  ⟨fun h ↦ ⟨h.toIsPhylogeneticXTree, h.ncard_neighborSet_eq_three_of_not_terminal⟩, fun ⟨h1, h2⟩ ↦
      ⟨h1, h2⟩⟩

/-- A leaf-preserving graph isomorphism between two `X`-labeled graphs `T₁` and `T₂`. -/
structure XTreeIso {V₁ V₂ X : Type*} (T₁ : SimpleGraph V₁) (leaf₁ : X ↪ V₁)
    (T₂ : SimpleGraph V₂) (leaf₂ : X ↪ V₂) extends T₁ ≃g T₂ where
  /-- The underlying bijection commutes with the leaf embeddings. -/
  map_leaf (x : X) : toEquiv (leaf₁ x) = leaf₂ x

namespace XTreeIso

variable {V₁ V₂ V₃ X : Type*}
  {T₁ : SimpleGraph V₁} {leaf₁ : X ↪ V₁}
  {T₂ : SimpleGraph V₂} {leaf₂ : X ↪ V₂}
  {T₃ : SimpleGraph V₃} {leaf₃ : X ↪ V₃}

instance : EquivLike (XTreeIso T₁ leaf₁ T₂ leaf₂) V₁ V₂ where
  coe e := e.toRelIso
  inv e := e.toRelIso.symm
  left_inv e := e.toRelIso.left_inv
  right_inv e := e.toRelIso.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁; cases e₂; congr 1
    exact RelIso.ext (congrFun h₁)

/-- Extensionality for `XTreeIso`: two `X`-tree isomorphisms are equal iff they agree on all
vertices. -/
@[ext]
theorem ext {e₁ e₂ : XTreeIso T₁ leaf₁ T₂ leaf₂} (h : ∀ v : V₁, e₁ v = e₂ v) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp]
theorem coe_toRelIso (e : XTreeIso T₁ leaf₁ T₂ leaf₂) : ⇑e.toRelIso = e := rfl

@[simp]
theorem apply_leaf (e : XTreeIso T₁ leaf₁ T₂ leaf₂) (x : X) : e (leaf₁ x) = leaf₂ x :=
  e.map_leaf x

@[simp]
theorem symm_apply_apply (e : XTreeIso T₁ leaf₁ T₂ leaf₂) (v : V₁) :
    e.toRelIso.symm (e v) = v :=
  e.toRelIso.symm_apply_apply v

@[simp]
theorem apply_symm_apply (e : XTreeIso T₁ leaf₁ T₂ leaf₂) (w : V₂) :
    e (e.toRelIso.symm w) = w :=
  e.toRelIso.apply_symm_apply w

@[simp]
theorem symm_apply_leaf (e : XTreeIso T₁ leaf₁ T₂ leaf₂) (x : X) :
    e.toRelIso.symm (leaf₂ x) = leaf₁ x := by
  rw [← e.apply_leaf x, e.symm_apply_apply]

theorem map_adj_iff (e : XTreeIso T₁ leaf₁ T₂ leaf₂) {u v : V₁} :
    T₂.Adj (e u) (e v) ↔ T₁.Adj u v :=
  Iso.map_adj_iff e.toRelIso

/-- The identity `X`-tree isomorphism on `(T, leaf)`. -/
def refl (T : SimpleGraph V₁) (leaf : X ↪ V₁) : XTreeIso T leaf T leaf where
  toRelIso := Iso.refl
  map_leaf _ := rfl

@[simp]
theorem refl_apply (T : SimpleGraph V₁) (leaf : X ↪ V₁) (v : V₁) : refl T leaf v = v := rfl

/-- The inverse of an `X`-tree isomorphism. -/
def symm (e : XTreeIso T₁ leaf₁ T₂ leaf₂) : XTreeIso T₂ leaf₂ T₁ leaf₁ where
  toRelIso := e.toRelIso.symm
  map_leaf x := e.symm_apply_leaf x

@[simp]
theorem symm_apply (e : XTreeIso T₁ leaf₁ T₂ leaf₂) (v : V₂) :
    e.symm v = e.toRelIso.symm v := rfl

@[simp]
theorem symm_symm (e : XTreeIso T₁ leaf₁ T₂ leaf₂) : e.symm.symm = e :=
  ext fun _ ↦ rfl

/-- Composition of `X`-tree isomorphisms. -/
def trans (e₁ : XTreeIso T₁ leaf₁ T₂ leaf₂) (e₂ : XTreeIso T₂ leaf₂ T₃ leaf₃) :
    XTreeIso T₁ leaf₁ T₃ leaf₃ where
  toRelIso := e₁.toRelIso.trans e₂.toRelIso
  map_leaf x := by simp [e₁.apply_leaf x, e₂.apply_leaf x]

@[simp]
theorem trans_apply (e₁ : XTreeIso T₁ leaf₁ T₂ leaf₂) (e₂ : XTreeIso T₂ leaf₂ T₃ leaf₃)
    (v : V₁) : (e₁.trans e₂) v = e₂ (e₁ v) := rfl

theorem isTerminalVertex_iff (e : XTreeIso T₁ leaf₁ T₂ leaf₂) (v : V₁) :
    T₂.IsTerminalVertex (e v) ↔ T₁.IsTerminalVertex v := by
  constructor
  · rintro ⟨w, hvw, hw⟩
    refine ⟨e.symm w, e.map_adj_iff.mp (by simpa using hvw), fun z hz ↦ ?_⟩
    have hzw : e z = w := hw (e z) (e.map_adj_iff.mpr hz)
    have h' := congrArg e.symm hzw
    simpa using h'
  · rintro ⟨u, huv, hu⟩
    refine ⟨e u, e.map_adj_iff.mpr huv, fun w hw ↦ ?_⟩
    have hwu : e.symm w = u := hu (e.symm w) (e.map_adj_iff.mp (by simpa using hw))
    have h' := congrArg e hwu
    simpa using h'

/-- An `XTreeIso` maps the neighbor set of `v` onto the neighbor set of `e v`. -/
theorem image_neighborSet (e : XTreeIso T₁ leaf₁ T₂ leaf₂) (v : V₁) :
    e '' T₁.neighborSet v = T₂.neighborSet (e v) :=
  Iso.image_neighborSet e.toRelIso

/-- An `XTreeIso` preserves neighbor-set cardinalities. -/
theorem ncard_neighborSet_eq (e : XTreeIso T₁ leaf₁ T₂ leaf₂) (v : V₁) :
    (T₂.neighborSet (e v)).ncard = (T₁.neighborSet v).ncard := by
  rw [← e.image_neighborSet v, Set.ncard_image_of_injective _ (EquivLike.injective e)]

/-- `XTreeIso` preserves `IsPhylogeneticXTree`. -/
theorem isPhylogeneticXTree_iff (e : XTreeIso T₁ leaf₁ T₂ leaf₂) :
    T₁.IsPhylogeneticXTree leaf₁ ↔ T₂.IsPhylogeneticXTree leaf₂ := by
  constructor
  · intro h
    refine ⟨(Iso.isTree_iff e.toRelIso).mp h.isTree, fun w ↦ ?_, fun w hw ↦ ?_⟩
    · have hterm : T₂.IsTerminalVertex w ↔ T₁.IsTerminalVertex (e.symm w) := by
        rw [← e.isTerminalVertex_iff (e.symm w)]
        simp
      rw [hterm, h.isTerminalVertex_iff_mem_range]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, by simpa using congrArg e hx⟩,
        fun ⟨x, hx⟩ ↦ ⟨x, by simpa using congrArg e.symm hx⟩⟩
    · have hv : ¬T₁.IsTerminalVertex (e.symm w) := fun hterm ↦
        hw (by simpa using (e.isTerminalVertex_iff (e.symm w)).mpr hterm)
      have hcard := h.three_le_ncard_neighborSet_of_not_terminal _ hv
      rwa [← e.ncard_neighborSet_eq (e.symm w), symm_apply, apply_symm_apply] at hcard
  · intro h
    refine ⟨(Iso.isTree_iff e.toRelIso).mpr h.isTree, fun v ↦ ?_, fun v hv ↦ ?_⟩
    · rw [← e.isTerminalVertex_iff v, h.isTerminalVertex_iff_mem_range]
      exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, (EquivLike.injective e) ((e.apply_leaf x).trans hx)⟩,
        fun ⟨x, hx⟩ ↦ ⟨x, (e.apply_leaf x).symm.trans (congrArg e hx)⟩⟩
    · have hw : ¬T₂.IsTerminalVertex (e v) := by rwa [e.isTerminalVertex_iff]
      rw [← e.ncard_neighborSet_eq v]
      exact h.three_le_ncard_neighborSet_of_not_terminal _ hw

/-- `XTreeIso` preserves `IsBinaryPhylogeneticXTree`. -/
theorem isBinaryPhylogeneticXTree_iff (e : XTreeIso T₁ leaf₁ T₂ leaf₂) :
    T₁.IsBinaryPhylogeneticXTree leaf₁ ↔ T₂.IsBinaryPhylogeneticXTree leaf₂ := by
  rw [isBinaryPhylogeneticXTree_def, isBinaryPhylogeneticXTree_def, e.isPhylogeneticXTree_iff]
  refine and_congr_right fun _ ↦ ⟨fun h w hw ↦ ?_, fun h v hv ↦ ?_⟩
  · have hv : ¬T₁.IsTerminalVertex (e.symm w) := fun hterm ↦
      hw (by simpa using (e.isTerminalVertex_iff (e.symm w)).mpr hterm)
    have hcard := h _ hv
    rwa [← e.ncard_neighborSet_eq (e.symm w), symm_apply, apply_symm_apply] at hcard
  · have hw : ¬T₂.IsTerminalVertex (e v) := by rwa [e.isTerminalVertex_iff]
    rw [← e.ncard_neighborSet_eq v]
    exact h _ hw

end XTreeIso

section InternalStructure

variable {V X : Type*}

/-- The set of internal (non-terminal) vertices of a simple graph `T`. -/
def internalVertices (T : SimpleGraph V) : Set V :=
  {v : V | ¬T.IsTerminalVertex v}

theorem internalVertices_def (T : SimpleGraph V) :
    T.internalVertices = {v : V | ¬T.IsTerminalVertex v} := rfl

@[simp, grind =]
theorem mem_internalVertices_iff {T : SimpleGraph V} {v : V} :
    v ∈ T.internalVertices ↔ ¬T.IsTerminalVertex v := Iff.rfl

/-- The induced graph `H(T)` on the internal vertices of `T`. -/
def internalTree (T : SimpleGraph V) : SimpleGraph T.internalVertices :=
  T.induce T.internalVertices

theorem internalTree_def (T : SimpleGraph V) :
    T.internalTree = T.induce T.internalVertices := rfl

@[simp, grind =]
theorem internalTree_adj {T : SimpleGraph V} {u v : T.internalVertices} :
    T.internalTree.Adj u v ↔ T.Adj u.val v.val := Iff.rfl

/-- The set `E⁰(T)` of internal edges of `T` (edges whose endpoints are both non-terminal). -/
def internalEdgeSet (T : SimpleGraph V) : Set (Sym2 V) :=
  {e ∈ T.edgeSet | ∀ v ∈ e, ¬T.IsTerminalVertex v}

theorem internalEdgeSet_def (T : SimpleGraph V) :
    T.internalEdgeSet = {e ∈ T.edgeSet | ∀ v ∈ e, ¬T.IsTerminalVertex v} := rfl

@[simp, grind =]
theorem mem_internalEdgeSet_iff {T : SimpleGraph V} {e : Sym2 V} :
    e ∈ T.internalEdgeSet ↔ e ∈ T.edgeSet ∧ ∀ v ∈ e, ¬T.IsTerminalVertex v := Iff.rfl

/-- Canonical bijection between the internal edges `T.internalEdgeSet` and the edges of
`T.internalTree`. -/
def internalEdgeSetEquivInternalTreeEdgeSet (T : SimpleGraph V) :
    T.internalEdgeSet ≃ T.internalTree.edgeSet where
  toFun e := ⟨e.val.attachWith (fun _ hv ↦ e.property.2 _ hv), by
    rcases e with ⟨e, he, hnt⟩
    induction e using Sym2.ind with | _ a b =>
    change s(⟨a, hnt a (Sym2.mem_mk_left a b)⟩, ⟨b, hnt b (Sym2.mem_mk_right a b)⟩) ∈
      T.internalTree.edgeSet
    simpa [mem_edgeSet, internalTree_adj] using he⟩
  invFun e := ⟨e.val.map Subtype.val, by
    rcases e with ⟨e, he⟩
    induction e using Sym2.ind with | _ u v =>
    refine ⟨by simpa [internalTree_adj] using he, fun w hw ↦ ?_⟩
    rcases Sym2.mem_map.mp hw with ⟨z, _, rfl⟩
    exact z.property⟩
  left_inv e := Subtype.ext (Sym2.attachWith_map_subtypeVal _)
  right_inv e := Subtype.ext (Sym2.map.injective Subtype.val_injective
    (Sym2.attachWith_map_subtypeVal _))

@[simp]
theorem internalEdgeSetEquivInternalTreeEdgeSet_symm_apply (T : SimpleGraph V)
    (e : T.internalTree.edgeSet) :
    ((internalEdgeSetEquivInternalTreeEdgeSet T).symm e).val = e.val.map Subtype.val := rfl

/-- The number of internal edges of `T` equals the number of edges of `T.internalTree`. -/
theorem ncard_internalEdgeSet_eq_ncard_edgeSet_internalTree (T : SimpleGraph V) :
    T.internalEdgeSet.ncard = T.internalTree.edgeSet.ncard := by
  classical
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
    Nat.card_congr (internalEdgeSetEquivInternalTreeEdgeSet T)]

/-- In a finite phylogenetic `X`-tree, every split branch `hT.isTree.splitSide u v` contains at
least one labeled leaf. -/
theorem IsPhylogeneticXTree.exists_leaf_mem_splitSide [Finite V] {T : SimpleGraph V}
    {leaf : X ↪ V} (hT : T.IsPhylogeneticXTree leaf) {u v : V} (hadj : T.Adj u v) :
    ∃ x : X, leaf x ∈ hT.isTree.splitSide u v := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  have hTreeS := hT.isTree.isTree_splitTree hadj
  have h2 : 2 ≤ Fintype.card (Option (hT.isTree.splitSide u v)) := by
    rw [Fintype.card_option]
    have hne : Nonempty (hT.isTree.splitSide u v) := ⟨⟨u, hT.isTree.self_mem_splitSide u v⟩⟩
    have hpos : 1 ≤ Fintype.card (hT.isTree.splitSide u v) := Fintype.card_pos
    omega
  obtain ⟨z, hz, hzne⟩ := Finset.exists_mem_ne (hTreeS.two_le_card_leaves h2) none
  cases z with
  | none => exact (hzne rfl).elim
  | some w =>
    have hw_leaf : w.val ∈ T.leaves := (hT.isTree.mem_leaves_splitTree_some_iff hadj w).mp hz
    have hw_term : T.IsTerminalVertex w.val := mem_leaves_iff_isTerminalVertex.mp hw_leaf
    obtain ⟨x, hx⟩ := (hT.isTerminalVertex_iff_mem_range w.val).mp hw_term
    exact ⟨x, hx ▸ w.property⟩

/-- Every finite phylogenetic `X`-tree on at least `3` leaves has at least one internal vertex. -/
theorem IsPhylogeneticXTree.nonempty_internalVertices [Finite V] [Fintype X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsPhylogeneticXTree leaf)
    (hcard : 3 ≤ Fintype.card X) : Nonempty T.internalVertices := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  by_contra hno
  rw [nonempty_subtype] at hno
  push Not at hno
  have hdeg : ∀ v : V, T.degree v = 1 := fun v ↦
    mem_leaves_iff.mp (mem_leaves_iff_isTerminalVertex.mpr
      (by simpa [internalVertices_def] using hno v))
  have hsum := T.sum_degrees_eq_twice_card_edges
  have hsum1 : ∑ v : V, T.degree v = Fintype.card V := by simp [hdeg]
  have hedge := hT.isTree.card_edgeFinset
  have h3V : 3 ≤ Fintype.card V := hcard.trans (Fintype.card_le_of_injective leaf leaf.injective)
  omega

/-- For a finite phylogenetic `X`-tree on at least `3` leaves, the induced graph on internal
vertices is a tree. -/
theorem IsPhylogeneticXTree.isTree_internalTree [Finite V] [Fintype X]
    {T : SimpleGraph V} {leaf : X ↪ V} (hT : T.IsPhylogeneticXTree leaf)
    (hcard : 3 ≤ Fintype.card X) : T.internalTree.IsTree := by
  have hne : Nonempty T.internalVertices := hT.nonempty_internalVertices hcard
  refine ⟨⟨?_⟩, hT.isTree.isAcyclic.induce _⟩
  exact hT.isTree.connected.preconnected.induce_of_degree_eq_one fun v hv ↦ by
    rw [mem_internalVertices_iff, not_not] at hv
    exact hv.subsingleton_neighborSet

section BinaryCounting

variable {T : SimpleGraph V} {leaf : X ↪ V}

/-- In a binary phylogenetic `X`-tree, the internal neighbors and adjacent leaves of any internal
vertex `u` partition its `3` neighbors. -/
theorem IsBinaryPhylogeneticXTree.ncard_internalTree_neighborSet_add
    (hT : T.IsBinaryPhylogeneticXTree leaf) (u : T.internalVertices) :
    (T.internalTree.neighborSet u).ncard + ({x : X | T.Adj u.val (leaf x)}).ncard = 3 := by
  have h3 : (T.neighborSet u.val).ncard = 3 :=
    hT.ncard_neighborSet_eq_three_of_not_terminal u.val u.property
  have hfin : (T.neighborSet u.val).Finite := Set.finite_of_ncard_ne_zero (by omega)
  have himg_int : Subtype.val '' T.internalTree.neighborSet u =
      T.neighborSet u.val ∩ T.internalVertices := by
    ext v
    simp only [Set.mem_image, mem_neighborSet, internalTree_adj, Subtype.exists,
      exists_and_right, exists_eq_right, Set.mem_inter_iff, mem_internalVertices_iff]
    exact ⟨fun ⟨hv, hadj⟩ ↦ ⟨hadj, hv⟩, fun ⟨hadj, hv⟩ ↦ ⟨hv, hadj⟩⟩
  have himg_leaf : leaf '' {x : X | T.Adj u.val (leaf x)} =
      T.neighborSet u.val \ T.internalVertices := by
    ext v
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_sdiff, mem_neighborSet,
      mem_internalVertices_iff, not_not]
    refine ⟨fun ⟨x, hux, hx⟩ ↦ hx ▸ ⟨hux, hT.isTerminalVertex_leaf x⟩, fun ⟨huv, hv⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := (hT.isTerminalVertex_iff_mem_range v).mp hv
    exact ⟨x, huv, rfl⟩
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective,
    ← Set.ncard_image_of_injective _ leaf.injective, himg_int, himg_leaf,
    Set.ncard_inter_add_ncard_sdiff_eq_ncard _ _ hfin, h3]

/-- Every internal vertex of a binary phylogenetic `X`-tree has degree at most `3` in `H(T)`. -/
theorem IsBinaryPhylogeneticXTree.ncard_internalTree_neighborSet_le
    (hT : T.IsBinaryPhylogeneticXTree leaf) (u : T.internalVertices) :
    (T.internalTree.neighborSet u).ncard ≤ 3 := by
  have := hT.ncard_internalTree_neighborSet_add u
  omega

/-- An internal vertex of a binary phylogenetic `X`-tree with fewer than `3` neighbors in `H(T)` is
adjacent to at least one labeled leaf. -/
theorem IsBinaryPhylogeneticXTree.exists_adj_leaf_of_internalTree_lt
    (hT : T.IsBinaryPhylogeneticXTree leaf) {u : T.internalVertices}
    (hlt : (T.internalTree.neighborSet u).ncard < 3) : ∃ x : X, T.Adj u.val (leaf x) := by
  have hsum := hT.ncard_internalTree_neighborSet_add u
  have hne : ({x : X | T.Adj u.val (leaf x)}).ncard ≠ 0 := by omega
  exact Set.nonempty_of_ncard_ne_zero hne

/-- In a finite binary phylogenetic `X`-tree, the number of internal vertices is `|X| - 2`. -/
theorem IsBinaryPhylogeneticXTree.ncard_internalVertices_add_two [Finite V] [Fintype X]
    (hT : T.IsBinaryPhylogeneticXTree leaf) :
    T.internalVertices.ncard + 2 = Fintype.card X := by
  classical
  have hfinV : Fintype V := Fintype.ofFinite V
  have hleaves_eq : T.leaves = Finset.univ.map leaf := by
    rw [Finset.ext_iff]
    intro v
    rw [mem_leaves_iff_isTerminalVertex, hT.isTerminalVertex_iff_mem_range]
    simp
  have hleaves_card : T.leaves.card = Fintype.card X := by
    rw [hleaves_eq, Finset.card_map, Finset.card_univ]
  have hint_eq : (T.internalNodes : Set V) = T.internalVertices := by
    ext v
    simp [mem_internalNodes_iff, ← mem_leaves_iff, mem_leaves_iff_isTerminalVertex,
      mem_internalVertices_iff]
  have hint_card : T.internalNodes.card = T.internalVertices.ncard := by
    rw [← Set.ncard_coe_finset, hint_eq]
  have hV_card : Fintype.card X + T.internalVertices.ncard = Fintype.card V := by
    rw [← hleaves_card, ← hint_card]
    exact card_leaves_add_card_internalNodes
  have hdeg_leaf : ∀ v ∈ T.leaves, T.degree v = 1 := fun v hv ↦ mem_leaves_iff.mp hv
  have hdeg_int : ∀ v ∈ T.internalNodes, T.degree v = 3 := by
    intro v hv
    have hv_nt : ¬T.IsTerminalVertex v := by
      simpa [← mem_leaves_iff_isTerminalVertex, mem_leaves_iff, mem_internalNodes_iff] using hv
    have h3 := hT.ncard_neighborSet_eq_three_of_not_terminal v hv_nt
    rwa [← T.coe_neighborFinset v, Set.ncard_coe_finset, card_neighborFinset_eq_degree] at h3
  have hpart : T.leaves ∪ T.internalNodes = Finset.univ := by ext v; simp [em]
  have hdisj : Disjoint T.leaves T.internalNodes := Finset.disjoint_left.mpr fun v h1 h2 ↦
    (mem_internalNodes_iff.mp h2) (mem_leaves_iff.mp h1)
  have hsum : ∑ v : V, T.degree v = Fintype.card X + 3 * T.internalVertices.ncard := by
    rw [← hpart, Finset.sum_union hdisj, Finset.sum_congr rfl hdeg_leaf,
      Finset.sum_congr rfl hdeg_int, Finset.sum_const, Finset.sum_const, smul_eq_mul,
      smul_eq_mul, mul_one, hleaves_card, hint_card, mul_comm]
  have htwice := T.sum_degrees_eq_twice_card_edges
  have hedge := hT.isTree.card_edgeFinset
  omega

/-- In a finite binary phylogenetic `X`-tree on at least `3` leaves, the number of internal edges
is `|X| - 3`. -/
theorem IsBinaryPhylogeneticXTree.ncard_internalEdgeSet_add_three [Finite V] [Fintype X]
    (hT : T.IsBinaryPhylogeneticXTree leaf) (hcard : 3 ≤ Fintype.card X) :
    T.internalEdgeSet.ncard + 3 = Fintype.card X := by
  have hTree := hT.toIsPhylogeneticXTree.isTree_internalTree hcard
  have hedge := hTree.ncard_edgeSet_add_one
  have hverts := hT.ncard_internalVertices_add_two
  have hint_card : Nat.card T.internalVertices = T.internalVertices.ncard := rfl
  rw [hint_card, ← ncard_internalEdgeSet_eq_ncard_edgeSet_internalTree] at hedge
  omega

/-- In a finite binary phylogenetic `X`-tree on at least `3` leaves, the number of edges of the
internal tree `H(T)` is `|X| - 3`. -/
theorem IsBinaryPhylogeneticXTree.ncard_edgeSet_internalTree_add_three [Finite V] [Fintype X]
    (hT : T.IsBinaryPhylogeneticXTree leaf) (hcard : 3 ≤ Fintype.card X) :
    T.internalTree.edgeSet.ncard + 3 = Fintype.card X := by
  rw [← ncard_internalEdgeSet_eq_ncard_edgeSet_internalTree]
  exact hT.ncard_internalEdgeSet_add_three hcard

end BinaryCounting

end InternalStructure

end PhylogeneticXTree

/-! ### 2. Convex Characters, Edge-Cut Partitions, and Definability -/

section Characters

variable {V X : Type*}

/-- A partition `χ` of the taxon set `X` is a *convex character* on `(T, leaf)` if the subtree hulls
of the leaf sets of distinct parts of `χ` are vertex-disjoint. -/
def IsConvexCharacter [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V) (χ : Finpartition (Finset.univ : Finset X)) : Prop :=
  (χ.parts : Set (Finset X)).Pairwise fun A B ↦
    Disjoint (T.subtreeHull (leaf '' (A : Set X))).verts
      (T.subtreeHull (leaf '' (B : Set X))).verts

theorem isConvexCharacter_def [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V) (χ : Finpartition (Finset.univ : Finset X)) :
    T.IsConvexCharacter leaf χ ↔
      (χ.parts : Set (Finset X)).Pairwise fun A B ↦
        Disjoint (T.subtreeHull (leaf '' (A : Set X))).verts
          (T.subtreeHull (leaf '' (B : Set X))).verts :=
  Iff.rfl

@[simp]
theorem isConvexCharacter_top [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V) :
    T.IsConvexCharacter leaf ⊤ := fun _ hA _ hB hAB ↦
  (hAB (Finpartition.parts_top_subsingleton _ hA hB)).elim

@[simp]
theorem isConvexCharacter_bot [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V) :
    T.IsConvexCharacter leaf ⊥ := by
  intro A hA B hB hAB
  simp only [Finset.mem_coe, Finpartition.parts_bot, Finset.mem_map, Finset.mem_univ,
    Function.Embedding.coeFn_mk, true_and] at hA hB
  obtain ⟨a, rfl⟩ := hA
  obtain ⟨b, rfl⟩ := hB
  have hab : a ≠ b := fun h ↦ hAB (by rw [h])
  simp only [Finset.coe_singleton, Set.image_singleton, verts_subtreeHull_singleton,
    Set.disjoint_singleton]
  exact fun h ↦ hab (leaf.injective h)

private theorem Iso.isSubtree_map_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (H : G₁.Subgraph) : (H.map e.toHom).IsSubtree ↔ H.IsSubtree := by
  have hiso : H.coe ≃g (H.map e.toHom).coe :=
    { toFun := fun ⟨v, hv⟩ ↦ ⟨e v, ⟨v, hv, rfl⟩⟩
      invFun := fun ⟨w, hw⟩ ↦ ⟨e.symm w, by rcases hw with ⟨v, hv, rfl⟩; simpa using hv⟩
      left_inv := fun ⟨v, _⟩ ↦ by simp
      right_inv := fun ⟨w, _⟩ ↦ by simp
      map_rel_iff' := fun {u v} ↦ by
        simp only [Subgraph.coe_adj, Subgraph.map_adj, Relation.Map]
        refine ⟨fun ⟨a, b, hab, ha, hb⟩ ↦ ?_, fun huv ↦ ⟨u.val, v.val, huv, rfl, rfl⟩⟩
        rw [← e.injective ha, ← e.injective hb]
        exact hab }
  exact hiso.isTree_iff.symm

private theorem Iso.map_le_iff {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (H₁ : G₁.Subgraph) (H₂ : G₂.Subgraph) :
    H₁.map e.toHom ≤ H₂ ↔ H₁ ≤ H₂.map e.symm.toHom := by
  constructor
  · rintro ⟨hv, hadj⟩
    exact ⟨fun v hv₁ ↦ ⟨e v, hv ⟨v, hv₁, rfl⟩, by simp⟩,
      fun {u v} huv ↦ ⟨e u, e v, hadj ⟨u, v, huv, rfl, rfl⟩, by simp, by simp⟩⟩
  · rintro ⟨hv, hadj⟩
    refine ⟨?_, ?_⟩
    · rintro _ ⟨v, hv₁, rfl⟩
      rcases hv hv₁ with ⟨w, hw, hwe⟩
      have hev : e v = w := (Equiv.eq_symm_apply e.toEquiv).mp hwe.symm
      exact hev ▸ hw
    · rintro _ _ ⟨u, v, huv, rfl, rfl⟩
      rcases hadj huv with ⟨a, b, hab, hau, hbv⟩
      have hea : e u = a := (Equiv.eq_symm_apply e.toEquiv).mp hau.symm
      have heb : e v = b := (Equiv.eq_symm_apply e.toEquiv).mp hbv.symm
      exact hea ▸ heb ▸ hab

private theorem Iso.subtreeHull_map {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) (A : Set V₁) :
    (G₁.subtreeHull A).map e.toHom = G₂.subtreeHull (e '' A) := by
  refine le_antisymm ?_ ?_
  · rw [subtreeHull_def (T := G₂)]
    refine le_sInf fun H₂ ⟨hH₂, hA₂⟩ ↦ ?_
    rw [Iso.map_le_iff]
    exact sInf_le ⟨(Iso.isSubtree_map_iff e.symm H₂).mpr hH₂,
      fun v hv ↦ ⟨e v, hA₂ ⟨v, hv, rfl⟩, by simp⟩⟩
  · have hsymm : (G₂.subtreeHull (e '' A)).map e.symm.toHom ≤ G₁.subtreeHull A := by
      rw [subtreeHull_def (T := G₁)]
      refine le_sInf fun H₁ ⟨hH₁, hA₁⟩ ↦ ?_
      rw [Iso.map_le_iff]
      refine sInf_le ⟨(Iso.isSubtree_map_iff e H₁).mpr hH₁, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨v, hA₁ hv, rfl⟩
    have hcomp : G₂.subtreeHull (e '' A) =
        ((G₂.subtreeHull (e '' A)).map e.symm.toHom).map e.toHom := by
      rw [← Subgraph.map_comp, e.toHom_comp_symm_toHom, Subgraph.map_id]
    rw [hcomp]
    exact Subgraph.map_mono hsymm

private theorem Iso.verts_subtreeHull_image {V₁ V₂ : Type*} {G₁ : SimpleGraph V₁}
    {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂) (A : Set V₁) :
    (G₂.subtreeHull (e '' A)).verts = e '' (G₁.subtreeHull A).verts := by
  rw [← Iso.subtreeHull_map e A, Subgraph.map_verts]
  rfl

/-- Under an `XTreeIso`, the subtree hull of `leaf₂ '' S` is the image of the subtree hull of
`leaf₁ '' S`. -/
theorem XTreeIso.verts_subtreeHull_image_leaf {V₁ V₂ : Type*} {T₁ : SimpleGraph V₁}
    {leaf₁ : X ↪ V₁} {T₂ : SimpleGraph V₂} {leaf₂ : X ↪ V₂}
    (e : XTreeIso T₁ leaf₁ T₂ leaf₂) (S : Set X) :
    (T₂.subtreeHull (leaf₂ '' S)).verts = e '' (T₁.subtreeHull (leaf₁ '' S)).verts := by
  have himg : e '' (leaf₁ '' S) = leaf₂ '' S := by
    ext w
    simp only [Set.mem_image, exists_exists_and_eq_and, e.apply_leaf]
  rw [← himg]
  exact Iso.verts_subtreeHull_image e.toRelIso _

/-- `XTreeIso` preserves `IsConvexCharacter`. -/
theorem XTreeIso.isConvexCharacter_iff {V₁ V₂ : Type*} [Fintype X] [DecidableEq X]
    {T₁ : SimpleGraph V₁} {leaf₁ : X ↪ V₁} {T₂ : SimpleGraph V₂} {leaf₂ : X ↪ V₂}
    (e : XTreeIso T₁ leaf₁ T₂ leaf₂) {χ : Finpartition (Finset.univ : Finset X)} :
    T₁.IsConvexCharacter leaf₁ χ ↔ T₂.IsConvexCharacter leaf₂ χ := by
  simp only [isConvexCharacter_def, Set.Pairwise]
  refine forall₅_congr fun A _ B _ _ ↦ ?_
  rw [e.verts_subtreeHull_image_leaf, e.verts_subtreeHull_image_leaf,
    Set.disjoint_image_iff (EquivLike.injective e)]

/-- A partition `χ` is a convex character on a tree `T` iff it extends to a vertex coloring
`ext : V → Finset X` whose color classes all induce trees. -/
theorem isConvexCharacter_iff_exists_connected_extension [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} (hT : T.IsTree) {leaf : X ↪ V}
    {χ : Finpartition (Finset.univ : Finset X)} :
    T.IsConvexCharacter leaf χ ↔
      ∃ ext : V → Finset X, (∀ x, ext (leaf x) = χ.part x) ∧
        ∀ A ∈ χ.parts, (T.induce {v | ext v = A}).IsTree := by
  classical
  constructor
  · intro hχ
    by_cases hX : IsEmpty X
    · refine ⟨fun _ ↦ ∅, fun x ↦ hX.elim x, fun A hA ↦ ?_⟩
      have hparts : χ.parts = ∅ := Finpartition.parts_eq_empty_iff.mpr Finset.univ_eq_empty
      rw [hparts] at hA
      exact (Finset.notMem_empty A hA).elim
    · rw [not_isEmpty_iff] at hX
      obtain ⟨x₀⟩ := hX
      let r₀ : V := leaf x₀
      let S : Finset X → Set V := fun A ↦ (T.subtreeHull (leaf '' (A : Set X))).verts
      let U : Set V := ⋃ A ∈ χ.parts, S A
      have hr₀ : r₀ ∈ U := Set.mem_biUnion (χ.part_mem.mpr (Finset.mem_univ x₀))
        (subset_verts_subtreeHull T _ ⟨x₀, χ.mem_part (Finset.mem_univ x₀), rfl⟩)
      have hS_inj : ∀ {A B : Finset X}, A ∈ χ.parts → B ∈ χ.parts →
          ∀ {u : V}, u ∈ S A → u ∈ S B → A = B := fun hA hB u huA huB ↦ by
        by_contra hAB
        exact Set.disjoint_left.mp (hχ hA hB hAB) huA huB
      let IsLastU : V → V → Prop := fun v u ↦
        u ∈ (hT.uniquePath r₀ v).support ∧ u ∈ U ∧
          ∀ z ∈ (hT.uniquePath r₀ v).support, z ∈ U → T.dist r₀ z ≤ T.dist r₀ u
      have hexists : ∀ v : V, ∃! u : V, IsLastU v u := fun v ↦ by
        let p := hT.uniquePath r₀ v
        let F : Finset V := p.support.toFinset.filter (· ∈ U)
        have hrF : r₀ ∈ F :=
          Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr p.start_mem_support, hr₀⟩
        obtain ⟨u, huF, humax⟩ := Finset.exists_max_image F (T.dist r₀) ⟨r₀, hrF⟩
        rw [Finset.mem_filter, List.mem_toFinset] at huF
        refine ⟨u, ⟨huF.1, huF.2, fun z hz hzU ↦
          humax z (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hz, hzU⟩)⟩, fun u' hu' ↦ ?_⟩
        have hdeq : T.dist r₀ u' = T.dist r₀ u := le_antisymm
          (humax u' (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hu'.1, hu'.2.1⟩))
          (hu'.2.2 u huF.1 huF.2)
        have hlen : (p.takeUntil u' hu'.1).length = (p.takeUntil u huF.1).length := by
          rw [hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath r₀ v).takeUntil hu'.1),
            hT.uniquePath_eq_of_isPath ((hT.uniquePath_isPath r₀ v).takeUntil huF.1),
            hT.uniquePath_length_eq_dist, hT.uniquePath_length_eq_dist, hdeq]
        calc u' = p.getVert (p.takeUntil u' hu'.1).length :=
              (Walk.getVert_length_takeUntil hu'.1).symm
          _ = p.getVert (p.takeUntil u huF.1).length := by rw [hlen]
          _ = u := Walk.getVert_length_takeUntil huF.1
      let lastU : V → V := fun v ↦ Classical.choose (hexists v)
      have hlastU : ∀ v : V, IsLastU v (lastU v) := fun v ↦
        (Classical.choose_spec (hexists v)).1
      have hlastU_uniq : ∀ {v u : V}, IsLastU v u → u = lastU v := fun {v u} h ↦
        (Classical.choose_spec (hexists v)).2 u h
      have hlastU_of_mem : ∀ {v : V}, v ∈ U → lastU v = v := fun {v} hv ↦ by
        refine (hlastU_uniq ⟨(hT.uniquePath r₀ v).end_mem_support, hv, fun z hz _ ↦ ?_⟩).symm
        have := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
        omega
      have hlastU_on_path : ∀ {v w : V}, w ∈ (hT.uniquePath (lastU v) v).support →
          lastU w = lastU v := fun {v w} hw ↦ by
        have hu := hlastU v
        have hduv := hT.dist_add_dist_eq_of_mem_uniquePath_support hu.1
        have hduwv := hT.dist_add_dist_eq_of_mem_uniquePath_support hw
        have hwrv : w ∈ (hT.uniquePath r₀ v).support := by
          rw [← hT.uniquePath_append_of_mem_support hu.1, Walk.mem_support_append_iff]
          exact Or.inr hw
        have hdrwv := hT.dist_add_dist_eq_of_mem_uniquePath_support hwrv
        have hruw : lastU v ∈ (hT.uniquePath r₀ w).support :=
          hT.isAncestor_iff_dist_add_dist_eq.mpr (by omega)
        refine (hlastU_uniq ⟨hruw, hu.2.1, fun z hz hzU ↦ ?_⟩).symm
        have hzrv : z ∈ (hT.uniquePath r₀ v).support := by
          rw [← hT.uniquePath_append_of_mem_support hwrv, Walk.mem_support_append_iff]
          exact Or.inl hz
        exact hu.2.2 z hzrv hzU
      let ext : V → Finset X := fun v ↦ Classical.choose (Set.mem_iUnion₂.mp (hlastU v).2.1)
      have hext_mem : ∀ v : V, ext v ∈ χ.parts := fun v ↦
        (Classical.choose_spec (Set.mem_iUnion₂.mp (hlastU v).2.1)).1
      have hlastU_mem_S : ∀ v : V, lastU v ∈ S (ext v) := fun v ↦
        (Classical.choose_spec (Set.mem_iUnion₂.mp (hlastU v).2.1)).2
      have hS_subset : ∀ {A : Finset X}, A ∈ χ.parts → S A ⊆ {v | ext v = A} := by
        intro A hA v hv
        have hm : lastU v ∈ S (ext v) := hlastU_mem_S v
        rw [hlastU_of_mem (Set.mem_biUnion hA hv)] at hm
        exact hS_inj (hext_mem v) hA hm hv
      refine ⟨ext, fun x ↦ ?_, fun A hA ↦ ?_⟩
      · exact hS_subset (χ.part_mem.mpr (Finset.mem_univ x))
          (subset_verts_subtreeHull T _ ⟨x, χ.mem_part (Finset.mem_univ x), rfl⟩)
      · obtain ⟨a, ha⟩ := χ.nonempty_of_mem_parts hA
        have haS : leaf a ∈ S A := subset_verts_subtreeHull T _ ⟨a, ha, rfl⟩
        have hsubA : S A ⊆ {v | ext v = A} := hS_subset hA
        have haC : leaf a ∈ {v | ext v = A} := hsubA haS
        have hHsub : (T.subtreeHull (leaf '' (A : Set X))).IsSubtree :=
          hT.isSubtree_subtreeHull ⟨leaf a, ⟨a, ha, rfl⟩⟩
        have hHconn : (T.subtreeHull (leaf '' (A : Set X))).coe.Connected := hHsub.connected
        refine ⟨(connected_iff _).mpr ⟨?_, ⟨⟨leaf a, haC⟩⟩⟩, hT.isAcyclic.induce _⟩
        have hreach_base : ∀ v : {v | ext v = A},
            (T.induce {v | ext v = A}).Reachable ⟨leaf a, haC⟩ v := fun ⟨v, hv⟩ ↦ by
          have hvA : ext v = A := hv
          have hluS : lastU v ∈ S A := hvA ▸ hlastU_mem_S v
          let f : (T.subtreeHull (leaf '' (A : Set X))).coe →g T.induce (S A) :=
            ⟨fun z ↦ ⟨z.val, z.property⟩, fun h ↦ (T.subtreeHull _).adj_sub h⟩
          have hreach₁ : (T.induce {v | ext v = A}).Reachable ⟨leaf a, haC⟩
              ⟨lastU v, hsubA hluS⟩ :=
            ((hHconn.preconnected ⟨leaf a, haS⟩ ⟨lastU v, hluS⟩).map f).map
              (T.induceHomOfLE hsubA).toHom
          have hpath_in : ∀ w ∈ (hT.uniquePath (lastU v) v).support,
              w ∈ {v | ext v = A} := fun w hw ↦ by
            have hmemw : lastU w ∈ S (ext w) := hlastU_mem_S w
            rw [hlastU_on_path hw] at hmemw
            exact hS_inj (hext_mem w) hA hmemw hluS
          exact hreach₁.trans ⟨(hT.uniquePath (lastU v) v).induce {v | ext v = A} hpath_in⟩
        exact fun u v ↦ (hreach_base u).symm.trans (hreach_base v)
  · rintro ⟨ext, hext, htrees⟩ A hA B hB hAB
    have hsub : ∀ C ∈ χ.parts, (T.subtreeHull (leaf '' (C : Set X))).verts ⊆ {v | ext v = C} :=
      fun C hC ↦ by
        let H : T.Subgraph := (⊤ : T.Subgraph).induce {v | ext v = C}
        have hH_sub : H.IsSubtree := by
          rw [Subgraph.isSubtree_def, ← induce_eq_coe_induce_top]
          exact htrees C hC
        have hC_sub : leaf '' (C : Set X) ⊆ H.verts := by
          rintro _ ⟨x, hx, rfl⟩
          change ext (leaf x) = C
          rw [hext x]
          exact χ.part_eq_of_mem hC hx
        exact (subtreeHull_le_of_isSubtree hH_sub hC_sub).1
    refine Set.disjoint_left.mpr fun v hvA hvB ↦ hAB ?_
    exact (hsub A hA hvA).symm.trans (hsub B hB hvB)

/-- If a vertex subset `S` lies in one connected component of `T.deleteEdges B` in a tree `T`,
then `(T.subtreeHull S).verts` also lies in that component. -/
theorem IsTree.verts_subtreeHull_subset_connectedComponent_deleteEdges
    {T : SimpleGraph V} (hT : T.IsTree) (B : Set (Sym2 V)) {S : Set V} {u : V}
    (hS : ∀ v ∈ S, (T.deleteEdges B).Reachable u v) :
    (T.subtreeHull S).verts ⊆ ((T.deleteEdges B).connectedComponentMk u).supp := by
  let Gdel := T.deleteEdges B
  let comp := Gdel.connectedComponentMk u
  let sub : T.Subgraph := comp.toSubgraph.map (Hom.ofLE (deleteEdges_le B))
  have hsub : sub.IsSubtree := by
    rw [Subgraph.isSubtree_iff_connected_of_isAcyclic hT.isAcyclic]
    let f : comp.toSubgraph.coe →g sub.coe :=
      ⟨fun z ↦ ⟨z.val, z.val, z.property, rfl⟩, fun h ↦ ⟨_, _, h, rfl, rfl⟩⟩
    have hf : Function.Surjective f := fun ⟨_, u, hu, rfl⟩ ↦ ⟨⟨u, hu⟩, rfl⟩
    exact ⟨comp.connected_toSubgraph.coe.map f hf⟩
  have hleafS : S ⊆ sub.verts := fun v hv ↦ by
    refine ⟨v, ?_, rfl⟩
    change v ∈ comp.supp
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq]
    exact (hS v hv).symm
  refine (subtreeHull_le_of_isSubtree hsub hleafS).1.trans ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hw

/-- The partition of `X` into connected components of `leaf '' univ` after deleting the edge set
`B` from `T`. -/
noncomputable def edgeCutCharacter [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V) (B : Set (Sym2 V)) :
    Finpartition (Finset.univ : Finset X) := by
  classical
  exact Finpartition.ofSetoid
    { r := fun x y ↦ (T.deleteEdges B).Reachable (leaf x) (leaf y)
      iseqv := ⟨fun _ ↦ Reachable.rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩ }

@[simp]
theorem mem_part_edgeCutCharacter_iff [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} {B : Set (Sym2 V)} {x y : X} :
    y ∈ (edgeCutCharacter T leaf B).part x ↔
      (T.deleteEdges B).Reachable (leaf x) (leaf y) := by
  classical
  rw [edgeCutCharacter]
  convert Finpartition.mem_part_ofSetoid_iff_rel

theorem part_edgeCutCharacter_eq_part_iff [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} {leaf : X ↪ V} {B : Set (Sym2 V)} {x y : X} :
    (edgeCutCharacter T leaf B).part x = (edgeCutCharacter T leaf B).part y ↔
      (T.deleteEdges B).Reachable (leaf x) (leaf y) := by
  rw [eq_comm, ← (edgeCutCharacter T leaf B).mem_part_iff_part_eq_part
    (Finset.mem_univ y) (Finset.mem_univ x), mem_part_edgeCutCharacter_iff, reachable_comm]

/-- Every edge-cut partition of a tree `T` is a convex character. -/
theorem isConvexCharacter_edgeCutCharacter [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V) (B : Set (Sym2 V)) :
    T.IsConvexCharacter leaf (edgeCutCharacter T leaf B) := by
  intro A hA C hC hAC
  obtain ⟨a, haA⟩ := (edgeCutCharacter T leaf B).nonempty_of_mem_parts hA
  obtain ⟨c, hcC⟩ := (edgeCutCharacter T leaf B).nonempty_of_mem_parts hC
  have hpartA := (edgeCutCharacter T leaf B).part_eq_of_mem hA haA
  have hpartC := (edgeCutCharacter T leaf B).part_eq_of_mem hC hcC
  have hcomp_ne : (T.deleteEdges B).connectedComponentMk (leaf a) ≠
      (T.deleteEdges B).connectedComponentMk (leaf c) := fun heq ↦ by
    have hca : c ∈ A := hpartA ▸ mem_part_edgeCutCharacter_iff.mpr (ConnectedComponent.exact heq)
    exact hAC ((edgeCutCharacter T leaf B).eq_of_mem_parts hA hC hca hcC)
  have hvA := hT.verts_subtreeHull_subset_connectedComponent_deleteEdges B (u := leaf a)
    (S := leaf '' (A : Set X)) (by
      rintro _ ⟨x, hx, rfl⟩
      exact mem_part_edgeCutCharacter_iff.mp (hpartA.symm ▸ hx))
  have hvC := hT.verts_subtreeHull_subset_connectedComponent_deleteEdges B (u := leaf c)
    (S := leaf '' (C : Set X)) (by
      rintro _ ⟨y, hy, rfl⟩
      exact mem_part_edgeCutCharacter_iff.mp (hpartC.symm ▸ hy))
  exact Set.disjoint_of_subset hvA hvC
    ((T.deleteEdges B).pairwise_disjoint_supp_connectedComponent hcomp_ne)

/-- Deleting `B` edges from a finite tree `T` produces an edge-cut partition with at most
`B.ncard + 1` parts. -/
theorem card_parts_edgeCutCharacter_le [Finite V] [Fintype X] [DecidableEq X]
    {T : SimpleGraph V} (hT : T.IsTree) (leaf : X ↪ V) (B : Set (Sym2 V)) :
    (edgeCutCharacter T leaf B).parts.card ≤ B.ncard + 1 := by
  classical
  let χ := edgeCutCharacter T leaf B
  let Gdel := T.deleteEdges B
  let pick : χ.parts → Gdel.ConnectedComponent := fun A ↦
    Gdel.connectedComponentMk (leaf (Classical.choose (χ.nonempty_of_mem_parts A.property)))
  have hpick_inj : Function.Injective pick := by
    rintro ⟨A, hA⟩ ⟨C, hC⟩ heq
    have ha := Classical.choose_spec (χ.nonempty_of_mem_parts hA)
    have hc := Classical.choose_spec (χ.nonempty_of_mem_parts hC)
    have hmem : Classical.choose (χ.nonempty_of_mem_parts hC) ∈ A := by
      rw [← χ.part_eq_of_mem hA ha, mem_part_edgeCutCharacter_iff]
      exact ConnectedComponent.exact heq
    exact Subtype.ext (χ.eq_of_mem_parts hA hC hmem hc)
  have hfinC : Finite Gdel.ConnectedComponent :=
    Finite.of_surjective Gdel.connectedComponentMk fun c ↦ c.exists_rep
  have hcard_le : χ.parts.card ≤ Nat.card Gdel.ConnectedComponent := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective pick hpick_inj
  have hcomp_eq := (hT.isAcyclic.anti (deleteEdges_le B)).ncard_edgeSet_add_card_connectedComponent
  have htree_eq := hT.ncard_edgeSet_add_one
  have hsub : T.edgeSet ⊆ Gdel.edgeSet ∪ B := fun e he ↦ by
    by_cases heB : e ∈ B
    · exact Or.inr heB
    · exact Or.inl ((T.edgeSet_deleteEdges B).symm ▸ ⟨he, heB⟩)
  have hncard_le : T.edgeSet.ncard ≤ Gdel.edgeSet.ncard + B.ncard :=
    (Set.ncard_le_ncard hsub ((Set.toFinite _).union (Set.toFinite _))).trans
      (Set.ncard_union_le Gdel.edgeSet B)
  dsimp only [Gdel] at hcomp_eq hcard_le hncard_le
  change χ.parts.card ≤ B.ncard + 1
  omega

/-- A finite collection `C` of characters *defines* `(T, leaf)` if every character in `C` is convex
on `(T, leaf)` and every finite phylogenetic `X`-tree on which all characters in `C` are convex
is `X`-tree isomorphic to `(T, leaf)`. -/
def DefinesByCharacters [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V)
    (C : Finset (Finpartition (Finset.univ : Finset X))) : Prop :=
  (∀ χ ∈ C, T.IsConvexCharacter leaf χ) ∧
    ∀ {V' : Type} [Finite V'] {T' : SimpleGraph V'} {leaf' : X ↪ V'},
      T'.IsPhylogeneticXTree leaf' → (∀ χ ∈ C, T'.IsConvexCharacter leaf' χ) →
        Nonempty (XTreeIso T leaf T' leaf')

theorem definesByCharacters_def [Fintype X] [DecidableEq X]
    (T : SimpleGraph V) (leaf : X ↪ V)
    (C : Finset (Finpartition (Finset.univ : Finset X))) :
    T.DefinesByCharacters leaf C ↔
      (∀ χ ∈ C, T.IsConvexCharacter leaf χ) ∧
        ∀ {V' : Type} [Finite V'] {T' : SimpleGraph V'} {leaf' : X ↪ V'},
          T'.IsPhylogeneticXTree leaf' → (∀ χ ∈ C, T'.IsConvexCharacter leaf' χ) →
            Nonempty (XTreeIso T leaf T' leaf') :=
  Iff.rfl

/-- `XTreeIso` preserves `DefinesByCharacters`. -/
theorem XTreeIso.definesByCharacters_iff {V₁ V₂ : Type*} [Fintype X] [DecidableEq X]
    {T₁ : SimpleGraph V₁} {leaf₁ : X ↪ V₁} {T₂ : SimpleGraph V₂} {leaf₂ : X ↪ V₂}
    (e : XTreeIso T₁ leaf₁ T₂ leaf₂)
    {C : Finset (Finpartition (Finset.univ : Finset X))} :
    T₁.DefinesByCharacters leaf₁ C ↔ T₂.DefinesByCharacters leaf₂ C := by
  constructor
  · rintro ⟨hC, huniq⟩
    refine ⟨fun χ hχ ↦ (e.isConvexCharacter_iff).mp (hC χ hχ),
      fun {V'} _ {T'} {leaf'} hT' hC' ↦ ?_⟩
    obtain ⟨f⟩ := huniq hT' hC'
    exact ⟨e.symm.trans f⟩
  · rintro ⟨hC, huniq⟩
    refine ⟨fun χ hχ ↦ (e.isConvexCharacter_iff).mpr (hC χ hχ),
      fun {V'} _ {T'} {leaf'} hT' hC' ↦ ?_⟩
    obtain ⟨f⟩ := huniq hT' hC'
    exact ⟨e.trans f⟩

end Characters

/-! ### 3. Concrete Claw Witnesses -/

section ClawWitnesses

/-- Leaf embedding `Fin n ↪ Option (Fin n)` into `clawGraph n` sending `i` to `some i`. -/
def clawLeaf (n : ℕ) : Fin n ↪ Option (Fin n) where
  toFun := Option.some
  inj' := Option.some_injective _

@[simp]
theorem clawLeaf_apply (n : ℕ) (i : Fin n) : clawLeaf n i = some i := rfl

private theorem ncard_neighborSet_clawGraph_none (n : ℕ) :
    ((clawGraph n).neighborSet none).ncard = n := by
  have hcoe : ((clawGraph n).neighborFinset none : Set (Option (Fin n))) =
      (clawGraph n).neighborSet none :=
    (clawGraph n).coe_neighborFinset none
  rw [← hcoe, Set.ncard_coe_finset, card_neighborFinset_eq_degree, degree_clawGraph_none]

private theorem isPhylogeneticXTree_clawGraph_of_three_le {n : ℕ} (hn : 3 ≤ n) :
    (clawGraph n).IsPhylogeneticXTree (clawLeaf n) := by
  refine ⟨isTree_clawGraph n, fun v ↦ ?_, fun v hv ↦ ?_⟩
  · cases v with
    | none =>
      refine ⟨fun hterm ↦ ?_, fun ⟨i, hi⟩ ↦ (Option.some_ne_none i hi).elim⟩
      have h1 := hterm.ncard_neighborSet_eq_one
      rw [ncard_neighborSet_clawGraph_none] at h1
      omega
    | some i =>
      exact ⟨fun _ ↦ ⟨i, rfl⟩, fun _ ↦ isTerminalVertex_clawGraph_some n i⟩
  · cases v with
    | none =>
      rw [ncard_neighborSet_clawGraph_none]
      exact hn
    | some i =>
      exact (hv (isTerminalVertex_clawGraph_some n i)).elim

/-- Positive witness: `clawGraph 3` is a binary phylogenetic `Fin 3`-tree. -/
theorem isBinaryPhylogeneticXTree_clawGraph_three :
    (clawGraph 3).IsBinaryPhylogeneticXTree (clawLeaf 3) := by
  refine ⟨isPhylogeneticXTree_clawGraph_of_three_le (le_refl 3), fun v hv ↦ ?_⟩
  cases v with
  | none => exact ncard_neighborSet_clawGraph_none 3
  | some i => exact (hv (isTerminalVertex_clawGraph_some 3 i)).elim

/-- Positive witness: `clawGraph 4` is a phylogenetic `Fin 4`-tree. -/
theorem isPhylogeneticXTree_clawGraph_four :
    (clawGraph 4).IsPhylogeneticXTree (clawLeaf 4) :=
  isPhylogeneticXTree_clawGraph_of_three_le (by omega)

/-- Negative witness: `clawGraph 4` is not a binary phylogenetic `Fin 4`-tree because its
center vertex has degree `4 ≠ 3`. -/
theorem not_isBinaryPhylogeneticXTree_clawGraph_four :
    ¬(clawGraph 4).IsBinaryPhylogeneticXTree (clawLeaf 4) := by
  intro hbin
  have hnt : ¬(clawGraph 4).IsTerminalVertex none := by
    intro hterm
    have h1 := hterm.ncard_neighborSet_eq_one
    rw [ncard_neighborSet_clawGraph_none] at h1
    omega
  have h3 := hbin.ncard_neighborSet_eq_three_of_not_terminal none hnt
  rw [ncard_neighborSet_clawGraph_none] at h3
  omega

end ClawWitnesses

end SimpleGraph
