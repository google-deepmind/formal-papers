module

public import PaperLib.Combinatorics.RecursiveTree.OrderedTree
public import PaperLib.Combinatorics.RecursiveTree.TrapezoidalWord

/-!
# Plane Oriented Recursive Trees and Hwang's Bijection with Trapezoidal Words

A **plane oriented recursive tree (PORT)** on `n` vertices (also called a heap-ordered plane tree)
is a rooted ordered tree `t : OrderedTree ℕ` whose vertex labels form a permutation of
`{1, …, n}` and increase strictly along every path from the root to the leaves
(`OrderedTree.IsPlaneOrientedRecursiveTree`).

Attaching a new leaf labelled `n + 2` into any of the `2 * n + 1` depth-first pre-order contour
slots of a PORT on `n + 1` vertices yields a bijection
`portStepEquiv n : PlaneOrientedRecursiveTree (n + 1) × Finset.Icc 1 (2 * n + 1) ≃`
`PlaneOrientedRecursiveTree (n + 2)` whose inverse extracts the unique maximal leaf `n + 2`.
Iterating this decomposition yields Hwang's computable bijection
`portEquivTrapezoidalWord n : PlaneOrientedRecursiveTree (n + 1) ≃ TrapezoidalWord n` and the
odd double-factorial enumeration
`Fintype.card (PlaneOrientedRecursiveTree (n + 1)) = (2 * n - 1)‼`.

## Main declarations

- `OrderedTree.IsPlaneOrientedRecursiveTree`,
  `OrderedTree.isPlaneOrientedRecursiveTree_iff`,
  `OrderedTree.instDecidableIsPlaneOrientedRecursiveTree`: predicate characterizing PORTs on `n`
  vertices, together with structural consequences (`nodeCount_eq`, `mem_preOrderLabels_iff`,
  `label_eq_one`, `slotCount_eq`, `insertAtSlot`, `findAndRemoveLeaf_max`) and nontrivial
  positive/negative witnesses (`exists_isPlaneOrientedRecursiveTree`,
  `exists_not_isPlaneOrientedRecursiveTree`).
- `PlaneOrientedRecursiveTree`: bundled subtype
  `{t : OrderedTree ℕ // t.IsPlaneOrientedRecursiveTree n}` equipped with `DecidableEq`, `ext`,
  `IsEmpty` for `0`, `Unique` for `1` and `2`, `Nontrivial` for `n + 3`, and `Fintype`.
- `PlaneOrientedRecursiveTree.insertLeaf`, `PlaneOrientedRecursiveTree.removeMaxLeaf`,
  `portStepEquiv`: computable maximal-leaf insertion/extraction and the inductive step bijection.
- `portEquivTrapezoidalWord`, `card_planeOrientedRecursiveTree_zero`,
  `card_planeOrientedRecursiveTree_succ`, `card_planeOrientedRecursiveTree`: Hwang's computable
  bijection with trapezoidal words and odd double-factorial enumeration.
-/

@[expose] public section

open scoped Nat

/-! ### 1. Plane Oriented Recursive Tree Predicate -/

namespace OrderedTree

/-- Predicate asserting that `t : OrderedTree ℕ` is a **plane oriented recursive tree (PORT)** on
`n` vertices: it is heap-ordered and its pre-order label list is a permutation of `1, …, n`. -/
def IsPlaneOrientedRecursiveTree (n : ℕ) (t : OrderedTree ℕ) : Prop :=
  t.IsHeapOrdered ∧ t.preOrderLabels.Perm (List.range' 1 n)

/-- Characterization of `OrderedTree.IsPlaneOrientedRecursiveTree` as heap ordering together with
label set `{1, …, n}` (without repetitions). -/
@[simp, grind =]
theorem isPlaneOrientedRecursiveTree_iff (n : ℕ) (t : OrderedTree ℕ) :
    t.IsPlaneOrientedRecursiveTree n ↔
      t.IsHeapOrdered ∧ t.preOrderLabels.Perm (List.range' 1 n) :=
  Iff.rfl

/-- Computable decidability of `OrderedTree.IsPlaneOrientedRecursiveTree`. -/
instance instDecidableIsPlaneOrientedRecursiveTree (n : ℕ) (t : OrderedTree ℕ) :
    Decidable (t.IsPlaneOrientedRecursiveTree n) :=
  inferInstanceAs (Decidable (t.IsHeapOrdered ∧ t.preOrderLabels.Perm (List.range' 1 n)))

/-- Every PORT is heap-ordered. -/
theorem IsPlaneOrientedRecursiveTree.isHeapOrdered {n : ℕ} {t : OrderedTree ℕ}
    (h : t.IsPlaneOrientedRecursiveTree n) : t.IsHeapOrdered :=
  h.1

/-- The pre-order label list of a PORT on `n` vertices is a permutation of `List.range' 1 n`. -/
theorem IsPlaneOrientedRecursiveTree.preOrderLabels_perm {n : ℕ} {t : OrderedTree ℕ}
    (h : t.IsPlaneOrientedRecursiveTree n) : t.preOrderLabels.Perm (List.range' 1 n) :=
  h.2

/-- A PORT has pairwise distinct vertex labels. -/
theorem IsPlaneOrientedRecursiveTree.nodup_preOrderLabels {n : ℕ} {t : OrderedTree ℕ}
    (h : t.IsPlaneOrientedRecursiveTree n) : t.preOrderLabels.Nodup :=
  h.2.nodup_iff.mpr List.nodup_range'

/-- A PORT on `n` vertices has vertex count `n`. -/
theorem IsPlaneOrientedRecursiveTree.nodeCount_eq {n : ℕ} {t : OrderedTree ℕ}
    (h : t.IsPlaneOrientedRecursiveTree n) : t.nodeCount = n := by
  rw [← t.length_preOrderLabels, h.2.length_eq, List.length_range']

/-- A PORT on `n` vertices necessarily satisfies `1 ≤ n`. -/
theorem IsPlaneOrientedRecursiveTree.one_le {n : ℕ} {t : OrderedTree ℕ}
    (h : t.IsPlaneOrientedRecursiveTree n) : 1 ≤ n := by
  rw [← h.nodeCount_eq]
  exact t.one_le_nodeCount

/-- No ordered tree is a PORT on `0` vertices. -/
theorem not_isPlaneOrientedRecursiveTree_zero (t : OrderedTree ℕ) :
    ¬ t.IsPlaneOrientedRecursiveTree 0 :=
  fun h ↦ by have := h.one_le; omega

/-- A label `x : ℕ` appears in a PORT on `n` vertices iff `1 ≤ x ≤ n`. -/
theorem IsPlaneOrientedRecursiveTree.mem_preOrderLabels_iff {n : ℕ} {t : OrderedTree ℕ}
    (h : t.IsPlaneOrientedRecursiveTree n) {x : ℕ} :
    x ∈ t.preOrderLabels ↔ 1 ≤ x ∧ x ≤ n := by
  rw [h.2.mem_iff, List.mem_range'_1]
  omega

/-- The root label of any PORT is `1`. -/
theorem IsPlaneOrientedRecursiveTree.label_eq_one {n : ℕ} {t : OrderedTree ℕ}
    (h : t.IsPlaneOrientedRecursiveTree n) : t.label = 1 := by
  have h1 : 1 ≤ t.label := (h.mem_preOrderLabels_iff.mp t.label_mem_preOrderLabels).1
  have hmem1 : 1 ∈ t.preOrderLabels := h.mem_preOrderLabels_iff.mpr ⟨le_rfl, h.one_le⟩
  have h2 : t.label ≤ 1 := label_le_of_isHeapOrdered h.1 1 hmem1
  omega

/-- A PORT on `n` vertices has `2 * n - 1` contour insertion slots. -/
theorem IsPlaneOrientedRecursiveTree.slotCount_eq {n : ℕ} {t : OrderedTree ℕ}
    (h : t.IsPlaneOrientedRecursiveTree n) : t.slotCount = 2 * n - 1 := by
  rw [slotCount_def, h.nodeCount_eq]

private theorem range'_one_succ_perm (n : ℕ) :
    (List.range' 1 (n + 1)).Perm ((n + 1) :: List.range' 1 n) := by
  rw [List.range'_concat, Nat.one_mul, Nat.add_comm 1 n]
  exact List.perm_append_singleton (n + 1) (List.range' 1 n)

/-- Inserting a new leaf labelled `n + 1` at any contour slot `pos` of a PORT on `n` vertices
produces a PORT on `n + 1` vertices. -/
theorem IsPlaneOrientedRecursiveTree.insertAtSlot {n : ℕ} {t : OrderedTree ℕ}
    (h : t.IsPlaneOrientedRecursiveTree n) (pos : ℕ) :
    (t.insertAtSlot pos (n + 1)).IsPlaneOrientedRecursiveTree (n + 1) := by
  refine ⟨?_, ?_⟩
  · refine isHeapOrdered_insertAtSlot h.1 fun y hy ↦ ?_
    have := h.mem_preOrderLabels_iff.mp hy
    omega
  · exact (t.preOrderLabels_insertAtSlot_perm pos (n + 1)).trans
      ((h.2.cons (n + 1)).trans (range'_one_succ_perm n).symm)

/-- Whenever `findAndRemoveLeaf (n + 2)` succeeds on a PORT on `n + 2` vertices, the resulting tree
`t'` is a PORT on `n + 1` vertices, the returned slot `pos` satisfies `1 ≤ pos ≤ 2 * n + 1`, and
reinserting `n + 2` at slot `pos` recovers `t`. -/
theorem IsPlaneOrientedRecursiveTree.of_findAndRemoveLeaf_max {n : ℕ} {t t' : OrderedTree ℕ}
    {pos : ℕ} (h : t.IsPlaneOrientedRecursiveTree (n + 2))
    (hrem : t.findAndRemoveLeaf (n + 2) = some (t', pos)) :
    t'.IsPlaneOrientedRecursiveTree (n + 1) ∧
      1 ≤ pos ∧ pos ≤ 2 * n + 1 ∧ t'.insertAtSlot pos (n + 2) = t := by
  obtain ⟨h1, h2, hins⟩ := insertAtSlot_of_findAndRemoveLeaf hrem
  have ht'_heap : t'.IsHeapOrdered := isHeapOrdered_of_findAndRemoveLeaf h.1 hrem
  have ht'_perm : t'.preOrderLabels.Perm (List.range' 1 (n + 1)) := by
    have hcons : ((n + 2) :: t'.preOrderLabels).Perm ((n + 2) :: List.range' 1 (n + 1)) :=
      (preOrderLabels_perm_of_findAndRemoveLeaf hrem).symm.trans
        (h.2.trans (range'_one_succ_perm (n + 1)))
    exact hcons.cons_inv
  have ht' : t'.IsPlaneOrientedRecursiveTree (n + 1) := ⟨ht'_heap, ht'_perm⟩
  have hslot : t'.slotCount = 2 * n + 1 := by
    rw [ht'.slotCount_eq]
    omega
  exact ⟨ht', h1, hslot ▸ h2, hins⟩

/-- Extracting the unique maximal leaf `n + 2` from a PORT on `n + 2` vertices yields a PORT `t'`
on `n + 1` vertices and a contour slot `pos ∈ [1, 2 * n + 1]` such that
`t'.insertAtSlot pos (n + 2) = t`. -/
theorem IsPlaneOrientedRecursiveTree.findAndRemoveLeaf_max {n : ℕ} {t : OrderedTree ℕ}
    (h : t.IsPlaneOrientedRecursiveTree (n + 2)) :
    ∃ t' pos, t.findAndRemoveLeaf (n + 2) = some (t', pos) ∧
      t'.IsPlaneOrientedRecursiveTree (n + 1) ∧
      1 ≤ pos ∧ pos ≤ 2 * n + 1 ∧ t'.insertAtSlot pos (n + 2) = t := by
  have hx_mem : n + 2 ∈ t.preOrderLabels := h.mem_preOrderLabels_iff.mpr ⟨by omega, le_rfl⟩
  have hx_ne : n + 2 ≠ t.label := by
    rw [h.label_eq_one]
    omega
  have hx_max : ∀ y ∈ t.preOrderLabels, y ≤ n + 2 :=
    fun y hy ↦ (h.mem_preOrderLabels_iff.mp hy).2
  obtain ⟨t', pos, hrem, _⟩ := exists_findAndRemoveLeaf_of_isHeapOrdered h.1 hx_mem hx_ne hx_max
  exact ⟨t', pos, hrem, h.of_findAndRemoveLeaf_max hrem⟩

/-- Characterization of PORTs on `1` vertex: the unique tree is `OrderedTree.node 1 []`. -/
theorem isPlaneOrientedRecursiveTree_one_iff (t : OrderedTree ℕ) :
    t.IsPlaneOrientedRecursiveTree 1 ↔ t = node 1 [] := by
  constructor
  · intro h
    have hl : t.label = 1 := h.label_eq_one
    have hc : t.children = [] := (t.nodeCount_eq_one_iff).mp h.nodeCount_eq
    exact ext hl hc
  · rintro rfl
    decide

/-- Characterization of PORTs on `2` vertices: the unique tree is
`OrderedTree.node 1 [OrderedTree.node 2 []]`. -/
theorem isPlaneOrientedRecursiveTree_two_iff (t : OrderedTree ℕ) :
    t.IsPlaneOrientedRecursiveTree 2 ↔ t = node 1 [node 2 []] := by
  constructor
  · intro h
    obtain ⟨t', pos, _, ht', h1, h2, hins⟩ := h.findAndRemoveLeaf_max
    have ht'1 : t' = node 1 [] := (isPlaneOrientedRecursiveTree_one_iff t').mp ht'
    have hpos : pos = 1 := by omega
    subst ht'1 hpos
    exact hins.symm
  · rintro rfl
    decide

/-- Positive non-vacuity witness on `OrderedTree ℕ`: for every `n ≥ 1`, there exists a PORT on
`n` vertices. -/
theorem exists_isPlaneOrientedRecursiveTree {n : ℕ} (hn : 1 ≤ n) :
    ∃ t : OrderedTree ℕ, t.IsPlaneOrientedRecursiveTree n := by
  induction n with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => exact ⟨node 1 [], by decide⟩
    | succ m =>
      obtain ⟨t, ht⟩ := ih (by omega)
      exact ⟨t.insertAtSlot 1 (m + 2), ht.insertAtSlot 1⟩

/-- Negative separation witness on `OrderedTree ℕ`: for every `n : ℕ`, the tree
`OrderedTree.node 0 []` is not a PORT on `n` vertices. -/
theorem exists_not_isPlaneOrientedRecursiveTree (n : ℕ) :
    ∃ t : OrderedTree ℕ, ¬ t.IsPlaneOrientedRecursiveTree n := by
  refine ⟨node 0 [], fun h ↦ ?_⟩
  have hl := h.label_eq_one
  simp at hl

end OrderedTree

/-! ### 2. Bundled Plane Oriented Recursive Trees -/

/-- The type of **plane oriented recursive trees (PORTs)** on `n` vertices, represented as the
subtype of ordered trees `t : OrderedTree ℕ` satisfying `t.IsPlaneOrientedRecursiveTree n`. -/
def PlaneOrientedRecursiveTree (n : ℕ) : Type :=
  {t : OrderedTree ℕ // t.IsPlaneOrientedRecursiveTree n}

namespace PlaneOrientedRecursiveTree

/-- Construct a `PlaneOrientedRecursiveTree n` from an ordered tree `t` and a proof that it is a
PORT on `n` vertices. -/
def mk {n : ℕ} (t : OrderedTree ℕ) (ht : t.IsPlaneOrientedRecursiveTree n) :
    PlaneOrientedRecursiveTree n :=
  ⟨t, ht⟩

/-- Underlying ordered tree of a `PlaneOrientedRecursiveTree n`. -/
def val {n : ℕ} (T : PlaneOrientedRecursiveTree n) : OrderedTree ℕ :=
  Subtype.val T

@[simp, grind =]
theorem val_mk {n : ℕ} (t : OrderedTree ℕ) (ht : t.IsPlaneOrientedRecursiveTree n) :
    (mk t ht).val = t :=
  rfl

/-- Two PORTs on `n` vertices are equal iff their underlying ordered trees are equal. -/
@[ext]
theorem ext {n : ℕ} {T₁ T₂ : PlaneOrientedRecursiveTree n} (h : T₁.val = T₂.val) :
    T₁ = T₂ :=
  Subtype.ext h

/-- Computable decidable equality on `PlaneOrientedRecursiveTree n`. -/
instance instDecidableEq (n : ℕ) : DecidableEq (PlaneOrientedRecursiveTree n) :=
  inferInstanceAs (DecidableEq {t : OrderedTree ℕ // t.IsPlaneOrientedRecursiveTree n})

/-- The underlying ordered tree of a `PlaneOrientedRecursiveTree n` satisfies
`OrderedTree.IsPlaneOrientedRecursiveTree n`. -/
theorem isPORT {n : ℕ} (T : PlaneOrientedRecursiveTree n) :
    T.val.IsPlaneOrientedRecursiveTree n :=
  Subtype.property T

/-- The underlying ordered tree of a PORT is heap-ordered. -/
theorem isHeapOrdered {n : ℕ} (T : PlaneOrientedRecursiveTree n) : T.val.IsHeapOrdered :=
  T.isPORT.isHeapOrdered

/-- The underlying ordered tree of a PORT on `n` vertices has `nodeCount = n`. -/
@[simp, grind =]
theorem nodeCount_eq {n : ℕ} (T : PlaneOrientedRecursiveTree n) : T.val.nodeCount = n :=
  T.isPORT.nodeCount_eq

/-- The root label of any PORT is `1`. -/
@[simp, grind =]
theorem label_eq_one {n : ℕ} (T : PlaneOrientedRecursiveTree n) : T.val.label = 1 :=
  T.isPORT.label_eq_one

/-- The underlying ordered tree of a PORT on `n` vertices has `slotCount = 2 * n - 1`. -/
@[simp, grind =]
theorem slotCount_eq {n : ℕ} (T : PlaneOrientedRecursiveTree n) :
    T.val.slotCount = 2 * n - 1 :=
  T.isPORT.slotCount_eq

/-- There is no PORT on `0` vertices. -/
instance instIsEmptyZero : IsEmpty (PlaneOrientedRecursiveTree 0) :=
  ⟨fun T ↦ OrderedTree.not_isPlaneOrientedRecursiveTree_zero T.val T.isPORT⟩

/-- There is a unique PORT on `1` vertex, namely `.node 1 []`. -/
instance instUniqueOne : Unique (PlaneOrientedRecursiveTree 1) where
  default := mk (.node 1 []) (by decide)
  uniq T := ext ((OrderedTree.isPlaneOrientedRecursiveTree_one_iff T.val).mp T.isPORT)

/-- The underlying tree of the unique PORT on `1` vertex is `.node 1 []`. -/
@[simp, grind =]
theorem val_default_one : (default : PlaneOrientedRecursiveTree 1).val = .node 1 [] :=
  rfl

/-- There is a unique PORT on `2` vertices, namely `.node 1 [.node 2 []]`. -/
instance instUniqueTwo : Unique (PlaneOrientedRecursiveTree 2) where
  default := mk (.node 1 [.node 2 []]) (by decide)
  uniq T := ext ((OrderedTree.isPlaneOrientedRecursiveTree_two_iff T.val).mp T.isPORT)

/-- The underlying tree of the unique PORT on `2` vertices is `.node 1 [.node 2 []]`. -/
@[simp, grind =]
theorem val_default_two :
    (default : PlaneOrientedRecursiveTree 2).val = .node 1 [.node 2 []] :=
  rfl

/-- There are multiple distinct PORTs on `3` vertices, witnessed by
`.node 1 [.node 3 [], .node 2 []]` and `.node 1 [.node 2 [.node 3 []]]`. -/
instance instNontrivialThree : Nontrivial (PlaneOrientedRecursiveTree 3) :=
  ⟨⟨mk (.node 1 [.node 3 [], .node 2 []]) (by decide),
    mk (.node 1 [.node 2 [.node 3 []]]) (by decide), by decide⟩⟩

/-! ### 3. Inductive Leaf Insertion and Maximal-Leaf Extraction -/

/-- Attach a new leaf labelled `n + 2` at contour slot `pos ∈ Finset.Icc 1 (2 * n + 1)` of a PORT
on `n + 1` vertices, producing a PORT on `n + 2` vertices. -/
def insertLeaf {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1))
    (pos : Finset.Icc 1 (2 * n + 1)) : PlaneOrientedRecursiveTree (n + 2) :=
  mk (T.val.insertAtSlot pos.val (n + 2)) (T.isPORT.insertAtSlot pos.val)

@[simp, grind =]
theorem val_insertLeaf {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1))
    (pos : Finset.Icc 1 (2 * n + 1)) :
    (T.insertLeaf pos).val = T.val.insertAtSlot pos.val (n + 2) :=
  rfl

/-- Computably locate and remove the unique maximal leaf `n + 2` from a PORT on `n + 2` vertices,
returning the underlying PORT on `n + 1` vertices together with the contour slot
`pos ∈ Finset.Icc 1 (2 * n + 1)` where `n + 2` was attached. -/
def removeMaxLeaf {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 2)) :
    PlaneOrientedRecursiveTree (n + 1) × Finset.Icc 1 (2 * n + 1) :=
  have hsome : (T.val.findAndRemoveLeaf (n + 2)).isSome := by
    obtain ⟨t', pos, hrem, _⟩ := T.isPORT.findAndRemoveLeaf_max
    rw [hrem]
    rfl
  let p := (T.val.findAndRemoveLeaf (n + 2)).get hsome
  have hrem : T.val.findAndRemoveLeaf (n + 2) = some p := (Option.some_get hsome).symm
  have hspec := T.isPORT.of_findAndRemoveLeaf_max hrem
  (mk p.1 hspec.1, ⟨p.2, Finset.mem_Icc.mpr ⟨hspec.2.1, hspec.2.2.1⟩⟩)

/-- Extracting the maximal leaf `n + 2` after `insertLeaf` recovers `(T, pos)`. -/
@[simp, grind =]
theorem removeMaxLeaf_insertLeaf {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 1))
    (pos : Finset.Icc 1 (2 * n + 1)) :
    (T.insertLeaf pos).removeMaxLeaf = (T, pos) := by
  have h1 : 1 ≤ pos.val := (Finset.mem_Icc.mp pos.property).1
  have h2 : pos.val ≤ T.val.slotCount := by
    rw [T.slotCount_eq]
    have hle := (Finset.mem_Icc.mp pos.property).2
    omega
  have hx : n + 2 ∉ T.val.preOrderLabels := fun hmem ↦ by
    have hle := (T.isPORT.mem_preOrderLabels_iff.mp hmem).2
    omega
  have hrem : (T.insertLeaf pos).val.findAndRemoveLeaf (n + 2) = some (T.val, pos.val) :=
    OrderedTree.findAndRemoveLeaf_insertAtSlot h1 h2 hx
  have hsome : ((T.insertLeaf pos).val.findAndRemoveLeaf (n + 2)).isSome := by
    rw [hrem]
    rfl
  have hget : ((T.insertLeaf pos).val.findAndRemoveLeaf (n + 2)).get hsome = (T.val, pos.val) :=
    Option.some.inj (by rw [Option.some_get, hrem])
  refine Prod.ext (ext ?_) (Subtype.ext ?_)
  · exact congrArg Prod.fst hget
  · exact congrArg Prod.snd hget

/-- Reinserting the maximal leaf `n + 2` at the contour slot returned by `removeMaxLeaf` recovers
the original PORT `T`. -/
@[simp, grind =]
theorem insertLeaf_removeMaxLeaf {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 2)) :
    T.removeMaxLeaf.1.insertLeaf T.removeMaxLeaf.2 = T := by
  have hsome : (T.val.findAndRemoveLeaf (n + 2)).isSome := by
    obtain ⟨t', pos, hrem, _⟩ := T.isPORT.findAndRemoveLeaf_max
    rw [hrem]
    rfl
  have hrem : T.val.findAndRemoveLeaf (n + 2) =
      some ((T.val.findAndRemoveLeaf (n + 2)).get hsome) :=
    (Option.some_get hsome).symm
  exact ext (T.isPORT.of_findAndRemoveLeaf_max hrem).2.2.2

end PlaneOrientedRecursiveTree

/-! ### 4. Step Bijection, Hwang's Bijection, and Double-Factorial Enumeration -/

/-- Inductive step bijection between pairs `(T, pos)` of a PORT on `n + 1` vertices and a contour
slot `pos ∈ Finset.Icc 1 (2 * n + 1)` and PORTs on `n + 2` vertices. -/
def portStepEquiv (n : ℕ) :
    PlaneOrientedRecursiveTree (n + 1) × Finset.Icc 1 (2 * n + 1) ≃
      PlaneOrientedRecursiveTree (n + 2) where
  toFun p := p.1.insertLeaf p.2
  invFun T := T.removeMaxLeaf
  left_inv p := PlaneOrientedRecursiveTree.removeMaxLeaf_insertLeaf p.1 p.2
  right_inv T := PlaneOrientedRecursiveTree.insertLeaf_removeMaxLeaf T

@[simp, grind =]
theorem portStepEquiv_apply {n : ℕ}
    (p : PlaneOrientedRecursiveTree (n + 1) × Finset.Icc 1 (2 * n + 1)) :
    portStepEquiv n p = p.1.insertLeaf p.2 :=
  rfl

@[simp, grind =]
theorem portStepEquiv_symm_apply {n : ℕ} (T : PlaneOrientedRecursiveTree (n + 2)) :
    (portStepEquiv n).symm T = T.removeMaxLeaf :=
  rfl

/-- **Hwang's bijection** between plane oriented recursive trees on `n + 1` vertices and trapezoidal
words of length `n`, recursively recording the 1-indexed depth-first contour slot at which each
vertex `2, …, n + 1` is inserted. -/
def portEquivTrapezoidalWord : ∀ n : ℕ, PlaneOrientedRecursiveTree (n + 1) ≃ TrapezoidalWord n
  | 0 => Equiv.ofUnique (PlaneOrientedRecursiveTree 1) (TrapezoidalWord 0)
  | n + 1 =>
    (portStepEquiv n).symm.trans
      ((Equiv.prodCongr (portEquivTrapezoidalWord n) (Equiv.refl _)).trans
        (TrapezoidalWord.stepEquiv n).symm)

@[simp, grind =]
theorem portEquivTrapezoidalWord_zero (T : PlaneOrientedRecursiveTree 1) :
    portEquivTrapezoidalWord 0 T = default :=
  rfl

@[simp, grind =]
theorem portEquivTrapezoidalWord_symm_zero (w : TrapezoidalWord 0) :
    (portEquivTrapezoidalWord 0).symm w = (default : PlaneOrientedRecursiveTree 1) :=
  rfl

/-- Applying `portEquivTrapezoidalWord (n + 1)` to `T.insertLeaf pos` appends `pos` to the
trapezoidal word of `T`. -/
@[simp, grind =]
theorem portEquivTrapezoidalWord_succ_insertLeaf {n : ℕ}
    (T : PlaneOrientedRecursiveTree (n + 1)) (pos : Finset.Icc 1 (2 * n + 1)) :
    portEquivTrapezoidalWord (n + 1) (T.insertLeaf pos) =
      (portEquivTrapezoidalWord n T).snoc pos := by
  change (TrapezoidalWord.stepEquiv n).symm
      (portEquivTrapezoidalWord n (T.insertLeaf pos).removeMaxLeaf.1,
        (T.insertLeaf pos).removeMaxLeaf.2) =
    (portEquivTrapezoidalWord n T).snoc pos
  rw [PlaneOrientedRecursiveTree.removeMaxLeaf_insertLeaf, TrapezoidalWord.stepEquiv_symm_apply]

/-- Applying `(portEquivTrapezoidalWord (n + 1)).symm` to `w.snoc pos` attaches leaf `n + 2` at
contour slot `pos` to the PORT encoded by `w`. -/
@[simp, grind =]
theorem portEquivTrapezoidalWord_succ_symm_snoc {n : ℕ} (w : TrapezoidalWord n)
    (pos : Finset.Icc 1 (2 * n + 1)) :
    (portEquivTrapezoidalWord (n + 1)).symm (w.snoc pos) =
      ((portEquivTrapezoidalWord n).symm w).insertLeaf pos := by
  change ((portEquivTrapezoidalWord n).symm (w.snoc pos).init).insertLeaf (w.snoc pos).last =
    ((portEquivTrapezoidalWord n).symm w).insertLeaf pos
  rw [TrapezoidalWord.init_snoc, TrapezoidalWord.last_snoc]

/-- Computable `Fintype` instance on `PlaneOrientedRecursiveTree n`, empty for `n = 0` and
transported from `TrapezoidalWord k` along `(portEquivTrapezoidalWord k).symm` for `n = k + 1`. -/
instance PlaneOrientedRecursiveTree.instFintype :
    ∀ n : ℕ, Fintype (PlaneOrientedRecursiveTree n)
  | 0 => Fintype.ofIsEmpty
  | n + 1 => Fintype.ofEquiv (TrapezoidalWord n) (portEquivTrapezoidalWord n).symm

/-- There are `0` plane oriented recursive trees on `0` vertices. -/
theorem card_planeOrientedRecursiveTree_zero :
    Fintype.card (PlaneOrientedRecursiveTree 0) = 0 :=
  Fintype.card_eq_zero

/-- **Odd double-factorial enumeration of PORTs on `n + 1` vertices.** For every `n : ℕ`, the
number of plane oriented recursive trees on `n + 1` vertices is `(2 * n - 1)‼`. -/
theorem card_planeOrientedRecursiveTree_succ (n : ℕ) :
    Fintype.card (PlaneOrientedRecursiveTree (n + 1)) = (2 * n - 1)‼ := by
  rw [Fintype.card_congr (portEquivTrapezoidalWord n), card_trapezoidalWord]

/-- **Odd double-factorial enumeration of PORTs on `n ≥ 1` vertices.** For every `n ≥ 1`, the
number of plane oriented recursive trees on `n` vertices is `(2 * n - 3)‼`. -/
theorem card_planeOrientedRecursiveTree {n : ℕ} (hn : 1 ≤ n) :
    Fintype.card (PlaneOrientedRecursiveTree n) = (2 * n - 3)‼ := by
  cases n with
  | zero => omega
  | succ k =>
    have hsub : 2 * (k + 1) - 3 = 2 * k - 1 := by omega
    rw [card_planeOrientedRecursiveTree_succ, hsub]

end
