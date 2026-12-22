module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Data.Fintype.Prod

import Mathlib.Algebra.Order.Group.Abs

/-!
# Planar Dyadic Quadtrees, Morton Z-Order Indexing, and Multiscale Interaction Lists

Combinatorial and index-theoretic foundations for planar uniform dyadic quadtrees (`Box l` at
refinement level `l`), Morton Z-order bit-interleaving (`mortonEquiv` and `globalMortonIdx`),
Moore near-field and far-field neighborhoods (`nearField`, `farField`), and multiscale fast
multipole interaction lists (`interactionList`):

1. **Planar dyadic quadtree boxes (`PaperLib.Quadtree.Box`)**:
   - Coordinate grid `Box l` (`row, col : Fin (2 ^ l)`), canonical product equivalence
     `equivProd l : Box l ≃ Fin (2 ^ l) × Fin (2 ^ l)`, `Fintype.card (Box l) = 4 ^ l`, unique
     coarse root `root : Box 0`, and canonical corner `origin l : Box l`.
   - Dyadic `parent`, quadrant `child` (`q : Fin 4` with `row` offset `q % 2` and `col` offset
     `q / 2`), and `localDigit`, satisfying `parent_child`, `child_parent_localDigit`,
     `child_injective`, `card_childrenFinset = 4`, and `biUnion_univ_childrenFinset`.
2. **Morton Z-order bit-interleaving and cross-level indexing**:
   - Bundled bijection `mortonEquiv l : Box l ≃ Fin (4 ^ l)` with quadrant recursion
     `4 * p + q`, division/modulo projections, and exact bit-interleaving
     (`testBit_mortonEquiv_even`, `testBit_mortonEquiv_odd`).
   - Cross-level offset `levelOffset l = (4 ^ l - 4) / 3` and global Z-curve index
     `globalMortonIdx`, satisfying `globalMortonIdx (b.child q) = 4 * globalMortonIdx b + 4 + q`,
     parent recovery `(globalMortonIdx c - 4) / 4 = globalMortonIdx c.parent` on `Box (l + 2)`,
     level-wise injectivity, and strict cross-level monotonicity for `1 ≤ l₁ < l₂`.
3. **Moore neighborhoods, multiscale far-field partition, and sharp cardinality bounds**:
   - `L^∞` adjacency `IsNeighbor`, `nearField`, `farField`, and `interactionList`, with symmetry,
     parent preservation `IsNeighbor.parent`, and the disjoint multiscale partition
     `farField b = interactionList b ∪ (farField b.parent).biUnion childrenFinset`.
   - Sharp 1D interval neighborhood cardinalities (`coordNear`) and 2D product factorization
     `card_nearField_eq_mul`, yielding `4 ≤ (nearField b).card ≤ 9` for `1 ≤ l`,
     `interactionList b = farField b` with `7 ≤ (interactionList b).card ≤ 12` on `Box 2`, and the
     sharp universal bound `(interactionList b).card ≤ 27` across all levels `l + 1` (attained
     whenever `b.parent` is interior, in particular at `(2, 2) : Box 3` and `(4, 4) : Box 3`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `PaperLib.Quadtree.Box`, `PaperLib.Quadtree.equivProd`, `PaperLib.Quadtree.card_box`,
  `PaperLib.Quadtree.origin`, `PaperLib.Quadtree.root`, `PaperLib.Quadtree.Box.parent`,
  `PaperLib.Quadtree.Box.child`, `PaperLib.Quadtree.Box.localDigit`,
  `PaperLib.Quadtree.parent_child`, `PaperLib.Quadtree.child_parent_localDigit`,
  `PaperLib.Quadtree.child_injective`, `PaperLib.Quadtree.Box.childrenFinset`,
  `PaperLib.Quadtree.card_childrenFinset`, `PaperLib.Quadtree.mem_childrenFinset`,
  `PaperLib.Quadtree.disjoint_childrenFinset`, `PaperLib.Quadtree.biUnion_univ_childrenFinset`,
  `PaperLib.Quadtree.mortonEquiv`, `PaperLib.Quadtree.mortonEquiv_child`,
  `PaperLib.Quadtree.mortonEquiv_symm_child`, `PaperLib.Quadtree.testBit_mortonEquiv_even`,
  `PaperLib.Quadtree.testBit_mortonEquiv_odd`, `PaperLib.Quadtree.levelOffset`,
  `PaperLib.Quadtree.levelOffset_succ_eq_add_pow`,
  `PaperLib.Quadtree.levelOffset_succ_eq_four_mul_add_four`, `PaperLib.Quadtree.globalMortonIdx`,
  `PaperLib.Quadtree.globalMortonIdx_child`,
  `PaperLib.Quadtree.globalMortonIdx_sub_four_div_four`,
  `PaperLib.Quadtree.globalMortonIdx_injective`,
  `PaperLib.Quadtree.globalMortonIdx_lt_of_level_lt`, `PaperLib.Quadtree.IsNeighbor`,
  `PaperLib.Quadtree.IsNeighbor.parent`, `PaperLib.Quadtree.nearField`,
  `PaperLib.Quadtree.farField`, `PaperLib.Quadtree.coordNear`,
  `PaperLib.Quadtree.card_nearField_eq_mul`, `PaperLib.Quadtree.four_le_card_nearField`,
  `PaperLib.Quadtree.card_nearField_le_nine`, `PaperLib.Quadtree.card_nearField_corner`,
  `PaperLib.Quadtree.card_nearField_interior`, `PaperLib.Quadtree.interactionList`,
  `PaperLib.Quadtree.interactionList_eq_filter_farField`,
  `PaperLib.Quadtree.interactionList_eq_sdiff_nearField`,
  `PaperLib.Quadtree.disjoint_interactionList_biUnion_farField_parent`,
  `PaperLib.Quadtree.farField_eq_union_interactionList`,
  `PaperLib.Quadtree.interactionList_box_two`,
  `PaperLib.Quadtree.seven_le_card_interactionList_box_two`,
  `PaperLib.Quadtree.card_interactionList_box_two_le_twelve`,
  `PaperLib.Quadtree.card_interactionList_add_card_nearField`,
  `PaperLib.Quadtree.card_interactionList_le_twenty_seven`,
  `PaperLib.Quadtree.card_interactionList_of_parent_interior`,
  `PaperLib.Quadtree.card_interactionList_box_three_two_two`.

## References

* Guannan Hu, Sarah L. Dance, *Efficient computation of matrix-vector products with full
  observation weighting matrices in data assimilation*, arXiv:2109.02091 (2021) (source licensed
  under CC BY 4.0).
-/

public section

namespace PaperLib.Quadtree

/-! ### 1. Planar dyadic quadtree boxes, parent, and four children -/

/-- A planar dyadic quadtree box at refinement level `l`, indexed by vertical (`row`) and
horizontal (`col`) coordinates in `Fin (2 ^ l)`. -/
@[ext]
structure Box (l : ℕ) where
  /-- Vertical grid index in `0 .. 2 ^ l - 1`. -/
  row : Fin (2 ^ l)
  /-- Horizontal grid index in `0 .. 2 ^ l - 1`. -/
  col : Fin (2 ^ l)
  deriving DecidableEq

/-- Canonical bijection between `Box l` and the coordinate product `Fin (2 ^ l) × Fin (2 ^ l)`. -/
def equivProd (l : ℕ) : Box l ≃ Fin (2 ^ l) × Fin (2 ^ l) where
  toFun b := (b.row, b.col)
  invFun p := ⟨p.1, p.2⟩
  left_inv b := by cases b; rfl
  right_inv p := by cases p; rfl

@[simp, grind =] theorem equivProd_apply {l : ℕ} (b : Box l) :
    equivProd l b = (b.row, b.col) := by rfl

@[simp, grind =] theorem equivProd_symm_apply {l : ℕ} (p : Fin (2 ^ l) × Fin (2 ^ l)) :
    (equivProd l).symm p = ⟨p.1, p.2⟩ := by rfl

/-- Finite enumeration of all `4 ^ l` dyadic quadtree boxes at level `l`. -/
instance instFintypeBox (l : ℕ) : Fintype (Box l) :=
  Fintype.ofEquiv (Fin (2 ^ l) × Fin (2 ^ l)) (equivProd l).symm

/-- Level `l` of the planar dyadic quadtree contains `4 ^ l` boxes. -/
@[simp, grind =] theorem card_box (l : ℕ) : Fintype.card (Box l) = 4 ^ l := by
  rw [Fintype.card_congr (equivProd l), Fintype.card_prod, Fintype.card_fin]
  exact (Nat.mul_pow 2 2 l).symm

/-- The `(0, 0)` corner box at refinement level `l`. -/
def origin (l : ℕ) : Box l := ⟨⟨0, Nat.two_pow_pos l⟩, ⟨0, Nat.two_pow_pos l⟩⟩

/-- Definitional expansion of `PaperLib.Quadtree.origin`. -/
theorem origin_def (l : ℕ) : origin l = ⟨⟨0, Nat.two_pow_pos l⟩, ⟨0, Nat.two_pow_pos l⟩⟩ := by rfl

@[simp, grind =] theorem row_origin (l : ℕ) : (origin l).row.val = 0 := by rfl

@[simp, grind =] theorem col_origin (l : ℕ) : (origin l).col.val = 0 := by rfl

/-- Default inhabitant of `Box l` given by `origin l`. -/
instance instInhabitedBox (l : ℕ) : Inhabited (Box l) := ⟨origin l⟩

/-- Every quadtree refinement level `Box l` is nonempty. -/
instance instNonemptyBox (l : ℕ) : Nonempty (Box l) := ⟨origin l⟩

/-- The root box at level `0` covering the entire domain. -/
def root : Box 0 := origin 0

/-- Definitional expansion of `PaperLib.Quadtree.root`. -/
theorem root_def : root = origin 0 := by rfl

@[grind =] theorem row_root : root.row.val = 0 := by rfl

@[grind =] theorem col_root : root.col.val = 0 := by rfl

/-- Level `0` of the quadtree consists of the unique `root` box. -/
instance instUniqueBoxZero : Unique (Box 0) where
  default := root
  uniq b := by ext <;> [have := b.row.isLt; have := b.col.isLt] <;> omega

/-- Every box at level `0` equals `root`. -/
theorem eq_root (b : Box 0) : b = root := Subsingleton.elim b root

namespace Box

/-- The parent box at level `l` containing `b : Box (l + 1)`, obtained by halving both grid
coordinates. -/
def parent {l : ℕ} (b : Box (l + 1)) : Box l where
  row := ⟨b.row.val / 2, by have := b.row.isLt; have := Nat.pow_succ 2 l; omega⟩
  col := ⟨b.col.val / 2, by have := b.col.isLt; have := Nat.pow_succ 2 l; omega⟩

/-- The `q`-th child (`q : Fin 4`) of `b : Box l` at level `l + 1` in Morton Z-order:
`q % 2` gives the vertical sub-cell offset and `q / 2` gives the horizontal sub-cell offset. -/
def child {l : ℕ} (b : Box l) (q : Fin 4) : Box (l + 1) where
  row := ⟨2 * b.row.val + q.val % 2,
    by have := b.row.isLt; have := q.isLt; have := Nat.pow_succ 2 l; omega⟩
  col := ⟨2 * b.col.val + q.val / 2,
    by have := b.col.isLt; have := q.isLt; have := Nat.pow_succ 2 l; omega⟩

/-- Local Morton quadrant digit `0 .. 3` of `c : Box (l + 1)` within its parent box, given by
`(c.row % 2) + 2 * (c.col % 2)`. -/
def localDigit {l : ℕ} (c : Box (l + 1)) : Fin 4 :=
  ⟨c.row.val % 2 + 2 * (c.col.val % 2), by omega⟩

/-- The finite set of four child boxes of `b : Box l` at level `l + 1`. -/
def childrenFinset {l : ℕ} (b : Box l) : Finset (Box (l + 1)) := Finset.univ.image b.child

end Box

export Box (parent child localDigit childrenFinset)

/-- Definitional expansion of `PaperLib.Quadtree.Box.parent`. -/
theorem parent_def {l : ℕ} (b : Box (l + 1)) :
    b.parent = ⟨⟨b.row.val / 2, by have := b.row.isLt; have := Nat.pow_succ 2 l; omega⟩,
      ⟨b.col.val / 2, by have := b.col.isLt; have := Nat.pow_succ 2 l; omega⟩⟩ := by rfl

@[simp, grind =] theorem row_parent {l : ℕ} (b : Box (l + 1)) :
    b.parent.row.val = b.row.val / 2 := by rfl

@[simp, grind =] theorem col_parent {l : ℕ} (b : Box (l + 1)) :
    b.parent.col.val = b.col.val / 2 := by rfl

/-- Definitional expansion of `PaperLib.Quadtree.Box.child`. -/
theorem child_def {l : ℕ} (b : Box l) (q : Fin 4) :
    b.child q = ⟨⟨2 * b.row.val + q.val % 2,
        by have := b.row.isLt; have := q.isLt; have := Nat.pow_succ 2 l; omega⟩,
      ⟨2 * b.col.val + q.val / 2,
        by have := b.col.isLt; have := q.isLt; have := Nat.pow_succ 2 l; omega⟩⟩ := by rfl

@[simp, grind =] theorem row_child {l : ℕ} (b : Box l) (q : Fin 4) :
    (b.child q).row.val = 2 * b.row.val + q.val % 2 := by rfl

@[simp, grind =] theorem col_child {l : ℕ} (b : Box l) (q : Fin 4) :
    (b.child q).col.val = 2 * b.col.val + q.val / 2 := by rfl

/-- Definitional expansion of `PaperLib.Quadtree.Box.localDigit`. -/
theorem localDigit_def {l : ℕ} (c : Box (l + 1)) :
    c.localDigit = ⟨c.row.val % 2 + 2 * (c.col.val % 2), by omega⟩ := by rfl

@[simp, grind =] theorem val_localDigit {l : ℕ} (c : Box (l + 1)) :
    c.localDigit.val = c.row.val % 2 + 2 * (c.col.val % 2) := by rfl

/-- Every child of `b` has `b` as its parent. -/
@[simp, grind =] theorem parent_child {l : ℕ} (b : Box l) (q : Fin 4) :
    (b.child q).parent = b := by ext <;> simp <;> omega

@[simp, grind =] theorem localDigit_child {l : ℕ} (b : Box l) (q : Fin 4) :
    (b.child q).localDigit = q := by ext; have := q.isLt; simp; omega

/-- Every box at level `l + 1` is reconstructed uniquely from its parent and local Morton digit. -/
@[simp, grind =] theorem child_parent_localDigit {l : ℕ} (c : Box (l + 1)) :
    c.parent.child c.localDigit = c := by ext <;> simp <;> omega

@[simp, grind =] theorem child_eq_child_iff {l : ℕ} {b₁ b₂ : Box l} {q₁ q₂ : Fin 4} :
    b₁.child q₁ = b₂.child q₂ ↔ b₁ = b₂ ∧ q₁ = q₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hb, hq⟩ ↦ hb ▸ hq ▸ rfl⟩
  have hp : (b₁.child q₁).parent = (b₂.child q₂).parent := congrArg parent h
  have hq : (b₁.child q₁).localDigit = (b₂.child q₂).localDigit := congrArg localDigit h
  simpa using And.intro hp hq

/-- Quadrant subdivision `child b : Fin 4 → Box (l + 1)` is injective for every box `b`. -/
theorem child_injective {l : ℕ} (b : Box l) : Function.Injective b.child :=
  fun _ _ h ↦ (child_eq_child_iff.mp h).2

/-- Definitional expansion of `PaperLib.Quadtree.Box.childrenFinset`. -/
theorem childrenFinset_def {l : ℕ} (b : Box l) :
    b.childrenFinset = Finset.univ.image b.child := by rfl

/-- Every quadtree box has `4` children at the next refinement level. -/
@[simp, grind =] theorem card_childrenFinset {l : ℕ} (b : Box l) : b.childrenFinset.card = 4 := by
  rw [childrenFinset_def, Finset.card_image_of_injective _ (child_injective b),
    Finset.card_univ, Fintype.card_fin]

/-- A box `c : Box (l + 1)` belongs to `b.childrenFinset` if and only if `c.parent = b`. -/
@[simp, grind =] theorem mem_childrenFinset {l : ℕ} {b : Box l} {c : Box (l + 1)} :
    c ∈ b.childrenFinset ↔ c.parent = b := by
  rw [childrenFinset_def, Finset.mem_image]
  exact ⟨fun ⟨q, _, hq⟩ ↦ hq ▸ parent_child b q,
    fun h ↦ ⟨c.localDigit, Finset.mem_univ _, by rw [← h, child_parent_localDigit]⟩⟩

/-- Each quadrant child `b.child q` belongs to `b.childrenFinset`. -/
theorem child_mem_childrenFinset {l : ℕ} (b : Box l) (q : Fin 4) :
    b.child q ∈ b.childrenFinset := by simp

/-- Distinct boxes at level `l` have disjoint child sets at level `l + 1`. -/
theorem disjoint_childrenFinset {l : ℕ} {b₁ b₂ : Box l} (h : b₁ ≠ b₂) :
    Disjoint b₁.childrenFinset b₂.childrenFinset := by
  rw [Finset.disjoint_left]
  exact fun _ hc₁ hc₂ ↦ h ((mem_childrenFinset.mp hc₁).symm.trans (mem_childrenFinset.mp hc₂))

/-- The family `childrenFinset` is pairwise disjoint across any set of boxes at level `l`. -/
theorem pairwiseDisjoint_childrenFinset {l : ℕ} (s : Set (Box l)) :
    s.PairwiseDisjoint (childrenFinset (l := l)) :=
  fun _ _ _ _ hne ↦ disjoint_childrenFinset hne

/-- A box `c : Box (l + 1)` belongs to `s.biUnion childrenFinset` iff `c.parent ∈ s`. -/
@[grind =] theorem mem_biUnion_childrenFinset {l : ℕ} {s : Finset (Box l)} {c : Box (l + 1)} :
    c ∈ s.biUnion childrenFinset ↔ c.parent ∈ s := by simp

/-- Subdividing every box in `s : Finset (Box l)` produces `4 * s.card` boxes at level `l + 1`. -/
theorem card_biUnion_childrenFinset {l : ℕ} (s : Finset (Box l)) :
    (s.biUnion childrenFinset).card = 4 * s.card := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint a.childrenFinset (s.biUnion childrenFinset) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun b hb ↦ disjoint_childrenFinset (fun hab ↦ ha (hab ▸ hb))
    rw [Finset.biUnion_insert, Finset.card_union_of_disjoint hdisj, ih, card_childrenFinset,
      Finset.card_insert_of_notMem ha]
    omega

/-- The child sets of all boxes at level `l` partition `Box (l + 1)`. -/
@[simp, grind =] theorem biUnion_univ_childrenFinset (l : ℕ) :
    (Finset.univ : Finset (Box l)).biUnion childrenFinset = Finset.univ := by ext c; simp

/-! ### 2. Morton Z-order bit-interleaving and global cross-level indexing -/

/-- One-level Morton step lifting `e : Box l ≃ Fin (4 ^ l)` to `Box (l + 1) ≃ Fin (4 ^ (l + 1))`. -/
def stepMortonEquiv {l : ℕ} (e : Box l ≃ Fin (4 ^ l)) : Box (l + 1) ≃ Fin (4 ^ (l + 1)) where
  toFun c :=
    ⟨4 * (e c.parent).val + c.localDigit.val, by
      have := (e c.parent).isLt; have := c.localDigit.isLt; have := Nat.pow_succ 4 l; omega⟩
  invFun m :=
    (e.symm ⟨m.val / 4, by have := m.isLt; have := Nat.pow_succ 4 l; omega⟩).child
      ⟨m.val % 4, by omega⟩
  left_inv c := by
    dsimp only
    conv_rhs => rw [← child_parent_localDigit c]
    congr 1
    · apply e.injective; rw [Equiv.apply_symm_apply]; ext; have := c.localDigit.isLt; dsimp only
      omega
    · ext; have := c.localDigit.isLt; dsimp only; omega
  right_inv m := by
    ext; dsimp only; rw [parent_child, Equiv.apply_symm_apply, localDigit_child]; dsimp only; omega

/-- Recursive Morton Z-order bijection between `Box l` and `Fin (4 ^ l)`, interleaving the binary
digits of `row` (at even bit positions) and `col` (at odd bit positions). -/
def mortonEquiv : ∀ l : ℕ, Box l ≃ Fin (4 ^ l)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, by decide⟩
      invFun := fun _ ↦ root
      left_inv := fun b ↦ (eq_root b).symm
      right_inv := fun i ↦ by ext; have := i.isLt; omega }
  | l + 1 => stepMortonEquiv (mortonEquiv l)

/-- At level `0`, `mortonEquiv 0` sends every box to `0`. -/
@[simp, grind =] theorem mortonEquiv_zero (b : Box 0) :
    DFunLike.coe (F := Box 0 ≃ Fin 1) (mortonEquiv 0) b = 0 := by rfl

/-- At level `0`, `(mortonEquiv 0).symm` sends `0` to `root`. -/
@[simp, grind =] theorem mortonEquiv_symm_zero (i : Fin 1) :
    (Equiv.symm (β := Fin 1) (mortonEquiv 0)) i = root := by rfl

/-- Recursive decomposition of `mortonEquiv (l + 1) c` into parent Morton index and local digit. -/
theorem val_mortonEquiv_succ {l : ℕ} (c : Box (l + 1)) :
    (mortonEquiv (l + 1) c).val = 4 * (mortonEquiv l c.parent).val + c.localDigit.val := by rfl

/-- Morton Z-order index of the `q`-th child of `b : Box l` equals `4 * mortonEquiv l b + q`. -/
@[simp, grind =] theorem mortonEquiv_child {l : ℕ} (b : Box l) (q : Fin 4) :
    (mortonEquiv (l + 1) (b.child q)).val = 4 * (mortonEquiv l b).val + q.val := by
  rw [val_mortonEquiv_succ, parent_child, localDigit_child]

/-- Inverse Morton decoding at level `l + 1` splits `m` into quotient `m / 4` (parent) and
remainder `m % 4` (quadrant digit). -/
theorem mortonEquiv_symm_succ {l : ℕ} (m : Fin (4 ^ (l + 1))) :
    (mortonEquiv (l + 1)).symm m =
      ((mortonEquiv l).symm
        ⟨m.val / 4, by have := m.isLt; have := Nat.pow_succ 4 l; omega⟩).child
        ⟨m.val % 4, by omega⟩ := by rfl

/-- Inverse Morton decoding maps `4 * (mortonEquiv l b) + q` back to `b.child q`. -/
@[simp, grind =] theorem mortonEquiv_symm_child {l : ℕ} (b : Box l) (q : Fin 4)
    (h : 4 * (mortonEquiv l b).val + q.val < 4 ^ (l + 1)) :
    (mortonEquiv (l + 1)).symm ⟨4 * (mortonEquiv l b).val + q.val, h⟩ = b.child q := by
  apply (mortonEquiv (l + 1)).injective; ext; simp

@[simp, grind =] theorem mortonEquiv_succ_div_four {l : ℕ} (c : Box (l + 1)) :
    (mortonEquiv (l + 1) c).val / 4 = (mortonEquiv l c.parent).val := by
  have := c.localDigit.isLt; rw [val_mortonEquiv_succ]; omega

@[simp, grind =] theorem mortonEquiv_succ_mod_four {l : ℕ} (c : Box (l + 1)) :
    (mortonEquiv (l + 1) c).val % 4 = c.localDigit.val := by
  have := c.localDigit.isLt; rw [val_mortonEquiv_succ]; omega

@[simp, grind =] theorem val_mortonEquiv_origin (l : ℕ) : (mortonEquiv l (origin l)).val = 0 := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hp : (origin (l + 1)).parent = origin l := by ext <;> simp
    have hd : (origin (l + 1)).localDigit.val = 0 := by simp
    rw [val_mortonEquiv_succ, hp, hd, ih]

/-- Even bit `2 * k` of the Morton Z-order index equals bit `k` of the vertical `row` index. -/
theorem testBit_mortonEquiv_even (l : ℕ) (b : Box l) (k : ℕ) :
    Nat.testBit (mortonEquiv l b).val (2 * k) = Nat.testBit b.row.val k := by
  induction l generalizing k with
  | zero =>
    have hr : b.row.val = 0 := by have := b.row.isLt; omega
    rw [hr]; simp
  | succ l ih =>
    cases k with
    | zero =>
      rw [Nat.mul_zero, Nat.testBit_zero, Nat.testBit_zero, val_mortonEquiv_succ, val_localDigit]
      congr 1; exact propext ⟨by omega, by omega⟩
    | succ k =>
      have hstep : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      have hdiv : (mortonEquiv (l + 1) b).val / 2 / 2 = (mortonEquiv l b.parent).val := by
        rw [Nat.div_div_eq_div_mul]; exact mortonEquiv_succ_div_four b
      rw [hstep, Nat.testBit_add_one, Nat.testBit_add_one, hdiv, ih b.parent k,
        Nat.testBit_add_one, row_parent]

/-- Odd bit `2 * k + 1` of the Morton Z-order index equals bit `k` of the horizontal `col` index. -/
theorem testBit_mortonEquiv_odd (l : ℕ) (b : Box l) (k : ℕ) :
    Nat.testBit (mortonEquiv l b).val (2 * k + 1) = Nat.testBit b.col.val k := by
  induction l generalizing k with
  | zero =>
    have hc : b.col.val = 0 := by have := b.col.isLt; omega
    rw [hc]; simp
  | succ l ih =>
    cases k with
    | zero =>
      rw [Nat.mul_zero, Nat.zero_add, Nat.testBit_add_one, Nat.testBit_zero, Nat.testBit_zero,
        val_mortonEquiv_succ, val_localDigit]
      congr 1; exact propext ⟨by omega, by omega⟩
    | succ k =>
      have hstep : 2 * (k + 1) + 1 = (2 * k + 1) + 1 + 1 := by omega
      have hdiv : (mortonEquiv (l + 1) b).val / 2 / 2 = (mortonEquiv l b.parent).val := by
        rw [Nat.div_div_eq_div_mul]; exact mortonEquiv_succ_div_four b
      rw [hstep, Nat.testBit_add_one, Nat.testBit_add_one, hdiv, ih b.parent k,
        Nat.testBit_add_one, col_parent]

/-- Cumulative cross-level offset `(4 ^ l - 4) / 3` preceding level `l ≥ 1` in the global quadtree
numbering (`0, 0, 4, 20, 84, ...`). -/
def levelOffset (l : ℕ) : ℕ := (4 ^ l - 4) / 3

/-- Definitional expansion of `PaperLib.Quadtree.levelOffset`. -/
theorem levelOffset_def (l : ℕ) : levelOffset l = (4 ^ l - 4) / 3 := by rfl

@[simp, grind =] theorem levelOffset_zero : levelOffset 0 = 0 := by rfl

@[simp, grind =] theorem levelOffset_one : levelOffset 1 = 0 := by rfl

@[simp, grind =] theorem levelOffset_two : levelOffset 2 = 4 := by rfl

@[simp, grind =] theorem levelOffset_three : levelOffset 3 = 20 := by rfl

private lemma three_mul_levelOffset_add_four {l : ℕ} (hl : 1 ≤ l) :
    3 * levelOffset l + 4 = 4 ^ l := by
  induction l with
  | zero => omega
  | succ l ih =>
    cases l with
    | zero => rfl
    | succ m =>
      have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
      have hpow : 4 ^ (m + 2) = 4 * 4 ^ (m + 1) := by rw [Nat.pow_succ]; omega
      have ih' := ih hm
      rw [levelOffset_def]; omega

/-- For `1 ≤ l`, the offset of level `l + 1` equals `levelOffset l + 4 ^ l`. -/
theorem levelOffset_succ_eq_add_pow {l : ℕ} (hl : 1 ≤ l) :
    levelOffset (l + 1) = levelOffset l + 4 ^ l := by
  have h1 := three_mul_levelOffset_add_four hl
  have h2 := three_mul_levelOffset_add_four (Nat.le_add_right_of_le hl : 1 ≤ l + 1)
  have hpow : 4 ^ (l + 1) = 4 * 4 ^ l := by rw [Nat.pow_succ]; omega
  omega

/-- For `1 ≤ l`, the offset of level `l + 1` satisfies
`levelOffset (l + 1) = 4 * levelOffset l + 4`. -/
theorem levelOffset_succ_eq_four_mul_add_four {l : ℕ} (hl : 1 ≤ l) :
    levelOffset (l + 1) = 4 * levelOffset l + 4 := by
  rw [levelOffset_succ_eq_add_pow hl, ← three_mul_levelOffset_add_four hl]; omega

/-- Cross-level offsets are monotone in the refinement level `l`. -/
theorem levelOffset_mono {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) : levelOffset l₁ ≤ levelOffset l₂ := by
  have hpow : 4 ^ l₁ ≤ 4 ^ l₂ := Nat.pow_le_pow_right (by decide : 0 < 4) h
  rw [levelOffset_def, levelOffset_def]; omega

/-- Global cross-level Z-order index `levelOffset l + mortonEquiv l b`, numbering level `1` as
`0 .. 3`, level `2` as `4 .. 19`, level `3` as `20 .. 83`, and so on. -/
def globalMortonIdx {l : ℕ} (b : Box l) : ℕ := levelOffset l + (mortonEquiv l b).val

/-- Definitional expansion of `PaperLib.Quadtree.globalMortonIdx`. -/
theorem globalMortonIdx_def {l : ℕ} (b : Box l) :
    globalMortonIdx b = levelOffset l + (mortonEquiv l b).val := by rfl

/-- Every box at level `l` has global Morton index at least `levelOffset l`. -/
theorem levelOffset_le_globalMortonIdx {l : ℕ} (b : Box l) : levelOffset l ≤ globalMortonIdx b :=
  Nat.le_add_right _ _

/-- Every box at level `l` has global Morton index strictly below `levelOffset l + 4 ^ l`. -/
theorem globalMortonIdx_lt_levelOffset_add_pow {l : ℕ} (b : Box l) :
    globalMortonIdx b < levelOffset l + 4 ^ l :=
  Nat.add_lt_add_left (mortonEquiv l b).isLt _

/-- For `1 ≤ l`, every box at level `l` has global Morton index strictly below
`levelOffset (l + 1)`. -/
theorem globalMortonIdx_lt_levelOffset_succ {l : ℕ} (hl : 1 ≤ l) (b : Box l) :
    globalMortonIdx b < levelOffset (l + 1) := by
  rw [levelOffset_succ_eq_add_pow hl]; exact globalMortonIdx_lt_levelOffset_add_pow b

/-- For `1 ≤ l`, the four children of `b : Box l` have global Z-order indices
`4 * globalMortonIdx b + 4 + q` (`q = 0, 1, 2, 3`). -/
theorem globalMortonIdx_child {l : ℕ} (hl : 1 ≤ l) (b : Box l) (q : Fin 4) :
    globalMortonIdx (b.child q) = 4 * globalMortonIdx b + 4 + q.val := by
  rw [globalMortonIdx_def, globalMortonIdx_def, levelOffset_succ_eq_four_mul_add_four hl,
    mortonEquiv_child]
  omega

@[simp, grind =] theorem globalMortonIdx_child_succ {l : ℕ} (b : Box (l + 1)) (q : Fin 4) :
    globalMortonIdx (b.child q) = 4 * globalMortonIdx b + 4 + q.val :=
  globalMortonIdx_child (Nat.succ_le_succ (Nat.zero_le l)) b q

/-- Every box at level `l + 2` has global Morton index at least `4`, guarding natural-number
subtraction in `(globalMortonIdx c - 4) / 4`. -/
theorem four_le_globalMortonIdx {l : ℕ} (c : Box (l + 2)) : 4 ≤ globalMortonIdx c :=
  le_trans (levelOffset_mono (Nat.add_le_add_right (Nat.zero_le l) 2))
    (levelOffset_le_globalMortonIdx c)

/-- Subtracting `4` and dividing by `4` recovers the parent's global Morton index for any box at
level `l + 2`. -/
@[simp, grind =] theorem globalMortonIdx_sub_four_div_four {l : ℕ} (c : Box (l + 2)) :
    (globalMortonIdx c - 4) / 4 = globalMortonIdx c.parent := by
  have hc : globalMortonIdx c = 4 * globalMortonIdx c.parent + 4 + c.localDigit.val := by
    conv_lhs => rw [← child_parent_localDigit c]
    exact globalMortonIdx_child_succ c.parent c.localDigit
  have := c.localDigit.isLt; omega

@[simp, grind =] theorem globalMortonIdx_sub_four_mod_four {l : ℕ} (c : Box (l + 2)) :
    (globalMortonIdx c - 4) % 4 = c.localDigit.val := by
  have hc : globalMortonIdx c = 4 * globalMortonIdx c.parent + 4 + c.localDigit.val := by
    conv_lhs => rw [← child_parent_localDigit c]
    exact globalMortonIdx_child_succ c.parent c.localDigit
  have := c.localDigit.isLt; omega

/-- `globalMortonIdx` is injective on `Box l` at every refinement level `l`. -/
theorem globalMortonIdx_injective (l : ℕ) : Function.Injective (globalMortonIdx (l := l)) := by
  intro b₁ b₂ h
  rw [globalMortonIdx_def, globalMortonIdx_def] at h
  apply (mortonEquiv l).injective; ext; omega

@[simp, grind =] theorem globalMortonIdx_eq_iff {l : ℕ} {b₁ b₂ : Box l} :
    globalMortonIdx b₁ = globalMortonIdx b₂ ↔ b₁ = b₂ :=
  (globalMortonIdx_injective l).eq_iff

/-- Strict cross-level separation: for `1 ≤ l₁ < l₂`, every box at level `l₁` has strictly smaller
global Morton index than every box at level `l₂`. -/
theorem globalMortonIdx_lt_of_level_lt {l₁ l₂ : ℕ} (hl₁ : 1 ≤ l₁) (hlt : l₁ < l₂)
    (b₁ : Box l₁) (b₂ : Box l₂) : globalMortonIdx b₁ < globalMortonIdx b₂ :=
  calc
    globalMortonIdx b₁ < levelOffset (l₁ + 1) := globalMortonIdx_lt_levelOffset_succ hl₁ b₁
    _ ≤ levelOffset l₂ := levelOffset_mono hlt
    _ ≤ globalMortonIdx b₂ := levelOffset_le_globalMortonIdx b₂

/-! ### 3. Moore neighborhoods, far field, and multiscale interaction lists -/

/-- Two boxes at the same quadtree level `l` are Moore neighbors (including self) when both their
row and column grid coordinates differ by at most `1`. -/
def IsNeighbor {l : ℕ} (b₁ b₂ : Box l) : Prop :=
  |(b₁.row : ℤ) - (b₂.row : ℤ)| ≤ 1 ∧ |(b₁.col : ℤ) - (b₂.col : ℤ)| ≤ 1

/-- Decidability of the Moore neighborhood relation on `Box l`. -/
instance instDecidableRelIsNeighbor (l : ℕ) : DecidableRel (IsNeighbor (l := l)) :=
  fun b₁ b₂ ↦ inferInstanceAs
    (Decidable (|(b₁.row : ℤ) - (b₂.row : ℤ)| ≤ 1 ∧ |(b₁.col : ℤ) - (b₂.col : ℤ)| ≤ 1))

/-- Definitional characterization of `PaperLib.Quadtree.IsNeighbor`. -/
@[simp, grind =] theorem isNeighbor_iff {l : ℕ} {b₁ b₂ : Box l} :
    IsNeighbor b₁ b₂ ↔
      |(b₁.row : ℤ) - (b₂.row : ℤ)| ≤ 1 ∧ |(b₁.col : ℤ) - (b₂.col : ℤ)| ≤ 1 := Iff.rfl

/-- Every box is a Moore neighbor of itself. -/
theorem IsNeighbor.refl {l : ℕ} (b : Box l) : IsNeighbor b b := by simp

/-- Moore adjacency is symmetric. -/
theorem IsNeighbor.symm {l : ℕ} {b₁ b₂ : Box l} (h : IsNeighbor b₁ b₂) : IsNeighbor b₂ b₁ := by
  rw [isNeighbor_iff] at h ⊢; rwa [abs_sub_comm (b₂.row : ℤ), abs_sub_comm (b₂.col : ℤ)]

/-- Symmetry equivalence for `IsNeighbor`. -/
theorem isNeighbor_comm {l : ℕ} {b₁ b₂ : Box l} : IsNeighbor b₁ b₂ ↔ IsNeighbor b₂ b₁ :=
  ⟨IsNeighbor.symm, IsNeighbor.symm⟩

/-- Coarsening to parents preserves Moore adjacency: if `b₁` and `b₂` are neighbors at level
`l + 1`, then `b₁.parent` and `b₂.parent` are neighbors at level `l`. -/
theorem IsNeighbor.parent {l : ℕ} {b₁ b₂ : Box (l + 1)} (h : IsNeighbor b₁ b₂) :
    IsNeighbor b₁.parent b₂.parent := by
  rw [isNeighbor_iff, abs_le, abs_le] at h ⊢; simp only [row_parent, col_parent]; omega

/-- Moore near-field `N_b` of `b : Box l`, consisting of `b` and all boxes adjacent to `b` at
level `l`. -/
def nearField {l : ℕ} (b : Box l) : Finset (Box l) := Finset.univ.filter (IsNeighbor b)

/-- Definitional expansion of `PaperLib.Quadtree.nearField`. -/
theorem nearField_def {l : ℕ} (b : Box l) :
    nearField b = Finset.univ.filter (IsNeighbor b) := by rfl

@[simp, grind =] theorem mem_nearField {l : ℕ} {b b' : Box l} :
    b' ∈ nearField b ↔ IsNeighbor b b' := by simp [nearField_def]

/-- Every box belongs to its own `nearField`. -/
theorem self_mem_nearField {l : ℕ} (b : Box l) : b ∈ nearField b :=
  mem_nearField.mpr (IsNeighbor.refl b)

/-- Membership in `nearField` is symmetric. -/
theorem mem_nearField_comm {l : ℕ} {b₁ b₂ : Box l} :
    b₁ ∈ nearField b₂ ↔ b₂ ∈ nearField b₁ := by rw [mem_nearField, mem_nearField, isNeighbor_comm]

/-- Far-field `F_b` of `b : Box l`, consisting of all boxes at level `l` not in the Moore
neighborhood of `b`. -/
def farField {l : ℕ} (b : Box l) : Finset (Box l) :=
  Finset.univ.filter (fun b' ↦ ¬ IsNeighbor b b')

/-- Definitional expansion of `PaperLib.Quadtree.farField`. -/
theorem farField_def {l : ℕ} (b : Box l) :
    farField b = Finset.univ.filter (fun b' ↦ ¬ IsNeighbor b b') := by rfl

@[simp, grind =] theorem mem_farField {l : ℕ} {b b' : Box l} :
    b' ∈ farField b ↔ ¬ IsNeighbor b b' := by simp [farField_def]

/-- No box belongs to its own `farField`. -/
theorem notMem_farField_self {l : ℕ} (b : Box l) : b ∉ farField b := by simp

/-- Membership in `farField` is symmetric. -/
theorem mem_farField_comm {l : ℕ} {b₁ b₂ : Box l} :
    b₁ ∈ farField b₂ ↔ b₂ ∈ farField b₁ := by rw [mem_farField, mem_farField, isNeighbor_comm]

/-- The near-field and far-field of any box `b` are disjoint. -/
theorem disjoint_nearField_farField {l : ℕ} (b : Box l) : Disjoint (nearField b) (farField b) := by
  rw [Finset.disjoint_left]; exact fun _ hn hf ↦ (mem_farField.mp hf) (mem_nearField.mp hn)

/-- The near-field and far-field of any box `b` cover all of `Box l`. -/
@[simp, grind =] theorem nearField_union_farField {l : ℕ} (b : Box l) :
    nearField b ∪ farField b = Finset.univ := by
  ext b'; simp only [Finset.mem_union, mem_nearField, mem_farField, Finset.mem_univ, iff_true]
  exact em _

/-- `farField b` is the complement `Finset.univ \ nearField b`. -/
theorem farField_eq_univ_sdiff_nearField {l : ℕ} (b : Box l) :
    farField b = Finset.univ \ nearField b := by ext b'; simp

/-- The near-field and far-field cardinalities of `b : Box l` sum to `4 ^ l`. -/
theorem card_nearField_add_card_farField {l : ℕ} (b : Box l) :
    (nearField b).card + (farField b).card = 4 ^ l := by
  rw [← Finset.card_union_of_disjoint (disjoint_nearField_farField b), nearField_union_farField,
    Finset.card_univ, card_box]

/-! ### 4. One-dimensional interval neighborhoods and sharp 2D `nearField` bounds -/

/-- One-dimensional discrete neighborhood `{x : Fin (2 ^ l) | |(a : ℤ) - (x : ℤ)| ≤ 1}` of a grid
coordinate `a : Fin (2 ^ l)`. -/
def coordNear {l : ℕ} (a : Fin (2 ^ l)) : Finset (Fin (2 ^ l)) :=
  Finset.univ.filter (fun x : Fin (2 ^ l) ↦ |(a : ℤ) - (x : ℤ)| ≤ 1)

/-- Definitional expansion of `PaperLib.Quadtree.coordNear`. -/
theorem coordNear_def {l : ℕ} (a : Fin (2 ^ l)) :
    coordNear a = Finset.univ.filter (fun x : Fin (2 ^ l) ↦ |(a : ℤ) - (x : ℤ)| ≤ 1) := by rfl

@[simp, grind =] theorem mem_coordNear {l : ℕ} {a x : Fin (2 ^ l)} :
    x ∈ coordNear a ↔ |(a : ℤ) - (x : ℤ)| ≤ 1 := by simp [coordNear_def]

private lemma two_le_two_pow {l : ℕ} (hl : 1 ≤ l) : 2 ≤ 2 ^ l :=
  Nat.pow_le_pow_right (by decide : 0 < 2) hl

/-- At level `0`, the unique coordinate in `Fin 1` has `1` neighbor (itself). -/
@[simp, grind =] theorem card_coordNear_level_zero (a : Fin (2 ^ 0)) : (coordNear a).card = 1 := by
  have heq : coordNear a = Finset.univ := by
    apply Finset.ext; intro x; have := a.isLt; have := x.isLt
    simp only [mem_coordNear, abs_le, Finset.mem_univ, iff_true]; omega
  rw [heq, Finset.card_univ, Fintype.card_fin]; rfl

/-- For `1 ≤ l`, the left endpoint `a = 0` in `Fin (2 ^ l)` has `2` neighbors (`0` and `1`). -/
theorem card_coordNear_zero {l : ℕ} (hl : 1 ≤ l) {a : Fin (2 ^ l)} (ha : a.val = 0) :
    (coordNear a).card = 2 := by
  have h2 := two_le_two_pow hl
  have hne : (⟨0, by omega⟩ : Fin (2 ^ l)) ≠ ⟨1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have heq : coordNear a = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
    ext x; simp only [mem_coordNear, abs_le, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [heq, Finset.card_pair hne]

/-- For `1 ≤ l`, the right endpoint `a = 2 ^ l - 1` in `Fin (2 ^ l)` has `2` neighbors
(`2 ^ l - 2` and `2 ^ l - 1`). -/
theorem card_coordNear_last {l : ℕ} (hl : 1 ≤ l) {a : Fin (2 ^ l)} (ha : a.val = 2 ^ l - 1) :
    (coordNear a).card = 2 := by
  have h2 := two_le_two_pow hl
  have hne : (⟨2 ^ l - 2, by omega⟩ : Fin (2 ^ l)) ≠ ⟨2 ^ l - 1, by omega⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have heq : coordNear a = {⟨2 ^ l - 2, by omega⟩, ⟨2 ^ l - 1, by omega⟩} := by
    ext x; have := x.isLt
    simp only [mem_coordNear, abs_le, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  rw [heq, Finset.card_pair hne]

/-- Any interior coordinate `a : Fin (2 ^ l)` (`0 < a` and `a + 1 < 2 ^ l`) has `3` neighbors
(`a - 1`, `a`, and `a + 1`). -/
theorem card_coordNear_interior {l : ℕ} {a : Fin (2 ^ l)}
    (h₀ : 0 < a.val) (h₁ : a.val + 1 < 2 ^ l) : (coordNear a).card = 3 := by
  have h12 : a ≠ ⟨a.val + 1, h₁⟩ := by
    intro h; have hv := congrArg Fin.val h; dsimp at hv; omega
  have hnot : (⟨a.val - 1, by omega⟩ : Fin (2 ^ l)) ∉ ({a, ⟨a.val + 1, h₁⟩} : Finset _) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]; omega
  have heq : coordNear a = {⟨a.val - 1, by omega⟩, a, ⟨a.val + 1, h₁⟩} := by
    ext x; simp only [mem_coordNear, abs_le, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    omega
  rw [heq, Finset.card_insert_of_notMem hnot, Finset.card_pair h12]

/-- For `1 ≤ l`, every 1D coordinate neighborhood has cardinality `2` or `3`. -/
theorem card_coordNear_eq_two_or_three {l : ℕ} (hl : 1 ≤ l) (a : Fin (2 ^ l)) :
    (coordNear a).card = 2 ∨ (coordNear a).card = 3 := by
  have := a.isLt; have := two_le_two_pow hl
  rcases (by omega : a.val = 0 ∨ a.val = 2 ^ l - 1 ∨ (0 < a.val ∧ a.val + 1 < 2 ^ l)) with
    h0 | hlast | ⟨hpos, hint⟩
  · exact Or.inl (card_coordNear_zero hl h0)
  · exact Or.inl (card_coordNear_last hl hlast)
  · exact Or.inr (card_coordNear_interior hpos hint)

/-- For `1 ≤ l`, every 1D coordinate has at least `2` neighbors. -/
theorem two_le_card_coordNear {l : ℕ} (hl : 1 ≤ l) (a : Fin (2 ^ l)) : 2 ≤ (coordNear a).card := by
  rcases card_coordNear_eq_two_or_three hl a with h | h <;> omega

/-- Every 1D coordinate at any level `l` has at least `1` neighbor. -/
theorem one_le_card_coordNear {l : ℕ} (a : Fin (2 ^ l)) : 1 ≤ (coordNear a).card := by
  cases l with
  | zero => rw [card_coordNear_level_zero]
  | succ l => have := two_le_card_coordNear (Nat.succ_le_succ (Nat.zero_le l)) a; omega

/-- Every 1D coordinate at any level `l` has at most `3` neighbors. -/
theorem card_coordNear_le_three {l : ℕ} (a : Fin (2 ^ l)) : (coordNear a).card ≤ 3 := by
  cases l with
  | zero => rw [card_coordNear_level_zero]; decide
  | succ l =>
    rcases card_coordNear_eq_two_or_three (Nat.succ_le_succ (Nat.zero_le l)) a with h | h <;> omega

/-- One-dimensional parent-child monotonicity: the 1D neighborhood of `x / 2` in `Fin (2 ^ l)` is
no larger than the 1D neighborhood of `x` in `Fin (2 ^ (l + 1))`. -/
theorem card_coordNear_div_two_le {l : ℕ} (x : Fin (2 ^ (l + 1))) (hx_div : x.val / 2 < 2 ^ l) :
    (coordNear ⟨x.val / 2, hx_div⟩).card ≤ (coordNear x).card := by
  have hx_ge := two_le_card_coordNear (Nat.succ_le_succ (Nat.zero_le l)) x
  cases l with
  | zero => rw [card_coordNear_level_zero]; omega
  | succ m =>
    let p : Fin (2 ^ (m + 1)) := ⟨x.val / 2, hx_div⟩
    have hm : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    have := p.isLt; have := two_le_two_pow hm
    rcases (by omega :
        p.val = 0 ∨ p.val = 2 ^ (m + 1) - 1 ∨ (0 < p.val ∧ p.val + 1 < 2 ^ (m + 1))) with
      h0 | hlast | ⟨hpos, hint⟩
    · rw [card_coordNear_zero hm h0]; exact hx_ge
    · rw [card_coordNear_last hm hlast]; exact hx_ge
    · have hx0 : 0 < x.val := by dsimp [p] at hpos; omega
      have hx1 : x.val + 1 < 2 ^ (m + 2) := by
        have hint' : x.val / 2 + 1 < 2 ^ (m + 1) := hint
        have hpow : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by rw [Nat.pow_succ]; omega
        omega
      rw [card_coordNear_interior hpos hint, card_coordNear_interior hx0 hx1]

/-- Product decomposition of `nearField b` as the image of `coordNear b.row ×ˢ coordNear b.col`
under `(equivProd l).symm`. -/
theorem nearField_eq_map_product {l : ℕ} (b : Box l) :
    nearField b = (coordNear b.row ×ˢ coordNear b.col).map (equivProd l).symm.toEmbedding := by
  ext b'
  simp only [mem_nearField, isNeighbor_iff, Finset.mem_map, Finset.mem_product, mem_coordNear,
    Equiv.toEmbedding_apply]
  exact ⟨fun h ↦ ⟨(b'.row, b'.col), h, rfl⟩, fun ⟨⟨_, _⟩, hrc, h⟩ ↦ h ▸ hrc⟩

/-- Two-dimensional product formula: `(nearField b).card` factors as the product of the row and
column 1D neighborhood cardinalities. -/
theorem card_nearField_eq_mul {l : ℕ} (b : Box l) :
    (nearField b).card = (coordNear b.row).card * (coordNear b.col).card := by
  rw [nearField_eq_map_product, Finset.card_map, Finset.card_product]

/-- For `1 ≤ l`, every box has at least `4` boxes in its Moore `nearField`. -/
theorem four_le_card_nearField {l : ℕ} (hl : 1 ≤ l) (b : Box l) : 4 ≤ (nearField b).card := by
  rw [card_nearField_eq_mul]
  exact Nat.mul_le_mul (two_le_card_coordNear hl b.row) (two_le_card_coordNear hl b.col)

/-- Every box at any level `l` has at most `9` boxes in its Moore `nearField`. -/
theorem card_nearField_le_nine {l : ℕ} (b : Box l) : (nearField b).card ≤ 9 := by
  rw [card_nearField_eq_mul]
  exact Nat.mul_le_mul (card_coordNear_le_three b.row) (card_coordNear_le_three b.col)

/-- Corner attainment: for `1 ≤ l`, any box at `(0, 0)` has `4` boxes in its `nearField`. -/
theorem card_nearField_corner {l : ℕ} (hl : 1 ≤ l) {b : Box l}
    (hr : b.row.val = 0) (hc : b.col.val = 0) : (nearField b).card = 4 := by
  rw [card_nearField_eq_mul, card_coordNear_zero hl hr, card_coordNear_zero hl hc]

/-- Specialization of `card_nearField_corner` to `origin l` for `1 ≤ l`. -/
@[simp, grind =] theorem card_nearField_origin {l : ℕ} (hl : 1 ≤ l) :
    (nearField (origin l)).card = 4 := card_nearField_corner hl rfl rfl

/-- Interior attainment: any box strictly inside the domain grid (`0 < row < 2 ^ l - 1` and
`0 < col < 2 ^ l - 1`) has all `9` Moore neighbors. -/
theorem card_nearField_interior {l : ℕ} {b : Box l}
    (hr₀ : 0 < b.row.val) (hr₁ : b.row.val + 1 < 2 ^ l)
    (hc₀ : 0 < b.col.val) (hc₁ : b.col.val + 1 < 2 ^ l) : (nearField b).card = 9 := by
  rw [card_nearField_eq_mul, card_coordNear_interior hr₀ hr₁, card_coordNear_interior hc₀ hc₁]

/-! ### 5. Multiscale interaction lists, far-field partition, and `≤ 27` bound -/

/-- Multiscale FMM interaction list `L_b` of `b : Box (l + 1)`: boxes at level `l + 1` whose
parents are Moore neighbors of `b.parent`, but which are not themselves Moore neighbors of `b`. -/
def interactionList {l : ℕ} (b : Box (l + 1)) : Finset (Box (l + 1)) :=
  Finset.univ.filter (fun b' ↦ IsNeighbor b.parent b'.parent ∧ ¬ IsNeighbor b b')

/-- Definitional expansion of `PaperLib.Quadtree.interactionList`. -/
theorem interactionList_def {l : ℕ} (b : Box (l + 1)) :
    interactionList b =
      Finset.univ.filter (fun b' ↦ IsNeighbor b.parent b'.parent ∧ ¬ IsNeighbor b b') := by rfl

@[simp, grind =] theorem mem_interactionList {l : ℕ} {b b' : Box (l + 1)} :
    b' ∈ interactionList b ↔ IsNeighbor b.parent b'.parent ∧ ¬ IsNeighbor b b' := by
  simp [interactionList_def]

/-- Membership in `interactionList` is symmetric (`b₁ ∈ L_{b₂} ↔ b₂ ∈ L_{b₁}`). -/
theorem mem_interactionList_comm {l : ℕ} {b₁ b₂ : Box (l + 1)} :
    b₁ ∈ interactionList b₂ ↔ b₂ ∈ interactionList b₁ := by
  rw [mem_interactionList, mem_interactionList, isNeighbor_comm (b₁ := b₂.parent),
    isNeighbor_comm (b₁ := b₂)]

/-- No box belongs to its own interaction list. -/
theorem notMem_interactionList_self {l : ℕ} (b : Box (l + 1)) : b ∉ interactionList b := by simp

/-- The near-field of `b` is contained in the children of the near-field of `b.parent`. -/
theorem nearField_subset_biUnion_childrenFinset_parent {l : ℕ} (b : Box (l + 1)) :
    nearField b ⊆ (nearField b.parent).biUnion childrenFinset := by
  intro b' hb'; rw [mem_biUnion_childrenFinset, mem_nearField]
  exact IsNeighbor.parent (mem_nearField.mp hb')

/-- Characterization of `interactionList b` as the children of `nearField b.parent` filtered to
`farField b`. -/
theorem interactionList_eq_filter_farField {l : ℕ} (b : Box (l + 1)) :
    interactionList b =
      ((nearField b.parent).biUnion childrenFinset).filter (· ∈ farField b) := by ext b'; simp

/-- Characterization of `interactionList b` as the set difference between the children of
`nearField b.parent` and `nearField b`. -/
theorem interactionList_eq_sdiff_nearField {l : ℕ} (b : Box (l + 1)) :
    interactionList b = ((nearField b.parent).biUnion childrenFinset) \ nearField b := by
  ext b'; simp

/-- `interactionList b` is disjoint from the lifted parent far-field
`(farField b.parent).biUnion childrenFinset`. -/
theorem disjoint_interactionList_biUnion_farField_parent {l : ℕ} (b : Box (l + 1)) :
    Disjoint (interactionList b) ((farField b.parent).biUnion childrenFinset) := by
  rw [Finset.disjoint_left]
  exact fun _ hi hf ↦ (mem_farField.mp (mem_biUnion_childrenFinset.mp hf))
    (mem_interactionList.mp hi).1

/-- Multiscale far-field partition: the fine-level `farField b` decomposes into `interactionList b`
and the children of the coarse-level `farField b.parent`. -/
theorem farField_eq_union_interactionList {l : ℕ} (b : Box (l + 1)) :
    farField b = interactionList b ∪ (farField b.parent).biUnion childrenFinset := by
  ext b'
  simp only [Finset.mem_union, mem_farField, mem_interactionList, mem_biUnion_childrenFinset]
  refine ⟨fun hnot ↦ ?_, ?_⟩
  · by_cases hp : IsNeighbor b.parent b'.parent
    · exact Or.inl ⟨hp, hnot⟩
    · exact Or.inr hp
  · rintro (⟨_, hnot⟩ | hnotp)
    · exact hnot
    · exact fun h ↦ hnotp (IsNeighbor.parent h)

/-- Multiscale cardinality recursion for `farField`:
`(farField b).card = (interactionList b).card + 4 * (farField b.parent).card`. -/
theorem card_farField_succ {l : ℕ} (b : Box (l + 1)) :
    (farField b).card = (interactionList b).card + 4 * (farField b.parent).card := by
  rw [farField_eq_union_interactionList,
    Finset.card_union_of_disjoint (disjoint_interactionList_biUnion_farField_parent b),
    card_biUnion_childrenFinset]

/-- At level `1` (`2 × 2` grid), every pair of boxes is Moore-adjacent. -/
theorem isNeighbor_box_one (p q : Box 1) : IsNeighbor p q := by
  have := p.row.isLt; have := q.row.isLt; have := p.col.isLt; have := qc_lt q
  rw [isNeighbor_iff, abs_le, abs_le]; omega
where
  qc_lt (x : Box 1) : x.col.val < 2 ^ 1 := x.col.isLt

/-- On `Box 1`, the `nearField` of every box is the entire `2 × 2` grid `Finset.univ`. -/
@[simp, grind =] theorem nearField_box_one (p : Box 1) : nearField p = Finset.univ := by
  ext q; simp only [mem_nearField, Finset.mem_univ, iff_true]; exact isNeighbor_box_one p q

/-- On `Box 1`, the `farField` of every box is empty. -/
@[simp, grind =] theorem farField_box_one (p : Box 1) : farField p = ∅ := by
  ext q; simp only [mem_farField, Finset.notMem_empty, iff_false, not_not]
  exact isNeighbor_box_one p q

/-- On `Box 2`, every box's interaction list coincides with its entire `farField`. -/
@[simp, grind =] theorem interactionList_box_two (b : Box 2) : interactionList b = farField b := by
  rw [farField_eq_union_interactionList (l := 1) b, farField_box_one, Finset.biUnion_empty,
    Finset.union_empty]

/-- Every box at level `2` has at least `7` boxes in its interaction list. -/
theorem seven_le_card_interactionList_box_two (b : Box 2) : 7 ≤ (interactionList b).card := by
  have := card_nearField_add_card_farField b; have := card_nearField_le_nine b
  rw [interactionList_box_two]; omega

/-- Every box at level `2` has at most `12` boxes in its interaction list. -/
theorem card_interactionList_box_two_le_twelve (b : Box 2) : (interactionList b).card ≤ 12 := by
  have := card_nearField_add_card_farField b
  have := four_le_card_nearField (by decide : 1 ≤ 2) b
  rw [interactionList_box_two]; omega

/-- Corner attainment on `Box 2`: the corner `origin 2` has `12` boxes in its interaction list. -/
theorem card_interactionList_origin_two : (interactionList (origin 2)).card = 12 := by
  have := card_nearField_add_card_farField (origin 2)
  have := card_nearField_origin (by decide : 1 ≤ 2)
  rw [interactionList_box_two]; omega

/-- Interior attainment on `Box 2`: any interior box of `Box 2` has `7` boxes in its interaction
list. -/
theorem card_interactionList_box_two_interior {b : Box 2}
    (hr₀ : 0 < b.row.val) (hr₁ : b.row.val + 1 < 4)
    (hc₀ : 0 < b.col.val) (hc₁ : b.col.val + 1 < 4) : (interactionList b).card = 7 := by
  have := card_nearField_add_card_farField b
  have := card_nearField_interior hr₀ hr₁ hc₀ hc₁
  rw [interactionList_box_two]; omega

/-- Exact counting identity relating `interactionList b`, `nearField b`, and `nearField b.parent`:
`(interactionList b).card + (nearField b).card = 4 * (nearField b.parent).card`. -/
theorem card_interactionList_add_card_nearField {l : ℕ} (b : Box (l + 1)) :
    (interactionList b).card + (nearField b).card = 4 * (nearField b.parent).card := by
  rw [interactionList_eq_sdiff_nearField,
    Finset.card_sdiff_add_card_eq_card (nearField_subset_biUnion_childrenFinset_parent b),
    card_biUnion_childrenFinset]

/-- Sharp universal interaction-list bound: for every refinement level `l` and every box
`b : Box (l + 1)`, `(interactionList b).card ≤ 27`. -/
theorem card_interactionList_le_twenty_seven {l : ℕ} (b : Box (l + 1)) :
    (interactionList b).card ≤ 27 := by
  have hsum := card_interactionList_add_card_nearField b
  rw [card_nearField_eq_mul b, card_nearField_eq_mul b.parent] at hsum
  have := one_le_card_coordNear b.parent.row; have := card_coordNear_le_three b.parent.row
  have := one_le_card_coordNear b.parent.col; have := card_coordNear_le_three b.parent.col
  have := two_le_card_coordNear (Nat.succ_le_succ (Nat.zero_le l)) b.row
  have := card_coordNear_le_three b.row
  have := two_le_card_coordNear (Nat.succ_le_succ (Nat.zero_le l)) b.col
  have := card_coordNear_le_three b.col
  have : (coordNear b.parent.row).card ≤ (coordNear b.row).card :=
    card_coordNear_div_two_le b.row b.parent.row.isLt
  have : (coordNear b.parent.col).card ≤ (coordNear b.col).card :=
    card_coordNear_div_two_le b.col b.parent.col.isLt
  rcases (by omega : (coordNear b.parent.row).card = 1 ∨
      (coordNear b.parent.row).card = 2 ∨ (coordNear b.parent.row).card = 3) with
    hpr | hpr | hpr <;>
  rcases (by omega : (coordNear b.parent.col).card = 1 ∨
      (coordNear b.parent.col).card = 2 ∨ (coordNear b.parent.col).card = 3) with
    hpc | hpc | hpc <;>
  rcases (by omega : (coordNear b.row).card = 2 ∨ (coordNear b.row).card = 3) with
    hbr | hbr <;>
  rcases (by omega : (coordNear b.col).card = 2 ∨ (coordNear b.col).card = 3) with
    hbc | hbc <;>
  · rw [hpr, hpc, hbr, hbc] at hsum; omega

/-- Exact attainment of the `27`-box interaction-list maximum: whenever `b.parent` is an interior
box at level `l`, `(interactionList b).card = 27`. -/
theorem card_interactionList_of_parent_interior {l : ℕ} {b : Box (l + 1)}
    (hr₀ : 0 < b.parent.row.val) (hr₁ : b.parent.row.val + 1 < 2 ^ l)
    (hc₀ : 0 < b.parent.col.val) (hc₁ : b.parent.col.val + 1 < 2 ^ l) :
    (interactionList b).card = 27 := by
  have := card_nearField_interior hr₀ hr₁ hc₀ hc₁
  have := Nat.pow_succ 2 l
  have hbr₀ : 0 < b.row.val := by rw [row_parent] at hr₀; omega
  have hbr₁ : b.row.val + 1 < 2 ^ (l + 1) := by rw [row_parent] at hr₁; omega
  have hbc₀ : 0 < b.col.val := by rw [col_parent] at hc₀; omega
  have hbc₁ : b.col.val + 1 < 2 ^ (l + 1) := by rw [col_parent] at hc₁; omega
  have := card_nearField_interior hbr₀ hbr₁ hbc₀ hbc₁
  have := card_interactionList_add_card_nearField b
  omega

/-- Concrete level-`3` attainment witness: the box `(2, 2) : Box 3` (whose parent is the interior
box `(1, 1) : Box 2`) has `(interactionList ⟨2, 2⟩).card = 27`. -/
theorem card_interactionList_box_three_two_two :
    (interactionList (⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ : Box 3)).card = 27 :=
  card_interactionList_of_parent_interior (by decide) (by decide) (by decide) (by decide)

/-- Benchmark sanity check at level `2`: the interior box `(2, 2) : Box 2` has global Z-order
index `16`, `9` near-field boxes, and `7` interaction-list boxes. -/
theorem globalMortonIdx_box_two_two_two :
    globalMortonIdx (⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ : Box 2) = 16 ∧
      (nearField (⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ : Box 2)).card = 9 ∧
      (interactionList (⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ : Box 2)).card = 7 := by
  refine ⟨?_, card_nearField_interior (by decide) (by decide) (by decide) (by decide),
    card_interactionList_box_two_interior (by decide) (by decide) (by decide) (by decide)⟩
  have hchild : (⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ : Box 2) =
      (⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ : Box 1).child ⟨0, by decide⟩ := by ext <;> rfl
  have hparent : (⟨⟨1, by decide⟩, ⟨1, by decide⟩⟩ : Box 1) = root.child ⟨3, by decide⟩ := by
    ext <;> rfl
  rw [hchild, globalMortonIdx_child_succ, hparent, globalMortonIdx_def, mortonEquiv_child]
  rfl

/-- Benchmark sanity check at level `3`: the box `(4, 4) : Box 3` (the `0`-th child of box `16`)
has global Z-order index `68` and `27` interaction-list boxes. -/
theorem globalMortonIdx_box_three_four_four :
    globalMortonIdx (⟨⟨4, by decide⟩, ⟨4, by decide⟩⟩ : Box 3) = 68 ∧
      (interactionList (⟨⟨4, by decide⟩, ⟨4, by decide⟩⟩ : Box 3)).card = 27 := by
  refine ⟨?_,
    card_interactionList_of_parent_interior (by decide) (by decide) (by decide) (by decide)⟩
  have hchild : (⟨⟨4, by decide⟩, ⟨4, by decide⟩⟩ : Box 3) =
      (⟨⟨2, by decide⟩, ⟨2, by decide⟩⟩ : Box 2).child ⟨0, by decide⟩ := by ext <;> rfl
  rw [hchild, globalMortonIdx_child_succ, globalMortonIdx_box_two_two_two.1]
  rfl

end PaperLib.Quadtree
