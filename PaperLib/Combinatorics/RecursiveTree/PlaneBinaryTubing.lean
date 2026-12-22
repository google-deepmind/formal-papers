module

public import PaperLib.Combinatorics.RecursiveTree.BinaryTubingGrafting
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Lattice.Nat

/-!
# Unlabeled Plane Binary Tubings, Grafting Equivalence, Quadratic Recurrence, and ODE

Extends `PaperLib.Combinatorics.RecursiveTree.BinaryTubingGrafting` with the bundled type
`OrderedTree.PlaneBinaryTubing n` of binary tubings on unlabeled plane rooted trees of exact
vertex count `n`, its counting sequence `OrderedTree.binaryTubingCount n`, the canonical contour
grafting equivalence `OrderedTree.planeBinaryTubingGraftEquiv n hn` for `n ≥ 2` together with
explicit vertex-relabeling maps (`OrderedTree.planeBinaryTubingGraftLeftMap`,
`OrderedTree.planeBinaryTubingGraftRightMap`) preserving root fibers, root multiplicities, and
upper tubes, the quadratic grafting recurrence
`N(n) = ∑ i ∈ Finset.Ico 1 n, N(n - i) * (2 * i - 1) * N(i)`, and the unique characterization of
the formal generating series `OrderedTree.binaryTubingSeries : PowerSeries ℤ` via the
differential equation `T(x) = x + T(x) * (2 * x * ∂_x T(x) - T(x))`.

## Main declarations

- `OrderedTree.PlaneBinaryTubing`, `OrderedTree.PlaneBinaryTubing.mk`,
  `OrderedTree.PlaneBinaryTubing.tree`, `OrderedTree.PlaneBinaryTubing.mem_planeTreesOfSize`,
  `OrderedTree.PlaneBinaryTubing.tubing`, `OrderedTree.PlaneBinaryTubing.ext`,
  `OrderedTree.planeBinaryTubingEquivSigma`: bundled unlabeled plane binary tubings and basic API.
- `OrderedTree.binaryTubingCount`, `OrderedTree.binaryTubingCount_def`,
  `OrderedTree.binaryTubingCount_eq_sum`, `OrderedTree.binaryTubingCount_zero`,
  `OrderedTree.binaryTubingCount_one`, `OrderedTree.binaryTubingCount_two`,
  `OrderedTree.binaryTubingCount_three`, `OrderedTree.binaryTubingCount_four`: counting sequence.
- `OrderedTree.graftPlaneBinaryTubing`, `OrderedTree.unGraftPlaneBinaryTubing`,
  `OrderedTree.planeBinaryTubingGraftEquiv`, `OrderedTree.planeBinaryTubingGraftRelabel`,
  `OrderedTree.planeBinaryTubingGraftLeftMap`, `OrderedTree.planeBinaryTubingGraftRightMap`,
  `OrderedTree.planeBinaryTubingGraftEquiv_tree`,
  `OrderedTree.planeBinaryTubingGraftEquiv_tubing_tubes`,
  `OrderedTree.planeBinaryTubingGraftEquiv_rootMultiplicity_left`,
  `OrderedTree.planeBinaryTubingGraftEquiv_rootMultiplicity_right`,
  `OrderedTree.planeBinaryTubingGraftEquiv_upperTubes`,
  `OrderedTree.binaryTubingCount_recurrence`: canonical grafting equivalence, structural
  relabeling transport, and quadratic recurrence.
- `OrderedTree.binaryTubingSeries`, `OrderedTree.binaryTubingSeries_eq_ode`,
  `OrderedTree.eq_binaryTubingSeries_of_ode`, `OrderedTree.existsUnique_binaryTubingSeries_ode`:
  formal generating series and uniqueness for the differential equation.

## References

* Michael Borinsky, Gerald V. Dunne, Karen Yeats, *Tree-tubings and the combinatorics of
  resurgent Dyson-Schwinger equations*, arXiv:2408.15883 (2024) (source licensed under CC BY
  4.0).
-/

public section

namespace OrderedTree

/-! ### 1. Bundled Unlabeled Plane Binary Tubings and Basic Instances -/

section PlaneBinaryTubings

/-- Binary tubing paired with an unlabeled plane rooted tree of exact vertex count `n`. -/
structure PlaneBinaryTubing (n : ℕ) : Type where
  /-- Underlying unlabeled plane rooted tree. -/
  tree : OrderedTree Unit
  /-- Membership proof `tree ∈ planeTreesOfSize n`. -/
  mem_planeTreesOfSize : tree ∈ planeTreesOfSize n
  /-- Underlying binary tubing of `tree.indexPreOrder`. -/
  tubing : tree.indexPreOrder.BinaryTubing

/-- Exact vertex count `x.tree.nodeCount = n` for `x : PlaneBinaryTubing n`. -/
@[simp, grind =]
theorem PlaneBinaryTubing.nodeCount_tree {n : ℕ} (x : PlaneBinaryTubing n) :
    x.tree.nodeCount = n :=
  mem_planeTreesOfSize_iff.mp x.mem_planeTreesOfSize

@[simp]
theorem PlaneBinaryTubing.tree_mk {n : ℕ} (u : OrderedTree Unit) (hu : u ∈ planeTreesOfSize n)
    (τ : u.indexPreOrder.BinaryTubing) :
    (PlaneBinaryTubing.mk u hu τ).tree = u := rfl

@[simp]
theorem PlaneBinaryTubing.tubing_mk {n : ℕ} (u : OrderedTree Unit) (hu : u ∈ planeTreesOfSize n)
    (τ : u.indexPreOrder.BinaryTubing) :
    (PlaneBinaryTubing.mk u hu τ).tubing = τ := rfl

/-- Extensionality for `PlaneBinaryTubing n`: equal underlying trees and equal tube families. -/
@[ext]
theorem PlaneBinaryTubing.ext {n : ℕ} {x y : PlaneBinaryTubing n}
    (htree : x.tree = y.tree) (htubes : x.tubing.tubes = y.tubing.tubes) : x = y := by
  rcases x with ⟨u, hu, τ⟩
  rcases y with ⟨v, hv, σ⟩
  dsimp only at htree htubes
  subst htree
  congr 1
  exact BinaryTubing.ext htubes

/-- Canonical equivalence exposing `PlaneBinaryTubing n` as a dependent sigma type. -/
def planeBinaryTubingEquivSigma (n : ℕ) :
    PlaneBinaryTubing n ≃
      (u : {u : OrderedTree Unit // u ∈ planeTreesOfSize n}) ×
        u.val.indexPreOrder.BinaryTubing where
  toFun x := ⟨⟨x.tree, x.mem_planeTreesOfSize⟩, x.tubing⟩
  invFun p := ⟨p.1.val, p.1.property, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp, grind =]
theorem planeBinaryTubingEquivSigma_apply {n : ℕ} (x : PlaneBinaryTubing n) :
    planeBinaryTubingEquivSigma n x = ⟨⟨x.tree, x.mem_planeTreesOfSize⟩, x.tubing⟩ := by rfl

@[simp, grind =]
theorem planeBinaryTubingEquivSigma_symm_apply {n : ℕ}
    (p : (u : {u : OrderedTree Unit // u ∈ planeTreesOfSize n}) ×
      u.val.indexPreOrder.BinaryTubing) :
    (planeBinaryTubingEquivSigma n).symm p =
      PlaneBinaryTubing.mk p.1.val p.1.property p.2 := by rfl

/-- Computable decidable equality on `PlaneBinaryTubing n`. -/
instance PlaneBinaryTubing.instDecidableEq (n : ℕ) : DecidableEq (PlaneBinaryTubing n) :=
  fun x y ↦ decidable_of_iff (x.tree = y.tree ∧ x.tubing.tubes = y.tubing.tubes)
    ⟨fun ⟨ht, htb⟩ ↦ PlaneBinaryTubing.ext ht htb, fun h ↦ by subst h; exact ⟨rfl, rfl⟩⟩

/-- Finite enumeration of `PlaneBinaryTubing n`. -/
instance PlaneBinaryTubing.instFintype (n : ℕ) : Fintype (PlaneBinaryTubing n) :=
  Fintype.ofEquiv _ (planeBinaryTubingEquivSigma n).symm

/-- There are no plane binary tubings on `0` vertices. -/
instance PlaneBinaryTubing.instIsEmptyZero : IsEmpty (PlaneBinaryTubing 0) :=
  ⟨fun x ↦ by have h := x.mem_planeTreesOfSize; simp at h⟩

/-- There is a unique plane binary tubing on `1` vertex, on `node () []` with tubing `{{0}}`. -/
instance PlaneBinaryTubing.instUniqueOne : Unique (PlaneBinaryTubing 1) where
  default :=
    ⟨node () [], by simp,
      ⟨{{0}}, by
        rw [isBinaryTubing_def]
        refine ⟨?_, fun U hU ↦ ?_, ?_, fun A hA hcard ↦ ?_⟩
        · rw [isLaminar_def]
          intro A hA B hB _
          simp only [Finset.mem_singleton] at hA hB
          subst hA hB
          exact Or.inl (Finset.Subset.refl _)
        · simp only [Finset.mem_singleton] at hU
          subst hU
          exact isTube_singleton (node () []).isDistinctLabels_indexPreOrder
            (by simp [indexPreOrder_def])
        · simp [indexPreOrder_def]
        · simp only [Finset.mem_singleton] at hA
          subst hA
          simp at hcard⟩⟩
  uniq x := by
    apply PlaneBinaryTubing.ext
    · have hx : x.tree ∈ ({node () []} : Finset (OrderedTree Unit)) := by
        rw [← planeTreesOfSize_one]
        exact x.mem_planeTreesOfSize
      exact Finset.mem_singleton.mp hx
    · have hx_tree : x.tree = node () [] := by
        have hx := x.mem_planeTreesOfSize
        rw [planeTreesOfSize_one, Finset.mem_singleton] at hx
        exact hx
      have hsub : ∀ U ∈ x.tubing.tubes, U = {0} := by
        intro U hU
        have hUt := x.tubing.isBinaryTubing.isTube hU
        have hU_sub := hUt.subset_vertexFinset
        rw [hx_tree] at hU_sub
        have hv0 : (node () []).indexPreOrder.vertexFinset = {0} := by
          simp [indexPreOrder_def]
        rw [hv0] at hU_sub
        have hc := Finset.card_le_card hU_sub
        rw [Finset.card_singleton] at hc
        have hpos := hUt.nonempty.card_pos
        exact Finset.eq_of_subset_of_card_le hU_sub (by rw [Finset.card_singleton]; omega)
      ext U
      rw [Finset.mem_singleton]
      refine ⟨fun hU ↦ hsub U hU, fun hEq ↦ ?_⟩
      subst hEq
      exact singleton_mem_of_isBinaryTubing x.tubing.isBinaryTubing
        (by rw [hx_tree]; simp [indexPreOrder_def])

/-- Number `N(n) = Fintype.card (PlaneBinaryTubing n)` of binary tubings of all unlabeled plane
rooted trees on `n` vertices. -/
def binaryTubingCount (n : ℕ) : ℕ :=
  Fintype.card (PlaneBinaryTubing n)

/-- Definitional characterization of `OrderedTree.binaryTubingCount`. -/
theorem binaryTubingCount_def (n : ℕ) :
    binaryTubingCount n = Fintype.card (PlaneBinaryTubing n) := by rfl

/-- Sum formula
`binaryTubingCount n = ∑ u ∈ planeTreesOfSize n, Fintype.card u.indexPreOrder.BinaryTubing`. -/
theorem binaryTubingCount_eq_sum (n : ℕ) :
    binaryTubingCount n =
      ∑ u ∈ planeTreesOfSize n, Fintype.card u.indexPreOrder.BinaryTubing := by
  rw [binaryTubingCount_def, Fintype.card_congr (planeBinaryTubingEquivSigma n), Fintype.card_sigma]
  exact Finset.sum_coe_sort (planeTreesOfSize n) fun u ↦ Fintype.card u.indexPreOrder.BinaryTubing

@[simp, grind =]
theorem binaryTubingCount_zero : binaryTubingCount 0 = 0 :=
  Fintype.card_eq_zero

@[simp, grind =]
theorem binaryTubingCount_one : binaryTubingCount 1 = 1 :=
  Fintype.card_unique

end PlaneBinaryTubings

/-! ### 2. Canonical Contour Grafting Equivalence and Structural Transport -/

section GraftingEquivalence

/-- Pre-order relabeling `σ : ℕ → ℕ` aligning the grafted pre-order tree
`x₂.tree.indexPreOrder.graftAtSlot pos (x₁.tree.indexFrom i)` with
`(x₂.tree.graftAtSlot pos x₁.tree).indexPreOrder`. -/
noncomputable def planeBinaryTubingGraftRelabel {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) : ℕ → ℕ :=
  preOrderRelabel
    (p.2.2.1.tree.indexPreOrder.graftAtSlot p.2.2.2.val (p.2.1.tree.indexFrom p.1.val))
    (p.2.2.1.tree.graftAtSlot p.2.2.2.val p.2.1.tree).indexPreOrder

/-- Definitional characterization of `OrderedTree.planeBinaryTubingGraftRelabel`. -/
theorem planeBinaryTubingGraftRelabel_def {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    planeBinaryTubingGraftRelabel p =
      preOrderRelabel
        (p.2.2.1.tree.indexPreOrder.graftAtSlot p.2.2.2.val (p.2.1.tree.indexFrom p.1.val))
        (p.2.2.1.tree.graftAtSlot p.2.2.2.val p.2.1.tree).indexPreOrder := by rfl

/-- Left-subtree vertex embedding `ι₁ : ℕ → ℕ` sending vertices of `p.2.1.tree.indexPreOrder`
into `(graftPlaneBinaryTubing p).tree.indexPreOrder`. -/
noncomputable def planeBinaryTubingGraftLeftMap {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) : ℕ → ℕ :=
  fun v ↦ planeBinaryTubingGraftRelabel p (v + p.1.val)

/-- Definitional characterization of `OrderedTree.planeBinaryTubingGraftLeftMap`. -/
theorem planeBinaryTubingGraftLeftMap_def {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    planeBinaryTubingGraftLeftMap p =
      fun v ↦ planeBinaryTubingGraftRelabel p (v + p.1.val) := by rfl

/-- Right-subtree vertex embedding `ι₂ : ℕ → ℕ` sending vertices of `p.2.2.1.tree.indexPreOrder`
into `(graftPlaneBinaryTubing p).tree.indexPreOrder`. -/
noncomputable def planeBinaryTubingGraftRightMap {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) : ℕ → ℕ :=
  planeBinaryTubingGraftRelabel p

/-- Definitional characterization of `OrderedTree.planeBinaryTubingGraftRightMap`. -/
theorem planeBinaryTubingGraftRightMap_def {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    planeBinaryTubingGraftRightMap p = planeBinaryTubingGraftRelabel p := by rfl

private theorem graft_aux_disjoint {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    Disjoint (p.2.1.tree.indexFrom p.1.val).vertexFinset
      p.2.2.1.tree.indexPreOrder.vertexFinset := by
  rw [Finset.disjoint_left]
  intro v hv₁ hv₂
  have h1 : v ∈ Finset.Ico p.1.val (p.1.val + p.2.1.tree.nodeCount) := by
    simpa [vertexFinset_indexFrom] using hv₁
  have h2 : v ∈ Finset.Ico 0 p.2.2.1.tree.nodeCount := by
    simpa [indexPreOrder_def, vertexFinset_indexFrom] using hv₂
  rw [Finset.mem_Ico] at h1 h2
  have hnc₂ : p.2.2.1.tree.nodeCount = p.1.val := p.2.2.1.nodeCount_tree
  omega

private theorem graft_aux_relabel_map {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    let u₁ := p.2.1.tree
    let u₂ := p.2.2.1.tree
    let u := u₂.graftAtSlot p.2.2.2.val u₁
    let t₁ := u₁.indexFrom p.1.val
    let t₂ := u₂.indexPreOrder
    let ttilde := t₂.graftAtSlot p.2.2.2.val t₁
    ttilde.map (planeBinaryTubingGraftRelabel p) = u.indexPreOrder ∧
      Set.InjOn (planeBinaryTubingGraftRelabel p) (ttilde.vertexFinset : Set ℕ) := by
  intro u₁ u₂ u t₁ t₂ ttilde
  have hdist : ttilde.IsDistinctLabels :=
    isDistinctLabels_graftAtSlot_of_disjoint (u₁.isDistinctLabels_indexFrom p.1.val)
      u₂.isDistinctLabels_indexPreOrder (graft_aux_disjoint p) p.2.2.2.val
  have hskel : ttilde.map (fun _ ↦ ()) = u.indexPreOrder.map (fun _ ↦ ()) := by
    rw [map_graftAtSlot, map_unit_indexFrom, map_unit_indexPreOrder, map_unit_indexPreOrder]
  have hmap : ttilde.map (planeBinaryTubingGraftRelabel p) = u.indexPreOrder :=
    map_preOrderRelabel hdist hskel
  have hinj := injOn_vertexFinset_of_map_eq u.isDistinctLabels_indexPreOrder hmap
  exact ⟨hmap, hinj⟩

/-- Construct a `PlaneBinaryTubing n` by contour grafting `x₁` into `x₂` at slot `pos` and
transporting the combined binary tubing along `planeBinaryTubingGraftRelabel`. -/
noncomputable def graftPlaneBinaryTubing {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    PlaneBinaryTubing n :=
  let i := p.1.val
  let hi := Finset.mem_Ico.mp p.1.property
  let x₁ := p.2.1
  let x₂ := p.2.2.1
  let pos := p.2.2.2
  let u₁ := x₁.tree
  let u₂ := x₂.tree
  have hu₁_nc : u₁.nodeCount = n - i := x₁.nodeCount_tree
  have hu₂_nc : u₂.nodeCount = i := x₂.nodeCount_tree
  let u := u₂.graftAtSlot pos.val u₁
  have hu_mem : u ∈ planeTreesOfSize n := by
    rw [mem_planeTreesOfSize_iff, nodeCount_graftAtSlot, hu₂_nc, hu₁_nc]
    omega
  let t₁ := u₁.indexFrom i
  let t₂ := u₂.indexPreOrder
  have ht₁_eq : u₁.indexPreOrder.map (· + i) = t₁ := indexPreOrder_map_add u₁ i
  have hadd_inj : Set.InjOn (· + i) (u₁.indexPreOrder.vertexFinset : Set ℕ) :=
    fun a _ b _ h ↦ Nat.add_right_cancel h
  have hτ₁ : t₁.IsBinaryTubing (mapTubing (· + i) x₁.tubing.tubes) := by
    rw [← ht₁_eq]
    exact isBinaryTubing_mapTubing hadd_inj x₁.tubing.isBinaryTubing
  have hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset := graft_aux_disjoint p
  have hp₁ : 1 ≤ pos.val := (Finset.mem_Icc.mp pos.property).1
  have hp₂ : pos.val ≤ t₂.slotCount := by
    rw [slotCount_indexPreOrder, slotCount_def, hu₂_nc]
    exact (Finset.mem_Icc.mp pos.property).2
  have hg := isBinaryTubing_graftAtSlot (u₁.isDistinctLabels_indexFrom i)
    u₂.isDistinctLabels_indexPreOrder hdisj hτ₁ x₂.tubing.isBinaryTubing hp₁ hp₂
  let τtilde := graftTubing t₂ t₁ x₂.tubing.tubes (mapTubing (· + i) x₁.tubing.tubes)
  have hrel := graft_aux_relabel_map p
  have hτ_bin : u.indexPreOrder.IsBinaryTubing
      (mapTubing (planeBinaryTubingGraftRelabel p) τtilde) := by
    rw [← hrel.1]
    exact isBinaryTubing_mapTubing hrel.2 hg.2.1
  PlaneBinaryTubing.mk u hu_mem ⟨mapTubing (planeBinaryTubingGraftRelabel p) τtilde, hτ_bin⟩

/-- Underlying tree of `graftPlaneBinaryTubing p`. -/
@[simp, grind =]
theorem graftPlaneBinaryTubing_tree {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    (graftPlaneBinaryTubing p).tree = p.2.2.1.tree.graftAtSlot p.2.2.2.val p.2.1.tree := by
  rfl

/-- Inverse contour subtree extraction on `PlaneBinaryTubing n` for `n ≥ 2`. -/
noncomputable def unGraftPlaneBinaryTubing {n : ℕ} (hn : 2 ≤ n)
    (x : PlaneBinaryTubing n) :
    (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1) :=
  let u := x.tree
  let t := u.indexPreOrder
  have hu_nc : u.nodeCount = n := x.nodeCount_tree
  have ht_nc : t.nodeCount = n := by rw [nodeCount_indexPreOrder, hu_nc]
  have ht_dist : t.IsDistinctLabels := u.isDistinctLabels_indexPreOrder
  have hex_ex := exists_extractSubtree_lowerPart_root ht_dist (ht_nc ▸ hn) x.tubing.isBinaryTubing
  let t₂ := hex_ex.choose
  let t₁ := hex_ex.choose_spec.choose
  let pos := hex_ex.choose_spec.choose_spec.choose
  have hex : t.extractSubtree (t.tubeRoot (t.lowerPart x.tubing.tubes t.vertexFinset)) =
      some (t₂, t₁, pos) :=
    hex_ex.choose_spec.choose_spec.choose_spec
  have hspec := of_extractSubtree_lowerPart_root ht_dist (ht_nc ▸ hn) x.tubing.isBinaryTubing hex
  let u₁ := t₁.map (fun _ ↦ ())
  let u₂ := t₂.map (fun _ ↦ ())
  have hnc_sum : t₂.nodeCount + t₁.nodeCount = n := by
    rw [← nodeCount_graftAtSlot t₂ pos t₁, hspec.2.2.2.2.2.1, ht_nc]
  let i := t₂.nodeCount
  have hi_ge : 1 ≤ i := t₂.one_le_nodeCount
  have hi_lt : i < n := by have := t₁.one_le_nodeCount; omega
  have hi_mem : i ∈ Finset.Ico 1 n := Finset.mem_Ico.mpr ⟨hi_ge, hi_lt⟩
  have hu₁_mem : u₁ ∈ planeTreesOfSize (n - i) := by
    rw [mem_planeTreesOfSize_iff, nodeCount_map]; omega
  have hu₂_mem : u₂ ∈ planeTreesOfSize i := by
    rw [mem_planeTreesOfSize_iff, nodeCount_map]
  have hpos_mem : pos ∈ Finset.Icc 1 (2 * i - 1) := by
    rw [Finset.mem_Icc]
    exact ⟨hspec.2.2.2.1, by simpa only [slotCount_def] using hspec.2.2.2.2.1⟩
  let σ₁ := preOrderRelabel t₁ u₁.indexPreOrder
  have hskel₁ : t₁.map (fun _ ↦ ()) = u₁.indexPreOrder.map (fun _ ↦ ()) := by
    rw [map_unit_indexPreOrder]
  have hσ₁_map : t₁.map σ₁ = u₁.indexPreOrder := map_preOrderRelabel hspec.1 hskel₁
  have hσ₁_inj : Set.InjOn σ₁ (t₁.vertexFinset : Set ℕ) :=
    injOn_vertexFinset_of_map_eq u₁.isDistinctLabels_indexPreOrder hσ₁_map
  have hτ₁_bin :
      u₁.indexPreOrder.IsBinaryTubing
        (mapTubing σ₁ (restrictTubing x.tubing.tubes t₁.vertexFinset)) := by
    rw [← hσ₁_map]
    exact isBinaryTubing_mapTubing hσ₁_inj hspec.2.2.2.2.2.2.2.2.1
  let σ₂ := preOrderRelabel t₂ u₂.indexPreOrder
  have hskel₂ : t₂.map (fun _ ↦ ()) = u₂.indexPreOrder.map (fun _ ↦ ()) := by
    rw [map_unit_indexPreOrder]
  have hσ₂_map : t₂.map σ₂ = u₂.indexPreOrder := map_preOrderRelabel hspec.2.1 hskel₂
  have hσ₂_inj : Set.InjOn σ₂ (t₂.vertexFinset : Set ℕ) :=
    injOn_vertexFinset_of_map_eq u₂.isDistinctLabels_indexPreOrder hσ₂_map
  have hτ₂_bin :
      u₂.indexPreOrder.IsBinaryTubing
        (mapTubing σ₂ (restrictTubing x.tubing.tubes t₂.vertexFinset)) := by
    rw [← hσ₂_map]
    exact isBinaryTubing_mapTubing hσ₂_inj hspec.2.2.2.2.2.2.2.2.2.1
  ⟨⟨i, hi_mem⟩,
    PlaneBinaryTubing.mk u₁ hu₁_mem ⟨_, hτ₁_bin⟩,
    PlaneBinaryTubing.mk u₂ hu₂_mem ⟨_, hτ₂_bin⟩,
    ⟨pos, hpos_mem⟩⟩

private theorem graft_unGraftPlaneBinaryTubing {n : ℕ} (hn : 2 ≤ n) (x : PlaneBinaryTubing n) :
    graftPlaneBinaryTubing (unGraftPlaneBinaryTubing hn x) = x := by
  set u := x.tree
  set t := u.indexPreOrder
  have hu_nc : u.nodeCount = n := x.nodeCount_tree
  have ht_nc : t.nodeCount = n := by rw [nodeCount_indexPreOrder, hu_nc]
  have ht_dist : t.IsDistinctLabels := u.isDistinctLabels_indexPreOrder
  set hex_ex := exists_extractSubtree_lowerPart_root ht_dist (ht_nc ▸ hn) x.tubing.isBinaryTubing
  set t₂ := hex_ex.choose
  set t₁ := hex_ex.choose_spec.choose
  set pos := hex_ex.choose_spec.choose_spec.choose
  have hex : t.extractSubtree (t.tubeRoot (t.lowerPart x.tubing.tubes t.vertexFinset)) =
      some (t₂, t₁, pos) :=
    hex_ex.choose_spec.choose_spec.choose_spec
  have hspec := of_extractSubtree_lowerPart_root ht_dist (ht_nc ▸ hn) x.tubing.isBinaryTubing hex
  set u₁ := t₁.map (fun _ ↦ ())
  set u₂ := t₂.map (fun _ ↦ ())
  set i := t₂.nodeCount
  have hu₂_nc : u₂.nodeCount = i := nodeCount_map _ _
  set σ₁ := preOrderRelabel t₁ u₁.indexPreOrder
  set σ₂ := preOrderRelabel t₂ u₂.indexPreOrder
  have hskel₁ : t₁.map (fun _ ↦ ()) = u₁.indexPreOrder.map (fun _ ↦ ()) := by
    rw [map_unit_indexPreOrder]
  have hskel₂ : t₂.map (fun _ ↦ ()) = u₂.indexPreOrder.map (fun _ ↦ ()) := by
    rw [map_unit_indexPreOrder]
  have hσ₁_map : t₁.map σ₁ = u₁.indexPreOrder := map_preOrderRelabel hspec.1 hskel₁
  have hσ₂_map : t₂.map σ₂ = u₂.indexPreOrder := map_preOrderRelabel hspec.2.1 hskel₂
  have hu_eq : u₂.graftAtSlot pos u₁ = u := by
    rw [← map_graftAtSlot, hspec.2.2.2.2.2.1, map_unit_indexPreOrder]
  let φ : ℕ → ℕ := fun v ↦ if v ∈ t₁.vertexFinset then σ₁ v + i else σ₂ v
  have hφ₁ : t₁.map φ = u₁.indexFrom i := by
    rw [← indexPreOrder_map_add u₁ i, ← hσ₁_map, map_comp]
    refine map_congr fun v hv ↦ ?_
    have hv' : v ∈ t₁.vertexFinset := mem_vertexFinset_iff.mpr hv
    simp only [φ, hv', ↓reduceIte, Function.comp_apply]
  have hφ₂ : t₂.map φ = u₂.indexPreOrder := by
    rw [← hσ₂_map]
    refine map_congr fun v hv ↦ ?_
    have hv' : v ∈ t₂.vertexFinset := mem_vertexFinset_iff.mpr hv
    have hv_not : v ∉ t₁.vertexFinset := Finset.disjoint_right.mp hspec.2.2.1 hv'
    simp only [φ, hv_not, ↓reduceIte]
  set ttilde := u₂.indexPreOrder.graftAtSlot pos (u₁.indexFrom i)
  have hφ_map : t.map φ = ttilde := by
    calc t.map φ = (t₂.graftAtSlot pos t₁).map φ := by rw [hspec.2.2.2.2.2.1]
      _ = (t₂.map φ).graftAtSlot pos (t₁.map φ) := map_graftAtSlot φ t₂ pos t₁
      _ = ttilde := by rw [hφ₁, hφ₂]
  have hskel_tilde :
      ttilde.map (fun _ ↦ ()) = (u₂.graftAtSlot pos u₁).indexPreOrder.map (fun _ ↦ ()) := by
    rw [← hφ_map, map_comp]
    change t.map (fun _ ↦ ()) = (u₂.graftAtSlot pos u₁).indexPreOrder.map (fun _ ↦ ())
    rw [map_unit_indexPreOrder, map_unit_indexPreOrder, hu_eq]
  have htilde_dist : ttilde.IsDistinctLabels := by
    refine isDistinctLabels_graftAtSlot_of_disjoint (u₁.isDistinctLabels_indexFrom i)
      u₂.isDistinctLabels_indexPreOrder ?_ pos
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    have h1 : v ∈ Finset.Ico i (i + u₁.nodeCount) := by
      simpa [vertexFinset_indexFrom] using hv₁
    have h2 : v ∈ Finset.Ico 0 u₂.nodeCount := by
      simpa [indexPreOrder_def, vertexFinset_indexFrom] using hv₂
    rw [Finset.mem_Ico] at h1 h2
    omega
  set σ := preOrderRelabel ttilde (u₂.graftAtSlot pos u₁).indexPreOrder
  have hσ_map : ttilde.map σ = (u₂.graftAtSlot pos u₁).indexPreOrder :=
    map_preOrderRelabel htilde_dist hskel_tilde
  have hcomp_map : t.map (σ ∘ φ) = t := by
    rw [← map_comp, hφ_map, hσ_map, hu_eq]
  have hcomp_id : ∀ v ∈ t.vertexFinset, (σ ∘ φ) v = v := by
    have hpre : t.preOrderLabels.map (σ ∘ φ) = t.preOrderLabels := by
      rw [← preOrderLabels_map, hcomp_map]
    intro v hv
    exact eqOn_of_map_eq_map (hpre.trans (List.map_id _).symm) v (mem_vertexFinset_iff.mp hv)
  dsimp only [unGraftPlaneBinaryTubing, graftPlaneBinaryTubing]
  refine PlaneBinaryTubing.ext hu_eq ?_
  dsimp only
  have hτ₁_sub : ∀ A ∈ restrictTubing x.tubing.tubes t₁.vertexFinset, A ⊆ t₁.vertexFinset :=
    fun A hA ↦ (mem_restrictTubing_iff.mp hA).2
  have hτ₂_sub : ∀ A ∈ restrictTubing x.tubing.tubes t₂.vertexFinset, A ⊆ t₂.vertexFinset :=
    fun A hA ↦ (mem_restrictTubing_iff.mp hA).2
  have hτ₁_eq :
      mapTubing (· + i) (mapTubing σ₁ (restrictTubing x.tubing.tubes t₁.vertexFinset)) =
        mapTubing φ (restrictTubing x.tubing.tubes t₁.vertexFinset) := by
    rw [mapTubing_comp]
    refine mapTubing_congr (fun v hv ↦ ?_) hτ₁_sub
    simp only [φ, hv, ↓reduceIte, Function.comp_apply]
  have hτ₂_eq :
      mapTubing σ₂ (restrictTubing x.tubing.tubes t₂.vertexFinset) =
        mapTubing φ (restrictTubing x.tubing.tubes t₂.vertexFinset) := by
    refine mapTubing_congr (fun v hv ↦ ?_) hτ₂_sub
    have hv_not : v ∉ t₁.vertexFinset := Finset.disjoint_right.mp hspec.2.2.1 hv
    simp only [φ, hv_not, ↓reduceIte]
  have hV₁ : (u₁.indexFrom i).vertexFinset = t₁.vertexFinset.image φ := by
    rw [← hφ₁, vertexFinset_map]
  have hV₂ : u₂.indexPreOrder.vertexFinset = t₂.vertexFinset.image φ := by
    rw [← hφ₂, vertexFinset_map]
  have htilde_eq :
      graftTubing u₂.indexPreOrder (u₁.indexFrom i)
          (mapTubing σ₂ (restrictTubing x.tubing.tubes t₂.vertexFinset))
          (mapTubing (· + i) (mapTubing σ₁ (restrictTubing x.tubing.tubes t₁.vertexFinset))) =
        mapTubing φ x.tubing.tubes := by
    rw [hτ₁_eq, hτ₂_eq]
    conv_rhs => rw [hspec.2.2.2.2.2.2.2.2.2.2]
    ext A
    simp only [mem_graftTubing_iff, mem_mapTubing_iff, Finset.mem_insert, Finset.mem_union,
      hV₁, hV₂]
    constructor
    · rintro (rfl | ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
      · refine ⟨t.vertexFinset, Or.inl rfl, ?_⟩
        rw [← hspec.2.2.2.2.2.1, vertexFinset_graftAtSlot, Finset.image_union]
      · exact ⟨B, Or.inr (Or.inl hB), rfl⟩
      · exact ⟨B, Or.inr (Or.inr hB), rfl⟩
    · rintro ⟨B, hB, rfl⟩
      rcases hB with rfl | hB₁ | hB₂
      · refine Or.inl ?_
        rw [← hspec.2.2.2.2.2.1, vertexFinset_graftAtSlot, Finset.image_union]
      · exact Or.inr (Or.inl ⟨B, hB₁, rfl⟩)
      · exact Or.inr (Or.inr ⟨B, hB₂, rfl⟩)
  change mapTubing (planeBinaryTubingGraftRelabel _) _ = x.tubing.tubes
  have hrel_eq :
      ∀ (h₁ : i ∈ Finset.Ico 1 n) (h₂ : u₁ ∈ planeTreesOfSize (n - i))
        (h₃ : u₂ ∈ planeTreesOfSize i) (h₄ : pos ∈ Finset.Icc 1 (2 * i - 1)) τ₁ τ₂,
        planeBinaryTubingGraftRelabel ⟨⟨i, h₁⟩, ⟨u₁, h₂, τ₁⟩, ⟨u₂, h₃, τ₂⟩, ⟨pos, h₄⟩⟩ = σ :=
    fun _ _ _ _ _ _ ↦ rfl
  rw [hrel_eq _ _ _ _ _ _, htilde_eq, mapTubing_comp]
  have hfinal : mapTubing (σ ∘ φ) x.tubing.tubes = mapTubing id x.tubing.tubes :=
    mapTubing_congr hcomp_id fun A hA ↦ (x.tubing.isBinaryTubing.isTube hA).subset_vertexFinset
  rw [hfinal, mapTubing_id]

private theorem unGraft_graftPlaneBinaryTubing {n : ℕ} (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    unGraftPlaneBinaryTubing hn (graftPlaneBinaryTubing p) = p := by
  rcases p with ⟨⟨i, hi⟩, x₁, x₂, ⟨pos, hpos⟩⟩
  set u₁ := x₁.tree
  set u₂ := x₂.tree
  have hu₁_nc : u₁.nodeCount = n - i := x₁.nodeCount_tree
  have hu₂_nc : u₂.nodeCount = i := x₂.nodeCount_tree
  set u := u₂.graftAtSlot pos u₁
  set t₁ := u₁.indexFrom i
  set t₂ := u₂.indexPreOrder
  have ht₁_eq : u₁.indexPreOrder.map (· + i) = t₁ := indexPreOrder_map_add u₁ i
  have hadd_inj : Set.InjOn (· + i) (u₁.indexPreOrder.vertexFinset : Set ℕ) :=
    fun a _ b _ h ↦ Nat.add_right_cancel h
  have hτ₁ : t₁.IsBinaryTubing (mapTubing (· + i) x₁.tubing.tubes) := by
    rw [← ht₁_eq]
    exact isBinaryTubing_mapTubing hadd_inj x₁.tubing.isBinaryTubing
  have hdisj : Disjoint t₁.vertexFinset t₂.vertexFinset :=
    graft_aux_disjoint ⟨⟨i, hi⟩, x₁, x₂, ⟨pos, hpos⟩⟩
  have hp₁ : 1 ≤ pos := (Finset.mem_Icc.mp hpos).1
  have hp₂ : pos ≤ t₂.slotCount := by
    rw [slotCount_indexPreOrder, slotCount_def, hu₂_nc]
    exact (Finset.mem_Icc.mp hpos).2
  set ttilde := t₂.graftAtSlot pos t₁
  set τtilde := graftTubing t₂ t₁ x₂.tubing.tubes (mapTubing (· + i) x₁.tubing.tubes)
  set σ := planeBinaryTubingGraftRelabel ⟨⟨i, hi⟩, x₁, x₂, ⟨pos, hpos⟩⟩
  have hrel := graft_aux_relabel_map ⟨⟨i, hi⟩, x₁, x₂, ⟨pos, hpos⟩⟩
  have hσ_map : ttilde.map σ = u.indexPreOrder := hrel.1
  have hσ_inj : Set.InjOn σ (ttilde.vertexFinset : Set ℕ) := hrel.2
  have hσ_inj₁ : Set.InjOn σ (t₁.vertexFinset : Set ℕ) :=
    hσ_inj.mono (by rw [vertexFinset_graftAtSlot]; exact Finset.subset_union_left)
  have hσ_inj₂ : Set.InjOn σ (t₂.vertexFinset : Set ℕ) :=
    hσ_inj.mono (by rw [vertexFinset_graftAtSlot]; exact Finset.subset_union_right)
  set s₁ := t₁.map σ
  set s₂ := t₂.map σ
  set στ₁ := mapTubing σ (mapTubing (· + i) x₁.tubing.tubes)
  set στ₂ := mapTubing σ x₂.tubing.tubes
  have hs₁_dist : s₁.IsDistinctLabels :=
    isDistinctLabels_map_of_injOn (u₁.isDistinctLabels_indexFrom i) hσ_inj₁
  have hs₂_dist : s₂.IsDistinctLabels :=
    isDistinctLabels_map_of_injOn u₂.isDistinctLabels_indexPreOrder hσ_inj₂
  have hs_disj : Disjoint s₁.vertexFinset s₂.vertexFinset := by
    rw [vertexFinset_map, vertexFinset_map, Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.mp hy₂
    have hv_eq : v₂ = v₁ := hσ_inj
      (by rw [vertexFinset_graftAtSlot]; exact Finset.mem_union_right _ hv₂)
      (by rw [vertexFinset_graftAtSlot]; exact Finset.mem_union_left _ hv₁) hEq
    exact Finset.disjoint_left.mp hdisj hv₁ (hv_eq ▸ hv₂)
  have hστ₁_bin : s₁.IsBinaryTubing στ₁ := isBinaryTubing_mapTubing hσ_inj₁ hτ₁
  have hστ₂_bin : s₂.IsBinaryTubing στ₂ :=
    isBinaryTubing_mapTubing hσ_inj₂ x₂.tubing.isBinaryTubing
  have hs_graft : s₂.graftAtSlot pos s₁ = u.indexPreOrder := by
    rw [← map_graftAtSlot, hσ_map]
  have hs_tubing : graftTubing s₂ s₁ στ₂ στ₁ = mapTubing σ τtilde := by
    ext A
    dsimp only [στ₁, στ₂, τtilde]
    simp only [mem_graftTubing_iff, mem_mapTubing_iff]
    constructor
    · rintro (rfl | ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
      · refine ⟨t₁.vertexFinset ∪ t₂.vertexFinset, Or.inl rfl, ?_⟩
        rw [vertexFinset_map, vertexFinset_map, Finset.image_union, Finset.union_comm]
      · exact ⟨B, Or.inr (Or.inl hB), rfl⟩
      · exact ⟨B, Or.inr (Or.inr hB), rfl⟩
    · rintro ⟨B, hB, rfl⟩
      rcases hB with rfl | hB₁ | hB₂
      · exact Or.inl (by rw [vertexFinset_map, vertexFinset_map, Finset.image_union,
          Finset.union_comm])
      · exact Or.inr (Or.inl ⟨B, hB₁, rfl⟩)
      · exact Or.inr (Or.inr ⟨B, hB₂, rfl⟩)
  have hps₂ : pos ≤ s₂.slotCount := by
    rw [slotCount_map]
    exact hp₂
  obtain ⟨hex_eq, hres₁, hres₂⟩ :=
    extractSubtree_eq_of_graftAtSlot_graftTubing hs₁_dist hs₂_dist hs_disj hστ₁_bin hστ₂_bin
      hp₁ hps₂ hs_graft hs_tubing
  dsimp only [unGraftPlaneBinaryTubing]
  set hex_ex := exists_extractSubtree_lowerPart_root u.isDistinctLabels_indexPreOrder
    (by rw [nodeCount_indexPreOrder, nodeCount_graftAtSlot, hu₂_nc, hu₁_nc]; omega)
    (graftPlaneBinaryTubing ⟨⟨i, hi⟩, x₁, x₂, ⟨pos, hpos⟩⟩).tubing.isBinaryTubing
  have hex_match :
      u.indexPreOrder.extractSubtree
          (u.indexPreOrder.tubeRoot
            (u.indexPreOrder.lowerPart (mapTubing σ τtilde) u.indexPreOrder.vertexFinset)) =
        some (s₂, s₁, pos) :=
    hex_eq
  have hex_chosen := hex_ex.choose_spec.choose_spec.choose_spec
  change u.indexPreOrder.extractSubtree
      (u.indexPreOrder.tubeRoot
        (u.indexPreOrder.lowerPart (mapTubing σ τtilde) u.indexPreOrder.vertexFinset)) =
      some (hex_ex.choose, hex_ex.choose_spec.choose,
        hex_ex.choose_spec.choose_spec.choose) at hex_chosen
  rw [hex_match] at hex_chosen
  rcases Option.some.inj hex_chosen with hProd
  rcases Prod.mk.inj hProd with ⟨ht₂_eq, hProd'⟩
  rcases Prod.mk.inj hProd' with ⟨ht₁_eq, hpos_eq⟩
  have hi_eq : hex_ex.choose.nodeCount = i := by
    rw [← ht₂_eq, nodeCount_map, nodeCount_indexPreOrder, hu₂_nc]
  have hu₁_eq : hex_ex.choose_spec.choose.map (fun _ ↦ ()) = u₁ := by
    rw [← ht₁_eq, map_comp]
    change t₁.map (fun _ ↦ ()) = u₁
    exact map_unit_indexFrom u₁ i
  have hu₂_eq : hex_ex.choose.map (fun _ ↦ ()) = u₂ := by
    rw [← ht₂_eq, map_comp]
    change t₂.map (fun _ ↦ ()) = u₂
    exact map_unit_indexPreOrder u₂
  have hcomp₁ :
      ∀ v ∈ u₁.indexPreOrder.vertexFinset,
        ((preOrderRelabel s₁ u₁.indexPreOrder ∘ σ) ∘ (· + i)) v = id v := by
    have hskel_s₁ : s₁.map (fun _ ↦ ()) = u₁.indexPreOrder.map (fun _ ↦ ()) := by
      rw [map_comp]
      change t₁.map (fun _ ↦ ()) = u₁.indexPreOrder.map (fun _ ↦ ())
      rw [map_unit_indexFrom, map_unit_indexPreOrder]
    have hs₁_map : s₁.map (preOrderRelabel s₁ u₁.indexPreOrder) = u₁.indexPreOrder :=
      map_preOrderRelabel hs₁_dist hskel_s₁
    have hfull : u₁.indexPreOrder.map ((preOrderRelabel s₁ u₁.indexPreOrder ∘ σ) ∘ (· + i)) =
        u₁.indexPreOrder := by
      rw [← map_comp, indexPreOrder_map_add u₁ i, ← map_comp]
      exact hs₁_map
    have hpre : u₁.indexPreOrder.preOrderLabels.map
        ((preOrderRelabel s₁ u₁.indexPreOrder ∘ σ) ∘ (· + i)) =
        u₁.indexPreOrder.preOrderLabels := by
      rw [← preOrderLabels_map, hfull]
    intro v hv
    exact eqOn_of_map_eq_map (hpre.trans (List.map_id _).symm) v (mem_vertexFinset_iff.mp hv)
  have hcomp₂ :
      ∀ v ∈ u₂.indexPreOrder.vertexFinset,
        (preOrderRelabel s₂ u₂.indexPreOrder ∘ σ) v = id v := by
    have hskel_s₂ : s₂.map (fun _ ↦ ()) = u₂.indexPreOrder.map (fun _ ↦ ()) := by
      dsimp only [s₂]
      rw [map_comp]
    have hs₂_map : s₂.map (preOrderRelabel s₂ u₂.indexPreOrder) = u₂.indexPreOrder :=
      map_preOrderRelabel hs₂_dist hskel_s₂
    have hfull : u₂.indexPreOrder.map (preOrderRelabel s₂ u₂.indexPreOrder ∘ σ) =
        u₂.indexPreOrder := by
      rw [← map_comp]
      exact hs₂_map
    have hpre : u₂.indexPreOrder.preOrderLabels.map
        (preOrderRelabel s₂ u₂.indexPreOrder ∘ σ) = u₂.indexPreOrder.preOrderLabels := by
      rw [← preOrderLabels_map, hfull]
    intro v hv
    exact eqOn_of_map_eq_map (hpre.trans (List.map_id _).symm) v (mem_vertexFinset_iff.mp hv)
  have hdep_eq :
      ∀ {k₁ k₂ : ℕ} (hk₁ : k₁ ∈ Finset.Ico 1 n) (hk₂ : k₂ ∈ Finset.Ico 1 n) (hk : k₁ = k₂)
        (a₁ : PlaneBinaryTubing (n - k₁) × PlaneBinaryTubing k₁ × Finset.Icc 1 (2 * k₁ - 1))
        (a₂ : PlaneBinaryTubing (n - k₂) × PlaneBinaryTubing k₂ × Finset.Icc 1 (2 * k₂ - 1)),
        a₁.1.tree = a₂.1.tree → a₁.1.tubing.tubes = a₂.1.tubing.tubes →
        a₁.2.1.tree = a₂.2.1.tree → a₁.2.1.tubing.tubes = a₂.2.1.tubing.tubes →
        a₁.2.2.val = a₂.2.2.val →
        (⟨⟨k₁, hk₁⟩, a₁⟩ :
          (j : Finset.Ico 1 n) × PlaneBinaryTubing (n - j.val) ×
            PlaneBinaryTubing j.val × Finset.Icc 1 (2 * j.val - 1)) =
          ⟨⟨k₂, hk₂⟩, a₂⟩ := by
    intro k₁ k₂ hk₁ hk₂ hk
    subst hk
    intro a₁ a₂ ht1 htt1 ht2 htt2 hp
    congr 1
    exact Prod.ext (PlaneBinaryTubing.ext ht1 htt1)
      (Prod.ext (PlaneBinaryTubing.ext ht2 htt2) (Subtype.ext hp))
  refine hdep_eq _ hi hi_eq _ _ hu₁_eq ?_ hu₂_eq ?_ hpos_eq.symm
  · dsimp only
    have hsub₁ : ∀ A ∈ x₁.tubing.tubes, A ⊆ u₁.indexPreOrder.vertexFinset :=
      fun A hA ↦ (x₁.tubing.isBinaryTubing.isTube hA).subset_vertexFinset
    change mapTubing
        (preOrderRelabel hex_ex.choose_spec.choose
          (hex_ex.choose_spec.choose.map (fun _ ↦ ())).indexPreOrder)
        (restrictTubing (mapTubing σ τtilde) hex_ex.choose_spec.choose.vertexFinset) =
      x₁.tubing.tubes
    rw [hu₁_eq, ← ht₁_eq, ← hres₁]
    change mapTubing (preOrderRelabel s₁ u₁.indexPreOrder)
        (mapTubing σ (mapTubing (· + i) x₁.tubing.tubes)) =
      x₁.tubing.tubes
    rw [mapTubing_comp, mapTubing_comp]
    exact (mapTubing_congr hcomp₁ hsub₁).trans (mapTubing_id _)
  · dsimp only
    have hsub₂ : ∀ A ∈ x₂.tubing.tubes, A ⊆ u₂.indexPreOrder.vertexFinset :=
      fun A hA ↦ (x₂.tubing.isBinaryTubing.isTube hA).subset_vertexFinset
    change mapTubing
        (preOrderRelabel hex_ex.choose (hex_ex.choose.map (fun _ ↦ ())).indexPreOrder)
        (restrictTubing (mapTubing σ τtilde) hex_ex.choose.vertexFinset) =
      x₂.tubing.tubes
    rw [hu₂_eq, ← ht₂_eq, ← hres₂]
    change mapTubing (preOrderRelabel s₂ u₂.indexPreOrder) (mapTubing σ x₂.tubing.tubes) =
      x₂.tubing.tubes
    rw [mapTubing_comp]
    exact (mapTubing_congr hcomp₂ hsub₂).trans (mapTubing_id _)

/-- **Canonical grafting equivalence ( part 1)**:
for every `n ≥ 2`, contour grafting induces a canonical bijection between
`Σ i: Finset.Ico 1 n, PlaneBinaryTubing (n - i) × PlaneBinaryTubing i × Finset.Icc 1 (2 * i - 1)`
and `PlaneBinaryTubing n`. -/
noncomputable def planeBinaryTubingGraftEquiv (n : ℕ) (hn : 2 ≤ n) :
    ((i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) ≃ PlaneBinaryTubing n where
  toFun := graftPlaneBinaryTubing
  invFun := unGraftPlaneBinaryTubing hn
  left_inv := unGraft_graftPlaneBinaryTubing hn
  right_inv := graft_unGraftPlaneBinaryTubing hn

/-- Definitional evaluation of `planeBinaryTubingGraftEquiv` via `graftPlaneBinaryTubing`. -/
theorem planeBinaryTubingGraftEquiv_apply (n : ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    planeBinaryTubingGraftEquiv n hn p = graftPlaneBinaryTubing p := by rfl

/-- Definitional evaluation of `(planeBinaryTubingGraftEquiv n hn).symm` via
`unGraftPlaneBinaryTubing`. -/
theorem planeBinaryTubingGraftEquiv_symm_apply (n : ℕ) (hn : 2 ≤ n) (x : PlaneBinaryTubing n) :
    (planeBinaryTubingGraftEquiv n hn).symm x = unGraftPlaneBinaryTubing hn x := by rfl

/-- Underlying unlabeled tree of `planeBinaryTubingGraftEquiv n hn p`. -/
@[simp, grind =]
theorem planeBinaryTubingGraftEquiv_tree (n : ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    (planeBinaryTubingGraftEquiv n hn p).tree =
      p.2.2.1.tree.graftAtSlot p.2.2.2.val p.2.1.tree := by
  rw [planeBinaryTubingGraftEquiv_apply, graftPlaneBinaryTubing_tree]

/-- `planeBinaryTubingGraftLeftMap p` is injective on `p.2.1.tree.indexPreOrder.vertexFinset`. -/
theorem planeBinaryTubingGraft_injOn_left {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    Set.InjOn (planeBinaryTubingGraftLeftMap p)
      (p.2.1.tree.indexPreOrder.vertexFinset : Set ℕ) := by
  have hrel := graft_aux_relabel_map p
  have hsub₁ : (p.2.1.tree.indexFrom p.1.val).vertexFinset ⊆
      (p.2.2.1.tree.indexPreOrder.graftAtSlot p.2.2.2.val
        (p.2.1.tree.indexFrom p.1.val)).vertexFinset := by
    rw [vertexFinset_graftAtSlot]
    exact Finset.subset_union_left
  have hinj₁ : Set.InjOn (planeBinaryTubingGraftRelabel p)
      ((p.2.1.tree.indexFrom p.1.val).vertexFinset : Set ℕ) :=
    hrel.2.mono hsub₁
  intro a ha b hb hEq
  have ha' : a + p.1.val ∈ (p.2.1.tree.indexFrom p.1.val).vertexFinset := by
    rw [← indexPreOrder_map_add p.2.1.tree p.1.val, vertexFinset_map]
    exact Finset.mem_image_of_mem _ ha
  have hb' : b + p.1.val ∈ (p.2.1.tree.indexFrom p.1.val).vertexFinset := by
    rw [← indexPreOrder_map_add p.2.1.tree p.1.val, vertexFinset_map]
    exact Finset.mem_image_of_mem _ hb
  exact Nat.add_right_cancel (hinj₁ ha' hb' hEq)

/-- `planeBinaryTubingGraftRightMap p` is injective on `p.2.2.1.tree.indexPreOrder.vertexFinset`.
-/
theorem planeBinaryTubingGraft_injOn_right {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    Set.InjOn (planeBinaryTubingGraftRightMap p)
      (p.2.2.1.tree.indexPreOrder.vertexFinset : Set ℕ) := by
  have hrel := graft_aux_relabel_map p
  have hsub₂ : p.2.2.1.tree.indexPreOrder.vertexFinset ⊆
      (p.2.2.1.tree.indexPreOrder.graftAtSlot p.2.2.2.val
        (p.2.1.tree.indexFrom p.1.val)).vertexFinset := by
    rw [vertexFinset_graftAtSlot]
    exact Finset.subset_union_right
  exact hrel.2.mono hsub₂

/-- `planeBinaryTubingGraftRightMap p` fixes the root label `0`. -/
@[simp, grind =]
theorem planeBinaryTubingGraftRightMap_zero {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    planeBinaryTubingGraftRightMap p 0 = 0 := by
  rw [planeBinaryTubingGraftRightMap_def, planeBinaryTubingGraftRelabel_def]
  have hroot : (p.2.2.1.tree.indexPreOrder.graftAtSlot p.2.2.2.val
      (p.2.1.tree.indexFrom p.1.val)).label = 0 := by
    rw [label_graftAtSlot, label_indexPreOrder]
  conv_lhs => rw [← hroot]
  rw [preOrderRelabel_label, label_indexPreOrder]

private theorem graft_mapped_subtrees_spec {n : ℕ}
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    let ι₁ := planeBinaryTubingGraftLeftMap p
    let ι₂ := planeBinaryTubingGraftRightMap p
    let s₁ := p.2.1.tree.indexPreOrder.map ι₁
    let s₂ := p.2.2.1.tree.indexPreOrder.map ι₂
    let στ₁ := mapTubing ι₁ p.2.1.tubing.tubes
    let στ₂ := mapTubing ι₂ p.2.2.1.tubing.tubes
    s₁.IsDistinctLabels ∧ s₂.IsDistinctLabels ∧ Disjoint s₁.vertexFinset s₂.vertexFinset ∧
      s₁.IsBinaryTubing στ₁ ∧ s₂.IsBinaryTubing στ₂ ∧
      s₂.graftAtSlot p.2.2.2.val s₁ = (graftPlaneBinaryTubing p).tree.indexPreOrder ∧
      graftTubing s₂ s₁ στ₂ στ₁ = (graftPlaneBinaryTubing p).tubing.tubes := by
  intro ι₁ ι₂ s₁ s₂ στ₁ στ₂
  have hrel := graft_aux_relabel_map p
  have hinj₁ := planeBinaryTubingGraft_injOn_left p
  have hinj₂ := planeBinaryTubingGraft_injOn_right p
  have hs₁_dist : s₁.IsDistinctLabels :=
    isDistinctLabels_map_of_injOn p.2.1.tree.isDistinctLabels_indexPreOrder hinj₁
  have hs₂_dist : s₂.IsDistinctLabels :=
    isDistinctLabels_map_of_injOn p.2.2.1.tree.isDistinctLabels_indexPreOrder hinj₂
  have hs_disj : Disjoint s₁.vertexFinset s₂.vertexFinset := by
    rw [vertexFinset_map, vertexFinset_map, Finset.disjoint_left]
    intro y hy₁ hy₂
    obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hy₁
    obtain ⟨v₂, hv₂, hEq⟩ := Finset.mem_image.mp hy₂
    have hv₁' : v₁ + p.1.val ∈ (p.2.1.tree.indexFrom p.1.val).vertexFinset := by
      rw [← indexPreOrder_map_add p.2.1.tree p.1.val, vertexFinset_map]
      exact Finset.mem_image_of_mem _ hv₁
    have hEq_v : v₂ = v₁ + p.1.val := hrel.2
      (by rw [vertexFinset_graftAtSlot]; exact Finset.mem_union_right _ hv₂)
      (by rw [vertexFinset_graftAtSlot]; exact Finset.mem_union_left _ hv₁') hEq
    exact Finset.disjoint_left.mp (graft_aux_disjoint p) hv₁' (hEq_v ▸ hv₂)
  have hs₁_bin : s₁.IsBinaryTubing στ₁ :=
    isBinaryTubing_mapTubing hinj₁ p.2.1.tubing.isBinaryTubing
  have hs₂_bin : s₂.IsBinaryTubing στ₂ :=
    isBinaryTubing_mapTubing hinj₂ p.2.2.1.tubing.isBinaryTubing
  have hs₁_eq : s₁ = (p.2.1.tree.indexFrom p.1.val).map (planeBinaryTubingGraftRelabel p) := by
    dsimp only [s₁, ι₁]
    rw [← indexPreOrder_map_add p.2.1.tree p.1.val, map_comp]
    rfl
  have hs_graft :
      s₂.graftAtSlot p.2.2.2.val s₁ = (graftPlaneBinaryTubing p).tree.indexPreOrder := by
    rw [graftPlaneBinaryTubing_tree, hs₁_eq]
    dsimp only [s₂, ι₂, planeBinaryTubingGraftRightMap]
    rw [← map_graftAtSlot]
    exact hrel.1
  have hs_tubing : graftTubing s₂ s₁ στ₂ στ₁ = (graftPlaneBinaryTubing p).tubing.tubes := by
    dsimp only [graftPlaneBinaryTubing]
    have hV₁ : s₁.vertexFinset =
        (p.2.1.tree.indexFrom p.1.val).vertexFinset.image (planeBinaryTubingGraftRelabel p) := by
      rw [hs₁_eq, vertexFinset_map]
    have hV₂ : s₂.vertexFinset =
        p.2.2.1.tree.indexPreOrder.vertexFinset.image (planeBinaryTubingGraftRelabel p) := by
      rw [vertexFinset_map]; rfl
    have hτ₁_eq : στ₁ = mapTubing (planeBinaryTubingGraftRelabel p)
        (mapTubing (· + p.1.val) p.2.1.tubing.tubes) := by
      dsimp only [στ₁, ι₁]
      rw [mapTubing_comp]
      rfl
    ext A
    dsimp only [στ₂]
    simp only [mem_graftTubing_iff, mem_mapTubing_iff, hV₁, hV₂, hτ₁_eq]
    constructor
    · rintro (rfl | ⟨B, hB, rfl⟩ | ⟨B, hB, rfl⟩)
      · refine ⟨(p.2.1.tree.indexFrom p.1.val).vertexFinset ∪
            p.2.2.1.tree.indexPreOrder.vertexFinset,
          Or.inl rfl, ?_⟩
        rw [Finset.image_union]
      · exact ⟨B, Or.inr (Or.inl hB), rfl⟩
      · exact ⟨B, Or.inr (Or.inr hB), rfl⟩
    · rintro ⟨B, hB, rfl⟩
      rcases hB with rfl | hB₁ | hB₂
      · exact Or.inl (by rw [Finset.image_union])
      · exact Or.inr (Or.inl ⟨B, hB₁, rfl⟩)
      · exact Or.inr (Or.inr ⟨B, hB₂, rfl⟩)
  exact ⟨hs₁_dist, hs₂_dist, hs_disj, hs₁_bin, hs₂_bin, hs_graft, hs_tubing⟩

/-- Partition of `(planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.vertexFinset` into the
disjoint images under `planeBinaryTubingGraftLeftMap p` and `planeBinaryTubingGraftRightMap p`. -/
theorem planeBinaryTubingGraftEquiv_vertexFinset_partition (n : ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    Disjoint (p.2.1.tree.indexPreOrder.vertexFinset.image (planeBinaryTubingGraftLeftMap p))
        (p.2.2.1.tree.indexPreOrder.vertexFinset.image (planeBinaryTubingGraftRightMap p)) ∧
      (planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.vertexFinset =
        p.2.1.tree.indexPreOrder.vertexFinset.image (planeBinaryTubingGraftLeftMap p) ∪
          p.2.2.1.tree.indexPreOrder.vertexFinset.image (planeBinaryTubingGraftRightMap p) := by
  obtain ⟨_, _, hs_disj, _, _, hs_graft, _⟩ := graft_mapped_subtrees_spec p
  rw [vertexFinset_map, vertexFinset_map] at hs_disj
  refine ⟨hs_disj, ?_⟩
  rw [planeBinaryTubingGraftEquiv_apply, ← hs_graft, vertexFinset_graftAtSlot,
    vertexFinset_map, vertexFinset_map]

/-- Explicit `graftTubing` formula for the tube family of `planeBinaryTubingGraftEquiv n hn p`. -/
theorem planeBinaryTubingGraftEquiv_tubing_tubes (n : ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    (planeBinaryTubingGraftEquiv n hn p).tubing.tubes =
      graftTubing
        (p.2.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftRightMap p))
        (p.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftLeftMap p))
        (mapTubing (planeBinaryTubingGraftRightMap p) p.2.2.1.tubing.tubes)
        (mapTubing (planeBinaryTubingGraftLeftMap p) p.2.1.tubing.tubes) := by
  exact (graft_mapped_subtrees_spec p).2.2.2.2.2.2.symm

/-- `planeBinaryTubingGraftLeftMap p` transports `tubeRoot` for every left tube `C`. -/
theorem planeBinaryTubingGraftEquiv_tubeRoot_left (n : ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1))
    {C : Finset ℕ} (hC : p.2.1.tree.indexPreOrder.IsTube C) :
    (planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.tubeRoot
        (C.image (planeBinaryTubingGraftLeftMap p)) =
      planeBinaryTubingGraftLeftMap p (p.2.1.tree.indexPreOrder.tubeRoot C) := by
  obtain ⟨_, _, _, _, _, hs_graft, _⟩ := graft_mapped_subtrees_spec p
  have hinj₁ := planeBinaryTubingGraft_injOn_left p
  have hrel := graft_aux_relabel_map p
  have ht_dist := (planeBinaryTubingGraftEquiv n hn p).tree.isDistinctLabels_indexPreOrder
  have hC_map : (p.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftLeftMap p)).IsTube
      (C.image (planeBinaryTubingGraftLeftMap p)) :=
    (isTube_map_image_iff hinj₁ hC.subset_vertexFinset).mpr hC
  have hC_graft : (planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.IsTube
      (C.image (planeBinaryTubingGraftLeftMap p)) := by
    rw [planeBinaryTubingGraftEquiv_apply, ← hs_graft]
    have hdisj := (graft_mapped_subtrees_spec p).2.2.1
    rw [isTube_def, vertexFinset_graftAtSlot]
    have hsub_left : C.image (planeBinaryTubingGraftLeftMap p) ⊆
        (p.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftLeftMap p)).vertexFinset :=
      hC_map.subset_vertexFinset
    refine ⟨hC_map.nonempty, hsub_left.trans Finset.subset_union_left, ?_⟩
    have hind : ((p.2.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftRightMap p)).graftAtSlot
        p.2.2.2.val (p.2.1.tree.indexPreOrder.map
        (planeBinaryTubingGraftLeftMap p))).inducedEdgeFinset
          (C.image (planeBinaryTubingGraftLeftMap p)) =
        (p.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftLeftMap p)).inducedEdgeFinset
          (C.image (planeBinaryTubingGraftLeftMap p)) := by
      ext ⟨a, b⟩
      simp only [mem_inducedEdgeFinset_iff, edgeFinset_graftAtSlot, Finset.mem_insert,
        Finset.mem_union, Prod.mk.injEq]
      refine ⟨fun ⟨h, ha, hb⟩ ↦ ⟨?_, ha, hb⟩, fun ⟨h, ha, hb⟩ ↦ ⟨Or.inr (Or.inl h), ha, hb⟩⟩
      rcases h with ⟨rfl, rfl⟩ | h₁ | h₂
      · exact absurd (hsub_left hb) (Finset.disjoint_right.mp hdisj
          (mem_vertexFinset_iff.mpr ((p.2.2.1.tree.indexPreOrder.map
            (planeBinaryTubingGraftRightMap p)).parentAtSlot_mem_preOrderLabels p.2.2.2.val)))
      · exact h₁
      · exact absurd (hsub_left ha)
          (Finset.disjoint_right.mp hdisj (fst_mem_vertexFinset_of_mem_edgeFinset h₂))
    rw [hind]
    exact hC_map.card_inducedEdgeFinset
  have hrt_mem : planeBinaryTubingGraftLeftMap p (p.2.1.tree.indexPreOrder.tubeRoot C) ∈
      C.image (planeBinaryTubingGraftLeftMap p) :=
    Finset.mem_image_of_mem _ (tubeRoot_mem p.2.1.tree.isDistinctLabels_indexPreOrder hC)
  symm
  refine eq_tubeRoot_of_notMem_parent ht_dist hC_graft hrt_mem fun q hq he ↦ ?_
  obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hq
  rw [planeBinaryTubingGraftEquiv_apply, ← hs_graft, edgeFinset_graftAtSlot, Finset.mem_insert,
    Finset.mem_union] at he
  have hdisj := (graft_mapped_subtrees_spec p).2.2.1
  rcases he with hEq | h₁ | h₂
  · exact Finset.disjoint_left.mp hdisj (hC_map.subset_vertexFinset (Finset.mem_image_of_mem _ hr))
      ((Prod.mk.inj hEq).2 ▸ mem_vertexFinset_iff.mpr ((p.2.2.1.tree.indexPreOrder.map
        (planeBinaryTubingGraftRightMap p)).parentAtSlot_mem_preOrderLabels p.2.2.2.val))
  · rw [edgeFinset_map, Finset.mem_image] at h₁
    obtain ⟨⟨a, b⟩, hab, hpair⟩ := h₁
    simp only [Prod.map_apply, Prod.mk.injEq] at hpair
    have ha : a = p.2.1.tree.indexPreOrder.tubeRoot C :=
      hinj₁ (fst_mem_vertexFinset_of_mem_edgeFinset hab)
        (hC.subset_vertexFinset (tubeRoot_mem p.2.1.tree.isDistinctLabels_indexPreOrder hC))
        hpair.1
    have hb : b = r :=
      hinj₁ (snd_mem_vertexFinset_of_mem_edgeFinset hab) (hC.subset_vertexFinset hr) hpair.2
    rw [ha, hb] at hab
    exact tubeRoot_notMem_parent p.2.1.tree.isDistinctLabels_indexPreOrder hC r hr hab
  · exact Finset.disjoint_left.mp hdisj (hC_map.subset_vertexFinset hrt_mem)
      (fst_mem_vertexFinset_of_mem_edgeFinset h₂)

/-- `planeBinaryTubingGraftEquiv n hn p` preserves `rootMultiplicity` on the left subtree `p.2.1`.
-/
theorem planeBinaryTubingGraftEquiv_rootMultiplicity_left (n : ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1))
    {v : ℕ} (hv : v ∈ p.2.1.tree.indexPreOrder.vertexFinset) :
    (planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.rootMultiplicity
        (planeBinaryTubingGraftEquiv n hn p).tubing.tubes (planeBinaryTubingGraftLeftMap p v) =
      p.2.1.tree.indexPreOrder.rootMultiplicity p.2.1.tubing.tubes v := by
  obtain ⟨hs₁_dist, hs₂_dist, hs_disj, hs₁_bin, hs₂_bin, hs_graft, hs_tubing⟩ :=
    graft_mapped_subtrees_spec p
  have hinj₁ := planeBinaryTubingGraft_injOn_left p
  have hv₁ : planeBinaryTubingGraftLeftMap p v ∈
      (p.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftLeftMap p)).vertexFinset := by
    rw [vertexFinset_map]
    exact Finset.mem_image_of_mem _ hv
  rw [planeBinaryTubingGraftEquiv_apply, ← hs_tubing, ← hs_graft,
    rootMultiplicity_graftTubing_of_mem_left hs₁_dist hs₂_dist hs_disj hs₁_bin hs₂_bin
      p.2.2.2.val hv₁,
    rootMultiplicity_map_image p.2.1.tree.isDistinctLabels_indexPreOrder hinj₁
      p.2.1.tubing.isBinaryTubing hv]

/-- `planeBinaryTubingGraftEquiv n hn p` preserves `rootMultiplicity` on non-root vertices of the
right subtree `p.2.2.1` and increases the root multiplicity at `0` by `1`. -/
theorem planeBinaryTubingGraftEquiv_rootMultiplicity_right (n : ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1))
    {v : ℕ} (hv : v ∈ p.2.2.1.tree.indexPreOrder.vertexFinset) :
    (planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.rootMultiplicity
        (planeBinaryTubingGraftEquiv n hn p).tubing.tubes (planeBinaryTubingGraftRightMap p v) =
      p.2.2.1.tree.indexPreOrder.rootMultiplicity p.2.2.1.tubing.tubes v +
        if v = 0 then 1 else 0 := by
  obtain ⟨hs₁_dist, hs₂_dist, hs_disj, hs₁_bin, hs₂_bin, hs_graft, hs_tubing⟩ :=
    graft_mapped_subtrees_spec p
  have hinj₂ := planeBinaryTubingGraft_injOn_right p
  have hv₂ : planeBinaryTubingGraftRightMap p v ∈
      (p.2.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftRightMap p)).vertexFinset := by
    rw [vertexFinset_map]
    exact Finset.mem_image_of_mem _ hv
  have hlab : (p.2.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftRightMap p)).label =
      planeBinaryTubingGraftRightMap p 0 := by
    rw [label_map, label_indexPreOrder]
  by_cases hv0 : v = 0
  · subst hv0
    simp only [↓reduceIte]
    rw [planeBinaryTubingGraftEquiv_apply, ← hs_tubing, ← hs_graft, ← hlab,
      rootMultiplicity_graftTubing_label hs₁_dist hs₂_dist hs_disj hs₁_bin hs₂_bin p.2.2.2.val,
      hlab, rootMultiplicity_map_image p.2.2.1.tree.isDistinctLabels_indexPreOrder hinj₂
        p.2.2.1.tubing.isBinaryTubing hv]
  · simp only [hv0, ↓reduceIte, Nat.add_zero]
    have h0_mem : 0 ∈ p.2.2.1.tree.indexPreOrder.vertexFinset := by
      rw [← label_indexPreOrder p.2.2.1.tree]
      exact p.2.2.1.tree.indexPreOrder.label_mem_vertexFinset
    have hne : planeBinaryTubingGraftRightMap p v ≠
        (p.2.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftRightMap p)).label := by
      rw [hlab]
      exact fun hEq ↦ hv0 (hinj₂ hv h0_mem hEq)
    rw [planeBinaryTubingGraftEquiv_apply, ← hs_tubing, ← hs_graft,
      rootMultiplicity_graftTubing_of_mem_right_ne_label hs₁_dist hs₂_dist hs_disj hs₁_bin
        hs₂_bin p.2.2.2.val hv₂ hne,
      rootMultiplicity_map_image p.2.2.1.tree.isDistinctLabels_indexPreOrder hinj₂
        p.2.2.1.tubing.isBinaryTubing hv]

/-- Root fiber of `planeBinaryTubingGraftEquiv n hn p` at `planeBinaryTubingGraftLeftMap p v`. -/
theorem planeBinaryTubingGraftEquiv_rootFiber_left (n : ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1))
    {v : ℕ} (hv : v ∈ p.2.1.tree.indexPreOrder.vertexFinset) :
    (planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.rootFiber
        (planeBinaryTubingGraftEquiv n hn p).tubing.tubes (planeBinaryTubingGraftLeftMap p v) =
      mapTubing (planeBinaryTubingGraftLeftMap p)
        (p.2.1.tree.indexPreOrder.rootFiber p.2.1.tubing.tubes v) := by
  obtain ⟨hs₁_dist, hs₂_dist, hs_disj, hs₁_bin, hs₂_bin, hs_graft, hs_tubing⟩ :=
    graft_mapped_subtrees_spec p
  have hinj₁ := planeBinaryTubingGraft_injOn_left p
  have hv₁ : planeBinaryTubingGraftLeftMap p v ∈
      (p.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftLeftMap p)).vertexFinset := by
    rw [vertexFinset_map]
    exact Finset.mem_image_of_mem _ hv
  rw [planeBinaryTubingGraftEquiv_apply, ← hs_tubing, ← hs_graft,
    rootFiber_graftTubing_of_mem_left hs₁_dist hs₂_dist hs_disj hs₁_bin hs₂_bin p.2.2.2.val hv₁,
    rootFiber_map_image p.2.1.tree.isDistinctLabels_indexPreOrder hinj₁
      p.2.1.tubing.isBinaryTubing hv, mapTubing_def]

/-- Root fiber of `planeBinaryTubingGraftEquiv n hn p` at `planeBinaryTubingGraftRightMap p v`
for `v ≠ 0`. -/
theorem planeBinaryTubingGraftEquiv_rootFiber_right_ne_zero (n : ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1))
    {v : ℕ} (hv : v ∈ p.2.2.1.tree.indexPreOrder.vertexFinset) (hv0 : v ≠ 0) :
    (planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.rootFiber
        (planeBinaryTubingGraftEquiv n hn p).tubing.tubes (planeBinaryTubingGraftRightMap p v) =
      mapTubing (planeBinaryTubingGraftRightMap p)
        (p.2.2.1.tree.indexPreOrder.rootFiber p.2.2.1.tubing.tubes v) := by
  obtain ⟨hs₁_dist, hs₂_dist, hs_disj, hs₁_bin, hs₂_bin, hs_graft, hs_tubing⟩ :=
    graft_mapped_subtrees_spec p
  have hinj₂ := planeBinaryTubingGraft_injOn_right p
  have hv₂ : planeBinaryTubingGraftRightMap p v ∈
      (p.2.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftRightMap p)).vertexFinset := by
    rw [vertexFinset_map]
    exact Finset.mem_image_of_mem _ hv
  have h0_mem : 0 ∈ p.2.2.1.tree.indexPreOrder.vertexFinset := by
    rw [← label_indexPreOrder p.2.2.1.tree]
    exact p.2.2.1.tree.indexPreOrder.label_mem_vertexFinset
  have hne : planeBinaryTubingGraftRightMap p v ≠
      (p.2.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftRightMap p)).label := by
    rw [label_map, label_indexPreOrder]
    exact fun hEq ↦ hv0 (hinj₂ hv h0_mem hEq)
  rw [planeBinaryTubingGraftEquiv_apply, ← hs_tubing, ← hs_graft,
    rootFiber_graftTubing_of_mem_right_ne_label hs₁_dist hs₂_dist hs_disj hs₁_bin hs₂_bin
      p.2.2.2.val hv₂ hne,
    rootFiber_map_image p.2.2.1.tree.isDistinctLabels_indexPreOrder hinj₂
      p.2.2.1.tubing.isBinaryTubing hv, mapTubing_def]

/-- Root fiber of `planeBinaryTubingGraftEquiv n hn p` at the root `0`. -/
theorem planeBinaryTubingGraftEquiv_rootFiber_zero (n : ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    (planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.rootFiber
        (planeBinaryTubingGraftEquiv n hn p).tubing.tubes 0 =
      insert (planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.vertexFinset
        (mapTubing (planeBinaryTubingGraftRightMap p)
          (p.2.2.1.tree.indexPreOrder.rootFiber p.2.2.1.tubing.tubes 0)) := by
  obtain ⟨hs₁_dist, hs₂_dist, hs_disj, hs₁_bin, hs₂_bin, hs_graft, hs_tubing⟩ :=
    graft_mapped_subtrees_spec p
  have hinj₂ := planeBinaryTubingGraft_injOn_right p
  have h0_mem : 0 ∈ p.2.2.1.tree.indexPreOrder.vertexFinset := by
    rw [← label_indexPreOrder p.2.2.1.tree]
    exact p.2.2.1.tree.indexPreOrder.label_mem_vertexFinset
  have hlab : (p.2.2.1.tree.indexPreOrder.map (planeBinaryTubingGraftRightMap p)).label = 0 := by
    rw [label_map, label_indexPreOrder, planeBinaryTubingGraftRightMap_zero]
  have hrf := rootFiber_map_image p.2.2.1.tree.isDistinctLabels_indexPreOrder hinj₂
    p.2.2.1.tubing.isBinaryTubing h0_mem
  rw [planeBinaryTubingGraftRightMap_zero] at hrf
  rw [planeBinaryTubingGraftEquiv_apply, ← hs_tubing, ← hs_graft, ← hlab,
    rootFiber_graftTubing_label hs₁_dist hs₂_dist hs_disj hs₁_bin hs₂_bin p.2.2.2.val,
    vertexFinset_graftAtSlot, hlab, hrf, mapTubing_def]

/-- Exact upper-tubes decomposition of `planeBinaryTubingGraftEquiv n hn p`:
the upper tubes are the union of the mapped upper tubes of `p.2.1` and `p.2.2.1` together with
the embedded right-subtree vertex set `p.2.2.1.tree.indexPreOrder.vertexFinset.image ι₂`. -/
theorem planeBinaryTubingGraftEquiv_upperTubes (n : ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    (planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.upperTubes
        (planeBinaryTubingGraftEquiv n hn p).tubing.tubes =
      insert (p.2.2.1.tree.indexPreOrder.vertexFinset.image (planeBinaryTubingGraftRightMap p))
        (mapTubing (planeBinaryTubingGraftLeftMap p)
            (p.2.1.tree.indexPreOrder.upperTubes p.2.1.tubing.tubes) ∪
          mapTubing (planeBinaryTubingGraftRightMap p)
            (p.2.2.1.tree.indexPreOrder.upperTubes p.2.2.1.tubing.tubes)) := by
  obtain ⟨hs₁_dist, hs₂_dist, hs_disj, hs₁_bin, hs₂_bin, hs_graft, hs_tubing⟩ :=
    graft_mapped_subtrees_spec p
  have hinj₁ := planeBinaryTubingGraft_injOn_left p
  have hinj₂ := planeBinaryTubingGraft_injOn_right p
  rw [planeBinaryTubingGraftEquiv_apply, ← hs_tubing, ← hs_graft,
    upperTubes_graftTubing hs₁_dist hs₂_dist hs_disj hs₁_bin hs₂_bin p.2.2.2.val,
    vertexFinset_map,
    upperTubes_map_image p.2.1.tree.isDistinctLabels_indexPreOrder hinj₁
      p.2.1.tubing.isBinaryTubing,
    upperTubes_map_image p.2.2.1.tree.isDistinctLabels_indexPreOrder hinj₂
      p.2.2.1.tubing.isBinaryTubing]

/-- Every member of the mapped right root fiber at `0` is contained in the embedded right-subtree
vertex set `p.2.2.1.tree.indexPreOrder.vertexFinset.image ι₂`. -/
theorem planeBinaryTubingGraftEquiv_subset_right_of_mem_rootFiber_zero (n : ℕ) (_hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1))
    {C : Finset ℕ}
    (hC : C ∈ mapTubing (planeBinaryTubingGraftRightMap p)
      (p.2.2.1.tree.indexPreOrder.rootFiber p.2.2.1.tubing.tubes 0)) :
    C ⊆ p.2.2.1.tree.indexPreOrder.vertexFinset.image (planeBinaryTubingGraftRightMap p) := by
  obtain ⟨D, hD, rfl⟩ := mem_mapTubing_iff.mp hC
  exact Finset.image_subset_image
    (p.2.2.1.tubing.isBinaryTubing.isTube (mem_rootFiber_iff.mp hD).1).subset_vertexFinset

/-- Every mapped upper tube of `p.2.2.1` rooted at `0` is strictly contained in the embedded
right-subtree vertex set `p.2.2.1.tree.indexPreOrder.vertexFinset.image ι₂`. -/
theorem planeBinaryTubingGraftEquiv_ssubset_right_of_mem_upperTubes_rootFiber_zero (n : ℕ)
    (_hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1))
    {C : Finset ℕ}
    (hC : C ∈ mapTubing (planeBinaryTubingGraftRightMap p)
      (p.2.2.1.tree.indexPreOrder.rootFiber p.2.2.1.tubing.tubes 0 ∩
        p.2.2.1.tree.indexPreOrder.upperTubes p.2.2.1.tubing.tubes)) :
    C ⊂ p.2.2.1.tree.indexPreOrder.vertexFinset.image (planeBinaryTubingGraftRightMap p) := by
  obtain ⟨D, hD, rfl⟩ := mem_mapTubing_iff.mp hC
  rw [Finset.mem_inter] at hD
  have hDt := p.2.2.1.tubing.isBinaryTubing.isTube (mem_rootFiber_iff.mp hD.1).1
  have hDne : D ≠ p.2.2.1.tree.indexPreOrder.vertexFinset := by
    intro hEq
    have hdisj := (upperTubes_and_lowerTubes_partition
      p.2.2.1.tree.isDistinctLabels_indexPreOrder p.2.2.1.tubing.isBinaryTubing).2.1
    have hlow : p.2.2.1.tree.indexPreOrder.vertexFinset ∈
        p.2.2.1.tree.indexPreOrder.lowerTubes p.2.2.1.tubing.tubes := by
      rw [lowerTubes_def]
      exact Finset.mem_insert_self _ _
    exact Finset.disjoint_left.mp hdisj (hEq ▸ hD.2) hlow
  have hDss : D ⊂ p.2.2.1.tree.indexPreOrder.vertexFinset :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hDt.subset_vertexFinset, hDne⟩
  have hinj₂ := planeBinaryTubingGraft_injOn_right p
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.image_subset_image hDss.subset, fun hEq ↦ ?_⟩
  obtain ⟨v, hvV, hvD⟩ := Finset.exists_of_ssubset hDss
  have hv_img : planeBinaryTubingGraftRightMap p v ∈
      D.image (planeBinaryTubingGraftRightMap p) :=
    hEq ▸ Finset.mem_image_of_mem _ hvV
  obtain ⟨w, hwD, hwEq⟩ := Finset.mem_image.mp hv_img
  exact hvD ((hinj₂ (hDt.subset_vertexFinset hwD) hvV hwEq) ▸ hwD)

/-- The embedded right-subtree vertex set `p.2.2.1.tree.indexPreOrder.vertexFinset.image ι₂` is a
proper subset of `(planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.vertexFinset`. -/
theorem planeBinaryTubingGraftEquiv_right_vertexFinset_ssubset (n : ℕ) (hn : 2 ≤ n)
    (p : (i : Finset.Ico 1 n) × PlaneBinaryTubing (n - i.val) ×
      PlaneBinaryTubing i.val × Finset.Icc 1 (2 * i.val - 1)) :
    p.2.2.1.tree.indexPreOrder.vertexFinset.image (planeBinaryTubingGraftRightMap p) ⊂
      (planeBinaryTubingGraftEquiv n hn p).tree.indexPreOrder.vertexFinset := by
  obtain ⟨hdisj, hpart⟩ := planeBinaryTubingGraftEquiv_vertexFinset_partition n hn p
  rw [hpart]
  refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_union_right, fun hEq ↦ ?_⟩
  obtain ⟨x, hx⟩ := p.2.1.tree.indexPreOrder.vertexFinset_nonempty
  have hx_in : planeBinaryTubingGraftLeftMap p x ∈
      p.2.1.tree.indexPreOrder.vertexFinset.image (planeBinaryTubingGraftLeftMap p) :=
    Finset.mem_image_of_mem _ hx
  have hx_right : planeBinaryTubingGraftLeftMap p x ∈
      p.2.2.1.tree.indexPreOrder.vertexFinset.image (planeBinaryTubingGraftRightMap p) := by
    rw [hEq]
    exact Finset.mem_union_left _ hx_in
  exact Finset.disjoint_left.mp hdisj hx_in hx_right

end GraftingEquivalence

/-! ### 3. Quadratic Recurrence and Formal Generating-Series Differential Equation -/

section RecurrenceAndODE

/-- **Quadratic grafting recurrence ( part 2)**:
for every `n ≥ 2`, `binaryTubingCount n` equals
`∑ i ∈ Finset.Ico 1 n, binaryTubingCount (n - i) * (2 * i - 1) * binaryTubingCount i`. -/
theorem binaryTubingCount_recurrence {n : ℕ} (hn : 2 ≤ n) :
    binaryTubingCount n =
      ∑ i ∈ Finset.Ico 1 n, binaryTubingCount (n - i) * (2 * i - 1) * binaryTubingCount i := by
  rw [binaryTubingCount_def, ← Fintype.card_congr (planeBinaryTubingGraftEquiv n hn),
    Fintype.card_sigma]
  rw [Finset.sum_coe_sort (Finset.Ico 1 n) fun i ↦
    Fintype.card (PlaneBinaryTubing (n - i) × PlaneBinaryTubing i × Finset.Icc 1 (2 * i - 1))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hi_ge : 1 ≤ i := (Finset.mem_Ico.mp hi).1
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Nat.card_Icc]
  have hcard : 2 * i - 1 + 1 - 1 = 2 * i - 1 := by omega
  rw [hcard, ← binaryTubingCount_def, ← binaryTubingCount_def]
  ring

@[simp, grind =]
theorem binaryTubingCount_two : binaryTubingCount 2 = 1 := by
  rw [binaryTubingCount_recurrence (by decide)]
  have h1 : Finset.Ico 1 2 = {1} := by decide
  rw [h1, Finset.sum_singleton]
  simp [binaryTubingCount_one]

@[simp, grind =]
theorem binaryTubingCount_three : binaryTubingCount 3 = 4 := by
  rw [binaryTubingCount_recurrence (by decide)]
  have h1 : Finset.Ico 1 3 = {1, 2} := by decide
  rw [h1, Finset.sum_pair (by decide)]
  simp [binaryTubingCount_one, binaryTubingCount_two]

@[simp, grind =]
theorem binaryTubingCount_four : binaryTubingCount 4 = 27 := by
  rw [binaryTubingCount_recurrence (by decide)]
  have h1 : Finset.Ico 1 4 = {1, 2, 3} := by decide
  rw [h1, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [binaryTubingCount_one, binaryTubingCount_two, binaryTubingCount_three]

/-- Formal generating series `T(x) = ∑_{n ≥ 1} binaryTubingCount n * x^n ∈ ℤ⟦x⟧`. -/
def binaryTubingSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (binaryTubingCount n : ℤ)

/-- Definitional characterization of `OrderedTree.binaryTubingSeries`. -/
theorem binaryTubingSeries_def :
    binaryTubingSeries = PowerSeries.mk fun n ↦ (binaryTubingCount n : ℤ) := by rfl

@[simp, grind =]
theorem coeff_binaryTubingSeries (n : ℕ) :
    PowerSeries.coeff n binaryTubingSeries = (binaryTubingCount n : ℤ) :=
  PowerSeries.coeff_mk n _

@[simp, grind =]
theorem constantCoeff_binaryTubingSeries :
    PowerSeries.constantCoeff binaryTubingSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_binaryTubingSeries,
    binaryTubingCount_zero, Nat.cast_zero]

private theorem coeff_two_X_mul_deriv_sub (F : PowerSeries ℤ) (k : ℕ) :
    PowerSeries.coeff (k + 1) (2 * (PowerSeries.X * PowerSeries.derivative F) - F) =
      (2 * ((k + 1 : ℕ) : ℤ) - 1) * PowerSeries.coeff (k + 1) F := by
  rw [map_sub, PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_derivative]
  push_cast
  ring

private theorem coeff_zero_two_X_mul_deriv_sub (F : PowerSeries ℤ) :
    PowerSeries.coeff 0 (2 * (PowerSeries.X * PowerSeries.derivative F) - F) =
      -PowerSeries.coeff 0 F := by
  rw [map_sub, PowerSeries.coeff_ofNat_mul]
  have hz : PowerSeries.coeff 0 (PowerSeries.X * PowerSeries.derivative F) = 0 := by
    rw [PowerSeries.coeff_mul]
    simp
  rw [hz]
  ring

private theorem coeff_ode_rhs {F : PowerSeries ℤ} (hc : PowerSeries.constantCoeff F = 0)
    (n : ℕ) :
    PowerSeries.coeff n
        (PowerSeries.X + F * (2 * (PowerSeries.X * PowerSeries.derivative F) - F)) =
      match n with
      | 0 => 0
      | 1 => 1
      | m + 2 =>
        ∑ i ∈ Finset.Ico 1 (m + 2),
          PowerSeries.coeff (m + 2 - i) F * (2 * (i : ℤ) - 1) * PowerSeries.coeff i F := by
  have hc0 : PowerSeries.coeff 0 F = 0 := by
    simpa [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hc
  let G := 2 * (PowerSeries.X * PowerSeries.derivative F) - F
  have hG0 : PowerSeries.coeff 0 G = 0 := by
    dsimp [G]
    rw [coeff_zero_two_X_mul_deriv_sub, hc0, neg_zero]
  rw [map_add]
  match n with
  | 0 =>
    rw [PowerSeries.coeff_zero_X, PowerSeries.coeff_mul]
    simp [hc0]
  | 1 =>
    rw [PowerSeries.coeff_one_X, PowerSeries.coeff_mul]
    have ha : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := by decide
    rw [ha, Finset.sum_pair (by decide), hc0, hG0]
    ring
  | m + 2 =>
    have hX : PowerSeries.coeff (m + 2) (PowerSeries.X : PowerSeries ℤ) = 0 := by
      rw [PowerSeries.coeff_X]
      simp
    rw [hX, zero_add, PowerSeries.coeff_mul]
    let S := (Finset.antidiagonal (m + 2)).filter fun p ↦ p.1 ≠ 0 ∧ p.2 ≠ 0
    have hfilt :
        ∑ p ∈ Finset.antidiagonal (m + 2), PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G =
          ∑ p ∈ S, PowerSeries.coeff p.1 F * PowerSeries.coeff p.2 G := by
      symm
      refine Finset.sum_filter_of_ne fun p _ hne ↦ ?_
      exact ⟨fun hp1 ↦ hne (by simp [hp1, hc0]), fun hp2 ↦ hne (by simp [hp2, hG0])⟩
    rw [hfilt]
    refine Finset.sum_bij' (fun p _ ↦ p.2) (fun i _ ↦ (m + 2 - i, i)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      rw [Finset.mem_Ico]
      omega
    · intro i hi
      rw [Finset.mem_Ico] at hi
      rw [Finset.mem_filter, Finset.mem_antidiagonal]
      omega
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      exact Prod.ext (by simp; omega) (by simp)
    · intro i _
      rfl
    · intro p hp
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      have hp1 : p.1 = m + 2 - p.2 := by omega
      have hp2 : p.2 = (p.2 - 1) + 1 := by omega
      have hG_p2 : PowerSeries.coeff p.2 G = (2 * (p.2 : ℤ) - 1) * PowerSeries.coeff p.2 F := by
        rw [hp2]
        simpa [G, Nat.cast_add] using coeff_two_X_mul_deriv_sub F (p.2 - 1)
      rw [hp1, hG_p2]
      ring

/-- **Differential equation for `binaryTubingSeries`
( part 2)**:
`binaryTubingSeries` satisfies
`T(x) = x + T(x) * (2 * x * ∂_x T(x) - T(x))`. -/
theorem binaryTubingSeries_eq_ode :
    binaryTubingSeries =
      PowerSeries.X +
        binaryTubingSeries *
          (2 * (PowerSeries.X * PowerSeries.derivative binaryTubingSeries) -
            binaryTubingSeries) := by
  ext n
  rw [coeff_ode_rhs constantCoeff_binaryTubingSeries n, coeff_binaryTubingSeries]
  match n with
  | 0 => simp
  | 1 => simp
  | m + 2 =>
    rw [binaryTubingCount_recurrence (by omega), Nat.cast_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [coeff_binaryTubingSeries, Nat.cast_mul]
    have hhi : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hsub : ((2 * i - 1 : ℕ) : ℤ) = 2 * (i : ℤ) - 1 := by omega
    rw [hsub]

/-- **Uniqueness of the ODE solution ( part 2)**:
any formal power series `F: PowerSeries ℤ` with zero constant term solving
`F = X + F * (2 * (X * ∂_x F) - F)` equals `binaryTubingSeries`. -/
theorem eq_binaryTubingSeries_of_ode {F : PowerSeries ℤ}
    (hc : PowerSeries.constantCoeff F = 0)
    (hode :
      F = PowerSeries.X + F * (2 * (PowerSeries.X * PowerSeries.derivative F) - F)) :
    F = binaryTubingSeries := by
  ext n
  induction n using Nat.strong_induction_on with | _ n ih =>
    have hcoeff : PowerSeries.coeff n F =
        PowerSeries.coeff n
          (PowerSeries.X + F * (2 * (PowerSeries.X * PowerSeries.derivative F) - F)) :=
      congrArg (PowerSeries.coeff n) hode
    rw [coeff_ode_rhs hc n] at hcoeff
    rw [coeff_binaryTubingSeries]
    match n with
    | 0 => simpa using hcoeff
    | 1 => simpa using hcoeff
    | m + 2 =>
      rw [binaryTubingCount_recurrence (by omega), Nat.cast_sum]
      rw [hcoeff]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Ico] at hi
      rw [ih (m + 2 - i) (by omega), ih i hi.2, coeff_binaryTubingSeries,
        coeff_binaryTubingSeries]
      have hsub : ((2 * i - 1 : ℕ) : ℤ) = 2 * (i : ℤ) - 1 := by omega
      push_cast
      rw [hsub]

/-- **Existence and uniqueness ( part 2)**:
`binaryTubingSeries` is the unique formal power series over `ℤ` without constant term satisfying
`T(x) = x + T(x) * (2 * x * ∂_x T(x) - T(x))`. -/
theorem existsUnique_binaryTubingSeries_ode :
    ∃! F : PowerSeries ℤ,
      PowerSeries.constantCoeff F = 0 ∧
      F = PowerSeries.X + F * (2 * (PowerSeries.X * PowerSeries.derivative F) - F) :=
  ⟨binaryTubingSeries, ⟨constantCoeff_binaryTubingSeries, binaryTubingSeries_eq_ode⟩,
    fun _ ⟨hc, hode⟩ ↦ eq_binaryTubingSeries_of_ode hc hode⟩

end RecurrenceAndODE

end OrderedTree
