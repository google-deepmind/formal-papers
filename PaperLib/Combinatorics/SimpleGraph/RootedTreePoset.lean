module

public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import Mathlib.LinearAlgebra.Matrix.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.EdgeSide

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic
import Mathlib.Tactic.FinCases

/-!
# Rooted Tree Ancestor Poset, Zeta Matrix, and Möbius Matrix

Given a simple graph `T : SimpleGraph V` equipped with `hT : T.IsTree` and a chosen root `r : V`,
this module develops the poset structure, incidence-algebra matrices, edge-side identities, and
determinant formulas for the rooted ancestor partial order:

1. **Rooted tree ancestor poset (`SimpleGraph.IsTree.isPartialOrder_isAncestor`,
   `SimpleGraph.RootedTreeOrder`, `SimpleGraph.IsTree.exists_linearExtension_isAncestor`)**:
   packages `hT.IsAncestor r` as an unbundled `IsPartialOrder` and a bundled `PartialOrder` /
   `OrderBot` wrapper `RootedTreeOrder T hT r` whose covering relation `⋖` coincides with
   `hT.IsChild r`, and constructs a topological linear extension `e : V ≃ Fin (Fintype.card V)`
   by lexicographically sorting `(T.dist r v, e₀ v)`.
2. **Rooted tree zeta and Möbius matrices (`SimpleGraph.IsTree.treeZetaMatrix`,
   `SimpleGraph.IsTree.treeMobiusMatrix`, `SimpleGraph.IsTree.det_treeZetaMatrix`,
   `SimpleGraph.IsTree.det_treeMobiusMatrix`)**: defines the upper-triangular-up-to-permutation
   zeta matrix `Z` (`1` on ancestor pairs `(x, y)` and `0` elsewhere) and its exact two-sided
   inverse `Z⁻¹` (`1` on the diagonal, `-1` on parent-child pairs `(x, y)`, and `0` elsewhere),
   proving `Z * Z⁻¹ = 1`, `Z⁻¹ * Z = 1`, `Z.det = 1`, and `(Z⁻¹).det = 1` over arbitrary vertex
   types without assuming the vertex order refines `hT.IsAncestor r`.
3. **Edge-side, parent-edge, and incidence identities
   (`SimpleGraph.IsTree.edgeSide_child_parent_eq_setOf_isAncestor`,
   `SimpleGraph.IsTree.treeZetaMatrix_mulVec_apply`,
   `SimpleGraph.IsTree.treeParentEdgeEquiv`,
   `SimpleGraph.IsTree.neg_treeMobiusMatrix_eq_incidence`)**: identifies the fundamental cut side
   `T.edgeSide w (hT.treeParent r w)` with the descendant sector `{y | hT.IsAncestor r w y}`,
   evaluates `(Z *ᵥ c) w` as the sector sum over `T.edgeSide w (hT.treeParent r w)`, establishes
   the bijection `{w : V // w ≠ r} ≃ T.edgeFinset`, and identifies the columns of `-Z⁻¹` with
   the root indicator `-Pi.single r 1` and oriented parent-child incidence vectors
   `Pi.single (hT.treeParent r w) 1 - Pi.single w 1`.
4. **Concrete positive and non-triangularity witnesses**: verifies `Z.det = 1` and `Z * Z⁻¹ = 1`
   on `pathGraph 4` rooted at both the endpoint `3` and the interior vertex `1`, and constructs a
   non-monotonically labeled path `1 - 0 - 2 - 3` on `Fin 4` rooted at `3` whose zeta matrix has
   nonzero entries both strictly above (`Z 0 1 = 1`) and strictly below (`Z 2 1 = 1`) the main
   diagonal while still satisfying `Z.det = 1`.

## Main declarations

- `SimpleGraph.IsTree.isPartialOrder_isAncestor`, `SimpleGraph.RootedTreeOrder`,
  `SimpleGraph.RootedTreeOrder.toVertex`, `SimpleGraph.RootedTreeOrder.ofVertex`,
  `SimpleGraph.RootedTreeOrder.equivVertex`, `SimpleGraph.RootedTreeOrder.covBy_iff`,
  `SimpleGraph.IsTree.exists_linearExtension_isAncestor`,
  `SimpleGraph.RootedTreeOrder.exists_monotone_equiv_fin`
- `SimpleGraph.IsTree.treeZetaMatrix`, `SimpleGraph.IsTree.treeZetaMatrix_def`,
  `SimpleGraph.IsTree.treeZetaMatrix_apply`,
  `SimpleGraph.IsTree.treeZetaMatrix_apply_eq_ite`,
  `SimpleGraph.IsTree.treeZetaMatrix_apply_of_isAncestor`,
  `SimpleGraph.IsTree.treeZetaMatrix_apply_of_not_isAncestor`,
  `SimpleGraph.IsTree.treeMobiusMatrix`, `SimpleGraph.IsTree.treeMobiusMatrix_def`,
  `SimpleGraph.IsTree.treeMobiusMatrix_apply`,
  `SimpleGraph.IsTree.treeMobiusMatrix_apply_eq_ite`,
  `SimpleGraph.IsTree.treeMobiusMatrix_apply_self`,
  `SimpleGraph.IsTree.treeMobiusMatrix_apply_of_isChild`,
  `SimpleGraph.IsTree.treeMobiusMatrix_apply_of_not_isChild`,
  `SimpleGraph.IsTree.treeZetaMatrix_mul_treeMobiusMatrix`,
  `SimpleGraph.IsTree.treeMobiusMatrix_mul_treeZetaMatrix`,
  `SimpleGraph.IsTree.isUnit_treeZetaMatrix`, `SimpleGraph.IsTree.isUnit_treeMobiusMatrix`,
  `SimpleGraph.IsTree.det_treeZetaMatrix`, `SimpleGraph.IsTree.det_treeMobiusMatrix`
- `SimpleGraph.IsTree.mem_edgeSide_child_parent_iff`,
  `SimpleGraph.IsTree.edgeSide_child_parent_eq_setOf_isAncestor`,
  `SimpleGraph.IsTree.edgeSide_child_parent_eq_filter`,
  `SimpleGraph.IsTree.root_mem_edgeSide_parent_child`,
  `SimpleGraph.IsTree.treeZetaMatrix_mulVec_apply`,
  `SimpleGraph.IsTree.treeZetaMatrix_mulVec_root`,
  `SimpleGraph.IsTree.treeZetaMatrix_mulVec_eq_sum_edgeSide`,
  `SimpleGraph.IsTree.treeParentEdgeEquiv`, `SimpleGraph.IsTree.treeParentEdgeEquiv_def`,
  `SimpleGraph.IsTree.treeParentEdgeEquiv_apply_coe`,
  `SimpleGraph.IsTree.treeParentEdgeEquiv_symm_apply`,
  `SimpleGraph.IsTree.treeParentEdgeEquiv_symm_apply_of_isChild`,
  `SimpleGraph.IsTree.card_edgeFinset_add_one`,
  `SimpleGraph.IsTree.neg_treeMobiusMatrix_col_root`,
  `SimpleGraph.IsTree.neg_treeMobiusMatrix_col_root_eq_single`,
  `SimpleGraph.IsTree.neg_treeMobiusMatrix_col_ne_root`,
  `SimpleGraph.IsTree.neg_treeMobiusMatrix_col_ne_root_eq_single`,
  `SimpleGraph.IsTree.neg_treeMobiusMatrix_eq_incidence`,
  `SimpleGraph.IsTree.neg_treeMobiusMatrix_eq_single_incidence`,
  `SimpleGraph.IsTree.vecMul_neg_treeMobiusMatrix_root`,
  `SimpleGraph.IsTree.vecMul_neg_treeMobiusMatrix_ne_root`
- `SimpleGraph.pathGraph_four_zeta_det_and_mul_witness`,
  `SimpleGraph.pathGraph_four_edgeFinset_card_witness`, `SimpleGraph.nonMonoPathFin4`,
  `SimpleGraph.nonMonoPathFin4IsoPath`, `SimpleGraph.isTree_nonMonoPathFin4`,
  `SimpleGraph.nonMonoPathFin4_zeta_not_triangular_witness`

## References

* Joshua Cooper, Zhibin Du, *Determinants of Steiner Distance Hypermatrices*, arXiv:2505.10501
  (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Rooted Tree Ancestor Poset and Topological Linear Extension -/

section RootedTreePoset

variable {V : Type*} {T : SimpleGraph V}

/-- The geodesic ancestor relation `hT.IsAncestor r` is an unbundled partial order on `V`. -/
theorem IsTree.isPartialOrder_isAncestor (hT : T.IsTree) (r : V) :
    IsPartialOrder V (hT.IsAncestor r) where
  refl := hT.isAncestor_refl r
  trans _ _ _ := hT.isAncestor_trans
  antisymm _ _ := hT.isAncestor_antisymm

/-- Type wrapper equipping the vertex set `V` of a rooted tree `(T, hT, r)` with the geodesic
ancestor partial order (`x ≤ y ↔ hT.IsAncestor r x.toVertex y.toVertex`). -/
@[ext]
structure RootedTreeOrder (T : SimpleGraph V) (hT : T.IsTree) (r : V) where
  /-- Converts an element of `RootedTreeOrder T hT r` back to its underlying vertex in `V`. -/
  toVertex : V

namespace RootedTreeOrder

variable {hT : T.IsTree} {r : V}

/-- Wraps a vertex `v : V` into `RootedTreeOrder T hT r`. -/
def ofVertex (v : V) : RootedTreeOrder T hT r := ⟨v⟩

@[simp]
theorem toVertex_ofVertex (v : V) :
    (ofVertex (T := T) (hT := hT) (r := r) v).toVertex = v := rfl

@[simp]
theorem ofVertex_toVertex (x : RootedTreeOrder T hT r) : ofVertex x.toVertex = x := rfl

/-- Canonical equivalence between `RootedTreeOrder T hT r` and `V`. -/
def equivVertex (T : SimpleGraph V) (hT : T.IsTree) (r : V) :
    RootedTreeOrder T hT r ≃ V where
  toFun := toVertex
  invFun := ofVertex
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem equivVertex_apply (x : RootedTreeOrder T hT r) :
    equivVertex T hT r x = x.toVertex := rfl

@[simp]
theorem equivVertex_symm_apply (v : V) :
    (equivVertex T hT r).symm v = ofVertex v := rfl

theorem toVertex_injective :
    Function.Injective (toVertex : RootedTreeOrder T hT r → V) :=
  fun _ _ h ↦ RootedTreeOrder.ext h

theorem ofVertex_injective :
    Function.Injective (ofVertex (T := T) (hT := hT) (r := r)) :=
  fun _ _ h ↦ congrArg toVertex h

@[simp]
theorem toVertex_inj (x y : RootedTreeOrder T hT r) :
    x.toVertex = y.toVertex ↔ x = y :=
  toVertex_injective.eq_iff

@[simp]
theorem ofVertex_inj (u v : V) :
    ofVertex (T := T) (hT := hT) (r := r) u = ofVertex v ↔ u = v :=
  ofVertex_injective.eq_iff

instance : PartialOrder (RootedTreeOrder T hT r) where
  le x y := hT.IsAncestor r x.toVertex y.toVertex
  le_refl x := hT.isAncestor_refl r x.toVertex
  le_trans _ _ _ := hT.isAncestor_trans
  le_antisymm _ _ hxy hyx := RootedTreeOrder.ext (hT.isAncestor_antisymm hxy hyx)

theorem le_def (x y : RootedTreeOrder T hT r) :
    x ≤ y ↔ hT.IsAncestor r x.toVertex y.toVertex := Iff.rfl

@[simp, grind =]
theorem ofVertex_le_ofVertex (u v : V) :
    ofVertex (T := T) (hT := hT) (r := r) u ≤ ofVertex v ↔ hT.IsAncestor r u v :=
  Iff.rfl

theorem lt_iff (x y : RootedTreeOrder T hT r) :
    x < y ↔ hT.IsAncestor r x.toVertex y.toVertex ∧ x.toVertex ≠ y.toVertex := by
  rw [lt_iff_le_not_ge, le_def, le_def]
  refine ⟨fun ⟨hxy, hyx⟩ ↦ ⟨hxy, fun heq ↦ hyx (heq ▸ hT.isAncestor_refl r _)⟩,
    fun ⟨hxy, hne⟩ ↦ ⟨hxy, fun hyx ↦ hne (hT.isAncestor_antisymm hxy hyx)⟩⟩

instance : OrderBot (RootedTreeOrder T hT r) where
  bot := ofVertex r
  bot_le x := hT.isAncestor_root r x.toVertex

instance : Inhabited (RootedTreeOrder T hT r) := ⟨⊥⟩

instance [Fintype V] : Fintype (RootedTreeOrder T hT r) :=
  Fintype.ofEquiv V (equivVertex T hT r).symm

instance [DecidableEq V] : DecidableEq (RootedTreeOrder T hT r) :=
  Equiv.decidableEq (equivVertex T hT r)

@[simp]
theorem bot_toVertex : (⊥ : RootedTreeOrder T hT r).toVertex = r := rfl

@[simp]
theorem ofVertex_root : ofVertex (T := T) (hT := hT) (r := r) r = ⊥ := rfl

@[simp]
theorem card [Fintype V] :
    Fintype.card (RootedTreeOrder T hT r) = Fintype.card V :=
  Fintype.card_congr (equivVertex T hT r)

/-- In `RootedTreeOrder T hT r`, `y` covers `x` (`x ⋖ y`) iff `y` is a child of `x`. -/
theorem covBy_iff (x y : RootedTreeOrder T hT r) :
    x ⋖ y ↔ hT.IsChild r x.toVertex y.toVertex := by
  rw [covBy_iff_lt_and_eq_or_eq, lt_iff]
  constructor
  · rintro ⟨⟨hxy, hne⟩, hcov⟩
    have hyr : y.toVertex ≠ r := by
      rintro hyr
      have hxr : x.toVertex = r := by
        rw [hyr] at hxy
        exact hT.isAncestor_root_iff.mp hxy
      exact hne (hxr.trans hyr.symm)
    have hpar : hT.IsChild r (hT.treeParent r y.toVertex) y.toVertex :=
      hT.isChild_treeParent hyr
    have hle_par : x ≤ ofVertex (hT.treeParent r y.toVertex) := by
      rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hyr).mp hxy with heq | hanc
      · exact (hne heq).elim
      · exact hanc
    have hlt_y : ofVertex (hT.treeParent r y.toVertex) ≤ y := hpar.isAncestor
    rcases hcov _ hle_par hlt_y with heq | heq
    · have hx_eq : x.toVertex = hT.treeParent r y.toVertex := (congrArg toVertex heq).symm
      rwa [hx_eq]
    · exact absurd (congrArg toVertex heq) hpar.ne
  · intro hchild
    refine ⟨⟨hchild.isAncestor, hchild.ne⟩, fun z hxz hzy ↦ ?_⟩
    rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hchild.ne_root).mp hzy with
      heq | hzp
    · exact Or.inr (RootedTreeOrder.ext heq)
    · rw [hT.isAncestor_treeParent_of_isChild hchild] at hzp
      exact Or.inl (RootedTreeOrder.ext (hT.isAncestor_antisymm hzp hxz))

end RootedTreeOrder

/-- Every finite rooted tree admits a topological linear extension `e : V ≃ Fin (Fintype.card V)`
such that `hT.IsAncestor r x y → e x ≤ e y`, obtained by sorting vertices lexicographically by
`(T.dist r v, e₀ v)`. -/
theorem IsTree.exists_linearExtension_isAncestor [Fintype V]
    (hT : T.IsTree) (r : V) :
    ∃ e : V ≃ Fin (Fintype.card V), ∀ x y : V, hT.IsAncestor r x y → e x ≤ e y := by
  let e₀ : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let key : V → ℕ ×ₗ Fin (Fintype.card V) := fun v ↦ toLex (T.dist r v, e₀ v)
  have hkey_inj : Function.Injective key := by
    intro x y hxy
    exact e₀.injective (congrArg (fun p ↦ (ofLex p).2) hxy)
  let s : Finset (ℕ ×ₗ Fin (Fintype.card V)) := Finset.univ.image key
  have hcard : s.card = Fintype.card V :=
    (Finset.card_image_of_injective Finset.univ hkey_inj).trans Finset.card_univ
  let e₁ : V ≃ s :=
    { toFun := fun v ↦ ⟨key v, Finset.mem_image_of_mem key (Finset.mem_univ v)⟩
      invFun := fun p ↦ Classical.choose (Finset.mem_image.mp p.property)
      left_inv := fun v ↦ hkey_inj
        (Classical.choose_spec (Finset.mem_image.mp
          (Finset.mem_image_of_mem key (Finset.mem_univ v)))).2
      right_inv := fun p ↦ Subtype.ext
        (Classical.choose_spec (Finset.mem_image.mp p.property)).2 }
  let e₂ : s ≃o Fin (Fintype.card V) := (s.orderIsoOfFin hcard).symm
  refine ⟨e₁.trans e₂.toEquiv, fun x y hxy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · exact le_rfl
  · have hlt : T.dist r x < T.dist r y := hT.vertexLength_lt_of_isAncestor_ne hxy hne
    have hlex : e₁ x < e₁ y := Prod.Lex.toLex_lt_toLex.mpr (Or.inl hlt)
    exact le_of_lt (e₂.lt_iff_lt.mpr hlex)

/-- Every finite `RootedTreeOrder T hT r` admits a monotone equivalence to
`Fin (Fintype.card V)`. -/
theorem RootedTreeOrder.exists_monotone_equiv_fin [Fintype V]
    (hT : T.IsTree) (r : V) :
    ∃ e : RootedTreeOrder T hT r ≃ Fin (Fintype.card V), Monotone e := by
  obtain ⟨e, he⟩ := hT.exists_linearExtension_isAncestor r
  exact ⟨(RootedTreeOrder.equivVertex T hT r).trans e, fun x y hxy ↦ he x.toVertex y.toVertex hxy⟩

end RootedTreePoset

/-! ### 2. Rooted Tree Zeta and Möbius Matrices -/

section ZetaAndMobius

variable {V : Type*} {T : SimpleGraph V}

/-- The **zeta matrix** `Z` of the rooted tree poset `(T, hT, r)` over `R`: `Z x y = 1` if `x` is
an ancestor of `y` relative to `r`, and `0` otherwise. -/
noncomputable def IsTree.treeZetaMatrix (hT : T.IsTree) (r : V) (R : Type*)
    [Zero R] [One R] : Matrix V V R := by
  classical
  exact Matrix.of fun x y ↦ if hT.IsAncestor r x y then 1 else 0

/-- Definitional expansion of `SimpleGraph.IsTree.treeZetaMatrix`. -/
theorem IsTree.treeZetaMatrix_def (hT : T.IsTree) (r : V) (R : Type*) [Zero R] [One R] :
    hT.treeZetaMatrix r R =
      by classical exact Matrix.of fun x y ↦ if hT.IsAncestor r x y then 1 else 0 :=
  rfl

/-- Entry formula for `SimpleGraph.IsTree.treeZetaMatrix`. -/
@[simp, grind =]
theorem IsTree.treeZetaMatrix_apply (hT : T.IsTree) (r : V) (R : Type*) [Zero R] [One R]
    (x y : V) :
    hT.treeZetaMatrix r R x y =
      @ite R (hT.IsAncestor r x y) (Classical.propDecidable _) 1 0 :=
  rfl

/-- Value of `hT.treeZetaMatrix r R x y` when `x` is an ancestor of `y` relative to `r`. -/
theorem IsTree.treeZetaMatrix_apply_of_isAncestor (hT : T.IsTree) (r : V) (R : Type*)
    [Zero R] [One R] {x y : V} (h : hT.IsAncestor r x y) :
    hT.treeZetaMatrix r R x y = 1 := by
  classical
  rw [hT.treeZetaMatrix_apply]
  exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

/-- Value of `hT.treeZetaMatrix r R x y` when `x` is not an ancestor of `y` relative to `r`. -/
theorem IsTree.treeZetaMatrix_apply_of_not_isAncestor (hT : T.IsTree) (r : V) (R : Type*)
    [Zero R] [One R] {x y : V} (h : ¬ hT.IsAncestor r x y) :
    hT.treeZetaMatrix r R x y = 0 := by
  classical
  rw [hT.treeZetaMatrix_apply]
  exact ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

/-- Entry formula for `SimpleGraph.IsTree.treeZetaMatrix` with an arbitrary `Decidable`
instance. -/
theorem IsTree.treeZetaMatrix_apply_eq_ite (hT : T.IsTree) (r : V) (R : Type*) [Zero R] [One R]
    (x y : V) [Decidable (hT.IsAncestor r x y)] :
    hT.treeZetaMatrix r R x y = if hT.IsAncestor r x y then 1 else 0 := by
  by_cases h : hT.IsAncestor r x y <;> simp [h]

/-- The **Möbius matrix** `Z⁻¹` of the rooted tree poset `(T, hT, r)` over `R`: `1` on the
diagonal `x = y`, `-1` when `y` is a child of `x` (`hT.IsChild r x y`), and `0` elsewhere. -/
noncomputable def IsTree.treeMobiusMatrix (hT : T.IsTree) (r : V) (R : Type*)
    [DecidableEq V] [Zero R] [One R] [Neg R] : Matrix V V R := by
  classical
  exact Matrix.of fun x y ↦ if x = y then 1 else if hT.IsChild r x y then -1 else 0

/-- Definitional expansion of `SimpleGraph.IsTree.treeMobiusMatrix`. -/
theorem IsTree.treeMobiusMatrix_def (hT : T.IsTree) (r : V) (R : Type*)
    [DecidableEq V] [Zero R] [One R] [Neg R] :
    hT.treeMobiusMatrix r R =
      by classical
      exact Matrix.of fun x y ↦ if x = y then 1 else if hT.IsChild r x y then -1 else 0 :=
  rfl

/-- Entry formula for `SimpleGraph.IsTree.treeMobiusMatrix`. -/
@[simp, grind =]
theorem IsTree.treeMobiusMatrix_apply (hT : T.IsTree) (r : V) (R : Type*)
    [DecidableEq V] [Zero R] [One R] [Neg R] (x y : V) :
    hT.treeMobiusMatrix r R x y =
      if x = y then 1
      else @ite R (hT.IsChild r x y) (Classical.propDecidable _) (-1) 0 :=
  rfl

/-- Entry formula for `SimpleGraph.IsTree.treeMobiusMatrix` with an arbitrary `Decidable`
instance. -/
theorem IsTree.treeMobiusMatrix_apply_eq_ite (hT : T.IsTree) (r : V) (R : Type*)
    [DecidableEq V] [Zero R] [One R] [Neg R] (x y : V) [Decidable (hT.IsChild r x y)] :
    hT.treeMobiusMatrix r R x y =
      if x = y then 1 else if hT.IsChild r x y then -1 else 0 := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · by_cases hc : hT.IsChild r x y <;> simp [hne, hc]

/-- Diagonal entry of `hT.treeMobiusMatrix r R`. -/
theorem IsTree.treeMobiusMatrix_apply_self (hT : T.IsTree) (r : V) (R : Type*)
    [DecidableEq V] [Zero R] [One R] [Neg R] (x : V) :
    hT.treeMobiusMatrix r R x x = 1 := by
  classical
  rw [hT.treeMobiusMatrix_apply]
  exact ite_eq_left_iff.mpr fun h ↦ (h rfl).elim

/-- Entry of `hT.treeMobiusMatrix r R` on a parent-child pair `hT.IsChild r x y`. -/
theorem IsTree.treeMobiusMatrix_apply_of_isChild (hT : T.IsTree) (r : V) (R : Type*)
    [DecidableEq V] [Zero R] [One R] [Neg R] {x y : V} (h : hT.IsChild r x y) :
    hT.treeMobiusMatrix r R x y = -1 := by
  classical
  rw [hT.treeMobiusMatrix_apply, ite_eq_right_iff.mpr fun heq ↦ (h.ne heq).elim]
  exact ite_eq_left_iff.mpr fun hn ↦ (hn h).elim

/-- Off-diagonal entry of `hT.treeMobiusMatrix r R` when `y` is not a child of `x`. -/
theorem IsTree.treeMobiusMatrix_apply_of_not_isChild (hT : T.IsTree) (r : V) (R : Type*)
    [DecidableEq V] [Zero R] [One R] [Neg R] {x y : V} (hne : x ≠ y)
    (h : ¬ hT.IsChild r x y) :
    hT.treeMobiusMatrix r R x y = 0 := by
  classical
  rw [hT.treeMobiusMatrix_apply, ite_eq_right_iff.mpr fun heq ↦ (hne heq).elim]
  exact ite_eq_right_iff.mpr fun hp ↦ (h hp).elim

private lemma treeMobiusMatrix_apply_eq_sub (hT : T.IsTree) (r : V) (R : Type*)
    [DecidableEq V] [Ring R] (y z : V) :
    hT.treeMobiusMatrix r R y z =
      (if y = z then (1 : R) else 0) -
        (@ite R (hT.IsChild r y z) (Classical.propDecidable _) 1 0) := by
  classical
  rw [hT.treeMobiusMatrix_apply]
  by_cases hyz : y = z
  · subst hyz
    have hnot : ¬ hT.IsChild r y y := fun h ↦ h.ne rfl
    simp [hnot]
  · by_cases hc : hT.IsChild r y z <;> simp [hyz, hc]

/-- Right inverse identity: `hT.treeZetaMatrix r R * hT.treeMobiusMatrix r R = 1`. -/
theorem IsTree.treeZetaMatrix_mul_treeMobiusMatrix [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (r : V) (R : Type*) [CommRing R] :
    hT.treeZetaMatrix r R * hT.treeMobiusMatrix r R = 1 := by
  classical
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ y : V,
      hT.treeZetaMatrix r R x y * hT.treeMobiusMatrix r R y z =
        (if hT.IsAncestor r x y ∧ y = z then (1 : R) else 0) -
          (if hT.IsAncestor r x y ∧ hT.IsChild r y z then 1 else 0) := by
    intro y
    rw [hT.treeZetaMatrix_apply, treeMobiusMatrix_apply_eq_sub]
    by_cases h2 : y = z
    · subst h2
      by_cases h1 : hT.IsAncestor r x y <;> by_cases h3 : hT.IsChild r y y <;> simp [h1, h3]
    · by_cases h1 : hT.IsAncestor r x y <;> by_cases h3 : hT.IsChild r y z <;>
        simp [h1, h2, h3]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum1 :
      (∑ y : V, if hT.IsAncestor r x y ∧ y = z then (1 : R) else 0) =
        if hT.IsAncestor r x z then 1 else 0 := by
    rw [Finset.sum_eq_single z]
    · simp
    · intro y _ hyz
      simp [hyz]
    · intro hz_univ
      exact (hz_univ (Finset.mem_univ z)).elim
  rw [hsum1]
  by_cases hz : z = r
  · have hsum2 : (∑ y : V, if hT.IsAncestor r x y ∧ hT.IsChild r y z then (1 : R) else 0) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ (h.2.ne_root hz).elim
    rw [hsum2, sub_zero, hz, hT.isAncestor_root_iff]
    congr 1
  · let p := hT.treeParent r z
    have hsum2 :
        (∑ y : V, if hT.IsAncestor r x y ∧ hT.IsChild r y z then (1 : R) else 0) =
          if hT.IsAncestor r x p then 1 else 0 := by
      rw [Finset.sum_eq_single p]
      · simp [p, hT.isChild_treeParent hz]
      · intro y _ hyp
        have hnot : ¬ hT.IsChild r y z := fun hc ↦ hyp ((hT.treeParent_eq_iff hz).mpr hc).symm
        simp [hnot]
      · intro hp_univ
        exact (hp_univ (Finset.mem_univ p)).elim
    rw [hsum2]
    rcases eq_or_ne x z with rfl | hxz
    · have hnot_xp : ¬ hT.IsAncestor r x p := by
        intro hxp
        have heq : x = p := hT.isAncestor_antisymm hxp (hT.treeParent_isAncestor hz)
        exact (hT.isChild_treeParent hz).ne heq.symm
      simp [hnot_xp]
    · have hiff : hT.IsAncestor r x z ↔ hT.IsAncestor r x p := by
        rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hz]
        exact or_iff_right hxz
      simp [hxz, hiff]

/-- Left inverse identity: `hT.treeMobiusMatrix r R * hT.treeZetaMatrix r R = 1`. -/
theorem IsTree.treeMobiusMatrix_mul_treeZetaMatrix [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (r : V) (R : Type*) [CommRing R] :
    hT.treeMobiusMatrix r R * hT.treeZetaMatrix r R = 1 := by
  classical
  ext x z
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ y : V,
      hT.treeMobiusMatrix r R x y * hT.treeZetaMatrix r R y z =
        (if x = y ∧ hT.IsAncestor r y z then (1 : R) else 0) -
          (if hT.IsChild r x y ∧ hT.IsAncestor r y z then 1 else 0) := by
    intro y
    rw [treeMobiusMatrix_apply_eq_sub, hT.treeZetaMatrix_apply]
    by_cases h1 : x = y
    · subst h1
      by_cases h2 : hT.IsChild r x x <;> by_cases h3 : hT.IsAncestor r x z <;> simp [h2, h3]
    · by_cases h2 : hT.IsChild r x y <;> by_cases h3 : hT.IsAncestor r y z <;>
        simp [h1, h2, h3]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hsum1 :
      (∑ y : V, if x = y ∧ hT.IsAncestor r y z then (1 : R) else 0) =
        if hT.IsAncestor r x z then 1 else 0 := by
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hyx
      simp [hyx.symm]
    · intro hx_univ
      exact (hx_univ (Finset.mem_univ x)).elim
  rw [hsum1]
  rcases eq_or_ne x z with rfl | hxz
  · have hsum2 : (∑ y : V, if hT.IsChild r x y ∧ hT.IsAncestor r y x then (1 : R) else 0) = 0 :=
      Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦
        (h.1.ne (hT.isAncestor_antisymm h.1.isAncestor h.2)).elim
    rw [hsum2, sub_zero]
    simp
  · by_cases hanc : hT.IsAncestor r x z
    · obtain ⟨c, ⟨hxc, hcz⟩, huniq⟩ :=
        (hT.mem_sector_ne_iff_existsUnique_child (o := r) (u := x) (v := z)).mp
          ⟨hanc, Ne.symm hxz⟩
      have hcz' : hT.IsAncestor r c z := hcz
      have hsum2 :
          (∑ y : V, if hT.IsChild r x y ∧ hT.IsAncestor r y z then (1 : R) else 0) = 1 := by
        rw [Finset.sum_eq_single c]
        · simp [hxc, hcz']
        · intro y _ hyc
          have hnot : ¬ (hT.IsChild r x y ∧ hT.IsAncestor r y z) :=
            fun h ↦ hyc (huniq y h)
          simp [hnot]
        · intro hc_univ
          exact (hc_univ (Finset.mem_univ c)).elim
      simp [hxz, hanc, hsum2]
    · have hsum2 :
          (∑ y : V, if hT.IsChild r x y ∧ hT.IsAncestor r y z then (1 : R) else 0) = 0 :=
        Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦
          (hanc (hT.isAncestor_trans h.1.isAncestor h.2)).elim
      simp [hxz, hanc, hsum2]

/-- `hT.treeZetaMatrix r R` is a unit in `Matrix V V R`. -/
theorem IsTree.isUnit_treeZetaMatrix [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (r : V) (R : Type*) [CommRing R] :
    IsUnit (hT.treeZetaMatrix r R) :=
  ⟨⟨hT.treeZetaMatrix r R, hT.treeMobiusMatrix r R,
    hT.treeZetaMatrix_mul_treeMobiusMatrix r R,
    hT.treeMobiusMatrix_mul_treeZetaMatrix r R⟩, rfl⟩

/-- `hT.treeMobiusMatrix r R` is a unit in `Matrix V V R`. -/
theorem IsTree.isUnit_treeMobiusMatrix [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (r : V) (R : Type*) [CommRing R] :
    IsUnit (hT.treeMobiusMatrix r R) :=
  ⟨⟨hT.treeMobiusMatrix r R, hT.treeZetaMatrix r R,
    hT.treeMobiusMatrix_mul_treeZetaMatrix r R,
    hT.treeZetaMatrix_mul_treeMobiusMatrix r R⟩, rfl⟩

/-- Over any commutative ring `R`, the rooted tree zeta matrix has determinant `1`, proved for
arbitrary vertex types `V` by reindexing along a topological linear extension. -/
theorem IsTree.det_treeZetaMatrix [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (r : V) (R : Type*) [CommRing R] :
    (hT.treeZetaMatrix r R).det = 1 := by
  classical
  obtain ⟨e, he⟩ := hT.exists_linearExtension_isAncestor r
  let Z' : Matrix (Fin (Fintype.card V)) (Fin (Fintype.card V)) R :=
    Matrix.reindex e e (hT.treeZetaMatrix r R)
  have htri : Z'.IsUpperTriangular := by
    intro i j hij
    dsimp only [Z']
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, hT.treeZetaMatrix_apply]
    split_ifs with hanc
    · exfalso
      have hle := he (e.symm i) (e.symm j) hanc
      rw [e.apply_symm_apply, e.apply_symm_apply] at hle
      exact absurd hle (not_le_of_gt hij)
    · rfl
  rw [← Matrix.det_reindex_self e (hT.treeZetaMatrix r R)]
  change Z'.det = 1
  rw [Matrix.det_of_isUpperTriangular htri]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  dsimp only [Z']
  rw [Matrix.reindex_apply, Matrix.submatrix_apply]
  exact hT.treeZetaMatrix_apply_of_isAncestor r R (hT.isAncestor_refl r (e.symm i))

/-- Over any commutative ring `R`, the rooted tree Möbius matrix has determinant `1`. -/
theorem IsTree.det_treeMobiusMatrix [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (r : V) (R : Type*) [CommRing R] :
    (hT.treeMobiusMatrix r R).det = 1 := by
  have hdet := congrArg Matrix.det (hT.treeZetaMatrix_mul_treeMobiusMatrix r R)
  rwa [Matrix.det_mul, hT.det_treeZetaMatrix r R, one_mul, Matrix.det_one] at hdet

end ZetaAndMobius

/-! ### 3. Edge-Side, Parent-Edge, and Matrix-Vector Action Identities -/

section EdgeSideAndIncidence

variable {V : Type*} {T : SimpleGraph V}

/-- For a non-root vertex `w ≠ r` with parent `p := hT.treeParent r w`, the edge side
`T.edgeSide w p` equals the finset of descendants `{y | hT.IsAncestor r w y}`. -/
theorem IsTree.edgeSide_child_parent_eq_filter [Fintype V]
    (hT : T.IsTree) {r w : V} (hw : w ≠ r) [DecidablePred (hT.IsAncestor r w)] :
    T.edgeSide w (hT.treeParent r w) = Finset.univ.filter (hT.IsAncestor r w) := by
  let p := hT.treeParent r w
  let S : Finset V := Finset.univ.filter (hT.IsAncestor r w)
  have hwS : w ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hT.isAncestor_refl r w⟩
  have hpS : p ∉ S := by
    intro hp
    have hwp : hT.IsAncestor r w p := (Finset.mem_filter.mp hp).2
    have heq : w = p := hT.isAncestor_antisymm hwp (hT.treeParent_isAncestor hw)
    exact (hT.isChild_treeParent hw).ne heq.symm
  refine edgeSide_eq_of_forall_adj hT.connected.preconnected hwS hpS fun y z hyz hne ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp hyz with hcyz | hczy
  · have hzw : z ≠ w := by
      rintro rfl
      have hyp : y = p := (hT.isAncestor_treeParent_of_isChild hcyz).symm
      exact hne (hyp ▸ Sym2.eq_swap)
    rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hcyz.ne_root,
      hT.isAncestor_treeParent_of_isChild hcyz]
    exact (or_iff_right hzw.symm).symm
  · have hyw : y ≠ w := by
      rintro rfl
      have hzp : z = p := (hT.isAncestor_treeParent_of_isChild hczy).symm
      exact hne (hzp ▸ rfl)
    rw [hT.isAncestor_iff_eq_or_isAncestor_treeParent hczy.ne_root,
      hT.isAncestor_treeParent_of_isChild hczy]
    exact or_iff_right hyw.symm

/-- Membership in the child-side `T.edgeSide w (hT.treeParent r w)` is equivalent to
`hT.IsAncestor r w y`. -/
@[grind =]
theorem IsTree.mem_edgeSide_child_parent_iff [Fintype V]
    (hT : T.IsTree) {r w : V} (hw : w ≠ r) (y : V) :
    y ∈ T.edgeSide w (hT.treeParent r w) ↔ hT.IsAncestor r w y := by
  classical
  simp [hT.edgeSide_child_parent_eq_filter hw]

/-- Set coercion of `T.edgeSide w (hT.treeParent r w)` equals `{y : V | hT.IsAncestor r w y}`. -/
theorem IsTree.edgeSide_child_parent_eq_setOf_isAncestor [Fintype V]
    (hT : T.IsTree) {r w : V} (hw : w ≠ r) :
    (T.edgeSide w (hT.treeParent r w) : Set V) = {y : V | hT.IsAncestor r w y} := by
  ext y
  exact hT.mem_edgeSide_child_parent_iff hw y

/-- For any non-root vertex `w ≠ r`, the root `r` lies on the parent side
`T.edgeSide (hT.treeParent r w) w`. -/
theorem IsTree.root_mem_edgeSide_parent_child [Fintype V]
    (hT : T.IsTree) {r w : V} (hw : w ≠ r) :
    r ∈ T.edgeSide (hT.treeParent r w) w := by
  have hr_not : r ∉ T.edgeSide w (hT.treeParent r w) := by
    rw [hT.mem_edgeSide_child_parent_iff hw, hT.isAncestor_root_iff]
    exact hw
  exact ((hT.connected.preconnected (hT.treeParent r w) r).mem_edgeSide_or_mem_edgeSide
    (v := w)).resolve_right hr_not

/-- Row `w` of `(hT.treeZetaMatrix r R).mulVec c` sums `c y` over all descendants `y` of `w`. -/
theorem IsTree.treeZetaMatrix_mulVec_apply [Fintype V]
    (hT : T.IsTree) (r : V) {R : Type*} [CommSemiring R] (c : V → R) (w : V)
    [DecidablePred (hT.IsAncestor r w)] :
    ((hT.treeZetaMatrix r R).mulVec c) w =
      ∑ y : V, if hT.IsAncestor r w y then c y else 0 := by
  rw [Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : hT.IsAncestor r w y
  · rw [hT.treeZetaMatrix_apply_of_isAncestor r R hy, one_mul, ite_eq_left_iff.mpr (by tauto)]
  · rw [hT.treeZetaMatrix_apply_of_not_isAncestor r R hy, zero_mul,
      ite_eq_right_iff.mpr (by tauto)]

/-- At the root `r`, `((hT.treeZetaMatrix r R).mulVec c) r` equals the total sum `∑ y : V, c y`. -/
theorem IsTree.treeZetaMatrix_mulVec_root [Fintype V]
    (hT : T.IsTree) (r : V) {R : Type*} [CommSemiring R] (c : V → R) :
    ((hT.treeZetaMatrix r R).mulVec c) r = ∑ y : V, c y := by
  classical
  rw [hT.treeZetaMatrix_mulVec_apply]
  simp

/-- At any non-root vertex `w ≠ r`, `((hT.treeZetaMatrix r R).mulVec c) w` equals the edge-side
sum `∑ y ∈ T.edgeSide w (hT.treeParent r w), c y`. -/
theorem IsTree.treeZetaMatrix_mulVec_eq_sum_edgeSide [Fintype V]
    (hT : T.IsTree) {r w : V} (hw : w ≠ r) {R : Type*} [CommSemiring R] (c : V → R) :
    ((hT.treeZetaMatrix r R).mulVec c) w =
      ∑ y ∈ T.edgeSide w (hT.treeParent r w), c y := by
  classical
  rw [hT.treeZetaMatrix_mulVec_apply, ← Finset.sum_filter,
    ← hT.edgeSide_child_parent_eq_filter hw]

/-- Canonical bijection `{w : V // w ≠ r} ≃ T.edgeFinset` sending each non-root vertex `w` to
its parent edge `s(hT.treeParent r w, w)`. -/
noncomputable def IsTree.treeParentEdgeEquiv [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) : {w : V // w ≠ r} ≃ T.edgeFinset := by
  refine Equiv.ofBijective (fun w : {w : V // w ≠ r} ↦
    (⟨s(hT.treeParent r w.val, w.val), T.mem_edgeFinset.mpr (hT.adj_treeParent w.property)⟩ :
      T.edgeFinset)) ?_
  constructor
  · intro u v huv
    have hval : s(hT.treeParent r u.val, u.val) = s(hT.treeParent r v.val, v.val) :=
      congrArg Subtype.val huv
    rcases Sym2.eq_iff.mp hval with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext h2
    · have hu := hT.vertexLength_treeParent_add_one u.property
      have hv := hT.vertexLength_treeParent_add_one v.property
      rw [h1] at hu
      rw [← h2] at hv
      omega
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      rcases (hT.adj_iff_isChild_or_isChild (o := r)).mp (T.mem_edgeFinset.mp he) with h | h
      · refine ⟨⟨v, h.ne_root⟩, Subtype.ext ?_⟩
        dsimp only
        rw [hT.isAncestor_treeParent_of_isChild h]
      · refine ⟨⟨u, h.ne_root⟩, Subtype.ext ?_⟩
        dsimp only
        rw [hT.isAncestor_treeParent_of_isChild h, Sym2.eq_swap]

/-- Definitional formula for `SimpleGraph.IsTree.treeParentEdgeEquiv`. -/
theorem IsTree.treeParentEdgeEquiv_def [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (w : {w : V // w ≠ r}) :
    hT.treeParentEdgeEquiv r w =
      ⟨s(hT.treeParent r w.val, w.val), T.mem_edgeFinset.mpr (hT.adj_treeParent w.property)⟩ :=
  rfl

/-- Underlying `Sym2 V` edge of `hT.treeParentEdgeEquiv r w`. -/
@[simp, grind =]
theorem IsTree.treeParentEdgeEquiv_apply_coe [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (w : {w : V // w ≠ r}) :
    ((hT.treeParentEdgeEquiv r w : T.edgeFinset) : Sym2 V) = s(hT.treeParent r w.val, w.val) :=
  rfl

@[simp]
theorem IsTree.treeParentEdgeEquiv_symm_apply [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) (w : {w : V // w ≠ r}) :
    (hT.treeParentEdgeEquiv r).symm
      ⟨s(hT.treeParent r w.val, w.val), T.mem_edgeFinset.mpr (hT.adj_treeParent w.property)⟩ = w :=
  (hT.treeParentEdgeEquiv r).symm_apply_apply w

theorem IsTree.treeParentEdgeEquiv_symm_apply_of_isChild [Fintype T.edgeSet]
    (hT : T.IsTree) {r u v : V} (h : hT.IsChild r u v) :
    ((hT.treeParentEdgeEquiv r).symm ⟨s(u, v), T.mem_edgeFinset.mpr h.adj⟩).val = v := by
  have heq : (⟨s(u, v), T.mem_edgeFinset.mpr h.adj⟩ : T.edgeFinset) =
      hT.treeParentEdgeEquiv r ⟨v, h.ne_root⟩ := Subtype.ext <| by
    simp only [treeParentEdgeEquiv_apply_coe, hT.isAncestor_treeParent_of_isChild h]
  rw [heq, Equiv.symm_apply_apply]

/-- Edge-counting identity for finite trees: `T.edgeFinset.card + 1 = Fintype.card V`. -/
theorem IsTree.card_edgeFinset_add_one [Fintype V] [Fintype T.edgeSet]
    (hT : T.IsTree) (r : V) :
    T.edgeFinset.card + 1 = Fintype.card V := by
  classical
  have hcard := Fintype.card_congr (hT.treeParentEdgeEquiv r)
  rw [Fintype.card_coe, Fintype.card_subtype_compl] at hcard
  simp only [Fintype.card_unique] at hcard
  have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨r⟩
  omega

/-- Root column of `-hT.treeMobiusMatrix r R`: entry `-1` at row `r` and `0` elsewhere. -/
theorem IsTree.neg_treeMobiusMatrix_col_root [DecidableEq V]
    (hT : T.IsTree) (r : V) (R : Type*) [CommRing R] (y : V) :
    (-hT.treeMobiusMatrix r R) y r = if y = r then -1 else 0 := by
  rw [Matrix.neg_apply]
  rcases eq_or_ne y r with rfl | hyr
  · rw [hT.treeMobiusMatrix_apply_self, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · have hnot : ¬ hT.IsChild r y r := fun h ↦ h.ne_root rfl
    rw [hT.treeMobiusMatrix_apply_of_not_isChild r R hyr hnot, neg_zero,
      ite_eq_right_iff.mpr fun h ↦ (hyr h).elim]

/-- Root column of `-hT.treeMobiusMatrix r R` as `-Pi.single r (1 : R)`. -/
theorem IsTree.neg_treeMobiusMatrix_col_root_eq_single [DecidableEq V]
    (hT : T.IsTree) (r : V) (R : Type*) [CommRing R] :
    (fun y ↦ (-hT.treeMobiusMatrix r R) y r) = -Pi.single r (1 : R) := by
  ext y
  rw [hT.neg_treeMobiusMatrix_col_root, Pi.neg_apply, Pi.single_apply]
  split_ifs <;> simp

/-- Non-root column `w ≠ r` of `-hT.treeMobiusMatrix r R`: entry `+1` at parent
`hT.treeParent r w`, `-1` at `w`, and `0` elsewhere. -/
theorem IsTree.neg_treeMobiusMatrix_col_ne_root [DecidableEq V]
    (hT : T.IsTree) {r w : V} (hw : w ≠ r) (R : Type*) [CommRing R] (y : V) :
    (-hT.treeMobiusMatrix r R) y w =
      if y = hT.treeParent r w then 1 else if y = w then -1 else 0 := by
  rw [Matrix.neg_apply]
  by_cases hyp : y = hT.treeParent r w
  · subst hyp
    rw [hT.treeMobiusMatrix_apply_of_isChild r R (hT.isChild_treeParent hw), neg_neg,
      ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  · have hnot : ¬ hT.IsChild r y w := fun hc ↦ hyp ((hT.treeParent_eq_iff hw).mpr hc).symm
    rw [ite_eq_right_iff.mpr fun h ↦ (hyp h).elim]
    by_cases hyw : y = w
    · subst hyw
      rw [hT.treeMobiusMatrix_apply_self, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    · rw [hT.treeMobiusMatrix_apply_of_not_isChild r R hyw hnot, neg_zero,
        ite_eq_right_iff.mpr fun h ↦ (hyw h).elim]

/-- Non-root column `w ≠ r` of `-hT.treeMobiusMatrix r R` as
`Pi.single (hT.treeParent r w) (1 : R) - Pi.single w (1 : R)`. -/
theorem IsTree.neg_treeMobiusMatrix_col_ne_root_eq_single [DecidableEq V]
    (hT : T.IsTree) {r w : V} (hw : w ≠ r) (R : Type*) [CommRing R] :
    (fun y ↦ (-hT.treeMobiusMatrix r R) y w) =
      Pi.single (hT.treeParent r w) (1 : R) - Pi.single w (1 : R) := by
  ext y
  rw [hT.neg_treeMobiusMatrix_col_ne_root hw, Pi.sub_apply, Pi.single_apply, Pi.single_apply]
  have hpw : hT.treeParent r w ≠ w := (hT.isChild_treeParent hw).ne
  by_cases hyp : y = hT.treeParent r w
  · subst hyp
    simp [hpw]
  · by_cases hyw : y = w
    · subst hyw
      simp [hpw.symm]
    · simp [hyp, hyw]

/-- Rooted oriented vertex-edge incidence characterization of `-hT.treeMobiusMatrix r R`:
column `r` is `-1` at `r` and `0` elsewhere, while each non-root column `w ≠ r` has `+1` at
`hT.treeParent r w`, `-1` at `w`, and `0` elsewhere. -/
theorem IsTree.neg_treeMobiusMatrix_eq_incidence [DecidableEq V]
    (hT : T.IsTree) (r : V) (R : Type*) [CommRing R] :
    (∀ y : V, (-hT.treeMobiusMatrix r R) y r = if y = r then -1 else 0) ∧
      (∀ w : V, w ≠ r → ∀ y : V,
        (-hT.treeMobiusMatrix r R) y w =
          if y = hT.treeParent r w then 1 else if y = w then -1 else 0) :=
  ⟨hT.neg_treeMobiusMatrix_col_root r R, fun _ hw ↦ hT.neg_treeMobiusMatrix_col_ne_root hw R⟩

/-- `Pi.single` incidence characterization of the columns of `-hT.treeMobiusMatrix r R`. -/
theorem IsTree.neg_treeMobiusMatrix_eq_single_incidence [DecidableEq V]
    (hT : T.IsTree) (r : V) (R : Type*) [CommRing R] :
    (fun y ↦ (-hT.treeMobiusMatrix r R) y r) = -Pi.single r (1 : R) ∧
      (∀ w : V, w ≠ r →
        (fun y ↦ (-hT.treeMobiusMatrix r R) y w) =
          Pi.single (hT.treeParent r w) (1 : R) - Pi.single w (1 : R)) :=
  ⟨hT.neg_treeMobiusMatrix_col_root_eq_single r R,
    fun _ hw ↦ hT.neg_treeMobiusMatrix_col_ne_root_eq_single hw R⟩

/-- Root coordinate of `Matrix.vecMul c (-hT.treeMobiusMatrix r R)` equals `-c r`. -/
theorem IsTree.vecMul_neg_treeMobiusMatrix_root [Fintype V] [DecidableEq V]
    (hT : T.IsTree) (r : V) {R : Type*} [CommRing R] (c : V → R) :
    Matrix.vecMul c (-hT.treeMobiusMatrix r R) r = -c r := by
  rw [Matrix.vecMul, dotProduct]
  simp_rw [hT.neg_treeMobiusMatrix_col_root]
  simp

/-- Non-root coordinate `w ≠ r` of `Matrix.vecMul c (-hT.treeMobiusMatrix r R)` equals the tree
gradient `c (hT.treeParent r w) - c w`. -/
theorem IsTree.vecMul_neg_treeMobiusMatrix_ne_root [Fintype V] [DecidableEq V]
    (hT : T.IsTree) {r w : V} (hw : w ≠ r) {R : Type*} [CommRing R] (c : V → R) :
    Matrix.vecMul c (-hT.treeMobiusMatrix r R) w = c (hT.treeParent r w) - c w := by
  rw [Matrix.vecMul, dotProduct]
  have hpw : hT.treeParent r w ≠ w := (hT.isChild_treeParent hw).ne
  have hterm : ∀ y : V,
      c y * (-hT.treeMobiusMatrix r R) y w =
        (if y = hT.treeParent r w then c y else 0) + (if y = w then -c y else 0) := by
    intro y
    rw [hT.neg_treeMobiusMatrix_col_ne_root hw]
    by_cases hyp : y = hT.treeParent r w
    · subst hyp
      simp [hpw]
    · by_cases hyw : y = w
      · subst hyw
        simp [hpw.symm]
      · simp [hyp, hyw]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp [sub_eq_add_neg]

end EdgeSideAndIncidence

/-! ### 4. Concrete Positive and Non-Triangularity Witnesses -/

section Witnesses

/-- Positive witness on `pathGraph 4` (`Fin 4`) rooted at both endpoint `3` and interior vertex
`1`: the zeta matrix has determinant `1` and `Z * Z⁻¹ = 1` over `ℤ`. -/
theorem pathGraph_four_zeta_det_and_mul_witness :
    let hT : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3
    (hT.treeZetaMatrix 3 ℤ).det = 1 ∧
      hT.treeZetaMatrix 3 ℤ * hT.treeMobiusMatrix 3 ℤ = 1 ∧
      (hT.treeZetaMatrix 1 ℤ).det = 1 ∧
      hT.treeZetaMatrix 1 ℤ * hT.treeMobiusMatrix 1 ℤ = 1 := by
  intro hT
  exact ⟨hT.det_treeZetaMatrix 3 ℤ, hT.treeZetaMatrix_mul_treeMobiusMatrix 3 ℤ,
    hT.det_treeZetaMatrix 1 ℤ, hT.treeZetaMatrix_mul_treeMobiusMatrix 1 ℤ⟩

/-- Positive witness on `pathGraph 4` verifying `treeParentEdgeEquiv` and
`(pathGraph 4).edgeFinset.card = 3`. -/
theorem pathGraph_four_edgeFinset_card_witness :
    (pathGraph 4).edgeFinset.card = 3 := by
  have h := (isTree_pathGraph.mpr (by decide : (4 : ℕ) ≠ 0)).card_edgeFinset_add_one 1
  rw [Fintype.card_fin] at h
  omega

/-- Non-monotonically labeled `4`-vertex path tree `1 - 0 - 2 - 3` on `Fin 4`, obtained by
relabeling `pathGraph 4` via `Equiv.swap 0 1`. -/
def nonMonoPathFin4 : SimpleGraph (Fin 4) :=
  (pathGraph 4).comap (Equiv.swap (0 : Fin 4) 1)

/-- Explicit graph isomorphism between `nonMonoPathFin4` (`1 - 0 - 2 - 3`) and `pathGraph 4`. -/
def nonMonoPathFin4IsoPath : nonMonoPathFin4 ≃g pathGraph 4 :=
  ⟨Equiv.swap (0 : Fin 4) 1, Iff.rfl⟩

@[simp]
theorem nonMonoPathFin4_adj {u v : Fin 4} :
    nonMonoPathFin4.Adj u v ↔
      (u = 1 ∧ v = 0) ∨ (u = 0 ∧ v = 1) ∨
        (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
  change (pathGraph 4).Adj (Equiv.swap (0 : Fin 4) 1 u) (Equiv.swap (0 : Fin 4) 1 v) ↔ _
  fin_cases u <;> fin_cases v <;> decide

/-- The non-monotonically labeled path `1 - 0 - 2 - 3` on `Fin 4` is a tree. -/
theorem isTree_nonMonoPathFin4 : nonMonoPathFin4.IsTree :=
  nonMonoPathFin4IsoPath.isTree_iff.mpr (isTree_pathGraph_add_one 3)

/-- Non-triangularity witness on the path `1 - 0 - 2 - 3` (`nonMonoPathFin4`) rooted at `3`:
the unique geodesic from `3` to `1` visits `3 → 2 → 0 → 1`, so `Z 0 1 = 1` (strictly above the
main diagonal) and `Z 2 1 = 1` (strictly below the main diagonal). Thus `Z` is neither upper nor
lower triangular, yet `Z.det = 1`, `(Z⁻¹).det = 1`, and `Z * Z⁻¹ = 1` still hold. -/
theorem nonMonoPathFin4_zeta_not_triangular_witness :
    let Z := isTree_nonMonoPathFin4.treeZetaMatrix 3 ℤ
    let M := isTree_nonMonoPathFin4.treeMobiusMatrix 3 ℤ
    Z 0 1 = 1 ∧ Z 2 1 = 1 ∧ ¬ Z.IsUpperTriangular ∧ ¬ Z.IsLowerTriangular ∧
      Z.det = 1 ∧ M.det = 1 ∧ Z * M = 1 := by
  intro Z M
  have h32 : nonMonoPathFin4.Adj 3 2 := by simp
  have h20 : nonMonoPathFin4.Adj 2 0 := by simp
  have h01 : nonMonoPathFin4.Adj 0 1 := by simp
  let w : nonMonoPathFin4.Walk 3 1 :=
    Walk.cons h32 (Walk.cons h20 (Walk.cons h01 .nil))
  have hsupp : w.support = [3, 2, 0, 1] := rfl
  have hedges : w.edges = [s((3 : Fin 4), 2), s(2, 0), s(0, 1)] := rfl
  have hw : w.IsPath := ⟨⟨by rw [hedges]; decide⟩, by rw [hsupp]; decide⟩
  have huniq : w = isTree_nonMonoPathFin4.uniquePath 3 1 :=
    isTree_nonMonoPathFin4.uniquePath_eq_of_isPath hw
  have hanc01 : isTree_nonMonoPathFin4.IsAncestor 3 0 1 := by
    rw [IsTree.isAncestor_def, ← huniq]
    simp [w]
  have hanc21 : isTree_nonMonoPathFin4.IsAncestor 3 2 1 := by
    rw [IsTree.isAncestor_def, ← huniq]
    simp [w]
  have hZ01 : Z 0 1 = 1 :=
    isTree_nonMonoPathFin4.treeZetaMatrix_apply_of_isAncestor 3 ℤ hanc01
  have hZ21 : Z 2 1 = 1 :=
    isTree_nonMonoPathFin4.treeZetaMatrix_apply_of_isAncestor 3 ℤ hanc21
  have hnot_upper : ¬ Z.IsUpperTriangular := by
    intro hup
    have hzero : Z 2 1 = 0 := hup (by decide : (1 : Fin 4) < 2)
    omega
  have hnot_lower : ¬ Z.IsLowerTriangular := by
    intro hlow
    have hzero : Z 0 1 = 0 := hlow (by decide : (0 : Fin 4) < 1)
    omega
  exact ⟨hZ01, hZ21, hnot_upper, hnot_lower,
    isTree_nonMonoPathFin4.det_treeZetaMatrix 3 ℤ,
    isTree_nonMonoPathFin4.det_treeMobiusMatrix 3 ℤ,
    isTree_nonMonoPathFin4.treeZetaMatrix_mul_treeMobiusMatrix 3 ℤ⟩

end Witnesses

end SimpleGraph
