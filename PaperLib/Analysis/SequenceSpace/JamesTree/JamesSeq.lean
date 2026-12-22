module

public import PaperLib.Analysis.SequenceSpace.JamesTree.Basic

import Mathlib.Data.List.OfFn

/-!
# Classical Segment-Norm James Space `SegmentJamesSpace`

This module defines the canonical leftmost infinite branch `DyadicTree.leftBranch`, closed branch
submodules `JamesTree.branchSubmodule`, and the classical segment-norm James Banach space
`SegmentJamesSpace` ($J_{\mathrm{seg}}$) realized as the closed subspace of `JamesTree` supported
on `DyadicTree.leftBranch`:

1. **Branch embeddings (`DyadicTree.leftBranch`, `DyadicTree.branchNode`,
   `DyadicTree.leftNode`, `JamesTree.branchSubmodule`)**: depth-indexed node parameterizations
   along `DyadicTree.branchOfSeq` and `DyadicTree.leftBranch`, order-isomorphism lemmas, and
   completeness of closed branch submodules in `JamesTree`.
2. **The Banach space `SegmentJamesSpace` (`SegmentJamesSpace`,
   `SegmentJamesSpace.toBranchSubmodule`, `SegmentJamesSpace.basisVec`,
   `SegmentJamesSpace.l2Norm`)**: the Banach space structure on `SegmentJamesSpace`, coordinate
   evaluation via `FunLike SegmentJamesSpace ℕ ℝ`, coordinatewise partial order, canonical unit
   basis vectors `SegmentJamesSpace.basisVec`, and $\ell^2$ domination
   `SegmentJamesSpace.l2Norm_le_norm`.

## Main declarations

* `DyadicTree.leftBranch`, `DyadicTree.isCompleteSubtree_of_isBranch`, `DyadicTree.branchNode`,
  `DyadicTree.leftNode`, `DyadicTree.branchNode_le_iff`, `DyadicTree.leftNode_le_iff`.
* `JamesTree.branchSubmodule`, `JamesTree.mem_branchSubmodule_iff`,
  `JamesTree.isClosed_branchSubmodule`.
* `SegmentJamesSpace`, `SegmentJamesSpace.ext`, `SegmentJamesSpace.toBranchSubmodule`,
  `SegmentJamesSpace.basisVec`, `SegmentJamesSpace.l2Norm`,
  `SegmentJamesSpace.l2Norm_eq_toJamesTree`, `SegmentJamesSpace.l2Norm_le_norm`.

## Source correspondence

* Self-contained Banach-space foundation for the classical segment-norm James sequence space $J$,
  realized along the canonical leftmost branch of `JamesTree`.

## References

* Spiros A. Argyros, *A Study of the Extreme Points in the Unit Ball of $JT$*, arXiv:2602.23207
  (2026) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators

namespace PaperLib

/-! ### 1. Leftmost Branch and Closed Branch Submodules -/

namespace DyadicTree

/-- The canonical leftmost infinite branch of `DyadicTree`, consisting of all finite words of
`false`. -/
@[expose] def leftBranch : Set DyadicTree := branchOfSeq (fun _ ↦ false)

theorem leftBranch_def : leftBranch = branchOfSeq (fun _ ↦ false) := by rfl

/-- Every branch of `DyadicTree` is a complete subtree. -/
theorem isCompleteSubtree_of_isBranch {B : Set DyadicTree} (hB : IsBranch B) :
    IsCompleteSubtree B :=
  hB.isSegment.isCompleteSubtree

theorem isBranch_leftBranch : IsBranch leftBranch :=
  isBranch_branchOfSeq (fun _ ↦ false)

theorem isCompleteSubtree_leftBranch : IsCompleteSubtree leftBranch :=
  isCompleteSubtree_of_isBranch isBranch_leftBranch

/-- The node at depth `n` along the branch `DyadicTree.branchOfSeq f`. -/
@[expose] def branchNode (f : ℕ → Bool) (n : ℕ) : DyadicTree :=
  ⟨List.ofFn (fun i : Fin n ↦ f i)⟩

/-- The node at depth `n` along the canonical leftmost branch `DyadicTree.leftBranch`. -/
@[expose] def leftNode (n : ℕ) : DyadicTree := ⟨List.replicate n false⟩

theorem leftNode_eq_branchNode (n : ℕ) :
    leftNode n = branchNode (fun _ ↦ false) n := by
  apply DyadicTree.ext
  exact (List.ofFn_const n false).symm

theorem toList_branchNode (f : ℕ → Bool) (n : ℕ) :
    (branchNode f n).toList = List.ofFn (fun i : Fin n ↦ f i) := by rfl

theorem toList_leftNode (n : ℕ) :
    (leftNode n).toList = List.replicate n false := by rfl

@[simp]
theorem depth_branchNode (f : ℕ → Bool) (n : ℕ) : (branchNode f n).depth = n := by
  simp [depth_def, branchNode]

@[simp]
theorem depth_leftNode (n : ℕ) : (leftNode n).depth = n := by
  simp [depth_def, leftNode]

theorem branchNode_mem_branchOfSeq (f : ℕ → Bool) (n : ℕ) :
    branchNode f n ∈ branchOfSeq f :=
  ⟨n, rfl⟩

theorem leftNode_mem_leftBranch (n : ℕ) : leftNode n ∈ leftBranch := by
  rw [leftBranch_def, leftNode_eq_branchNode]
  exact branchNode_mem_branchOfSeq (fun _ ↦ false) n

theorem mem_branchOfSeq_iff {f : ℕ → Bool} {u : DyadicTree} :
    u ∈ branchOfSeq f ↔ ∃ n : ℕ, u = branchNode f n := by
  exact Iff.rfl

theorem mem_leftBranch_iff {u : DyadicTree} :
    u ∈ leftBranch ↔ ∃ n : ℕ, u = leftNode n := by
  rw [leftBranch_def, mem_branchOfSeq_iff]
  simp only [leftNode_eq_branchNode]

theorem branchNode_injective (f : ℕ → Bool) : Function.Injective (branchNode f) := by
  intro m n h
  simpa using congrArg depth h

theorem leftNode_injective : Function.Injective leftNode := by
  intro m n h
  simpa using congrArg depth h

theorem branchNode_le_iff {f : ℕ → Bool} {m n : ℕ} :
    branchNode f m ≤ branchNode f n ↔ m ≤ n := by
  constructor
  · intro h
    simpa using depth_le_of_le h
  · intro hmn
    rw [le_def, List.prefix_iff_eq_take]
    apply List.ext_getElem
    · simp [branchNode, hmn]
    · intro i hi₁ hi₂
      simp [branchNode]

theorem leftNode_le_iff {m n : ℕ} : leftNode m ≤ leftNode n ↔ m ≤ n := by
  simp only [leftNode_eq_branchNode, branchNode_le_iff]

end DyadicTree

namespace JamesTree

/-- The closed linear submodule of `JamesTree` consisting of elements supported in
`DyadicTree.branchOfSeq f`. -/
@[expose] def branchSubmodule (f : ℕ → Bool) : Submodule ℝ JamesTree where
  carrier := {y : JamesTree | Function.support y ⊆ DyadicTree.branchOfSeq f}
  zero_mem' := by simp
  add_mem' {x y} hx hy u hu := by
    rw [Function.mem_support, add_apply] at hu
    by_contra h
    have hx0 : x u = 0 := by by_contra hne; exact h (hx hne)
    have hy0 : y u = 0 := by by_contra hne; exact h (hy hne)
    exact hu (by simp [hx0, hy0])
  smul_mem' c {x} hx u hu := by
    rw [Function.mem_support, smul_apply] at hu
    exact hx (right_ne_zero_of_mul hu)

theorem mem_branchSubmodule_iff {f : ℕ → Bool} {y : JamesTree} :
    y ∈ branchSubmodule f ↔ Function.support y ⊆ DyadicTree.branchOfSeq f := by
  exact Iff.rfl

theorem isClosed_branchSubmodule (f : ℕ → Bool) :
    IsClosed (branchSubmodule f : Set JamesTree) := by
  have heq : (branchSubmodule f : Set JamesTree) =
      ⋂ u : {u : DyadicTree // u ∉ DyadicTree.branchOfSeq f},
        (coordCLM u.val) ⁻¹' {0} := by
    ext y
    simp only [SetLike.mem_coe, mem_branchSubmodule_iff, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, coordCLM_apply]
    constructor
    · intro hy ⟨u, hu⟩
      by_contra hne
      exact hu (hy (Function.mem_support.mpr hne))
    · intro hy u hu
      by_contra hmem
      exact hu (hy ⟨u, hmem⟩)
  rw [heq]
  exact isClosed_iInter fun u ↦ isClosed_singleton.preimage (coordCLM u.val).continuous

instance instCompleteSpace_branchSubmodule (f : ℕ → Bool) :
    CompleteSpace (branchSubmodule f) :=
  (isClosed_branchSubmodule f).completeSpace_coe

end JamesTree

/-! ### 2. The Banach Space `SegmentJamesSpace` -/

/-- The classical segment-norm James Banach space `SegmentJamesSpace`, realized as the closed
subspace of `JamesTree` supported on the canonical leftmost branch `DyadicTree.leftBranch`. -/
structure SegmentJamesSpace where
  /-- The underlying element of `JamesTree`. -/
  toJamesTree : JamesTree
  /-- Support containment in the canonical leftmost branch `DyadicTree.leftBranch`. -/
  support_subset : Function.support toJamesTree ⊆ DyadicTree.leftBranch

namespace SegmentJamesSpace

theorem toJamesTree_injective : Function.Injective SegmentJamesSpace.toJamesTree := by
  rintro ⟨x, hx⟩ ⟨y, hy⟩ rfl
  rfl

theorem ext_toJamesTree {x y : SegmentJamesSpace} (h : x.toJamesTree = y.toJamesTree) : x = y :=
  toJamesTree_injective h

theorem toJamesTree_apply_of_notMem {x : SegmentJamesSpace} {u : DyadicTree}
    (hu : u ∉ DyadicTree.leftBranch) : x.toJamesTree u = 0 := by
  by_contra hne
  exact hu (x.support_subset hne)

section Setup

/-- Local additive commutative group structure on `SegmentJamesSpace`. -/
local instance instLocalAddCommGroup : AddCommGroup SegmentJamesSpace where
  add x y := ⟨x.toJamesTree + y.toJamesTree, fun u hu ↦ by
    rw [Function.mem_support, JamesTree.add_apply] at hu
    by_contra h
    exact hu (by simp [x.toJamesTree_apply_of_notMem h, y.toJamesTree_apply_of_notMem h])⟩
  zero := ⟨0, by simp⟩
  neg x := ⟨-x.toJamesTree, fun u hu ↦ by
    rw [Function.mem_support, JamesTree.neg_apply, neg_ne_zero] at hu
    exact x.support_subset hu⟩
  sub x y := ⟨x.toJamesTree - y.toJamesTree, fun u hu ↦ by
    rw [Function.mem_support, JamesTree.sub_apply] at hu
    by_contra h
    have hx0 : x.toJamesTree u = 0 := by by_contra hne; exact h (x.support_subset hne)
    have hy0 : y.toJamesTree u = 0 := by by_contra hne; exact h (y.support_subset hne)
    exact hu (by simp [hx0, hy0])⟩
  nsmul n x := ⟨n • x.toJamesTree, fun u hu ↦ by
    by_contra h
    have hx0 : x.toJamesTree u = 0 := by by_contra hne; exact h (x.support_subset hne)
    apply hu
    rw [← JamesTree.coordCLM_apply, map_nsmul, JamesTree.coordCLM_apply, hx0, nsmul_zero]⟩
  zsmul z x := ⟨z • x.toJamesTree, fun u hu ↦ by
    by_contra h
    have hx0 : x.toJamesTree u = 0 := by by_contra hne; exact h (x.support_subset hne)
    apply hu
    rw [← JamesTree.coordCLM_apply, map_zsmul, JamesTree.coordCLM_apply, hx0, zsmul_zero]⟩
  add_assoc x y z := toJamesTree_injective (add_assoc _ _ _)
  zero_add x := toJamesTree_injective (zero_add _)
  add_zero x := toJamesTree_injective (add_zero _)
  nsmul_zero x := toJamesTree_injective (zero_nsmul _)
  nsmul_succ n x := toJamesTree_injective (succ_nsmul _ _)
  zsmul_zero' x := toJamesTree_injective (zero_zsmul _)
  zsmul_succ' n x := by
    apply toJamesTree_injective
    change (↑n + 1 : ℤ) • x.toJamesTree = (↑n : ℤ) • x.toJamesTree + x.toJamesTree
    rw [add_zsmul, one_zsmul]
  zsmul_neg' n x := by
    apply toJamesTree_injective
    change Int.negSucc n • x.toJamesTree = -(n.succ • x.toJamesTree)
    rw [negSucc_zsmul, Nat.succ_eq_add_one]
  neg_add_cancel x := toJamesTree_injective (neg_add_cancel _)
  add_comm x y := toJamesTree_injective (add_comm _ _)
  sub_eq_add_neg x y := toJamesTree_injective (sub_eq_add_neg _ _)

/-- Local `ℝ`-module structure on `SegmentJamesSpace`. -/
local instance instLocalModule : Module ℝ SegmentJamesSpace where
  smul c x := ⟨c • x.toJamesTree, fun u hu ↦ by
    rw [Function.mem_support, JamesTree.smul_apply] at hu
    exact x.support_subset (right_ne_zero_of_mul hu)⟩
  one_smul x := toJamesTree_injective (one_smul ℝ x.toJamesTree)
  mul_smul a b x := toJamesTree_injective (mul_smul a b x.toJamesTree)
  smul_zero a := toJamesTree_injective (smul_zero a)
  smul_add a x y := toJamesTree_injective (smul_add a x.toJamesTree y.toJamesTree)
  add_smul a b x := toJamesTree_injective (add_smul a b x.toJamesTree)
  zero_smul x := toJamesTree_injective (zero_smul ℝ x.toJamesTree)

/-- Local norm structure on `SegmentJamesSpace`. -/
local instance instLocalNorm : Norm SegmentJamesSpace where
  norm x := ‖x.toJamesTree‖

theorem normedSpaceCore : NormedSpace.Core ℝ SegmentJamesSpace where
  norm_nonneg x := norm_nonneg x.toJamesTree
  norm_smul c x := norm_smul c x.toJamesTree
  norm_triangle x y := norm_add_le x.toJamesTree y.toJamesTree
  norm_eq_zero_iff x := by
    change ‖x.toJamesTree‖ = 0 ↔ x = ⟨0, by simp⟩
    rw [norm_eq_zero]
    exact ⟨fun h ↦ toJamesTree_injective h, fun h ↦ congrArg SegmentJamesSpace.toJamesTree h⟩

instance instNormedAddCommGroup : NormedAddCommGroup SegmentJamesSpace :=
  NormedAddCommGroup.ofCore normedSpaceCore

instance instNormedSpace : NormedSpace ℝ SegmentJamesSpace :=
  NormedSpace.ofCore normedSpaceCore

end Setup

@[simp] theorem toJamesTree_zero : (0 : SegmentJamesSpace).toJamesTree = 0 := by rfl

@[simp] theorem toJamesTree_add (x y : SegmentJamesSpace) :
    (x + y).toJamesTree = x.toJamesTree + y.toJamesTree := by rfl

@[simp] theorem toJamesTree_neg (x : SegmentJamesSpace) :
    (-x).toJamesTree = -x.toJamesTree := by rfl

@[simp] theorem toJamesTree_sub (x y : SegmentJamesSpace) :
    (x - y).toJamesTree = x.toJamesTree - y.toJamesTree := by rfl

@[simp] theorem toJamesTree_smul (c : ℝ) (x : SegmentJamesSpace) :
    (c • x).toJamesTree = c • x.toJamesTree := by
  change (instLocalModule.smul c x).toJamesTree = c • x.toJamesTree
  rfl

@[simp] theorem norm_toJamesTree (x : SegmentJamesSpace) : ‖x.toJamesTree‖ = ‖x‖ := by
  change ‖x.toJamesTree‖ = instLocalNorm.norm x
  rfl

/-- Linear isometric equivalence between `SegmentJamesSpace` and the closed branch submodule
`JamesTree.branchSubmodule (fun _ ↦ false)`. -/
def toBranchSubmodule :
    SegmentJamesSpace ≃ₗᵢ[ℝ] JamesTree.branchSubmodule (fun _ ↦ false) where
  toFun x := ⟨x.toJamesTree, JamesTree.mem_branchSubmodule_iff.mpr
    (DyadicTree.leftBranch_def ▸ x.support_subset)⟩
  invFun y := ⟨y.val, DyadicTree.leftBranch_def.symm ▸
    JamesTree.mem_branchSubmodule_iff.mp y.property⟩
  left_inv x := by cases x; rfl
  right_inv y := by cases y; rfl
  map_add' _ _ := rfl
  map_smul' c x := Subtype.ext (toJamesTree_smul c x)
  norm_map' x := (norm_toJamesTree x).symm

instance instCompleteSpace : CompleteSpace SegmentJamesSpace :=
  toBranchSubmodule.toIsometryEquiv.completeSpace_iff.mpr inferInstance

instance instFunLike : FunLike SegmentJamesSpace ℕ ℝ where
  coe x n := x.toJamesTree ⟨List.replicate n false⟩
  coe_injective x y h := by
    apply toJamesTree_injective
    ext u
    by_cases hu : u ∈ DyadicTree.leftBranch
    · rcases DyadicTree.mem_leftBranch_iff.mp hu with ⟨n, rfl⟩
      exact congrFun h n
    · have hxu : x.toJamesTree u = 0 := by
        by_contra hne
        exact hu (x.support_subset hne)
      have hyu : y.toJamesTree u = 0 := by
        by_contra hne
        exact hu (y.support_subset hne)
      rw [hxu, hyu]

theorem coe_def (x : SegmentJamesSpace) (n : ℕ) :
    x n = x.toJamesTree ⟨List.replicate n false⟩ := by rfl

theorem apply_leftNode (x : SegmentJamesSpace) (n : ℕ) :
    x.toJamesTree (DyadicTree.leftNode n) = x n := by rfl

@[simp] theorem zero_apply (n : ℕ) : (0 : SegmentJamesSpace) n = 0 := by
  simp [coe_def]

@[simp] theorem add_apply (x y : SegmentJamesSpace) (n : ℕ) : (x + y) n = x n + y n := by
  simp [coe_def]

@[simp] theorem sub_apply (x y : SegmentJamesSpace) (n : ℕ) : (x - y) n = x n - y n := by
  simp [coe_def]

@[simp] theorem neg_apply (x : SegmentJamesSpace) (n : ℕ) : (-x) n = -x n := by
  simp [coe_def]

@[simp] theorem smul_apply (c : ℝ) (x : SegmentJamesSpace) (n : ℕ) : (c • x) n = c * x n := by
  simp [coe_def]

/-- Extensionality for `SegmentJamesSpace`: two elements are equal if and only if all their
coordinates coincide. -/
@[ext]
theorem ext {x y : SegmentJamesSpace} (h : ∀ n : ℕ, x n = y n) : x = y :=
  DFunLike.ext x y h

theorem abs_coord_le_norm (x : SegmentJamesSpace) (n : ℕ) : |x n| ≤ ‖x‖ := by
  rw [coe_def, ← norm_toJamesTree]
  exact JamesTree.abs_coord_le_norm x.toJamesTree _

/-- Coordinatewise partial order on `SegmentJamesSpace`: `x ≤ y` iff `∀ n, x n ≤ y n`. -/
instance instPartialOrder : PartialOrder SegmentJamesSpace where
  le x y := ∀ n : ℕ, x n ≤ y n
  le_refl _ _ := le_rfl
  le_trans _ _ _ hxy hyz n := (hxy n).trans (hyz n)
  le_antisymm _ _ hxy hyx := SegmentJamesSpace.ext fun n ↦ le_antisymm (hxy n) (hyx n)

theorem le_def {x y : SegmentJamesSpace} : x ≤ y ↔ ∀ n : ℕ, x n ≤ y n := by exact Iff.rfl

/-- The canonical `n`-th unit basis vector `e_n` of `SegmentJamesSpace`. -/
@[expose] def basisVec (n : ℕ) : SegmentJamesSpace where
  toJamesTree := JamesTree.basisVec (DyadicTree.leftNode n)
  support_subset := by
    intro u hu
    rw [Function.mem_support, JamesTree.basisVec_apply] at hu
    split_ifs at hu with h
    · subst h
      exact DyadicTree.leftNode_mem_leftBranch n
    · exact False.elim (hu rfl)

theorem basisVec_def (n : ℕ) :
    basisVec n = ⟨JamesTree.basisVec (DyadicTree.leftNode n), (basisVec n).support_subset⟩ := by
  rfl

@[simp]
theorem basisVec_apply (m n : ℕ) : basisVec m n = if n = m then 1 else 0 := by
  change JamesTree.basisVec (DyadicTree.leftNode m) (DyadicTree.leftNode n) = _
  simp [JamesTree.basisVec_apply, DyadicTree.leftNode_injective.eq_iff]

@[simp]
theorem norm_basisVec (n : ℕ) : ‖basisVec n‖ = 1 := by
  rw [← norm_toJamesTree]
  exact JamesTree.norm_basisVec (DyadicTree.leftNode n)

/-- The $\ell^2$ norm `√(∑' n : ℕ, (x n) ^ 2)` of an element `x : SegmentJamesSpace`. -/
def l2Norm (x : SegmentJamesSpace) : ℝ := √(∑' n : ℕ, (x n) ^ 2)

theorem l2Norm_def (x : SegmentJamesSpace) : l2Norm x = √(∑' n : ℕ, (x n) ^ 2) := by rfl

/-- The $\ell^2$ norm of `x : SegmentJamesSpace` equals the $\ell^2$ norm of `x.toJamesTree`. -/
theorem l2Norm_eq_toJamesTree (x : SegmentJamesSpace) :
    x.l2Norm = x.toJamesTree.l2Norm := by
  rw [l2Norm_def, JamesTree.l2Norm_def]
  congr 1
  have htsum : (∑' n : ℕ, (x.toJamesTree (DyadicTree.leftNode n)) ^ 2) =
      ∑' u : DyadicTree, (x.toJamesTree u) ^ 2 := by
    refine @Function.Injective.tsum_eq ℝ DyadicTree ℕ _ _ DyadicTree.leftNode
      DyadicTree.leftNode_injective (fun u ↦ (x.toJamesTree u) ^ 2) fun u hu ↦ ?_
    have huL : u ∈ DyadicTree.leftBranch := by
      by_contra hnot
      apply hu
      simp [toJamesTree_apply_of_notMem hnot]
    rcases DyadicTree.mem_leftBranch_iff.mp huL with ⟨n, rfl⟩
    exact ⟨n, rfl⟩
  exact (tsum_congr fun n ↦ by simp [apply_leftNode]).trans htsum

/-- For every `x : SegmentJamesSpace`, the squared coordinates `(x n) ^ 2` are summable. -/
theorem summable_sq_coord (x : SegmentJamesSpace) :
    Summable (fun n : ℕ ↦ (x n) ^ 2) := by
  have h := (JamesTree.summable_sq_coord x.toJamesTree).comp_injective
    DyadicTree.leftNode_injective
  exact h.congr fun n ↦ by simp [apply_leftNode]

theorem l2Norm_sq (x : SegmentJamesSpace) : x.l2Norm ^ 2 = ∑' n : ℕ, (x n) ^ 2 :=
  Real.sq_sqrt (tsum_nonneg fun _ ↦ sq_nonneg _)

theorem l2Norm_nonneg (x : SegmentJamesSpace) : 0 ≤ x.l2Norm :=
  Real.sqrt_nonneg _

/-- The $\ell^2$ norm on `SegmentJamesSpace` is bounded above by the James norm. -/
theorem l2Norm_le_norm (x : SegmentJamesSpace) : x.l2Norm ≤ ‖x‖ := by
  rw [l2Norm_eq_toJamesTree, ← norm_toJamesTree]
  exact JamesTree.l2Norm_le_norm x.toJamesTree

end SegmentJamesSpace

end PaperLib

end
