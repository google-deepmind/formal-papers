module

public import PaperLib.Dynamics.NBody.JacobiTree
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Sequential (Caterpillar) $N$-Body Jacobi Coordinates and Kinetic Decoupling

Sequential (left-comb / caterpillar) Jacobi coordinates for the $N$-body problem, the
$N \times (N - 1)$ matrix $\mathbb{B}$ (Silvestre-Brac et al., 2010), its invertible $N \times N$
barycentric completion, mass-weighted orthogonality, the bridge to
`PaperLib.Dynamics.NBody.JacobiTree`, and decoupling of the relative kinetic operator.

## Main declarations (`Dynamics`)

- `caterpillarTree`, `caterpillarTree_one`, `caterpillarTree_four`,
  `caterpillarTree_leafLabels_nodup`, `mem_caterpillarTree_leafLabels`,
  `numBranches_caterpillarTree`, `caterpillarTreeInternalEquiv`,
  `mem_leftLeaves_caterpillarTreeInternalEquiv_symm`,
  `mem_rightLeaves_caterpillarTreeInternalEquiv_symm`, `seqJacobiPartialSum`, `seqJacobiScale`,
  `seqJacobiB`, `seqJacobiBFull`, `seqJacobiBFullInv`, `seqJacobiBFullInv_mul_seqJacobiBFull`,
  `seqJacobiBFull_mul_inv`, `isUnit_det_seqJacobiBFull`, `det_seqJacobiBFull_ne_zero`,
  `sum_mul_seqJacobiB_eq_zero`, `sum_mul_seqJacobiB_mul_seqJacobiB`, `seqJacobiWeightedCoord`,
  `seqJacobiWeightedMomentum`, `sub_barycenter_eq_sum_seqJacobiB_smul`,
  `pair_diff_eq_sum_seqJacobiB_sub`, `jacobiLeftMass_caterpillarTree`,
  `jacobiRightMass_caterpillarTree`, `jacobiReducedMass_caterpillarTree`,
  `massWeightedJacobiCoord_caterpillarTree`, `massWeightedJacobiMomentum_caterpillarTree`,
  `sum_mul_inner_eq_seqJacobi`, `sum_mul_norm_sq_eq_seqJacobi`,
  `sum_norm_sq_div_two_mul_mass_sub_totalMass_eq_seqJacobi`, `nBodyRelKineticOp`,
  `nBodyRelKineticOp_comp_seqJacobiWeightedCoord`, `sum_laplacian_update_eq_laplacian_piLp`,
  `nBodyRelKineticOp_piLp`, `seqJacobiB_three_unequal`, `det_seqJacobiBFull_three_unequal`,
  `nBodyRelKineticOp_three_unequal_norm_sq`.

## References

* Cintia T. Willemyns, Claude Semay, *Some specific solutions to the translation-invariant
  $N$-body harmonic oscillator Hamiltonian*, arXiv:2108.05171 (2021) (source licensed under CC
  BY 4.0).
-/

public section
namespace Dynamics
open scoped InnerProductSpace Laplacian

/-! ### 1. Caterpillar Binary Tree for Arbitrary `N` -/
private def caterpillarTreeAux (N : ℕ) : (k : ℕ) → k < N → BinaryTreeShape (Fin N)
  | 0, hk => .leaf ⟨0, hk⟩
  | k + 1, hk => .branch (caterpillarTreeAux N k (by omega)) (.leaf ⟨k + 1, hk⟩)

private lemma caterpillarTreeAux_numBranches (N : ℕ) :
    ∀ (k : ℕ) (hk : k < N), (caterpillarTreeAux N k hk).numBranches = k
  | 0, _ => rfl
  | k + 1, hk => by simp [caterpillarTreeAux, caterpillarTreeAux_numBranches N k (by omega)]

private lemma mem_caterpillarTreeAux_leafLabels (N : ℕ) :
    ∀ (k : ℕ) (hk : k < N) (i : Fin N), i ∈ (caterpillarTreeAux N k hk).leafLabels ↔ i.val ≤ k
  | 0, hk, i => by simp [caterpillarTreeAux, Fin.ext_iff]
  | k + 1, hk, i => by
    simp only [caterpillarTreeAux, BinaryTreeShape.leafLabels_branch,
      BinaryTreeShape.leafLabels_leaf, List.mem_append, List.mem_singleton,
      mem_caterpillarTreeAux_leafLabels N k (by omega) i, Fin.ext_iff]; omega

private lemma caterpillarTreeAux_leafLabels_nodup (N : ℕ) :
    ∀ (k : ℕ) (hk : k < N), (caterpillarTreeAux N k hk).leafLabels.Nodup
  | 0, hk => by simp [caterpillarTreeAux]
  | k + 1, hk => List.nodup_append.mpr ⟨caterpillarTreeAux_leafLabels_nodup N k (by omega),
    List.nodup_singleton _, fun a ha b hb hab ↦ by
      have := (mem_caterpillarTreeAux_leafLabels N k (by omega) a).mp ha
      simp only [BinaryTreeShape.leafLabels_leaf, List.mem_singleton] at hb
      have := congrArg Fin.val hab; have : b.val = k + 1 := congrArg Fin.val hb; omega⟩

private lemma leafLabel_caterpillarTreeAux_le (N k : ℕ) (hk : k < N)
    (ℓ : (caterpillarTreeAux N k hk).LeafNode) :
    ((caterpillarTreeAux N k hk).leafLabel ℓ).val ≤ k :=
  (mem_caterpillarTreeAux_leafLabels N k hk _).mp (BinaryTreeShape.leafLabel_mem_leafLabels ℓ)

private def catToFin (N : ℕ) :
    ∀ (k : ℕ) (hk : k < N), (caterpillarTreeAux N k hk).InternalNode → Fin k
  | 0, _, v => by cases v
  | k + 1, _, .root => ⟨k, Nat.lt_succ_self k⟩
  | k + 1, _, .left u => (catToFin N k (by omega) u).castSucc
  | _ + 1, _, .right w => isEmptyElim w

private def catOfFin (N : ℕ) :
    ∀ (k : ℕ) (hk : k < N), Fin k → (caterpillarTreeAux N k hk).InternalNode
  | 0, _, l => Fin.elim0 l
  | k + 1, hk, l => if hl : l.val < k then .left (catOfFin N k (by omega) ⟨l.val, hl⟩) else .root

private lemma catOfFin_lt {N k : ℕ} (hk : k + 1 < N) {l : Fin (k + 1)} (hl : l.val < k) :
    catOfFin N (k + 1) hk l = .left (catOfFin N k (by omega) ⟨l.val, hl⟩) := by
  simp [catOfFin, hl]; rfl

private lemma catOfFin_ge {N k : ℕ} (hk : k + 1 < N) {l : Fin (k + 1)} (hl : ¬ l.val < k) :
    catOfFin N (k + 1) hk l = .root := by simp [catOfFin, hl]; rfl

private lemma catToFin_root {N k : ℕ} (hk : k + 1 < N) :
    catToFin N (k + 1) hk .root = ⟨k, Nat.lt_succ_self k⟩ := rfl

private lemma catToFin_left {N k : ℕ} (hk : k + 1 < N)
    (u : (caterpillarTreeAux N k (by omega)).InternalNode) :
    catToFin N (k + 1) hk (.left u) = (catToFin N k (by omega) u).castSucc := rfl

private lemma catOfFin_catToFin (N : ℕ) : ∀ (k : ℕ) (hk : k < N)
    (v : (caterpillarTreeAux N k hk).InternalNode), catOfFin N k hk (catToFin N k hk v) = v
  | 0, _, v => by cases v
  | k + 1, hk, .root => by rw [catToFin_root, catOfFin_ge hk (Nat.lt_irrefl k)]
  | k + 1, hk, .left u => by
    rw [catToFin_left, catOfFin_lt hk (catToFin N k (by omega) u).isLt]
    simp [Fin.eta, catOfFin_catToFin N k (by omega) u]; rfl
  | _ + 1, _, .right w => isEmptyElim w

private lemma catToFin_catOfFin (N : ℕ) : ∀ (k : ℕ) (hk : k < N) (l : Fin k),
    catToFin N k hk (catOfFin N k hk l) = l
  | 0, _, l => Fin.elim0 l
  | k + 1, hk, l => by
    by_cases hl : l.val < k
    · rw [catOfFin_lt hk hl, catToFin_left]
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) (catToFin_catOfFin N k (by omega) ⟨l.val, hl⟩))
    · rw [catOfFin_ge hk hl, catToFin_root]; have := l.isLt; ext; dsimp; omega

private lemma mem_leftLeaves_branch_left {α : Type*} {l r : BinaryTreeShape α}
    {u : l.InternalNode} (ℓ : (l.branch r).LeafNode) : ℓ ∈ (l.branch r).leftLeaves (.left u) ↔
      ∃ i, ℓ = .left i ∧ i ∈ l.leftLeaves u := by cases ℓ <;> simp

private lemma mem_leftLeaves_branch_root {α : Type*} {l r : BinaryTreeShape α}
    (ℓ : (l.branch r).LeafNode) :
    ℓ ∈ (l.branch r).leftLeaves .root ↔ ∃ i, ℓ = .left i := by cases ℓ <;> simp

private lemma mem_rightLeaves_branch_left {α : Type*} {l r : BinaryTreeShape α}
    {u : l.InternalNode} (ℓ : (l.branch r).LeafNode) : ℓ ∈ (l.branch r).rightLeaves (.left u) ↔
      ∃ i, ℓ = .left i ∧ i ∈ l.rightLeaves u := by cases ℓ <;> simp

private lemma mem_rightLeaves_branch_root {α : Type*} {l r : BinaryTreeShape α}
    (ℓ : (l.branch r).LeafNode) :
    ℓ ∈ (l.branch r).rightLeaves .root ↔ ∃ j, ℓ = .right j := by cases ℓ <;> simp

private lemma mem_leftLeaves_catOfFin (N : ℕ) : ∀ (k : ℕ) (hk : k < N) (l : Fin k)
    (ℓ : (caterpillarTreeAux N k hk).LeafNode),
    ℓ ∈ (caterpillarTreeAux N k hk).leftLeaves (catOfFin N k hk l) ↔
      ((caterpillarTreeAux N k hk).leafLabel ℓ).val ≤ l.val
  | 0, _, l, _ => Fin.elim0 l
  | k + 1, hk, l, ℓ => by
    have := l.isLt; by_cases hl : l.val < k
    · rw [catOfFin_lt hk hl]; refine (mem_leftLeaves_branch_left ℓ).trans ?_; cases ℓ with
      | left i => simp [caterpillarTreeAux, mem_leftLeaves_catOfFin N k (by omega) ⟨l.val, hl⟩ i]
      | right j => cases j; simp [caterpillarTreeAux]; omega
    · rw [catOfFin_ge hk hl]; refine (mem_leftLeaves_branch_root ℓ).trans ?_; cases ℓ with
      | left i =>
        have := leafLabel_caterpillarTreeAux_le N k (by omega) i; simp [caterpillarTreeAux]; omega
      | right j => cases j; simp [caterpillarTreeAux]; omega

private lemma mem_rightLeaves_catOfFin (N : ℕ) : ∀ (k : ℕ) (hk : k < N) (l : Fin k)
    (ℓ : (caterpillarTreeAux N k hk).LeafNode),
    ℓ ∈ (caterpillarTreeAux N k hk).rightLeaves (catOfFin N k hk l) ↔
      ((caterpillarTreeAux N k hk).leafLabel ℓ).val = l.val + 1
  | 0, _, l, _ => Fin.elim0 l
  | k + 1, hk, l, ℓ => by
    have := l.isLt; by_cases hl : l.val < k
    · rw [catOfFin_lt hk hl]; refine (mem_rightLeaves_branch_left ℓ).trans ?_; cases ℓ with
      | left i => simp [caterpillarTreeAux, mem_rightLeaves_catOfFin N k (by omega) ⟨l.val, hl⟩ i]
      | right j => cases j; simp [caterpillarTreeAux]; omega
    · rw [catOfFin_ge hk hl]; refine (mem_rightLeaves_branch_root ℓ).trans ?_; cases ℓ with
      | left i =>
        have := leafLabel_caterpillarTreeAux_le N k (by omega) i; simp [caterpillarTreeAux]; omega
      | right j => cases j; simp [caterpillarTreeAux]; omega

/-- Left-comb (caterpillar) binary tree `(((0, 1), 2), ..., N - 1)` on `Fin N` for `0 < N`. -/
def caterpillarTree (N : ℕ) (hN : 0 < N) : BinaryTreeShape (Fin N) :=
  caterpillarTreeAux N (N - 1) (Nat.sub_lt hN zero_lt_one)

theorem caterpillarTree_one (h1 : 0 < 1) : caterpillarTree 1 h1 = .leaf 0 := by rfl

theorem caterpillarTree_four (h4 : 0 < 4) : caterpillarTree 4 h4 = caterpillarFourTree := by rfl

theorem caterpillarTree_leafLabels_nodup {N : ℕ} (hN : 0 < N) :
    (caterpillarTree N hN).leafLabels.Nodup :=
  caterpillarTreeAux_leafLabels_nodup N (N - 1) (Nat.sub_lt hN zero_lt_one)

theorem mem_caterpillarTree_leafLabels {N : ℕ} (hN : 0 < N) (i : Fin N) :
    i ∈ (caterpillarTree N hN).leafLabels :=
  (mem_caterpillarTreeAux_leafLabels N (N - 1) (Nat.sub_lt hN zero_lt_one) i).mpr (by omega)

@[simp] theorem numBranches_caterpillarTree {N : ℕ} (hN : 0 < N) :
    (caterpillarTree N hN).numBranches = N - 1 :=
  caterpillarTreeAux_numBranches N (N - 1) (Nat.sub_lt hN zero_lt_one)

/-- Canonical equivalence `(Dynamics.caterpillarTree N hN).InternalNode ≃ Fin (N - 1)`. -/
def caterpillarTreeInternalEquiv (N : ℕ) (hN : 0 < N) :
    (caterpillarTree N hN).InternalNode ≃ Fin (N - 1) :=
  ⟨catToFin N (N - 1) _, catOfFin N (N - 1) _,
    catOfFin_catToFin N (N - 1) _, catToFin_catOfFin N (N - 1) _⟩

theorem mem_leftLeaves_caterpillarTreeInternalEquiv_symm {N : ℕ} (hN : 0 < N) (l : Fin (N - 1))
    (ℓ : (caterpillarTree N hN).LeafNode) :
    ℓ ∈ (caterpillarTree N hN).leftLeaves ((caterpillarTreeInternalEquiv N hN).symm l) ↔
      ((caterpillarTree N hN).leafLabel ℓ).val ≤ l.val :=
  mem_leftLeaves_catOfFin N (N - 1) (Nat.sub_lt hN zero_lt_one) l ℓ

theorem mem_rightLeaves_caterpillarTreeInternalEquiv_symm {N : ℕ} (hN : 0 < N) (l : Fin (N - 1))
    (ℓ : (caterpillarTree N hN).LeafNode) :
    ℓ ∈ (caterpillarTree N hN).rightLeaves ((caterpillarTreeInternalEquiv N hN).symm l) ↔
      ((caterpillarTree N hN).leafLabel ℓ).val = l.val + 1 :=
  mem_rightLeaves_catOfFin N (N - 1) (Nat.sub_lt hN zero_lt_one) l ℓ

/-! ### 2. Sequential Jacobi Partial Sums, Scales, Matrix `B`, and Invertible Completion -/
/-- Cumulative partial sum $M_k(\alpha) = \sum_{i < k} \alpha_i$ of `α : Fin N → ℝ`. -/
def seqJacobiPartialSum {N : ℕ} (α : Fin N → ℝ) (k : ℕ) : ℝ :=
  ∑ i : Fin N, if i.val < k then α i else 0

theorem seqJacobiPartialSum_def {N : ℕ} (α : Fin N → ℝ) (k : ℕ) :
    seqJacobiPartialSum α k = ∑ i : Fin N, if i.val < k then α i else 0 := by rfl

@[simp] theorem seqJacobiPartialSum_zero {N : ℕ} (α : Fin N → ℝ) :
    seqJacobiPartialSum α 0 = 0 := by simp [seqJacobiPartialSum_def]

theorem seqJacobiPartialSum_succ {N : ℕ} (α : Fin N → ℝ) {k : ℕ} (hk : k < N) :
    seqJacobiPartialSum α (k + 1) = seqJacobiPartialSum α k + α ⟨k, hk⟩ := by
  simp only [seqJacobiPartialSum_def, show ∀ i : Fin N, (if i.val < k + 1 then α i else 0) =
      (if i.val < k then α i else 0) + (if i = ⟨k, hk⟩ then α i else 0) from fun i ↦ by
      split_ifs <;> simp_all [Fin.ext_iff] <;> omega,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem seqJacobiPartialSum_of_le {N : ℕ} (α : Fin N → ℝ) {k : ℕ} (hk : N ≤ k) :
    seqJacobiPartialSum α k = totalMass α := by
  rw [seqJacobiPartialSum_def, totalMass_def]; exact Finset.sum_congr rfl fun i _ ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (lt_of_lt_of_le i.isLt hk) h

@[simp] theorem seqJacobiPartialSum_self {N : ℕ} (α : Fin N → ℝ) :
    seqJacobiPartialSum α N = totalMass α := seqJacobiPartialSum_of_le α le_rfl

theorem seqJacobiPartialSum_pos {N : ℕ} {α : Fin N → ℝ} (hα : ∀ i, 0 < α i)
    {k : ℕ} (hk : 0 < k) (hN : 0 < N) : 0 < seqJacobiPartialSum α k :=
  seqJacobiPartialSum_def α k ▸ Finset.sum_pos'
    (fun i _ ↦ by split_ifs <;> [exact (hα i).le; exact le_rfl])
    ⟨⟨0, hN⟩, Finset.mem_univ _, by simp [hk, hα _]⟩

theorem seqJacobiPartialSum_ne_zero {N : ℕ} {α : Fin N → ℝ} (hα : ∀ i, 0 < α i)
    {k : ℕ} (hk : 0 < k) (hN : 0 < N) : seqJacobiPartialSum α k ≠ 0 :=
  (seqJacobiPartialSum_pos hα hk hN).ne'

theorem seqJacobiPartialSum_smul {N : ℕ} (c : ℝ) (α : Fin N → ℝ) (k : ℕ) :
    seqJacobiPartialSum (c • α) k = c * seqJacobiPartialSum α k := by
  simp only [seqJacobiPartialSum_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp

/-- Mass-weighted sequential Jacobi scaling factor $s_l(\alpha)$. -/
noncomputable def seqJacobiScale {N : ℕ} (α : Fin N → ℝ) (l : Fin (N - 1)) : ℝ :=
  Real.sqrt (seqJacobiPartialSum α (l.val + 2) /
    (seqJacobiPartialSum α (l.val + 1) * α ⟨l.val + 1, by omega⟩))

theorem seqJacobiScale_def {N : ℕ} (α : Fin N → ℝ) (l : Fin (N - 1)) : seqJacobiScale α l =
    Real.sqrt (seqJacobiPartialSum α (l.val + 2) /
      (seqJacobiPartialSum α (l.val + 1) * α ⟨l.val + 1, by omega⟩)) := by rfl

private lemma seqJacobiScale_rad_pos {N : ℕ} {α : Fin N → ℝ} (hα : ∀ i, 0 < α i)
    (l : Fin (N - 1)) : 0 < seqJacobiPartialSum α (l.val + 2) /
      (seqJacobiPartialSum α (l.val + 1) * α ⟨l.val + 1, by omega⟩) :=
  div_pos (seqJacobiPartialSum_pos hα (by omega) (by have := l.isLt; omega))
    (mul_pos (seqJacobiPartialSum_pos hα (by omega) (by have := l.isLt; omega)) (hα _))

theorem seqJacobiScale_pos {N : ℕ} {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (l : Fin (N - 1)) :
    0 < seqJacobiScale α l :=
  seqJacobiScale_def α l ▸ Real.sqrt_pos.mpr (seqJacobiScale_rad_pos hα l)

theorem seqJacobiScale_sq {N : ℕ} {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (l : Fin (N - 1)) :
    seqJacobiScale α l ^ 2 = seqJacobiPartialSum α (l.val + 2) /
      (seqJacobiPartialSum α (l.val + 1) * α ⟨l.val + 1, by omega⟩) :=
  Real.sq_sqrt (seqJacobiScale_rad_pos hα l).le

theorem seqJacobiScale_inv_sq {N : ℕ} {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (l : Fin (N - 1)) :
    (seqJacobiScale α l)⁻¹ ^ 2 = seqJacobiPartialSum α (l.val + 1) *
      α ⟨l.val + 1, by omega⟩ / seqJacobiPartialSum α (l.val + 2) := by
  rw [inv_pow, seqJacobiScale_sq hα l, inv_div]

/-- Sequential Jacobi matrix $\mathbb{B}(\alpha) \in \mathbb{R}^{N \times (N - 1)}$. -/
noncomputable def seqJacobiB {N : ℕ} (α : Fin N → ℝ) : Matrix (Fin N) (Fin (N - 1)) ℝ :=
  Matrix.of fun i l ↦ if i.val ≤
      l.val then α ⟨l.val + 1, by omega⟩ / seqJacobiPartialSum α (l.val + 2)
    else if i.val = l.val + 1 then
      -(seqJacobiPartialSum α (l.val + 1) / seqJacobiPartialSum α (l.val + 2)) else 0

theorem seqJacobiB_def {N : ℕ} (α : Fin N → ℝ) : seqJacobiB α = Matrix.of fun i l ↦
    if i.val ≤ l.val then α ⟨l.val + 1, by omega⟩ / seqJacobiPartialSum α (l.val + 2)
    else if i.val = l.val + 1 then
      -(seqJacobiPartialSum α (l.val + 1) / seqJacobiPartialSum α (l.val + 2)) else 0 := by rfl

theorem seqJacobiB_apply {N : ℕ} (α : Fin N → ℝ) (i : Fin N) (l : Fin (N - 1)) :
    seqJacobiB α i l =
        if i.val ≤ l.val then α ⟨l.val + 1, by omega⟩ / seqJacobiPartialSum α (l.val + 2)
      else if i.val = l.val + 1 then
        -(seqJacobiPartialSum α (l.val + 1) / seqJacobiPartialSum α (l.val + 2)) else 0 := by rfl

@[simp] theorem seqJacobiB_apply_le {N : ℕ} (α : Fin N → ℝ) {i : Fin N} {l : Fin (N - 1)}
    (hi : i.val ≤ l.val) :
    seqJacobiB α i l = α ⟨l.val + 1, by omega⟩ / seqJacobiPartialSum α (l.val + 2) :=
  seqJacobiB_apply α i l ▸ ite_eq_left_iff.mpr fun h ↦ absurd hi h

@[simp] theorem seqJacobiB_apply_succ {N : ℕ} (α : Fin N → ℝ) {i : Fin N} {l : Fin (N - 1)}
    (hi : i.val = l.val + 1) : seqJacobiB α i l =
      -(seqJacobiPartialSum α (l.val + 1) / seqJacobiPartialSum α (l.val + 2)) := by
  rw [seqJacobiB_apply]; split_ifs <;> first | rfl | omega

@[simp] theorem seqJacobiB_apply_gt {N : ℕ} (α : Fin N → ℝ) {i : Fin N} {l : Fin (N - 1)}
    (hi : l.val + 1 < i.val) : seqJacobiB α i l = 0 := by
  rw [seqJacobiB_apply]; split_ifs <;> first | rfl | omega

private lemma sum_seqJacobiB_smul_eq {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
    (α : Fin N → ℝ) (l : Fin (N - 1)) (f : Fin N → E) : ∑ i : Fin N, seqJacobiB α i l • f i =
      (α ⟨l.val + 1, by omega⟩ / seqJacobiPartialSum α (l.val + 2)) •
        (∑ i : Fin N, if i.val < l.val + 1 then f i else 0) -
        (seqJacobiPartialSum α (l.val + 1) / seqJacobiPartialSum α (l.val + 2)) •
          f ⟨l.val + 1, by omega⟩ := by
  have ht (i : Fin N) : seqJacobiB α i l • f i = (if i.val < l.val + 1 then
      (α ⟨l.val + 1, by omega⟩ / seqJacobiPartialSum α (l.val + 2)) • f i else 0) -
      (if i = ⟨l.val + 1, by omega⟩ then
        (seqJacobiPartialSum α (l.val + 1) / seqJacobiPartialSum α (l.val + 2)) • f i else 0) := by
    rcases lt_trichotomy i.val (l.val + 1) with h | h | h
    · simp [seqJacobiB_apply_le α (Nat.lt_succ_iff.mp h), h, Fin.ext_iff, h.ne]
    · simp [show i = ⟨l.val + 1, by omega⟩ from Fin.ext h, neg_smul]
    · simp [seqJacobiB_apply_gt α h, show ¬ i.val < l.val + 1 by omega, Fin.ext_iff, h.ne']
  simp only [ht, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.smul_sum, smul_ite, smul_zero]

/-- Zero-mean orthogonality: $\sum_{i=0}^{N-1} \alpha_i B_{i,l} = 0$. -/
theorem sum_mul_seqJacobiB_eq_zero {N : ℕ} (α : Fin N → ℝ) (l : Fin (N - 1)) :
    ∑ i : Fin N, α i * seqJacobiB α i l = 0 := by
  rw [Finset.sum_congr rfl fun i _ ↦ mul_comm (α i) _,
    Finset.sum_congr rfl fun i _ ↦ (smul_eq_mul _ _).symm, sum_seqJacobiB_smul_eq,
    ← seqJacobiPartialSum_def, smul_eq_mul, smul_eq_mul]; ring

private lemma sum_mul_seqJacobiB_mul_seqJacobiB_of_lt {N : ℕ} (α : Fin N → ℝ)
    {l m : Fin (N - 1)} (hlm : l.val < m.val) :
    ∑ i : Fin N, α i * seqJacobiB α i l * seqJacobiB α i m = 0 := by
  rw [Finset.sum_congr rfl fun i _ ↦ (show α i * seqJacobiB α i l * seqJacobiB α i m =
      (α i * seqJacobiB α i l) * (α ⟨m.val + 1, by omega⟩ / seqJacobiPartialSum α (m.val + 2)) by
    by_cases hi : i.val ≤ l.val + 1 <;> [rw [seqJacobiB_apply_le α (l := m) (by omega)];
      rw [seqJacobiB_apply_gt α (l := l) (by omega), mul_zero, zero_mul, zero_mul]]),
    ← Finset.sum_mul, sum_mul_seqJacobiB_eq_zero α l, zero_mul]

/-- Mass-weighted column orthogonality of $\mathbb{B}(\alpha)$. -/
theorem sum_mul_seqJacobiB_mul_seqJacobiB {N : ℕ} {α : Fin N → ℝ} (hα : ∀ i, 0 < α i)
    (l m : Fin (N - 1)) : ∑ i : Fin N, α i * seqJacobiB α i l * seqJacobiB α i m =
      if l = m then (seqJacobiScale α l)⁻¹ ^ 2 else 0 := by
  rcases lt_trichotomy l.val m.val with hlt | heq | hgt
  · rw [ite_eq_right_iff.mpr fun h ↦ by simp [h] at hlt]
    exact sum_mul_seqJacobiB_mul_seqJacobiB_of_lt α hlt
  · obtain rfl := Fin.ext heq; have hN : 0 < N := by have := l.isLt; omega
    have hsum : (∑ i : Fin N, if i.val < l.val + 1 then α i * seqJacobiB α i l else 0) =
        seqJacobiPartialSum α (l.val + 1) * (α ⟨l.val + 1, by omega⟩ /
          seqJacobiPartialSum α (l.val + 2)) := by
      rw [seqJacobiPartialSum_def, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by
        split_ifs <;> [rw [seqJacobiB_apply_le α (by omega)]; simp]
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, seqJacobiScale_inv_sq hα l,
      Finset.sum_congr rfl fun i _ ↦ show α i * seqJacobiB α i l * seqJacobiB α i l =
        seqJacobiB α i l • (α i * seqJacobiB α i l) by simp only [smul_eq_mul]; ring,
      sum_seqJacobiB_smul_eq, hsum, seqJacobiB_apply_succ α rfl]
    have hd := seqJacobiPartialSum_ne_zero hα (by omega : 0 < l.val + 2) hN
    rw [seqJacobiPartialSum_succ α (by omega : l.val + 1 < N)] at hd ⊢
    simp only [smul_eq_mul]; field_simp [hd]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ by simp [h] at hgt,
      Finset.sum_congr rfl fun i _ ↦ mul_right_comm (α i) _ _]
    exact sum_mul_seqJacobiB_mul_seqJacobiB_of_lt α hgt

/-- Invertible $N \times N$ completion of $\mathbb{B}(\alpha)$ with last column `1`. -/
noncomputable def seqJacobiBFull {N : ℕ} (_hN : 0 < N) (α : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun i j ↦ if hj : j.val < N - 1 then seqJacobiB α i ⟨j.val, hj⟩ else 1

theorem seqJacobiBFull_def {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) : seqJacobiBFull hN α =
    Matrix.of fun i j ↦ if hj : j.val < N - 1 then seqJacobiB α i ⟨j.val, hj⟩ else 1 := by rfl

theorem seqJacobiBFull_apply {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) (i j : Fin N) :
    seqJacobiBFull hN α i j = if hj : j.val < N - 1 then seqJacobiB α i ⟨j.val, hj⟩ else 1 := by rfl

@[simp] theorem seqJacobiBFull_apply_lt {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) (i : Fin N)
    {j : Fin N} (hj : j.val < N - 1) : seqJacobiBFull hN α i j = seqJacobiB α i ⟨j.val, hj⟩ := by
  rw [seqJacobiBFull_apply]; split_ifs; rfl

@[simp] theorem seqJacobiBFull_apply_last {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) (i : Fin N)
    {j : Fin N} (hj : j.val = N - 1) : seqJacobiBFull hN α i j = 1 := by
  rw [seqJacobiBFull_apply]; split_ifs <;> first | rfl | omega

/-- Explicit inverse of `Dynamics.seqJacobiBFull`. -/
noncomputable def seqJacobiBFullInv {N : ℕ} (_hN : 0 < N) (α : Fin N → ℝ) :
    Matrix (Fin N) (Fin N) ℝ := Matrix.of fun l a ↦ if hl : l.val < N - 1 then
  (seqJacobiScale α ⟨l.val, hl⟩) ^ 2 * α a * seqJacobiB α a ⟨l.val, hl⟩
else α a / seqJacobiPartialSum α N

theorem seqJacobiBFullInv_def {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) : seqJacobiBFullInv hN α =
    Matrix.of fun l a ↦ if hl : l.val < N - 1 then (seqJacobiScale α ⟨l.val, hl⟩) ^ 2 * α a *
      seqJacobiB α a ⟨l.val, hl⟩ else α a / seqJacobiPartialSum α N := by rfl

theorem seqJacobiBFullInv_apply {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) (l a : Fin N) :
    seqJacobiBFullInv hN α l a =
        if hl : l.val < N - 1 then (seqJacobiScale α ⟨l.val, hl⟩) ^ 2 * α a *
      seqJacobiB α a ⟨l.val, hl⟩ else α a / seqJacobiPartialSum α N := by rfl

@[simp] theorem seqJacobiBFullInv_apply_lt {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) {l : Fin N}
    (hl : l.val < N - 1) (a : Fin N) : seqJacobiBFullInv hN α l a =
      (seqJacobiScale α ⟨l.val, hl⟩) ^ 2 * α a * seqJacobiB α a ⟨l.val, hl⟩ := by
  rw [seqJacobiBFullInv_apply]; split_ifs; rfl

@[simp] theorem seqJacobiBFullInv_apply_last {N : ℕ} (hN : 0 < N) (α : Fin N → ℝ) {l : Fin N}
    (hl : l.val = N - 1) (a : Fin N) :
    seqJacobiBFullInv hN α l a = α a / seqJacobiPartialSum α N := by
  rw [seqJacobiBFullInv_apply]; split_ifs <;> first | rfl | omega

/-- Left-inverse identity `seqJacobiBFullInv hN α * seqJacobiBFull hN α = 1`. -/
theorem seqJacobiBFullInv_mul_seqJacobiBFull {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ}
    (hα : ∀ i, 0 < α i) : seqJacobiBFullInv hN α * seqJacobiBFull hN α = 1 := by
  ext l j; rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hl : l.val < N - 1 <;> by_cases hj : j.val < N - 1
  · simp only [seqJacobiBFullInv_apply_lt hN α hl, seqJacobiBFull_apply_lt hN α _ hj, mul_assoc,
      ← Finset.mul_sum]
    rw [Finset.sum_congr rfl fun a _ ↦ (mul_assoc (α a) _ _).symm,
      sum_mul_seqJacobiB_mul_seqJacobiB hα ⟨l.val, hl⟩ ⟨j.val, hj⟩]
    by_cases hlj : l = j <;> [ (subst hlj; simp [(seqJacobiScale_pos hα ⟨l.val, hl⟩).ne']);
      simp [hlj, Fin.val_injective.ne hlj] ]
  · rw [ite_eq_right_iff.mpr fun h : l = j ↦ False.elim (hj (h ▸ hl))]
    simp only [seqJacobiBFullInv_apply_lt hN α hl, seqJacobiBFull_apply_last hN α _ (j := j)
      (by omega), mul_one, mul_assoc, ← Finset.mul_sum, sum_mul_seqJacobiB_eq_zero, mul_zero]
  · rw [ite_eq_right_iff.mpr fun h : l = j ↦ False.elim (hl (h ▸ hj))]
    simp only [seqJacobiBFullInv_apply_last hN α (l := l) (by omega),
      seqJacobiBFull_apply_lt hN α _ hj, div_eq_inv_mul, mul_assoc, ← Finset.mul_sum,
      sum_mul_seqJacobiB_eq_zero, mul_zero]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) h]
    simp only [seqJacobiBFullInv_apply_last hN α (l := l) (by omega),
      seqJacobiBFull_apply_last hN α _ (j := j) (by omega), mul_one, ← Finset.sum_div,
      seqJacobiPartialSum_self, ← totalMass_def, div_self (totalMass_ne_zero hN hα)]

/-- Right-inverse identity `seqJacobiBFull hN α * seqJacobiBFullInv hN α = 1`. -/
theorem seqJacobiBFull_mul_inv {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) :
    seqJacobiBFull hN α * seqJacobiBFullInv hN α = 1 :=
  mul_eq_one_comm.mp (seqJacobiBFullInv_mul_seqJacobiBFull hN hα)

theorem isUnit_det_seqJacobiBFull {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) :
    IsUnit (seqJacobiBFull hN α).det := isUnit_iff_exists_inv'.mpr
  ⟨_, by rw [← Matrix.det_mul, seqJacobiBFullInv_mul_seqJacobiBFull hN hα, Matrix.det_one]⟩

theorem det_seqJacobiBFull_ne_zero {N : ℕ} (hN : 0 < N) {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) :
    (seqJacobiBFull hN α).det ≠ 0 := (isUnit_det_seqJacobiBFull hN hα).ne_zero

/-! ### 3. Weighted Coordinates, Reconstruction, and Bridge to `JacobiTree` -/
section ModuleCoords
variable {N : ℕ} {E : Type*} [AddCommGroup E] [Module ℝ E]
/-- Mass-weighted sequential Jacobi coordinate
$\tilde{\boldsymbol{\rho}}_l(\alpha, r) = s_l(\alpha) \sum_{i=0}^{N-1} \alpha_i B_{i,l} r_i$. -/
noncomputable def seqJacobiWeightedCoord (α : Fin N → ℝ) (r : Fin N → E) (l : Fin (N - 1)) : E :=
  seqJacobiScale α l • ∑ i : Fin N, (α i * seqJacobiB α i l) • r i

theorem seqJacobiWeightedCoord_def (α : Fin N → ℝ) (r : Fin N → E) (l : Fin (N - 1)) :
    seqJacobiWeightedCoord α r l =
      seqJacobiScale α l • ∑ i : Fin N, (α i * seqJacobiB α i l) • r i := by rfl

theorem seqJacobiWeightedCoord_apply (α : Fin N → ℝ) (r : Fin N → E) (l : Fin (N - 1)) :
    seqJacobiWeightedCoord α r l =
      seqJacobiScale α l • ∑ i : Fin N, (α i * seqJacobiB α i l) • r i := by rfl

@[simp] theorem seqJacobiWeightedCoord_add (α : Fin N → ℝ) (r₁ r₂ : Fin N → E) (l : Fin (N - 1)) :
    seqJacobiWeightedCoord α (r₁ + r₂) l =
      seqJacobiWeightedCoord α r₁ l + seqJacobiWeightedCoord α r₂ l := by
  simp only [seqJacobiWeightedCoord_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

@[simp] theorem seqJacobiWeightedCoord_sub (α : Fin N → ℝ) (r₁ r₂ : Fin N → E) (l : Fin (N - 1)) :
    seqJacobiWeightedCoord α (r₁ - r₂) l =
      seqJacobiWeightedCoord α r₁ l - seqJacobiWeightedCoord α r₂ l := by
  simp only [seqJacobiWeightedCoord_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

@[simp] theorem seqJacobiWeightedCoord_smul (α : Fin N → ℝ) (c : ℝ) (r : Fin N → E)
    (l : Fin (N - 1)) :
    seqJacobiWeightedCoord α (c • r) l = c • seqJacobiWeightedCoord α r l := by
  simp only [seqJacobiWeightedCoord_def, Pi.smul_apply, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring

@[simp] theorem seqJacobiWeightedCoord_add_const (α : Fin N → ℝ) (r : Fin N → E) (c : E)
    (l : Fin (N - 1)) :
    seqJacobiWeightedCoord α (fun i ↦ r i + c) l = seqJacobiWeightedCoord α r l := by
  simp only [seqJacobiWeightedCoord_def, smul_add, Finset.sum_add_distrib]
  rw [← Finset.sum_smul, sum_mul_seqJacobiB_eq_zero, zero_smul, smul_zero, add_zero]

/-- Mass-weighted conjugate sequential Jacobi momentum
$\tilde{\boldsymbol{\pi}}_l(\alpha, p) = s_l(\alpha) \sum_{i=0}^{N-1} B_{i,l} p_i$. -/
noncomputable def seqJacobiWeightedMomentum (α : Fin N → ℝ) (p : Fin N → E)
    (l : Fin (N - 1)) : E :=
  seqJacobiScale α l • ∑ i : Fin N, seqJacobiB α i l • p i

theorem seqJacobiWeightedMomentum_def (α : Fin N → ℝ) (p : Fin N → E) (l : Fin (N - 1)) :
    seqJacobiWeightedMomentum α p l =
      seqJacobiScale α l • ∑ i : Fin N, seqJacobiB α i l • p i := by rfl

theorem seqJacobiWeightedMomentum_apply (α : Fin N → ℝ) (p : Fin N → E) (l : Fin (N - 1)) :
    seqJacobiWeightedMomentum α p l =
      seqJacobiScale α l • ∑ i : Fin N, seqJacobiB α i l • p i := by rfl

@[simp] theorem seqJacobiWeightedMomentum_add (α : Fin N → ℝ) (p₁ p₂ : Fin N → E)
    (l : Fin (N - 1)) : seqJacobiWeightedMomentum α (p₁ + p₂) l =
      seqJacobiWeightedMomentum α p₁ l + seqJacobiWeightedMomentum α p₂ l := by
  simp only [seqJacobiWeightedMomentum_def, Pi.add_apply, smul_add, Finset.sum_add_distrib]

@[simp] theorem seqJacobiWeightedMomentum_sub (α : Fin N → ℝ) (p₁ p₂ : Fin N → E)
    (l : Fin (N - 1)) : seqJacobiWeightedMomentum α (p₁ - p₂) l =
      seqJacobiWeightedMomentum α p₁ l - seqJacobiWeightedMomentum α p₂ l := by
  simp only [seqJacobiWeightedMomentum_def, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]

@[simp] theorem seqJacobiWeightedMomentum_smul (α : Fin N → ℝ) (c : ℝ) (p : Fin N → E)
    (l : Fin (N - 1)) :
    seqJacobiWeightedMomentum α (c • p) l = c • seqJacobiWeightedMomentum α p l := by
  simp only [seqJacobiWeightedMomentum_def, Pi.smul_apply, Finset.smul_sum, smul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring

theorem seqJacobiWeightedMomentum_velocity (m₀ : ℝ) (α : Fin N → ℝ) (u : Fin N → E)
    (l : Fin (N - 1)) : seqJacobiWeightedMomentum α (fun i ↦ (m₀ * α i) • u i) l =
      m₀ • seqJacobiWeightedCoord α u l := by
  simp only [seqJacobiWeightedMomentum_def, seqJacobiWeightedCoord_def, Finset.smul_sum,
    smul_smul]
  exact Finset.sum_congr rfl fun i _ ↦ by congr 1; ring

/-- Reconstruction of particle displacements relative to the barycenter. -/
theorem sub_barycenter_eq_sum_seqJacobiB_smul {m₀ : ℝ} (hm₀ : 0 < m₀) {α : Fin N → ℝ}
    (hα : ∀ i, 0 < α i) (r : Fin N → E) (i : Fin N) : r i - barycenter (fun k ↦ m₀ * α k) r =
      ∑ l : Fin (N - 1), (seqJacobiScale α l * seqJacobiB α i l) •
        seqJacobiWeightedCoord α r l := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Fin.pos i).ne'; have hN := Nat.succ_pos n
  rw [show r i = (∑ k : Fin (n + 1), ∑ l : Fin n, (seqJacobiBFull hN α i l.castSucc *
      seqJacobiBFullInv hN α l.castSucc k) • r k) + barycenter (fun k ↦ m₀ * α k) r by
    rw [show r i = ∑ k : Fin (n + 1), (seqJacobiBFull hN α * seqJacobiBFullInv hN α) i k • r k
        by simp [seqJacobiBFull_mul_inv hN hα, Matrix.one_apply],
      show (fun k ↦ m₀ * α k) = m₀ • α from rfl, barycenter_smul_mass hm₀.ne', barycenter_def,
      ← seqJacobiPartialSum_self, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.mul_apply, Fin.sum_univ_castSucc, add_smul, Finset.sum_smul,
      seqJacobiBFull_apply_last hN α i (Fin.val_last n),
      seqJacobiBFullInv_apply_last hN α (Fin.val_last n) k, one_mul, smul_smul, div_eq_inv_mul,
      mul_comm], add_sub_cancel_right, Finset.sum_comm]
  simp only [seqJacobiWeightedCoord_def, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [seqJacobiBFull_apply_lt hN α i l.isLt, seqJacobiBFullInv_apply_lt hN α l.isLt k]
  simp only [Fin.val_castSucc, Fin.eta]; congr 1; ring

/-- Pairwise displacement reconstruction from mass-weighted sequential Jacobi coordinates. -/
theorem pair_diff_eq_sum_seqJacobiB_sub {α : Fin N → ℝ} (hα : ∀ i, 0 < α i)
    (r : Fin N → E) (i j : Fin N) : r i - r j = ∑ l : Fin (N - 1),
      (seqJacobiScale α l * (seqJacobiB α i l - seqJacobiB α j l)) •
        seqJacobiWeightedCoord α r l := by
  rw [show r i - r j = (r i - barycenter (fun k ↦ 1 * α k) r) -
      (r j - barycenter (fun k ↦ 1 * α k) r) by abel,
    sub_barycenter_eq_sum_seqJacobiB_smul one_pos hα r i,
    sub_barycenter_eq_sum_seqJacobiB_smul one_pos hα r j, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [← sub_smul]; congr 1; ring
end ModuleCoords

private lemma sum_filter_caterpillarTree {N : ℕ} (hN : 0 < N) {M : Type*} [AddCommMonoid M]
    (S : Finset (caterpillarTree N hN).LeafNode) (P : ℕ → Prop) [DecidablePred P]
    (hS : ∀ ℓ, ℓ ∈ S ↔ P ((caterpillarTree N hN).leafLabel ℓ).val) (f : Fin N → M) :
    ∑ ℓ ∈ S, f ((caterpillarTree N hN).leafLabel ℓ) = ∑ i : Fin N, if P i.val then f i else 0 := by
  let e := (caterpillarTree N hN).leafEquivFin (caterpillarTree_leafLabels_nodup hN)
    (mem_caterpillarTree_leafLabels hN)
  rw [show S = Finset.univ.filter fun ℓ ↦ P ((caterpillarTree N hN).leafLabel ℓ).val by
      ext ℓ; simp [hS ℓ], Finset.sum_filter,
    ← (funext (BinaryTreeShape.leafEquivFin_apply _ _) : (⇑e : _ → Fin N) = _)]
  exact Equiv.sum_comp e fun i ↦ if P i.val then f i else 0

private lemma sum_leftLeaves_caterpillarTree {N : ℕ} (hN : 0 < N) {M : Type*} [AddCommMonoid M]
    (l : Fin (N - 1)) (f : Fin N → M) :
    ∑ ℓ ∈ (caterpillarTree N hN).leftLeaves ((caterpillarTreeInternalEquiv N hN).symm l),
        f ((caterpillarTree N hN).leafLabel ℓ) =
      ∑ i : Fin N, if i.val < l.val + 1 then f i else 0 := by
  simpa only [Nat.lt_succ_iff] using sum_filter_caterpillarTree hN _ (· ≤ l.val)
    (mem_leftLeaves_caterpillarTreeInternalEquiv_symm hN l) f

private lemma sum_rightLeaves_caterpillarTree {N : ℕ} (hN : 0 < N) {M : Type*} [AddCommMonoid M]
    (l : Fin (N - 1)) (f : Fin N → M) :
    ∑ ℓ ∈ (caterpillarTree N hN).rightLeaves ((caterpillarTreeInternalEquiv N hN).symm l),
        f ((caterpillarTree N hN).leafLabel ℓ) = f ⟨l.val + 1, by omega⟩ := by
  rw [sum_filter_caterpillarTree hN _ (· = l.val + 1)
      (mem_rightLeaves_caterpillarTreeInternalEquiv_symm hN l), Finset.sum_eq_single
      ⟨l.val + 1, by omega⟩ (fun i _ h ↦ by simp [Fin.ext_iff] at h; simp [h]) (by simp)]; simp

theorem jacobiLeftMass_caterpillarTree {N : ℕ} (hN : 0 < N) (m : Fin N → ℝ) (l : Fin (N - 1)) :
    jacobiLeftMass (caterpillarTree N hN) (m ∘ (caterpillarTree N hN).leafLabel)
        ((caterpillarTreeInternalEquiv N hN).symm l) = seqJacobiPartialSum m (l.val + 1) := by
  rw [jacobiLeftMass_def, clusterMass_def]; exact sum_leftLeaves_caterpillarTree hN l m

theorem jacobiRightMass_caterpillarTree {N : ℕ} (hN : 0 < N) (m : Fin N → ℝ) (l : Fin (N - 1)) :
    jacobiRightMass (caterpillarTree N hN) (m ∘ (caterpillarTree N hN).leafLabel)
        ((caterpillarTreeInternalEquiv N hN).symm l) = m ⟨l.val + 1, by omega⟩ := by
  rw [jacobiRightMass_def, clusterMass_def]; exact sum_rightLeaves_caterpillarTree hN l m

theorem jacobiReducedMass_caterpillarTree {N : ℕ} (hN : 0 < N) {m₀ : ℝ} {α : Fin N → ℝ}
    (hα : ∀ i, 0 < α i) (l : Fin (N - 1)) : jacobiReducedMass (caterpillarTree N hN)
      ((fun i ↦ m₀ * α i) ∘ (caterpillarTree N hN).leafLabel)
      ((caterpillarTreeInternalEquiv N hN).symm l) = m₀ * (seqJacobiScale α l)⁻¹ ^ 2 := by
  rw [jacobiReducedMass_def, jacobiLeftMass_caterpillarTree, jacobiRightMass_caterpillarTree,
    seqJacobiScale_inv_sq hα l, show (fun i ↦ m₀ * α i) = m₀ • α from rfl,
    seqJacobiPartialSum_smul, ← mul_add, (seqJacobiPartialSum_succ α (by omega)).symm]
  have hd := seqJacobiPartialSum_ne_zero hα (by omega : 0 < l.val + 2) hN
  by_cases hm₀ : m₀ = 0 <;> [simp [hm₀]; field_simp [hm₀, hd]]

/-- Bridge between `Dynamics.massWeightedJacobiCoord` on `Dynamics.caterpillarTree` and
`Dynamics.seqJacobiWeightedCoord` (equal up to `-1`). -/
theorem massWeightedJacobiCoord_caterpillarTree {N : ℕ} (hN : 0 < N) {E : Type*}
    [AddCommGroup E] [Module ℝ E] {m₀ : ℝ} (hm₀ : 0 < m₀) {α : Fin N → ℝ}
    (hα : ∀ i, 0 < α i) (r : Fin N → E) (l : Fin (N - 1)) :
    massWeightedJacobiCoord (caterpillarTree N hN)
        ((fun i ↦ m₀ * α i) ∘ (caterpillarTree N hN).leafLabel) m₀
        (r ∘ (caterpillarTree N hN).leafLabel) ((caterpillarTreeInternalEquiv N hN).symm l) =
      -seqJacobiWeightedCoord α r l := by
  have hs := seqJacobiScale_pos hα l
  rw [massWeightedJacobiCoord_def, jacobiReducedMass_caterpillarTree hN hα l,
    mul_div_cancel_left₀ _ hm₀.ne', Real.sqrt_sq (inv_pos.mpr hs).le, jacobiCoord_def,
    clusterBarycenter_def, clusterBarycenter_def, ← jacobiLeftMass_def, ← jacobiRightMass_def,
    jacobiLeftMass_caterpillarTree, jacobiRightMass_caterpillarTree]
  simp only [Function.comp_apply]
  rw [sum_rightLeaves_caterpillarTree hN l fun i ↦ (m₀ * α i) • r i,
    sum_leftLeaves_caterpillarTree hN l fun i ↦ (m₀ * α i) • r i,
    show (∑ i : Fin N, if i.val < l.val + 1 then (m₀ * α i) • r i else 0) =
      m₀ • ∑ i : Fin N, if i.val < l.val + 1 then α i • r i else 0 by
      rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [mul_smul],
    show (fun i ↦ m₀ * α i) = m₀ • α from rfl, seqJacobiPartialSum_smul,
    inv_smul_smul₀ (mul_pos hm₀ (hα ⟨l.val + 1, by omega⟩)).ne', mul_inv_rev, smul_smul,
    mul_assoc, inv_mul_cancel₀ hm₀.ne', mul_one, seqJacobiWeightedCoord_def,
    Finset.sum_congr rfl fun i _ ↦ (by rw [mul_comm, mul_smul] :
      (α i * seqJacobiB α i l) • r i = seqJacobiB α i l • (α i • r i)), sum_seqJacobiB_smul_eq,
    smul_sub, smul_sub, neg_sub, smul_smul, smul_smul, smul_smul, smul_smul]
  have hsc : seqJacobiScale α l * (seqJacobiScale α l)⁻¹ ^ 2 = (seqJacobiScale α l)⁻¹ := by
    rw [sq, ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]
  congr 2 <;> [ (rw [← hsc, seqJacobiScale_inv_sq hα l]; ring);
    (rw [← hsc, seqJacobiScale_inv_sq hα l]
     field_simp [seqJacobiPartialSum_ne_zero hα (by omega : 0 < l.val + 1) hN,
       seqJacobiPartialSum_ne_zero hα (by omega : 0 < l.val + 2) hN,
       (hα ⟨l.val + 1, by omega⟩).ne']) ]

/-- Bridge between `Dynamics.massWeightedJacobiMomentum` on `Dynamics.caterpillarTree` and
`Dynamics.seqJacobiWeightedMomentum` (equal up to `-1`). -/
theorem massWeightedJacobiMomentum_caterpillarTree {N : ℕ} (hN : 0 < N) {E : Type*}
    [AddCommGroup E] [Module ℝ E] {m₀ : ℝ} (hm₀ : 0 < m₀) {α : Fin N → ℝ}
    (hα : ∀ i, 0 < α i) (p : Fin N → E) (l : Fin (N - 1)) :
    massWeightedJacobiMomentum (caterpillarTree N hN)
        ((fun i ↦ m₀ * α i) ∘ (caterpillarTree N hN).leafLabel) m₀
        (p ∘ (caterpillarTree N hN).leafLabel) ((caterpillarTreeInternalEquiv N hN).symm l) =
      -seqJacobiWeightedMomentum α p l := by
  rw [massWeightedJacobiMomentum_def, jacobiReducedMass_caterpillarTree hN hα l,
    show m₀ / (m₀ * (seqJacobiScale α l)⁻¹ ^ 2) = (seqJacobiScale α l) ^ 2 by
      field_simp [hm₀.ne'], Real.sqrt_sq (seqJacobiScale_pos hα l).le, jacobiMomentum_def,
    jacobiLeftMass_caterpillarTree, jacobiRightMass_caterpillarTree]
  simp only [Function.comp_apply]
  rw [sum_rightLeaves_caterpillarTree hN l p, sum_leftLeaves_caterpillarTree hN l p,
    show (fun i ↦ m₀ * α i) = m₀ • α from rfl, seqJacobiPartialSum_smul, ← mul_add,
    (seqJacobiPartialSum_succ α (by omega)).symm, seqJacobiWeightedMomentum_def, ← smul_neg]
  congr 1; rw [sum_seqJacobiB_smul_eq, neg_sub, mul_inv_rev, smul_sub, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> field_simp [hm₀.ne']

/-- Orthogonal mass-metric inner product splitting in sequential Jacobi coordinates. -/
theorem sum_mul_inner_eq_seqJacobi {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m₀ : ℝ} (hm₀ : 0 < m₀) {α : Fin N → ℝ} (hα : ∀ i, 0 < α i)
    (u w : Fin N → E) : ∑ i : Fin N, (m₀ * α i) * ⟪u i, w i⟫_ℝ =
      totalMass (fun i ↦ m₀ * α i) *
          ⟪barycenter (fun i ↦ m₀ * α i) u, barycenter (fun i ↦ m₀ * α i) w⟫_ℝ +
        m₀ * ∑ l : Fin (N - 1),
          ⟪seqJacobiWeightedCoord α u l, seqJacobiWeightedCoord α w l⟫_ℝ := by
  by_cases hN : N = 0; · subst hN; simp [totalMass_def]
  · have hNpos : 0 < N := Nat.pos_of_ne_zero hN
    have hlim := massInner_comp_equiv_eq_jacobi (caterpillarTree N hNpos)
      ((caterpillarTree N hNpos).leafEquivFin (caterpillarTree_leafLabels_nodup hNpos)
        (mem_caterpillarTree_leafLabels hNpos)) (fun i ↦ mul_pos hm₀ (hα i)) u w
    rw [massInner_def, funext (BinaryTreeShape.leafEquivFin_apply _ _)] at hlim
    rw [hlim]; congr 1; rw [← Equiv.sum_comp (caterpillarTreeInternalEquiv N hNpos).symm,
      Finset.mul_sum]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← inner_neg_neg (seqJacobiWeightedCoord α u l) _,
      ← massWeightedJacobiCoord_caterpillarTree hNpos hm₀ hα u l,
      ← massWeightedJacobiCoord_caterpillarTree hNpos hm₀ hα w l]
    simp only [massWeightedJacobiCoord_def, jacobiReducedMass_caterpillarTree hNpos hα l,
      mul_div_cancel_left₀ _ hm₀.ne', Real.sqrt_sq (inv_pos.mpr (seqJacobiScale_pos hα l)).le,
      real_inner_smul_left, real_inner_smul_right]; ring

/-- Orthogonal kinetic / moment-of-inertia norm-squared splitting. -/
theorem sum_mul_norm_sq_eq_seqJacobi {N : ℕ} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m₀ : ℝ} (hm₀ : 0 < m₀) {α : Fin N → ℝ} (hα : ∀ i, 0 < α i)
    (u : Fin N → E) : ∑ i : Fin N, (m₀ * α i) * ‖u i‖ ^ 2 =
      totalMass (fun i ↦ m₀ * α i) * ‖barycenter (fun i ↦ m₀ * α i) u‖ ^ 2 +
        m₀ * ∑ l : Fin (N - 1), ‖seqJacobiWeightedCoord α u l‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using sum_mul_inner_eq_seqJacobi hm₀ hα u u

/-- Relative kinetic energy identity in conjugate sequential Jacobi momenta. -/
theorem sum_norm_sq_div_two_mul_mass_sub_totalMass_eq_seqJacobi {N : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i) (p : Fin N → E) :
    ∑ i : Fin N, ‖p i‖ ^ 2 / (2 * (m₀ * α i)) -
        ‖∑ i : Fin N, p i‖ ^ 2 / (2 * totalMass (fun i ↦ m₀ * α i)) =
      (∑ l : Fin (N - 1), ‖seqJacobiWeightedMomentum α p l‖ ^ 2) / (2 * m₀) := by
  by_cases hN : N = 0; · subst hN; simp [totalMass_def]
  · have hm : ∀ i, 0 < m₀ * α i := fun i ↦ mul_pos hm₀ (hα i)
    have hM := totalMass_pos (Nat.pos_of_ne_zero hN) hm
    have h := sum_mul_norm_sq_eq_seqJacobi hm₀ hα fun i ↦ (m₀ * α i)⁻¹ • p i
    rw [show barycenter (fun i ↦ m₀ * α i) (fun i ↦ (m₀ * α i)⁻¹ • p i) =
        (totalMass (fun i ↦ m₀ * α i))⁻¹ • ∑ i : Fin N, p i by
        simp only [barycenter_def, smul_inv_smul₀ (hm _).ne'],
      Finset.sum_congr rfl fun l _ ↦ congrArg (‖·‖ ^ 2) (show
        seqJacobiWeightedCoord α (fun i ↦ (m₀ * α i)⁻¹ • p i) l =
          m₀⁻¹ • seqJacobiWeightedMomentum α p l by
        rw [seqJacobiWeightedCoord_def, seqJacobiWeightedMomentum_def, smul_comm]; congr 1
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by
          rw [smul_smul, smul_smul]; congr 1; field_simp [hm₀.ne', (hα i).ne'])] at h
    simp only [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hm _).le),
      Real.norm_of_nonneg (inv_nonneg.mpr hm₀.le), Real.norm_of_nonneg (inv_nonneg.mpr hM.le),
      mul_pow, inv_pow, ← Finset.mul_sum] at h
    exact sub_eq_of_eq_add' <| by
      rw [Finset.sum_congr rfl fun i _ ↦ (by field_simp [(hm i).ne'] :
          ‖p i‖ ^ 2 / (2 * (m₀ * α i)) = (m₀ * α i * ((m₀ ^ 2 * α i ^ 2)⁻¹ * ‖p i‖ ^ 2)) / 2),
        ← Finset.sum_div, h]; field_simp [hm₀.ne', hM.ne']

/-! ### 4. Relative Schrödinger Kinetic Operator and Laplacian Decoupling -/
/-- Relative $N$-body Schrödinger kinetic differential operator in particle coordinates. -/
noncomputable def nBodyRelKineticOp {N D : ℕ} (m : Fin N → ℝ)
    (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin D)) : ℝ :=
  -(∑ i : Fin N, (1 / (2 * m i)) * Δ (fun x ↦ Φ (Function.update r i x)) (r i)) +
    (1 / (2 * totalMass m)) * Δ (fun t : EuclideanSpace ℝ (Fin D) ↦ Φ (fun i ↦ r i + t)) 0

theorem nBodyRelKineticOp_def {N D : ℕ} (m : Fin N → ℝ)
    (Φ : (Fin N → EuclideanSpace ℝ (Fin D)) → ℝ) (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyRelKineticOp m Φ r = -(∑ i : Fin N, (1 / (2 * m i)) *
        Δ (fun x ↦ Φ (Function.update r i x)) (r i)) + (1 / (2 * totalMass m)) *
      Δ (fun t : EuclideanSpace ℝ (Fin D) ↦ Φ (fun i ↦ r i + t)) 0 := by rfl

private lemma update_eq_single_add_zero {N : ℕ} {E : Type*} [AddCommMonoid E] (r : Fin N → E)
    (i : Fin N) (x : E) :
    Function.update r i x = (fun k ↦ if k = i then x else 0) + Function.update r i 0 := by
  ext k; by_cases hk : k = i <;> simp [hk]

private noncomputable def piLpScaleCLM {M : Type*} {D : ℕ} (c : M → ℝ) :
    EuclideanSpace ℝ (Fin D) →L[ℝ] PiLp 2 (fun _ : M ↦ EuclideanSpace ℝ (Fin D)) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : M ↦ EuclideanSpace ℝ (Fin D))).symm :
      (M → EuclideanSpace ℝ (Fin D)) →L[ℝ] _).comp
    (ContinuousLinearMap.pi fun l ↦ c l • .id ℝ (EuclideanSpace ℝ (Fin D)))

private lemma piLpScaleCLM_apply {M : Type*} {D : ℕ} (c : M → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : piLpScaleCLM c x = WithLp.toLp 2 (fun l ↦ c l • x) := rfl

private lemma piLpScaleCLM_basis {M : Type*} [Fintype M] {D : ℕ} (c : M → ℝ) (d : Fin D) :
    let _ := Classical.decEq M
    piLpScaleCLM c (EuclideanSpace.basisFun (Fin D) ℝ d) = ∑ l : M,
      c l • (Pi.orthonormalBasis (fun _ : M ↦ EuclideanSpace.basisFun (Fin D) ℝ)) ⟨l, d⟩ := by
  classical
  dsimp only; apply PiLp.ext; intro l
  rw [piLpScaleCLM_apply, WithLp.ofLp_toLp, WithLp.ofLp_sum, Finset.sum_apply,
    Finset.sum_eq_single l
      (fun l' _ hne ↦ by simp [PiLp.smul_apply, Pi.orthonormalBasis_apply, hne.symm])
      (fun hm ↦ absurd (Finset.mem_univ _) hm)]
  simp [PiLp.smul_apply, Pi.orthonormalBasis_apply]

private lemma laplacian_piLp_update_eq {M : Type*} [Fintype M] {N D : ℕ}
    {Ψ : PiLp 2 (fun _ : M ↦ EuclideanSpace ℝ (Fin D)) → ℝ} (hΨ : ContDiff ℝ 2 Ψ)
    (g : (Fin N → EuclideanSpace ℝ (Fin D)) → PiLp 2 (fun _ : M ↦ EuclideanSpace ℝ (Fin D)))
    (r : Fin N → EuclideanSpace ℝ (Fin D)) (i : Fin N) (c : M → ℝ)
    (hg : ∀ x, g (Function.update r i x) = piLpScaleCLM c x + g (Function.update r i 0)) :
    let _ := Classical.decEq M
    Δ (fun x ↦ Ψ (g (Function.update r i x))) (r i) = ∑ d : Fin D, ∑ l : M, ∑ m : M,
      c l * c m * bilinearIteratedFDerivTwo ℝ Ψ (g r)
        ((Pi.orthonormalBasis (fun _ : M ↦ EuclideanSpace.basisFun (Fin D) ℝ)) ⟨l, d⟩)
        ((Pi.orthonormalBasis (fun _ : M ↦ EuclideanSpace.basisFun (Fin D) ℝ)) ⟨m, d⟩) := by
  classical
  let b := EuclideanSpace.basisFun (Fin D) ℝ; let Bprod := Pi.orthonormalBasis (fun _ : M ↦ b)
  let L := piLpScaleCLM (D := D) c; let c₀ := g (Function.update r i 0)
  let H := bilinearIteratedFDerivTwo ℝ Ψ (g r)
  have hz : L (r i) + c₀ = g r := by rw [← hg (r i), Function.update_eq_self]
  have hΨs : ContDiff ℝ 2 (fun z ↦ Ψ (z + c₀)) := hΨ.comp (contDiff_id.add contDiff_const)
  rw [show (fun x ↦ Ψ (g (Function.update r i x))) = (fun z ↦ Ψ (z + c₀)) ∘ L from
      funext fun x ↦ congrArg Ψ (hg x),
    congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _ b) (r i)]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [L.iteratedFDeriv_comp_right hΨs (r i) le_rfl, iteratedFDeriv_comp_add_right']; dsimp only
  rw [hz, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    show (fun j : Fin 2 ↦ L (![b d, b d] j)) = ![L (b d), L (b d)] by
      funext j; fin_cases j <;> rfl, ← bilinearIteratedFDerivTwo_eq_iteratedFDeriv]
  change H (L (b d)) (L (b d)) = _
  rw [piLpScaleCLM_basis c d, show H (∑ l, c l • Bprod ⟨l, d⟩) =
      ∑ l, c l • H (Bprod ⟨l, d⟩) by simp only [map_sum, map_smul], LinearMap.sum_apply]
  simp only [map_sum, map_smul, LinearMap.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring

/-- **Chain-rule Laplacian decoupling for the relative $N$-body kinetic operator**. -/
theorem nBodyRelKineticOp_comp_seqJacobiWeightedCoord {N D : ℕ} {m₀ : ℝ} (hm₀ : 0 < m₀)
    {α : Fin N → ℝ} (hα : ∀ i, 0 < α i)
    {Ψ : PiLp 2 (fun _ : Fin (N - 1) ↦ EuclideanSpace ℝ (Fin D)) → ℝ}
    (hΨ : ContDiff ℝ 2 Ψ) (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyRelKineticOp (fun i ↦ m₀ * α i)
        (fun q ↦ Ψ (WithLp.toLp 2 (seqJacobiWeightedCoord α q))) r =
      -(1 / (2 * m₀)) * Δ Ψ (WithLp.toLp 2 (seqJacobiWeightedCoord α r)) := by
  let Bprod := Pi.orthonormalBasis (fun _ : Fin (N - 1) ↦ EuclideanSpace.basisFun (Fin D) ℝ)
  let z := WithLp.toLp 2 (seqJacobiWeightedCoord α r); let H := bilinearIteratedFDerivTwo ℝ Ψ z
  let w : Fin N → Fin (N - 1) → ℝ := fun i l ↦ seqJacobiScale α l * α i * seqJacobiB α i l
  rw [nBodyRelKineticOp_def, show (fun t : EuclideanSpace ℝ (Fin D) ↦
      Ψ (WithLp.toLp 2 (seqJacobiWeightedCoord α fun i ↦ r i + t))) = fun _ ↦ Ψ z from
      funext fun t ↦ by congr 2; funext l; exact seqJacobiWeightedCoord_add_const α r t l,
    InnerProductSpace.laplacian_const, Pi.zero_apply, mul_zero, add_zero]
  have hterm : ∀ i : Fin N,
      Δ (fun x ↦ Ψ (WithLp.toLp 2 (seqJacobiWeightedCoord α (Function.update r i x)))) (r i) =
        ∑ d : Fin D, ∑ l : Fin (N - 1), ∑ m : Fin (N - 1),
          w i l * w i m * H (Bprod ⟨l, d⟩) (Bprod ⟨m, d⟩) := fun i ↦
    laplacian_piLp_update_eq hΨ (fun q ↦ WithLp.toLp 2 (seqJacobiWeightedCoord α q)) r i (w i)
      fun x ↦ PiLp.ext fun l ↦ by
      simp only [PiLp.add_apply, piLpScaleCLM_apply]
      rw [update_eq_single_add_zero, seqJacobiWeightedCoord_add]; congr 1
      simp [seqJacobiWeightedCoord_apply, smul_smul, mul_assoc, w]
  simp_rw [hterm, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl fun d _ ↦ (show _ = (1 / (2 * m₀)) *
      ∑ l : Fin (N - 1), H (Bprod ⟨l, d⟩) (Bprod ⟨l, d⟩) by
    rw [Finset.sum_comm]
    trans ∑ l : Fin (N - 1), ∑ m : Fin (N - 1), ((seqJacobiScale α l * seqJacobiScale α m /
        (2 * m₀)) * ∑ i : Fin N, α i * seqJacobiB α i l * seqJacobiB α i m) *
        H (Bprod ⟨l, d⟩) (Bprod ⟨m, d⟩)
    · refine Finset.sum_congr rfl fun l _ ↦ ?_; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_; simp_rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by dsimp [w]; field_simp [hm₀.ne', (hα i).ne']
    · simp_rw [sum_mul_seqJacobiB_mul_seqJacobiB hα, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [Finset.sum_eq_single l (fun _ _ h ↦ by simp [h.symm]) (by simp)]
      simp only [ite_true]; field_simp [hm₀.ne', (seqJacobiScale_pos hα l).ne']),
    ← Finset.mul_sum, show Δ Ψ z = ∑ d : Fin D, ∑ l : Fin (N - 1), H (Bprod ⟨l, d⟩) (Bprod ⟨l, d⟩)
      by rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis Ψ Bprod) z,
        Fintype.sum_sigma, Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ (bilinearIteratedFDerivTwo_eq_iteratedFDeriv Ψ z _ _).symm]
  ring

/-- Total configuration-space Laplacian on `PiLp 2` splits into particle Laplacians. -/
theorem sum_laplacian_update_eq_laplacian_piLp {N D : ℕ}
    {Φ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin D)) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    (∑ i : Fin N, Δ (fun x ↦ Φ (WithLp.toLp 2 (Function.update r i x))) (r i)) =
      Δ Φ (WithLp.toLp 2 r) := by
  let Bprod := Pi.orthonormalBasis (fun _ : Fin N ↦ EuclideanSpace.basisFun (Fin D) ℝ)
  let z := WithLp.toLp 2 r
  simp_rw [fun i ↦ (show Δ (fun x ↦ Φ (WithLp.toLp 2 (Function.update r i x))) (r i) =
      ∑ d : Fin D, iteratedFDeriv ℝ 2 Φ z ![Bprod ⟨i, d⟩, Bprod ⟨i, d⟩] by
    rw [laplacian_piLp_update_eq hΦ (fun q ↦ WithLp.toLp 2 q) r i (fun k ↦ if k = i then 1 else 0)
      fun x ↦ PiLp.ext fun k ↦ by by_cases hk : k = i <;> simp [piLpScaleCLM_apply, hk]]
    exact Finset.sum_congr rfl fun d _ ↦ by
      rw [Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (by simp),
        Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (by simp)]
      simp only [ite_true, one_mul]; exact bilinearIteratedFDerivTwo_eq_iteratedFDeriv Φ z _ _)]
  rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis Φ Bprod) z,
    ← Fintype.sum_sigma']

/-- Equal-mass `PiLp 2` expression of `Dynamics.nBodyRelKineticOp`. -/
theorem nBodyRelKineticOp_piLp {N D : ℕ} (m₀ : ℝ)
    {Φ : PiLp 2 (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin D)) → ℝ} (hΦ : ContDiff ℝ 2 Φ)
    (r : Fin N → EuclideanSpace ℝ (Fin D)) :
    nBodyRelKineticOp (fun _ ↦ m₀) (fun q ↦ Φ (WithLp.toLp 2 q)) r =
      -(1 / (2 * m₀)) * Δ Φ (WithLp.toLp 2 r) +
        (1 / (2 * totalMass (fun _ : Fin N ↦ m₀))) *
          Δ (fun t : EuclideanSpace ℝ (Fin D) ↦ Φ (WithLp.toLp 2 (fun i ↦ r i + t))) 0 := by
  rw [nBodyRelKineticOp_def, ← Finset.mul_sum, sum_laplacian_update_eq_laplacian_piLp hΦ r]; ring

/-! ### 5. Non-Vacuity Witnesses for `N = 3` Unequal Masses `![1, 2, 3]` -/
/-- Explicit evaluation of `Dynamics.seqJacobiB ![1, 2, 3]`. -/
theorem seqJacobiB_three_unequal : seqJacobiB (![1, 2, 3] : Fin 3 → ℝ) 0 0 = 2 / 3 ∧
    seqJacobiB (![1, 2, 3] : Fin 3 → ℝ) 1 0 = -1 / 3 ∧
    seqJacobiB (![1, 2, 3] : Fin 3 → ℝ) 2 0 = 0 ∧
    seqJacobiB (![1, 2, 3] : Fin 3 → ℝ) 0 1 = 1 / 2 ∧
    seqJacobiB (![1, 2, 3] : Fin 3 → ℝ) 1 1 = 1 / 2 ∧
    seqJacobiB (![1, 2, 3] : Fin 3 → ℝ) 2 1 = -1 / 2 := by
  simp [seqJacobiPartialSum_def, totalMass_def, Fin.sum_univ_three]; norm_num

/-- Explicit unit determinant for `Dynamics.seqJacobiBFull` on `![1, 2, 3]`. -/
theorem det_seqJacobiBFull_three_unequal :
    (seqJacobiBFull (by decide : 0 < 3) (![1, 2, 3] : Fin 3 → ℝ)).det = 1 := by
  rw [Matrix.det_fin_three]
  simp [seqJacobiPartialSum_def, totalMass_def, Fin.sum_univ_three]; norm_num

/-- Non-vacuity witness for Laplacian decoupling with `N = 3` unequal masses `![1, 2, 3]`. -/
theorem nBodyRelKineticOp_three_unequal_norm_sq {D : ℕ} (r : Fin 3 → EuclideanSpace ℝ (Fin D)) :
    nBodyRelKineticOp (![1, 2, 3] : Fin 3 → ℝ)
        (fun q ↦ ‖WithLp.toLp 2 (seqJacobiWeightedCoord (![1, 2, 3] : Fin 3 → ℝ) q)‖ ^ 2) r =
      -(2 * (D : ℝ)) := by
  have hdec := nBodyRelKineticOp_comp_seqJacobiWeightedCoord one_pos
    (α := (![1, 2, 3] : Fin 3 → ℝ)) (fun i ↦ by fin_cases i <;> norm_num)
    (contDiff_norm_sq ℝ : ContDiff ℝ 2
      (fun y : PiLp 2 (fun _ : Fin (3 - 1) ↦ EuclideanSpace ℝ (Fin D)) ↦ ‖y‖ ^ 2)) r
  rw [show (fun i : Fin 3 ↦ (1 : ℝ) * ![1, 2, 3] i) = ![1, 2, 3] from
      funext fun i ↦ one_mul _, TauCeti.laplacian_norm_sq,
    show Module.finrank ℝ (PiLp 2 fun _ : Fin 2 ↦ EuclideanSpace ℝ (Fin D)) = 2 * D by
      rw [(WithLp.linearEquiv 2 ℝ _).finrank_eq, Module.finrank_pi_fintype]; simp] at hdec
  rw [hdec]; push_cast; ring
end Dynamics
