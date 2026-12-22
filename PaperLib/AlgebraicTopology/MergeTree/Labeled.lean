module

public import PaperLib.AlgebraicTopology.MergeTree.Interleaving
public import PaperLib.Topology.MetricSpace.IntrinsicPseudometric
public import Mathlib.LinearAlgebra.Matrix.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Labeled Merge Trees, Cophenetic Matrices, and Intrinsic Metric Equality

This module develops labeled merge trees `LabeledMergeTree`, their induced cophenetic matrices
and labeled interleaving distance $d_{\mathrm{I}}^{\mathrm{L}}$, the characterization of
cophenetic (reverse-ultrametric) matrices `Matrix.IsCopheneticMatrix`, the minimax Floyd–Warshall
subdominant ultrametric projection `Matrix.subdominantUltrametric`, constructive realization of
cophenetic matrices as cellular merge trees `treeOfCopheneticMatrix`, the upper bound
$d_{\mathrm{I}} \le d_{\mathrm{I}}^{\mathrm{L}}$, $1$-Lipschitz paths in $\mathrm{MT}_n$ from
convex combinations of cophenetic matrices, labeled reductions from $\delta$-good maps and
$\delta$-interleavings, and the global equality $d_{\mathrm{I}} = \widehat{d}_{\mathrm{I}}$ with
geodesic realization in $\mathrm{MT}_{n+m}$ (Gasparovic et al. 2025).

## Main declarations

- `Matrix.IsCopheneticMatrix`, `Matrix.isCopheneticMatrix_iff`,
  `Matrix.subdominantUltrametric`, `Matrix.abs_sub_subdominantUltrametric_le`,
  `Matrix.isCopheneticMatrix_subdominantUltrametric`,
  `Matrix.IsCopheneticMatrix.subdominantUltrametric_eq`
- `AlgebraicTopology.LabeledMergeTree`, `AlgebraicTopology.LabeledMergeTree.pos_n`,
  `AlgebraicTopology.LabeledMergeTree.leaves_card_le`,
  `AlgebraicTopology.LabeledMergeTree.copheneticMatrix`,
  `AlgebraicTopology.LabeledMergeTree.copheneticMatrix_isCopheneticMatrix`,
  `AlgebraicTopology.LabeledMergeTree.labeledInterleavingDist`
- `AlgebraicTopology.ClusterVertex`, `AlgebraicTopology.treeOfCopheneticMatrix`,
  `AlgebraicTopology.labeledOfCopheneticMatrix`,
  `AlgebraicTopology.copheneticMatrix_labeledOfCopheneticMatrix`
- `AlgebraicTopology.LabeledMergeTree.interleavingDist_le_labeledInterleavingDist`,
  `AlgebraicTopology.LabeledMergeTree.exists_lip_path_toMT_subspace_of_labeled`,
  `AlgebraicTopology.LabeledMergeTree.nonempty_iso_of_copheneticMatrix_eq`
- `AlgebraicTopology.MergeTree.exists_labeled_of_isGoodMap`,
  `AlgebraicTopology.MergeTree.exists_labeled_of_isInterleaving`,
  `AlgebraicTopology.MergeTree.exists_labeled_eq_interleavingDist`
- `AlgebraicTopology.intrinsicDist_eq_dist_MT`,
  `AlgebraicTopology.exists_isIntrinsicGeodesic_MT_subspace`

## References

* David Beers, Gillian Grindstaff, *Intrinsic Bottleneck Distance for Merge Trees*,
  arXiv:2509.02755 (2025) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Cophenetic Matrices and Minimax Floyd–Warshall Closure -/

namespace Matrix

/-- A real `n × n` matrix `M` is *cophenetic* (reverse-ultrametric) if it is symmetric, has
column-wise minimal diagonal entries `M i i ≤ M i j`, and satisfies the reverse ultrametric
inequality `M i j ≤ max (M i k) (M k j)`. -/
structure IsCopheneticMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- Symmetry `Mᵀ = M`. -/
  symm : Mᵀ = M
  /-- Diagonal entries are minimal in each row: `M i i ≤ M i j`. -/
  diag_le : ∀ i j : Fin n, M i i ≤ M i j
  /-- Reverse ultrametric inequality: `M i j ≤ max (M i k) (M k j)`. -/
  ultra : ∀ i j k : Fin n, M i j ≤ max (M i k) (M k j)

/-- Characterization of `Matrix.IsCopheneticMatrix`. -/
lemma isCopheneticMatrix_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    M.IsCopheneticMatrix ↔
      Mᵀ = M ∧ (∀ i j : Fin n, M i i ≤ M i j) ∧
        (∀ i j k : Fin n, M i j ≤ max (M i k) (M k j)) :=
  ⟨fun h ↦ ⟨h.symm, h.diag_le, h.ultra⟩, fun ⟨hs, hd, hu⟩ ↦ ⟨hs, hd, hu⟩⟩

/-- Entrywise symmetry for a cophenetic matrix. -/
theorem IsCopheneticMatrix.apply_comm {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsCopheneticMatrix) (i j : Fin n) : M i j = M j i := by
  have h := congrFun (congrFun hM.symm j) i
  simpa only [Matrix.transpose_apply] using h

/-- One minimax Floyd–Warshall pivot step at index `k`. -/
noncomputable def fwStep {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  if hk : k < n then Matrix.of fun i j ↦ min (A i j) (max (A i ⟨k, hk⟩) (A ⟨k, hk⟩ j)) else A

/-- Definitional unfolding of `Matrix.fwStep`. -/
lemma fwStep_def {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) :
    fwStep k A =
      if hk : k < n then Matrix.of fun i j ↦ min (A i j) (max (A i ⟨k, hk⟩) (A ⟨k, hk⟩ j))
      else A := by rfl

/-- Iterated minimax Floyd–Warshall relaxation over the first `k` pivots. -/
noncomputable def fw {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => A
  | k + 1 => fwStep k (fw A k)

@[simp, grind =] lemma fw_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : fw A 0 = A := by rfl

@[simp, grind =] lemma fw_succ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    fw A (k + 1) = fwStep k (fw A k) := by rfl

/-- Subdominant ultrametric (cophenetic) closure of a square real matrix via minimax
Floyd–Warshall relaxation over all pivots `0, ..., n - 1`. -/
noncomputable def subdominantUltrametric {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := fw A n

lemma subdominantUltrametric_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    A.subdominantUltrametric = fw A n := by rfl

private lemma fwStep_le {n : ℕ} (k : ℕ) (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    fwStep k A i j ≤ A i j := by
  dsimp only [fwStep]; split_ifs with hk; exacts [min_le_left _ _, le_rfl]

/-- Every entry of `A.subdominantUltrametric` is bounded above by the corresponding entry of
`A`. -/
theorem subdominantUltrametric_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    A.subdominantUltrametric i j ≤ A i j := by
  rw [subdominantUltrametric_def]
  suffices h : ∀ k, fw A k i j ≤ A i j from h n
  intro k; induction k with
  | zero => exact le_rfl
  | succ k ih => exact (fwStep_le k (fw A k) i j).trans ih

private lemma abs_sub_max_le {a b c d r : ℝ} (hac : |a - c| ≤ r) (hbd : |b - d| ≤ r) :
    |max a b - max c d| ≤ r := by
  rw [abs_sub_le_iff] at hac hbd ⊢
  exact ⟨sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left c d, hac.1])
      (by linarith [le_max_right c d, hbd.1])),
    sub_le_iff_le_add.mpr (max_le (by linarith [le_max_left a b, hac.2])
      (by linarith [le_max_right a b, hbd.2]))⟩

private lemma abs_sub_min_le {a b c d r : ℝ} (hac : |a - c| ≤ r) (hbd : |b - d| ≤ r) :
    |min a b - min c d| ≤ r := by
  rw [abs_sub_le_iff] at hac hbd ⊢
  exact ⟨sub_le_iff_le_add.mpr (by
      rw [add_min]; exact le_min (min_le_of_left_le (by linarith))
        (min_le_of_right_le (by linarith))),
    sub_le_iff_le_add.mpr (by
      rw [add_min]; exact le_min (min_le_of_left_le (by linarith))
        (min_le_of_right_le (by linarith)))⟩

/-- `1`-Lipschitz stability of `Matrix.subdominantUltrametric` in the entrywise $\ell^\infty$
norm. -/
theorem abs_sub_subdominantUltrametric_le {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} {r : ℝ}
    (hr : ∀ a b : Fin n, |A a b - B a b| ≤ r) (i j : Fin n) :
    |A.subdominantUltrametric i j - B.subdominantUltrametric i j| ≤ r := by
  rw [subdominantUltrametric_def, subdominantUltrametric_def]
  suffices h : ∀ k (i j : Fin n), |fw A k i j - fw B k i j| ≤ r from h n i j
  intro k
  induction k with
  | zero => exact hr
  | succ k ih =>
    intro i j
    simp only [fw_succ, fwStep]
    split_ifs with hk
    · exact abs_sub_min_le (ih i j) (abs_sub_max_le (ih i ⟨k, hk⟩) (ih ⟨k, hk⟩ j))
    · exact ih i j

private lemma fwStep_symm {n : ℕ} (k : ℕ) {A : Matrix (Fin n) (Fin n) ℝ} (hA : Aᵀ = A) :
    (fwStep k A)ᵀ = fwStep k A := by
  dsimp only [fwStep]
  split_ifs with hk
  · ext i j
    have hij := congrFun (congrFun hA i) j
    have hik := congrFun (congrFun hA i) ⟨k, hk⟩
    have hkj := congrFun (congrFun hA ⟨k, hk⟩) j
    simp only [Matrix.transpose_apply, Matrix.of_apply] at hij hik hkj ⊢
    rw [hij, hik, hkj, max_comm]
  · exact hA

private lemma fwStep_diag_le {n : ℕ} (k : ℕ) {A : Matrix (Fin n) (Fin n) ℝ}
    (hd : ∀ i j : Fin n, A i i ≤ A i j) (i j : Fin n) :
    fwStep k A i i ≤ fwStep k A i j := by
  dsimp only [fwStep]
  split_ifs with hk
  · simp only [Matrix.of_apply]
    have h1 : A i i ≤ A i j := hd i j
    have h2 : A i i ≤ A i ⟨k, hk⟩ := hd i ⟨k, hk⟩
    exact (min_le_left _ _).trans (le_min h1 (h2.trans (le_max_left _ _)))
  · exact hd i j

private lemma fwStep_ultra_invariant {n : ℕ} (k : ℕ) (hk : k < n)
    {A : Matrix (Fin n) (Fin n) ℝ}
    (hinv : ∀ i j (p : Fin n), p.val < k → A i j ≤ max (A i p) (A p j))
    (i j : Fin n) (p : Fin n) (hp : p.val < k + 1) :
    fwStep k A i j ≤ max (fwStep k A i p) (fwStep k A p j) := by
  have hk' : ∀ a b : Fin n, fwStep k A a b =
      min (A a b) (max (A a ⟨k, hk⟩) (A ⟨k, hk⟩ b)) := fun a b ↦ by
    simp only [fwStep, hk, ↓reduceDIte, Matrix.of_apply]
  have hfixL : ∀ a : Fin n, fwStep k A a ⟨k, hk⟩ = A a ⟨k, hk⟩ := fun a ↦ by
    rw [hk']; exact min_eq_left (le_max_left _ _)
  have hfixR : ∀ b : Fin n, fwStep k A ⟨k, hk⟩ b = A ⟨k, hk⟩ b := fun b ↦ by
    rw [hk']; exact min_eq_left (le_max_right _ _)
  rcases Nat.lt_succ_iff_lt_or_eq.mp hp with hpk | hpk
  · rw [hk' i j, hk' i p, hk' p j]
    rcases le_total (A i p) (max (A i ⟨k, hk⟩) (A ⟨k, hk⟩ p)) with hip | hip <;>
      rcases le_total (A p j) (max (A p ⟨k, hk⟩) (A ⟨k, hk⟩ j)) with hpj | hpj
    · rw [min_eq_left hip, min_eq_left hpj]
      exact (min_le_left _ _).trans (hinv i j p hpk)
    · rw [min_eq_left hip, min_eq_right hpj]
      refine (min_le_right _ _).trans (max_le ?_ (le_max_of_le_right (le_max_right _ _)))
      exact (hinv i ⟨k, hk⟩ p hpk).trans (max_le (le_max_left _ _)
        (le_max_of_le_right (le_max_left _ _)))
    · rw [min_eq_right hip, min_eq_left hpj]
      refine (min_le_right _ _).trans (max_le (le_max_of_le_left (le_max_left _ _)) ?_)
      exact (hinv ⟨k, hk⟩ j p hpk).trans (max_le (le_max_of_le_left (le_max_right _ _))
        (le_max_right _ _))
    · rw [min_eq_right hip, min_eq_right hpj]
      exact (min_le_right _ _).trans (max_le (le_max_of_le_left (le_max_left _ _))
        (le_max_of_le_right (le_max_right _ _)))
  · have hp_eq : p = ⟨k, hk⟩ := Fin.ext hpk
    subst hp_eq
    rw [hfixL, hfixR, hk']
    exact min_le_right _ _

/-- The subdominant ultrametric closure of any symmetric matrix with row-minimal diagonal
entries is cophenetic. -/
theorem isCopheneticMatrix_subdominantUltrametric {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsymm : Aᵀ = A) (hdiag : ∀ i j : Fin n, A i i ≤ A i j) :
    A.subdominantUltrametric.IsCopheneticMatrix := by
  rw [subdominantUltrametric_def]
  suffices h : ∀ k ≤ n, (fw A k)ᵀ = fw A k ∧ (∀ i j : Fin n, fw A k i i ≤ fw A k i j) ∧
      (∀ i j (p : Fin n), p.val < k → fw A k i j ≤ max (fw A k i p) (fw A k p j)) by
    obtain ⟨h1, h2, h3⟩ := h n le_rfl
    exact ⟨h1, h2, fun i j p ↦ h3 i j p p.isLt⟩
  intro k hk
  induction k with
  | zero => exact ⟨hsymm, hdiag, fun _ _ _ hp ↦ (Nat.not_lt_zero _ hp).elim⟩
  | succ k ih =>
    obtain ⟨hs, hd, hu⟩ := ih (Nat.le_of_succ_le hk)
    exact ⟨fwStep_symm k hs, fwStep_diag_le k hd,
      fun i j p hp ↦ fwStep_ultra_invariant k hk hu i j p hp⟩

/-- Every cophenetic matrix is a fixed point of `Matrix.subdominantUltrametric`. -/
theorem IsCopheneticMatrix.subdominantUltrametric_eq {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsCopheneticMatrix) : M.subdominantUltrametric = M := by
  rw [subdominantUltrametric_def]
  suffices h : ∀ k, fw M k = M from h n
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [fw_succ, ih, fwStep]
    split_ifs with hk
    · ext i j
      simp only [Matrix.of_apply]
      exact min_eq_left (hM.ultra i j ⟨k, hk⟩)
    · rfl

/-- `Matrix.subdominantUltrametric` is idempotent on symmetric matrices with row-minimal
diagonal entries. -/
theorem subdominantUltrametric_idempotent {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hsymm : Aᵀ = A) (hdiag : ∀ i j : Fin n, A i i ≤ A i j) :
    A.subdominantUltrametric.subdominantUltrametric = A.subdominantUltrametric :=
  (isCopheneticMatrix_subdominantUltrametric hsymm hdiag).subdominantUltrametric_eq

/-- Maximality of `Matrix.subdominantUltrametric`: any cophenetic matrix entrywise `≤ A` is
entrywise `≤ A.subdominantUltrametric`. -/
theorem le_subdominantUltrametric_of_isCopheneticMatrix {n : ℕ}
    {A B : Matrix (Fin n) (Fin n) ℝ} (hB : B.IsCopheneticMatrix) (hle : ∀ i j, B i j ≤ A i j)
    (i j : Fin n) : B i j ≤ A.subdominantUltrametric i j := by
  rw [subdominantUltrametric_def]
  suffices h : ∀ k (i j : Fin n), B i j ≤ fw A k i j from h n i j
  intro k
  induction k with
  | zero => exact hle
  | succ k ih =>
    intro i j
    simp only [fw_succ, fwStep]
    split_ifs with hk
    · exact le_min (ih i j) ((hB.ultra i j ⟨k, hk⟩).trans (max_le_max (ih i _) (ih _ j)))
    · exact ih i j

end Matrix

/-! ### 2. Labeled Merge Trees and Cophenetic Matrices -/

namespace AlgebraicTopology

open Filter Function Set
open scoped Topology unitInterval Matrix

section LabeledDefs

/-- A labeled merge tree with `n` labels: a cellular merge tree `tree : MergeTree V` equipped
with a labeling `label : Fin n → tree` whose image covers every leaf of `tree`. -/
structure LabeledMergeTree (V : Type*) [Fintype V] (n : ℕ) where
  /-- Underlying cellular merge tree. -/
  tree : MergeTree V
  /-- Labeling map assigning points of `tree` to indices in `Fin n`. -/
  label : Fin n → tree
  /-- Every leaf of `tree` is covered by at least one label. -/
  leaves_subset : ∀ l ∈ tree.leaves, ∃ i : Fin n, label i = l

namespace LabeledMergeTree

variable {V V₁ V₂ V₃ : Type*} [Fintype V] [Fintype V₁] [Fintype V₂] [Fintype V₃] {n : ℕ}

/-- Every labeled merge tree has at least one label (`0 < n`), since every merge tree has at
least one leaf. -/
theorem pos_n (L : LabeledMergeTree V n) : 0 < n := by
  obtain ⟨l, hl⟩ := Finset.card_pos.mp L.tree.one_le_leaves_card
  obtain ⟨i, _⟩ := L.leaves_subset l hl
  exact Fin.pos i

/-- The number of leaves of a labeled merge tree is at most the number of labels `n`. -/
theorem leaves_card_le (L : LabeledMergeTree V n) : L.tree.leaves.card ≤ n := by
  classical
  have hsub : L.tree.leaves ⊆ Finset.univ.image L.label := fun l hl ↦ by
    obtain ⟨i, rfl⟩ := L.leaves_subset l hl
    exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
  exact (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (Finset.card_fin n).le)

/-- The isomorphism class of a labeled merge tree with `n` labels lies in `MT.subspace n`. -/
theorem toMT_mem_subspace (L : LabeledMergeTree V n) : L.tree.toMT ∈ MT.subspace n := by
  rw [MT.mem_subspace_iff, toMT_numLeaves]
  exact L.leaves_card_le

/-- The cophenetic matrix `M_{ij} = f(\mathrm{LCA}(\pi(i), \pi(j)))` of a labeled merge tree
`L`. -/
noncomputable def copheneticMatrix (L : LabeledMergeTree V n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ L.tree (L.tree.lca (L.label i) (L.label j))

/-- Definitional unfolding of `LabeledMergeTree.copheneticMatrix`. -/
lemma copheneticMatrix_def (L : LabeledMergeTree V n) :
    L.copheneticMatrix = Matrix.of fun i j ↦ L.tree (L.tree.lca (L.label i) (L.label j)) := by
  rfl

/-- Entry evaluation of `LabeledMergeTree.copheneticMatrix`. -/
@[simp, grind =] theorem copheneticMatrix_apply (L : LabeledMergeTree V n) (i j : Fin n) :
    L.copheneticMatrix i j = L.tree (L.tree.lca (L.label i) (L.label j)) := by rfl

/-- Diagonal entries of `LabeledMergeTree.copheneticMatrix` recover the label heights. -/
@[grind =] theorem copheneticMatrix_diag (L : LabeledMergeTree V n) (i : Fin n) :
    L.copheneticMatrix i i = L.tree (L.label i) := by
  rw [copheneticMatrix_apply, L.tree.lca_eq_self_of_le le_rfl]

/-- Symmetry of `LabeledMergeTree.copheneticMatrix`. -/
theorem copheneticMatrix_symm (L : LabeledMergeTree V n) :
    L.copheneticMatrixᵀ = L.copheneticMatrix := by
  ext i j
  simp only [Matrix.transpose_apply, copheneticMatrix_apply, L.tree.lca_comm]

/-- Entrywise symmetry of `LabeledMergeTree.copheneticMatrix`. -/
theorem copheneticMatrix_apply_comm (L : LabeledMergeTree V n) (i j : Fin n) :
    L.copheneticMatrix i j = L.copheneticMatrix j i := by
  simp only [copheneticMatrix_apply, L.tree.lca_comm]

/-- The cophenetic matrix of any labeled merge tree satisfies `Matrix.IsCopheneticMatrix`. -/
theorem copheneticMatrix_isCopheneticMatrix (L : LabeledMergeTree V n) :
    L.copheneticMatrix.IsCopheneticMatrix where
  symm := L.copheneticMatrix_symm
  diag_le i j := by
    rw [copheneticMatrix_diag, copheneticMatrix_apply]
    exact L.tree.monotone_toFun (L.tree.le_lca_left _ _)
  ultra i j k := by
    simp only [copheneticMatrix_apply]
    rcases L.tree.totalOrder_above (L.tree.le_lca_right (L.label i) (L.label k))
        (L.tree.le_lca_left (L.label k) (L.label j)) with h | h
    · refine le_max_of_le_right (L.tree.monotone_toFun (L.tree.lca_le ?_ ?_))
      · exact (L.tree.le_lca_left (L.label i) (L.label k)).trans h
      · exact L.tree.le_lca_right (L.label k) (L.label j)
    · refine le_max_of_le_left (L.tree.monotone_toFun (L.tree.lca_le ?_ ?_))
      · exact L.tree.le_lca_left (L.label i) (L.label k)
      · exact (L.tree.le_lca_right (L.label k) (L.label j)).trans h

/-- The labeled interleaving distance $d_{\mathrm{I}}^{\mathrm{L}}(L_1, L_2) =
\|M(L_1) - M(L_2)\|_\infty$ between two labeled merge trees with `n` labels. -/
noncomputable def labeledInterleavingDist (L₁ : LabeledMergeTree V₁ n)
    (L₂ : LabeledMergeTree V₂ n) : ℝ :=
  if h : n = 0 then 0
  else
    let _ : NeZero n := ⟨h⟩
    Finset.univ.sup' Finset.univ_nonempty
      fun p : Fin n × Fin n ↦ |L₁.copheneticMatrix p.1 p.2 - L₂.copheneticMatrix p.1 p.2|

/-- Definitional unfolding of `LabeledMergeTree.labeledInterleavingDist`. -/
lemma labeledInterleavingDist_def (L₁ : LabeledMergeTree V₁ n) (L₂ : LabeledMergeTree V₂ n) :
    L₁.labeledInterleavingDist L₂ =
      if h : n = 0 then 0
      else
        let _ : NeZero n := ⟨h⟩
        Finset.univ.sup' Finset.univ_nonempty
          fun p : Fin n × Fin n ↦
            |L₁.copheneticMatrix p.1 p.2 - L₂.copheneticMatrix p.1 p.2| := by rfl

/-- Nonemptiness of `Finset.univ : Finset (Fin n × Fin n)` for any labeled merge tree. -/
lemma nonempty_prod_fin (L : LabeledMergeTree V n) :
    (Finset.univ : Finset (Fin n × Fin n)).Nonempty :=
  ⟨(⟨0, L.pos_n⟩, ⟨0, L.pos_n⟩), Finset.mem_univ _⟩

/-- Characterization of `labeledInterleavingDist` as a `Finset.sup'` without branch splits. -/
lemma labeledInterleavingDist_eq_sup' (L₁ : LabeledMergeTree V₁ n)
    (L₂ : LabeledMergeTree V₂ n) :
    L₁.labeledInterleavingDist L₂ =
      (Finset.univ : Finset (Fin n × Fin n)).sup' L₁.nonempty_prod_fin
        fun p : Fin n × Fin n ↦ |L₁.copheneticMatrix p.1 p.2 - L₂.copheneticMatrix p.1 p.2| := by
  have hn : n ≠ 0 := L₁.pos_n.ne'
  simp only [labeledInterleavingDist_def, hn, ↓reduceDIte]

/-- Nonnegativity of `labeledInterleavingDist`. -/
theorem labeledInterleavingDist_nonneg (L₁ : LabeledMergeTree V₁ n)
    (L₂ : LabeledMergeTree V₂ n) : 0 ≤ L₁.labeledInterleavingDist L₂ := by
  rw [labeledInterleavingDist_eq_sup']
  exact (abs_nonneg _).trans (Finset.le_sup'
    (fun p : Fin n × Fin n ↦ |L₁.copheneticMatrix p.1 p.2 - L₂.copheneticMatrix p.1 p.2|)
    (Finset.mem_univ (⟨0, L₁.pos_n⟩, ⟨0, L₁.pos_n⟩)))

/-- Equivalence characterizing upper bounds on `labeledInterleavingDist`. -/
theorem labeledInterleavingDist_le_iff (L₁ : LabeledMergeTree V₁ n)
    (L₂ : LabeledMergeTree V₂ n) (r : ℝ) :
    L₁.labeledInterleavingDist L₂ ≤ r ↔
      ∀ i j : Fin n, |L₁.copheneticMatrix i j - L₂.copheneticMatrix i j| ≤ r := by
  rw [labeledInterleavingDist_eq_sup', Finset.sup'_le_iff]
  exact ⟨fun h i j ↦ h (i, j) (Finset.mem_univ _), fun h ⟨i, j⟩ _ ↦ h i j⟩

/-- Entrywise absolute difference between cophenetic matrices is bounded by
`labeledInterleavingDist`. -/
theorem abs_sub_le_labeledInterleavingDist (L₁ : LabeledMergeTree V₁ n)
    (L₂ : LabeledMergeTree V₂ n) (i j : Fin n) :
    |L₁.copheneticMatrix i j - L₂.copheneticMatrix i j| ≤ L₁.labeledInterleavingDist L₂ :=
  (L₁.labeledInterleavingDist_le_iff L₂ _).mp le_rfl i j

/-- Self-distance vanishes for `labeledInterleavingDist`. -/
@[simp, grind =] theorem labeledInterleavingDist_self (L : LabeledMergeTree V n) :
    L.labeledInterleavingDist L = 0 := by
  refine le_antisymm ((L.labeledInterleavingDist_le_iff L 0).mpr fun i j ↦ by simp)
    (L.labeledInterleavingDist_nonneg L)

/-- Symmetry of `labeledInterleavingDist`. -/
theorem labeledInterleavingDist_symm (L₁ : LabeledMergeTree V₁ n)
    (L₂ : LabeledMergeTree V₂ n) :
    L₁.labeledInterleavingDist L₂ = L₂.labeledInterleavingDist L₁ := by
  refine le_antisymm ((L₁.labeledInterleavingDist_le_iff L₂ _).mpr fun i j ↦ ?_)
    ((L₂.labeledInterleavingDist_le_iff L₁ _).mpr fun i j ↦ ?_)
  · rw [abs_sub_comm]; exact L₂.abs_sub_le_labeledInterleavingDist L₁ i j
  · rw [abs_sub_comm]; exact L₁.abs_sub_le_labeledInterleavingDist L₂ i j

/-- Triangle inequality for `labeledInterleavingDist`. -/
theorem labeledInterleavingDist_triangle (L₁ : LabeledMergeTree V₁ n)
    (L₂ : LabeledMergeTree V₂ n) (L₃ : LabeledMergeTree V₃ n) :
    L₁.labeledInterleavingDist L₃ ≤
      L₁.labeledInterleavingDist L₂ + L₂.labeledInterleavingDist L₃ :=
  (L₁.labeledInterleavingDist_le_iff L₃ _).mpr fun i j ↦
    (abs_sub_le _ (L₂.copheneticMatrix i j) _).trans
      (add_le_add (L₁.abs_sub_le_labeledInterleavingDist L₂ i j)
        (L₂.abs_sub_le_labeledInterleavingDist L₃ i j))

end LabeledMergeTree
end LabeledDefs

/-! ### 3. Realization of Cophenetic Matrices as Labeled Merge Trees -/

section CopheneticRealization

/-- Closed ball cluster `{k : Fin n | M i k ≤ t}` around label `i` at height `t`. -/
noncomputable def ballCluster {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (t : ℝ) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun k ↦ M i k ≤ t

@[simp, grind =] lemma mem_ballCluster_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) (t : ℝ) (k : Fin n) : k ∈ ballCluster M i t ↔ M i k ≤ t := by
  classical simp [ballCluster]

/-- Finite collection of all realized ball clusters `{k | M i k ≤ M i j}` of `M`. -/
noncomputable def clusterFinset {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Finset (Finset (Fin n)) :=
  Finset.univ.image fun p : Fin n × Fin n ↦ ballCluster M p.1 (M p.1 p.2)

@[simp, grind =] lemma mem_clusterFinset_iff {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (C : Finset (Fin n)) :
    C ∈ clusterFinset M ↔ ∃ i j : Fin n, C = ballCluster M i (M i j) := by
  simp only [clusterFinset, Finset.mem_image, Finset.mem_univ, true_and, Prod.exists]
  exact ⟨fun ⟨i, j, h⟩ ↦ ⟨i, j, h.symm⟩, fun ⟨i, j, h⟩ ↦ ⟨i, j, h.symm⟩⟩

/-- Vertex set of the canonical merge tree associated to an `n × n` matrix `M`, consisting of all
ball clusters `{k | M i k ≤ M i j}`. -/
@[ext]
structure ClusterVertex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) where
  /-- Underlying cluster of label indices in `Fin n`. -/
  carrier : Finset (Fin n)
  /-- Membership witness in the finite collection of ball clusters of `M`. -/
  mem_clusterFinset : carrier ∈ clusterFinset M

/-- Decidable equality on `ClusterVertex M` via carrier finset equality. -/
local instance instDecidableEqClusterVertex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    DecidableEq (ClusterVertex M) := fun u v ↦
  if h : u.carrier = v.carrier then isTrue (ClusterVertex.ext h)
  else isFalse fun huv ↦ h (congrArg ClusterVertex.carrier huv)

/-- Finite-type instance on `ClusterVertex M` induced by `clusterFinset M`. -/
noncomputable instance instFintypeClusterVertex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    Fintype (ClusterVertex M) :=
  Fintype.ofEquiv ↥(clusterFinset M)
    { toFun := fun u ↦ ⟨u.val, u.property⟩
      invFun := fun u ↦ ⟨u.carrier, u.mem_clusterFinset⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

private noncomputable def clusterHeight {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (C : Finset (Fin n)) (hC : C.Nonempty) : ℝ :=
  (C ×ˢ C).sup' (hC.product hC) fun p ↦ M p.1 p.2

private lemma ballCluster_nonempty {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsCopheneticMatrix) (i j : Fin n) : (ballCluster M i (M i j)).Nonempty :=
  ⟨i, (mem_ballCluster_iff M i (M i j) i).mpr (hM.diag_le i j)⟩

private lemma clusterVertex_nonempty {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsCopheneticMatrix) (u : ClusterVertex M) : u.carrier.Nonempty := by
  obtain ⟨i, j, h⟩ := (mem_clusterFinset_iff M u.carrier).mp u.mem_clusterFinset
  exact h ▸ ballCluster_nonempty hM i j

private lemma ballCluster_eq_of_mem {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsCopheneticMatrix) {i a : Fin n} {t : ℝ} (ha : a ∈ ballCluster M i t) :
    ballCluster M a t = ballCluster M i t := by
  rw [mem_ballCluster_iff] at ha
  ext k
  rw [mem_ballCluster_iff, mem_ballCluster_iff]
  refine ⟨fun hak ↦ (hM.ultra i k a).trans (max_le ha hak), fun hik ↦ ?_⟩
  exact (hM.ultra a k i).trans (max_le (by rw [hM.apply_comm]; exact ha) hik)

private lemma clusterHeight_ballCluster {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsCopheneticMatrix) (i j : Fin n) :
    clusterHeight M (ballCluster M i (M i j)) (ballCluster_nonempty hM i j) = M i j := by
  apply le_antisymm
  · rw [clusterHeight, Finset.sup'_le_iff]
    rintro ⟨a, b⟩ hab
    rw [Finset.mem_product, mem_ballCluster_iff, mem_ballCluster_iff] at hab
    exact (hM.ultra a b i).trans (max_le (by rw [hM.apply_comm]; exact hab.1) hab.2)
  · refine Finset.le_sup' (fun p : Fin n × Fin n ↦ M p.1 p.2) (b := (i, j)) ?_
    exact Finset.mem_product.mpr ⟨(mem_ballCluster_iff M i (M i j) i).mpr (hM.diag_le i j),
      (mem_ballCluster_iff M i (M i j) j).mpr le_rfl⟩

private lemma cluster_eq_ballCluster_height {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsCopheneticMatrix) (u : ClusterVertex M) {a : Fin n} (ha : a ∈ u.carrier) :
    u.carrier = ballCluster M a (clusterHeight M u.carrier (clusterVertex_nonempty hM u)) := by
  obtain ⟨i, j, hij⟩ := (mem_clusterFinset_iff M u.carrier).mp u.mem_clusterFinset
  have ha' : a ∈ ballCluster M i (M i j) := hij ▸ ha
  have hht : clusterHeight M u.carrier (clusterVertex_nonempty hM u) = M i j := by
    convert clusterHeight_ballCluster hM i j using 1; simp [hij]
  rw [hht, hij, ballCluster_eq_of_mem hM ha']

private noncomputable def vertexHeight {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsCopheneticMatrix) (u : ClusterVertex M) : ℝ :=
  clusterHeight M u.carrier (clusterVertex_nonempty hM u)

private lemma vertexHeight_lt_of_ssubset {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsCopheneticMatrix) {u v : ClusterVertex M} (huv : u.carrier ⊂ v.carrier) :
    vertexHeight hM u < vertexHeight hM v := by
  have hle : vertexHeight hM u ≤ vertexHeight hM v := by
    dsimp only [vertexHeight, clusterHeight]
    exact Finset.sup'_le _ _ fun ⟨a, b⟩ hab ↦
      Finset.le_sup' (fun p : Fin n × Fin n ↦ M p.1 p.2) (b := (a, b))
        (Finset.mem_product.mpr ⟨huv.1 (Finset.mem_product.mp hab).1,
          huv.1 (Finset.mem_product.mp hab).2⟩)
  refine lt_of_le_of_ne hle fun heq ↦ huv.ne ?_
  obtain ⟨a, ha⟩ := clusterVertex_nonempty hM u
  have hu := cluster_eq_ballCluster_height hM u ha
  have hv := cluster_eq_ballCluster_height hM v (huv.1 ha)
  change u.carrier = ballCluster M a (vertexHeight hM u) at hu
  change v.carrier = ballCluster M a (vertexHeight hM v) at hv
  rw [hu, hv, heq]

private lemma cluster_laminar {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : M.IsCopheneticMatrix) {u v : ClusterVertex M} {a : Fin n}
    (hau : a ∈ u.carrier) (hav : a ∈ v.carrier) :
    u.carrier ⊆ v.carrier ∨ v.carrier ⊆ u.carrier := by
  have hu := cluster_eq_ballCluster_height hM u hau
  have hv := cluster_eq_ballCluster_height hM v hav
  change u.carrier = ballCluster M a (vertexHeight hM u) at hu
  change v.carrier = ballCluster M a (vertexHeight hM v) at hv
  rcases le_total (vertexHeight hM u) (vertexHeight hM v) with h | h
  · left; rw [hu, hv]; intro k hk; rw [mem_ballCluster_iff] at hk ⊢; exact hk.trans h
  · right; rw [hu, hv]; intro k hk; rw [mem_ballCluster_iff] at hk ⊢; exact hk.trans h

private noncomputable def clusterRoot {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) :
    ClusterVertex M :=
  ⟨Finset.univ, (mem_clusterFinset_iff M Finset.univ).mpr <| by
    let i₀ : Fin n := ⟨0, hn⟩
    obtain ⟨j₀, -, hj₀⟩ := Finset.univ.exists_max_image (fun j ↦ M i₀ j) ⟨i₀, Finset.mem_univ i₀⟩
    refine ⟨i₀, j₀, ?_⟩
    ext k
    simp only [Finset.mem_univ, mem_ballCluster_iff, true_iff]
    exact hj₀ k (Finset.mem_univ k)⟩

private noncomputable def clusterParent {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (u : ClusterVertex M) : ClusterVertex M := by
  classical
  exact if hu : u = clusterRoot M hn then clusterRoot M hn
  else
    let S : Finset (ClusterVertex M) := Finset.univ.filter fun v ↦ u.carrier ⊂ v.carrier
    have hSne : S.Nonempty := ⟨clusterRoot M hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ hu (ClusterVertex.ext h)⟩⟩⟩
    (S.exists_min_image (fun v ↦ v.carrier.card) hSne).choose

private lemma clusterParent_ssubset {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {hn : 0 < n}
    {u : ClusterVertex M} (hu : u ≠ clusterRoot M hn) :
    u.carrier ⊂ (clusterParent M hn u).carrier := by
  classical
  simp only [clusterParent, hu, ↓reduceDIte]
  let S : Finset (ClusterVertex M) := Finset.univ.filter fun v ↦ u.carrier ⊂ v.carrier
  have hSne : S.Nonempty := ⟨clusterRoot M hn, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun h ↦ hu (ClusterVertex.ext h)⟩⟩⟩
  exact (Finset.mem_filter.mp (S.exists_min_image (fun v ↦ v.carrier.card) hSne).choose_spec.1).2

private lemma clusterParent_subset_of_ssubset {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {hn : 0 < n}
    {hM : M.IsCopheneticMatrix} {u v : ClusterVertex M} (huv : u.carrier ⊂ v.carrier) :
    (clusterParent M hn u).carrier ⊆ v.carrier := by
  classical
  have hu : u ≠ clusterRoot M hn := fun h ↦
    not_lt_of_ge (Finset.card_le_univ v.carrier)
      (by simpa [h, clusterRoot] using Finset.card_lt_card huv)
  let S : Finset (ClusterVertex M) := Finset.univ.filter fun w ↦ u.carrier ⊂ w.carrier
  have hSne : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
  have hmin : (clusterParent M hn u).carrier.card ≤ v.carrier.card := by
    simp only [clusterParent, hu, ↓reduceDIte]
    exact (S.exists_min_image (fun w ↦ w.carrier.card) hSne).choose_spec.2 v
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  obtain ⟨a, ha⟩ := clusterVertex_nonempty hM u
  have hp := clusterParent_ssubset (M := M) (hn := hn) hu
  rcases cluster_laminar hM (hp.1 ha) (huv.1 ha) with hsub | hsub
  · exact hsub
  · exact (Finset.eq_of_subset_of_card_le hsub hmin).symm.le

private noncomputable def clusterGraph {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) :
    SimpleGraph (ClusterVertex M) where
  Adj u v := (u ≠ clusterRoot M hn ∧ v = clusterParent M hn u) ∨
    (v ≠ clusterRoot M hn ∧ u = clusterParent M hn v)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩
    · exact (clusterParent_ssubset (M := M) (hn := hn) hu).ne (congrArg ClusterVertex.carrier heq)
    · exact (clusterParent_ssubset (M := M) (hn := hn) hu).ne
        (congrArg ClusterVertex.carrier heq)⟩

private noncomputable def clusterToParentPath {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {hn : 0 < n}
    (hM : M.IsCopheneticMatrix) (u v : ClusterVertex M) (huv : u.carrier ⊆ v.carrier) :
    {p : (clusterGraph M hn).Walk u v //
      p.IsPath ∧ ∀ x ∈ p.support, u.carrier ⊆ x.carrier ∧ x.carrier ⊆ v.carrier} := by
  classical
  have aux : ∀ (d : ℕ) (u v : ClusterVertex M), v.carrier.card - u.carrier.card = d →
      u.carrier ⊆ v.carrier →
      {p : (clusterGraph M hn).Walk u v //
        p.IsPath ∧ ∀ x ∈ p.support, u.carrier ⊆ x.carrier ∧ x.carrier ⊆ v.carrier} := by
    intro d
    refine Nat.strongRecOn d fun d ih u v hd huv ↦ ?_
    by_cases heq : u = v
    · subst heq
      exact ⟨SimpleGraph.Walk.nil, SimpleGraph.Walk.IsPath.nil, fun x hx ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx
        subst hx; exact ⟨Subset.rfl, Subset.rfl⟩⟩
    · have hss : u.carrier ⊂ v.carrier :=
        ssubset_iff_subset_ne.mpr ⟨huv, fun h ↦ heq (ClusterVertex.ext h)⟩
      have hu_root : u ≠ clusterRoot M hn := fun h ↦
        not_lt_of_ge (Finset.card_le_univ v.carrier)
          (by simpa [h, clusterRoot] using Finset.card_lt_card hss)
      let p := clusterParent M hn u
      have hup : u.carrier ⊂ p.carrier := clusterParent_ssubset hu_root
      have hpv : p.carrier ⊆ v.carrier := clusterParent_subset_of_ssubset (hM := hM) hss
      have hlt_card : v.carrier.card - p.carrier.card < d := by
        have := Finset.card_lt_card hup
        have := Finset.card_le_card hpv
        omega
      obtain ⟨q, hq_path, hq_supp⟩ := ih _ hlt_card p v rfl hpv
      have hadj : (clusterGraph M hn).Adj u p := Or.inl ⟨hu_root, rfl⟩
      have hu_not : u ∉ q.support := fun hmem ↦
        hup.ne (Finset.Subset.antisymm hup.1 (hq_supp u hmem).1)
      refine ⟨SimpleGraph.Walk.cons hadj q, hq_path.cons hu_not, fun x hx ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨Subset.rfl, huv⟩
      · exact ⟨hup.1.trans (hq_supp x hx).1, (hq_supp x hx).2⟩
  exact aux (v.carrier.card - u.carrier.card) u v rfl huv

private lemma clusterGraph_isTree {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (hM : M.IsCopheneticMatrix) : (clusterGraph M hn).IsTree := by
  classical
  have hconn : (clusterGraph M hn).Connected :=
    { preconnected := fun u v ↦ by
        obtain ⟨pu, _⟩ := clusterToParentPath hM u (clusterRoot M hn) (Finset.subset_univ _)
        obtain ⟨pv, _⟩ := clusterToParentPath hM v (clusterRoot M hn) (Finset.subset_univ _)
        exact ⟨pu.append pv.reverse⟩
      nonempty := ⟨clusterRoot M hn⟩ }
  refine SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hconn, ?_⟩
  let f : {w : ClusterVertex M // w ≠ clusterRoot M hn} → (clusterGraph M hn).edgeSet :=
    fun w ↦ ⟨s(w.val, clusterParent M hn w.val), Or.inl ⟨w.property, rfl⟩⟩
  have hf_bij : Function.Bijective f := by
    refine ⟨fun w₁ w₂ h ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
    · rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Subtype.ext h1
      · exfalso
        have hlt1 := Finset.card_lt_card (clusterParent_ssubset (M := M) (hn := hn) w₁.property)
        have hlt2 := Finset.card_lt_card (clusterParent_ssubset (M := M) (hn := hn) w₂.property)
        have heq1 : w₁.val.carrier.card = (clusterParent M hn w₂.val).carrier.card := by rw [h1]
        have heq2 : (clusterParent M hn w₁.val).carrier.card = w₂.val.carrier.card := by rw [h2]
        omega
    · induction e using Sym2.ind with | _ u v =>
      cases he with
      | inl h => exact ⟨⟨u, h.1⟩, Subtype.ext (by dsimp only [f]; rw [← h.2])⟩
      | inr h => exact ⟨⟨v, h.1⟩, Subtype.ext (by dsimp only [f]; rw [← h.2, Sym2.eq_swap])⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf_bij)]
  have hsum := Fintype.card_congr
    (Equiv.sumCompl (fun w : ClusterVertex M ↦ w = clusterRoot M hn))
  rw [Fintype.card_sum, Fintype.card_unique] at hsum
  have hc1 : Fintype.card {w : ClusterVertex M // w ≠ clusterRoot M hn} =
      Fintype.card {w : ClusterVertex M // ¬w = clusterRoot M hn} := rfl
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, hc1]; omega

private lemma clusterGraph_dist_eq_path_length {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {hn : 0 < n}
    (hM : M.IsCopheneticMatrix) {u v : ClusterVertex M}
    (p : (clusterGraph M hn).Walk u v) (hp : p.IsPath) :
    (clusterGraph M hn).dist u v = p.length := by
  have htree := clusterGraph_isTree M hn hM
  obtain ⟨q, hq_path, hq_len⟩ := htree.connected.exists_path_of_dist u v
  rw [← hq_len]
  exact congrArg SimpleGraph.Walk.length ((htree.existsUnique_path u v).unique hq_path hp)

private lemma clusterGraph_dist_parent_lt {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {hn : 0 < n}
    (hM : M.IsCopheneticMatrix) {u : ClusterVertex M} (hu : u ≠ clusterRoot M hn) :
    (clusterGraph M hn).dist (clusterParent M hn u) (clusterRoot M hn) <
      (clusterGraph M hn).dist u (clusterRoot M hn) := by
  obtain ⟨q, hq_path, hq_supp⟩ := clusterToParentPath (hn := hn) hM (clusterParent M hn u)
    (clusterRoot M hn) (Finset.subset_univ _)
  have hadj : (clusterGraph M hn).Adj u (clusterParent M hn u) := Or.inl ⟨hu, rfl⟩
  have hup := clusterParent_ssubset (M := M) (hn := hn) hu
  have hu_not : u ∉ q.support := fun hmem ↦
    hup.ne (Finset.Subset.antisymm hup.1 (hq_supp u hmem).1)
  have hcons := clusterGraph_dist_eq_path_length hM (SimpleGraph.Walk.cons hadj q)
    (hq_path.cons hu_not)
  have hq_dist := clusterGraph_dist_eq_path_length hM q hq_path
  simp only [SimpleGraph.Walk.length_cons] at hcons; omega

/-- Canonical cellular merge tree realizing a cophenetic matrix `M : Matrix (Fin n) (Fin n) ℝ`
(`0 < n`) via its cluster hierarchy. -/
noncomputable def treeOfCopheneticMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (hM : M.IsCopheneticMatrix) : MergeTree (ClusterVertex M) :=
  MergeTree.ofRootedHeights (clusterGraph M hn) (clusterGraph_isTree M hn hM)
    (clusterRoot M hn) (vertexHeight hM) (by
      intro u v hadj hdist
      rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      · exact vertexHeight_lt_of_ssubset hM (clusterParent_ssubset hu)
      · exact absurd (clusterGraph_dist_parent_lt hM hv) (not_lt_of_gt hdist))

private noncomputable def leafClusterVertex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin n) : ClusterVertex M :=
  ⟨ballCluster M i (M i i), (mem_clusterFinset_iff M _).mpr ⟨i, i, rfl⟩⟩

private noncomputable def joinClusterVertex {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    (i j : Fin n) : ClusterVertex M :=
  ⟨ballCluster M i (M i j), (mem_clusterFinset_iff M _).mpr ⟨i, j, rfl⟩⟩

private lemma append_isPath_of_middle {V : Type*} {G : SimpleGraph V} {u v w : V}
    {p₁ : G.Walk u v} {p₂ : G.Walk v w} (hp₁ : p₁.IsPath) (hp₂ : p₂.IsPath)
    (hmeet : ∀ x ∈ p₁.support, x ∈ p₂.support.tail → x = v) : (p₁.append p₂).IsPath := by
  refine SimpleGraph.Walk.IsPath.mk' ?_
  rw [SimpleGraph.Walk.support_append, List.nodup_append']
  refine ⟨hp₁.support_nodup, hp₂.support_nodup.tail, fun x hx₁ hx₂ ↦ ?_⟩
  obtain rfl := hmeet x hx₁ hx₂
  have hnodup := hp₂.support_nodup
  cases p₂ with
  | nil => simp at hx₂
  | cons _ _ =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnodup
    rw [SimpleGraph.Walk.support_cons, List.tail_cons] at hx₂
    exact hnodup.1 hx₂

private lemma toTree_le_of_subset {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {hn : 0 < n}
    {hM : M.IsCopheneticMatrix} {u v : ClusterVertex M} (huv : u.carrier ⊆ v.carrier) :
    (MergeTreeSpace.toTree (.vertex u) : treeOfCopheneticMatrix M hn hM) ≤
      MergeTreeSpace.toTree (.vertex v) := by
  let T := treeOfCopheneticMatrix M hn hM
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  rw [T.toTree_le_toTree_iff, Metric.mem_metricSegment_iff]
  change dist (MetricGraph.Point.vertex u : T.graph.toUnitMetricGraph.Point) (.vertex v) +
      dist (MetricGraph.Point.vertex v : T.graph.toUnitMetricGraph.Point)
        (.vertex (clusterRoot M hn)) =
    dist (MetricGraph.Point.vertex u : T.graph.toUnitMetricGraph.Point)
      (.vertex (clusterRoot M hn))
  simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex]
  change ((clusterGraph M hn).dist u v : ℝ) +
      ((clusterGraph M hn).dist v (clusterRoot M hn) : ℝ) =
    ((clusterGraph M hn).dist u (clusterRoot M hn) : ℝ)
  obtain ⟨p₁, hp₁_path, hp₁_supp⟩ := clusterToParentPath (hn := hn) hM u v huv
  obtain ⟨p₂, hp₂_path, hp₂_supp⟩ := clusterToParentPath (hn := hn) hM v (clusterRoot M hn)
    (Finset.subset_univ _)
  have happ := append_isPath_of_middle hp₁_path hp₂_path fun x hx₁ hx₂ ↦
    ClusterVertex.ext (Finset.Subset.antisymm (hp₁_supp x hx₁).2
      (hp₂_supp x (List.mem_of_mem_tail hx₂)).1)
  have h1 := clusterGraph_dist_eq_path_length hM p₁ hp₁_path
  have h2 := clusterGraph_dist_eq_path_length hM p₂ hp₂_path
  have h3 := clusterGraph_dist_eq_path_length hM (p₁.append p₂) happ
  simp only [SimpleGraph.Walk.length_append] at h3
  exact_mod_cast (by omega :
    (clusterGraph M hn).dist u v + (clusterGraph M hn).dist v (clusterRoot M hn) =
      (clusterGraph M hn).dist u (clusterRoot M hn))

private lemma exists_clusterVertex_le {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ} {hn : 0 < n}
    {hM : M.IsCopheneticMatrix} (x : treeOfCopheneticMatrix M hn hM) :
    ∃ C : ClusterVertex M, MergeTreeSpace.toTree (.vertex C) ≤ x := by
  let T := treeOfCopheneticMatrix M hn hM
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  have hroot : ∀ C : ClusterVertex M, ((clusterGraph M hn).dist C (clusterRoot M hn) : ℝ) =
      dist (MetricGraph.Point.vertex C : T.graph.toUnitMetricGraph.Point) T.root := fun C ↦ by
    change (T.graph.dist C (clusterRoot M hn) : ℝ) =
      dist (MetricGraph.Point.vertex C : T.graph.toUnitMetricGraph.Point)
        (.vertex (clusterRoot M hn))
    exact (SimpleGraph.dist_toUnitMetricGraph_vertex_vertex C (clusterRoot M hn)).symm
  have htree : ∀ y : T.graph.toUnitMetricGraph.Point,
      ∃ C : ClusterVertex M, (MergeTreeSpace.toTree (.vertex C) : T) ≤ MergeTreeSpace.toTree y := by
    intro y
    cases y with
    | vertex C => exact ⟨C, le_rfl⟩
    | ray r _ => exact Empty.elim r
    | edge e s =>
      let G := T.graph.toUnitMetricGraph
      let u := G.src e; let v := G.tgt e
      have hs1 : s.val ∈ Set.Icc (0 : ℝ) 1 := ⟨s.property.1.le, s.property.2.le⟩
      have hadj : (clusterGraph M hn).Adj u v := T.graph.toUnitMetricGraph_adj e
      have hdu : dist (MetricGraph.Point.vertex u : G.Point) (.edge e s) ≤ s.val := by
        simpa [G.edgeMap_zero, G.edgeMap_coe_Ioo, abs_of_pos s.property.1] using
          G.dist_edgeMap_le e 0 s.val
      have hdv : dist (MetricGraph.Point.edge e s : G.Point) (.vertex v) ≤ 1 - s.val := by
        have h1e : G.edgeMap e 1 = .vertex v := by simpa [G, v] using G.edgeMap_edgeLen e
        have h := G.dist_edgeMap_le e s.val 1
        simp only [h1e, G.edgeMap_coe_Ioo] at h
        rwa [abs_of_nonneg (sub_nonneg.mpr hs1.2)] at h
      have hseg : ∀ {a b : ClusterVertex M} {d₁ d₂ : ℝ},
          dist (MetricGraph.Point.vertex a : G.Point) (.edge e s) ≤ d₁ →
          dist (MetricGraph.Point.edge e s : G.Point) (.vertex b) ≤ d₂ → d₁ + d₂ = 1 →
          (clusterGraph M hn).Adj a b →
          (clusterGraph M hn).dist b (clusterRoot M hn) <
            (clusterGraph M hn).dist a (clusterRoot M hn) →
          (MergeTreeSpace.toTree (.vertex a) : T) ≤ MergeTreeSpace.toTree (.edge e s) := by
        intro a b d₁ d₂ ha hb hdsum hab hlt
        have hcase := (clusterGraph_isTree M hn hM).dist_eq_dist_add_one_of_adj
          (clusterRoot M hn) hab
        rw [SimpleGraph.dist_comm (G := clusterGraph M hn) (u := clusterRoot M hn) (v := a),
          SimpleGraph.dist_comm (G := clusterGraph M hn) (u := clusterRoot M hn) (v := b)] at hcase
        have heqN : (clusterGraph M hn).dist a (clusterRoot M hn) =
            1 + (clusterGraph M hn).dist b (clusterRoot M hn) := by omega
        have h_eq : dist (MetricGraph.Point.vertex a : G.Point) T.root =
            1 + dist (MetricGraph.Point.vertex b : G.Point) T.root := by
          rw [← hroot a, ← hroot b]; exact_mod_cast heqN
        exact (T.toTree_le_toTree_iff _ _).mpr (Metric.mem_metricSegment_iff.mpr (by
          linarith [dist_triangle (MetricGraph.Point.vertex a : G.Point) (.edge e s) T.root,
            dist_triangle (MetricGraph.Point.edge e s : G.Point) (.vertex b) T.root]))
      have hadj' := hadj
      rcases hadj' with ⟨hu, huv⟩ | ⟨hv, hvu⟩
      · have hlt := clusterGraph_dist_parent_lt hM hu; rw [← huv] at hlt
        exact ⟨u, hseg hdu hdv (by ring) hadj hlt⟩
      · have hlt := clusterGraph_dist_parent_lt hM hv; rw [← hvu] at hlt
        rw [dist_comm] at hdv hdu
        exact ⟨v, hseg hdv hdu (by ring) hadj.symm hlt⟩
  rcases MergeTreeSpace.eq_toTree_or_toRay x with ⟨y, rfl⟩ | ⟨t, rfl⟩
  · exact htree y
  · exact ⟨clusterRoot M hn, T.toTree_le_toRay T.root t⟩

/-- Canonical labeled merge tree realizing a cophenetic matrix `M : Matrix (Fin n) (Fin n) ℝ`
(`0 < n`). -/
noncomputable def labeledOfCopheneticMatrix {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (hM : M.IsCopheneticMatrix) : LabeledMergeTree (ClusterVertex M) n where
  tree := treeOfCopheneticMatrix M hn hM
  label i := MergeTreeSpace.toTree (.vertex (leafClusterVertex M i))
  leaves_subset l hl := by
    have hl_mem := (treeOfCopheneticMatrix M hn hM).mem_leaves_iff.mp hl
    obtain ⟨C, hCl⟩ := exists_clusterVertex_le l
    obtain ⟨i, hiC⟩ := clusterVertex_nonempty hM C
    have hsub : (leafClusterVertex M i).carrier ⊆ C.carrier := by
      rw [cluster_eq_ballCluster_height hM C hiC]
      intro k hk
      rw [leafClusterVertex, mem_ballCluster_iff] at hk
      rw [mem_ballCluster_iff, clusterHeight]
      refine hk.trans (Finset.le_sup' (fun p : Fin n × Fin n ↦ M p.1 p.2) (b := (i, i))
        (Finset.mem_product.mpr ⟨hiC, hiC⟩))
    exact ⟨i, hl_mem _ ((toTree_le_of_subset hsub).trans hCl)⟩

/-- Underlying tree of `labeledOfCopheneticMatrix M hn hM`. -/
lemma labeledOfCopheneticMatrix_tree {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n)
    (hM : M.IsCopheneticMatrix) :
    (labeledOfCopheneticMatrix M hn hM).tree = treeOfCopheneticMatrix M hn hM := by rfl

/-- Exact realization theorem: the cophenetic matrix of `labeledOfCopheneticMatrix M hn hM`
recovers `M`. -/
@[simp, grind =] theorem copheneticMatrix_labeledOfCopheneticMatrix {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (hn : 0 < n) (hM : M.IsCopheneticMatrix) :
    (labeledOfCopheneticMatrix M hn hM).copheneticMatrix = M := by
  ext i j
  let T := treeOfCopheneticMatrix M hn hM
  let _ : Fact T.graph.Connected := ⟨T.isTree.connected⟩
  let _ : Metric.IsRealTree T.graph.toUnitMetricGraph.Point :=
    isRealTree_toUnitMetricGraph T.isTree
  let ui := leafClusterVertex M i; let uj := leafClusterVertex M j; let w := joinClusterVertex M i j
  have hiw : ui.carrier ⊆ w.carrier := fun k hk ↦ by
    dsimp only [ui, w, leafClusterVertex, joinClusterVertex] at hk ⊢
    rw [mem_ballCluster_iff] at hk ⊢; exact hk.trans (hM.diag_le i j)
  have hjw : uj.carrier ⊆ w.carrier := fun k hk ↦ by
    dsimp only [uj, w, leafClusterVertex, joinClusterVertex] at hk ⊢
    rw [mem_ballCluster_iff] at hk ⊢
    exact (hM.ultra i k j).trans (max_le le_rfl (hk.trans (by
      rw [hM.apply_comm i j]; exact hM.diag_le j i)))
  have hm1 : MetricGraph.Point.vertex w ∈
      Metric.metricSegment T.graph.toUnitMetricGraph.Point
        (.vertex ui) (.vertex (clusterRoot M hn)) :=
    (T.toTree_le_toTree_iff _ _).mp (toTree_le_of_subset hiw)
  have hm2 : MetricGraph.Point.vertex w ∈
      Metric.metricSegment T.graph.toUnitMetricGraph.Point
        (.vertex uj) (.vertex (clusterRoot M hn)) :=
    (T.toTree_le_toTree_iff _ _).mp (toTree_le_of_subset hjw)
  have hm3 : MetricGraph.Point.vertex w ∈
      Metric.metricSegment T.graph.toUnitMetricGraph.Point (.vertex ui) (.vertex uj) := by
    rw [Metric.mem_metricSegment_iff]
    simp only [SimpleGraph.dist_toUnitMetricGraph_vertex_vertex]
    obtain ⟨p₁, hp₁_path, hp₁_supp⟩ := clusterToParentPath (hn := hn) hM ui w hiw
    obtain ⟨p₂_rev, hp₂_path, hp₂_supp⟩ := clusterToParentPath (hn := hn) hM uj w hjw
    let p₂ := p₂_rev.reverse
    have hp₂_isPath : p₂.IsPath := hp₂_path.reverse
    have happ := append_isPath_of_middle hp₁_path hp₂_isPath fun x hx₁ hx₂ ↦ by
      have hx₂' : x ∈ p₂_rev.support := by
        simpa [p₂, SimpleGraph.Walk.support_reverse] using List.mem_of_mem_tail hx₂
      have hix : i ∈ x.carrier := (hp₁_supp x hx₁).1
        ((mem_ballCluster_iff M i (M i i) i).mpr (hM.diag_le i i))
      have hjx : j ∈ x.carrier := (hp₂_supp x hx₂').1
        ((mem_ballCluster_iff M j (M j j) j).mpr (hM.diag_le j j))
      have hwx : w.carrier ⊆ x.carrier := by
        rw [cluster_eq_ballCluster_height hM x hix]; intro k hk
        dsimp only [w, joinClusterVertex] at hk
        rw [mem_ballCluster_iff] at hk ⊢; rw [clusterHeight]
        exact hk.trans (Finset.le_sup' (fun p : Fin n × Fin n ↦ M p.1 p.2) (b := (i, j))
          (Finset.mem_product.mpr ⟨hix, hjx⟩))
      exact ClusterVertex.ext (Finset.Subset.antisymm (hp₁_supp x hx₁).2 hwx)
    have h1 := clusterGraph_dist_eq_path_length hM p₁ hp₁_path
    have h2 := clusterGraph_dist_eq_path_length hM p₂ hp₂_isPath
    have h3 := clusterGraph_dist_eq_path_length hM (p₁.append p₂) happ
    simp only [SimpleGraph.Walk.length_append] at h3
    change ((clusterGraph M hn).dist ui w : ℝ) + ((clusterGraph M hn).dist w uj : ℝ) =
      ((clusterGraph M hn).dist ui uj : ℝ)
    exact_mod_cast (by omega :
      (clusterGraph M hn).dist ui w + (clusterGraph M hn).dist w uj =
        (clusterGraph M hn).dist ui uj)
  have htrip : tripodCenter (MetricGraph.Point.vertex ui) (.vertex uj) T.root = .vertex w :=
    (eq_tripodCenter_of_mem hm3 hm1 hm2).symm
  change T (T.lca (MergeTreeSpace.toTree (.vertex ui))
    (MergeTreeSpace.toTree (.vertex uj))) = M i j
  rw [T.lca_toTree_toTree, htrip]
  dsimp only [T, w, joinClusterVertex, treeOfCopheneticMatrix]
  rw [MergeTree.ofRootedHeights_toTree_vertex]
  · exact clusterHeight_ballCluster hM i j
  · intro u v hadj hdist; rcases hadj with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
    exacts [vertexHeight_lt_of_ssubset hM (clusterParent_ssubset hu),
      absurd (clusterGraph_dist_parent_lt hM hv) (not_lt_of_gt hdist)]

end CopheneticRealization

/-! ### 4. Labeled Bound $d_{\mathrm{I}} \le d_{\mathrm{I}}^{\mathrm{L}}$ and Lipschitz Paths -/

section InterleavingBoundsAndPaths

namespace LabeledMergeTree

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂] {n : ℕ}

private lemma labeledShiftMap_hex (L₁ : LabeledMergeTree V₁ n) (x : L₁.tree) :
    ∃ i : Fin n, L₁.label i ≤ x := by
  obtain ⟨l, hl, hlx⟩ := L₁.tree.exists_leaf_le x
  obtain ⟨i, hi⟩ := L₁.leaves_subset l hl
  exact ⟨i, hi ▸ hlx⟩

private lemma labeledShiftMap_nonneg (L₁ : LabeledMergeTree V₁ n) (L₂ : LabeledMergeTree V₂ n)
    {x : L₁.tree} {i : Fin n} (hix : L₁.label i ≤ x) :
    0 ≤ L₁.tree x + L₁.labeledInterleavingDist L₂ - L₂.tree (L₂.label i) := by
  have h1 := L₁.tree.monotone_toFun hix
  have hdiag : |L₁.tree (L₁.label i) - L₂.tree (L₂.label i)| ≤
      L₁.labeledInterleavingDist L₂ := by
    simpa using L₁.abs_sub_le_labeledInterleavingDist L₂ i i
  have h2 := (abs_sub_le_iff.mp hdiag).2
  linarith

private noncomputable def labeledShiftMapFun (L₁ : LabeledMergeTree V₁ n)
    (L₂ : LabeledMergeTree V₂ n) (x : L₁.tree) : L₂.tree := by
  classical
  let i := (labeledShiftMap_hex L₁ x).choose
  exact L₂.tree.iShift (L₁.tree x + L₁.labeledInterleavingDist L₂ - L₂.tree (L₂.label i))
    (labeledShiftMap_nonneg L₁ L₂ (labeledShiftMap_hex L₁ x).choose_spec) (L₂.label i)

private lemma labeledShiftMapFun_eq (L₁ : LabeledMergeTree V₁ n) (L₂ : LabeledMergeTree V₂ n)
    {x : L₁.tree} {i : Fin n} (hix : L₁.label i ≤ x) :
    labeledShiftMapFun L₁ L₂ x =
      L₂.tree.iShift (L₁.tree x + L₁.labeledInterleavingDist L₂ - L₂.tree (L₂.label i))
        (labeledShiftMap_nonneg L₁ L₂ hix) (L₂.label i) := by
  classical
  let T₁ := L₁.tree
  let T₂ := L₂.tree
  let δ := L₁.labeledInterleavingDist L₂
  let j := (labeledShiftMap_hex L₁ x).choose
  have hjx : L₁.label j ≤ x := (labeledShiftMap_hex L₁ x).choose_spec
  have hlca₁ : T₁ (T₁.lca (L₁.label j) (L₁.label i)) ≤ T₁ x :=
    T₁.monotone_toFun (T₁.lca_le hjx hix)
  have hlca₂ : T₂ (T₂.lca (L₂.label j) (L₂.label i)) ≤ T₁ x + δ := by
    have h := (abs_sub_le_iff.mp (L₁.abs_sub_le_labeledInterleavingDist L₂ j i)).2
    simp only [LabeledMergeTree.copheneticMatrix_apply] at h
    linarith
  let y := labeledShiftMapFun L₁ L₂ x
  have hjy : L₂.label j ≤ y := by dsimp only [y, labeledShiftMapFun]; exact T₂.le_iShift _ _ _
  have hTy : T₂ y = T₁ x + δ := by
    dsimp only [y, labeledShiftMapFun]; rw [T₂.toFun_iShift]; ring
  have hwy : T₂.lca (L₂.label j) (L₂.label i) ≤ y :=
    (T₂.totalOrder_above (T₂.le_lca_left (L₂.label j) (L₂.label i)) hjy).elim id fun hyw ↦
      (eq_of_le_of_not_lt hyw fun hlt ↦
        (T₂.strictMono_of_le hlt).not_ge (hlca₂.trans_eq hTy.symm)).ge
  exact (T₂.iShift_eq_of_le (labeledShiftMap_nonneg L₁ L₂ hix) ((T₂.le_lca_right _ _).trans hwy)
    (by rw [hTy]; ring)).symm

private noncomputable def labeledShiftMap (L₁ : LabeledMergeTree V₁ n)
    (L₂ : LabeledMergeTree V₂ n) : C(L₁.tree, L₂.tree) where
  toFun := labeledShiftMapFun L₁ L₂
  continuous_toFun := by
    let T₁ := L₁.tree
    let T₂ := L₂.tree
    let δ := L₁.labeledInterleavingDist L₂
    let F : Fin n → Set T₁ := fun i ↦ {x : T₁ | L₁.label i ≤ x}
    refine (locallyFinite_of_finite F).continuous
      (Set.eq_univ_iff_forall.mpr fun x ↦
        let ⟨i, hix⟩ := labeledShiftMap_hex L₁ x; Set.mem_iUnion.mpr ⟨i, hix⟩)
      (fun i ↦ T₁.isClosed_le.preimage (continuous_const.prodMk continuous_id))
      (fun i ↦ ?_)
    let g : T₁ → T₂ := fun y ↦
      T₂.iShift (max (T₁ y + δ - T₂ (L₂.label i)) 0) (le_max_right _ _) (L₂.label i)
    have hg_cont : Continuous g := T₂.continuous_iShift.comp
      ((((T₁.continuous.add continuous_const).sub continuous_const).max
        continuous_const).subtype_mk (fun _ ↦ le_max_right _ _) |>.prodMk continuous_const)
    refine hg_cont.continuousOn.congr fun y hy ↦ ?_
    rw [labeledShiftMapFun_eq L₁ L₂ hy]
    refine T₂.iShift_eq_of_le (labeledShiftMap_nonneg L₁ L₂ hy) (T₂.le_iShift _ _ _) ?_
    dsimp only [g, T₁, T₂, δ]
    rw [L₂.tree.toFun_iShift, max_eq_left (labeledShiftMap_nonneg L₁ L₂ hy)]

private lemma labeledShiftMap_toFun (L₁ : LabeledMergeTree V₁ n) (L₂ : LabeledMergeTree V₂ n)
    (x : L₁.tree) :
    L₂.tree (labeledShiftMap L₁ L₂ x) = L₁.tree x + L₁.labeledInterleavingDist L₂ := by
  dsimp only [labeledShiftMap, ContinuousMap.coe_mk, labeledShiftMapFun]
  rw [L₂.tree.toFun_iShift]
  ring

private lemma labeledShiftMap_le_of_label_le (L₁ : LabeledMergeTree V₁ n)
    (L₂ : LabeledMergeTree V₂ n) {x : L₁.tree} {i : Fin n} (hix : L₁.label i ≤ x) :
    L₂.label i ≤ labeledShiftMap L₁ L₂ x := by
  change L₂.label i ≤ labeledShiftMapFun L₁ L₂ x
  rw [labeledShiftMapFun_eq L₁ L₂ hix]
  exact L₂.tree.le_iShift _ _ _

private lemma labeledShiftMap_roundTrip (L₁ : LabeledMergeTree V₁ n) (L₂ : LabeledMergeTree V₂ n)
    (x : L₁.tree) :
    labeledShiftMap L₂ L₁ (labeledShiftMap L₁ L₂ x) =
      L₁.tree.iShift (2 * L₁.labeledInterleavingDist L₂)
        (mul_nonneg zero_le_two (L₁.labeledInterleavingDist_nonneg L₂)) x := by
  obtain ⟨i, hix⟩ := labeledShiftMap_hex L₁ x
  have h1 := labeledShiftMap_le_of_label_le L₁ L₂ hix
  have h2 := labeledShiftMap_le_of_label_le L₂ L₁ h1
  let y := labeledShiftMap L₂ L₁ (labeledShiftMap L₁ L₂ x)
  have hTy : L₁.tree y = L₁.tree x + 2 * L₁.labeledInterleavingDist L₂ := by
    dsimp only [y]
    rw [labeledShiftMap_toFun L₂ L₁, labeledShiftMap_toFun L₁ L₂,
      labeledInterleavingDist_symm L₂ L₁]
    ring
  have hxy : x ≤ y := (L₁.tree.totalOrder_above hix h2).elim id fun hyx ↦
    (eq_of_le_of_not_lt hyx fun hlt ↦ by
      have := L₁.tree.strictMono_of_le hlt
      linarith [L₁.labeledInterleavingDist_nonneg L₂]).ge
  exact (L₁.tree.iShift_eq_of_le
    (mul_nonneg zero_le_two (L₁.labeledInterleavingDist_nonneg L₂)) hxy hTy).symm

/-- **Theorem 4.1 (Gasparovic et al. 2025)**: the interleaving distance between the underlying
merge trees of two `n`-labeled merge trees is bounded above by their labeled interleaving
distance. -/
theorem interleavingDist_le_labeledInterleavingDist (L₁ : LabeledMergeTree V₁ n)
    (L₂ : LabeledMergeTree V₂ n) :
    L₁.tree.interleavingDist L₂.tree ≤ L₁.labeledInterleavingDist L₂ := by
  refine MergeTree.interleavingDist_le
    { nonneg := L₁.labeledInterleavingDist_nonneg L₂
      map_toFun_fwd := fun x ↦ labeledShiftMap_toFun L₁ L₂ x
      map_toFun_bwd := fun x' ↦ by
        rw [labeledShiftMap_toFun L₂ L₁ x', labeledInterleavingDist_symm]
      bwd_fwd := fun x ↦ labeledShiftMap_roundTrip L₁ L₂ x
      fwd_bwd := fun x' ↦ by
        refine (labeledShiftMap_roundTrip L₂ L₁ x').trans ?_
        refine L₂.tree.iShift_eq_of_le
          (mul_nonneg zero_le_two (labeledInterleavingDist_nonneg L₂ L₁))
          (L₂.tree.le_iShift _ _ _) ?_
        rw [L₂.tree.toFun_iShift, labeledInterleavingDist_symm] }

/-- **Corollary 3.2 (Gasparovic et al. 2025)**: convex linear combinations of cophenetic matrices
followed by minimax Floyd–Warshall projection produce a `(L₁.labeledInterleavingDist L₂)`-
Lipschitz path in `MT.subspace n` joining `L₁.tree.toMT` to `L₂.tree.toMT`. -/
theorem exists_lip_path_toMT_subspace_of_labeled (L₁ : LabeledMergeTree V₁ n)
    (L₂ : LabeledMergeTree V₂ n) :
    ∃ γ : Path L₁.tree.toMT L₂.tree.toMT,
      (∀ u v : unitInterval,
        dist (γ u) (γ v) ≤ |(u : ℝ) - v| * L₁.labeledInterleavingDist L₂) ∧
      (∀ t : unitInterval, γ t ∈ MT.subspace n) ∧
      Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace γ ≤
        ENNReal.ofReal (L₁.labeledInterleavingDist L₂) := by
  let δ := L₁.labeledInterleavingDist L₂
  have hδ : 0 ≤ δ := L₁.labeledInterleavingDist_nonneg L₂
  let A : unitInterval → Matrix (Fin n) (Fin n) ℝ := fun u ↦
    (1 - (u : ℝ)) • L₁.copheneticMatrix + (u : ℝ) • L₂.copheneticMatrix
  have hM₁ := L₁.copheneticMatrix_isCopheneticMatrix
  have hM₂ := L₂.copheneticMatrix_isCopheneticMatrix
  have hA_symm : ∀ u : unitInterval, Matrix.transpose (A u) = A u := fun u ↦ by
    ext i j
    simp only [A, Matrix.transpose_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [hM₁.apply_comm i j, hM₂.apply_comm i j]
  have hA_diag : ∀ (u : unitInterval) (i j : Fin n), A u i i ≤ A u i j := fun u i j ↦ by
    simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hM₁.diag_le i j) (sub_nonneg.mpr u.property.2))
      (mul_le_mul_of_nonneg_left (hM₂.diag_le i j) u.property.1)
  let M : unitInterval → Matrix (Fin n) (Fin n) ℝ := fun u ↦ (A u).subdominantUltrametric
  have hM : ∀ u : unitInterval, (M u).IsCopheneticMatrix := fun u ↦
    Matrix.isCopheneticMatrix_subdominantUltrametric (hA_symm u) (hA_diag u)
  let L : ∀ u : unitInterval, LabeledMergeTree (ClusterVertex (M u)) n := fun u ↦
    labeledOfCopheneticMatrix (M u) L₁.pos_n (hM u)
  let γFun : unitInterval → MT := fun u ↦ (L u).tree.toMT
  have hLip : ∀ u v : unitInterval, dist (γFun u) (γFun v) ≤ |(u : ℝ) - v| * δ := fun u v ↦ by
    rw [show dist (γFun u) (γFun v) = (L u).tree.interleavingDist (L v).tree from
      toMT_dist_eq _ _]
    refine ((L u).interleavingDist_le_labeledInterleavingDist (L v)).trans ?_
    rw [LabeledMergeTree.labeledInterleavingDist_le_iff]
    intro i j
    rw [copheneticMatrix_labeledOfCopheneticMatrix, copheneticMatrix_labeledOfCopheneticMatrix]
    refine Matrix.abs_sub_subdominantUltrametric_le (fun a b ↦ ?_) i j
    have hdiff : A u a b - A v a b =
        ((v : ℝ) - u) * (L₁.copheneticMatrix a b - L₂.copheneticMatrix a b) := by
      simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hdiff, abs_mul, abs_sub_comm (v : ℝ) u]
    exact mul_le_mul_of_nonneg_left (L₁.abs_sub_le_labeledInterleavingDist L₂ a b) (abs_nonneg _)
  have hcont : Continuous γFun :=
    (LipschitzWith.of_dist_le_mul (K := (⟨δ, hδ⟩ : NNReal)) fun u v ↦ by
      change dist (γFun u) (γFun v) ≤ δ * dist u v
      rw [Subtype.dist_eq, Real.dist_eq, mul_comm]; exact hLip u v).continuous
  have h0 : γFun 0 = L₁.tree.toMT := by
    apply dist_eq_zero.mp
    rw [show dist (γFun 0) L₁.tree.toMT = (L 0).tree.interleavingDist L₁.tree from toMT_dist_eq _ _]
    refine le_antisymm (((L 0).interleavingDist_le_labeledInterleavingDist L₁).trans ?_)
      (MergeTree.interleavingDist_nonneg _ _)
    rw [LabeledMergeTree.labeledInterleavingDist_le_iff]; intro i j
    rw [copheneticMatrix_labeledOfCopheneticMatrix]
    have hA0 : A 0 = L₁.copheneticMatrix := by ext a b; simp [A]
    rw [show M 0 = L₁.copheneticMatrix from by
      simp only [M, hA0]; exact hM₁.subdominantUltrametric_eq, sub_self, abs_zero]
  have h1 : γFun 1 = L₂.tree.toMT := by
    apply dist_eq_zero.mp
    rw [show dist (γFun 1) L₂.tree.toMT = (L 1).tree.interleavingDist L₂.tree from toMT_dist_eq _ _]
    refine le_antisymm (((L 1).interleavingDist_le_labeledInterleavingDist L₂).trans ?_)
      (MergeTree.interleavingDist_nonneg _ _)
    rw [LabeledMergeTree.labeledInterleavingDist_le_iff]; intro i j
    rw [copheneticMatrix_labeledOfCopheneticMatrix]
    have hA1 : A 1 = L₂.copheneticMatrix := by ext a b; simp [A]
    rw [show M 1 = L₂.copheneticMatrix from by
      simp only [M, hA1]; exact hM₂.subdominantUltrametric_eq, sub_self, abs_zero]
  let γ : Path L₁.tree.toMT L₂.tree.toMT := ⟨⟨γFun, hcont⟩, h0, h1⟩
  refine ⟨γ, hLip, fun t ↦ (L t).toMT_mem_subspace, iSup_le fun ⟨m, t, ht, ht0, ht1⟩ ↦ ?_⟩
  have htele : ∀ (k : ℕ) (s : Fin (k + 1) → unitInterval),
      ∑ i : Fin k, ((s i.succ : ℝ) - s i.castSucc) = (s (Fin.last k) : ℝ) - s 0 := fun k ↦ by
    induction k with
    | zero => intro s; simp
    | succ k ih =>
      intro s
      have hih := ih (fun j ↦ s j.castSucc)
      simp only [Fin.castSucc_zero, Fin.castSucc_succ] at hih
      rw [Fin.sum_univ_castSucc, hih, Fin.succ_last]; ring
  calc ∑ i : Fin m, ENNReal.ofReal (dist (γ (t i.castSucc)) (γ (t i.succ)))
      ≤ ∑ i : Fin m, ENNReal.ofReal (((t i.succ : ℝ) - t i.castSucc) * δ) :=
        Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_le_ofReal <| by
          have hle := hLip (t i.castSucc) (t i.succ)
          rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Subtype.coe_le_coe.mpr
            (ht i.castSucc_le_succ)))] at hle
    _ = ENNReal.ofReal (∑ i : Fin m, ((t i.succ : ℝ) - t i.castSucc) * δ) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg
          (sub_nonneg.mpr (Subtype.coe_le_coe.mpr (ht i.castSucc_le_succ))) hδ]
    _ = ENNReal.ofReal δ := by rw [← Finset.sum_mul, htele m t, ht0, ht1]; simp

/-- Two labeled merge trees with equal cophenetic matrices have isomorphic underlying merge
trees. -/
theorem nonempty_iso_of_copheneticMatrix_eq {L₁ : LabeledMergeTree V₁ n}
    {L₂ : LabeledMergeTree V₂ n} (h : L₁.copheneticMatrix = L₂.copheneticMatrix) :
    Nonempty (L₁.tree.Iso L₂.tree) := by
  rw [← MergeTree.interleavingDist_eq_zero_iff_nonempty_iso]
  refine le_antisymm ((L₁.interleavingDist_le_labeledInterleavingDist L₂).trans ?_)
    (MergeTree.interleavingDist_nonneg _ _)
  rw [LabeledMergeTree.labeledInterleavingDist_le_iff]
  intro i j
  rw [h, sub_self, abs_zero]

end LabeledMergeTree

end InterleavingBoundsAndPaths

/-! ### 5. Labeled Reductions from `δ`-Good Maps and Intrinsic Metric Equality -/

section GoodMapReductionAndMainTheorem

namespace MergeTree

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Every `δ`-good map `α : C(T₁, T₂)` is monotone for the ancestor partial order `≤`. -/
theorem IsGoodMap.monotone {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} {δ : ℝ} {α : C(T₁, T₂)}
    (hα : T₁.IsGoodMap T₂ δ α) : Monotone α := by
  intro x y hxy
  rw [T₁.le_iff] at hxy
  rcases hxy with rfl | ⟨γ, hγ⟩
  · exact le_rfl
  · refine (T₂.le_iff _ _).mpr (Or.inr ⟨γ.map α.continuous, fun s t hst ↦ ?_⟩)
    simp only [Path.map_coe, Function.comp_apply, hα.map_toFun]
    linarith [hγ hst]

private lemma exists_min_range_above {T₁ : MergeTree V₁} {T₂ : MergeTree V₂} {δ : ℝ}
    {α : C(T₁, T₂)} (hα : T₁.IsGoodMap T₂ δ α) (l₂ : T₂) :
    ∃ w : Set.range α, l₂ ≤ w.val ∧ T₂ w.val - T₂ l₂ ≤ 2 * δ ∧
      ∀ y ∈ Set.range α, l₂ ≤ y → w.val ≤ y := by
  classical
  have hex : ∃ w₀ ∈ Set.range α, l₂ ≤ w₀ ∧ T₂ w₀ - T₂ l₂ ≤ 2 * δ := by
    by_cases hmem : l₂ ∈ Set.range α
    · exact ⟨l₂, hmem, le_rfl, by rw [sub_self]; exact mul_nonneg zero_le_two hα.nonneg⟩
    · exact hα.notMem_range_le l₂ hmem
  obtain ⟨w₀, ⟨x₀, rfl⟩, hl₂w₀, hdiff⟩ := hex
  let K : Set T₁ := {x : T₁ | T₁ x ≤ T₁ x₀}
  let A : Set T₁ := K ∩ {x : T₁ | l₂ ≤ α x}
  have hA_compact : IsCompact A := (T₁.isCompact_sublevel (T₁ x₀)).inter_right
    (T₂.isClosed_le.preimage (continuous_const.prodMk α.continuous))
  have hx₀A : x₀ ∈ A := ⟨show T₁ x₀ ≤ T₁ x₀ from le_rfl, hl₂w₀⟩
  obtain ⟨x_min, hx_minA, hx_min⟩ :=
    hA_compact.exists_isMinOn ⟨x₀, hx₀A⟩ T₁.continuous.continuousOn
  refine ⟨⟨α x_min, ⟨x_min, rfl⟩⟩, hx_minA.2, ?_, fun y ⟨z, hz⟩ hl₂y ↦ ?_⟩
  · have h1 : T₁ x_min ≤ T₁ x₀ := hx_minA.1
    rw [hα.map_toFun]; have := hα.map_toFun x₀; linarith
  · subst hz
    rcases T₂.totalOrder_above hx_minA.2 hl₂y with hle | hle
    · exact hle
    · have hTz : T₁ z ≤ T₁ x₀ := by
        have h1 : T₂ (α z) ≤ T₂ (α x_min) := T₂.monotone_toFun hle
        have h2 : T₁ x_min ≤ T₁ x₀ := hx_minA.1
        rw [hα.map_toFun, hα.map_toFun] at h1; linarith
      have hmin : T₁ x_min ≤ T₁ z := hx_min ⟨hTz, hl₂y⟩
      have hT_eq : T₂ (α x_min) = T₂ (α z) := by
        have h2 := T₂.monotone_toFun hle
        rw [hα.map_toFun, hα.map_toFun] at h2 ⊢; linarith
      change α x_min ≤ α z
      exact (eq_of_le_of_not_lt hle fun hlt ↦ (T₂.strictMono_of_le hlt).ne hT_eq.symm).ge

/-- **Lemma 4.2 (Gasparovic et al. 2025)**: any `δ`-good map `α : C(T₁, T₂)` induces labelings
of `T₁` and `T₂` of size `T₁.leaves.card + T₂.leaves.card` at labeled interleaving distance at
most `δ`. -/
theorem exists_labeled_of_isGoodMap (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) {δ : ℝ}
    {α : C(T₁, T₂)} (hα : T₁.IsGoodMap T₂ δ α) :
    ∃ (L₁ : LabeledMergeTree V₁ (T₁.leaves.card + T₂.leaves.card))
      (L₂ : LabeledMergeTree V₂ (T₁.leaves.card + T₂.leaves.card)),
      L₁.tree = T₁ ∧ L₂.tree = T₂ ∧ L₁.labeledInterleavingDist L₂ ≤ δ := by
  classical
  let e₁ : ↥T₁.leaves ≃ Fin T₁.leaves.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe T₁.leaves)
  let e₂ : ↥T₂.leaves ≃ Fin T₂.leaves.card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe T₂.leaves)
  let eSum : Fin T₁.leaves.card ⊕ Fin T₂.leaves.card ≃ Fin (T₁.leaves.card + T₂.leaves.card) :=
    finSumFinEquiv
  let rep : Set.range α → T₁ := fun w ↦ w.property.choose
  have hrep : ∀ w : Set.range α, α (rep w) = w.val := fun w ↦ w.property.choose_spec
  let minImg : T₂ → Set.range α := fun l₂ ↦ (exists_min_range_above hα l₂).choose
  have hminImg : ∀ l₂ : T₂, l₂ ≤ (minImg l₂).val ∧ T₂ (minImg l₂).val - T₂ l₂ ≤ 2 * δ ∧
      ∀ y ∈ Set.range α, l₂ ≤ y → (minImg l₂).val ≤ y :=
    fun l₂ ↦ (exists_min_range_above hα l₂).choose_spec
  let lbl₁Sum : Fin T₁.leaves.card ⊕ Fin T₂.leaves.card → T₁ :=
    Sum.elim (fun i ↦ (e₁.symm i).val) (fun j ↦ rep (minImg (e₂.symm j).val))
  let lbl₂Sum : Fin T₁.leaves.card ⊕ Fin T₂.leaves.card → T₂ :=
    Sum.elim (fun i ↦ α (e₁.symm i).val) (fun j ↦ (e₂.symm j).val)
  let L₁ : LabeledMergeTree V₁ (T₁.leaves.card + T₂.leaves.card) :=
    { tree := T₁, label := lbl₁Sum ∘ eSum.symm
      leaves_subset := fun l hl ↦ ⟨eSum (.inl (e₁ ⟨l, hl⟩)), by simp [lbl₁Sum]⟩ }
  let L₂ : LabeledMergeTree V₂ (T₁.leaves.card + T₂.leaves.card) :=
    { tree := T₂, label := lbl₂Sum ∘ eSum.symm
      leaves_subset := fun l hl ↦ ⟨eSum (.inr (e₂ ⟨l, hl⟩)), by simp [lbl₂Sum]⟩ }
  refine ⟨L₁, L₂, rfl, rfl, (L₁.labeledInterleavingDist_le_iff L₂ δ).mpr fun p q ↦ ?_⟩
  simp only [LabeledMergeTree.copheneticMatrix_apply, abs_sub_le_iff]
  have hprop : ∀ k : Fin (T₁.leaves.card + T₂.leaves.card),
      L₂.label k ≤ α (L₁.label k) ∧ T₂ (α (L₁.label k)) - T₂ (L₂.label k) ≤ 2 * δ := fun k ↦ by
    rcases hk : eSum.symm k with i | j
    · simp only [L₁, L₂, Function.comp_apply, hk, lbl₁Sum, lbl₂Sum, Sum.elim_inl]
      exact ⟨le_rfl, by rw [sub_self]; exact mul_nonneg zero_le_two hα.nonneg⟩
    · simp only [L₁, L₂, Function.comp_apply, hk, lbl₁Sum, lbl₂Sum, Sum.elim_inr, hrep]
      exact ⟨(hminImg _).1, (hminImg _).2.1⟩
  have hmin_of_lt : ∀ k : Fin (T₁.leaves.card + T₂.leaves.card),
      L₂.label k < α (L₁.label k) →
        ∀ y ∈ Set.range α, L₂.label k ≤ y → α (L₁.label k) ≤ y := fun k hlt ↦ by
    rcases hk : eSum.symm k with i | j
    · simp only [L₁, L₂, Function.comp_apply, hk, lbl₁Sum, lbl₂Sum, Sum.elim_inl] at hlt
      exact absurd rfl hlt.ne
    · simp only [L₁, L₂, Function.comp_apply, hk, lbl₁Sum, lbl₂Sum, Sum.elim_inr, hrep]
      exact (hminImg _).2.2
  have hrep_eq : ∀ p q : Fin (T₁.leaves.card + T₂.leaves.card),
      L₂.label p < α (L₁.label p) → L₂.label q < α (L₁.label q) →
      α (L₁.label p) = α (L₁.label q) → L₁.label p = L₁.label q := by
    intro p q hp hq heq
    rcases hpk : eSum.symm p with ip | jp
    · simp only [L₁, L₂, Function.comp_apply, hpk, lbl₁Sum, lbl₂Sum, Sum.elim_inl] at hp
      exact absurd rfl hp.ne
    · rcases hqk : eSum.symm q with iq | jq
      · simp only [L₁, L₂, Function.comp_apply, hqk, lbl₁Sum, lbl₂Sum, Sum.elim_inl] at hq
        exact absurd rfl hq.ne
      · simp only [L₁, Function.comp_apply, hpk, hqk, lbl₁Sum, Sum.elim_inr, hrep] at heq ⊢
        exact congrArg rep (Subtype.ext heq)
  let u₁ := L₁.label p; let v₁ := L₁.label q
  let u₂ := L₂.label p; let v₂ := L₂.label q
  let b₁ := T₁.lca u₁ v₁; let b₂ := T₂.lca u₂ v₂
  have hb₂_le_αb₁ : b₂ ≤ α b₁ := T₂.lca_le
    ((hprop p).1.trans (hα.monotone (T₁.le_lca_left u₁ v₁)))
    ((hprop q).1.trans (hα.monotone (T₁.le_lca_right u₁ v₁)))
  have hupper : T₂ b₂ - T₁ b₁ ≤ δ := by
    have h1 := T₂.monotone_toFun hb₂_le_αb₁; rw [hα.map_toFun] at h1; linarith
  refine ⟨?_, hupper⟩
  by_contra! hlt
  have hgt : T₁ b₁ > T₂ b₂ + δ := by
    change L₁.tree.toFun (L₁.tree.lca (L₁.label p) (L₁.label q)) >
      L₂.tree.toFun (L₂.tree.lca (L₂.label p) (L₂.label q)) + δ; linarith
  have hcontr : ∀ a₁ : T₁, a₁ ≤ b₁ → α a₁ ≤ b₂ → ∃ z : T₁, a₁ ≤ z ∧ z ≤ b₁ ∧ α z = b₂ := by
    intro a₁ ha₁b₁ hαa₁b₂
    have ht : 0 ≤ T₂ b₂ - δ - T₁ a₁ := by
      have h1 := T₂.monotone_toFun hαa₁b₂; rw [hα.map_toFun] at h1; linarith
    let z := T₁.iShift (T₂ b₂ - δ - T₁ a₁) ht a₁
    have hTz : T₁ z = T₂ b₂ - δ := by rw [T₁.toFun_iShift]; ring
    have hzb₁ : z ≤ b₁ := (T₁.totalOrder_above (T₁.le_iShift _ ht a₁) ha₁b₁).elim id fun hb₁z ↦
      (lt_asymm hgt (by have := T₁.monotone_toFun hb₁z; linarith [hα.nonneg])).elim
    have hTαz : T₂ (α z) = T₂ b₂ := by rw [hα.map_toFun, hTz]; ring
    have hαz_eq : α z = b₂ :=
      (T₂.totalOrder_above (hα.monotone (T₁.le_iShift _ ht a₁)) hαa₁b₂).elim
        (fun h ↦ eq_of_le_of_not_lt h fun hlt' ↦ (T₂.strictMono_of_le hlt').ne hTαz)
        (fun h ↦ (eq_of_le_of_not_lt h fun hlt' ↦ (T₂.strictMono_of_le hlt').ne hTαz.symm).symm)
    exact ⟨z, T₁.le_iShift _ ht a₁, hzb₁, hαz_eq⟩
  have hsplit : ∀ {x y : T₂}, x ≤ y ∨ y ≤ x → x ≤ y ∨ y < x := fun h ↦
    h.elim Or.inl fun hyx ↦ (eq_or_lt_of_le hyx).elim (fun e ↦ Or.inl e.ge) Or.inr
  rcases hsplit (T₂.totalOrder_above (hprop p).1 (T₂.le_lca_left u₂ v₂)) with hαu | hb₂u <;>
    rcases hsplit (T₂.totalOrder_above (hprop q).1 (T₂.le_lca_right u₂ v₂)) with hαv | hb₂v
  · obtain ⟨u', hu₁u', hu'b₁, hαu'⟩ := hcontr u₁ (T₁.le_lca_left u₁ v₁) hαu
    obtain ⟨v', hv₁v', hv'b₁, hαv'⟩ := hcontr v₁ (T₁.le_lca_right u₁ v₁) hαv
    have hlca_eq : T₁.lca u' v' = b₁ := le_antisymm (T₁.lca_le hu'b₁ hv'b₁)
      (T₁.lca_le (hu₁u'.trans (T₁.le_lca_left u' v')) (hv₁v'.trans (T₁.le_lca_right u' v')))
    have hfib := hα.lca_fiber_le b₂ ⟨u', hαu'⟩ u' v' hαu' hαv'
    have hTu' : T₁ u' = T₂ b₂ - δ := by have := hα.map_toFun u'; rw [hαu'] at this; linarith
    rw [hlca_eq, hTu'] at hfib; linarith
  · have hv_lt : v₂ < α v₁ := (T₂.le_lca_right u₂ v₂).trans_lt hb₂v
    obtain ⟨u', _, _, hαu'⟩ := hcontr u₁ (T₁.le_lca_left u₁ v₁) hαu
    exact (lt_of_le_of_lt (hmin_of_lt q hv_lt b₂ ⟨u', hαu'⟩ (T₂.le_lca_right u₂ v₂)) hb₂v).false
  · have hu_lt : u₂ < α u₁ := (T₂.le_lca_left u₂ v₂).trans_lt hb₂u
    obtain ⟨v', _, _, hαv'⟩ := hcontr v₁ (T₁.le_lca_right u₁ v₁) hαv
    exact (lt_of_le_of_lt (hmin_of_lt p hu_lt b₂ ⟨v', hαv'⟩ (T₂.le_lca_left u₂ v₂)) hb₂u).false
  · have hu_lt : u₂ < α u₁ := (T₂.le_lca_left u₂ v₂).trans_lt hb₂u
    have hv_lt : v₂ < α v₁ := (T₂.le_lca_right u₂ v₂).trans_lt hb₂v
    have hα_eq : α u₁ = α v₁ := by
      rcases T₂.totalOrder_above hb₂u.le hb₂v.le with h | h
      · exact le_antisymm h (hmin_of_lt q hv_lt (α u₁) ⟨u₁, rfl⟩
          ((T₂.le_lca_right u₂ v₂).trans hb₂u.le))
      · exact (le_antisymm h (hmin_of_lt p hu_lt (α v₁) ⟨v₁, rfl⟩
          ((T₂.le_lca_left u₂ v₂).trans hb₂v.le))).symm
    have huv_eq : u₁ = v₁ := hrep_eq p q hu_lt hv_lt hα_eq
    have hb₁_eq : T₁ b₁ = T₁ u₁ := by simp only [b₁, huv_eq, T₁.lca_eq_self_of_le le_rfl]
    have hTu₁ : T₁ u₁ = T₂ (α u₁) - δ := by have := hα.map_toFun u₁; linarith
    have hTu₂ : T₂ u₂ ≤ T₂ b₂ := T₂.monotone_toFun (T₂.le_lca_left u₂ v₂)
    linarith [(hprop p).2]

/-- **Lemma 4.3 (Gasparovic et al. 2025)**: any `δ`-interleaving between `T₁` and `T₂` induces
labelings of `T₁` and `T₂` of size `T₁.leaves.card + T₂.leaves.card` at labeled interleaving
distance at most `δ`. -/
theorem exists_labeled_of_isInterleaving (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) {δ : ℝ}
    {α : C(T₁, T₂)} {β : C(T₂, T₁)} (h : T₁.IsInterleaving T₂ δ α β) :
    ∃ (L₁ : LabeledMergeTree V₁ (T₁.leaves.card + T₂.leaves.card))
      (L₂ : LabeledMergeTree V₂ (T₁.leaves.card + T₂.leaves.card)),
      L₁.tree = T₁ ∧ L₂.tree = T₂ ∧ L₁.labeledInterleavingDist L₂ ≤ δ :=
  exists_labeled_of_isGoodMap T₁ T₂ h.isGoodMap_fwd

/-- Optimal labeled realization attaining the exact interleaving distance
`T₁.interleavingDist T₂`. -/
theorem exists_labeled_eq_interleavingDist (T₁ : MergeTree V₁) (T₂ : MergeTree V₂) :
    ∃ (L₁ : LabeledMergeTree V₁ (T₁.leaves.card + T₂.leaves.card))
      (L₂ : LabeledMergeTree V₂ (T₁.leaves.card + T₂.leaves.card)),
      L₁.tree = T₁ ∧ L₂.tree = T₂ ∧ L₁.labeledInterleavingDist L₂ = T₁.interleavingDist T₂ := by
  obtain ⟨α, β, h⟩ := exists_isInterleaving_of_interleavingDist T₁ T₂
  obtain ⟨L₁, L₂, hT₁, hT₂, hle⟩ := exists_labeled_of_isInterleaving T₁ T₂ h
  have hge : T₁.interleavingDist T₂ ≤ L₁.labeledInterleavingDist L₂ := by
    simpa [hT₁, hT₂] using LabeledMergeTree.interleavingDist_le_labeledInterleavingDist L₁ L₂
  exact ⟨L₁, L₂, hT₁, hT₂, le_antisymm hle hge⟩

end MergeTree

private lemma exists_rep_MT (x : MT) : ∃ (k : ℕ) (T : MergeTree (Fin k)), T.toMT = x := by
  rcases Quotient.exists_rep x with ⟨⟨k, T⟩, h⟩
  refine ⟨k, T, ?_⟩
  rw [MergeTree.toMT_def]
  have heq : Quotient.mk mtSetoid ⟨Fintype.card (Fin k), T.reindex (Fintype.equivFin (Fin k))⟩ =
      Quotient.mk mtSetoid ⟨k, T⟩ :=
    Quotient.sound ⟨(MergeTree.isoReindex (Fintype.equivFin (Fin k)) T).symm⟩
  exact heq.trans h

/-- **Theorem (`d_I = \widehat{d}_I`)**: on the moduli space `MT` of cellular merge trees, the
intrinsic extended distance induced by `instMetricSpaceMT` equals the interleaving metric. -/
theorem intrinsicDist_eq_dist_MT (x y : MT) :
    Metric.intrinsicDist instMetricSpaceMT.toPseudoMetricSpace x y =
      ENNReal.ofReal (dist x y) := by
  refine le_antisymm ?_ (Metric.edist_le_intrinsicDist _ x y)
  obtain ⟨n₁, T₁, rfl⟩ := exists_rep_MT x
  obtain ⟨n₂, T₂, rfl⟩ := exists_rep_MT y
  obtain ⟨L₁, L₂, hT₁, hT₂, hdist⟩ := MergeTree.exists_labeled_eq_interleavingDist T₁ T₂
  obtain ⟨γ, _, _, hlen⟩ := L₁.exists_lip_path_toMT_subspace_of_labeled L₂
  let γ' : Path T₁.toMT T₂.toMT := γ.cast (by rw [hT₁]) (by rw [hT₂])
  calc Metric.intrinsicDist instMetricSpaceMT.toPseudoMetricSpace T₁.toMT T₂.toMT
      ≤ Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace γ' :=
        Metric.intrinsicDist_le_pathLength _ γ'
    _ = Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace γ :=
        Metric.pathLength_cast _ γ _ _
    _ ≤ ENNReal.ofReal (L₁.labeledInterleavingDist L₂) := hlen
    _ = ENNReal.ofReal (dist T₁.toMT T₂.toMT) := by rw [hdist, toMT_dist_eq]

/-- **Geodesic realization in `MT.subspace (x.numLeaves + y.numLeaves)`**: any two merge trees
`x, y : MT` are joined by an intrinsic geodesic lying entirely in `MT.subspace (x.numLeaves +
y.numLeaves)`. -/
theorem exists_isIntrinsicGeodesic_MT_subspace (x y : MT) :
    ∃ γ : Path x y, (∀ t : unitInterval, γ t ∈ MT.subspace (x.numLeaves + y.numLeaves)) ∧
      Metric.IsIntrinsicGeodesic instMetricSpaceMT.toPseudoMetricSpace γ := by
  obtain ⟨n₁, T₁, rfl⟩ := exists_rep_MT x
  obtain ⟨n₂, T₂, rfl⟩ := exists_rep_MT y
  obtain ⟨L₁, L₂, hT₁, hT₂, hdist⟩ := MergeTree.exists_labeled_eq_interleavingDist T₁ T₂
  obtain ⟨γ, _, hsub, hlen⟩ := L₁.exists_lip_path_toMT_subspace_of_labeled L₂
  let γ' : Path T₁.toMT T₂.toMT := γ.cast (by rw [hT₁]) (by rw [hT₂])
  refine ⟨γ', fun t ↦ ?_, Metric.isIntrinsicGeodesic_of_pathLength_le _ ?_⟩
  · rw [show γ' t = γ t from rfl, toMT_numLeaves, toMT_numLeaves]
    exact hsub t
  · rw [Metric.pathLength_cast, intrinsicDist_eq_dist_MT]
    calc Metric.pathLength instMetricSpaceMT.toPseudoMetricSpace γ
        ≤ ENNReal.ofReal (L₁.labeledInterleavingDist L₂) := hlen
      _ = ENNReal.ofReal (dist T₁.toMT T₂.toMT) := by rw [hdist, toMT_dist_eq]

end GoodMapReductionAndMainTheorem

end AlgebraicTopology
