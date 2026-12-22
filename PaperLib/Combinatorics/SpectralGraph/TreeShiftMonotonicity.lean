/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.GeneralizedTreeShift
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.LinearAlgebra.Matrix.Symmetric

import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Bivariate Monotonicity Under Generalized Tree Shifts

This module establishes the Nagar--Sivasubramanian bilinear path-transfer representation of the
bivariate $q$-Laplacian generating polynomial $P_T(y) \in (\mathbb{Z}[t])[y]$ and derives
coefficientwise and $q^2$-evaluation monotonicity under Csikvári's generalized tree shift (`GTS`):

1. **Path-transfer and bilinear matrices (`SimpleGraph.gtsTransferMatrix`,
   `SimpleGraph.gtsBilinearMatrix`)**: the $2 \times 2$ matrices $M$ and $C$ over
   $(\mathbb{Z}[t])[y]$, symmetry `SimpleGraph.gtsBilinearMatrix_isSymm`, intertwining
   `SimpleGraph.gtsTransferMatrix_transpose_mul_bilinear`, and nonnegativity of the second
   column of $C M^m$ (`SimpleGraph.gtsBilinearMatrix_mul_transferMatrix_pow`).
2. **Bilinear representation and $\mathrm{GTS}$ difference (`SimpleGraph.IsTree.gtsPathRootSubset`,
   `SimpleGraph.IsTree.isTree_induce_gtsPathRootSubset`,
   `SimpleGraph.IsTree.qLaplacianGenPoly_eq_gts_bilinear`,
   `SimpleGraph.IsTree.qLaplacianGenPoly_sub_genTreeShift_eq`)**:
   $P_T(y) = v_u^{\mathsf{T}} (C M^{k-1}) v_v$ and
   $P_T(y) - P_{\mathrm{GTS}(T; u, v)}(y) = (C M^{k-1})_{1,1} \, G_u \, G_v$.
3. **Monotonicity along $\mathrm{GTS}$ and $\mathrm{GTS}_n$**:
   `SimpleGraph.IsTree.coeff_qLaplacianPoly_genTreeShift_le`,
   `SimpleGraph.IsTree.qLaplacianPoly_eval_sq_genTreeShift_le`,
   `SimpleGraph.GenTreeShiftCovers.coeff_qLaplacianPoly_le`,
   `SimpleGraph.GenTreeShiftCovers.qLaplacianPoly_eval_sq_le`,
   `SimpleGraph.GenTreeShiftLE.coeff_qLaplacianPoly_le`,
   `SimpleGraph.GenTreeShiftLE.qLaplacianPoly_eval_sq_le`, together with concrete witnesses on
   `pathGraph 4`, `starGraph (0 : Fin 4)`, and `pathGraph 5`.

## References

* Arbind Kumar Lal, Mukesh Kumar Nagar, Sivaramakrishnan Sivasubramanian, *Inequalities among
  two rowed immanants of the $q$-Laplacian of Trees and Odd height peaks in generalized Dyck
  paths*, arXiv:2307.15985 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix

namespace SimpleGraph

/-! ### 1. Path-Transfer and Bilinear Matrices -/

section Matrices

private def GenPolyNonneg (P : Polynomial (Polynomial ℤ)) : Prop :=
  ∀ d₁ d₂ : ℕ, 0 ≤ (P.coeff d₁).coeff d₂

private lemma genPolyNonneg_add {P Q : Polynomial (Polynomial ℤ)} (hP : GenPolyNonneg P)
    (hQ : GenPolyNonneg Q) : GenPolyNonneg (P + Q) := fun d₁ d₂ ↦ by
  rw [Polynomial.coeff_add, Polynomial.coeff_add]
  exact add_nonneg (hP d₁ d₂) (hQ d₁ d₂)

private lemma genPolyNonneg_mul {P Q : Polynomial (Polynomial ℤ)} (hP : GenPolyNonneg P)
    (hQ : GenPolyNonneg Q) : GenPolyNonneg (P * Q) := fun d₁ d₂ ↦ by
  rw [Polynomial.coeff_mul, Polynomial.finsetSum_coeff]
  refine Finset.sum_nonneg fun ij _ ↦ ?_
  rw [Polynomial.coeff_mul]
  exact Finset.sum_nonneg fun kl _ ↦ mul_nonneg (hP ij.1 kl.1) (hQ ij.2 kl.2)

private lemma genPolyNonneg_one : GenPolyNonneg (1 : Polynomial (Polynomial ℤ)) := fun d₁ d₂ ↦ by
  rcases d₁ with _ | d₁ <;> rcases d₂ with _ | d₂ <;> simp [Polynomial.coeff_one]

private lemma genPolyNonneg_C_X : GenPolyNonneg (Polynomial.C (Polynomial.X : Polynomial ℤ)) :=
  fun d₁ d₂ ↦ by
    rcases d₁ with _ | d₁
    · simp only [Polynomial.coeff_C_zero, Polynomial.coeff_X]; split_ifs <;> norm_num
    · simp

private lemma genPolyNonneg_C_X_mul_X :
    GenPolyNonneg (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) :=
  genPolyNonneg_mul genPolyNonneg_C_X fun d₁ d₂ ↦ by
    rw [Polynomial.coeff_X]; split_ifs
    · rw [Polynomial.coeff_one]; split_ifs <;> norm_num
    · simp

/-- The $2 \times 2$ path-transfer matrix $M = \begin{pmatrix} 1 & t y \\ 1 & t \end{pmatrix}$
over $(\mathbb{Z}[t])[y]$. -/
noncomputable def gtsTransferMatrix : Matrix (Fin 2) (Fin 2) (Polynomial (Polynomial ℤ)) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1
    | 0, 1 => Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X
    | 1, 0 => 1
    | 1, 1 => Polynomial.C (Polynomial.X : Polynomial ℤ)

/-- Definitional unfolding of `SimpleGraph.gtsTransferMatrix`. -/
theorem gtsTransferMatrix_def :
    gtsTransferMatrix = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => (1 : Polynomial (Polynomial ℤ))
      | 0, 1 => Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X
      | 1, 0 => 1
      | 1, 1 => Polynomial.C (Polynomial.X : Polynomial ℤ) := (rfl)

/-- Entrywise evaluation of `SimpleGraph.gtsTransferMatrix`. -/
@[simp] theorem gtsTransferMatrix_apply (i j : Fin 2) :
    gtsTransferMatrix i j = match i, j with
      | 0, 0 => (1 : Polynomial (Polynomial ℤ))
      | 0, 1 => Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X
      | 1, 0 => 1
      | 1, 1 => Polynomial.C (Polynomial.X : Polynomial ℤ) := by
  rw [gtsTransferMatrix_def]; rfl

/-- The $2 \times 2$ symmetric bilinear matrix
$C = \begin{pmatrix} 1 - t + t y & t y \\ t y & (t y)^2 \end{pmatrix}$
over $(\mathbb{Z}[t])[y]$. -/
noncomputable def gtsBilinearMatrix : Matrix (Fin 2) (Fin 2) (Polynomial (Polynomial ℤ)) :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 - Polynomial.C (Polynomial.X : Polynomial ℤ) +
        Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X
    | 0, 1 => Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X
    | 1, 0 => Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X
    | 1, 1 => (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) ^ 2

/-- Definitional unfolding of `SimpleGraph.gtsBilinearMatrix`. -/
theorem gtsBilinearMatrix_def :
    gtsBilinearMatrix = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => 1 - Polynomial.C (Polynomial.X : Polynomial ℤ) +
          Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X
      | 0, 1 => Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X
      | 1, 0 => Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X
      | 1, 1 => (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) ^ 2 := (rfl)

/-- Entrywise evaluation of `SimpleGraph.gtsBilinearMatrix`. -/
@[simp] theorem gtsBilinearMatrix_apply (i j : Fin 2) :
    gtsBilinearMatrix i j = match i, j with
      | 0, 0 => 1 - Polynomial.C (Polynomial.X : Polynomial ℤ) +
          Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X
      | 0, 1 => Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X
      | 1, 0 => Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X
      | 1, 1 => (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) ^ 2 := by
  rw [gtsBilinearMatrix_def]; rfl

/-- The bilinear matrix `SimpleGraph.gtsBilinearMatrix` is symmetric. -/
theorem gtsBilinearMatrix_isSymm : gtsBilinearMatrix.IsSymm := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> rfl

/-- Intertwining identity $M^{\mathsf{T}} C = C M$. -/
theorem gtsTransferMatrix_transpose_mul_bilinear :
    gtsTransferMatrixᵀ * gtsBilinearMatrix = gtsBilinearMatrix * gtsTransferMatrix := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [gtsTransferMatrix_def, gtsBilinearMatrix_def, Matrix.mul_apply, Fin.sum_univ_two] <;>
    ring

private lemma gtsBilinearMatrix_mul_transferMatrix_pow_eq (m : ℕ) :
    gtsBilinearMatrix * gtsTransferMatrix ^ m = (gtsTransferMatrixᵀ) ^ m * gtsBilinearMatrix := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, ← gtsTransferMatrix_transpose_mul_bilinear,
      ← mul_assoc, ← pow_succ]

private lemma gtsTransferMatrix_transpose_pow_nonneg (m : ℕ) (i j : Fin 2) :
    GenPolyNonneg (((gtsTransferMatrixᵀ) ^ m) i j) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero]
    fin_cases i <;> fin_cases j
    · exact genPolyNonneg_one
    · intro d₁ d₂; simp
    · intro d₁ d₂; simp
    · exact genPolyNonneg_one
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
    refine genPolyNonneg_add (genPolyNonneg_mul ?_ (ih 0 j)) (genPolyNonneg_mul ?_ (ih 1 j))
    · fin_cases i
      · exact genPolyNonneg_one
      · exact genPolyNonneg_C_X_mul_X
    · fin_cases i
      · exact genPolyNonneg_one
      · exact genPolyNonneg_C_X

/-- For every `m : ℕ`, $C M^m = (M^{\mathsf{T}})^m C$ is symmetric and both entries of its second
column have nonnegative bivariate integer coefficients in $(t, y)$. -/
theorem gtsBilinearMatrix_mul_transferMatrix_pow (m : ℕ) :
    gtsBilinearMatrix * gtsTransferMatrix ^ m = (gtsTransferMatrixᵀ) ^ m * gtsBilinearMatrix ∧
      (gtsBilinearMatrix * gtsTransferMatrix ^ m).IsSymm ∧
      ∀ (i : Fin 2) (d₁ d₂ : ℕ),
        0 ≤ (((gtsBilinearMatrix * gtsTransferMatrix ^ m) i 1).coeff d₁).coeff d₂ := by
  have heq := gtsBilinearMatrix_mul_transferMatrix_pow_eq m
  have hsymm : (gtsBilinearMatrix * gtsTransferMatrix ^ m).IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_pow, gtsBilinearMatrix_isSymm.eq,
      ← heq]
  have hnonneg : ∀ (i : Fin 2) (d₁ d₂ : ℕ),
      0 ≤ (((gtsBilinearMatrix * gtsTransferMatrix ^ m) i 1).coeff d₁).coeff d₂ := by
    intro i d₁ d₂
    rw [heq, Matrix.mul_apply, Fin.sum_univ_two]
    have hc0 : GenPolyNonneg (gtsBilinearMatrix 0 1) := by
      rw [gtsBilinearMatrix_def]
      exact genPolyNonneg_C_X_mul_X
    have hc1 : GenPolyNonneg (gtsBilinearMatrix 1 1) := by
      rw [gtsBilinearMatrix_def]
      simpa [sq] using genPolyNonneg_mul genPolyNonneg_C_X_mul_X genPolyNonneg_C_X_mul_X
    exact genPolyNonneg_add
      (genPolyNonneg_mul (gtsTransferMatrix_transpose_pow_nonneg m i 0) hc0)
      (genPolyNonneg_mul (gtsTransferMatrix_transpose_pow_nonneg m i 1) hc1) d₁ d₂
  exact ⟨heq, hsymm, hnonneg⟩

end Matrices

/-! ### 2. Path-Root Subtree, Rooted DP Splitting, and Bilinear Identity -/

section BilinearRepresentation

private def walkInduce {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (p : G.Walk a b), (∀ z ∈ p.support, z ∈ S) →
      ∀ (ha : a ∈ S) (hb : b ∈ S), (G.induce S).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := y) hxy p, hp, ha, hb =>
    have hy : y ∈ S := hp y (List.mem_cons_of_mem _ p.start_mem_support)
    .cons (show (G.induce S).Adj ⟨_, ha⟩ ⟨y, hy⟩ from hxy)
      (walkInduce p (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz)) hy hb)

private lemma support_walkInduce {V : Type*} {G : SimpleGraph V} {S : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∈ S)
      (ha : a ∈ S) (hb : b ∈ S),
      (walkInduce p hp ha hb).support.map Subtype.val = p.support
  | _, _, .nil, _, _, _ => rfl
  | _, _, .cons _ p, hp, ha, hb => by
    simp [walkInduce, support_walkInduce p (fun z hz ↦ hp z (List.mem_cons_of_mem _ hz))]

private lemma isAncestor_induce_iff {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {S : Set V} (hS : (T.induce S).IsTree) {r : V} (hr : r ∈ S)
    {c w : V} (hc : c ∈ S) (hw : w ∈ S)
    (hp : ∀ z ∈ (hT.uniquePath r w).support, z ∈ S) :
    hS.IsAncestor ⟨r, hr⟩ ⟨c, hc⟩ ⟨w, hw⟩ ↔ c ∈ (hT.uniquePath r w).support := by
  have hpath : hS.uniquePath ⟨r, hr⟩ ⟨w, hw⟩ = walkInduce (hT.uniquePath r w) hp hr hw := by
    refine (hS.uniquePath_eq_of_isPath ?_).symm
    rw [Walk.isPath_def, ← List.nodup_map_iff Subtype.val_injective, support_walkInduce]
    exact (hT.uniquePath_isPath r w).support_nodup
  rw [hS.isAncestor_def, hpath]
  constructor
  · intro hmem
    rw [← support_walkInduce (hT.uniquePath r w) hp hr hw, List.mem_map]
    exact ⟨⟨c, hc⟩, hmem, rfl⟩
  · intro hmem
    rw [← support_walkInduce (hT.uniquePath r w) hp hr hw, List.mem_map] at hmem
    obtain ⟨z, hz, hzc⟩ := hmem
    rwa [show (⟨c, hc⟩ : S) = z from Subtype.ext hzc.symm]

private def walkLift {V : Type*} {G H : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b),
      (∀ i < w.length, H.Adj (w.getVert i) (w.getVert (i + 1))) → H.Walk a b
  | _, _, .nil, _ => .nil
  | _, _, .cons _ w, hw =>
    .cons (by simpa using hw 0 (Nat.succ_pos _))
      (walkLift w (fun i hi ↦ by simpa using hw (i + 1) (Nat.succ_lt_succ hi)))

private lemma support_walkLift {V : Type*} {G H : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b)
      (hw : ∀ i < w.length, H.Adj (w.getVert i) (w.getVert (i + 1))),
      (walkLift w hw).support = w.support
  | _, _, .nil, _ => rfl
  | _, _, .cons _ w, hw =>
    congrArg (_ :: ·)
      (support_walkLift w (fun i hi ↦ by simpa using hw (i + 1) (Nat.succ_lt_succ hi)))

private lemma getVert_walkLift {V : Type*} {G H : SimpleGraph V} :
    ∀ {a b : V} (w : G.Walk a b)
      (hw : ∀ i < w.length, H.Adj (w.getVert i) (w.getVert (i + 1))) (i : ℕ),
      (walkLift w hw).getVert i = w.getVert i
  | _, _, .nil, _, i => by cases i <;> rfl
  | _, _, .cons _ w, hw, i => by
    cases i with
    | zero => rfl
    | succ j =>
      exact getVert_walkLift w (fun m hm ↦ by simpa using hw (m + 1) (Nat.succ_lt_succ hm)) j

/-- The vertex subset $V \setminus \mathrm{sector}_T(u, x_1)$ defining the path-root subtree
$T_u$, where $x_1$ is the neighbor of $u$ on the unique $u$--$v$ path. -/
noncomputable def IsTree.gtsPathRootSubset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (u v : V) : Finset V :=
  Finset.univ \ hT.sectorFinset u ((hT.uniquePath u v).getVert 1)

/-- Definitional unfolding of `SimpleGraph.IsTree.gtsPathRootSubset`. -/
theorem IsTree.gtsPathRootSubset_def {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (u v : V) :
    hT.gtsPathRootSubset u v =
      Finset.univ \ hT.sectorFinset u ((hT.uniquePath u v).getVert 1) := (rfl)

/-- Membership criterion for `SimpleGraph.IsTree.gtsPathRootSubset`. -/
@[simp] theorem IsTree.mem_gtsPathRootSubset_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) (u v x : V) :
    x ∈ hT.gtsPathRootSubset u v ↔
      x ∉ hT.sectorFinset u ((hT.uniquePath u v).getVert 1) := by
  simp [gtsPathRootSubset_def]

private lemma isChild_uniquePath_getVert_one {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    {u v : V} (hne : u ≠ v) :
    hT.IsChild u u ((hT.uniquePath u v).getVert 1) := by
  have hlen : 0 < (hT.uniquePath u v).length := by
    rw [hT.uniquePath_length_eq_dist]
    exact hT.connected.pos_dist_of_ne hne
  have hadj : T.Adj u ((hT.uniquePath u v).getVert 1) := by
    simpa [Walk.getVert_zero] using (hT.uniquePath u v).adj_getVert_succ hlen
  rw [hT.isChild_iff_adj_and_dist_eq]
  exact ⟨hadj, by simp [dist_eq_one_iff_adj.mpr hadj]⟩

/-- For `u ≠ v`, the root `u` belongs to `hT.gtsPathRootSubset u v`. -/
theorem IsTree.self_mem_gtsPathRootSubset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (hne : u ≠ v) :
    u ∈ hT.gtsPathRootSubset u v := by
  rw [gtsPathRootSubset_def, Finset.mem_sdiff, hT.mem_sectorFinset_iff]
  exact ⟨Finset.mem_univ u,
    hT.notMem_sector_of_isChild (isChild_uniquePath_getVert_one hT hne)⟩

private lemma uniquePath_mem_gtsPathRootSubset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v w : V} (hw : w ∈ hT.gtsPathRootSubset u v) :
    ∀ z ∈ (hT.uniquePath u w).support, z ∈ hT.gtsPathRootSubset u v := by
  intro z hz
  rw [IsTree.gtsPathRootSubset_def, Finset.mem_sdiff, hT.mem_sectorFinset_iff] at hw ⊢
  refine ⟨Finset.mem_univ z, fun hxz ↦ hw.2 ?_⟩
  have hzw : hT.IsAncestor u z w := by
    rw [hT.isAncestor_iff_dist_add_dist_eq]
    exact hT.dist_add_dist_eq_of_mem_uniquePath_support hz
  exact hT.isAncestor_trans hxz hzw

/-- For `u ≠ v`, the graph induced on `hT.gtsPathRootSubset u v` is a tree. -/
theorem IsTree.isTree_induce_gtsPathRootSubset {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (hne : u ≠ v) :
    (T.induce (hT.gtsPathRootSubset u v : Set V)).IsTree := by
  set S := hT.gtsPathRootSubset u v
  have hu : u ∈ S := hT.self_mem_gtsPathRootSubset hne
  have hacyc : (T.induce (S : Set V)).IsAcyclic := hT.isAcyclic.induce (S : Set V)
  have hreach : ∀ w : (S : Set V), (T.induce (S : Set V)).Reachable ⟨u, hu⟩ w := fun w ↦
    ⟨walkInduce (hT.uniquePath u w.val)
      (fun z hz ↦ uniquePath_mem_gtsPathRootSubset hT w.property z hz) hu w.property⟩
  have : Nonempty (S : Set V) := ⟨⟨u, hu⟩⟩
  exact ⟨⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩, hacyc⟩

private lemma mem_sectorFinset_of_uniquePath_sector {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u x w : V} (hw : w ∈ hT.sectorFinset u x) :
    ∀ z ∈ (hT.uniquePath x w).support, z ∈ hT.sectorFinset u x := by
  intro z hz
  rw [IsTree.mem_sectorFinset_iff, hT.isAncestor_iff_dist_add_dist_eq] at hw ⊢
  have hxz := hT.dist_add_dist_eq_of_mem_uniquePath_support hz
  have htri1 : T.dist u w ≤ T.dist u z + T.dist z w := hT.connected.dist_triangle
  have htri2 : T.dist u z ≤ T.dist u x + T.dist x z := hT.connected.dist_triangle
  omega

private noncomputable def sectorChildBranch {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (u : V) (C : Finset V) (c : V) :
    Polynomial (Polynomial ℤ) :=
  let Tc := T.induce (hT.sectorFinset u c : Set V)
  let c0 : (hT.sectorFinset u c : Set V) := ⟨c, hT.self_mem_sectorFinset u c⟩
  (Tc.rootedTreeFPoly c0 +
      Polynomial.C (Polynomial.X : Polynomial ℤ) *
        (hT.isTree_induce_sectorFinset u c).rootedTreeGPoly c0) *
    ∏ c' ∈ C.erase c,
      (T.induce (hT.sectorFinset u c' : Set V)).rootedTreeSPoly
        ⟨c', hT.self_mem_sectorFinset u c'⟩

private lemma mem_sector_induce_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T H : SimpleGraph V} (hT : T.IsTree) {u : V} {A C : Finset V} {r : V} (hr : r ∈ A)
    (hHA : (H.induce (A : Set V)).IsTree)
    (hchildren : ∀ y : (A : Set V), H.Adj r y.val ↔ y.val ∈ C)
    (hC_sub : ∀ c ∈ C, c ∈ A)
    (hsec_eq : ∀ (c : V) (hc : c ∈ C) (w : V),
      (∃ hw : w ∈ A, hHA.IsAncestor ⟨r, hr⟩ ⟨c, hC_sub c hc⟩ ⟨w, hw⟩) ↔
        w ∈ hT.sectorFinset u c)
    (hadj_sec : ∀ c ∈ C, ∀ a b : V, a ∈ hT.sectorFinset u c → b ∈ hT.sectorFinset u c →
      (H.Adj a b ↔ T.Adj a b)) :
    ∀ [DecidableRel H.Adj] [DecidableRel T.Adj],
      (H.induce (A : Set V)).rootedTreeFPoly ⟨r, hr⟩ =
        (∏ c ∈ C, (T.induce (hT.sectorFinset u c : Set V)).rootedTreeSPoly
          ⟨c, hT.self_mem_sectorFinset u c⟩) ∧
      hHA.rootedTreeGPoly ⟨r, hr⟩ =
        ∑ c ∈ C, sectorChildBranch hT u C c := by
  classical
  intro _ _
  set HA := H.induce (A : Set V)
  set r0 : (A : Set V) := ⟨r, hr⟩
  let embC : C ↪ (A : Set V) :=
    ⟨fun c ↦ ⟨c.val, hC_sub c.val c.property⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hch_eq : hHA.childrenFinset r0 r0 = C.attach.map embC := by
    rw [hHA.childrenFinset_root_eq_neighborFinset]
    ext y
    simp only [mem_neighborFinset, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
    change H.Adj r y.val ↔ _
    rw [hchildren y]
    exact ⟨fun hy ↦ ⟨y.val, hy, Subtype.ext rfl⟩, fun ⟨_, hc, h⟩ ↦ h ▸ hc⟩
  have hiso : ∀ (c : V) (hc : c ∈ C),
      Nonempty (Σ e : (HA.induce (hHA.sectorFinset r0 ⟨c, hC_sub c hc⟩ : Set _)) ≃g
          (T.induce (hT.sectorFinset u c : Set V)),
        PLift (e ⟨⟨c, hC_sub c hc⟩, hHA.self_mem_sectorFinset r0 ⟨c, hC_sub c hc⟩⟩ =
          ⟨c, hT.self_mem_sectorFinset u c⟩)) := fun c hc ↦ by
    have hmem_iff : ∀ w : {x : (A : Set V) // x ∈ hHA.sectorFinset r0 ⟨c, hC_sub c hc⟩},
        w.val.val ∈ hT.sectorFinset u c := fun w ↦
      (hsec_eq c hc w.val.val).mp ⟨w.val.property, (hHA.mem_sectorFinset_iff).mp w.property⟩
    have hmem_inv : ∀ w : (hT.sectorFinset u c : Set V),
        ∃ hw : w.val ∈ A, ⟨w.val, hw⟩ ∈ hHA.sectorFinset r0 ⟨c, hC_sub c hc⟩ := fun w ↦ by
      obtain ⟨hw, hanc⟩ := (hsec_eq c hc w.val).mpr w.property
      exact ⟨hw, (hHA.mem_sectorFinset_iff).mpr hanc⟩
    let eqv : {x : (A : Set V) // x ∈ hHA.sectorFinset r0 ⟨c, hC_sub c hc⟩} ≃
        (hT.sectorFinset u c : Set V) :=
      { toFun := fun w ↦ ⟨w.val.val, hmem_iff w⟩
        invFun := fun w ↦ ⟨⟨w.val, (hmem_inv w).1⟩, (hmem_inv w).2⟩
        left_inv := fun _ ↦ Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ ↦ Subtype.ext rfl }
    let e : HA.induce (hHA.sectorFinset r0 ⟨c, hC_sub c hc⟩ : Set _) ≃g
        T.induce (hT.sectorFinset u c : Set V) :=
      { toEquiv := eqv
        map_rel_iff' := fun {a b} ↦ by
          change T.Adj a.val.val b.val.val ↔ H.Adj a.val.val b.val.val
          exact (hadj_sec c hc a.val.val b.val.val (hmem_iff a) (hmem_iff b)).symm }
    exact ⟨⟨e, ⟨Subtype.ext rfl⟩⟩⟩
  have hS_trans : ∀ (c : V) (hc : c ∈ C),
      (HA.induce (hHA.sectorFinset r0 ⟨c, hC_sub c hc⟩ : Set _)).rootedTreeSPoly
          ⟨⟨c, hC_sub c hc⟩, hHA.self_mem_sectorFinset r0 ⟨c, hC_sub c hc⟩⟩ =
        (T.induce (hT.sectorFinset u c : Set V)).rootedTreeSPoly
          ⟨c, hT.self_mem_sectorFinset u c⟩ := fun c hc ↦ by
    obtain ⟨⟨e, he⟩⟩ := hiso c hc
    rw [e.rootedTreeSPoly_eq, he.down]
  have hF_trans : ∀ (c : V) (hc : c ∈ C),
      (HA.induce (hHA.sectorFinset r0 ⟨c, hC_sub c hc⟩ : Set _)).rootedTreeFPoly
          ⟨⟨c, hC_sub c hc⟩, hHA.self_mem_sectorFinset r0 ⟨c, hC_sub c hc⟩⟩ =
        (T.induce (hT.sectorFinset u c : Set V)).rootedTreeFPoly
          ⟨c, hT.self_mem_sectorFinset u c⟩ := fun c hc ↦ by
    obtain ⟨⟨e, he⟩⟩ := hiso c hc
    rw [e.rootedTreeFPoly_eq, he.down]
  have hG_trans : ∀ (c : V) (hc : c ∈ C),
      (hHA.isTree_induce_sectorFinset r0 ⟨c, hC_sub c hc⟩).rootedTreeGPoly
          ⟨⟨c, hC_sub c hc⟩, hHA.self_mem_sectorFinset r0 ⟨c, hC_sub c hc⟩⟩ =
        (hT.isTree_induce_sectorFinset u c).rootedTreeGPoly
          ⟨c, hT.self_mem_sectorFinset u c⟩ := fun c hc ↦ by
    obtain ⟨⟨e, he⟩⟩ := hiso c hc
    rw [Iso.rootedTreeGPoly_eq _ (hT.isTree_induce_sectorFinset u c) e, he.down]
  have hF_eq : HA.rootedTreeFPoly r0 =
      ∏ c ∈ C, (T.induce (hT.sectorFinset u c : Set V)).rootedTreeSPoly
        ⟨c, hT.self_mem_sectorFinset u c⟩ := by
    rw [hHA.rootedTreeFPoly_eq_prod r0, hch_eq, Finset.prod_map]
    rw [← Finset.prod_attach C (fun c ↦
      (T.induce (hT.sectorFinset u c : Set V)).rootedTreeSPoly ⟨c, hT.self_mem_sectorFinset u c⟩)]
    exact Finset.prod_congr rfl fun c _ ↦ hS_trans c.val c.property
  have hG_eq : hHA.rootedTreeGPoly r0 = ∑ c ∈ C, sectorChildBranch hT u C c := by
    rw [IsTree.rootedTreeGPoly_def]
    let embAtt : C ↪ (hHA.childrenFinset r0 r0) :=
      ⟨fun c ↦ ⟨embC c, by rw [hch_eq, Finset.mem_map]; exact ⟨c, Finset.mem_attach C c, rfl⟩⟩,
        fun _ _ h ↦ embC.injective (Subtype.mk.inj h)⟩
    have hattach : (hHA.childrenFinset r0 r0).attach = C.attach.map embAtt := by
      ext x
      simp only [Finset.mem_attach, Finset.mem_map, true_and, Subtype.exists, true_iff]
      obtain ⟨y, hy⟩ := x
      rw [hch_eq, Finset.mem_map] at hy
      obtain ⟨c, _, rfl⟩ := hy
      exact ⟨c.val, c.property, rfl⟩
    rw [hattach, Finset.sum_map, ← Finset.sum_attach C (sectorChildBranch hT u C)]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    have hAtt_val : (embAtt c).val = ⟨c.val, hC_sub c.val c.property⟩ := rfl
    dsimp only [sectorChildBranch]
    rw [hAtt_val, hF_trans c.val c.property, hG_trans c.val c.property]
    congr 1
    let embErase : C.erase c.val ↪ (A : Set V) :=
      ⟨fun d ↦ ⟨d.val, hC_sub d.val (Finset.mem_of_mem_erase d.property)⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
    have herase : (hHA.childrenFinset r0 r0).erase ⟨c.val, hC_sub c.val c.property⟩ =
        (C.erase c.val).attach.map embErase := by
      rw [hch_eq]
      ext y
      simp only [Finset.mem_erase, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨hne, z, hz, hy⟩ ↦
          ⟨z, ⟨fun h ↦ hne (hy.symm.trans (Subtype.ext h)), hz⟩, hy⟩,
        fun ⟨z, ⟨hne, hz⟩, hy⟩ ↦
          ⟨fun h ↦ hne (Subtype.mk.inj (hy.trans h)), z, hz, hy⟩⟩
    rw [herase, Finset.prod_map]
    rw [← Finset.prod_attach (C.erase c.val) fun c' ↦
      (T.induce (hT.sectorFinset u c' : Set V)).rootedTreeSPoly
        ⟨c', hT.self_mem_sectorFinset u c'⟩]
    exact Finset.prod_congr rfl fun d _ ↦ hS_trans d.val (Finset.mem_of_mem_erase d.property)
  exact ⟨hF_eq, hG_eq⟩

private lemma sector_uniquePath_ancestor_iff {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u x c w : V} (huc : hT.IsChild u x c)
    (hw : w ∈ hT.sectorFinset u x) :
    c ∈ (hT.uniquePath x w).support ↔ w ∈ hT.sectorFinset u c := by
  have hxanc : hT.IsAncestor u x w := (hT.mem_sectorFinset_iff).mp hw
  have hxc : hT.IsAncestor u x c := huc.isAncestor
  rw [hT.mem_sectorFinset_iff, hT.isAncestor_iff_dist_add_dist_eq]
  rw [hT.isAncestor_iff_dist_add_dist_eq] at hxanc hxc
  constructor
  · intro hc
    have hdx := hT.dist_add_dist_eq_of_mem_uniquePath_support hc
    omega
  · intro hcw
    rw [← hT.isAncestor_def, hT.isAncestor_iff_dist_add_dist_eq]
    omega

private lemma sector_rooted_dp_step {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (u x : V) :
    let Tx := T.induce (hT.sectorFinset u x : Set V)
    let hTx := hT.isTree_induce_sectorFinset u x
    let x0 : (hT.sectorFinset u x : Set V) := ⟨x, hT.self_mem_sectorFinset u x⟩
    Tx.rootedTreeFPoly x0 =
      ∏ c ∈ hT.childrenFinset u x,
        (T.induce (hT.sectorFinset u c : Set V)).rootedTreeSPoly
          ⟨c, hT.self_mem_sectorFinset u c⟩ ∧
    hTx.rootedTreeGPoly x0 =
      ∑ c ∈ hT.childrenFinset u x, sectorChildBranch hT u (hT.childrenFinset u x) c := by
  refine mem_sector_induce_eq hT (hT.self_mem_sectorFinset u x)
    (hT.isTree_induce_sectorFinset u x) ?_ ?_ ?_ (fun _ _ _ _ _ _ ↦ Iff.rfl)
  · intro y
    rw [hT.mem_childrenFinset_iff]
    constructor
    · intro hxy
      rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp hxy with h | h
      · exact h
      · exact absurd (hT.isAncestor_antisymm
          ((hT.mem_sectorFinset_iff).mp y.property) h.isAncestor).symm
          h.ne
    · exact fun h ↦ h.adj
  · intro c hc
    rw [hT.mem_childrenFinset_iff] at hc
    exact (hT.mem_sectorFinset_iff).mpr hc.isAncestor
  · intro c hc w
    rw [hT.mem_childrenFinset_iff] at hc
    constructor
    · rintro ⟨hw, hanc⟩
      have hmem := (isAncestor_induce_iff hT (hT.isTree_induce_sectorFinset u x)
        (hT.self_mem_sectorFinset u x) _ hw (mem_sectorFinset_of_uniquePath_sector hT hw)).mp hanc
      exact (sector_uniquePath_ancestor_iff hT hc hw).mp hmem
    · intro hw
      have hw_anc : hT.IsAncestor u c w := (hT.mem_sectorFinset_iff).mp hw
      have hwx : w ∈ hT.sectorFinset u x :=
        (hT.mem_sectorFinset_iff).mpr (hT.isAncestor_trans hc.isAncestor hw_anc)
      refine ⟨hwx, (isAncestor_induce_iff hT (hT.isTree_induce_sectorFinset u x)
        (hT.self_mem_sectorFinset u x) _ hwx (mem_sectorFinset_of_uniquePath_sector hT hwx)).mpr ?_⟩
      exact (sector_uniquePath_ancestor_iff hT hc hwx).mpr hw

private lemma gtsPathRootSubset_dp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} (hne : u ≠ v) :
    let x1 := (hT.uniquePath u v).getVert 1
    let C := (hT.childrenFinset u u).erase x1
    let Tu := T.induce (hT.gtsPathRootSubset u v : Set V)
    let hTu := hT.isTree_induce_gtsPathRootSubset hne
    let u0 : (hT.gtsPathRootSubset u v : Set V) := ⟨u, hT.self_mem_gtsPathRootSubset hne⟩
    Tu.rootedTreeFPoly u0 =
      (∏ c ∈ C, (T.induce (hT.sectorFinset u c : Set V)).rootedTreeSPoly
        ⟨c, hT.self_mem_sectorFinset u c⟩) ∧
    hTu.rootedTreeGPoly u0 = ∑ c ∈ C, sectorChildBranch hT u C c := by
  set x1 := (hT.uniquePath u v).getVert 1
  have hx1_ch : hT.IsChild u u x1 := isChild_uniquePath_getVert_one hT hne
  refine mem_sector_induce_eq hT (hT.self_mem_gtsPathRootSubset hne)
    (hT.isTree_induce_gtsPathRootSubset hne) ?_ ?_ ?_ (fun _ _ _ _ _ _ ↦ Iff.rfl)
  · intro y
    rw [Finset.mem_erase, hT.mem_childrenFinset_iff]
    constructor
    · intro huy
      have hy_ch : hT.IsChild u u y.val := by
        rw [hT.isChild_iff_adj_and_dist_eq]
        exact ⟨huy, by simp [dist_eq_one_iff_adj.mpr huy]⟩
      refine ⟨fun h ↦ ?_, hy_ch⟩
      have hy_not := y.property
      simp only [Finset.mem_coe, IsTree.gtsPathRootSubset_def, Finset.mem_sdiff,
        hT.mem_sectorFinset_iff] at hy_not
      exact hy_not.2 (h ▸ hT.isAncestor_refl u x1)
    · exact fun ⟨_, h⟩ ↦ h.adj
  · intro c hc
    rw [Finset.mem_erase, hT.mem_childrenFinset_iff] at hc
    rw [IsTree.gtsPathRootSubset_def, Finset.mem_sdiff, hT.mem_sectorFinset_iff]
    exact ⟨Finset.mem_univ c, fun hanc ↦ Set.disjoint_left.mp
      (hT.disjoint_sector_of_isChild_ne hx1_ch hc.2 hc.1.symm) hanc (hT.self_mem_sector u c)⟩
  · intro c hc w
    rw [Finset.mem_erase, hT.mem_childrenFinset_iff] at hc
    constructor
    · rintro ⟨hw, hanc⟩
      rw [hT.mem_sectorFinset_iff, hT.isAncestor_def]
      exact (isAncestor_induce_iff hT (hT.isTree_induce_gtsPathRootSubset hne)
        (hT.self_mem_gtsPathRootSubset hne) _ hw (uniquePath_mem_gtsPathRootSubset hT hw)).mp hanc
    · intro hw
      have hw_anc : hT.IsAncestor u c w := (hT.mem_sectorFinset_iff).mp hw
      have hdisj := hT.disjoint_sector_of_isChild_ne hx1_ch hc.2 hc.1.symm
      have hw_in : w ∈ hT.gtsPathRootSubset u v := by
        rw [IsTree.gtsPathRootSubset_def, Finset.mem_sdiff, hT.mem_sectorFinset_iff]
        exact ⟨Finset.mem_univ w, fun hanc ↦ Set.disjoint_left.mp hdisj hanc hw_anc⟩
      refine ⟨hw_in, (isAncestor_induce_iff hT (hT.isTree_induce_gtsPathRootSubset hne)
        (hT.self_mem_gtsPathRootSubset hne) _ hw_in
        (uniquePath_mem_gtsPathRootSubset hT hw_in)).mpr ?_⟩
      exact (hT.isAncestor_def u c w).mp hw_anc

private lemma gtsPathRootSubset_dp_split {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} (hne : u ≠ v) :
    let x1 := (hT.uniquePath u v).getVert 1
    let Tu := T.induce (hT.gtsPathRootSubset u v : Set V)
    let hTu := hT.isTree_induce_gtsPathRootSubset hne
    let u0 : (hT.gtsPathRootSubset u v : Set V) := ⟨u, hT.self_mem_gtsPathRootSubset hne⟩
    let Fu := Tu.rootedTreeFPoly u0
    let Gu := hTu.rootedTreeGPoly u0
    let T1 := T.induce (hT.sectorFinset u x1 : Set V)
    let hT1 := hT.isTree_induce_sectorFinset u x1
    let x10 : (hT.sectorFinset u x1 : Set V) := ⟨x1, hT.self_mem_sectorFinset u x1⟩
    let F1 := T1.rootedTreeFPoly x10
    let G1 := hT1.rootedTreeGPoly x10
    let S1 := T1.rootedTreeSPoly x10
    T.rootedTreeFPoly u = Fu * S1 ∧
    hT.rootedTreeGPoly u =
      (F1 + Polynomial.C (Polynomial.X : Polynomial ℤ) * G1) * Fu + Gu * S1 := by
  classical
  set x1 := (hT.uniquePath u v).getVert 1
  have hx1_ch : hT.IsChild u u x1 := isChild_uniquePath_getVert_one hT hne
  have hx1_mem : x1 ∈ hT.childrenFinset u u := (hT.mem_childrenFinset_iff).mpr hx1_ch
  set C := (hT.childrenFinset u u).erase x1
  have hTu_dp := gtsPathRootSubset_dp hT hne
  have hF_full : T.rootedTreeFPoly u =
      (∏ c ∈ C, (T.induce (hT.sectorFinset u c : Set V)).rootedTreeSPoly
        ⟨c, hT.self_mem_sectorFinset u c⟩) *
      (T.induce (hT.sectorFinset u x1 : Set V)).rootedTreeSPoly
        ⟨x1, hT.self_mem_sectorFinset u x1⟩ := by
    rw [hT.rootedTreeFPoly_eq_prod u, ← Finset.mul_prod_erase (hT.childrenFinset u u) _ hx1_mem,
      mul_comm]
  have hF_split : T.rootedTreeFPoly u =
      (T.induce (hT.gtsPathRootSubset u v : Set V)).rootedTreeFPoly
        ⟨u, hT.self_mem_gtsPathRootSubset hne⟩ *
      (T.induce (hT.sectorFinset u x1 : Set V)).rootedTreeSPoly
        ⟨x1, hT.self_mem_sectorFinset u x1⟩ := by
    rw [hF_full, hTu_dp.1]
  have hG_split : hT.rootedTreeGPoly u =
      ((T.induce (hT.sectorFinset u x1 : Set V)).rootedTreeFPoly
          ⟨x1, hT.self_mem_sectorFinset u x1⟩ +
        Polynomial.C (Polynomial.X : Polynomial ℤ) *
          (hT.isTree_induce_sectorFinset u x1).rootedTreeGPoly
            ⟨x1, hT.self_mem_sectorFinset u x1⟩) *
        (T.induce (hT.gtsPathRootSubset u v : Set V)).rootedTreeFPoly
          ⟨u, hT.self_mem_gtsPathRootSubset hne⟩ +
      (hT.isTree_induce_gtsPathRootSubset hne).rootedTreeGPoly
        ⟨u, hT.self_mem_gtsPathRootSubset hne⟩ *
      (T.induce (hT.sectorFinset u x1 : Set V)).rootedTreeSPoly
        ⟨x1, hT.self_mem_sectorFinset u x1⟩ := by
    rw [IsTree.rootedTreeGPoly_def]
    change (∑ c ∈ (hT.childrenFinset u u).attach,
      sectorChildBranch hT u (hT.childrenFinset u u) c.val) = _
    rw [Finset.sum_attach (hT.childrenFinset u u) (sectorChildBranch hT u (hT.childrenFinset u u)),
      ← Finset.add_sum_erase (hT.childrenFinset u u) _ hx1_mem]
    congr 1
    · dsimp only [sectorChildBranch]
      rw [hTu_dp.1]
    · rw [hTu_dp.2, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c hc ↦ ?_
      have hne_cx : c ≠ x1 := (Finset.mem_erase.mp hc).1
      have hmem_erase : x1 ∈ (hT.childrenFinset u u).erase c :=
        Finset.mem_erase.mpr ⟨hne_cx.symm, hx1_mem⟩
      dsimp only [sectorChildBranch]
      rw [mul_assoc]
      congr 1
      rw [← Finset.mul_prod_erase ((hT.childrenFinset u u).erase c) _ hmem_erase, mul_comm,
        Finset.erase_right_comm]
  exact ⟨hF_split, hG_split⟩

private lemma dist_uniquePath_getVert {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) {i : ℕ} (hi : i ≤ T.dist u v) :
    T.dist u ((hT.uniquePath u v).getVert i) = i ∧
      T.dist ((hT.uniquePath u v).getVert i) v = T.dist u v - i := by
  set p := hT.uniquePath u v
  set k := T.dist u v
  have hk_len : p.length = k := hT.uniquePath_length_eq_dist u v
  have hle_left : ∀ j ≤ k, T.dist u (p.getVert j) ≤ j := by
    intro j hj
    induction j with
    | zero => simp [p.getVert_zero]
    | succ j ih =>
      have hadj : T.Adj (p.getVert j) (p.getVert (j + 1)) :=
        p.adj_getVert_succ (by omega : j < p.length)
      have h1 : T.dist (p.getVert j) (p.getVert (j + 1)) = 1 := dist_eq_one_iff_adj.mpr hadj
      have htri := hT.connected.dist_triangle (u := u) (v := p.getVert j) (w := p.getVert (j + 1))
      have := ih (by omega)
      omega
  have hle_right : ∀ j ≤ k, T.dist (p.getVert (k - j)) v ≤ j := by
    intro j hj
    induction j with
    | zero =>
      have hpk : p.getVert k = v := by rw [← hk_len]; exact p.getVert_length
      simp [hpk]
    | succ j ih =>
      have hadj : T.Adj (p.getVert (k - (j + 1))) (p.getVert (k - j)) := by
        simpa [show k - (j + 1) + 1 = k - j by omega] using
          p.adj_getVert_succ (by omega : k - (j + 1) < p.length)
      have h1 : T.dist (p.getVert (k - (j + 1))) (p.getVert (k - j)) = 1 :=
        dist_eq_one_iff_adj.mpr hadj
      have htri := hT.connected.dist_triangle (u := p.getVert (k - (j + 1)))
        (v := p.getVert (k - j)) (w := v)
      have := ih (by omega)
      omega
  have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support (p.getVert_mem_support i)
  have hl := hle_left i hi
  have hr := hle_right (k - i) (Nat.sub_le k i)
  rw [show k - (k - i) = i by omega] at hr
  omega

private lemma uniquePath_getVert_inj {V : Type*} {T : SimpleGraph V} (hT : T.IsTree)
    (u v : V) {i j : ℕ} (hi : i ≤ T.dist u v) (hj : j ≤ T.dist u v)
    (h : (hT.uniquePath u v).getVert i = (hT.uniquePath u v).getVert j) : i = j := by
  classical
  set p := hT.uniquePath u v
  have hnodup : p.support.Nodup := (hT.uniquePath_isPath u v).support_nodup
  have hsupp_len : p.support.length = T.dist u v + 1 := by
    rw [Walk.length_support, hT.uniquePath_length_eq_dist]
  have hidx : ∀ {m : ℕ}, m ≤ T.dist u v → p.support.idxOf (p.getVert m) = m := fun {m} hm ↦ by
    have hm' : m < p.support.length := by omega
    have heq : p.getVert m = p.support[m] := by
      simpa [List.get_eq_getElem] using congrFun p.getVert_comp_val_eq_get_support ⟨m, hm'⟩
    rw [heq]
    exact List.Nodup.idxOf_getElem hnodup m hm'
  have := congrArg p.support.idxOf h
  rwa [hidx hi, hidx hj] at this

private lemma childrenFinset_eq_singleton_of_gts_internal {V : Type*} [Fintype V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (huv : hT.IsGenTreeShiftPair u v) {m : ℕ} (hm0 : 1 ≤ m) (hm_lt : m < T.dist u v) :
    hT.childrenFinset u ((hT.uniquePath u v).getVert m) =
      {(hT.uniquePath u v).getVert (m + 1)} := by
  classical
  have huv' := (hT.isGenTreeShiftPair_def u v).mp huv
  set p := hT.uniquePath u v
  set k := T.dist u v
  have hk_len : p.length = k := hT.uniquePath_length_eq_dist u v
  have hxm_ne_u : p.getVert m ≠ u := fun h ↦ by
    have := uniquePath_getVert_inj hT u v (by omega) (by omega) (h.trans p.getVert_zero.symm)
    omega
  have hxm_ne_v : p.getVert m ≠ v := fun h ↦ by
    have hpk : p.getVert k = v := by rw [← hk_len]; exact p.getVert_length
    have := uniquePath_getVert_inj hT u v (by omega) (by omega) (h.trans hpk.symm)
    omega
  have hdeg : T.degree (p.getVert m) = 2 :=
    huv'.2 (p.getVert m) (Walk.getVert_mem_support p m) hxm_ne_u hxm_ne_v
  have hadj1 : T.Adj (p.getVert m) (p.getVert (m - 1)) := by
    simpa [show m - 1 + 1 = m by omega] using
      (p.adj_getVert_succ (by omega : m - 1 < p.length)).symm
  have hadj2 : T.Adj (p.getVert m) (p.getVert (m + 1)) :=
    p.adj_getVert_succ (by omega : m < p.length)
  have hne12 : p.getVert (m - 1) ≠ p.getVert (m + 1) := fun h ↦ by
    have := uniquePath_getVert_inj hT u v (by omega) (by omega) h; omega
  have hnbr : T.neighborFinset (p.getVert m) = {p.getVert (m - 1), p.getVert (m + 1)} := by
    refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton, mem_neighborFinset] at hz ⊢
      rcases hz with rfl | rfl <;> assumption
    · rw [Finset.card_pair hne12, card_neighborFinset_eq_degree, hdeg]
  have hd_m1 : T.dist u (p.getVert (m - 1)) = m - 1 :=
    (dist_uniquePath_getVert hT u v (by omega : m - 1 ≤ k)).1
  have hd_m : T.dist u (p.getVert m) = m :=
    (dist_uniquePath_getVert hT u v (by omega : m ≤ k)).1
  have hd_m2 : T.dist u (p.getVert (m + 1)) = m + 1 :=
    (dist_uniquePath_getVert hT u v (by omega : m + 1 ≤ k)).1
  ext z
  rw [hT.mem_childrenFinset_iff, hT.isChild_iff_adj_and_dist_eq, Finset.mem_singleton]
  constructor
  · rintro ⟨hadj, hdist⟩
    have hz : z ∈ T.neighborFinset (p.getVert m) := (mem_neighborFinset _ _ _).mpr hadj
    rw [hnbr, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> first | omega | rfl
  · rintro rfl
    exact ⟨hadj2, by omega⟩

private lemma sector_vec_path_step {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (huv : hT.IsGenTreeShiftPair u v) {m : ℕ} (hm0 : 1 ≤ m) (hm_lt : m < T.dist u v) :
    let xm := (hT.uniquePath u v).getVert m
    let xm1 := (hT.uniquePath u v).getVert (m + 1)
    let vm : Fin 2 → Polynomial (Polynomial ℤ) := fun i ↦
      if i = 0 then (T.induce (hT.sectorFinset u xm : Set V)).rootedTreeFPoly
        ⟨xm, hT.self_mem_sectorFinset u xm⟩
      else (hT.isTree_induce_sectorFinset u xm).rootedTreeGPoly
        ⟨xm, hT.self_mem_sectorFinset u xm⟩
    let vm1 : Fin 2 → Polynomial (Polynomial ℤ) := fun i ↦
      if i = 0 then (T.induce (hT.sectorFinset u xm1 : Set V)).rootedTreeFPoly
        ⟨xm1, hT.self_mem_sectorFinset u xm1⟩
      else (hT.isTree_induce_sectorFinset u xm1).rootedTreeGPoly
        ⟨xm1, hT.self_mem_sectorFinset u xm1⟩
    vm = gtsTransferMatrix *ᵥ vm1 := by
  let xm := (hT.uniquePath u v).getVert m
  let xm1 := (hT.uniquePath u v).getVert (m + 1)
  have hch := childrenFinset_eq_singleton_of_gts_internal hT huv hm0 hm_lt
  obtain ⟨hF, hG⟩ := sector_rooted_dp_step hT u xm
  rw [hch] at hF hG
  simp only [Finset.prod_singleton, Finset.sum_singleton, Finset.erase_singleton,
    Finset.prod_empty, mul_one, sectorChildBranch] at hF hG
  have hS := (hT.isTree_induce_sectorFinset u xm1).rootedTreeSPoly_eq_add
    ⟨xm1, hT.self_mem_sectorFinset u xm1⟩
  dsimp only [xm, xm1] at hF hG hS
  funext i
  fin_cases i
  · dsimp only
    rw [hF, hS]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gtsTransferMatrix_def]
  · dsimp only
    rw [hG]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, gtsTransferMatrix_def]

private lemma sector_vec_path_pow {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (huv : hT.IsGenTreeShiftPair u v) (r m : ℕ) (hm0 : 1 ≤ m) (hmr : m + r = T.dist u v) :
    let xm := (hT.uniquePath u v).getVert m
    let vm : Fin 2 → Polynomial (Polynomial ℤ) := fun i ↦
      if i = 0 then (T.induce (hT.sectorFinset u xm : Set V)).rootedTreeFPoly
        ⟨xm, hT.self_mem_sectorFinset u xm⟩
      else (hT.isTree_induce_sectorFinset u xm).rootedTreeGPoly
        ⟨xm, hT.self_mem_sectorFinset u xm⟩
    let vv : Fin 2 → Polynomial (Polynomial ℤ) := fun i ↦
      if i = 0 then (T.induce (hT.sectorFinset u v : Set V)).rootedTreeFPoly
        ⟨v, hT.self_mem_sectorFinset u v⟩
      else (hT.isTree_induce_sectorFinset u v).rootedTreeGPoly
        ⟨v, hT.self_mem_sectorFinset u v⟩
    vm = (gtsTransferMatrix ^ r) *ᵥ vv := by
  induction r generalizing m with
  | zero =>
    have hmk : m = T.dist u v := by omega
    subst hmk
    have hpk : (hT.uniquePath u v).getVert (T.dist u v) = v := by
      rw [← hT.uniquePath_length_eq_dist u v]; exact (hT.uniquePath u v).getVert_length
    dsimp only; rw [pow_zero, Matrix.one_mulVec]
    generalize (hT.uniquePath u v).getVert (T.dist u v) = w at *
    subst hpk; rfl
  | succ r ih =>
    have hstep := sector_vec_path_step hT huv hm0 (by omega : m < T.dist u v)
    have hrec := ih (m + 1) (by omega) (by omega)
    dsimp only at hstep hrec ⊢
    rw [hstep, hrec, Matrix.mulVec_mulVec, ← pow_succ']

/-- Bilinear path-transfer representation of `T.qLaplacianGenPoly` for a `GTS` pair `(u, v)`:
$P_T(y) = v_u^{\mathsf{T}} (C M^{d_T(u, v) - 1}) v_v$. -/
theorem IsTree.qLaplacianGenPoly_eq_gts_bilinear {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (huv : hT.IsGenTreeShiftPair u v) :
    let Tu := T.induce (hT.gtsPathRootSubset u v : Set V)
    let Tv := T.induce (hT.sectorFinset u v : Set V)
    let u0 : (hT.gtsPathRootSubset u v : Set V) :=
      ⟨u, hT.self_mem_gtsPathRootSubset ((hT.isGenTreeShiftPair_def u v).mp huv).1⟩
    let v0 : (hT.sectorFinset u v : Set V) := ⟨v, hT.self_mem_sectorFinset u v⟩
    let B := gtsBilinearMatrix * gtsTransferMatrix ^ (T.dist u v - 1)
    let vu : Fin 2 → Polynomial (Polynomial ℤ) := fun i ↦
      if i = 0 then Tu.rootedTreeFPoly u0
      else (hT.isTree_induce_gtsPathRootSubset
        ((hT.isGenTreeShiftPair_def u v).mp huv).1).rootedTreeGPoly u0
    let vv : Fin 2 → Polynomial (Polynomial ℤ) := fun i ↦
      if i = 0 then Tv.rootedTreeFPoly v0
      else (hT.isTree_induce_sectorFinset u v).rootedTreeGPoly v0
    T.qLaplacianGenPoly = vu ⬝ᵥ (B *ᵥ vv) := by
  have hne : u ≠ v := ((hT.isGenTreeShiftPair_def u v).mp huv).1
  have hk_pos : 1 ≤ T.dist u v := hT.connected.pos_dist_of_ne hne
  obtain ⟨hF, hG⟩ := gtsPathRootSubset_dp_split hT hne
  have hpow := sector_vec_path_pow hT huv (T.dist u v - 1) 1 le_rfl (by omega)
  set x1 := (hT.uniquePath u v).getVert 1
  set F1 := (T.induce (hT.sectorFinset u x1 : Set V)).rootedTreeFPoly
    ⟨x1, hT.self_mem_sectorFinset u x1⟩
  set G1 := (hT.isTree_induce_sectorFinset u x1).rootedTreeGPoly
    ⟨x1, hT.self_mem_sectorFinset u x1⟩
  have hS1 := (hT.isTree_induce_sectorFinset u x1).rootedTreeSPoly_eq_add
    ⟨x1, hT.self_mem_sectorFinset u x1⟩
  have hPT : T.qLaplacianGenPoly =
      (1 - Polynomial.C (Polynomial.X : Polynomial ℤ)) * T.rootedTreeFPoly u +
        (Polynomial.C (Polynomial.X : Polynomial ℤ) * Polynomial.X) * hT.rootedTreeGPoly u := by
    rw [T.qLaplacianGenPoly_eq_rootedTreeSPoly_sub u, hT.rootedTreeSPoly_eq_add u]
    ring
  have hvec_C :
      let vu : Fin 2 → Polynomial (Polynomial ℤ) := fun i ↦
        if i = 0 then (T.induce (hT.gtsPathRootSubset u v : Set V)).rootedTreeFPoly
          ⟨u, hT.self_mem_gtsPathRootSubset hne⟩
        else (hT.isTree_induce_gtsPathRootSubset hne).rootedTreeGPoly
          ⟨u, hT.self_mem_gtsPathRootSubset hne⟩
      let v1 : Fin 2 → Polynomial (Polynomial ℤ) := fun i ↦ if i = 0 then F1 else G1
      T.qLaplacianGenPoly = vu ⬝ᵥ (gtsBilinearMatrix *ᵥ v1) := by
    dsimp only
    rw [hPT, hF, hG, hS1]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ↓reduceIte, Fin.isValue,
      one_ne_zero, gtsBilinearMatrix_def, Matrix.of_apply]
    ring
  dsimp only at hpow hvec_C ⊢
  rw [hvec_C, hpow, Matrix.mulVec_mulVec]

end BilinearRepresentation

/-! ### 3. Difference Formula Under `GTS` -/

section GTSDifference

private lemma gts_internal_adj_iff {V : Type*} {T : SimpleGraph V}
    (hT : T.IsTree) {u v x : V} (hne : u ≠ v) (hx : x ∈ (hT.uniquePath u v).support)
    (hxu : x ≠ u) (hxv : x ≠ v) (y : V) :
    (hT.genTreeShift u v).Adj x y ↔ T.Adj x y := by
  have hx_not_S : x ∉ T.neighborSet v \ {hT.treeParent u v} := by
    rintro ⟨hvx, hpar⟩
    apply hpar
    refine Set.mem_singleton_iff.mpr ?_
    symm
    rw [hT.treeParent_eq_iff hne.symm, hT.isChild_iff_adj_and_dist_eq]
    have hsum := hT.dist_add_dist_eq_of_mem_uniquePath_support hx
    have h1 : T.dist x v = 1 := dist_eq_one_iff_adj.mpr hvx.symm
    exact ⟨hvx.symm, by omega⟩
  rw [hT.genTreeShift_adj]
  simp only [hxu, hxv, false_and, false_or]
  constructor
  · rintro (⟨hxy, _⟩ | ⟨_, hS, _⟩)
    · exact hxy
    · exact absurd hS hx_not_S
  · exact fun hxy ↦ Or.inl ⟨hxy, fun h ↦ hx_not_S h.2.1⟩

private lemma gts_uniquePath_preserve {V : Type*} [Fintype V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree) {u v : V} (huv : hT.IsGenTreeShiftPair u v)
    [DecidableRel (hT.genTreeShift u v).Adj] :
    let hT' := hT.isTree_genTreeShift u v
    (hT'.uniquePath u v).support = (hT.uniquePath u v).support ∧
      (hT.genTreeShift u v).dist u v = T.dist u v ∧
      (hT'.uniquePath u v).getVert 1 = (hT.uniquePath u v).getVert 1 ∧
      hT'.IsGenTreeShiftPair u v := by
  have huv' := (hT.isGenTreeShiftPair_def u v).mp huv
  set T' := hT.genTreeShift u v
  set hT' := hT.isTree_genTreeShift u v
  set p := hT.uniquePath u v
  set k := T.dist u v
  have hk_len : p.length = k := hT.uniquePath_length_eq_dist u v
  have hk_pos : 0 < k := hT.connected.pos_dist_of_ne huv'.1
  have hpk : p.getVert k = v := by rw [← hk_len]; exact p.getVert_length
  have hnodup : p.support.Nodup := (hT.uniquePath_isPath u v).support_nodup
  have hadj : ∀ i < p.length, T'.Adj (p.getVert i) (p.getVert (i + 1)) := fun i hi ↦ by
    have hTadj : T.Adj (p.getVert i) (p.getVert (i + 1)) := p.adj_getVert_succ hi
    have hi_lt : i < k := by omega
    have hxi_ne_v : p.getVert i ≠ v := fun h ↦ by
      have := uniquePath_getVert_inj hT u v (by omega) (by omega) (h.trans hpk.symm); omega
    by_cases hi1 : i + 1 = k
    · have hik1 : i = k - 1 := by omega
      have hpar : hT.treeParent u v = p.getVert i := by
        rw [hT.treeParent_eq_iff huv'.1.symm, hT.isChild_iff_adj_and_dist_eq]
        have hd : T.dist u (p.getVert i) = i :=
          (dist_uniquePath_getVert hT u v (by omega : i ≤ k)).1
        have hk_def : T.dist u v = k := rfl
        exact ⟨by simpa [hi1, hpk] using hTadj, by omega⟩
      have hlast : p.getVert (i + 1) = v := by rw [hi1, hpk]
      rw [hlast, ← hpar, T'.adj_comm, ← mem_neighborSet, hT.genTreeShift_neighborSet_v huv'.1]
      exact Set.mem_singleton _
    · have hxi1_ne_v : p.getVert (i + 1) ≠ v := fun h ↦ by
        have := uniquePath_getVert_inj hT u v (by omega) (by omega) (h.trans hpk.symm); omega
      exact (hT.genTreeShift_adj u v _ _).mpr (Or.inl ⟨hTadj, fun h ↦ h.elim
        (fun h1 ↦ hxi_ne_v h1.1) (fun h2 ↦ hxi1_ne_v h2.1)⟩)
  let q := walkLift p hadj
  have hq_path : q.IsPath := by
    rw [Walk.isPath_def, support_walkLift]
    exact hnodup
  have hq_eq : hT'.uniquePath u v = q := (hT'.uniquePath_eq_of_isPath hq_path).symm
  have hsupp : (hT'.uniquePath u v).support = p.support := by
    rw [hq_eq, support_walkLift]
  have hdist : T'.dist u v = k := by
    rw [← hT'.uniquePath_length_eq_dist u v, hq_eq]
    have hlen_q : q.support.length = q.length + 1 := Walk.length_support q
    have hlen_p : p.support.length = p.length + 1 := Walk.length_support p
    rw [support_walkLift] at hlen_q
    omega
  have hgv : (hT'.uniquePath u v).getVert 1 = p.getVert 1 := by
    rw [hq_eq, getVert_walkLift]
  refine ⟨hsupp, hdist, hgv, ?_⟩
  convert (hT'.isGenTreeShiftPair_def u v).mpr ⟨huv'.1, fun x hx hxu hxv ↦ ?_⟩
  rw [hsupp] at hx
  have hdeg : T.degree x = 2 := huv'.2 x hx hxu hxv
  rw [← card_neighborFinset_eq_degree] at hdeg ⊢
  have hnbr_eq : T'.neighborFinset x = T.neighborFinset x := by
    ext y
    simp only [mem_neighborFinset]
    exact gts_internal_adj_iff hT huv'.1 hx hxu hxv y
  rw [hnbr_eq, hdeg]

private lemma genTreeShift_sectorFinset_right_subsingleton {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} (hT : T.IsTree) {u v : V} (hne : u ≠ v) :
    Subsingleton ((hT.isTree_genTreeShift u v).sectorFinset u v : Set V) := by
  set T' := hT.genTreeShift u v
  set hT' := hT.isTree_genTreeShift u v
  have hv_leaf : T'.IsLeaf v := hT.isLeaf_genTreeShift_right hne
  refine ⟨fun a b ↦ Subtype.ext ?_⟩
  have h_eq : ∀ w : (hT'.sectorFinset u v : Set V), w.val = v := fun w ↦ by
    by_contra hwv
    have hw_sec : w.val ∈ hT'.sector u v := by
      rw [← hT'.coe_sectorFinset]
      exact w.property
    obtain ⟨c, ⟨hc, -⟩, -⟩ :=
      (hT'.mem_sector_ne_iff_existsUnique_child (o := u) (u := v) (v := w.val)).mp ⟨hw_sec, hwv⟩
    have hpc := hT'.isChild_treeParent hne.symm
    have hce : c = hT'.treeParent u v := hv_leaf.eq_of_adj hc.adj hpc.adj.symm
    have h1 := (hT'.isChild_iff_adj_and_dist_eq.mp hc).2
    have h2 := (hT'.isChild_iff_adj_and_dist_eq.mp hpc).2
    rw [hce] at h1
    omega
  exact (h_eq a).trans (h_eq b).symm

private lemma gts_child_sectors_preserved {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v c : V}
    (huv : hT.IsGenTreeShiftPair u v)
    (hc : c ∈ (hT.childrenFinset u u).erase ((hT.uniquePath u v).getVert 1) ∪
      hT.childrenFinset u v) :
    (u ∉ hT.sectorFinset u c ∧ v ∉ hT.sectorFinset u c) ∧
      (∀ a b : V, a ∈ hT.sectorFinset u c → b ∈ hT.sectorFinset u c →
        ((hT.genTreeShift u v).Adj a b ↔ T.Adj a b)) ∧
      (∀ w : V, (hT.isTree_genTreeShift u v).IsAncestor u c w ↔ hT.IsAncestor u c w) := by
  have hne : u ≠ v := ((hT.isGenTreeShiftPair_def u v).mp huv).1
  set x1 := (hT.uniquePath u v).getVert 1
  have hx1_ch : hT.IsChild u u x1 := isChild_uniquePath_getVert_one hT hne
  have hc_ch : hT.IsChild u u c ∨ hT.IsChild u v c := by
    rw [Finset.mem_union, Finset.mem_erase, hT.mem_childrenFinset_iff, hT.mem_childrenFinset_iff]
      at hc
    exact hc.imp And.right id
  have hcu : c ≠ u := by
    rcases hc_ch with h | h
    · exact h.ne.symm
    · exact h.ne_root
  have hu_not : u ∉ hT.sectorFinset u c := by
    rw [hT.mem_sectorFinset_iff, hT.isAncestor_root_iff]
    exact hcu
  have hv_not : v ∉ hT.sectorFinset u c := by
    rw [Finset.mem_union, Finset.mem_erase, hT.mem_childrenFinset_iff, hT.mem_childrenFinset_iff]
      at hc
    rcases hc with ⟨hcx1, hcu_ch⟩ | hcv_ch
    · rw [hT.mem_sectorFinset_iff]
      have hv_x1 : hT.IsAncestor u x1 v := by
        rw [hT.isAncestor_def]
        exact Walk.getVert_mem_support _ 1
      have hdisj := hT.disjoint_sector_of_isChild_ne hx1_ch hcu_ch hcx1.symm
      exact fun hv_c ↦ Set.disjoint_left.mp hdisj hv_x1 hv_c
    · rw [hT.mem_sectorFinset_iff]
      exact hT.notMem_sector_of_isChild hcv_ch
  have hadj_sec : ∀ a b : V, a ∈ hT.sectorFinset u c → b ∈ hT.sectorFinset u c →
      ((hT.genTreeShift u v).Adj a b ↔ T.Adj a b) := fun a b ha hb ↦ by
    have hau : a ≠ u := fun h ↦ hu_not (h ▸ ha)
    have hav : a ≠ v := fun h ↦ hv_not (h ▸ ha)
    have hbu : b ≠ u := fun h ↦ hu_not (h ▸ hb)
    have hbv : b ≠ v := fun h ↦ hv_not (h ▸ hb)
    rw [hT.genTreeShift_adj]
    simp [hau, hav, hbu, hbv]
  set T' := hT.genTreeShift u v
  set hT' := hT.isTree_genTreeShift u v
  have hT'uc : T'.Adj u c := by
    rw [← mem_neighborSet, hT.genTreeShift_neighborSet_u hne]
    rcases hc_ch with h | h
    · exact Or.inl h.adj
    · refine Or.inr ⟨h.adj, fun hpar ↦ ?_⟩
      have h1 := (hT.isChild_iff_adj_and_dist_eq.mp h).2
      have h2 := (hT.isChild_iff_adj_and_dist_eq.mp (hT.isChild_treeParent hne.symm)).2
      rw [hpar] at h1
      omega
  have hanc_iff : ∀ w : V, hT'.IsAncestor u c w ↔ hT.IsAncestor u c w := fun w ↦ by
    constructor
    · intro hanc
      rw [hT'.isAncestor_def] at hanc
      have hsub := hT'.uniquePath_append_of_mem_support hanc
      have huc_path : hT'.uniquePath u c = Walk.cons hT'uc .nil :=
        (hT'.uniquePath_eq_of_isPath (by simp [Walk.isPath_def, hcu.symm])).symm
      have hu_not_cw : u ∉ (hT'.uniquePath c w).support := by
        intro hu_mem
        have hnodup := (hT'.uniquePath_isPath u w).support_nodup
        have hcons : hT'.uniquePath u w = Walk.cons hT'uc (hT'.uniquePath c w) := by
          rw [← hsub, huc_path]; rfl
        rw [hcons, Walk.support_cons, List.nodup_cons] at hnodup
        exact hnodup.1 hu_mem
      suffices ∀ {a b : V} (q : T'.Walk a b),
          a ∈ hT.sectorFinset u c → u ∉ q.support → b ∈ hT.sectorFinset u c from
        (hT.mem_sectorFinset_iff).mp (this (hT'.uniquePath c w) (hT.self_mem_sectorFinset u c)
          hu_not_cw)
      intro a b q ha huq
      induction q with
      | nil => exact ha
      | @cons a y b hay q ih =>
        apply ih _ (fun h ↦ huq (List.mem_cons_of_mem _ h))
        by_contra hy_not
        have hau : a ≠ u := fun h ↦ hu_not (h ▸ ha)
        have hav : a ≠ v := fun h ↦ hv_not (h ▸ ha)
        have hyu : y ≠ u := fun h ↦ huq (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
        have hTay : T.Adj a y := by
          rw [hT.genTreeShift_adj] at hay
          rcases hay with ⟨h1, _⟩ | ⟨h2, _⟩ | ⟨h3, _⟩
          · exact h1
          · exact absurd h2 hau
          · exact absurd h3 hyu
        have hstep : a = c ∧ y = hT.treeParent u c := by
          rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp hTay with hch | hpar
          · exact absurd ((hT.mem_sectorFinset_iff).mpr (hT.isAncestor_trans
              ((hT.mem_sectorFinset_iff).mp ha) hch.isAncestor)) hy_not
          · have hpar_eq : y = hT.treeParent u a :=
              ((hT.treeParent_eq_iff hpar.ne_root).mpr hpar).symm
            rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent hpar.ne_root).mp
                ((hT.mem_sectorFinset_iff).mp ha) with rfl | hanc_p
            · exact ⟨rfl, hpar_eq⟩
            · exact absurd ((hT.mem_sectorFinset_iff).mpr (hpar_eq ▸ hanc_p)) hy_not
        obtain ⟨hac, hy_eq⟩ := hstep
        subst hac
        rw [hy_eq] at hay hyu
        rcases hc_ch with h | h
        · exact hyu (hT.isAncestor_treeParent_of_isChild h)
        · have hy_v : hT.treeParent u a = v := hT.isAncestor_treeParent_of_isChild h
          rw [hy_v, T'.adj_comm, ← mem_neighborSet, hT.genTreeShift_neighborSet_v hne,
            Set.mem_singleton_iff] at hay
          have h1 := (hT.isChild_iff_adj_and_dist_eq.mp h).2
          have h2 := (hT.isChild_iff_adj_and_dist_eq.mp (hT.isChild_treeParent hne.symm)).2
          rw [hay] at h1
          omega
    · intro hanc
      have hw_sec : w ∈ hT.sectorFinset u c := (hT.mem_sectorFinset_iff).mpr hanc
      have hsupp_sec := mem_sectorFinset_of_uniquePath_sector hT hw_sec
      have hadj_walk : ∀ i < (hT.uniquePath c w).length,
          T'.Adj ((hT.uniquePath c w).getVert i) ((hT.uniquePath c w).getVert (i + 1)) := by
        intro i hi
        have hTi := (hT.uniquePath c w).adj_getVert_succ hi
        exact (hadj_sec _ _ (hsupp_sec _ (Walk.getVert_mem_support _ i))
          (hsupp_sec _ (Walk.getVert_mem_support _ (i + 1)))).mpr hTi
      let qw := Walk.cons hT'uc (walkLift (hT.uniquePath c w) hadj_walk)
      have hqw_path : qw.IsPath := by
        rw [Walk.isPath_def, Walk.support_cons, List.nodup_cons]
        refine ⟨?_, ?_⟩
        · rw [support_walkLift]
          exact fun hu_mem ↦ hu_not (hsupp_sec u hu_mem)
        · rw [support_walkLift]
          exact (hT.uniquePath_isPath c w).support_nodup
      have hqw_eq : hT'.uniquePath u w = qw := (hT'.uniquePath_eq_of_isPath hqw_path).symm
      rw [hT'.isAncestor_def, hqw_eq, Walk.support_cons]
      exact List.mem_cons_of_mem _ (by rw [support_walkLift]; exact Walk.start_mem_support _)
  exact ⟨⟨hu_not, hv_not⟩, hadj_sec, hanc_iff⟩

private lemma gts_genTreeShift_pathRootSubset_dp {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (huv : hT.IsGenTreeShiftPair u v) [DecidableRel (hT.genTreeShift u v).Adj] :
    let hne := ((hT.isGenTreeShiftPair_def u v).mp huv).1
    let T' := hT.genTreeShift u v
    let hT' := hT.isTree_genTreeShift u v
    let Tu := T.induce (hT.gtsPathRootSubset u v : Set V)
    let hTu := hT.isTree_induce_gtsPathRootSubset hne
    let u0 : (hT.gtsPathRootSubset u v : Set V) := ⟨u, hT.self_mem_gtsPathRootSubset hne⟩
    let Tv := T.induce (hT.sectorFinset u v : Set V)
    let hTv := hT.isTree_induce_sectorFinset u v
    let v0 : (hT.sectorFinset u v : Set V) := ⟨v, hT.self_mem_sectorFinset u v⟩
    let T'u := T'.induce (hT'.gtsPathRootSubset u v : Set V)
    let hT'u := hT'.isTree_induce_gtsPathRootSubset hne
    let u0' : (hT'.gtsPathRootSubset u v : Set V) := ⟨u, hT'.self_mem_gtsPathRootSubset hne⟩
    T'u.rootedTreeFPoly u0' = Tu.rootedTreeFPoly u0 * Tv.rootedTreeFPoly v0 ∧
    hT'u.rootedTreeGPoly u0' =
      hTu.rootedTreeGPoly u0 * Tv.rootedTreeFPoly v0 +
        Tu.rootedTreeFPoly u0 * hTv.rootedTreeGPoly v0 := by
  have hne : u ≠ v := ((hT.isGenTreeShiftPair_def u v).mp huv).1
  let T' := hT.genTreeShift u v
  let hT' := hT.isTree_genTreeShift u v
  obtain ⟨_, _, hgv, _⟩ := gts_uniquePath_preserve hT huv
  set x1 := (hT.uniquePath u v).getVert 1
  set C1 := (hT.childrenFinset u u).erase x1
  set C2 := hT.childrenFinset u v
  set C' := C1 ∪ C2
  have hdisj_C : Disjoint C1 C2 := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rw [Finset.mem_erase, hT.mem_childrenFinset_iff] at hc1
    rw [hT.mem_childrenFinset_iff] at hc2
    have h1 := (hT.isChild_iff_adj_and_dist_eq.mp hc1.2).2
    have h2 := (hT.isChild_iff_adj_and_dist_eq.mp hc2).2
    have := hT.connected.pos_dist_of_ne hne
    rw [dist_self, zero_add] at h1
    omega
  have hS_eq : ∀ z : V, z ∈ T.neighborSet v \ {hT.treeParent u v} ↔ z ∈ C2 := fun z ↦ by
    rw [Set.mem_sdiff, mem_neighborSet, Set.mem_singleton_iff, hT.mem_childrenFinset_iff,
      hT.isChild_iff_adj_and_dist_eq]
    constructor
    · rintro ⟨hvz, hpar⟩
      rcases (hT.adj_iff_isChild_or_isChild (o := u)).mp hvz with h | h
      · exact ⟨hvz, (hT.isChild_iff_adj_and_dist_eq.mp h).2⟩
      · exact absurd ((hT.treeParent_eq_iff hne.symm).mpr h).symm hpar
    · rintro ⟨hvz, hdist⟩
      refine ⟨hvz, fun hpar ↦ ?_⟩
      have h2 := (hT.isChild_iff_adj_and_dist_eq.mp (hT.isChild_treeParent hne.symm)).2
      rw [← hpar] at h2
      omega
  have hx1_not_C2 : x1 ∉ C2 := fun hx ↦ by
    rw [hT.mem_childrenFinset_iff] at hx
    have h1 := (hT.isChild_iff_adj_and_dist_eq.mp (isChild_uniquePath_getVert_one hT hne)).2
    have h2 := (hT.isChild_iff_adj_and_dist_eq.mp hx).2
    have := hT.connected.pos_dist_of_ne hne
    dsimp only [x1] at h2
    rw [dist_self, zero_add] at h1
    omega
  have hT'ux1 : T'.Adj u x1 := by
    rw [← mem_neighborSet, hT.genTreeShift_neighborSet_u hne]
    exact Or.inl (isChild_uniquePath_getVert_one hT hne).adj
  have hx1_ch' : hT'.IsChild u u x1 := by
    rw [hT'.isChild_iff_adj_and_dist_eq]
    exact ⟨hT'ux1, by rw [dist_eq_one_iff_adj.mpr hT'ux1, dist_self]⟩
  have hT'u_dp := mem_sector_induce_eq hT (u := u) (hT'.self_mem_gtsPathRootSubset hne)
    (hT'.isTree_induce_gtsPathRootSubset hne) (H := T') (C := C') ?_ ?_ ?_ ?_
  · have hTu_dp := gtsPathRootSubset_dp hT hne
    have hTv_dp := sector_rooted_dp_step hT u v
    dsimp only [sectorChildBranch, T', hT'] at hT'u_dp hTu_dp hTv_dp ⊢
    constructor
    · rw [hT'u_dp.1, Finset.prod_union hdisj_C]
      dsimp only [C1, C2, x1]
      rw [hTu_dp.1, hTv_dp.1]
    · rw [hT'u_dp.2, Finset.sum_union hdisj_C, hTu_dp.1, hTu_dp.2, hTv_dp.1, hTv_dp.2,
        Finset.sum_mul, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr (by rfl) fun c hc ↦ ?_
        have hnc : c ∉ C2 := Finset.disjoint_left.mp hdisj_C hc
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hnc,
          Finset.prod_union (Finset.disjoint_of_subset_left (Finset.erase_subset c C1) hdisj_C)]
        ring
      · refine Finset.sum_congr (by rfl) fun c hc ↦ ?_
        have hnc : c ∉ C1 := Finset.disjoint_right.mp hdisj_C hc
        rw [Finset.erase_union_distrib, Finset.erase_eq_of_notMem hnc,
          Finset.prod_union (Finset.disjoint_of_subset_right (Finset.erase_subset c C2) hdisj_C)]
        ring
  · intro y
    have hy_ne_x1 : y.val ≠ x1 := fun h ↦ by
      have hy_not := y.property
      simp only [Finset.mem_coe, IsTree.gtsPathRootSubset_def, Finset.mem_sdiff,
        hT'.mem_sectorFinset_iff, hgv] at hy_not
      exact hy_not.2 (h ▸ hT'.isAncestor_refl u x1)
    rw [← mem_neighborSet, hT.genTreeShift_neighborSet_u hne, Set.mem_union,
      mem_neighborSet, ← mem_neighborFinset, ← hT.childrenFinset_root_eq_neighborFinset, hS_eq,
      Finset.mem_union, Finset.mem_erase]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ Or.inl ⟨hy_ne_x1, h1⟩) Or.inr,
      fun h ↦ h.elim (fun h1 ↦ Or.inl h1.2) Or.inr⟩
  · intro c hc
    rw [IsTree.gtsPathRootSubset_def, Finset.mem_sdiff, hT'.mem_sectorFinset_iff, hgv]
    refine ⟨Finset.mem_univ c, fun hanc ↦ ?_⟩
    have hc_ne : c ≠ x1 := by
      rw [Finset.mem_union, Finset.mem_erase] at hc
      exact hc.elim And.left fun h heq ↦ hx1_not_C2 (heq ▸ h)
    have hT'uc : T'.Adj u c := by
      rw [← mem_neighborSet, hT.genTreeShift_neighborSet_u hne, Set.mem_union,
        mem_neighborSet, ← mem_neighborFinset, ← hT.childrenFinset_root_eq_neighborFinset, hS_eq]
      rw [Finset.mem_union, Finset.mem_erase] at hc
      exact hc.imp And.right id
    rw [hT'.isAncestor_iff_dist_add_dist_eq] at hanc
    have hdx : T'.dist u x1 = 1 := dist_eq_one_iff_adj.mpr hT'ux1
    have hdc : T'.dist u c = 1 := dist_eq_one_iff_adj.mpr hT'uc
    dsimp only [T'] at hdx hdc hanc
    have hxc : T'.dist x1 c = 0 := by dsimp only [T']; omega
    rw [hT'.connected.dist_eq_zero_iff] at hxc
    exact hc_ne hxc.symm
  · intro c hc w
    have hc_prop := gts_child_sectors_preserved hT huv hc
    set hSu' := hT'.isTree_induce_gtsPathRootSubset hne
    have hT'uc : T'.Adj u c := by
      rw [← mem_neighborSet, hT.genTreeShift_neighborSet_u hne, Set.mem_union,
        mem_neighborSet, ← mem_neighborFinset, ← hT.childrenFinset_root_eq_neighborFinset, hS_eq]
      rw [Finset.mem_union, Finset.mem_erase] at hc
      exact hc.imp And.right id
    have hc_ch' : hT'.IsChild u u c := by
      rw [hT'.isChild_iff_adj_and_dist_eq]
      exact ⟨hT'uc, by rw [dist_eq_one_iff_adj.mpr hT'uc, dist_self]⟩
    have hc_ne_x1 : c ≠ x1 := by
      rw [Finset.mem_union, Finset.mem_erase] at hc
      exact hc.elim And.left fun h heq ↦ hx1_not_C2 (heq ▸ h)
    constructor
    · rintro ⟨hw, hanc⟩
      have hanc' : hT'.IsAncestor u c w := by
        rw [hT'.isAncestor_def]
        exact (isAncestor_induce_iff hT' hSu' (hT'.self_mem_gtsPathRootSubset hne) _ hw
          (uniquePath_mem_gtsPathRootSubset hT' hw)).mp hanc
      exact (hT.mem_sectorFinset_iff).mpr ((hc_prop.2.2 w).mp hanc')
    · intro hw
      have hw_anc : hT'.IsAncestor u c w :=
        (hc_prop.2.2 w).mpr ((hT.mem_sectorFinset_iff).mp hw)
      have hdisj' := hT'.disjoint_sector_of_isChild_ne hx1_ch' hc_ch' hc_ne_x1.symm
      have hw_in : w ∈ hT'.gtsPathRootSubset u v := by
        rw [IsTree.gtsPathRootSubset_def, Finset.mem_sdiff, hT'.mem_sectorFinset_iff, hgv]
        exact ⟨Finset.mem_univ w, fun hanc ↦ Set.disjoint_left.mp hdisj' hanc hw_anc⟩
      refine ⟨hw_in, (isAncestor_induce_iff hT' hSu' (hT'.self_mem_gtsPathRootSubset hne) _ hw_in
        (uniquePath_mem_gtsPathRootSubset hT' hw_in)).mpr ?_⟩
      exact (hT'.isAncestor_def u c w).mp hw_anc
  · intro c hc a b ha hb
    exact (gts_child_sectors_preserved hT huv hc).2.1 a b ha hb

/-- Exact generating polynomial difference under a single generalized tree shift:
$P_T(y) - P_{\mathrm{GTS}(T; u, v)}(y) = (C M^{d_T(u, v) - 1})_{1,1} \, G_u \, G_v$. -/
theorem IsTree.qLaplacianGenPoly_sub_genTreeShift_eq {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (huv : hT.IsGenTreeShiftPair u v) [DecidableRel (hT.genTreeShift u v).Adj] :
    let u0 : (hT.gtsPathRootSubset u v : Set V) :=
      ⟨u, hT.self_mem_gtsPathRootSubset ((hT.isGenTreeShiftPair_def u v).mp huv).1⟩
    let v0 : (hT.sectorFinset u v : Set V) := ⟨v, hT.self_mem_sectorFinset u v⟩
    let B := gtsBilinearMatrix * gtsTransferMatrix ^ (T.dist u v - 1)
    let Gu := (hT.isTree_induce_gtsPathRootSubset
      ((hT.isGenTreeShiftPair_def u v).mp huv).1).rootedTreeGPoly u0
    let Gv := (hT.isTree_induce_sectorFinset u v).rootedTreeGPoly v0
    T.qLaplacianGenPoly - (hT.genTreeShift u v).qLaplacianGenPoly = B 1 1 * Gu * Gv := by
  have hne : u ≠ v := ((hT.isGenTreeShiftPair_def u v).mp huv).1
  obtain ⟨_, hdist, _, huv'⟩ := gts_uniquePath_preserve hT huv
  have hPT := hT.qLaplacianGenPoly_eq_gts_bilinear huv
  have hPT' := (hT.isTree_genTreeShift u v).qLaplacianGenPoly_eq_gts_bilinear huv'
  obtain ⟨hFu', hGu'⟩ := gts_genTreeShift_pathRootSubset_dp hT huv
  have : Subsingleton ((hT.isTree_genTreeShift u v).sectorFinset u v : Set V) :=
    genTreeShift_sectorFinset_right_subsingleton hT hne
  have hFv' : ((hT.genTreeShift u v).induce
      ((hT.isTree_genTreeShift u v).sectorFinset u v : Set V)).rootedTreeFPoly
      ⟨v, (hT.isTree_genTreeShift u v).self_mem_sectorFinset u v⟩ = 1 :=
    rootedTreeFPoly_subsingleton _ _
  have hGv' : ((hT.isTree_genTreeShift u v).isTree_induce_sectorFinset u v).rootedTreeGPoly
      ⟨v, (hT.isTree_genTreeShift u v).self_mem_sectorFinset u v⟩ = 0 :=
    IsTree.rootedTreeGPoly_subsingleton _ _
  have hsymm : (gtsBilinearMatrix * gtsTransferMatrix ^ (T.dist u v - 1)).IsSymm :=
    (gtsBilinearMatrix_mul_transferMatrix_pow (T.dist u v - 1)).2.1
  have hB01 : (gtsBilinearMatrix * gtsTransferMatrix ^ (T.dist u v - 1)) 1 0 =
      (gtsBilinearMatrix * gtsTransferMatrix ^ (T.dist u v - 1)) 0 1 := by
    simpa using congrArg (fun M ↦ M 0 1) hsymm.eq
  dsimp only at hPT hPT' hFu' hGu' ⊢
  rw [hPT, hPT', hdist, hFu', hGu', hFv', hGv']
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, ↓reduceIte, Fin.isValue,
    one_ne_zero, mul_zero, add_zero, hB01]
  ring

end GTSDifference

/-! ### 4. Monotonicity Along `GTS` and `GTS_n` -/

section Monotonicity

private lemma eval_sq_le_of_coeff_le {P Q : Polynomial ℤ} (h : ∀ d : ℕ, P.coeff d ≤ Q.coeff d)
    (q : ℝ) :
    Polynomial.eval (q ^ 2) (P.map (Int.castRingHom ℝ)) ≤
      Polynomial.eval (q ^ 2) (Q.map (Int.castRingHom ℝ)) := by
  rw [← sub_nonneg, ← Polynomial.eval_sub, ← Polynomial.map_sub, Polynomial.eval_eq_sum_range]
  refine Finset.sum_nonneg fun d _ ↦ mul_nonneg ?_ (pow_nonneg (sq_nonneg q) d)
  rw [Polynomial.coeff_map, Polynomial.coeff_sub, eq_intCast]
  exact_mod_cast sub_nonneg.mpr (h d)

/-- Coefficientwise monotonicity of tree $q$-Laplacian polynomials under a generalized tree
shift: $[t^d] a_i^{\mathrm{GTS}(T; u, v)}(t) \le [t^d] a_i^T(t)$ for all `i, d : ℕ`. -/
theorem IsTree.coeff_qLaplacianPoly_genTreeShift_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (huv : hT.IsGenTreeShiftPair u v) [DecidableRel (hT.genTreeShift u v).Adj] (i d : ℕ) :
    ((hT.genTreeShift u v).qLaplacianPoly i).coeff d ≤ (T.qLaplacianPoly i).coeff d := by
  have hne : u ≠ v := ((hT.isGenTreeShiftPair_def u v).mp huv).1
  have hdiff := hT.qLaplacianGenPoly_sub_genTreeShift_eq huv
  have hB : GenPolyNonneg
      ((gtsBilinearMatrix * gtsTransferMatrix ^ (T.dist u v - 1)) 1 1) :=
    (gtsBilinearMatrix_mul_transferMatrix_pow (T.dist u v - 1)).2.2 1
  have hGu : GenPolyNonneg
      ((hT.isTree_induce_gtsPathRootSubset hne).rootedTreeGPoly
        ⟨u, hT.self_mem_gtsPathRootSubset hne⟩) :=
    fun d₁ d₂ ↦ (hT.isTree_induce_gtsPathRootSubset hne).coeff_rootedTreeGPoly_nonneg
      ⟨u, hT.self_mem_gtsPathRootSubset hne⟩ d₁ d₂
  have hGv : GenPolyNonneg
      ((hT.isTree_induce_sectorFinset u v).rootedTreeGPoly
        ⟨v, hT.self_mem_sectorFinset u v⟩) :=
    fun d₁ d₂ ↦ (hT.isTree_induce_sectorFinset u v).coeff_rootedTreeGPoly_nonneg
      ⟨v, hT.self_mem_sectorFinset u v⟩ d₁ d₂
  have hnn := genPolyNonneg_mul (genPolyNonneg_mul hB hGu) hGv i d
  rw [← hdiff, Polynomial.coeff_sub, Polynomial.coeff_sub,
    T.coeff_qLaplacianGenPoly, (hT.genTreeShift u v).coeff_qLaplacianGenPoly] at hnn
  exact sub_nonneg.mp hnn

/-- Evaluation monotonicity at $t = q^2$ under a generalized tree shift:
$a_i^{\mathrm{GTS}(T; u, v)}(q^2) \le a_i^T(q^2)$ for all `i : ℕ` and `q : ℝ`. -/
theorem IsTree.qLaplacianPoly_eval_sq_genTreeShift_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {u v : V}
    (huv : hT.IsGenTreeShiftPair u v) [DecidableRel (hT.genTreeShift u v).Adj] (i : ℕ) (q : ℝ) :
    Polynomial.eval (q ^ 2) (((hT.genTreeShift u v).qLaplacianPoly i).map (Int.castRingHom ℝ)) ≤
      Polynomial.eval (q ^ 2) ((T.qLaplacianPoly i).map (Int.castRingHom ℝ)) :=
  eval_sq_le_of_coeff_le (hT.coeff_qLaplacianPoly_genTreeShift_le huv i) q

/-- Coefficientwise monotonicity of tree $q$-Laplacian polynomials along any covering relation
`GenTreeShiftCovers T₁ T₂`. -/
theorem GenTreeShiftCovers.coeff_qLaplacianPoly_le {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ T₂ : SimpleGraph V} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (h : GenTreeShiftCovers T₁ T₂) (i d : ℕ) :
    (T₂.qLaplacianPoly i).coeff d ≤ (T₁.qLaplacianPoly i).coeff d := by
  classical
  obtain ⟨hT₁, u, v, huv, _, _, ⟨e⟩⟩ := (genTreeShiftCovers_def T₁ T₂).mp h
  rw [e.qLaplacianPoly_eq i]
  exact hT₁.coeff_qLaplacianPoly_genTreeShift_le huv i d

/-- Evaluation monotonicity at $t = q^2$ along any covering relation `GenTreeShiftCovers T₁ T₂`. -/
theorem GenTreeShiftCovers.qLaplacianPoly_eval_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ T₂ : SimpleGraph V} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (h : GenTreeShiftCovers T₁ T₂) (i : ℕ) (q : ℝ) :
    Polynomial.eval (q ^ 2) ((T₂.qLaplacianPoly i).map (Int.castRingHom ℝ)) ≤
      Polynomial.eval (q ^ 2) ((T₁.qLaplacianPoly i).map (Int.castRingHom ℝ)) :=
  eval_sq_le_of_coeff_le (h.coeff_qLaplacianPoly_le i) q

private lemma qLaplacianPoly_congr_dec {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (d₁ d₂ : DecidableRel G.Adj) (i : ℕ) :
    @qLaplacianPoly V _ _ G d₁ i = @qLaplacianPoly V _ _ G d₂ i := by
  obtain rfl : d₁ = d₂ := Subsingleton.elim d₁ d₂
  rfl

private lemma transGen_genTreeShiftCovers_coeff_le {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ T₂ : SimpleGraph V} (h : Relation.TransGen GenTreeShiftCovers T₁ T₂) (i d : ℕ) :
    (@qLaplacianPoly V _ _ T₂ (Classical.decRel _) i).coeff d ≤
      (@qLaplacianPoly V _ _ T₁ (Classical.decRel _) i).coeff d := by
  induction h with
  | single hc =>
    exact @GenTreeShiftCovers.coeff_qLaplacianPoly_le V _ _ _ _
      (Classical.decRel _) (Classical.decRel _) hc i d
  | @tail b c _ hc ih =>
    exact le_trans (@GenTreeShiftCovers.coeff_qLaplacianPoly_le V _ _ b c
      (Classical.decRel _) (Classical.decRel _) hc i d) ih

/-- Coefficientwise monotonicity of tree $q$-Laplacian polynomials along the $\mathrm{GTS}_n$
poset relation `GenTreeShiftLE T₁ T₂`. -/
theorem GenTreeShiftLE.coeff_qLaplacianPoly_le {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ T₂ : SimpleGraph V} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (h : GenTreeShiftLE T₁ T₂) (i d : ℕ) :
    (T₂.qLaplacianPoly i).coeff d ≤ (T₁.qLaplacianPoly i).coeff d := by
  rw [genTreeShiftLE_def] at h
  rcases h with ⟨⟨e⟩⟩ | htr
  · rw [e.qLaplacianPoly_eq i]
  · have htr' := transGen_genTreeShiftCovers_coeff_le htr i d
    rwa [qLaplacianPoly_congr_dec T₁ (Classical.decRel _) _ i,
      qLaplacianPoly_congr_dec T₂ (Classical.decRel _) _ i] at htr'

/-- Evaluation monotonicity at $t = q^2$ along the $\mathrm{GTS}_n$ poset relation
`GenTreeShiftLE T₁ T₂`. -/
theorem GenTreeShiftLE.qLaplacianPoly_eval_sq_le {V : Type*} [Fintype V] [DecidableEq V]
    {T₁ T₂ : SimpleGraph V} [DecidableRel T₁.Adj] [DecidableRel T₂.Adj]
    (h : GenTreeShiftLE T₁ T₂) (i : ℕ) (q : ℝ) :
    Polynomial.eval (q ^ 2) ((T₂.qLaplacianPoly i).map (Int.castRingHom ℝ)) ≤
      Polynomial.eval (q ^ 2) ((T₁.qLaplacianPoly i).map (Int.castRingHom ℝ)) :=
  eval_sq_le_of_coeff_le (h.coeff_qLaplacianPoly_le i) q

private lemma isGenTreeShiftPair_pathGraph_add_one {n : ℕ} (hn : 2 ≤ n) :
    (isTree_pathGraph_add_one n).IsGenTreeShiftPair (1 : Fin (n + 1)) (2 : Fin (n + 1)) := by
  set hT := isTree_pathGraph_add_one n
  rw [hT.isGenTreeShiftPair_def]
  have h1_lt : 1 < n + 1 := by omega
  have h2_lt : 2 < n + 1 := by omega
  have h1_val : (1 : Fin (n + 1)).val = 1 := Nat.mod_eq_of_lt h1_lt
  have h2_val : (2 : Fin (n + 1)).val = 2 := Nat.mod_eq_of_lt h2_lt
  have hadj : (pathGraph (n + 1)).Adj (1 : Fin (n + 1)) (2 : Fin (n + 1)) := by
    rw [pathGraph_adj]; left; omega
  have h12 : (1 : Fin (n + 1)) ≠ (2 : Fin (n + 1)) := fun h ↦ by
    have hv := congrArg Fin.val h; rw [h1_val, h2_val] at hv; omega
  have hp : hT.uniquePath (1 : Fin (n + 1)) (2 : Fin (n + 1)) = Walk.cons hadj .nil := by
    refine (hT.uniquePath_eq_of_isPath ?_).symm
    rw [Walk.isPath_def, Walk.support_cons, Walk.support_nil, List.nodup_cons]
    exact ⟨by simp [h12], List.nodup_singleton 2⟩
  refine ⟨h12, fun x hx h1 h2 ↦ ?_⟩
  rw [hp, Walk.support_cons, Walk.support_nil] at hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl <;> first | exact absurd rfl h1 | exact absurd rfl h2

/-- Non-trivial boundary witness on $4$ vertices: $P_4 \prec_{\mathrm{GTS}} S_4$ implies
$[t^d] a_i^{S_4}(t) \le [t^d] a_i^{P_4}(t)$ for all `i, d : ℕ`. -/
theorem coeff_qLaplacianPoly_starGraph_le_pathGraph_four (i d : ℕ) :
    ((starGraph (0 : Fin 4)).qLaplacianPoly i).coeff d ≤
      ((pathGraph 4).qLaplacianPoly i).coeff d := by
  set hT := isTree_pathGraph_add_one 3
  have hpair := isGenTreeShiftPair_pathGraph_add_one (n := 3) (by omega)
  have hnl1 : ¬ (pathGraph 4).IsLeaf (1 : Fin 4) := fun hl ↦ by
    have ha0 : (pathGraph 4).Adj 1 0 := by rw [pathGraph_adj]; right; rfl
    have ha2 : (pathGraph 4).Adj 1 2 := by rw [pathGraph_adj]; left; rfl
    exact absurd (hl.eq_of_adj ha0 ha2) (by decide)
  have hnl2 : ¬ (pathGraph 4).IsLeaf (2 : Fin 4) := fun hl ↦ by
    have ha1 : (pathGraph 4).Adj 2 1 := by rw [pathGraph_adj]; right; rfl
    have ha3 : (pathGraph 4).Adj 2 3 := by rw [pathGraph_adj]; left; rfl
    exact absurd (hl.eq_of_adj ha1 ha3) (by decide)
  have hpar : hT.treeParent (1 : Fin 4) (2 : Fin 4) = 1 := by
    rw [hT.treeParent_eq_iff (by decide), hT.isChild_iff_adj_and_dist_eq]
    have ha12 : (pathGraph 4).Adj 1 2 := by rw [pathGraph_adj]; left; rfl
    exact ⟨ha12, by rw [dist_eq_one_iff_adj.mpr ha12, dist_self]⟩
  have hiso : starGraph (0 : Fin 4) ≃g hT.genTreeShift 1 2 :=
    { toEquiv := Equiv.swap 0 1
      map_rel_iff' := fun {a b} ↦ by
        fin_cases a <;> fin_cases b <;>
          simp [IsTree.genTreeShift_adj, starGraph_adj, pathGraph_adj, hpar, Equiv.swap_apply_def] }
  have hcov : GenTreeShiftCovers (pathGraph 4) (starGraph (0 : Fin 4)) := by
    classical
    exact (genTreeShiftCovers_def _ _).mpr ⟨hT, 1, 2, hpair, hnl1, hnl2, ⟨hiso⟩⟩
  exact hcov.coeff_qLaplacianPoly_le i d

/-- Non-degeneracy witness on $5$ vertices: applying $\mathrm{GTS}$ to `(1, 2)` in `pathGraph 5`
satisfies $a_i^{\mathrm{GTS}(P_5; 1, 2)}(q^2) \le a_i^{P_5}(q^2)$ for all `i : ℕ` and `q : ℝ`. -/
theorem qLaplacianPoly_eval_sq_pathGraph_five_gts (i : ℕ) (q : ℝ) :
    let : DecidableRel (((isTree_pathGraph_add_one 4).genTreeShift (1 : Fin 5) (2 : Fin 5)).Adj) :=
      Classical.decRel _
    Polynomial.eval (q ^ 2)
        ((((isTree_pathGraph_add_one 4).genTreeShift (1 : Fin 5) (2 : Fin 5)).qLaplacianPoly i).map
          (Int.castRingHom ℝ)) ≤
      Polynomial.eval (q ^ 2) (((pathGraph 5).qLaplacianPoly i).map (Int.castRingHom ℝ)) :=
  @IsTree.qLaplacianPoly_eval_sq_genTreeShift_le _ _ _ _ _ (isTree_pathGraph_add_one 4) _ _
    (isGenTreeShiftPair_pathGraph_add_one (n := 4) (by omega)) (Classical.decRel _) i q

end Monotonicity
end SimpleGraph
