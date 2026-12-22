/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues

import PaperLib.LinearAlgebra.Matrix.SymmetricPerron
import TauCeti.Analysis.InnerProductSpace.CourantFischer.Basic
import TauCeti.Analysis.InnerProductSpace.CourantFischer.MinMax
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Generalized Laplacians, Ground-State Positivity, and Neighborhood-Union Eigenvalue Bounds

This module develops spectral graph theory for generalized Laplacians (Colin de Verdière matrices)
of simple graphs and neighborhood-union upper bounds on maximum combinatorial Laplacian
eigenvalues, building on `Mathlib.Combinatorics.SimpleGraph.LapMatrix`,
`PaperLib.Analysis.Matrix.Interlacing`,
`TauCeti.Combinatorics.SimpleGraph.LapMatrix.Eigenvalues`,
`TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible`, and
`PaperLib.LinearAlgebra.Matrix.SymmetricPerron`:

1. **Generalized Laplacians of simple graphs** (Bıyıkoğlu–Leydold–Stadler, 2007):
   `SimpleGraph.IsGeneralizedLaplacian`, off-diagonal sign characterizations, closure under
   diagonal perturbations, positive scalar multiples, graph unions, and positively weighted sums
   of combinatorial Laplacians on union graphs
   (`SimpleGraph.isGeneralizedLaplacian_sum_smul_lapMatrix` and
   `SimpleGraph.connected_iSup_of_exists_connected`), zero-row-sum quadratic form and positive
   semidefiniteness, and graph isomorphism pullback invariance.
2. **Ground-state Perron–Frobenius theory for connected graphs** (Bıyıkoğlu–Leydold–Stadler, 2007):
   via primitivity of the diagonal-shifted matrix $A = c I - M$ ($c = 1 + \sum_x |M_{x,x}|$) with
   exponent $|V| \ge 1$, proves existence of a strictly positive unit eigenvector for the smallest
   ascending eigenvalue $\lambda_1(M)$, algebraic simplicity in `M.charpoly`, strict spectral gap
   $\lambda_1(M) < \lambda_k(M)$ for $k \ne 0$, 1-dimensionality of the ground-state eigenspace,
   uniqueness of nonnegative eigenvectors, and positivity of all nonzero eigenvalues when
   $M \mathbf{1} = 0$.
3. **Das's neighborhood-union upper bound** (Das, 2003): `SimpleGraph.maxNeighborUnionCard`
   ($\max_{\{u,v\} \in E(G)} |N_G(u) \cup N_G(v)|$), structural bounds and isomorphism invariance,
   and $\lambda_{\max}(G) \le \nu_\cup(G)$.
4. **Concrete benchmark and sharpness witnesses**: disconnected root-multiplicity counterexample on
   `⊥ : SimpleGraph (Fin 2)`, non-zero-row-sum generalized Laplacian witness on
   `⊤ : SimpleGraph (Fin 2)`, and tightness of Das's bound on `⊤ : SimpleGraph (Fin 3)` strictly
   improving $2\Delta(K_3) = 4$.

## Main declarations

- **Generalized Laplacians (`SimpleGraph`)**: `IsGeneralizedLaplacian`,
  `isGeneralizedLaplacian_def`, `isGeneralizedLaplacian_iff`, `isGeneralizedLaplacian_iff_adj`,
  `IsGeneralizedLaplacian.isSymm`, `IsGeneralizedLaplacian.isHermitian`,
  `IsGeneralizedLaplacian.eq_zero_of_not_adj`, `IsGeneralizedLaplacian.lt_zero_of_adj`,
  `IsGeneralizedLaplacian.nonpos_of_ne`, `IsGeneralizedLaplacian.lt_zero_iff_adj`,
  `IsGeneralizedLaplacian.eq_zero_iff_not_adj`, `IsGeneralizedLaplacian.add_diagonal`,
  `IsGeneralizedLaplacian.smul_of_pos`, `IsGeneralizedLaplacian.sup_add`,
  `IsGeneralizedLaplacian.dotProduct_mulVec_of_mulVec_one_eq_zero`,
  `IsGeneralizedLaplacian.posSemidef_of_mulVec_one_eq_zero`, `isGeneralizedLaplacian_iSup_sum`,
  `isGeneralizedLaplacian_lapMatrix`, `isGeneralizedLaplacian_sum_smul_lapMatrix`,
  `connected_iSup_of_exists_connected`, `Iso.isGeneralizedLaplacian_submatrix`,
  `Iso.isGeneralizedLaplacian_submatrix_iff`.
- **Connected ground-state Perron–Frobenius (`SimpleGraph.Connected`)**:
  `exists_unit_pos_eigenvector_eigenvaluesInc_zero`, `exists_pos_eigenvector_eigenvaluesInc_zero`,
  `eigenvaluesInc_zero_lt_of_ne`, `rootMultiplicity_eigenvaluesInc_zero_eq_one`,
  `exists_eq_smul_of_mulVec_eq_eigenvaluesInc_zero`,
  `pos_and_eq_eigenvaluesInc_zero_of_nonneg_eigenvector`,
  `eigenvaluesInc_zero_eq_zero_and_pos_of_posSemidef`,
  `eigenvaluesInc_zero_eq_zero_and_pos_of_mulVec_one_eq_zero`.
- **Das's neighborhood-union bound (`SimpleGraph`)**: `maxNeighborUnionCard`,
  `maxNeighborUnionCard_def`, `maxNeighborUnionCard_bot`, `maxNeighborUnionCard_le_card`,
  `le_maxNeighborUnionCard_of_adj`, `maxNeighborUnionCard_le_two_mul_of_forall_degree_le`,
  `maxNeighborUnionCard_top`, `Iso.maxNeighborUnionCard_eq`,
  `largestLapEigenvalue_le_maxNeighborUnionCard`,
  `eigenvaluesInc_last_lapMatrix_le_maxNeighborUnionCard`.
- **Benchmark and sharpness witnesses (`SimpleGraph`)**:
  `rootMultiplicity_zero_lapMatrix_bot_fin_two`, `genLapFinTwoWitness`,
  `isGeneralizedLaplacian_genLapFinTwoWitness`, `genLapFinTwoWitness_mulVec_one_ne_zero`,
  `maxNeighborUnionCard_top_fin_three`, `largestLapEigenvalue_top_fin_three_tight`,
  `maxNeighborUnionCard_top_fin_three_lt_two_mul_degree`.

## References

* Hsin-Lun Li, *The multilayer garbage disposal game*, arXiv:2412.15942 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix InnerProductSpace Polynomial

namespace SimpleGraph

/-! ### 1. Generalized Laplacians of Simple Graphs -/

section GeneralizedLaplacian

/-- A real matrix `M : Matrix V V ℝ` is a *generalized Laplacian* (or *Colin de Verdière matrix*)
of a simple graph `G` if `M` is symmetric, its off-diagonal entries vanish on non-edges of `G`, and
its off-diagonal entries are strictly negative on edges of `G` (with unconstrained real diagonal
entries; Bıyıkoğlu–Leydold–Stadler, 2007). -/
def IsGeneralizedLaplacian {V : Type*} (G : SimpleGraph V) (M : Matrix V V ℝ) : Prop :=
  M.IsSymm ∧ (∀ x y : V, x ≠ y → ¬ G.Adj x y → M x y = 0) ∧
    (∀ x y : V, x ≠ y → G.Adj x y → M x y < 0)

/-- Definitional unfolding of `SimpleGraph.IsGeneralizedLaplacian`. -/
lemma isGeneralizedLaplacian_def {V : Type*} (G : SimpleGraph V) (M : Matrix V V ℝ) :
    G.IsGeneralizedLaplacian M =
      (M.IsSymm ∧ (∀ x y : V, x ≠ y → ¬ G.Adj x y → M x y = 0) ∧
        (∀ x y : V, x ≠ y → G.Adj x y → M x y < 0)) := rfl

@[simp, grind =]
lemma isGeneralizedLaplacian_iff {V : Type*} (G : SimpleGraph V) (M : Matrix V V ℝ) :
    G.IsGeneralizedLaplacian M ↔
      M.IsSymm ∧ (∀ x y : V, x ≠ y → ¬ G.Adj x y → M x y = 0) ∧
        (∀ x y : V, x ≠ y → G.Adj x y → M x y < 0) := Iff.rfl

/-- Characterization of `SimpleGraph.IsGeneralizedLaplacian` omitting the redundant `x ≠ y`
hypothesis on adjacent pairs (`G.ne_of_adj`). -/
theorem isGeneralizedLaplacian_iff_adj {V : Type*} (G : SimpleGraph V) (M : Matrix V V ℝ) :
    G.IsGeneralizedLaplacian M ↔
      M.IsSymm ∧ (∀ x y : V, x ≠ y → ¬ G.Adj x y → M x y = 0) ∧
        (∀ x y : V, G.Adj x y → M x y < 0) := by
  rw [isGeneralizedLaplacian_iff]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦
    ⟨fun h x y hadj ↦ h x y (G.ne_of_adj hadj) hadj, fun h x y _ hadj ↦ h x y hadj⟩

namespace IsGeneralizedLaplacian

variable {V : Type*} {G : SimpleGraph V} {M : Matrix V V ℝ}

/-- Every generalized Laplacian is symmetric. -/
theorem isSymm (hM : G.IsGeneralizedLaplacian M) : M.IsSymm := hM.1

/-- Every generalized Laplacian is real Hermitian. -/
theorem isHermitian (hM : G.IsGeneralizedLaplacian M) : M.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hM.isSymm

/-- Off-diagonal entries of a generalized Laplacian vanish on non-adjacent vertex pairs. -/
theorem eq_zero_of_not_adj (hM : G.IsGeneralizedLaplacian M) {x y : V} (hne : x ≠ y)
    (hnadj : ¬ G.Adj x y) : M x y = 0 :=
  hM.2.1 x y hne hnadj

/-- Entries of a generalized Laplacian on adjacent vertex pairs are strictly negative. -/
theorem lt_zero_of_adj (hM : G.IsGeneralizedLaplacian M) {x y : V} (hadj : G.Adj x y) :
    M x y < 0 :=
  hM.2.2 x y (G.ne_of_adj hadj) hadj

/-- Every off-diagonal entry of a generalized Laplacian is nonpositive. -/
theorem nonpos_of_ne (hM : G.IsGeneralizedLaplacian M) {x y : V} (hne : x ≠ y) :
    M x y ≤ 0 := by
  by_cases hadj : G.Adj x y
  · exact (hM.lt_zero_of_adj hadj).le
  · exact (hM.eq_zero_of_not_adj hne hadj).le

/-- For distinct vertices `x ≠ y`, an off-diagonal entry of a generalized Laplacian is strictly
negative if and only if `G.Adj x y`. -/
theorem lt_zero_iff_adj (hM : G.IsGeneralizedLaplacian M) {x y : V} (hne : x ≠ y) :
    M x y < 0 ↔ G.Adj x y :=
  ⟨fun hlt ↦ by_contra fun hnadj ↦ (hM.eq_zero_of_not_adj hne hnadj ▸ hlt).false,
    hM.lt_zero_of_adj⟩

/-- For distinct vertices `x ≠ y`, an off-diagonal entry of a generalized Laplacian equals `0` if
and only if `¬ G.Adj x y`. -/
theorem eq_zero_iff_not_adj (hM : G.IsGeneralizedLaplacian M) {x y : V} (hne : x ≠ y) :
    M x y = 0 ↔ ¬ G.Adj x y :=
  ⟨fun h0 hadj ↦ (h0 ▸ hM.lt_zero_of_adj hadj).false, hM.eq_zero_of_not_adj hne⟩

/-- Adding any diagonal matrix (potential) preserves `SimpleGraph.IsGeneralizedLaplacian`. -/
theorem add_diagonal [DecidableEq V] (hM : G.IsGeneralizedLaplacian M) (d : V → ℝ) :
    G.IsGeneralizedLaplacian (M + Matrix.diagonal d) := by
  rw [isGeneralizedLaplacian_iff]
  refine ⟨hM.isSymm.add (Matrix.isSymm_diagonal d), fun x y hne hnadj ↦ ?_, fun x y hne hadj ↦ ?_⟩
  · simp [Matrix.diagonal_apply_ne _ hne, hM.eq_zero_of_not_adj hne hnadj]
  · simp [Matrix.diagonal_apply_ne _ hne, hM.lt_zero_of_adj hadj]

/-- Scaling by a strictly positive real constant preserves `SimpleGraph.IsGeneralizedLaplacian`. -/
theorem smul_of_pos (hM : G.IsGeneralizedLaplacian M) {c : ℝ} (hc : 0 < c) :
    G.IsGeneralizedLaplacian (c • M) := by
  rw [isGeneralizedLaplacian_iff]
  refine ⟨hM.isSymm.smul c, fun x y hne hnadj ↦ ?_, fun x y _ hadj ↦ ?_⟩
  · simp [hM.eq_zero_of_not_adj hne hnadj]
  · simpa using mul_neg_of_pos_of_neg hc (hM.lt_zero_of_adj hadj)

/-- The sum of generalized Laplacians of two graphs `G₁` and `G₂` on `V` is a generalized Laplacian
of their union `G₁ ⊔ G₂`. -/
theorem sup_add {G₁ G₂ : SimpleGraph V} {M₁ M₂ : Matrix V V ℝ}
    (h₁ : G₁.IsGeneralizedLaplacian M₁) (h₂ : G₂.IsGeneralizedLaplacian M₂) :
    (G₁ ⊔ G₂).IsGeneralizedLaplacian (M₁ + M₂) := by
  rw [isGeneralizedLaplacian_iff]
  refine ⟨h₁.isSymm.add h₂.isSymm, fun x y hne hnadj ↦ ?_, fun x y hne hadj ↦ ?_⟩
  · rw [sup_adj, not_or] at hnadj
    simp [h₁.eq_zero_of_not_adj hne hnadj.1, h₂.eq_zero_of_not_adj hne hnadj.2]
  · rw [sup_adj] at hadj
    rcases hadj with ha₁ | ha₂
    · exact add_lt_of_lt_of_nonpos (h₁.lt_zero_of_adj ha₁) (h₂.nonpos_of_ne hne)
    · exact add_lt_of_nonpos_of_lt (h₁.nonpos_of_ne hne) (h₂.lt_zero_of_adj ha₂)

/-- Quadratic-form identity for any generalized Laplacian `M` on a finite vertex set with zero row
sums (`M *ᵥ 1 = 0`):
`x ⬝ᵥ (M *ᵥ x) = (∑ u, ∑ v, (-M u v) * (x u - x v) ^ 2) / 2`. -/
theorem dotProduct_mulVec_of_mulVec_one_eq_zero [Fintype V] (hM : G.IsGeneralizedLaplacian M)
    (hone : M *ᵥ 1 = 0) (x : V → ℝ) :
    x ⬝ᵥ (M *ᵥ x) = (∑ u : V, ∑ v : V, (-M u v) * (x u - x v) ^ 2) / 2 := by
  have hrow : ∀ u : V, ∑ v : V, M u v = 0 := fun u ↦ by
    simpa [Matrix.mulVec, dotProduct] using congr_fun hone u
  have hcol : ∀ v : V, ∑ u : V, M u v = 0 := fun v ↦ by
    rw [← hrow v]
    exact Finset.sum_congr rfl fun u _ ↦ hM.isSymm.apply v u
  have hexp :
      (∑ u : V, ∑ v : V, (-M u v) * (x u - x v) ^ 2) =
        -(∑ u : V, (∑ v : V, M u v) * x u ^ 2) - (∑ v : V, (∑ u : V, M u v) * x v ^ 2) +
          2 * (x ⬝ᵥ (M *ᵥ x)) := by
    have h1 : ∀ u v : V,
        (-M u v) * (x u - x v) ^ 2 =
          -(M u v * x u ^ 2) - M u v * x v ^ 2 + 2 * (x u * (M u v * x v)) := fun _ _ ↦ by ring
    simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
    congr 1
    · congr 1
      · congr 1
        exact Finset.sum_congr rfl fun u _ ↦ (Finset.sum_mul _ _ _).symm
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun v _ ↦ (Finset.sum_mul _ _ _).symm
    · simp_rw [← Finset.mul_sum]
      rfl
  rw [hexp]
  simp only [hrow, hcol, zero_mul, Finset.sum_const_zero, neg_zero, sub_self, zero_add]
  ring

/-- Every generalized Laplacian `M` on a finite vertex set satisfying `M *ᵥ 1 = 0` is positive
semidefinite. -/
theorem posSemidef_of_mulVec_one_eq_zero [Fintype V] (hM : G.IsGeneralizedLaplacian M)
    (hone : M *ᵥ 1 = 0) : M.PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hM.isHermitian fun x ↦ ?_
  rw [star_trivial, hM.dotProduct_mulVec_of_mulVec_one_eq_zero hone x]
  refine div_nonneg (Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_) zero_le_two
  by_cases huv : u = v
  · subst huv; simp
  · exact mul_nonneg (neg_nonneg.mpr (hM.nonpos_of_ne huv)) (sq_nonneg _)

end IsGeneralizedLaplacian

/-- A finite sum of generalized Laplacians `(M a)` of simple graphs `(G a)` on `V` is a generalized
Laplacian of the union graph `⨆ a, G a`. -/
theorem isGeneralizedLaplacian_iSup_sum {V α : Type*} [Fintype α] {G : α → SimpleGraph V}
    {M : α → Matrix V V ℝ} (hM : ∀ a : α, (G a).IsGeneralizedLaplacian (M a)) :
    (⨆ a : α, G a).IsGeneralizedLaplacian (∑ a : α, M a) := by
  rw [isGeneralizedLaplacian_iff]
  refine ⟨?_, fun x y hne hnadj ↦ ?_, fun x y hne hadj ↦ ?_⟩
  · rw [Matrix.IsSymm, Matrix.transpose_sum]
    exact Finset.sum_congr rfl fun a _ ↦ (hM a).isSymm.eq
  · rw [iSup_adj, not_exists] at hnadj
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun a _ ↦ (hM a).eq_zero_of_not_adj hne (hnadj a)
  · classical
    obtain ⟨a₀, ha₀⟩ := iSup_adj.mp hadj
    rw [Matrix.sum_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
    exact add_lt_of_lt_of_nonpos ((hM a₀).lt_zero_of_adj ha₀)
      (Finset.sum_nonpos fun a _ ↦ (hM a).nonpos_of_ne hne)

/-- The combinatorial graph Laplacian `G.lapMatrix ℝ` of any finite simple graph `G` is a
generalized Laplacian of `G`. -/
theorem isGeneralizedLaplacian_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsGeneralizedLaplacian (G.lapMatrix ℝ) := by
  rw [isGeneralizedLaplacian_iff]
  refine ⟨G.isSymm_lapMatrix ℝ, fun x y hne hnadj ↦ ?_, fun x y hne hadj ↦ ?_⟩
  · simp [lapMatrix, degMatrix, Matrix.diagonal_apply_ne _ hne, adjMatrix_apply, hnadj]
  · simp [lapMatrix, degMatrix, Matrix.diagonal_apply_ne _ hne, adjMatrix_apply, hadj]

/-- Any strictly positively weighted finite sum `∑ a, w a • (G a).lapMatrix ℝ` of combinatorial
graph Laplacians is a generalized Laplacian of the union graph `⨆ a, G a`. -/
theorem isGeneralizedLaplacian_sum_smul_lapMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {α : Type*} [Fintype α] (G : α → SimpleGraph V) [∀ a, DecidableRel (G a).Adj]
    {w : α → ℝ} (hw : ∀ a : α, 0 < w a) :
    (⨆ a : α, G a).IsGeneralizedLaplacian (∑ a : α, w a • (G a).lapMatrix ℝ) :=
  isGeneralizedLaplacian_iSup_sum fun a ↦
    (isGeneralizedLaplacian_lapMatrix (G a)).smul_of_pos (hw a)

/-- If at least one graph `G a₀` in an indexed family on `V` is connected, then the union graph
`⨆ a, G a` is connected. -/
theorem connected_iSup_of_exists_connected {V α : Type*} {G : α → SimpleGraph V} {a₀ : α}
    (h : (G a₀).Connected) : (⨆ a : α, G a).Connected :=
  h.mono (le_iSup G a₀)

/-- Pulling back a generalized Laplacian along a graph isomorphism `e : G ≃g H` preserves
`SimpleGraph.IsGeneralizedLaplacian`. -/
theorem Iso.isGeneralizedLaplacian_submatrix {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) {N : Matrix W W ℝ} (hN : H.IsGeneralizedLaplacian N) :
    G.IsGeneralizedLaplacian (N.submatrix e e) := by
  rw [isGeneralizedLaplacian_iff]
  refine ⟨hN.isSymm.submatrix e, fun x y hne hnadj ↦ ?_, fun x y _ hadj ↦ ?_⟩
  · exact hN.eq_zero_of_not_adj (e.injective.ne hne) (mt e.map_adj_iff.mp hnadj)
  · exact hN.lt_zero_of_adj (e.map_adj_iff.mpr hadj)

/-- Equivalence of `SimpleGraph.IsGeneralizedLaplacian` under pullback along a graph isomorphism
`e : G ≃g H`. -/
theorem Iso.isGeneralizedLaplacian_submatrix_iff {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) {N : Matrix W W ℝ} :
    G.IsGeneralizedLaplacian (N.submatrix e e) ↔ H.IsGeneralizedLaplacian N := by
  refine ⟨fun h ↦ ?_, e.isGeneralizedLaplacian_submatrix⟩
  have hsub : (N.submatrix e e).submatrix e.symm e.symm = N := by
    ext x y; simp
  exact hsub ▸ e.symm.isGeneralizedLaplacian_submatrix h

end GeneralizedLaplacian

/-! ### 2. Ground-State Perron–Frobenius Theorem for Connected Generalized Laplacians -/

section ConnectedGeneralizedLaplacian

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def shiftedGenLapShift (M : Matrix V V ℝ) : ℝ :=
  1 + ∑ x : V, |M x x|

private noncomputable def shiftedGenLapMatrix (M : Matrix V V ℝ) : Matrix V V ℝ :=
  shiftedGenLapShift M • (1 : Matrix V V ℝ) - M

private lemma shiftedGenLapMatrix_diag_pos (M : Matrix V V ℝ) (x : V) :
    0 < shiftedGenLapMatrix M x x := by
  have hle : M x x ≤ ∑ y : V, |M y y| :=
    (le_abs_self (M x x)).trans
      (Finset.single_le_sum (fun y _ ↦ abs_nonneg (M y y)) (Finset.mem_univ x))
  have h1 : 1 ≤ shiftedGenLapMatrix M x x := by
    simp only [shiftedGenLapMatrix, shiftedGenLapShift, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply_eq, smul_eq_mul, mul_one]
    linarith
  linarith

private lemma shiftedGenLapMatrix_pos_of_adj {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : G.IsGeneralizedLaplacian M) {x y : V} (hadj : G.Adj x y) :
    0 < shiftedGenLapMatrix M x y := by
  have hne : x ≠ y := G.ne_of_adj hadj
  simp only [shiftedGenLapMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hne,
    smul_eq_mul, mul_zero, zero_sub, neg_pos]
  exact hM.lt_zero_of_adj hadj

private lemma shiftedGenLapMatrix_nonneg {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : G.IsGeneralizedLaplacian M) (x y : V) :
    0 ≤ shiftedGenLapMatrix M x y := by
  by_cases hxy : x = y
  · subst hxy; exact (shiftedGenLapMatrix_diag_pos M x).le
  · simp only [shiftedGenLapMatrix, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hxy,
      smul_eq_mul, mul_zero, zero_sub, neg_nonneg]
    exact hM.nonpos_of_ne hxy

private lemma shiftedGenLapMatrix_isHermitian {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : G.IsGeneralizedLaplacian M) :
    (shiftedGenLapMatrix M).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr ((Matrix.isSymm_one.smul _).sub hM.isSymm)

private lemma shiftedGenLapMatrix_pow_pos_of_walk {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : G.IsGeneralizedLaplacian M) {u v : V} (w : G.Walk u v) :
    0 < (shiftedGenLapMatrix M ^ w.length) u v := by
  set A := shiftedGenLapMatrix M
  have hA_nn := shiftedGenLapMatrix_nonneg hM
  induction w with
  | nil => simp
  | @cons x y z hadj w' ih =>
    rw [Walk.length_cons, pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun t _ ↦ mul_nonneg (hA_nn x t) (Matrix.pow_apply_nonneg hA_nn w'.length t z))
      ⟨y, Finset.mem_univ y, mul_pos (shiftedGenLapMatrix_pos_of_adj hM hadj) ih⟩

private lemma shiftedGenLapMatrix_pow_pos_mono {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : G.IsGeneralizedLaplacian M) {u v : V} {k m : ℕ} (hkm : k ≤ m)
    (hk : 0 < (shiftedGenLapMatrix M ^ k) u v) :
    0 < (shiftedGenLapMatrix M ^ m) u v := by
  set A := shiftedGenLapMatrix M
  have hA_nn := shiftedGenLapMatrix_nonneg hM
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
  clear hkm
  induction d with
  | zero => simpa using hk
  | succ d ih =>
    rw [← add_assoc, pow_succ', Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun t _ ↦ mul_nonneg (hA_nn u t) (Matrix.pow_apply_nonneg hA_nn (k + d) t v))
      ⟨u, Finset.mem_univ u, mul_pos (shiftedGenLapMatrix_diag_pos M u) ih⟩

private lemma shiftedGenLapMatrix_isPrimitive {G : SimpleGraph V} (hG : G.Connected)
    {M : Matrix V V ℝ} (hM : G.IsGeneralizedLaplacian M) :
    (shiftedGenLapMatrix M).IsPrimitive := by
  refine ⟨shiftedGenLapMatrix_nonneg hM, Fintype.card V, Fintype.card_pos_iff.mpr hG.nonempty,
    fun u v ↦ ?_⟩
  obtain ⟨p, hp⟩ := hG.exists_isPath u v
  exact shiftedGenLapMatrix_pow_pos_mono hM hp.length_lt.le
    (shiftedGenLapMatrix_pow_pos_of_walk hM p)

private lemma eigenvaluesInc_eq_shift_sub_eigenvalues₀ {G : SimpleGraph V} {M : Matrix V V ℝ}
    (hM : G.IsGeneralizedLaplacian M) (k : Fin (Fintype.card V)) :
    hM.isHermitian.eigenvaluesInc k =
      shiftedGenLapShift M - (shiftedGenLapMatrix_isHermitian hM).eigenvalues₀ k := by
  set c := shiftedGenLapShift M
  set A := shiftedGenLapMatrix M
  have hA : A.IsHermitian := shiftedGenLapMatrix_isHermitian hM
  have hTA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  have hTM := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  set w := (hTA.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  set μ : Fin (Fintype.card V) → ℝ := fun r ↦ c - hA.eigenvalues₀ r.rev
  have hM_eq : M = c • (1 : Matrix V V ℝ) - A := by
    simp [A, shiftedGenLapMatrix, c]
  have hw : ∀ r, M.toEuclideanLin (w r) = RCLike.ofReal (K := ℝ) (μ r) • w r := fun r ↦ by
    have hMA : M.toEuclideanLin (w r) =
        RCLike.ofReal (K := ℝ) c • w r - A.toEuclideanLin (w r) := by
      ext x
      simp [hM_eq, Matrix.toLpLin_apply]
    rw [hMA]
    simp only [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply,
      hTA.apply_eigenvectorBasis finrank_euclideanSpace r.rev, μ,
      Matrix.IsHermitian.eigenvalues₀, RCLike.ofReal_real_eq_id, id_eq, sub_smul]
  have hanti : Antitone μ := fun r s hrs ↦
    sub_le_sub_left (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hrs)) c
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hTM finrank_euclideanSpace
    w.toBasis hanti hw
  simpa only [Matrix.IsHermitian.eigenvaluesInc_def, Matrix.IsHermitian.eigenvalues₀, μ,
    Fin.rev_rev] using congr_fun heq k.rev

private lemma shiftedGenLapMatrix_isIrreducible {G : SimpleGraph V} (hG : G.Connected)
    {M : Matrix V V ℝ} (hM : G.IsGeneralizedLaplacian M) :
    (shiftedGenLapMatrix M).IsIrreducible :=
  (shiftedGenLapMatrix_isPrimitive hG hM).isIrreducible

private lemma eigenvaluesInc_zero_eq_shift_sub_perronRoot {G : SimpleGraph V} (hG : G.Connected)
    {M : Matrix V V ℝ} (hM : G.IsGeneralizedLaplacian M) :
    hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ =
      shiftedGenLapShift M - Matrix.perronRoot (shiftedGenLapMatrix M) := by
  let _ : Nonempty V := hG.nonempty
  rw [eigenvaluesInc_eq_shift_sub_eigenvalues₀ hM,
    (shiftedGenLapMatrix_isHermitian hM).eigenvalues₀_zero_eq_perronRoot
      (shiftedGenLapMatrix_nonneg hM)]

private lemma shiftedGenLapMatrix_mulVec (M : Matrix V V ℝ) (u : V → ℝ) :
    shiftedGenLapMatrix M *ᵥ u = shiftedGenLapShift M • u - M *ᵥ u := by
  rw [shiftedGenLapMatrix, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]

private lemma mulVec_eq_shift_sub_shiftedGenLapMatrix (M : Matrix V V ℝ) (u : V → ℝ) :
    M *ᵥ u = shiftedGenLapShift M • u - shiftedGenLapMatrix M *ᵥ u := by
  rw [shiftedGenLapMatrix_mulVec, sub_sub_cancel]

/-- **Ground-state Perron–Frobenius existence (unit vector)**: for any generalized Laplacian `M`
of a finite connected simple graph `G`, there exists a unit strictly positive eigenvector
`v : V → ℝ` (`∀ x, 0 < v x`, `v ⬝ᵥ v = 1`) for the smallest ascending eigenvalue
`hM.isHermitian.eigenvaluesInc ⟨0, ...⟩` (Bıyıkoğlu–Leydold–Stadler, 2007). -/
theorem Connected.exists_unit_pos_eigenvector_eigenvaluesInc_zero {G : SimpleGraph V}
    (hG : G.Connected) {M : Matrix V V ℝ} (hM : G.IsGeneralizedLaplacian M) :
    ∃ v : V → ℝ, (∀ x : V, 0 < v x) ∧ v ⬝ᵥ v = 1 ∧
      M *ᵥ v = hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ • v := by
  let _ : Nonempty V := hG.nonempty
  have hA_irr := shiftedGenLapMatrix_isIrreducible hG hM
  refine ⟨Matrix.perronVec (shiftedGenLapMatrix M), Matrix.perronVec_pos hA_irr,
    Matrix.perronVec_dotProduct_self hA_irr, ?_⟩
  rw [mulVec_eq_shift_sub_shiftedGenLapMatrix, Matrix.mulVec_perronVec hA_irr, ← sub_smul,
    eigenvaluesInc_zero_eq_shift_sub_perronRoot hG hM]

/-- **Ground-state Perron–Frobenius existence**: for any generalized Laplacian `M` of a finite
connected simple graph `G`, there exists a strictly positive eigenvector `v : V → ℝ`
(`∀ x, 0 < v x`) for the smallest ascending eigenvalue `hM.isHermitian.eigenvaluesInc ⟨0, ...⟩`
(Bıyıkoğlu–Leydold–Stadler, 2007). -/
theorem Connected.exists_pos_eigenvector_eigenvaluesInc_zero {G : SimpleGraph V}
    (hG : G.Connected) {M : Matrix V V ℝ} (hM : G.IsGeneralizedLaplacian M) :
    ∃ v : V → ℝ, (∀ x : V, 0 < v x) ∧
      M *ᵥ v = hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ • v := by
  obtain ⟨v, hv_pos, _, hv_eig⟩ := hG.exists_unit_pos_eigenvector_eigenvaluesInc_zero hM
  exact ⟨v, hv_pos, hv_eig⟩

/-- **Strict ground-state spectral gap**: for any generalized Laplacian `M` of a finite connected
simple graph `G`, the smallest ascending eigenvalue is strictly smaller than every other ascending
eigenvalue `hM.isHermitian.eigenvaluesInc k` (`k ≠ 0`). -/
theorem Connected.eigenvaluesInc_zero_lt_of_ne {G : SimpleGraph V} (hG : G.Connected)
    {M : Matrix V V ℝ} (hM : G.IsGeneralizedLaplacian M) {k : Fin (Fintype.card V)}
    (hk : k ≠ ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩) :
    hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ <
      hM.isHermitian.eigenvaluesInc k := by
  have hk_pos : 0 < k.val := Nat.pos_of_ne_zero fun h0 ↦ hk (Fin.ext h0)
  rw [eigenvaluesInc_zero_eq_shift_sub_perronRoot hG hM,
    eigenvaluesInc_eq_shift_sub_eigenvalues₀ hM]
  exact sub_lt_sub_left
    ((shiftedGenLapMatrix_isHermitian hM).eigenvalues₀_lt_perronRoot_of_isIrreducible
      (shiftedGenLapMatrix_isIrreducible hG hM) hk_pos) _

/-- **Algebraic simplicity of the ground-state eigenvalue**: for any generalized Laplacian `M` of a
finite connected simple graph `G`, the smallest ascending eigenvalue has root multiplicity `1` in
`M.charpoly`. -/
theorem Connected.rootMultiplicity_eigenvaluesInc_zero_eq_one {G : SimpleGraph V}
    (hG : G.Connected) {M : Matrix V V ℝ} (hM : G.IsGeneralizedLaplacian M) :
    M.charpoly.rootMultiplicity
      (hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩) = 1 := by
  classical
  set z₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩
  set lam₀ : ℝ := hM.isHermitian.eigenvaluesInc z₀
  rw [← Polynomial.count_roots, hM.isHermitian.roots_charpoly_eq_eigenvalues₀]
  have hcomp : (RCLike.ofReal : ℝ → ℝ) ∘ hM.isHermitian.eigenvalues₀ =
      hM.isHermitian.eigenvalues₀ := rfl
  rw [hcomp, Multiset.count_map, ← Finset.filter_val, Finset.card_val]
  have hfilt :
      Finset.univ.filter (fun j : Fin (Fintype.card V) ↦ lam₀ = hM.isHermitian.eigenvalues₀ j) =
        {z₀.rev} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      ← hM.isHermitian.eigenvaluesInc_rev_eq_eigenvalues₀]
    refine ⟨fun heq ↦ ?_, fun hj ↦ by subst hj; simp [lam₀]⟩
    by_contra hj
    have hne : j.rev ≠ z₀ := fun h ↦ hj (by simpa using congrArg Fin.rev h)
    exact (hG.eigenvaluesInc_zero_lt_of_ne hM hne).ne heq
  rw [hfilt, Finset.card_singleton]

/-- **Geometric simplicity of the ground-state eigenspace**: for any generalized Laplacian `M` of a
finite connected simple graph `G`, any nonzero ground-state eigenvector `v` spans the ground-state
eigenspace (`∀ w, M *ᵥ w = λ₁ • w → ∃ a, w = a • v`). -/
theorem Connected.exists_eq_smul_of_mulVec_eq_eigenvaluesInc_zero {G : SimpleGraph V}
    (hG : G.Connected) {M : Matrix V V ℝ} (hM : G.IsGeneralizedLaplacian M) {v w : V → ℝ}
    (hv : v ≠ 0)
    (hMv : M *ᵥ v = hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ • v)
    (hMw : M *ᵥ w = hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ • w) :
    ∃ a : ℝ, w = a • v := by
  have hA_irr := shiftedGenLapMatrix_isIrreducible hG hM
  have hAu : ∀ {u : V → ℝ},
      M *ᵥ u = hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ • u →
        shiftedGenLapMatrix M *ᵥ u = Matrix.perronRoot (shiftedGenLapMatrix M) • u :=
    fun {u} hMu ↦ by
      rw [shiftedGenLapMatrix_mulVec, hMu, eigenvaluesInc_zero_eq_shift_sub_perronRoot hG hM,
        ← sub_smul, sub_sub_cancel]
  obtain ⟨c₁, hc₁⟩ := Matrix.eq_smul_perronVec_of_mulVec_eq hA_irr (hAu hMv)
  obtain ⟨c₂, hc₂⟩ := Matrix.eq_smul_perronVec_of_mulVec_eq hA_irr (hAu hMw)
  have hc₁_ne : c₁ ≠ 0 := fun h0 ↦ hv (by simp [hc₁, h0])
  exact ⟨c₂ / c₁, by rw [hc₁, hc₂, smul_smul, div_mul_cancel₀ _ hc₁_ne]⟩

/-- **Uniqueness of nonnegative eigenvectors**: any nonzero entrywise nonnegative eigenvector `w`
of a generalized Laplacian `M` of a finite connected graph `G` is strictly positive everywhere and
corresponds to the ground-state eigenvalue `hM.isHermitian.eigenvaluesInc ⟨0, ...⟩`. -/
theorem Connected.pos_and_eq_eigenvaluesInc_zero_of_nonneg_eigenvector {G : SimpleGraph V}
    (hG : G.Connected) {M : Matrix V V ℝ} (hM : G.IsGeneralizedLaplacian M) {w : V → ℝ} {μ : ℝ}
    (hw_nn : 0 ≤ w) (hw_ne : w ≠ 0) (hMw : M *ᵥ w = μ • w) :
    (∀ x : V, 0 < w x) ∧
      μ = hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ := by
  have hA_irr := shiftedGenLapMatrix_isIrreducible hG hM
  have hAw : shiftedGenLapMatrix M *ᵥ w = (shiftedGenLapShift M - μ) • w := by
    rw [shiftedGenLapMatrix_mulVec, hMw, ← sub_smul]
  have hperron : shiftedGenLapShift M - μ = Matrix.perronRoot (shiftedGenLapMatrix M) :=
    Matrix.eigenvalue_eq_perronRoot_of_nonneg hA_irr hw_nn hw_ne hAw
  refine ⟨hA_irr.pos_of_mulVec_eq_smul hw_nn hw_ne hAw, ?_⟩
  rw [eigenvaluesInc_zero_eq_shift_sub_perronRoot hG hM, ← hperron]
  ring

/-- For a positive semidefinite generalized Laplacian `M` of a finite connected graph `G`
satisfying `M *ᵥ 1 = 0`, the smallest ascending eigenvalue equals `0` and all remaining ascending
eigenvalues are strictly positive. -/
theorem Connected.eigenvaluesInc_zero_eq_zero_and_pos_of_posSemidef {G : SimpleGraph V}
    (hG : G.Connected) {M : Matrix V V ℝ} (hM : G.IsGeneralizedLaplacian M)
    (hpsd : M.PosSemidef) (hone : M *ᵥ 1 = 0) :
    hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ = 0 ∧
      ∀ k : Fin (Fintype.card V), k ≠ ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ →
        0 < hM.isHermitian.eigenvaluesInc k := by
  let _ : Nonempty V := hG.nonempty
  set z₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩
  have hge : 0 ≤ hM.isHermitian.eigenvaluesInc z₀ := hpsd.eigenvaluesInc_nonneg z₀
  have hone_ne : (1 : V → ℝ) ≠ 0 := by
    obtain ⟨v₀⟩ := hG.nonempty
    intro h0; have hv₀ := congr_fun h0 v₀; simp at hv₀
  have hmem : (0 : ℝ) ∈ spectrum ℝ M :=
    Matrix.mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨1, hone_ne, by simpa using hone⟩
  rw [hM.isHermitian.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨v, hv⟩ := hmem
  let j := (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))).symm v
  have hj : hM.isHermitian.eigenvaluesInc j.rev = 0 := by
    simpa [Matrix.IsHermitian.eigenvalues, j] using hv
  have hle : hM.isHermitian.eigenvaluesInc z₀ ≤ 0 := by
    rw [← hj]
    exact hM.isHermitian.eigenvaluesInc_mono (Fin.zero_le _)
  have h0 : hM.isHermitian.eigenvaluesInc z₀ = 0 := le_antisymm hle hge
  refine ⟨h0, fun k hk ↦ ?_⟩
  rw [← h0]
  exact hG.eigenvaluesInc_zero_lt_of_ne hM hk

/-- For any generalized Laplacian `M` of a finite connected graph `G` satisfying `M *ᵥ 1 = 0`, the
smallest ascending eigenvalue equals `0` and all remaining ascending eigenvalues are strictly
positive. -/
theorem Connected.eigenvaluesInc_zero_eq_zero_and_pos_of_mulVec_one_eq_zero {G : SimpleGraph V}
    (hG : G.Connected) {M : Matrix V V ℝ} (hM : G.IsGeneralizedLaplacian M) (hone : M *ᵥ 1 = 0) :
    hM.isHermitian.eigenvaluesInc ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ = 0 ∧
      ∀ k : Fin (Fintype.card V), k ≠ ⟨0, Fintype.card_pos_iff.mpr hG.nonempty⟩ →
        0 < hM.isHermitian.eigenvaluesInc k :=
  hG.eigenvaluesInc_zero_eq_zero_and_pos_of_posSemidef hM
    (hM.posSemidef_of_mulVec_one_eq_zero hone) hone

end ConnectedGeneralizedLaplacian

/-! ### 3. Das's Neighborhood-Union Upper Bound on the Maximum Laplacian Eigenvalue -/

section MaxNeighborUnion

/-- Maximum cardinality of the union of open neighborhoods `N_G(u) ∪ N_G(v)` over all adjacent
vertex pairs `G.Adj u v` of a finite simple graph `G` (evaluating to `0` when `G` is edgeless). -/
noncomputable def maxNeighborUnionCard {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ :=
  let _ := Classical.decEq V
  let _ := Classical.decRel G.Adj
  (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).sup fun p ↦
    (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card

/-- Definitional unfolding of `SimpleGraph.maxNeighborUnionCard`. -/
lemma maxNeighborUnionCard_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.maxNeighborUnionCard =
      (Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2).sup fun p ↦
        (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card := by
  unfold maxNeighborUnionCard
  rcases Subsingleton.elim (Classical.decEq V) ‹DecidableEq V› with ⟨⟩
  rcases Subsingleton.elim (Classical.decRel G.Adj) ‹DecidableRel G.Adj› with ⟨⟩
  rfl

/-- On an edgeless graph `⊥`, `SimpleGraph.maxNeighborUnionCard` equals `0`. -/
@[simp]
theorem maxNeighborUnionCard_bot {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).maxNeighborUnionCard = 0 := by
  classical
  rw [maxNeighborUnionCard_def]
  simp

/-- `SimpleGraph.maxNeighborUnionCard` never exceeds the total number of vertices `Fintype.card V`.
-/
theorem maxNeighborUnionCard_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.maxNeighborUnionCard ≤ Fintype.card V := by
  classical
  rw [maxNeighborUnionCard_def]
  exact Finset.sup_le fun _ _ ↦ Finset.card_le_univ _

/-- For every edge `G.Adj u v`, `|N_G(u) ∪ N_G(v)| ≤ G.maxNeighborUnionCard`. -/
theorem le_maxNeighborUnionCard_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) :
    (G.neighborFinset u ∪ G.neighborFinset v).card ≤ G.maxNeighborUnionCard := by
  rw [maxNeighborUnionCard_def]
  exact Finset.le_sup (f := fun p : V × V ↦ (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ (u, v), h⟩)

/-- If every vertex of `G` has degree at most `d`, then `G.maxNeighborUnionCard ≤ 2 * d`. -/
theorem maxNeighborUnionCard_le_two_mul_of_forall_degree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    G.maxNeighborUnionCard ≤ 2 * d := by
  classical
  rw [maxNeighborUnionCard_def]
  refine Finset.sup_le fun p _ ↦ ?_
  calc (G.neighborFinset p.1 ∪ G.neighborFinset p.2).card
        ≤ (G.neighborFinset p.1).card + (G.neighborFinset p.2).card := Finset.card_union_le _ _
    _ = G.degree p.1 + G.degree p.2 := rfl
    _ ≤ d + d := Nat.add_le_add (hd p.1) (hd p.2)
    _ = 2 * d := (two_mul d).symm

/-- On any nontrivial finite vertex set, the complete graph `⊤` satisfies
`(⊤ : SimpleGraph V).maxNeighborUnionCard = Fintype.card V`. -/
theorem maxNeighborUnionCard_top {V : Type*} [Fintype V] [Nontrivial V] :
    (⊤ : SimpleGraph V).maxNeighborUnionCard = Fintype.card V := by
  classical
  refine le_antisymm (maxNeighborUnionCard_le_card _) ?_
  obtain ⟨u, v, huv⟩ := exists_pair_ne V
  have huniv :
      (⊤ : SimpleGraph V).neighborFinset u ∪ (⊤ : SimpleGraph V).neighborFinset v =
        Finset.univ := by
    ext w
    simp only [Finset.mem_union, mem_neighborFinset, top_adj, Finset.mem_univ, iff_true]
    by_cases hwu : u = w
    · exact Or.inr fun hvw ↦ huv (hwu.trans hvw.symm)
    · exact Or.inl hwu
  have hadj : (⊤ : SimpleGraph V).Adj u v := by simpa using huv
  have hle := le_maxNeighborUnionCard_of_adj (⊤ : SimpleGraph V) hadj
  rwa [huniv, Finset.card_univ] at hle

private lemma Iso.maxNeighborUnionCard_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.maxNeighborUnionCard ≤ H.maxNeighborUnionCard := by
  classical
  rw [maxNeighborUnionCard_def]
  refine Finset.sup_le fun p hp ↦ ?_
  have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
  have hmap :
      (G.neighborFinset p.1 ∪ G.neighborFinset p.2).map e.toEquiv.toEmbedding =
        H.neighborFinset (e p.1) ∪ H.neighborFinset (e p.2) := by
    ext w
    simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv, Finset.mem_union,
      mem_neighborFinset]
    refine ⟨?_, fun hw ↦ ⟨e.symm w, ?_, by simp⟩⟩
    · rintro ⟨a, ha | ha, rfl⟩
      · exact Or.inl (e.map_adj_iff.mpr ha)
      · exact Or.inr (e.map_adj_iff.mpr ha)
    · rcases hw with hw | hw
      · exact Or.inl (e.map_adj_iff.mp (by simpa using hw))
      · exact Or.inr (e.map_adj_iff.mp (by simpa using hw))
  rw [← Finset.card_map e.toEquiv.toEmbedding, hmap]
  exact le_maxNeighborUnionCard_of_adj H (e.map_adj_iff.mpr hadj)

/-- `SimpleGraph.maxNeighborUnionCard` is invariant under graph isomorphism. -/
theorem Iso.maxNeighborUnionCard_eq {V W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) :
    G.maxNeighborUnionCard = H.maxNeighborUnionCard :=
  le_antisymm e.maxNeighborUnionCard_le e.symm.maxNeighborUnionCard_le

/-- **Das's neighborhood-union upper bound** (Das, 2003): for every finite nonempty simple graph
`G`, `G.largestLapEigenvalue ≤ G.maxNeighborUnionCard`. -/
theorem largestLapEigenvalue_le_maxNeighborUnionCard {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.largestLapEigenvalue ≤ (G.maxNeighborUnionCard : ℝ) := by
  by_cases hμ : G.largestLapEigenvalue ≤ 0
  · exact hμ.trans (Nat.cast_nonneg _)
  push Not at hμ
  have hn : 0 < Fintype.card V := Fintype.card_pos
  let hH := G.isHermitian_lapMatrix ℝ
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  let i₀ : V := e ⟨0, hn⟩
  let x : V → ℝ := ⇑(hH.eigenvectorBasis i₀)
  have hx_ne : x ≠ 0 := fun h0 ↦ by
    have hnorm := hH.eigenvectorBasis.orthonormal.1 i₀
    have hz : hH.eigenvectorBasis i₀ = 0 := PiLp.ext fun v ↦ congr_fun h0 v
    simp [hz] at hnorm
  have hx_eig : G.lapMatrix ℝ *ᵥ x = G.largestLapEigenvalue • x := by
    have heq : hH.eigenvalues i₀ = G.largestLapEigenvalue := by
      rw [largestLapEigenvalue_def, lapEigenvalues_def]
      simp [Matrix.IsHermitian.eigenvalues, i₀, e]
    simpa [heq, x] using hH.mulVec_eigenvectorBasis i₀
  have hLx_ne : G.lapMatrix ℝ *ᵥ x ≠ 0 := by
    rw [hx_eig]
    exact smul_ne_zero hμ.ne' hx_ne
  let S : Finset (V × V) := Finset.univ.filter fun p : V × V ↦ G.Adj p.1 p.2
  have hS : S.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro hemp
    apply hLx_ne
    rw [G.lapMatrix_mulVec_eq_zero_iff_forall_adj]
    intro u v huv
    have hmem : (u, v) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩
    rw [hemp] at hmem
    simp at hmem
  obtain ⟨⟨i, j⟩, hijS, hmax⟩ := Finset.exists_max_image S (fun p : V × V ↦ x p.1 - x p.2) hS
  have hij : G.Adj i j := (Finset.mem_filter.mp hijS).2
  have hmax_adj : ∀ {u v : V}, G.Adj u v → x u - x v ≤ x i - x j := fun {u v} huv ↦
    hmax (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩)
  have hpos : 0 < x i - x j := by
    by_contra hle
    push Not at hle
    apply hLx_ne
    rw [G.lapMatrix_mulVec_eq_zero_iff_forall_adj]
    intro u v huv
    have h1 : x u - x v ≤ 0 := (hmax_adj huv).trans hle
    have h2 : x v - x u ≤ 0 := (hmax_adj huv.symm).trans hle
    linarith
  have hdiff :
      G.largestLapEigenvalue * (x i - x j) =
        (∑ u ∈ G.neighborFinset i, (x i - x u)) + ∑ v ∈ G.neighborFinset j, (x v - x j) := by
    have hi := congr_fun hx_eig i
    have hj := congr_fun hx_eig j
    rw [G.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul] at hi hj
    calc G.largestLapEigenvalue * (x i - x j)
          = G.largestLapEigenvalue * x i - G.largestLapEigenvalue * x j := mul_sub _ _ _
      _ = (∑ u ∈ G.neighborFinset i, (x i - x u)) - ∑ v ∈ G.neighborFinset j, (x j - x v) := by
            rw [hi, hj]
      _ = (∑ u ∈ G.neighborFinset i, (x i - x u)) + ∑ v ∈ G.neighborFinset j, (x v - x j) := by
            rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
            congr 1
            exact Finset.sum_congr rfl fun v _ ↦ neg_sub _ _
  let U : Finset V := G.neighborFinset i ∪ G.neighborFinset j
  let f : V → ℝ := fun w ↦
    (if w ∈ G.neighborFinset i then x i - x w else 0) +
      (if w ∈ G.neighborFinset j then x w - x j else 0)
  have hU_sum :
      ∑ w ∈ U, f w =
        (∑ u ∈ G.neighborFinset i, (x i - x u)) + ∑ v ∈ G.neighborFinset j, (x v - x j) := by
    simp only [f, Finset.sum_add_distrib, Finset.sum_ite_mem]
    rw [Finset.inter_eq_right.mpr Finset.subset_union_left,
      Finset.inter_eq_right.mpr Finset.subset_union_right]
  have hf_le : ∀ w ∈ U, f w ≤ x i - x j := fun w hw ↦ by
    rcases Finset.mem_union.mp hw with hwi | hwj
    · by_cases hwj : w ∈ G.neighborFinset j
      · simp only [f, hwi, hwj, ↓reduceIte]; linarith
      · simp only [f, hwi, hwj, ↓reduceIte, add_zero]
        exact hmax_adj ((G.mem_neighborFinset i w).mp hwi)
    · by_cases hwi : w ∈ G.neighborFinset i
      · simp only [f, hwi, hwj, ↓reduceIte]; linarith
      · simp only [f, hwi, hwj, ↓reduceIte, zero_add]
        exact hmax_adj ((G.mem_neighborFinset j w).mp hwj).symm
  have hmul_le : G.largestLapEigenvalue * (x i - x j) ≤ (U.card : ℝ) * (x i - x j) := by
    rw [hdiff, ← hU_sum]
    calc ∑ w ∈ U, f w ≤ ∑ _w ∈ U, (x i - x j) := Finset.sum_le_sum hf_le
      _ = (U.card : ℝ) * (x i - x j) := by rw [Finset.sum_const, nsmul_eq_mul]
  exact (le_of_mul_le_mul_right hmul_le hpos).trans
    (Nat.cast_le.mpr (le_maxNeighborUnionCard_of_adj G hij))

/-- On any nonempty finite vertex set, the largest ascending eigenvalue of `G.lapMatrix ℝ` is
bounded above by `G.maxNeighborUnionCard`. -/
theorem eigenvaluesInc_last_lapMatrix_le_maxNeighborUnionCard {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.isHermitian_lapMatrix ℝ).eigenvaluesInc
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ ≤
      (G.maxNeighborUnionCard : ℝ) := by
  have heq : (G.isHermitian_lapMatrix ℝ).eigenvaluesInc
        ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ =
      G.largestLapEigenvalue := by
    rw [Matrix.IsHermitian.eigenvaluesInc_def, largestLapEigenvalue_def, lapEigenvalues_def]
    congr 1
    ext
    simp only [Fin.val_rev]
    have := Fintype.card_pos (α := V)
    omega
  rw [heq]
  exact largestLapEigenvalue_le_maxNeighborUnionCard G

end MaxNeighborUnion

/-! ### 4. Concrete Benchmark and Sharpness Witnesses -/

section Witnesses

/-- **Disconnected sharpness witness**: on the disconnected two-vertex edgeless graph
`⊥ : SimpleGraph (Fin 2)`, the combinatorial Laplacian has root multiplicity `2` at its smallest
eigenvalue `0`, showing that `G.Connected` is essential in
`SimpleGraph.Connected.rootMultiplicity_eigenvaluesInc_zero_eq_one`. -/
theorem rootMultiplicity_zero_lapMatrix_bot_fin_two :
    ((⊥ : SimpleGraph (Fin 2)).lapMatrix ℝ).charpoly.rootMultiplicity 0 = 2 := by
  rw [lapMatrix_bot, Matrix.charpoly_zero, Fintype.card_fin]
  have hX : (Polynomial.X : ℝ[X]) ^ 2 = (Polynomial.X - Polynomial.C 0) ^ 2 := by simp
  rw [hX, Polynomial.rootMultiplicity_X_sub_C_pow]

/-- Non-zero-row-sum generalized Laplacian witness `[[1, -1], [-1, 3]]` on
`⊤ : SimpleGraph (Fin 2)`. -/
def genLapFinTwoWitness : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![1, -1], ![-1, 3]]

/-- `SimpleGraph.genLapFinTwoWitness` is a generalized Laplacian of `⊤ : SimpleGraph (Fin 2)`. -/
theorem isGeneralizedLaplacian_genLapFinTwoWitness :
    (⊤ : SimpleGraph (Fin 2)).IsGeneralizedLaplacian genLapFinTwoWitness := by
  rw [isGeneralizedLaplacian_iff]
  refine ⟨?_, fun x y hne hnadj ↦ (hnadj (by simpa using hne)).elim, fun x y hne _ ↦ ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [genLapFinTwoWitness]
  · fin_cases x <;> fin_cases y
    · exact (hne rfl).elim
    · simp [genLapFinTwoWitness]
    · simp [genLapFinTwoWitness]
    · exact (hne rfl).elim

/-- `SimpleGraph.genLapFinTwoWitness` does not annihilate the all-ones vector, witnessing that
`SimpleGraph.IsGeneralizedLaplacian` strictly generalizes zero-row-sum combinatorial Laplacians. -/
theorem genLapFinTwoWitness_mulVec_one_ne_zero :
    genLapFinTwoWitness *ᵥ (1 : Fin 2 → ℝ) ≠ 0 := by
  intro h0
  have h1 := congr_fun h0 1
  simp only [genLapFinTwoWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_one, Matrix.cons_val_zero, Pi.one_apply, mul_one, Pi.zero_apply] at h1
  norm_num at h1

/-- On the triangle `⊤ : SimpleGraph (Fin 3)`, `SimpleGraph.maxNeighborUnionCard` equals `3`. -/
theorem maxNeighborUnionCard_top_fin_three :
    (⊤ : SimpleGraph (Fin 3)).maxNeighborUnionCard = 3 := by
  rw [maxNeighborUnionCard_top, Fintype.card_fin]

/-- **Tightness of Das's bound on `K₃`**: `(⊤ : SimpleGraph (Fin 3)).largestLapEigenvalue = 3`,
matching `SimpleGraph.maxNeighborUnionCard_top_fin_three`. -/
theorem largestLapEigenvalue_top_fin_three_tight :
    (⊤ : SimpleGraph (Fin 3)).largestLapEigenvalue = 3 := by
  refine le_antisymm ?_ ?_
  · have hle := largestLapEigenvalue_le_maxNeighborUnionCard (⊤ : SimpleGraph (Fin 3))
    rwa [maxNeighborUnionCard_top_fin_three] at hle
  · let u : Fin 3 → ℝ := ![1, -1, 0]
    have hu_pos : 0 < u ⬝ᵥ u := by
      simp [u, dotProduct, Fin.sum_univ_three]
    have heig : (⊤ : SimpleGraph (Fin 3)).lapMatrix ℝ *ᵥ u = (3 : ℝ) • u := by
      ext i
      fin_cases i <;>
        simp [u, lapMatrix, degMatrix, IsRegularOfDegree.top.degree_eq,
          Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
        norm_num
    have hray := (⊤ : SimpleGraph (Fin 3)).dotProduct_mulVec_lapMatrix_le u
    rw [heig, dotProduct_smul, smul_eq_mul] at hray
    exact le_of_mul_le_mul_right hray hu_pos

/-- On `⊤ : SimpleGraph (Fin 3)`, Das's neighborhood-union bound `3` is strictly tighter than the
maximum-degree bound `2 * degree v = 4` at every vertex `v : Fin 3`. -/
theorem maxNeighborUnionCard_top_fin_three_lt_two_mul_degree (v : Fin 3) :
    (⊤ : SimpleGraph (Fin 3)).maxNeighborUnionCard < 2 * (⊤ : SimpleGraph (Fin 3)).degree v := by
  rw [maxNeighborUnionCard_top_fin_three, IsRegularOfDegree.top.degree_eq v, Fintype.card_fin]
  omega

end Witnesses

end SimpleGraph
