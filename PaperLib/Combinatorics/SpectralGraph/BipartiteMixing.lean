/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum

import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Block Bipartite Matrix Spectra and Haemers' Bipartite Expander Mixing Lemma

This module develops block spectral identities for bipartite off-diagonal matrices
`fromBlocks 0 N Nᵀ 0`, affine spectral shifts of real symmetric matrices, biadjacency spectral
identities on `L ⊕ R`, root-multiset bounds on ordered adjacency eigenvalues, and Haemers'
bipartite expander mixing lemma for `k`-regular bipartite simple graphs, together with concrete
`[Nontrivial]` witnesses on `K₂,₂` and `K₂ ⊔ K₂`.

## Main declarations

- **Block bipartite matrix spectrum & affine shift (`Matrix`)**:
  `Matrix.charpoly_fromBlocks_zero_transpose`,
  `Matrix.roots_charpoly_fromBlocks_zero_transpose`,
  `Matrix.roots_charpoly_smul_one_add_smul`.
- **Biadjacency matrices & root-multiset eigenvalue bounds (`SimpleGraph`)**:
  `SimpleGraph.biadjMatrix`, `SimpleGraph.biadjMatrix_def`, `SimpleGraph.biadjMatrix_apply`,
  `SimpleGraph.adjMatrix_eq_fromBlocks_biadjMatrix`,
  `SimpleGraph.charpoly_adjMatrix_eq_biadjMatrix_comp_sq_of_card_eq`,
  `SimpleGraph.roots_charpoly_adjMatrix_eq_biadjMatrix_of_card_eq`,
  `SimpleGraph.roots_charpoly_adjMatrix_eq_biadjMatrix`,
  `SimpleGraph.adjEigenvalues_eq_of_roots_charpoly_eq`,
  `SimpleGraph.adjEigenvalues_le_of_countP_roots_charpoly_le`,
  `SimpleGraph.le_adjEigenvalues_of_le_countP_roots_charpoly`,
  `SimpleGraph.adjEigenvalues_one_le_of_roots_charpoly_eq_cons`,
  `SimpleGraph.adjEigenvalues_one_le_of_biadjMatrix_roots_eq_cons`.
- **Bipartite edge counts & Haemers' bipartite expander mixing lemma (`SimpleGraph`)**:
  `SimpleGraph.bipartiteEdgeCount`, `SimpleGraph.bipartiteEdgeCount_def`,
  `SimpleGraph.bipartiteEdgeCount_empty_left`, `SimpleGraph.bipartiteEdgeCount_empty_right`,
  `SimpleGraph.bipartiteEdgeCount_comm`, `SimpleGraph.bipartiteEdgeCount_bot`,
  `SimpleGraph.bipartiteEdgeCount_eq_sum_left`, `SimpleGraph.bipartiteEdgeCount_eq_sum_right`,
  `SimpleGraph.bipartiteEdgeCount_eq_sum_indicator`,
  `SimpleGraph.bipartiteEdgeCount_map_inl_inr`,
  `SimpleGraph.bipartite_expander_mixing`,
  `SimpleGraph.bipartite_expander_mixing_sum`.
- **Concrete `[Nontrivial]` witnesses (`SimpleGraph`)**:
  `SimpleGraph.comap_isLeft_top_eq_completeBipartiteGraph`,
  `SimpleGraph.roots_charpoly_completeBipartiteGraph_fin_two`,
  `SimpleGraph.adjEigenvalues_one_completeBipartiteGraph_fin_two`,
  `SimpleGraph.bipartite_expander_mixing_completeBipartiteGraph_fin_two_eq`,
  `SimpleGraph.bipartiteMatchingGraph`,
  `SimpleGraph.instDecidableRelBipartiteMatchingGraphAdj`,
  `SimpleGraph.biadjMatrix_bipartiteMatchingGraph`,
  `SimpleGraph.roots_charpoly_bipartiteMatchingGraph`,
  `SimpleGraph.isRegularOfDegree_bipartiteMatchingGraph_fin_two`,
  `SimpleGraph.not_connected_bipartiteMatchingGraph_fin_two`,
  `SimpleGraph.roots_charpoly_bipartiteMatchingGraph_fin_two`,
  `SimpleGraph.adjEigenvalues_one_bipartiteMatchingGraph_fin_two`,
  `SimpleGraph.bipartite_expander_mixing_bipartiteMatchingGraph_fin_two_eq`.

## References

* Sam Spiro, Sam Adriaensen, Sam Mattheus, *Incidence-free sets and edge domination in incidence
  graphs*, arXiv:2211.14339 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix Polynomial

/-! ### 1. Block Bipartite Matrix Spectrum and Affine Spectral Shifts -/

namespace Matrix

section BlockBipartiteCharpoly

variable {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]

/-- Over any commutative ring `R`, the characteristic polynomial of the off-diagonal symmetric
block matrix `fromBlocks 0 N Nᵀ 0` satisfies
`(fromBlocks 0 N Nᵀ 0).charpoly = (N * Nᵀ).charpoly.comp (X ^ 2)`. -/
theorem charpoly_fromBlocks_zero_transpose (N : Matrix ι ι R) :
    (Matrix.fromBlocks (0 : Matrix ι ι R) N Nᵀ 0).charpoly =
      (N * Nᵀ).charpoly.comp (Polynomial.X ^ 2) := by
  let A : Matrix ι ι R[X] := (Polynomial.X : R[X]) • (1 : Matrix ι ι R[X])
  let B : Matrix ι ι R[X] := -(N.map Polynomial.C)
  let C : Matrix ι ι R[X] := -(Nᵀ.map Polynomial.C)
  have hchar : (Matrix.fromBlocks (0 : Matrix ι ι R) N Nᵀ 0).charmatrix =
      Matrix.fromBlocks A B C A := by
    ext (i | i) (j | j)
    · by_cases hij : i = j
      · subst hij
        simp [A, Matrix.charmatrix_apply_eq]
      · simp [A, Matrix.charmatrix_apply_ne, hij]
    · simp [B, Matrix.charmatrix_apply_ne]
    · simp [C, Matrix.charmatrix_apply_ne]
    · by_cases hij : i = j
      · subst hij
        simp [A, Matrix.charmatrix_apply_eq]
      · simp [A, Matrix.charmatrix_apply_ne, hij]
  have hAC : Commute A C := by
    rw [Commute, SemiconjBy]
    simp [A]
  have hblock : A * A - C * B =
      (Nᵀ * N).charmatrix.map (Polynomial.compRingHom (Polynomial.X ^ 2)) := by
    have hAA : A * A = (Polynomial.X ^ 2 : R[X]) • (1 : Matrix ι ι R[X]) := by
      simp [A, smul_smul, sq]
    have hCB : C * B = (Nᵀ * N).map Polynomial.C := by
      simp [B, C, Matrix.map_mul]
    rw [hAA, hCB]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
        Matrix.map_apply, Matrix.charmatrix_apply_eq, Polynomial.coe_compRingHom_apply,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
    · simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_ne hij, smul_zero, zero_sub,
        Matrix.map_apply, Matrix.charmatrix_apply_ne _ _ _ hij, Polynomial.coe_compRingHom_apply,
        Polynomial.neg_comp, Polynomial.C_comp]
  calc
    (Matrix.fromBlocks (0 : Matrix ι ι R) N Nᵀ 0).charpoly
        = (Matrix.fromBlocks A B C A).det := by rw [Matrix.charpoly, hchar]
    _ = (A * A - C * B).det := Matrix.det_fromBlocks_of_commute_left hAC
    _ = ((Nᵀ * N).charmatrix.map (Polynomial.compRingHom (Polynomial.X ^ 2))).det := by
          rw [hblock]
    _ = (Polynomial.compRingHom (Polynomial.X ^ 2)) (Nᵀ * N).charmatrix.det := by
          rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]
    _ = (Nᵀ * N).charpoly.comp (Polynomial.X ^ 2) := rfl
    _ = (N * Nᵀ).charpoly.comp (Polynomial.X ^ 2) := by rw [Matrix.charpoly_mul_comm]

end BlockBipartiteCharpoly

section RealBipartiteSpectrum

/-- Over `ℝ`, the real root multiset of `(fromBlocks 0 N Nᵀ 0).charpoly` consists of the positive
and negative square roots of the eigenvalues of `N * Nᵀ`, counted with multiplicity. -/
theorem roots_charpoly_fromBlocks_zero_transpose {ι : Type*} [Fintype ι] [DecidableEq ι]
    (N : Matrix ι ι ℝ) :
    (Matrix.fromBlocks (0 : Matrix ι ι ℝ) N Nᵀ 0).charpoly.roots =
      (N * Nᵀ).charpoly.roots.map Real.sqrt +
        (N * Nᵀ).charpoly.roots.map (fun x ↦ -Real.sqrt x) := by
  let hNN := Matrix.isHermitian_mul_conjTranspose_self N
  have hchar : (Matrix.fromBlocks (0 : Matrix ι ι ℝ) N Nᵀ 0).charpoly =
      (∏ i : ι, (Polynomial.X - Polynomial.C (Real.sqrt (hNN.eigenvalues i)))) *
        ∏ i : ι, (Polynomial.X - Polynomial.C (-Real.sqrt (hNN.eigenvalues i))) := by
    rw [charpoly_fromBlocks_zero_transpose, ← Matrix.conjTranspose_eq_transpose_of_trivial,
      hNN.charpoly_eq, Polynomial.prod_comp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hsq : (Real.sqrt (hNN.eigenvalues i)) ^ 2 = hNN.eigenvalues i :=
      Real.sq_sqrt (Matrix.eigenvalues_self_mul_conjTranspose_nonneg N i)
    simp only [Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp, RCLike.ofReal_real_eq_id,
      id_eq]
    conv_lhs => rw [← hsq]
    simp only [sq, map_neg, map_mul]
    ring
  have hp1_ne : (∏ i : ι, (Polynomial.X - Polynomial.C (Real.sqrt (hNN.eigenvalues i)))) ≠ 0 := by
    simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have hp2_ne :
      (∏ i : ι, (Polynomial.X - Polynomial.C (-Real.sqrt (hNN.eigenvalues i)))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [hchar, Polynomial.roots_mul (mul_ne_zero hp1_ne hp2_ne),
    Polynomial.roots_prod _ _ hp1_ne, Polynomial.roots_prod _ _ hp2_ne]
  have hroots : (N * Nᵀ).charpoly.roots = Multiset.map hNN.eigenvalues Finset.univ.val := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    simpa [Function.comp_def] using hNN.roots_charpoly_eq_eigenvalues
  rw [hroots, Multiset.map_map, Multiset.map_map]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rfl

/-- Affine shift of the real spectrum of a Hermitian matrix: for any `a, b : ℝ` (including `b = 0`),
the characteristic-polynomial roots of `a • 1 + b • A` are obtained by applying `x ↦ a + b * x` to
the roots of `A.charpoly`. -/
theorem roots_charpoly_smul_one_add_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (a b : ℝ) :
    (a • (1 : Matrix ι ι ℝ) + b • A).charpoly.roots =
      A.charpoly.roots.map (fun x ↦ a + b * x) := by
  have hdiag : a • (1 : Matrix ι ι ℝ) + b • Matrix.diagonal (RCLike.ofReal ∘ hA.eigenvalues) =
      Matrix.diagonal fun i ↦ a + b * hA.eigenvalues i := by
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [Matrix.diagonal_apply_eq]
    · simp [hij, Matrix.diagonal_apply_ne]
  have hmat : a • (1 : Matrix ι ι ℝ) + b • A =
      Unitary.conjStarAlgAut ℝ _ hA.eigenvectorUnitary
        (Matrix.diagonal fun i ↦ a + b * hA.eigenvalues i) := by
    rw [← hdiag, map_add, map_smul, map_smul, map_one, ← hA.spectral_theorem]
  have hchar : (a • (1 : Matrix ι ι ℝ) + b • A).charpoly =
      ∏ i : ι, (Polynomial.X - Polynomial.C (a + b * hA.eigenvalues i)) := by
    rw [hmat, Unitary.conjStarAlgAut_apply, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc]
    simp [Matrix.charpoly_diagonal]
  have hprod_ne :
      (∏ i : ι, (Polynomial.X - Polynomial.C (a + b * hA.eigenvalues i))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ Polynomial.X_sub_C_ne_zero _
  rw [hchar, Polynomial.roots_prod _ _ hprod_ne]
  have hroots : A.charpoly.roots = Multiset.map hA.eigenvalues Finset.univ.val := by
    simpa [Function.comp_def] using hA.roots_charpoly_eq_eigenvalues
  rw [hroots, Multiset.map_map]
  simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  rfl

end RealBipartiteSpectrum

end Matrix

/-! ### 2. Biadjacency Matrices and Root-Multiset Spectral Bounds -/

namespace SimpleGraph

section BiadjMatrix

variable {L R : Type*}

/-- The real biadjacency matrix `N : Matrix L R ℝ` of a graph `G : SimpleGraph (L ⊕ R)`, whose
`(l, r)`-entry is `1` if `G.Adj (Sum.inl l) (Sum.inr r)` and `0` otherwise. -/
def biadjMatrix (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] : Matrix L R ℝ :=
  Matrix.of fun l r ↦ if G.Adj (Sum.inl l) (Sum.inr r) then 1 else 0

/-- Definitional unfolding of `SimpleGraph.biadjMatrix`. -/
theorem biadjMatrix_def (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] :
    G.biadjMatrix = Matrix.of fun l r ↦ if G.Adj (Sum.inl l) (Sum.inr r) then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `SimpleGraph.biadjMatrix`. -/
@[simp]
theorem biadjMatrix_apply (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj] (l : L) (r : R) :
    G.biadjMatrix l r = if G.Adj (Sum.inl l) (Sum.inr r) then 1 else 0 :=
  rfl

/-- If `G : SimpleGraph (L ⊕ R)` has no edges within `L` or within `R`, then its real adjacency
matrix has block form `fromBlocks 0 G.biadjMatrix G.biadjMatrixᵀ 0`. -/
theorem adjMatrix_eq_fromBlocks_biadjMatrix (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj]
    (hL : ∀ l₁ l₂ : L, ¬ G.Adj (Sum.inl l₁) (Sum.inl l₂))
    (hR : ∀ r₁ r₂ : R, ¬ G.Adj (Sum.inr r₁) (Sum.inr r₂)) :
    G.adjMatrix ℝ = Matrix.fromBlocks 0 G.biadjMatrix G.biadjMatrixᵀ 0 := by
  ext (l₁ | r₁) (l₂ | r₂)
  · simp [adjMatrix_apply, hL l₁ l₂]
  · simp [adjMatrix_apply, biadjMatrix_apply]
  · simp [adjMatrix_apply, biadjMatrix_apply, G.adj_comm]
  · simp [adjMatrix_apply, hR r₁ r₂]

/-- For a bipartite graph `G : SimpleGraph (L ⊕ R)` with balanced parts
`Fintype.card L = Fintype.card R`, the characteristic polynomial of `G.adjMatrix ℝ` equals
`(G.biadjMatrix * G.biadjMatrixᵀ).charpoly.comp (X ^ 2)`. -/
theorem charpoly_adjMatrix_eq_biadjMatrix_comp_sq_of_card_eq
    [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj]
    (hL : ∀ l₁ l₂ : L, ¬ G.Adj (Sum.inl l₁) (Sum.inl l₂))
    (hR : ∀ r₁ r₂ : R, ¬ G.Adj (Sum.inr r₁) (Sum.inr r₂))
    (hcard : Fintype.card L = Fintype.card R) :
    (G.adjMatrix ℝ).charpoly =
      (G.biadjMatrix * G.biadjMatrixᵀ).charpoly.comp (Polynomial.X ^ 2) := by
  let e : L ≃ R := Fintype.equivOfCardEq hcard
  let f : L ⊕ L ≃ L ⊕ R := Equiv.sumCongr (Equiv.refl L) e
  let N : Matrix L L ℝ := G.biadjMatrix.submatrix id e
  have hreindex : Matrix.reindex f.symm f.symm (G.adjMatrix ℝ) =
      Matrix.fromBlocks (0 : Matrix L L ℝ) N Nᵀ 0 := by
    rw [adjMatrix_eq_fromBlocks_biadjMatrix G hL hR]
    ext (l₁ | l₁) (l₂ | l₂) <;> simp [f, N, Matrix.reindex_apply]
  have hNN : N * Nᵀ = G.biadjMatrix * G.biadjMatrixᵀ := by
    ext l₁ l₂
    simp only [N, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    exact Equiv.sum_comp e fun r ↦ G.biadjMatrix l₁ r * G.biadjMatrix l₂ r
  rw [← Matrix.charpoly_reindex f.symm (G.adjMatrix ℝ), hreindex,
    Matrix.charpoly_fromBlocks_zero_transpose N, hNN]

/-- For a bipartite graph `G : SimpleGraph (L ⊕ R)` with `Fintype.card L = Fintype.card R`, the
roots of `(G.adjMatrix ℝ).charpoly` are `±√μ` as `μ` ranges over the roots of
`(G.biadjMatrix * G.biadjMatrixᵀ).charpoly`. -/
theorem roots_charpoly_adjMatrix_eq_biadjMatrix_of_card_eq
    [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj]
    (hL : ∀ l₁ l₂ : L, ¬ G.Adj (Sum.inl l₁) (Sum.inl l₂))
    (hR : ∀ r₁ r₂ : R, ¬ G.Adj (Sum.inr r₁) (Sum.inr r₂))
    (hcard : Fintype.card L = Fintype.card R) :
    (G.adjMatrix ℝ).charpoly.roots =
      (G.biadjMatrix * G.biadjMatrixᵀ).charpoly.roots.map Real.sqrt +
        (G.biadjMatrix * G.biadjMatrixᵀ).charpoly.roots.map (fun x ↦ -Real.sqrt x) := by
  let e : L ≃ R := Fintype.equivOfCardEq hcard
  let f : L ⊕ L ≃ L ⊕ R := Equiv.sumCongr (Equiv.refl L) e
  let N : Matrix L L ℝ := G.biadjMatrix.submatrix id e
  have hreindex : Matrix.reindex f.symm f.symm (G.adjMatrix ℝ) =
      Matrix.fromBlocks (0 : Matrix L L ℝ) N Nᵀ 0 := by
    rw [adjMatrix_eq_fromBlocks_biadjMatrix G hL hR]
    ext (l₁ | l₁) (l₂ | l₂) <;> simp [f, N, Matrix.reindex_apply]
  have hNN : N * Nᵀ = G.biadjMatrix * G.biadjMatrixᵀ := by
    ext l₁ l₂
    simp only [N, Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq]
    exact Equiv.sum_comp e fun r ↦ G.biadjMatrix l₁ r * G.biadjMatrix l₂ r
  rw [← Matrix.charpoly_reindex f.symm (G.adjMatrix ℝ), hreindex,
    Matrix.roots_charpoly_fromBlocks_zero_transpose N, hNN]

/-- Specialization of `SimpleGraph.roots_charpoly_adjMatrix_eq_biadjMatrix_of_card_eq` to a
bipartite graph on `ι ⊕ ι`. -/
theorem roots_charpoly_adjMatrix_eq_biadjMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : SimpleGraph (ι ⊕ ι)) [DecidableRel G.Adj]
    (hL : ∀ l₁ l₂ : ι, ¬ G.Adj (Sum.inl l₁) (Sum.inl l₂))
    (hR : ∀ r₁ r₂ : ι, ¬ G.Adj (Sum.inr r₁) (Sum.inr r₂)) :
    (G.adjMatrix ℝ).charpoly.roots =
      (G.biadjMatrix * G.biadjMatrixᵀ).charpoly.roots.map Real.sqrt +
        (G.biadjMatrix * G.biadjMatrixᵀ).charpoly.roots.map (fun x ↦ -Real.sqrt x) :=
  roots_charpoly_adjMatrix_eq_biadjMatrix_of_card_eq G hL hR rfl

end BiadjMatrix

section RootMultisetBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- If `f : Fin (Fintype.card V) → ℝ` is nonincreasing and its image multiset equals the root
multiset of `(G.adjMatrix ℝ).charpoly`, then `G.adjEigenvalues = f`. -/
theorem adjEigenvalues_eq_of_roots_charpoly_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : Fin (Fintype.card V) → ℝ) (hf : Antitone f)
    (hroots : (G.adjMatrix ℝ).charpoly.roots = Multiset.map f Finset.univ.val) :
    G.adjEigenvalues = f := by
  have hsort := G.isHermitian_adjMatrix_real.sort_roots_charpoly_eq_eigenvalues₀
  rw [hroots, Fin.univ_val_map, Multiset.map_coe, List.map_ofFn] at hsort
  have hcomp : ((RCLike.re (K := ℝ)) ∘ f) = f := by
    ext i
    simp
  rw [hcomp, Multiset.coe_sort, List.mergeSort_of_pairwise (by
    simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]
    exact hf.sortedGE_ofFn)] at hsort
  rw [adjEigenvalues_def]
  exact List.ofFn_inj.mp hsort.symm

/-- If at most `i.val` roots of `(G.adjMatrix ℝ).charpoly` (counted with multiplicity) are strictly
greater than `μ`, then `G.adjEigenvalues i ≤ μ`. -/
theorem adjEigenvalues_le_of_countP_roots_charpoly_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) {μ : ℝ}
    (hcount : (G.adjMatrix ℝ).charpoly.roots.countP (fun x ↦ decide (μ < x)) ≤ i.val) :
    G.adjEigenvalues i ≤ μ := by
  by_contra hlt
  push Not at hlt
  have hsub : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j.val ≤ i.val) ⊆
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ μ < G.adjEigenvalues j) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    exact hlt.trans_le (G.adjEigenvalues_antitone hj)
  have hcard_le : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j.val ≤ i.val).card =
      i.val + 1 := by
    have hset : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j.val ≤ i.val) =
        Finset.Iic i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic, Fin.le_def]
    rw [hset, Fin.card_Iic]
  have hcount_eq : (G.adjMatrix ℝ).charpoly.roots.countP (fun x ↦ decide (μ < x)) =
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ μ < G.adjEigenvalues j).card := by
    rw [G.roots_charpoly_adjMatrix_real, Multiset.countP_map]
    simp only [decide_eq_true_eq]
    rfl
  have hle_card : i.val + 1 ≤
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ μ < G.adjEigenvalues j).card :=
    hcard_le ▸ Finset.card_le_card hsub
  omega

/-- If at least `i.val + 1` roots of `(G.adjMatrix ℝ).charpoly` (counted with multiplicity) are at
least `μ`, then `μ ≤ G.adjEigenvalues i`. -/
theorem le_adjEigenvalues_of_le_countP_roots_charpoly (G : SimpleGraph V) [DecidableRel G.Adj]
    (i : Fin (Fintype.card V)) {μ : ℝ}
    (hcount : i.val + 1 ≤ (G.adjMatrix ℝ).charpoly.roots.countP (fun x ↦ decide (μ ≤ x))) :
    μ ≤ G.adjEigenvalues i := by
  by_contra hlt
  push Not at hlt
  have hsub : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ μ ≤ G.adjEigenvalues j) ⊆
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j.val < i.val) := by
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    by_contra hge
    push Not at hge
    have : G.adjEigenvalues j ≤ G.adjEigenvalues i := G.adjEigenvalues_antitone hge
    linarith
  have hcard_lt : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j.val < i.val).card =
      i.val := by
    have hset : (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j.val < i.val) =
        Finset.Iio i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio, Fin.lt_def]
    rw [hset, Fin.card_Iio]
  have hcount_eq : (G.adjMatrix ℝ).charpoly.roots.countP (fun x ↦ decide (μ ≤ x)) =
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ μ ≤ G.adjEigenvalues j).card := by
    rw [G.roots_charpoly_adjMatrix_real, Multiset.countP_map]
    simp only [decide_eq_true_eq]
    rfl
  have hle_card :
      (Finset.univ.filter fun j : Fin (Fintype.card V) ↦ μ ≤ G.adjEigenvalues j).card ≤ i.val :=
    hcard_lt ▸ Finset.card_le_card hsub
  omega

/-- If `(G.adjMatrix ℝ).charpoly.roots = a ::ₘ s` where every element of `s` is at most `μ`, then
the second largest eigenvalue of `G` satisfies `G.adjEigenvalues ⟨1, hcard⟩ ≤ μ`. -/
theorem adjEigenvalues_one_le_of_roots_charpoly_eq_cons (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcard : 1 < Fintype.card V) {a μ : ℝ} {s : Multiset ℝ}
    (hroots : (G.adjMatrix ℝ).charpoly.roots = a ::ₘ s) (hs : ∀ x ∈ s, x ≤ μ) :
    G.adjEigenvalues ⟨1, hcard⟩ ≤ μ := by
  refine G.adjEigenvalues_le_of_countP_roots_charpoly_le ⟨1, hcard⟩ ?_
  rw [hroots, Multiset.countP_cons]
  have hs0 : s.countP (fun x ↦ decide (μ < x)) = 0 :=
    Multiset.countP_eq_zero.mpr fun x hx ↦ by
      simp [not_lt.mpr (hs x hx)]
  rw [hs0]
  split_ifs <;> simp

/-- For a balanced bipartite graph `G : SimpleGraph (L ⊕ R)` whose squared biadjacency Gram matrix
`G.biadjMatrix * G.biadjMatrixᵀ` has root multiset `a ::ₘ s` with every `x ∈ s` bounded above by
`μ ^ 2` (`0 ≤ μ`), the second largest adjacency eigenvalue of `G` is at most `μ`. -/
theorem adjEigenvalues_one_le_of_biadjMatrix_roots_eq_cons
    {L R : Type*} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]
    (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj]
    (hL : ∀ l₁ l₂ : L, ¬ G.Adj (Sum.inl l₁) (Sum.inl l₂))
    (hR : ∀ r₁ r₂ : R, ¬ G.Adj (Sum.inr r₁) (Sum.inr r₂))
    (hcardLR : Fintype.card L = Fintype.card R) (hcard : 1 < Fintype.card (L ⊕ R))
    {a μ : ℝ} {s : Multiset ℝ} (hμ : 0 ≤ μ)
    (hroots : (G.biadjMatrix * G.biadjMatrixᵀ).charpoly.roots = a ::ₘ s)
    (hs : ∀ x ∈ s, x ≤ μ ^ 2) :
    G.adjEigenvalues ⟨1, hcard⟩ ≤ μ := by
  have hG_roots : (G.adjMatrix ℝ).charpoly.roots =
      Real.sqrt a ::ₘ (s.map Real.sqrt + (a ::ₘ s).map (fun x ↦ -Real.sqrt x)) := by
    rw [roots_charpoly_adjMatrix_eq_biadjMatrix_of_card_eq G hL hR hcardLR, hroots,
      Multiset.map_cons, Multiset.cons_add]
  refine G.adjEigenvalues_one_le_of_roots_charpoly_eq_cons hcard hG_roots ?_
  intro y hy
  rcases Multiset.mem_add.mp hy with hy1 | hy2
  · obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hy1
    calc
      Real.sqrt x ≤ Real.sqrt (μ ^ 2) := Real.sqrt_le_sqrt (hs x hx)
      _ = μ := Real.sqrt_sq hμ
  · obtain ⟨x, _, rfl⟩ := Multiset.mem_map.mp hy2
    linarith [Real.sqrt_nonneg x]

end RootMultisetBounds

/-! ### 3. Bipartite Edge Counts and Haemers' Bipartite Expander Mixing Lemma -/

section BipartiteEdgeCount

variable {V : Type*}

/-- The number of ordered adjacent pairs `(u, v) ∈ S × T` in a simple graph `G`. When `S` and `T`
are disjoint (in particular, subsets of opposite sides of a bipartition), this equals the number of
edges of `G` between `S` and `T`. -/
def bipartiteEdgeCount (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) : ℕ :=
  ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card

/-- Definitional unfolding of `SimpleGraph.bipartiteEdgeCount`. -/
theorem bipartiteEdgeCount_def (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    G.bipartiteEdgeCount S T = ((S ×ˢ T).filter fun p ↦ G.Adj p.1 p.2).card :=
  rfl

/-- There are no edges between `∅` and `T`. -/
@[simp]
theorem bipartiteEdgeCount_empty_left (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) :
    G.bipartiteEdgeCount ∅ T = 0 := by
  simp [bipartiteEdgeCount_def]

/-- There are no edges between `S` and `∅`. -/
@[simp]
theorem bipartiteEdgeCount_empty_right (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    G.bipartiteEdgeCount S ∅ = 0 := by
  simp [bipartiteEdgeCount_def]

/-- Symmetry of `SimpleGraph.bipartiteEdgeCount` in its two vertex sets. -/
theorem bipartiteEdgeCount_comm (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    G.bipartiteEdgeCount S T = G.bipartiteEdgeCount T S := by
  rw [bipartiteEdgeCount_def, bipartiteEdgeCount_def]
  refine Finset.card_bij (fun p _ ↦ Prod.swap p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩
  · intro p₁ _ p₂ _ h
    exact Prod.swap_injective h
  · intro p hp
    refine ⟨Prod.swap p, ?_, Prod.swap_swap p⟩
    simp only [Finset.mem_filter, Finset.mem_product, Prod.fst_swap, Prod.snd_swap] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2.symm⟩

/-- The edgeless graph `⊥` has zero edges between any two vertex sets. -/
@[simp]
theorem bipartiteEdgeCount_bot [DecidableRel (⊥ : SimpleGraph V).Adj] (S T : Finset V) :
    (⊥ : SimpleGraph V).bipartiteEdgeCount S T = 0 := by
  simp [bipartiteEdgeCount_def]

/-- Row-sum double-counting formula for `SimpleGraph.bipartiteEdgeCount`. -/
theorem bipartiteEdgeCount_eq_sum_left (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    G.bipartiteEdgeCount S T = ∑ u ∈ S, (T.filter fun v ↦ G.Adj u v).card := by
  rw [bipartiteEdgeCount_def, Finset.card_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Finset.card_filter]

/-- Column-sum double-counting formula for `SimpleGraph.bipartiteEdgeCount`. -/
theorem bipartiteEdgeCount_eq_sum_right (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    G.bipartiteEdgeCount S T = ∑ v ∈ T, (S.filter fun u ↦ G.Adj v u).card := by
  rw [bipartiteEdgeCount_comm, bipartiteEdgeCount_eq_sum_left]

/-- Bilinear indicator-vector formula for `SimpleGraph.bipartiteEdgeCount` via `G.adjMatrix ℝ`. -/
theorem bipartiteEdgeCount_eq_sum_indicator [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    (G.bipartiteEdgeCount S T : ℝ) =
      (fun u : V ↦ if u ∈ S then (1 : ℝ) else 0) ⬝ᵥ
        (G.adjMatrix ℝ *ᵥ fun v : V ↦ if v ∈ T then (1 : ℝ) else 0) := by
  rw [bipartiteEdgeCount_eq_sum_left, Nat.cast_sum]
  simp only [dotProduct, Matrix.mulVec, adjMatrix_apply]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S)]
  have hzeroS : ∑ u ∈ Finset.univ.filter (· ∉ S),
      (if u ∈ S then (1 : ℝ) else 0) *
        ∑ v : V, (if G.Adj u v then (1 : ℝ) else 0) * (if v ∈ T then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by simp [(Finset.mem_filter.mp hu).2]
  rw [hzeroS, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  simp only [hu, ↓reduceIte, one_mul]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ T)]
  have hzeroT : ∑ v ∈ Finset.univ.filter (· ∉ T),
      (if G.Adj u v then (1 : ℝ) else 0) * (if v ∈ T then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun v hv ↦ by simp [(Finset.mem_filter.mp hv).2]
  rw [hzeroT, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun v hv ↦ ?_
  simp [hv]

/-- On a sum vertex type `L ⊕ R`, `bipartiteEdgeCount` on embedded subsets `S.map inl` and
`T.map inr` counts the adjacent pairs `(l, r) ∈ S × T`. -/
theorem bipartiteEdgeCount_map_inl_inr {L R : Type*} (G : SimpleGraph (L ⊕ R)) [DecidableRel G.Adj]
    (S : Finset L) (T : Finset R) :
    G.bipartiteEdgeCount (S.map Function.Embedding.inl) (T.map Function.Embedding.inr) =
      ((S ×ˢ T).filter fun p ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card := by
  rw [bipartiteEdgeCount_def]
  refine Finset.card_bij (fun p _ ↦ (Sum.inl p.1, Sum.inr p.2)) ?_ ?_ ?_ |>.symm
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hp ⊢
    exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, hp.2⟩
  · intro p₁ _ p₂ _ h
    simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at h
    exact Prod.ext h.1 h.2
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hq
    obtain ⟨⟨⟨l, hl, hql⟩, ⟨r, hr, hqr⟩⟩, hadj⟩ := hq
    refine ⟨(l, r), ?_, Prod.ext hql hqr⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hl, hr⟩, hql ▸ hqr ▸ hadj⟩

end BipartiteEdgeCount

section HaemersBipartiteMixing

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
private lemma adjMatrix_mulVec_one_of_isRegularOfDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjMatrix ℝ *ᵥ (1 : V → ℝ) = (k : ℝ) • (1 : V → ℝ) := by
  ext v
  simp only [Matrix.mulVec, dotProduct, Pi.one_apply, mul_one, Pi.smul_apply, smul_eq_mul,
    adjMatrix_apply]
  have hsum : ∑ w : V, (if G.Adj v w then (1 : ℝ) else 0) = (G.degree v : ℝ) := by
    rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
      ← Finset.sum_filter_add_sum_filter_not Finset.univ (G.Adj v)]
    have h0 : ∑ w ∈ Finset.univ.filter (fun w ↦ ¬ G.Adj v w),
        (if G.Adj v w then (1 : ℝ) else 0) = 0 :=
      Finset.sum_eq_zero fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2]
    rw [h0, add_zero]
    have hfilt : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by ext w; simp
    rw [hfilt]
    exact Finset.sum_congr rfl fun w hw ↦ by simp [(G.mem_neighborFinset v w).mp hw]
  rw [hsum, hreg v]

omit [DecidableEq V] in
private lemma adjSpectralRadius_eq_of_isRegularOfDegree [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hreg : G.IsRegularOfDegree k) :
    G.adjSpectralRadius = k := by
  have hnn : ∀ i j : V, 0 ≤ G.adjMatrix ℝ i j := fun i j ↦ by
    simp only [adjMatrix_apply]
    split_ifs <;> norm_num
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul hnn (fun _ ↦ zero_lt_one)
    (adjMatrix_mulVec_one_of_isRegularOfDegree hreg)

private lemma filter_adj_eq_neighborFinset_left {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Finset V} (hunion : L ∪ R = Finset.univ)
    (hL : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v) {u : V} (hu : u ∈ L) :
    R.filter (fun v ↦ G.Adj u v) = G.neighborFinset u := by
  ext v
  simp only [Finset.mem_filter, mem_neighborFinset]
  refine ⟨fun h ↦ h.2, fun hadj ↦ ⟨?_, hadj⟩⟩
  have hmem : v ∈ L ∪ R := hunion ▸ Finset.mem_univ v
  rcases Finset.mem_union.mp hmem with hvL | hvR
  · exact absurd hadj (hL u hu v hvL)
  · exact hvR

private lemma filter_adj_eq_neighborFinset_right {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Finset V} (hunion : L ∪ R = Finset.univ)
    (hR : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v) {v : V} (hv : v ∈ R) :
    L.filter (fun u ↦ G.Adj v u) = G.neighborFinset v := by
  ext u
  simp only [Finset.mem_filter, mem_neighborFinset]
  refine ⟨fun h ↦ h.2, fun hadj ↦ ⟨?_, hadj⟩⟩
  have hmem : u ∈ L ∪ R := hunion ▸ Finset.mem_univ u
  rcases Finset.mem_union.mp hmem with huL | huR
  · exact huL
  · exact absurd hadj (hR v hv u huR)

private lemma bipartiteEdgeCount_subset_right_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {L R S : Finset V} {k : ℕ}
    (hunion : L ∪ R = Finset.univ)
    (hL : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v)
    (hreg : G.IsRegularOfDegree k) (hS : S ⊆ L) :
    G.bipartiteEdgeCount S R = k * S.card := by
  rw [bipartiteEdgeCount_eq_sum_left]
  calc
    ∑ u ∈ S, (R.filter fun v ↦ G.Adj u v).card
        = ∑ u ∈ S, k := Finset.sum_congr rfl fun u hu ↦ by
            rw [filter_adj_eq_neighborFinset_left hunion hL (hS hu),
              G.card_neighborFinset_eq_degree, hreg u]
    _ = k * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma bipartiteEdgeCount_left_subset_of_isRegularOfDegree {G : SimpleGraph V}
    [DecidableRel G.Adj] {L R T : Finset V} {k : ℕ}
    (hunion : L ∪ R = Finset.univ)
    (hR : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v)
    (hreg : G.IsRegularOfDegree k) (hT : T ⊆ R) :
    G.bipartiteEdgeCount L T = k * T.card := by
  rw [bipartiteEdgeCount_eq_sum_right]
  calc
    ∑ v ∈ T, (L.filter fun u ↦ G.Adj v u).card
        = ∑ v ∈ T, k := Finset.sum_congr rfl fun v hv ↦ by
            rw [filter_adj_eq_neighborFinset_right hunion hR (hT hv),
              G.card_neighborFinset_eq_degree, hreg v]
    _ = k * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]

private lemma inner_eigenvectorBasis_eq_zero_of_unique_eigenvalue {A : Matrix V V ℝ}
    (hA : A.IsHermitian) (i₀ : Fin (Fintype.card V)) {μ : ℝ} {u x : V → ℝ}
    (hu_ne : u ≠ 0) (hu_eig : A *ᵥ u = μ • u) (hux : u ⬝ᵥ x = 0)
    (huniq : ∀ j : Fin (Fintype.card V), j ≠ i₀ → hA.eigenvalues₀ j ≠ μ) :
    (⇑(hA.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin _) i₀)) : V → ℝ) ⬝ᵥ x = 0 := by
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hA.eigenvectorBasis.reindex e.symm
  have hb_apply : ∀ j : Fin (Fintype.card V), b j = hA.eigenvectorBasis (e j) := fun j ↦ by
    simp [b, OrthonormalBasis.reindex_apply]
  have hA_symm : Aᵀ = A := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hdot_zero : ∀ j : Fin (Fintype.card V), j ≠ i₀ → (⇑(b j) : V → ℝ) ⬝ᵥ u = 0 := by
    intro j hj
    have hmul_j : A *ᵥ (⇑(b j) : V → ℝ) = hA.eigenvalues₀ j • (⇑(b j) : V → ℝ) :=
      hA.mulVec_eigenvectorBasis_reindex_eq_eigenvalues₀_smul j
    have h1 : (⇑(b j) : V → ℝ) ⬝ᵥ (A *ᵥ u) = μ * ((⇑(b j) : V → ℝ) ⬝ᵥ u) := by
      rw [hu_eig, dotProduct_smul, smul_eq_mul]
    have h2 : (⇑(b j) : V → ℝ) ⬝ᵥ (A *ᵥ u) = hA.eigenvalues₀ j * ((⇑(b j) : V → ℝ) ⬝ᵥ u) := by
      rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA_symm, hmul_j,
        smul_dotProduct, smul_eq_mul]
    have hdiff : (hA.eigenvalues₀ j - μ) * ((⇑(b j) : V → ℝ) ⬝ᵥ u) = 0 := by linarith
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr (huniq j hj))
  let uE : EuclideanSpace ℝ V := WithLp.toLp 2 u
  have hinner_eq : ∀ j : Fin (Fintype.card V),
      @inner ℝ _ _ (b j) uE = (⇑(b j) : V → ℝ) ⬝ᵥ u := fun j ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  have hu_repr : uE = ((⇑(b i₀) : V → ℝ) ⬝ᵥ u) • b i₀ := by
    have hsum := (b.sum_repr' uE).symm
    rw [Finset.sum_eq_single i₀] at hsum
    · simpa [hinner_eq i₀] using hsum
    · intro j _ hj
      rw [hinner_eq j, hdot_zero j hj, zero_smul]
    · intro hmem
      exact absurd (Finset.mem_univ i₀) hmem
  have hu_vec : u = ((⇑(b i₀) : V → ℝ) ⬝ᵥ u) • (⇑(b i₀) : V → ℝ) := by
    ext v
    exact congrFun (congrArg WithLp.ofLp hu_repr) v
  have hs_ne : (⇑(b i₀) : V → ℝ) ⬝ᵥ u ≠ 0 := by
    intro hs0
    apply hu_ne
    rw [hu_vec, hs0, zero_smul]
  have hprod : ((⇑(b i₀) : V → ℝ) ⬝ᵥ u) * ((⇑(b i₀) : V → ℝ) ⬝ᵥ x) = 0 := by
    rw [← smul_eq_mul, ← smul_dotProduct, ← hu_vec]
    exact hux
  have hres := (mul_eq_zero.mp hprod).resolve_left hs_ne
  simpa [hb_apply] using hres

private lemma dotProduct_indicator_indicator (S T : Finset V) :
    (fun u : V ↦ if u ∈ S then (1 : ℝ) else 0) ⬝ᵥ
      (fun u : V ↦ if u ∈ T then (1 : ℝ) else 0) = ((S ∩ T).card : ℝ) := by
  simp only [dotProduct]
  rw [Finset.card_eq_sum_ones, Nat.cast_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ S ∩ T)]
  have h0 : ∑ u ∈ Finset.univ.filter (· ∉ S ∩ T),
      (if u ∈ S then (1 : ℝ) else 0) * (if u ∈ T then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun u hu ↦ by
      have hnot : u ∉ S ∩ T := (Finset.mem_filter.mp hu).2
      by_cases hS : u ∈ S
      · have hT : u ∉ T := fun hT ↦ hnot (Finset.mem_inter.mpr ⟨hS, hT⟩)
        simp [hS, hT]
      · simp [hS]
  rw [h0, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  obtain ⟨hS, hT⟩ := Finset.mem_inter.mp hu
  simp [hS, hT]

private lemma spectral_bilinear_expansion {A : Matrix V V ℝ} (hA : A.IsHermitian) (x y : V → ℝ) :
    let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
    let c : Fin (Fintype.card V) → ℝ := fun i ↦ (⇑(hA.eigenvectorBasis (e i)) : V → ℝ) ⬝ᵥ x
    let d : Fin (Fintype.card V) → ℝ := fun i ↦ (⇑(hA.eigenvectorBasis (e i)) : V → ℝ) ⬝ᵥ y
    x ⬝ᵥ (A *ᵥ y) = ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i * c i * d i ∧
      x ⬝ᵥ x = ∑ i : Fin (Fintype.card V), c i ^ 2 ∧
      y ⬝ᵥ y = ∑ i : Fin (Fintype.card V), d i ^ 2 := by
  intro e c d
  let b : OrthonormalBasis (Fin (Fintype.card V)) ℝ (EuclideanSpace ℝ V) :=
    hA.eigenvectorBasis.reindex e.symm
  have hb_apply : ∀ i : Fin (Fintype.card V), b i = hA.eigenvectorBasis (e i) := fun i ↦ by
    simp [b, OrthonormalBasis.reindex_apply]
  let xE : EuclideanSpace ℝ V := WithLp.toLp 2 x
  let yE : EuclideanSpace ℝ V := WithLp.toLp 2 y
  have hinner_x : ∀ i : Fin (Fintype.card V), @inner ℝ _ _ (b i) xE = c i := fun i ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hb_apply]
  have hinner_y : ∀ i : Fin (Fintype.card V), @inner ℝ _ _ (b i) yE = d i := fun i ↦ by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm, hb_apply]
  have hy_vec : y = ∑ i : Fin (Fintype.card V), d i • (⇑(b i) : V → ℝ) := by
    have hsum := (b.sum_repr' yE).symm
    ext v
    have hv := congrFun (congrArg WithLp.ofLp hsum) v
    simpa [yE, hinner_y, Finset.sum_apply] using hv
  have hAy : A *ᵥ y = ∑ i : Fin (Fintype.card V),
      (hA.eigenvalues₀ i * d i) • (⇑(b i) : V → ℝ) := by
    rw [hy_vec, Matrix.mulVec_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.mulVec_smul, hA.mulVec_eigenvectorBasis_reindex_eq_eigenvalues₀_smul i,
      smul_smul, mul_comm]
    rfl
  have hbilin : x ⬝ᵥ (A *ᵥ y) = ∑ i : Fin (Fintype.card V), hA.eigenvalues₀ i * c i * d i := by
    rw [hAy, dotProduct_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [dotProduct_smul, smul_eq_mul, dotProduct_comm, hb_apply]
    change hA.eigenvalues₀ i * d i * c i = hA.eigenvalues₀ i * c i * d i
    ring
  have hxx : x ⬝ᵥ x = ∑ i : Fin (Fintype.card V), c i ^ 2 := by
    have hparseval := b.sum_inner_mul_inner xE xE
    have hinner_self : @inner ℝ _ _ xE xE = x ⬝ᵥ x := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hinner_self] at hparseval
    rw [← hparseval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← real_inner_comm xE (b i), hinner_x i, sq]
  have hyy : y ⬝ᵥ y = ∑ i : Fin (Fintype.card V), d i ^ 2 := by
    have hparseval := b.sum_inner_mul_inner yE yE
    have hinner_self : @inner ℝ _ _ yE yE = y ⬝ᵥ y := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    rw [hinner_self] at hparseval
    rw [← hparseval]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← real_inner_comm yE (b i), hinner_y i, sq]
  exact ⟨hbilin, hxx, hyy⟩

private lemma adjMatrix_mulVec_bipartite_sign {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Finset V} {k : ℕ}
    (hdisj : Disjoint L R) (hunion : L ∪ R = Finset.univ)
    (hL : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v)
    (hR : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v)
    (hreg : G.IsRegularOfDegree k) :
    let u1 : V → ℝ := (fun v ↦ if v ∈ L then (1 : ℝ) else 0) -
      (fun v ↦ if v ∈ R then (1 : ℝ) else 0)
    G.adjMatrix ℝ *ᵥ u1 = (-(k : ℝ)) • u1 := by
  intro u1
  ext v
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, adjMatrix_apply]
  have hfilt : Finset.univ.filter (G.Adj v) = G.neighborFinset v := by ext w; simp
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (G.Adj v)]
  have h0 : ∑ w ∈ Finset.univ.filter (fun w ↦ ¬ G.Adj v w),
      (if G.Adj v w then (1 : ℝ) else 0) * u1 w = 0 :=
    Finset.sum_eq_zero fun w hw ↦ by simp [(Finset.mem_filter.mp hw).2]
  rw [h0, add_zero, hfilt]
  rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ v) with hvL | hvR
  · have hvR : v ∉ R := Finset.disjoint_left.mp hdisj hvL
    have hsum : ∑ w ∈ G.neighborFinset v, (if G.Adj v w then (1 : ℝ) else 0) * u1 w =
        -(G.degree v : ℝ) := by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum,
        ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hwL : w ∉ L := fun hwL ↦ hL v hvL w hwL hadj
      have hwR : w ∈ R :=
        (Finset.mem_union.mp (hunion ▸ Finset.mem_univ w)).resolve_left hwL
      simp [hadj, u1, hwL, hwR]
    rw [hsum, hreg v]
    simp [u1, hvL, hvR]
  · have hvL : v ∉ L := Finset.disjoint_right.mp hdisj hvR
    have hsum : ∑ w ∈ G.neighborFinset v, (if G.Adj v w then (1 : ℝ) else 0) * u1 w =
        (G.degree v : ℝ) := by
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hadj : G.Adj v w := (G.mem_neighborFinset v w).mp hw
      have hwR : w ∉ R := fun hwR ↦ hR v hvR w hwR hadj
      have hwL : w ∈ L :=
        (Finset.mem_union.mp (hunion ▸ Finset.mem_univ w)).resolve_right hwR
      simp [hadj, u1, hwL, hwR]
    rw [hsum, hreg v]
    simp [u1, hvL, hvR]

private lemma bipartite_dotProduct_mulVec_sq_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R : Finset V} {k : ℕ}
    (hdisj : Disjoint L R) (hunion : L ∪ R = Finset.univ)
    (hL : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v)
    (hR : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v)
    (hLne : L.Nonempty) (hcard4 : 4 ≤ Fintype.card V)
    (hreg : G.IsRegularOfDegree k)
    {x y : V → ℝ}
    (hLx : (fun v ↦ if v ∈ L then (1 : ℝ) else 0) ⬝ᵥ x = 0)
    (hRx : (fun v ↦ if v ∈ R then (1 : ℝ) else 0) ⬝ᵥ x = 0) :
    (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) ^ 2 ≤
      (G.adjEigenvalues ⟨1, by omega⟩) ^ 2 * (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have : Nonempty V := ⟨hLne.choose⟩
  have hcard : 1 < Fintype.card V := by omega
  have hG_bip : G.IsBipartite := by
    refine ⟨Coloring.mk (fun v ↦ if v ∈ L then (0 : Fin 2) else 1) fun {u v} huv ↦ ?_⟩
    by_cases hu : u ∈ L <;> by_cases hv : v ∈ L
    · exact absurd huv (hL u hu v hv)
    · simp [hu, hv]
    · simp [hu, hv]
    · exact absurd huv (hR u ((Finset.mem_union.mp (hunion ▸ Finset.mem_univ u)).resolve_left hu)
        v ((Finset.mem_union.mp (hunion ▸ Finset.mem_univ v)).resolve_left hv))
  let lam2 : ℝ := G.adjEigenvalues ⟨1, hcard⟩
  have hlam2_nonneg : 0 ≤ lam2 := by
    have hrev_le : G.adjEigenvalues (Fin.rev ⟨1, hcard⟩) ≤ lam2 :=
      G.adjEigenvalues_antitone (show (1 : ℕ) ≤ Fintype.card V - (1 + 1) by omega)
    rw [hG_bip.adjEigenvalues_rev ⟨1, hcard⟩] at hrev_le
    linarith
  have hrad : G.adjSpectralRadius = k := adjSpectralRadius_eq_of_isRegularOfDegree hreg
  have hlam2_le_k : lam2 ≤ k := by
    rw [← hrad, G.adjSpectralRadius_eq_adjEigenvalues_zero]
    exact G.adjEigenvalues_antitone (Nat.zero_le 1)
  let hH := G.isHermitian_adjMatrix_real
  let e : Fin (Fintype.card V) ≃ V := Fintype.equivOfCardEq (Fintype.card_fin _)
  let c : Fin (Fintype.card V) → ℝ := fun i ↦ (⇑(hH.eigenvectorBasis (e i)) : V → ℝ) ⬝ᵥ x
  let d : Fin (Fintype.card V) → ℝ := fun i ↦ (⇑(hH.eigenvectorBasis (e i)) : V → ℝ) ⬝ᵥ y
  obtain ⟨hbilin_spec, hxx_spec, hyy_spec⟩ := spectral_bilinear_expansion hH x y
  have hterm_le : ∀ i : Fin (Fintype.card V),
      |G.adjEigenvalues i * c i * d i| ≤ lam2 * (|c i| * |d i|) := by
    rcases eq_or_lt_of_le hlam2_le_k with hlam2_eq | hlam2_lt
    · intro i
      have habs : |G.adjEigenvalues i| ≤ lam2 := by
        rw [hlam2_eq, ← hrad]
        exact G.abs_adjEigenvalues_le_adjSpectralRadius i
      rw [abs_mul, abs_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_right habs (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    · let indL : V → ℝ := fun v ↦ if v ∈ L then 1 else 0
      let indR : V → ℝ := fun v ↦ if v ∈ R then 1 else 0
      have hu0_eq : indL + indR = (1 : V → ℝ) := by
        ext v
        rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ v) with hvL | hvR
        · simp [indL, indR, hvL, Finset.disjoint_left.mp hdisj hvL]
        · simp [indL, indR, hvR, Finset.disjoint_right.mp hdisj hvR]
      have hu0_ne : indL + indR ≠ 0 := fun h0 ↦ by
        have h1 := congrFun (hu0_eq.symm.trans h0) hLne.choose
        simp at h1
      have hu1_ne : indL - indR ≠ 0 := fun h0 ↦ by
        have hvL : hLne.choose ∈ L := hLne.choose_spec
        have h1 := congrFun h0 hLne.choose
        simp [indL, indR, hvL, Finset.disjoint_left.mp hdisj hvL] at h1
      have hc0 : c ⟨0, Fintype.card_pos⟩ = 0 :=
        inner_eigenvectorBasis_eq_zero_of_unique_eigenvalue hH ⟨0, Fintype.card_pos⟩
          hu0_ne (hu0_eq.symm ▸ adjMatrix_mulVec_one_of_isRegularOfDegree hreg)
          (by rw [add_dotProduct, hLx, hRx, add_zero]) fun j hj ↦ by
            have hj1 : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ j :=
              Nat.pos_of_ne_zero (Fin.val_ne_of_ne hj)
            have hle : hH.eigenvalues₀ j ≤ lam2 := by
              rw [← adjEigenvalues_def]
              exact G.adjEigenvalues_antitone hj1
            exact ne_of_lt (hle.trans_lt hlam2_lt)
      have hclast : c (Fin.rev ⟨0, Fintype.card_pos⟩) = 0 :=
        inner_eigenvectorBasis_eq_zero_of_unique_eigenvalue hH (Fin.rev ⟨0, Fintype.card_pos⟩)
          hu1_ne (adjMatrix_mulVec_bipartite_sign hdisj hunion hL hR hreg)
          (by rw [sub_dotProduct, hLx, hRx, sub_zero]) fun j hj ↦ by
            have hrev_ne : Fin.rev j ≠ ⟨0, Fintype.card_pos⟩ := fun h ↦
              hj (by simpa using congrArg Fin.rev h)
            have hle : G.adjEigenvalues (Fin.rev j) ≤ lam2 :=
              G.adjEigenvalues_antitone (show (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ Fin.rev j from
                Nat.pos_of_ne_zero (Fin.val_ne_of_ne hrev_ne))
            have hsym := hG_bip.adjEigenvalues_rev j
            rw [← adjEigenvalues_def]
            linarith
      intro i
      by_cases hi0 : i = ⟨0, Fintype.card_pos⟩
      · subst hi0; rw [hc0]; simp
      · by_cases hilast : i = Fin.rev ⟨0, Fintype.card_pos⟩
        · subst hilast; rw [hclast]; simp
        · have hi_ge1 : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ i :=
            Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi0)
          have hrev_ne : Fin.rev i ≠ ⟨0, Fintype.card_pos⟩ := fun h ↦
            hilast (by simpa using congrArg Fin.rev h)
          have hrev_ge1 : (⟨1, hcard⟩ : Fin (Fintype.card V)) ≤ Fin.rev i :=
            Nat.pos_of_ne_zero (Fin.val_ne_of_ne hrev_ne)
          have hupper : G.adjEigenvalues i ≤ lam2 := G.adjEigenvalues_antitone hi_ge1
          have hlower : -lam2 ≤ G.adjEigenvalues i := by
            have hle : G.adjEigenvalues (Fin.rev i) ≤ lam2 := G.adjEigenvalues_antitone hrev_ge1
            rw [hG_bip.adjEigenvalues_rev i] at hle
            linarith
          rw [abs_mul, abs_mul, mul_assoc]
          exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨hlower, hupper⟩)
            (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have habs_le : |x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)| ≤
      lam2 * ∑ i : Fin (Fintype.card V), |c i| * |d i| := by
    rw [hbilin_spec, Finset.mul_sum]
    calc
      |∑ i : Fin (Fintype.card V), hH.eigenvalues₀ i * c i * d i|
          ≤ ∑ i : Fin (Fintype.card V), |hH.eigenvalues₀ i * c i * d i| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin (Fintype.card V), lam2 * (|c i| * |d i|) :=
            Finset.sum_le_sum fun i _ ↦ by simpa only [← adjEigenvalues_def] using hterm_le i
  have hcs : (∑ i : Fin (Fintype.card V), |c i| * |d i|) ^ 2 ≤
      (∑ i : Fin (Fintype.card V), c i ^ 2) * (∑ i : Fin (Fintype.card V), d i ^ 2) := by
    simpa only [sq_abs] using
      Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (Fintype.card V)))
        (fun i ↦ |c i|) (fun i ↦ |d i|)
  calc
    (x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)) ^ 2
        = |x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y)| ^ 2 := (sq_abs _).symm
    _ ≤ (lam2 * ∑ i : Fin (Fintype.card V), |c i| * |d i|) ^ 2 := by gcongr
    _ = lam2 ^ 2 * (∑ i : Fin (Fintype.card V), |c i| * |d i|) ^ 2 := by ring
    _ ≤ lam2 ^ 2 * ((∑ i : Fin (Fintype.card V), c i ^ 2) *
          (∑ i : Fin (Fintype.card V), d i ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg lam2)
    _ = lam2 ^ 2 * (x ⬝ᵥ x) * (y ⬝ᵥ y) := by rw [hxx_spec, hyy_spec]; ring

/-- **Haemers' Bipartite Expander Mixing Lemma**: for a `k`-regular finite simple graph `G` with
nonempty bipartition `(L, R)` and second largest adjacency eigenvalue
`λ₂ = G.adjEigenvalues ⟨1, _⟩`, every pair of subsets `S ⊆ L` and `T ⊆ R` satisfies
`(e(S, T) - (k / |R|) * |S| * |T|) ^ 2 ≤ λ₂ ^ 2 * |S| * |T| * (1 - |S| / |L|) * (1 - |T| / |R|)`.
-/
theorem bipartite_expander_mixing {G : SimpleGraph V} [DecidableRel G.Adj]
    {L R S T : Finset V} {k : ℕ}
    (hdisj : Disjoint L R) (hunion : L ∪ R = Finset.univ)
    (hL : ∀ u ∈ L, ∀ v ∈ L, ¬ G.Adj u v)
    (hR : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v)
    (hLne : L.Nonempty) (hRne : R.Nonempty)
    (hreg : G.IsRegularOfDegree k)
    (hS : S ⊆ L) (hT : T ⊆ R) :
    ((G.bipartiteEdgeCount S T : ℝ) -
        (k : ℝ) / (R.card : ℝ) * (S.card : ℝ) * (T.card : ℝ)) ^ 2 ≤
      (G.adjEigenvalues ⟨1,
        (Finset.card_union_of_disjoint hdisj).symm.trans (hunion ▸ Finset.card_univ) ▸
          Nat.add_lt_add_of_le_of_lt hLne.card_pos hRne.card_pos⟩) ^ 2 *
        (S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / (L.card : ℝ)) * (1 - (T.card : ℝ) / (R.card : ℝ)) := by
  have hcardV : Fintype.card V = L.card + R.card := by
    rw [← Finset.card_univ, ← hunion, Finset.card_union_of_disjoint hdisj]
  have hLpos : (0 : ℝ) < (L.card : ℝ) := Nat.cast_pos.mpr hLne.card_pos
  have hRpos : (0 : ℝ) < (R.card : ℝ) := Nat.cast_pos.mpr hRne.card_pos
  have hLne0 : (L.card : ℝ) ≠ 0 := hLpos.ne'
  have hRne0 : (R.card : ℝ) ≠ 0 := hRpos.ne'
  have h1S : 0 ≤ 1 - (S.card : ℝ) / (L.card : ℝ) := by
    rw [sub_nonneg, div_le_one hLpos]
    exact Nat.cast_le.mpr (Finset.card_le_card hS)
  have h1T : 0 ≤ 1 - (T.card : ℝ) / (R.card : ℝ) := by
    rw [sub_nonneg, div_le_one hRpos]
    exact Nat.cast_le.mpr (Finset.card_le_card hT)
  by_cases hk0 : k = 0
  · subst hk0
    have hbot : ∀ u v : V, ¬ G.Adj u v := fun u v huv ↦ by
      have hcard0 : (G.neighborFinset u).card = 0 := G.card_neighborFinset_eq_degree u ▸ hreg u
      have hv_mem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
      exact Finset.notMem_empty v (Finset.card_eq_zero.mp hcard0 ▸ hv_mem)
    have hedge0 : G.bipartiteEdgeCount S T = 0 := by
      rw [bipartiteEdgeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _
      exact hbot p.1 p.2
    rw [hedge0]
    simp only [Nat.cast_zero, zero_div, zero_mul, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)) h1S) h1T
  · have hbip : G.IsBipartiteWith (L : Set V) (R : Set V) := by
      refine ⟨Finset.disjoint_coe.mpr hdisj, fun {u v} huv ↦ ?_⟩
      rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ u) with hu | hu <;>
        rcases Finset.mem_union.mp (hunion ▸ Finset.mem_univ v) with hv | hv
      · exact absurd huv (hL u hu v hv)
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
      · exact absurd huv (hR u hu v hv)
    have hLR : L.card = R.card := by
      have hsum := G.isBipartiteWith_sum_degrees_eq hbip
      simp_rw [hreg _, Finset.sum_const, smul_eq_mul] at hsum
      exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hk0) hsum
    let α : ℝ := (S.card : ℝ) / (L.card : ℝ)
    let β : ℝ := (T.card : ℝ) / (R.card : ℝ)
    let indS : V → ℝ := fun v ↦ if v ∈ S then 1 else 0
    let indL : V → ℝ := fun v ↦ if v ∈ L then 1 else 0
    let indT : V → ℝ := fun v ↦ if v ∈ T then 1 else 0
    let indR : V → ℝ := fun v ↦ if v ∈ R then 1 else 0
    let x : V → ℝ := indS - α • indL
    let y : V → ℝ := indT - β • indR
    have hbilin_val : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) =
        (G.bipartiteEdgeCount S T : ℝ) -
          (k : ℝ) / (R.card : ℝ) * (S.card : ℝ) * (T.card : ℝ) := by
      have heSR : (G.bipartiteEdgeCount S R : ℝ) = (k : ℝ) * (S.card : ℝ) := by
        exact_mod_cast bipartiteEdgeCount_subset_right_of_isRegularOfDegree hunion hL hreg hS
      have heLT : (G.bipartiteEdgeCount L T : ℝ) = (k : ℝ) * (T.card : ℝ) := by
        exact_mod_cast bipartiteEdgeCount_left_subset_of_isRegularOfDegree hunion hR hreg hT
      have heLR : (G.bipartiteEdgeCount L R : ℝ) = (k : ℝ) * (R.card : ℝ) := by
        exact_mod_cast
          bipartiteEdgeCount_left_subset_of_isRegularOfDegree hunion hR hreg Finset.Subset.rfl
      dsimp only [x, y]
      rw [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul]
      dsimp only [indS, indL, indT, indR]
      rw [← G.bipartiteEdgeCount_eq_sum_indicator S T, ← G.bipartiteEdgeCount_eq_sum_indicator S R,
        ← G.bipartiteEdgeCount_eq_sum_indicator L T, ← G.bipartiteEdgeCount_eq_sum_indicator L R,
        heSR, heLT, heLR]
      dsimp only [α, β]
      field_simp [hLne0, hRne0]
      ring
    have hxx_val : x ⬝ᵥ x = (S.card : ℝ) * (1 - (S.card : ℝ) / (L.card : ℝ)) := by
      dsimp only [x]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      dsimp only [indS, indL]
      rw [dotProduct_indicator_indicator S S, dotProduct_indicator_indicator S L,
        dotProduct_indicator_indicator L S, dotProduct_indicator_indicator L L,
        Finset.inter_self, Finset.inter_self, Finset.inter_eq_left.mpr hS,
        Finset.inter_eq_right.mpr hS]
      dsimp only [α]
      field_simp [hLne0]
      ring
    have hyy_val : y ⬝ᵥ y = (T.card : ℝ) * (1 - (T.card : ℝ) / (R.card : ℝ)) := by
      dsimp only [y]
      rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct, dotProduct_smul,
        dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      dsimp only [indT, indR]
      rw [dotProduct_indicator_indicator T T, dotProduct_indicator_indicator T R,
        dotProduct_indicator_indicator R T, dotProduct_indicator_indicator R R,
        Finset.inter_self, Finset.inter_self, Finset.inter_eq_left.mpr hT,
        Finset.inter_eq_right.mpr hT]
      dsimp only [β]
      field_simp [hRne0]
      ring
    by_cases hL1 : L.card = 1
    · have hx0 : x = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (hL1 ▸ Finset.card_le_card hS) with h0 | h1
        · obtain rfl : S = ∅ := Finset.card_eq_zero.mp h0
          ext v; simp [x, α, indS, indL]
        · obtain rfl : S = L := Finset.eq_of_subset_of_card_le hS (by omega)
          ext v; simp [x, α, indS, indL, hL1]
      have hLHS0 : (G.bipartiteEdgeCount S T : ℝ) -
          (k : ℝ) / (R.card : ℝ) * (S.card : ℝ) * (T.card : ℝ) = 0 := by
        rw [← hbilin_val, hx0, zero_dotProduct]
      rw [hLHS0, zero_pow two_ne_zero]
      exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)) h1S) h1T
    · have hcard4 : 4 ≤ Fintype.card V := by
        have := hLne.card_pos
        omega
      have hLx : indL ⬝ᵥ x = 0 := by
        dsimp only [x]
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        dsimp only [indS, indL]
        rw [dotProduct_indicator_indicator L S, dotProduct_indicator_indicator L L,
          Finset.inter_eq_right.mpr hS, Finset.inter_self]
        dsimp only [α]
        field_simp [hLne0]
        ring
      have hRx : indR ⬝ᵥ x = 0 := by
        dsimp only [x]
        rw [dotProduct_sub, dotProduct_smul, smul_eq_mul]
        dsimp only [indS, indL, indR]
        rw [dotProduct_indicator_indicator R S, dotProduct_indicator_indicator R L,
          Finset.disjoint_iff_inter_eq_empty.mp (hdisj.symm.mono_right hS),
          Finset.disjoint_iff_inter_eq_empty.mp hdisj.symm]
        simp
      have hsq_le :=
        bipartite_dotProduct_mulVec_sq_le hdisj hunion hL hR hLne hcard4 hreg hLx hRx (y := y)
      rw [hbilin_val, hxx_val, hyy_val] at hsq_le
      calc
        ((G.bipartiteEdgeCount S T : ℝ) -
            (k : ℝ) / (R.card : ℝ) * (S.card : ℝ) * (T.card : ℝ)) ^ 2
            ≤ (G.adjEigenvalues ⟨1, by omega⟩) ^ 2 *
                ((S.card : ℝ) * (1 - (S.card : ℝ) / (L.card : ℝ))) *
                ((T.card : ℝ) * (1 - (T.card : ℝ) / (R.card : ℝ))) := hsq_le
        _ = (G.adjEigenvalues ⟨1, _⟩) ^ 2 * (S.card : ℝ) * (T.card : ℝ) *
              (1 - (S.card : ℝ) / (L.card : ℝ)) * (1 - (T.card : ℝ) / (R.card : ℝ)) := by ring

/-- **Haemers' Bipartite Expander Mixing Lemma on `L ⊕ R`**: for a `k`-regular bipartite graph
`G : SimpleGraph (L ⊕ R)` with nonempty finite parts `L, R` and no edges within `L` or within `R`,
every pair of subsets `S : Finset L` and `T : Finset R` satisfies the bipartite mixing inequality
governed by `λ₂ = G.adjEigenvalues ⟨1, _⟩`. -/
theorem bipartite_expander_mixing_sum {L R : Type*}
    [Fintype L] [DecidableEq L] [Nonempty L]
    [Fintype R] [DecidableEq R] [Nonempty R]
    {G : SimpleGraph (L ⊕ R)} [DecidableRel G.Adj] {k : ℕ}
    (hL : ∀ l₁ l₂ : L, ¬ G.Adj (Sum.inl l₁) (Sum.inl l₂))
    (hR : ∀ r₁ r₂ : R, ¬ G.Adj (Sum.inr r₁) (Sum.inr r₂))
    (hreg : G.IsRegularOfDegree k)
    (S : Finset L) (T : Finset R) :
    ((((S ×ˢ T).filter fun p ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card : ℝ) -
        (k : ℝ) / (Fintype.card R : ℝ) * (S.card : ℝ) * (T.card : ℝ)) ^ 2 ≤
      (G.adjEigenvalues ⟨1,
        (Fintype.card_sum (α := L) (β := R)).symm ▸
          Nat.add_lt_add_of_le_of_lt (Fintype.card_pos (α := L)) (Fintype.card_pos (α := R))⟩) ^ 2 *
        (S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / (Fintype.card L : ℝ)) *
        (1 - (T.card : ℝ) / (Fintype.card R : ℝ)) := by
  let Lf : Finset (L ⊕ R) := Finset.univ.map Function.Embedding.inl
  let Rf : Finset (L ⊕ R) := Finset.univ.map Function.Embedding.inr
  let Sf : Finset (L ⊕ R) := S.map Function.Embedding.inl
  let Tf : Finset (L ⊕ R) := T.map Function.Embedding.inr
  have hdisj : Disjoint Lf Rf := by
    rw [Finset.disjoint_left]
    intro x hxL hxR
    simp only [Lf, Rf, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inl_apply, Function.Embedding.inr_apply] at hxL hxR
    obtain ⟨l, rfl⟩ := hxL
    obtain ⟨r, hr⟩ := hxR
    exact Sum.inr_ne_inl hr
  have hunion : Lf ∪ Rf = Finset.univ := by
    ext (l | r)
    · simp [Lf]
    · simp [Rf]
  have hLf : ∀ u ∈ Lf, ∀ v ∈ Lf, ¬ G.Adj u v := by
    intro u hu v hv
    simp only [Lf, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inl_apply] at hu hv
    obtain ⟨l₁, rfl⟩ := hu
    obtain ⟨l₂, rfl⟩ := hv
    exact hL l₁ l₂
  have hRf : ∀ u ∈ Rf, ∀ v ∈ Rf, ¬ G.Adj u v := by
    intro u hu v hv
    simp only [Rf, Finset.mem_map, Finset.mem_univ, true_and,
      Function.Embedding.inr_apply] at hu hv
    obtain ⟨r₁, rfl⟩ := hu
    obtain ⟨r₂, rfl⟩ := hv
    exact hR r₁ r₂
  have hLne : Lf.Nonempty := ⟨Sum.inl (Classical.arbitrary L), by simp [Lf]⟩
  have hRne : Rf.Nonempty := ⟨Sum.inr (Classical.arbitrary R), by simp [Rf]⟩
  have hSf : Sf ⊆ Lf := Finset.map_subset_map.mpr (Finset.subset_univ S)
  have hTf : Tf ⊆ Rf := Finset.map_subset_map.mpr (Finset.subset_univ T)
  have hmix := bipartite_expander_mixing hdisj hunion hLf hRf hLne hRne hreg hSf hTf
  have hcount : G.bipartiteEdgeCount Sf Tf =
      ((S ×ˢ T).filter fun p ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card :=
    bipartiteEdgeCount_map_inl_inr G S T
  simpa only [hcount, Lf, Rf, Sf, Tf, Finset.card_map, Finset.card_univ] using hmix

end HaemersBipartiteMixing

/-! ### 4. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- `completeBipartiteGraph V W` coincides with `(⊤ : SimpleGraph Bool).comap Sum.isLeft`,
which equips `V ⊕ W` with canonical decidable adjacency. -/
theorem comap_isLeft_top_eq_completeBipartiteGraph (V W : Type*) :
    (⊤ : SimpleGraph Bool).comap (Sum.isLeft : V ⊕ W → Bool) = completeBipartiteGraph V W := by
  ext (v | w) (v' | w') <;> simp

/-- Exact real adjacency spectrum of `K₂,₂ = (⊤ : SimpleGraph Bool).comap Sum.isLeft` on
`Fin 2 ⊕ Fin 2` (equal to `completeBipartiteGraph (Fin 2) (Fin 2)`): the root multiset of its real
adjacency characteristic polynomial is `{2, 0, 0, -2}`. -/
theorem roots_charpoly_completeBipartiteGraph_fin_two :
    (((⊤ : SimpleGraph Bool).comap
      (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool)).adjMatrix ℝ).charpoly.roots =
      ({2, 0, 0, -2} : Multiset ℝ) := by
  let G := (⊤ : SimpleGraph Bool).comap (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool)
  have hL : ∀ l₁ l₂ : Fin 2, ¬ G.Adj (Sum.inl l₁) (Sum.inl l₂) := by
    intro l₁ l₂; simp [G]
  have hR : ∀ r₁ r₂ : Fin 2, ¬ G.Adj (Sum.inr r₁) (Sum.inr r₂) := by
    intro r₁ r₂; simp [G]
  have hNN : G.biadjMatrix * G.biadjMatrixᵀ = Matrix.of fun (_ _ : Fin 2) ↦ (2 : ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [G, Matrix.mul_apply, biadjMatrix_apply]
  have hcharNN : (G.biadjMatrix * G.biadjMatrixᵀ).charpoly =
      (Polynomial.X - Polynomial.C (4 : ℝ)) * (Polynomial.X - Polynomial.C (0 : ℝ)) := by
    rw [hNN, Matrix.charpoly, Matrix.det_fin_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne _ _ _ h01,
      Matrix.charmatrix_apply_ne _ _ _ h10, Matrix.of_apply, map_ofNat, map_zero, sub_zero]
    ring
  have hrootsNN : (G.biadjMatrix * G.biadjMatrixᵀ).charpoly.roots = ({4, 0} : Multiset ℝ) := by
    rw [hcharNN, Polynomial.roots_mul
      (mul_ne_zero (Polynomial.X_sub_C_ne_zero 4) (Polynomial.X_sub_C_ne_zero 0)),
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
    rfl
  rw [roots_charpoly_adjMatrix_eq_biadjMatrix G hL hR, hrootsNN]
  have hsqrt4 : Real.sqrt (4 : ℝ) = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    hsqrt4, Real.sqrt_zero, neg_zero, Multiset.cons_add, Multiset.singleton_add]
  ext x
  simp only [Multiset.count_cons, Multiset.count_singleton]
  ring

/-- The second largest adjacency eigenvalue of `K₂,₂` on `Fin 2 ⊕ Fin 2` is `λ₂ = 0`. -/
theorem adjEigenvalues_one_completeBipartiteGraph_fin_two :
    ((⊤ : SimpleGraph Bool).comap (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool)).adjEigenvalues
      ⟨1, by decide⟩ = 0 := by
  let G := (⊤ : SimpleGraph Bool).comap (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool)
  let f : Fin (Fintype.card (Fin 2 ⊕ Fin 2)) → ℝ := fun i ↦
    if i.val = 0 then 2 else if i.val < 3 then 0 else -2
  have hf : Antitone f := by
    intro i j hij
    have hle : i.val ≤ j.val := hij
    dsimp only [f]
    split_ifs <;> first | omega | norm_num
  have hmap : Multiset.map f Finset.univ.val = ({2, 0, 0, -2} : Multiset ℝ) := by
    have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2 ⊕ Fin 2)))).val =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
      decide
    rw [huniv]
    simp [f]
  have heig : G.adjEigenvalues = f :=
    G.adjEigenvalues_eq_of_roots_charpoly_eq f hf
      (roots_charpoly_completeBipartiteGraph_fin_two.trans hmap.symm)
  simpa [f] using congrFun heig ⟨1, by decide⟩

/-- On `K₂,₂` on `Fin 2 ⊕ Fin 2`, Haemers' bipartite expander mixing bound holds with equality for
all subsets `S, T : Finset (Fin 2)` (with `λ₂ = 0`). -/
theorem bipartite_expander_mixing_completeBipartiteGraph_fin_two_eq (S T : Finset (Fin 2)) :
    let G := (⊤ : SimpleGraph Bool).comap (Sum.isLeft : Fin 2 ⊕ Fin 2 → Bool)
    ((((S ×ˢ T).filter fun p ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card : ℝ) -
        (2 : ℝ) / (Fintype.card (Fin 2) : ℝ) * (S.card : ℝ) * (T.card : ℝ)) ^ 2 =
      (G.adjEigenvalues ⟨1, by decide⟩) ^ 2 *
        (S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / (Fintype.card (Fin 2) : ℝ)) *
        (1 - (T.card : ℝ) / (Fintype.card (Fin 2) : ℝ)) := by
  intro G
  have hfilt : ((S ×ˢ T).filter fun p ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2)) = S ×ˢ T := by
    ext p
    simp [G]
  rw [hfilt, Finset.card_product, adjEigenvalues_one_completeBipartiteGraph_fin_two]
  simp

/-- The perfect-matching bipartite graph on `ι ⊕ ι`, connecting `Sum.inl i` solely to `Sum.inr i`.
For `ι = Fin 2`, this realizes the disconnected `1`-regular bipartite graph `K₂ ⊔ K₂`. -/
def bipartiteMatchingGraph (ι : Type*) : SimpleGraph (ι ⊕ ι) where
  Adj u v :=
    match u, v with
    | Sum.inl i, Sum.inr j => i = j
    | Sum.inr j, Sum.inl i => i = j
    | _, _ => False
  symm := ⟨by rintro (i | i) (j | j) h <;> exact h⟩
  loopless := ⟨by rintro (i | i) h <;> exact h⟩

/-- Decidability of adjacency for `SimpleGraph.bipartiteMatchingGraph`. -/
instance instDecidableRelBipartiteMatchingGraphAdj {ι : Type*} [DecidableEq ι] :
    DecidableRel (bipartiteMatchingGraph ι).Adj
  | Sum.inl i, Sum.inr j => inferInstanceAs (Decidable (i = j))
  | Sum.inr j, Sum.inl i => inferInstanceAs (Decidable (i = j))
  | Sum.inl _, Sum.inl _ => isFalse id
  | Sum.inr _, Sum.inr _ => isFalse id

/-- The biadjacency matrix of `bipartiteMatchingGraph ι` is the identity matrix `1`. -/
theorem biadjMatrix_bipartiteMatchingGraph (ι : Type*) [DecidableEq ι] :
    (bipartiteMatchingGraph ι).biadjMatrix = (1 : Matrix ι ι ℝ) := by
  ext i j
  rw [biadjMatrix_apply]
  by_cases hij : i = j
  · subst hij
    simp [bipartiteMatchingGraph]
  · simp [bipartiteMatchingGraph, hij]

/-- The real adjacency spectrum of `bipartiteMatchingGraph ι` consists of `1` and `-1`, each with
multiplicity `Fintype.card ι`. -/
theorem roots_charpoly_bipartiteMatchingGraph (ι : Type*) [Fintype ι] [DecidableEq ι] :
    ((bipartiteMatchingGraph ι).adjMatrix ℝ).charpoly.roots =
      Multiset.replicate (Fintype.card ι) (1 : ℝ) +
        Multiset.replicate (Fintype.card ι) (-1 : ℝ) := by
  have hL : ∀ l₁ l₂ : ι, ¬ (bipartiteMatchingGraph ι).Adj (Sum.inl l₁) (Sum.inl l₂) :=
    fun _ _ h ↦ h
  have hR : ∀ r₁ r₂ : ι, ¬ (bipartiteMatchingGraph ι).Adj (Sum.inr r₁) (Sum.inr r₂) :=
    fun _ _ h ↦ h
  rw [roots_charpoly_adjMatrix_eq_biadjMatrix _ hL hR, biadjMatrix_bipartiteMatchingGraph,
    Matrix.transpose_one, Matrix.mul_one, Matrix.charpoly_one]
  have hpow : ((Polynomial.X - 1 : ℝ[X]) ^ Fintype.card ι).roots =
      Multiset.replicate (Fintype.card ι) (1 : ℝ) := by
    rw [Polynomial.roots_pow, ← Polynomial.C_1, Polynomial.roots_X_sub_C, Multiset.nsmul_singleton]
  rw [hpow]
  simp

/-- The disconnected matching graph `K₂ ⊔ K₂ = bipartiteMatchingGraph (Fin 2)` is `1`-regular. -/
theorem isRegularOfDegree_bipartiteMatchingGraph_fin_two :
    (bipartiteMatchingGraph (Fin 2)).IsRegularOfDegree 1 := by
  intro v
  rcases v with i | i <;> fin_cases i <;> decide

/-- The matching graph `K₂ ⊔ K₂ = bipartiteMatchingGraph (Fin 2)` is disconnected. -/
theorem not_connected_bipartiteMatchingGraph_fin_two :
    ¬ (bipartiteMatchingGraph (Fin 2)).Connected := by
  intro hconn
  obtain ⟨w⟩ := hconn (Sum.inl 0) (Sum.inl 1)
  have hcomp : ∀ u v : Fin 2 ⊕ Fin 2, (bipartiteMatchingGraph (Fin 2)).Adj u v →
      Sum.elim id id u = Sum.elim id id v := by
    rintro (a | a) (b | b) h
    · exact h.elim
    · exact h
    · exact Eq.symm h
    · exact h.elim
  have hwalk : ∀ {u v : Fin 2 ⊕ Fin 2}, (bipartiteMatchingGraph (Fin 2)).Walk u v →
      Sum.elim id id u = Sum.elim id id v := by
    intro u v p
    induction p with
    | nil => rfl
    | cons hadj _ ih => exact (hcomp _ _ hadj).trans ih
  have heq := hwalk w
  simp at heq

/-- Exact real adjacency root multiset of `K₂ ⊔ K₂ = bipartiteMatchingGraph (Fin 2)`:
`{1, 1, -1, -1}`. -/
theorem roots_charpoly_bipartiteMatchingGraph_fin_two :
    ((bipartiteMatchingGraph (Fin 2)).adjMatrix ℝ).charpoly.roots =
      ({1, 1, -1, -1} : Multiset ℝ) := by
  rw [roots_charpoly_bipartiteMatchingGraph]
  simp only [Fintype.card_fin]
  rfl

/-- Witness for the `λ₂ = k` branch of Haemers' lemma: in the disconnected `1`-regular bipartite
graph `K₂ ⊔ K₂ = bipartiteMatchingGraph (Fin 2)`, the second largest eigenvalue equals `1 = k`. -/
theorem adjEigenvalues_one_bipartiteMatchingGraph_fin_two :
    (bipartiteMatchingGraph (Fin 2)).adjEigenvalues ⟨1, by decide⟩ = 1 := by
  let G := bipartiteMatchingGraph (Fin 2)
  let f : Fin (Fintype.card (Fin 2 ⊕ Fin 2)) → ℝ := fun i ↦ if i.val < 2 then 1 else -1
  have hf : Antitone f := by
    intro i j hij
    have hle : i.val ≤ j.val := hij
    dsimp only [f]
    split_ifs <;> first | omega | norm_num
  have hmap : Multiset.map f Finset.univ.val = ({1, 1, -1, -1} : Multiset ℝ) := by
    have huniv : (Finset.univ : Finset (Fin (Fintype.card (Fin 2 ⊕ Fin 2)))).val =
        {⟨0, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩} := by
      decide
    rw [huniv]
    simp [f]
  have heig : G.adjEigenvalues = f :=
    G.adjEigenvalues_eq_of_roots_charpoly_eq f hf
      (roots_charpoly_bipartiteMatchingGraph_fin_two.trans hmap.symm)
  simpa [f] using congrFun heig ⟨1, by decide⟩

/-- Sharp positive equality witness in the `λ₂ = k = 1` branch of Haemers' lemma: on
`K₂ ⊔ K₂ = bipartiteMatchingGraph (Fin 2)` with `S = {0}` and `T = {0}`, both sides of Haemers'
bipartite expander mixing inequality equal `1 / 4`. -/
theorem bipartite_expander_mixing_bipartiteMatchingGraph_fin_two_eq :
    let G := bipartiteMatchingGraph (Fin 2)
    let S : Finset (Fin 2) := {0}
    let T : Finset (Fin 2) := {0}
    ((((S ×ˢ T).filter fun p ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card : ℝ) -
        (1 : ℝ) / (Fintype.card (Fin 2) : ℝ) * (S.card : ℝ) * (T.card : ℝ)) ^ 2 = 1 / 4 ∧
      (G.adjEigenvalues ⟨1, by decide⟩) ^ 2 *
        (S.card : ℝ) * (T.card : ℝ) *
        (1 - (S.card : ℝ) / (Fintype.card (Fin 2) : ℝ)) *
        (1 - (T.card : ℝ) / (Fintype.card (Fin 2) : ℝ)) = 1 / 4 := by
  intro G S T
  have hcount : ((S ×ˢ T).filter fun p ↦ G.Adj (Sum.inl p.1) (Sum.inr p.2)).card = 1 := by
    decide
  rw [hcount, adjEigenvalues_one_bipartiteMatchingGraph_fin_two]
  simp [S, T]
  norm_num

end Witnesses

end SimpleGraph
