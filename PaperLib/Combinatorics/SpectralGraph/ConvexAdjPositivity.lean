/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ConvexLaplacian

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Positivity, Perron–Frobenius Theory, and Non-Cut-Vertex Existence for Convex Adjacency Matrices

This module develops positivity and spectral-radius infrastructure for Nikiforov's convex adjacency
matrix `SimpleGraph.convexAdjMatrix` ($A_\alpha(G) = \alpha D(G) + (1 - \alpha) A(G)$) together
with non-cut-vertex existence in finite connected graphs:

1. **Positive semidefiniteness and entrywise nonnegativity**: decompositions of $A_\alpha(G)$ in
   terms of the degree matrix, signless Laplacian, and combinatorial Laplacian over any ring $R$,
   entrywise nonnegativity for $0 \le \alpha \le 1$, positive semidefiniteness of $A_\alpha(G)$
   for $\alpha \ge 1/2$, and nonnegativity of every eigenvalue in `SimpleGraph.convexAdjSpectrum`.
2. **Perron–Frobenius irreducibility and strictly positive eigenvectors**: identification of the
   real spectral radius of $A_\alpha(G)$ with `Matrix.IsSymm.maxEigenvalue` for
   $0 \le \alpha \le 1$, existence of a nonnegative unit eigenvector, irreducibility of
   $A_\alpha(G)$ for connected graphs on nontrivial vertex sets when $0 \le \alpha < 1$, strict
   positivity of every nonzero nonnegative eigenvector, and existence of a strictly positive unit
   Perron eigenvector.
3. **Non-cut-vertex existence**: every finite connected graph with at least two vertices contains,
   for any prescribed vertex $w$, a vertex $v \ne w$ whose deletion leaves the induced subgraph
   connected.
4. **Concrete `[Nontrivial]` and sharpness witnesses**: positive and sharpness witnesses on `Fin 2`
   and `Fin 3` (`K₂` at $\alpha = 1/2$, $\alpha < 1/2$, and $\alpha = 1$; `pathGraph 3` deleting
   an endpoint versus the middle vertex).

## Main declarations

- **Decompositions, nonnegativity, and positive semidefiniteness (`SimpleGraph`)**:
  `SimpleGraph.convexAdjMatrix_eq_add_signlessLapMatrix`,
  `SimpleGraph.convexAdjMatrix_eq_add_lapMatrix`,
  `SimpleGraph.convexAdjMatrix_nonneg`,
  `SimpleGraph.posSemidef_convexAdjMatrix`,
  `SimpleGraph.nonneg_of_mem_convexAdjSpectrum`.
- **Perron–Frobenius irreducibility and strictly positive eigenvectors (`SimpleGraph`)**:
  `SimpleGraph.realSpectralRadius_convexAdjMatrix_eq_maxEigenvalue`,
  `SimpleGraph.exists_unit_nonneg_eigenvector_convexAdjMatrix`,
  `SimpleGraph.Connected.isIrreducible_convexAdjMatrix`,
  `SimpleGraph.Connected.pos_of_convexAdjMatrix_mulVec_eq_smul`,
  `SimpleGraph.Connected.eq_maxEigenvalue_of_convexAdjMatrix_mulVec_eq_smul`,
  `SimpleGraph.Connected.exists_pos_unit_eigenvector_convexAdjMatrix`.
- **Non-cut-vertex existence (`SimpleGraph`)**:
  `SimpleGraph.Connected.exists_ne_connected_induce_ne`.
- **Concrete `[Nontrivial]` and sharpness witnesses (`SimpleGraph`)**:
  `SimpleGraph.posSemidef_convexAdjMatrix_top_fin_two_half`,
  `SimpleGraph.two_mul_sub_one_mem_convexAdjSpectrum_top_fin_two`,
  `SimpleGraph.exists_neg_mem_convexAdjSpectrum_of_lt_half`,
  `SimpleGraph.not_posSemidef_convexAdjMatrix_top_fin_two_of_lt_half`,
  `SimpleGraph.isIrreducible_convexAdjMatrix_top_fin_two_half`,
  `SimpleGraph.not_isIrreducible_convexAdjMatrix_top_fin_two_one`,
  `SimpleGraph.connected_induce_ne_two_pathGraph_three`,
  `SimpleGraph.not_connected_induce_ne_one_pathGraph_three`.

## References

* Nijara Konch, A. Bharali, S. Pirzada, *On the eigenvalues and energy of the $A_\alpha$-matrix
  of graphs*, arXiv:2304.00554 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Decompositions, Nonnegativity, and Positive Semidefiniteness -/

section PosSemidef

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Decomposition of $A_\alpha(G)$ in terms of the degree matrix and signless Laplacian over any
ring `R`: $A_\alpha(G) = (2\alpha - 1) D(G) + (1 - \alpha) Q(G)$. -/
theorem convexAdjMatrix_eq_add_signlessLapMatrix {R : Type*} [Ring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : R) :
    G.convexAdjMatrix α = (2 * α - 1) • G.degMatrix R + (1 - α) • G.signlessLapMatrix R := by
  ext u v
  by_cases h : u = v
  · subst h
    simp only [convexAdjMatrix_apply_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      degMatrix, Matrix.diagonal_apply_eq, signlessLapMatrix_apply_self]
    noncomm_ring
  · simp only [convexAdjMatrix_apply_ne G α h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      degMatrix, Matrix.diagonal_apply_ne _ h, mul_zero, zero_add,
      signlessLapMatrix_apply_of_ne G h, adjMatrix_apply]
    split_ifs <;> simp

/-- Decomposition of $A_\alpha(G)$ in terms of the degree matrix and combinatorial Laplacian over
any ring `R`: $A_\alpha(G) = D(G) + (\alpha - 1) L(G)$. -/
theorem convexAdjMatrix_eq_add_lapMatrix {R : Type*} [Ring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : R) :
    G.convexAdjMatrix α = G.degMatrix R + (α - 1) • G.lapMatrix R := by
  ext u v
  by_cases h : u = v
  · subst h
    simp only [convexAdjMatrix_apply_self, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      degMatrix, Matrix.diagonal_apply_eq, lapMatrix, Matrix.sub_apply, adjMatrix_apply,
      G.loopless.irrefl u, ↓reduceIte, sub_zero]
    noncomm_ring
  · simp only [convexAdjMatrix_apply_ne G α h, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      degMatrix, Matrix.diagonal_apply_ne _ h, zero_add, lapMatrix, Matrix.sub_apply,
      adjMatrix_apply, zero_sub]
    split_ifs <;> noncomm_ring

/-- For `0 ≤ α ≤ 1` in an ordered ring `R`, every entry of `G.convexAdjMatrix α` is nonnegative. -/
theorem convexAdjMatrix_nonneg {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R]
    (G : SimpleGraph V) [DecidableRel G.Adj] {α : R} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (u v : V) :
    0 ≤ G.convexAdjMatrix α u v := by
  by_cases h : u = v
  · subst h
    rw [convexAdjMatrix_apply_self]
    exact mul_nonneg hα0 (Nat.cast_nonneg (G.degree u))
  · rw [convexAdjMatrix_apply_ne G α h]
    split_ifs
    · exact sub_nonneg.mpr hα1
    · exact le_rfl

/-- For every finite simple graph `G` and every `α ≥ 1 / 2`, the convex adjacency matrix
`G.convexAdjMatrix α` is positive semidefinite. -/
theorem posSemidef_convexAdjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hα : 1 / 2 ≤ α) :
    (G.convexAdjMatrix α).PosSemidef := by
  have hD : (G.degMatrix ℝ).PosSemidef :=
    Matrix.PosSemidef.diagonal fun v ↦ Nat.cast_nonneg (G.degree v)
  by_cases h1 : α ≤ 1
  · rw [G.convexAdjMatrix_eq_add_signlessLapMatrix α]
    exact (hD.smul (by linarith)).add ((G.posSemidef_signlessLapMatrix ℝ).smul (by linarith))
  · rw [G.convexAdjMatrix_eq_add_lapMatrix α]
    exact hD.add ((G.posSemidef_lapMatrix ℝ).smul (by linarith))

/-- For every finite simple graph `G` and `α ≥ 1 / 2`, every eigenvalue in `G.convexAdjSpectrum α`
is nonnegative. -/
theorem nonneg_of_mem_convexAdjSpectrum (G : SimpleGraph V) [DecidableRel G.Adj] {α μ : ℝ}
    (hα : 1 / 2 ≤ α) (hμ : μ ∈ G.convexAdjSpectrum α) :
    0 ≤ μ := by
  rw [convexAdjSpectrum_def, convexAdjCharpoly_def,
    (G.isHermitian_convexAdjMatrix α).roots_charpoly_eq_eigenvalues₀] at hμ
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hμ
  change 0 ≤ (G.isHermitian_convexAdjMatrix α).eigenvalues₀ i
  let hpsd := G.posSemidef_convexAdjMatrix hα
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
  rw [show (G.isHermitian_convexAdjMatrix α).eigenvalues₀ i =
      (G.isHermitian_convexAdjMatrix α).eigenvalues (e i) by
    simp [Matrix.IsHermitian.eigenvalues, e]]
  exact hpsd.eigenvalues_nonneg (e i)

end PosSemidef

/-! ### 2. Perron–Frobenius Irreducibility and Strictly Positive Eigenvectors -/

section PerronFrobenius

variable {V : Type*} [Fintype V] [DecidableEq V]

private noncomputable def walkToConvexAdjQuiverPath (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα1 : α < 1) :
    ∀ {u v : V}, G.Walk u v → @Quiver.Path V (G.convexAdjMatrix α).toQuiver u v
  | _, _, .nil => @Quiver.Path.nil V (G.convexAdjMatrix α).toQuiver _
  | _, _, .cons hadj w =>
    let _ : Quiver V := (G.convexAdjMatrix α).toQuiver
    have hpos : (0 : ℝ) < G.convexAdjMatrix α _ _ := by
      rw [convexAdjMatrix_apply_of_adj α hadj]
      exact sub_pos.mpr hα1
    (Quiver.Hom.toPath (PLift.up hpos)).comp (walkToConvexAdjQuiverPath G hα1 w)

private lemma walkToConvexAdjQuiverPath_length (G : SimpleGraph V) [DecidableRel G.Adj]
    {α : ℝ} (hα1 : α < 1) :
    ∀ {u v : V} (w : G.Walk u v),
      @Quiver.Path.length V (G.convexAdjMatrix α).toQuiver _ _
        (walkToConvexAdjQuiverPath G hα1 w) = w.length
  | _, _, .nil => rfl
  | _, _, .cons _ w => by
    let _ : Quiver V := (G.convexAdjMatrix α).toQuiver
    dsimp only [walkToConvexAdjQuiverPath]
    rw [@Quiver.Path.length_comp V (G.convexAdjMatrix α).toQuiver,
      @Quiver.Path.length_toPath V (G.convexAdjMatrix α).toQuiver,
      walkToConvexAdjQuiverPath_length G hα1 w, Walk.length_cons, Nat.add_comm]

/-- On a nonempty finite vertex type, for `0 ≤ α ≤ 1`, the real spectral radius of
`G.convexAdjMatrix α` equals its largest eigenvalue `maxEigenvalue`. -/
theorem realSpectralRadius_convexAdjMatrix_eq_maxEigenvalue [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (G.convexAdjMatrix α).realSpectralRadius = (G.isSymm_convexAdjMatrix α).maxEigenvalue :=
  (G.isSymm_convexAdjMatrix α).realSpectralRadius_eq_maxEigenvalue_of_nonneg
    (G.convexAdjMatrix_nonneg hα0 hα1)

/-- Every finite simple graph on a nonempty vertex type admits, for `0 ≤ α ≤ 1`, a nonnegative unit
eigenvector of `G.convexAdjMatrix α` for its largest eigenvalue `maxEigenvalue`. -/
theorem exists_unit_nonneg_eigenvector_convexAdjMatrix [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ v = 1 ∧
      G.convexAdjMatrix α *ᵥ v = (G.isSymm_convexAdjMatrix α).maxEigenvalue • v := by
  obtain ⟨r, hr0, hρ, w, hw0, hw_ne, hAw⟩ :=
    Matrix.exists_mulVec_eq_smul_of_nonneg (G.convexAdjMatrix_nonneg hα0 hα1)
  have hr_eq : (G.isSymm_convexAdjMatrix α).maxEigenvalue = r := by
    rw [← G.realSpectralRadius_convexAdjMatrix_eq_maxEigenvalue hα0 hα1,
      Matrix.realSpectralRadius_def]
    change (spectralRadius ℂ ((G.convexAdjMatrix α).map (↑) : Matrix V V ℂ)).toReal = r
    rw [hρ, ENNReal.toReal_ofReal hr0]
  have hw_pos : 0 < w ⬝ᵥ w := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := w)).mpr hw_ne
  let s : ℝ := (Real.sqrt (w ⬝ᵥ w))⁻¹
  have hs_nonneg : 0 ≤ s := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine ⟨s • w, fun i ↦ mul_nonneg hs_nonneg (hw0 i), ?_, ?_⟩
  · rw [dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc]
    have hsq : s * s = (w ⬝ᵥ w)⁻¹ := by
      simp only [s, ← mul_inv, Real.mul_self_sqrt hw_pos.le]
    rw [hsq, inv_mul_cancel₀ hw_pos.ne']
  · rw [Matrix.mulVec_smul, hAw, hr_eq, smul_comm]

/-- For any connected finite simple graph on a nontrivial vertex type and `0 ≤ α < 1`, the convex
adjacency matrix `G.convexAdjMatrix α` is irreducible. -/
theorem Connected.isIrreducible_convexAdjMatrix [Nontrivial V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (G.convexAdjMatrix α).IsIrreducible := by
  refine ⟨G.convexAdjMatrix_nonneg hα0 hα1.le, fun i j ↦ ?_⟩
  obtain ⟨k, hki⟩ := exists_ne i
  obtain ⟨w₁⟩ := hG i k
  obtain ⟨w₂⟩ := hG k j
  have hw₁_pos : 0 < w₁.length := by
    rw [Nat.pos_iff_ne_zero]
    intro hlen
    exact hki.symm (Walk.eq_of_length_eq_zero hlen)
  let w : G.Walk i j := w₁.append w₂
  refine ⟨walkToConvexAdjQuiverPath G hα1 w, ?_⟩
  rw [walkToConvexAdjQuiverPath_length G hα1 w, Walk.length_append]
  exact lt_of_lt_of_le hw₁_pos (Nat.le_add_right _ _)

/-- For a connected finite simple graph and `0 ≤ α < 1`, every nonzero nonnegative eigenvector of
`G.convexAdjMatrix α` has strictly positive entries. -/
theorem Connected.pos_of_convexAdjMatrix_mulVec_eq_smul {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {w : V → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hw0 : w ≠ 0) {r : ℝ} (heig : G.convexAdjMatrix α *ᵥ w = r • w) (i : V) :
    0 < w i := by
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hw0
    have hwj : 0 < w j := (hw j).lt_of_ne' hj
    exact Subsingleton.elim i j ▸ hwj
  · exact (hG.isIrreducible_convexAdjMatrix hα0 hα1).pos_of_mulVec_eq_smul hw hw0 heig i

/-- For a connected finite simple graph and `0 ≤ α < 1`, every nonzero nonnegative eigenvector of
`G.convexAdjMatrix α` belongs to the largest eigenvalue `maxEigenvalue`. -/
theorem Connected.eq_maxEigenvalue_of_convexAdjMatrix_mulVec_eq_smul {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {r : ℝ} (heig : G.convexAdjMatrix α *ᵥ w = r • w) :
    r = (G.isSymm_convexAdjMatrix α).maxEigenvalue := by
  have : Nonempty V := hG.nonempty
  have hw_pos : ∀ i, 0 < w i := hG.pos_of_convexAdjMatrix_mulVec_eq_smul hα0 hα1 hw hw0 heig
  rw [← G.realSpectralRadius_convexAdjMatrix_eq_maxEigenvalue hα0 hα1.le]
  exact (Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (G.convexAdjMatrix_nonneg hα0 hα1.le) hw_pos heig).symm

/-- Every connected finite simple graph admits, for `0 ≤ α < 1`, a strictly positive unit
eigenvector of `G.convexAdjMatrix α` for its largest eigenvalue `maxEigenvalue`. -/
theorem Connected.exists_pos_unit_eigenvector_convexAdjMatrix {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
      G.convexAdjMatrix α *ᵥ v = (G.isSymm_convexAdjMatrix α).maxEigenvalue • v := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_nn, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_convexAdjMatrix hα0 hα1.le
  have hv_ne : v ≠ 0 := fun h0 ↦ by simp [h0] at hv1
  exact ⟨v, hG.pos_of_convexAdjMatrix_mulVec_eq_smul hα0 hα1 hv_nn hv_ne heig, hv1, heig⟩

end PerronFrobenius

/-! ### 3. Non-Cut-Vertex Existence in Finite Connected Graphs -/

section NonCutVertex

variable {V : Type*} [Fintype V]

/-- Every finite connected simple graph with at least two vertices contains, for any prescribed
vertex `w`, a distinct non-cut-vertex `v ≠ w` such that `G.induce {u | u ≠ v}` is connected. -/
theorem Connected.exists_ne_connected_induce_ne {G : SimpleGraph V} (hG : G.Connected)
    (hcard : 2 ≤ Fintype.card V) (w : V) :
    ∃ v : V, v ≠ w ∧ (G.induce {u : V | u ≠ v}).Connected := by
  have hne_univ : (Finset.univ : Finset V).Nonempty := ⟨w, Finset.mem_univ w⟩
  obtain ⟨v, -, hv_max⟩ := Finset.exists_max_image Finset.univ (fun u ↦ G.dist w u) hne_univ
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨u₀, hu₀⟩ := exists_ne w
  have hdist_v : 0 < G.dist w v :=
    lt_of_lt_of_le (hG.pos_dist_of_ne hu₀.symm) (hv_max u₀ (Finset.mem_univ u₀))
  have hvw : v ≠ w := fun h ↦ by subst h; simp at hdist_v
  have hreach : ∀ k : ℕ, ∀ x : V, (hxv : x ≠ v) → G.dist w x ≤ k →
      (G.induce {u : V | u ≠ v}).Reachable ⟨w, hvw.symm⟩ ⟨x, hxv⟩ := by
    intro k
    induction k with
    | zero =>
      intro x hxv hle
      have hwx : w = x := hG.dist_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
      subst hwx
      exact Reachable.refl _
    | succ k ih =>
      intro x hxv hle
      by_cases hle' : G.dist w x ≤ k
      · exact ih x hxv hle'
      · have hdist_eq : G.dist w x = k + 1 := by omega
        obtain ⟨p, hp⟩ := hG.exists_walk_length_eq_dist w x
        have hrev : p.reverse.length = k + 1 := by rw [Walk.length_reverse, hp, hdist_eq]
        cases hq : p.reverse with
        | nil => simp [hq] at hrev
        | @cons _ y _ hadj q' =>
          have hq'_len : q'.length = k := by
            rw [hq, Walk.length_cons] at hrev
            omega
          have hdist_y : G.dist w y ≤ k := by
            have hle_rev := G.dist_le q'.reverse
            rwa [Walk.length_reverse, hq'_len] at hle_rev
          have hyv : y ≠ v := by
            intro h
            subst h
            have hxv_le : G.dist w x ≤ G.dist w y := hv_max x (Finset.mem_univ x)
            omega
          exact (ih y hyv hdist_y).trans (Adj.reachable (G := G.induce {u : V | u ≠ v}) hadj.symm)
  have : Nonempty {u : V // u ≠ v} := ⟨⟨w, hvw.symm⟩⟩
  refine ⟨v, hvw, ⟨fun a b ↦ ?_⟩⟩
  exact (hreach (G.dist w a.val) a.val a.property le_rfl).symm.trans (hreach
      (G.dist w b.val) b.val b.property le_rfl)

end NonCutVertex

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness for `posSemidef_convexAdjMatrix`: on `K₂` (`Fin 2`),
`A_{1/2}(K₂)` is positive semidefinite. -/
theorem posSemidef_convexAdjMatrix_top_fin_two_half :
    ((⊤ : SimpleGraph (Fin 2)).convexAdjMatrix (1 / 2 : ℝ)).PosSemidef :=
  (⊤ : SimpleGraph (Fin 2)).posSemidef_convexAdjMatrix le_rfl

/-- For every real `α`, `2 * α - 1` is an eigenvalue in `(⊤ : SimpleGraph (Fin 2)).convexAdjSpectrum
α`. -/
theorem two_mul_sub_one_mem_convexAdjSpectrum_top_fin_two (α : ℝ) :
    2 * α - 1 ∈ (⊤ : SimpleGraph (Fin 2)).convexAdjSpectrum α := by
  rw [convexAdjSpectrum_def, Polynomial.mem_roots
    ((⊤ : SimpleGraph (Fin 2)).monic_convexAdjCharpoly α).ne_zero, Polynomial.IsRoot]
  have hcp :
      (⊤ : SimpleGraph (Fin 2)).convexAdjCharpoly α =
        (Polynomial.X - Polynomial.C α) ^ 2 - (Polynomial.C (1 - α)) ^ 2 := by
    rw [convexAdjCharpoly_def, Matrix.charpoly, Matrix.det_fin_two]
    have hdeg0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
    have hdeg1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
    have hadj01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    have hadj10 : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
    simp only [Matrix.charmatrix_apply_eq,
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (0 : Fin 2) ≠ 1),
      Matrix.charmatrix_apply_ne _ _ _ (by decide : (1 : Fin 2) ≠ 0),
      convexAdjMatrix_apply_self, convexAdjMatrix_apply_of_adj α hadj01,
      convexAdjMatrix_apply_of_adj α hadj10, hdeg0, hdeg1, Nat.cast_one, mul_one]
    ring
  rw [hcp]
  simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  ring

/-- Sharpness witness for `nonneg_of_mem_convexAdjSpectrum`: for every `α < 1 / 2`, the complete
graph `K₂` on `Fin 2` has a strictly negative eigenvalue
`2 * α - 1 ∈ (⊤ : SimpleGraph (Fin 2)).convexAdjSpectrum α`. -/
theorem exists_neg_mem_convexAdjSpectrum_of_lt_half {α : ℝ} (hα : α < 1 / 2) :
    ∃ μ ∈ (⊤ : SimpleGraph (Fin 2)).convexAdjSpectrum α, μ < 0 :=
  ⟨2 * α - 1, two_mul_sub_one_mem_convexAdjSpectrum_top_fin_two α, by linarith⟩

/-- Sharpness witness for `posSemidef_convexAdjMatrix`: for every `α < 1 / 2`, the convex adjacency
matrix `(⊤ : SimpleGraph (Fin 2)).convexAdjMatrix α` is not positive semidefinite. -/
theorem not_posSemidef_convexAdjMatrix_top_fin_two_of_lt_half {α : ℝ} (hα : α < 1 / 2) :
    ¬ ((⊤ : SimpleGraph (Fin 2)).convexAdjMatrix α).PosSemidef := by
  intro hpsd
  let x : Fin 2 → ℝ := ![1, -1]
  have hnn : 0 ≤ x ⬝ᵥ ((⊤ : SimpleGraph (Fin 2)).convexAdjMatrix α *ᵥ x) := by
    simpa only [star_trivial] using hpsd.dotProduct_mulVec_nonneg x
  have hdeg0 : (⊤ : SimpleGraph (Fin 2)).degree 0 = 1 := by decide
  have hdeg1 : (⊤ : SimpleGraph (Fin 2)).degree 1 = 1 := by decide
  have hadj01 : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
  have hadj10 : (⊤ : SimpleGraph (Fin 2)).Adj 1 0 := by decide
  have hval : x ⬝ᵥ ((⊤ : SimpleGraph (Fin 2)).convexAdjMatrix α *ᵥ x) = 2 * (2 * α - 1) := by
    simp only [x, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, convexAdjMatrix_apply_self, convexAdjMatrix_apply_of_adj α hadj01,
      convexAdjMatrix_apply_of_adj α hadj10, hdeg0, hdeg1, Nat.cast_one, mul_one]
    ring
  linarith

/-- Positive `[Nontrivial]` witness for `Connected.isIrreducible_convexAdjMatrix`: on `K₂`
(`Fin 2`), `A_{1/2}(K₂)` is irreducible. -/
theorem isIrreducible_convexAdjMatrix_top_fin_two_half :
    ((⊤ : SimpleGraph (Fin 2)).convexAdjMatrix (1 / 2 : ℝ)).IsIrreducible :=
  (connected_top (V := Fin 2)).isIrreducible_convexAdjMatrix (by norm_num) (by norm_num)

/-- Sharpness witness for the hypothesis `α < 1` in `Connected.isIrreducible_convexAdjMatrix`:
at `α = 1`, `((⊤ : SimpleGraph (Fin 2)).convexAdjMatrix 1)` is diagonal and not irreducible. -/
theorem not_isIrreducible_convexAdjMatrix_top_fin_two_one :
    ¬ ((⊤ : SimpleGraph (Fin 2)).convexAdjMatrix (1 : ℝ)).IsIrreducible := by
  intro hirr
  let _ : Quiver (Fin 2) := ((⊤ : SimpleGraph (Fin 2)).convexAdjMatrix (1 : ℝ)).toQuiver
  obtain ⟨p, -⟩ := hirr.connected (0 : Fin 2) (1 : Fin 2)
  have heq : ∀ {a b : Fin 2}, Quiver.Path a b → a = b := by
    intro a b q
    induction q with
    | nil => rfl
    | @cons x y _ e ih =>
      have hpos : (0 : ℝ) < (⊤ : SimpleGraph (Fin 2)).convexAdjMatrix (1 : ℝ) x y := e.down
      have hxy : x = y := by
        by_contra hne
        rw [convexAdjMatrix_apply_ne (⊤ : SimpleGraph (Fin 2)) (1 : ℝ) hne] at hpos
        split_ifs at hpos <;> norm_num at hpos
      exact ih.trans hxy
  exact (by decide : (0 : Fin 2) ≠ 1) (heq p)

/-- Positive non-cut-vertex witness on `pathGraph 3`: deleting endpoint `2` leaves a connected
induced subgraph. -/
theorem connected_induce_ne_two_pathGraph_three :
    ((pathGraph 3).induce {u : Fin 3 | u ≠ 2}).Connected := by
  have h01 : ((pathGraph 3).induce {u : Fin 3 | u ≠ 2}).Adj ⟨0, by decide⟩ ⟨1, by decide⟩ := by
    change (pathGraph 3).Adj 0 1
    simp [pathGraph_adj]
  have : Nonempty {u : Fin 3 // u ≠ 2} := ⟨⟨0, by decide⟩⟩
  refine ⟨fun a b ↦ ?_⟩
  rcases a with ⟨a, ha⟩
  rcases b with ⟨b, hb⟩
  fin_cases a <;> fin_cases b
  · exact Reachable.refl _
  · exact h01.reachable
  · exact absurd rfl hb
  · exact h01.symm.reachable
  · exact Reachable.refl _
  · exact absurd rfl hb
  · exact absurd rfl ha
  · exact absurd rfl ha
  · exact absurd rfl ha

/-- Cut-vertex witness on `pathGraph 3`: deleting the middle vertex `1` disconnects the induced
subgraph. -/
theorem not_connected_induce_ne_one_pathGraph_three :
    ¬ ((pathGraph 3).induce {u : Fin 3 | u ≠ 1}).Connected := by
  intro hconn
  obtain ⟨p⟩ := hconn ⟨0, by decide⟩ ⟨2, by decide⟩
  cases p with
  | @cons _ y _ hadj _ =>
    rcases y with ⟨y, hy⟩
    change (pathGraph 3).Adj 0 y at hadj
    fin_cases y
    · exact (pathGraph 3).loopless.irrefl 0 hadj
    · exact hy rfl
    · simp [pathGraph_adj] at hadj

end Witnesses

end SimpleGraph
