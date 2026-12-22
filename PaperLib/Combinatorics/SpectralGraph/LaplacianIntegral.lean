/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DistanceSpectrum.DiameterTwo
public import PaperLib.Combinatorics.StructuralDecomposition.Cograph
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
public import Mathlib.Combinatorics.SimpleGraph.Prod
public import Mathlib.Combinatorics.SimpleGraph.Sum

import PaperLib.Combinatorics.SpectralGraph.JoinSpectrum
import PaperLib.Combinatorics.SpectralGraph.LaplacianMoments
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic
public import TauCeti.Combinatorics.SimpleGraph.Charpoly.Sum

/-!
# Laplacian Eigenvalue Multiplicity, Laplacian Integrality, and Cartesian-Product Primality

This module develops three foundational topics in spectral and structural graph theory over
standard Lean axioms:

1. **Laplacian eigenvalue multiplicity and canonical Laplacian characteristic polynomials**:
   defines `SimpleGraph.lapMultiplicity G μ` without decidability binders as the algebraic
   multiplicity of `μ : ℝ` as a root of `(G.lapMatrix ℝ).charpoly`, proves graph-isomorphism
   invariance and equitable-partition multiplicity lower bounds via `Matrix.IsEquitablePartition`,
   and establishes closed-form Laplacian characteristic-polynomial identities over an arbitrary
   commutative ring `R` for edgeless graphs `⊥`, complete graphs `⊤`, disjoint sums `G ⊕g H`, and
   complements `Gᶜ` (the Kelmans–Merris complement polynomial identity).
2. **Laplacian integral graphs and Merris's cograph theorem**: extends
   `SimpleGraph.IsLaplacianIntegral` (imported from
   `PaperLib.Combinatorics.DistanceSpectrum.DiameterTwo`) with the `IsRoot` characterization
   `SimpleGraph.isLaplacianIntegral_iff_isRoot`, proves closure under edgeless, complete,
   subsingleton, disjoint-sum, complement, and complete-join constructions, and deduces Merris's
   theorem (`SimpleGraph.IsCograph.isLaplacianIntegral`) that every finite cograph is Laplacian
   integral.
3. **Cartesian-product primality and common-neighbor fiber obstructions**: defines
   `SimpleGraph.IsBoxProdPrime G` in a single universe parameter `u`, proves universe-independent
   elimination across arbitrary factor universes `Type v` and `Type w`, establishes the connected
   common-neighbor fiber obstruction criterion
   `SimpleGraph.isBoxProdPrime_of_no_cross_common_neighbor`, and evaluates concrete benchmark
   witnesses on `completeGraph (Fin 3)`, `pathGraph 3`, `cycleGraph 4`, and `pathGraph 4`.

## Main declarations

- **Laplacian multiplicity and equitable partitions (`SimpleGraph`)**:
  `SimpleGraph.lapMultiplicity`, `SimpleGraph.lapMultiplicity_def`,
  `SimpleGraph.lapMultiplicity_eq_count_roots`, `SimpleGraph.lapMultiplicity_pos_iff`,
  `SimpleGraph.Iso.lapMultiplicity_eq`,
  `SimpleGraph.charpoly_dvd_lapMatrix_of_isEquitablePartition`,
  `SimpleGraph.isRoot_charpoly_lapMatrix_of_isEquitablePartition`,
  `SimpleGraph.le_lapMultiplicity_of_isEquitablePartition`.
- **Canonical Laplacian characteristic polynomials (`SimpleGraph`)**:
  `SimpleGraph.charpoly_lapMatrix_bot`, `SimpleGraph.charpoly_lapMatrix_top`,
  
  `SimpleGraph.lapMatrix_compl`, `SimpleGraph.mul_charpoly_lapMatrix_compl`.
- **Laplacian integral graphs and Merris's theorem (`SimpleGraph`)**:
  `SimpleGraph.isLaplacianIntegral_iff_isRoot`, `SimpleGraph.isLaplacianIntegral_of_subsingleton`,
  `SimpleGraph.isLaplacianIntegral_bot`, `SimpleGraph.isLaplacianIntegral_top`,
  `SimpleGraph.IsLaplacianIntegral.sum`, `SimpleGraph.isLaplacianIntegral_sum_iff`,
  `SimpleGraph.IsLaplacianIntegral.compl`, `SimpleGraph.isLaplacianIntegral_compl_iff`,
  `SimpleGraph.IsLaplacianIntegral.join`, `SimpleGraph.isLaplacianIntegral_join_iff`,
  `SimpleGraph.IsCograph.isLaplacianIntegral`.
- **Cartesian-product primality and benchmark witnesses (`SimpleGraph`)**:
  `SimpleGraph.IsBoxProdPrime`, `SimpleGraph.isBoxProdPrime_def`,
  `SimpleGraph.isBoxProdPrime_iff`, `SimpleGraph.IsBoxProdPrime.nontrivial`,
  `SimpleGraph.IsBoxProdPrime.subsingleton_or_subsingleton`, `SimpleGraph.Iso.isBoxProdPrime_iff`,
  `SimpleGraph.isBoxProdPrime_of_no_cross_common_neighbor`,
  `SimpleGraph.isBoxProdPrime_completeGraph_fin_three`,
  `SimpleGraph.isBoxProdPrime_pathGraph_three`,
  `SimpleGraph.cycleGraphFourIsoBoxProd`, `SimpleGraph.cycleGraphFourIsoBoxProd_apply`,
  `SimpleGraph.cycleGraphFourIsoBoxProd_symm_apply`,
  `SimpleGraph.not_isBoxProdPrime_cycleGraph_four`,
  `SimpleGraph.charpoly_lapMatrix_pathGraph_three_ring`,
  `SimpleGraph.isLaplacianIntegral_cycleGraph_four`,
  `SimpleGraph.charpoly_lapMatrix_pathGraph_four`,
  `SimpleGraph.not_isLaplacianIntegral_pathGraph_four`.

## References

* Sunyo Moon, Hyungkee Yoo, *On the Laplacian spectrum of k-symmetric graphs*, arXiv:2211.11164
  (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix Polynomial

universe u v w

namespace SimpleGraph

/-! ### 1. Laplacian Eigenvalue Multiplicity and Equitable-Partition Bounds -/

section LapMultiplicity

/-- Algebraic (and geometric) multiplicity of `μ : ℝ` as a Laplacian eigenvalue of a finite simple
graph `G`, defined without decidability binders as the root multiplicity of `μ` in the monic
characteristic polynomial `(G.lapMatrix ℝ).charpoly`. -/
noncomputable def lapMultiplicity {V : Type*} [Fintype V] (G : SimpleGraph V) (μ : ℝ) : ℕ :=
  by classical exact ((G.lapMatrix ℝ).charpoly).rootMultiplicity μ

/-- Explicit unfolding of `SimpleGraph.lapMultiplicity` with arbitrary `[DecidableEq V]` and
`[DecidableRel G.Adj]` instances. -/
theorem lapMultiplicity_def {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    G.lapMultiplicity μ = ((G.lapMatrix ℝ).charpoly).rootMultiplicity μ := by
  unfold lapMultiplicity
  congr 3 <;> exact Subsingleton.elim _ _

/-- `SimpleGraph.lapMultiplicity G μ` equals the multiplicity of `μ` in the root multiset of
`(G.lapMatrix ℝ).charpoly`. -/
theorem lapMultiplicity_eq_count_roots {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    G.lapMultiplicity μ = ((G.lapMatrix ℝ).charpoly).roots.count μ := by
  rw [G.lapMultiplicity_def, Polynomial.count_roots]

/-- `SimpleGraph.lapMultiplicity G μ` is strictly positive if and only if `μ` is a root of
`(G.lapMatrix ℝ).charpoly`. -/
theorem lapMultiplicity_pos_iff {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (μ : ℝ) :
    0 < G.lapMultiplicity μ ↔ ((G.lapMatrix ℝ).charpoly).IsRoot μ := by
  rw [G.lapMultiplicity_def,
    Polynomial.rootMultiplicity_pos ((G.lapMatrix ℝ).charpoly_monic.ne_zero)]

/-- Graph isomorphisms preserve Laplacian eigenvalue multiplicities at every `μ : ℝ`. -/
theorem Iso.lapMultiplicity_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (μ : ℝ) :
    G.lapMultiplicity μ = H.lapMultiplicity μ := by
  classical
  rw [G.lapMultiplicity_def, H.lapMultiplicity_def, e.charpoly_lapMatrix_eq]

/-- If `π : V → κ` is a surjective equitable partition of `G.lapMatrix K` over a field `K` with
quotient matrix `M`, then `M.charpoly` divides `(G.lapMatrix K).charpoly`. -/
theorem charpoly_dvd_lapMatrix_of_isEquitablePartition {V κ K : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] [Field K] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → κ} (hπ : Function.Surjective π) {M : Matrix κ κ K}
    (h : Matrix.IsEquitablePartition π M (G.lapMatrix K)) :
    M.charpoly ∣ (G.lapMatrix K).charpoly :=
  h.charpoly_dvd hπ

/-- Every eigenvalue of an equitable quotient `M` of `G.lapMatrix ℝ` along a surjective partition
`π : V → κ` is a root of `(G.lapMatrix ℝ).charpoly`. -/
theorem isRoot_charpoly_lapMatrix_of_isEquitablePartition {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → κ} (hπ : Function.Surjective π) {M : Matrix κ κ ℝ}
    (h : Matrix.IsEquitablePartition π M (G.lapMatrix ℝ)) {μ : ℝ}
    (hμ : M.charpoly.IsRoot μ) :
    ((G.lapMatrix ℝ).charpoly).IsRoot μ :=
  h.isRoot_charpoly hπ hμ

/-- Equitable-partition multiplicity lower bound: if `π : V → κ` is surjective and
`Matrix.IsEquitablePartition π M (G.lapMatrix ℝ)` holds, then for every `μ : ℝ` the root
multiplicity of `μ` in `M.charpoly` is bounded above by `G.lapMultiplicity μ`. -/
theorem le_lapMultiplicity_of_isEquitablePartition {V κ : Type*} [Fintype V] [DecidableEq V]
    [Fintype κ] [DecidableEq κ] {G : SimpleGraph V} [DecidableRel G.Adj]
    {π : V → κ} (hπ : Function.Surjective π) {M : Matrix κ κ ℝ}
    (h : Matrix.IsEquitablePartition π M (G.lapMatrix ℝ)) (μ : ℝ) :
    M.charpoly.rootMultiplicity μ ≤ G.lapMultiplicity μ := by
  rw [G.lapMultiplicity_eq_count_roots, ← Polynomial.count_roots]
  exact Multiset.count_le_of_le μ (h.roots_charpoly_le hπ)

end LapMultiplicity

/-! ### 2. Canonical Laplacian Characteristic Polynomials -/

section CanonicalCharpoly

/-- Over any commutative ring `R`, the Laplacian characteristic polynomial of the edgeless graph
`⊥` on `V` is `X ^ Fintype.card V`. -/
theorem charpoly_lapMatrix_bot {V : Type*} [Fintype V] [DecidableEq V] (R : Type*) [CommRing R] :
    ((⊥ : SimpleGraph V).lapMatrix R).charpoly = Polynomial.X ^ Fintype.card V := by
  rw [lapMatrix_bot, Matrix.charpoly_zero]

/-- Over any commutative ring `R`, the Laplacian characteristic polynomial of the complete graph
`⊤` on a nonempty finite vertex type `V` is `X * (X - |V|) ^ (|V| - 1)`. -/
theorem charpoly_lapMatrix_top {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (R : Type*) [CommRing R] :
    ((⊤ : SimpleGraph V).lapMatrix R).charpoly =
      Polynomial.X * (Polynomial.X - (Fintype.card V : R[X])) ^ (Fintype.card V - 1) := by
  have hcm : ((⊤ : SimpleGraph V).lapMatrix R).charmatrix =
      Matrix.diagonal (fun _ : V ↦ Polynomial.X - (Fintype.card V : R[X])) +
        Matrix.vecMulVec (fun _ : V ↦ (1 : R[X])) (fun _ ↦ 1) := by
    rw [lapMatrix_top]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.charmatrix_apply_eq, Matrix.sub_apply, Matrix.natCast_apply, ite_true,
        Matrix.of_apply, Pi.one_apply, map_sub, map_natCast, map_one, Matrix.add_apply,
        Matrix.diagonal_apply_eq, Matrix.vecMulVec_apply]
      ring
    · simp [Matrix.natCast_apply, hij, Matrix.vecMulVec_apply]
  have hcard : 1 ≤ Fintype.card V := Fintype.card_pos
  have hpow : (Polynomial.X - (Fintype.card V : R[X])) ^ Fintype.card V =
      (Polynomial.X - (Fintype.card V : R[X])) *
        (Polynomial.X - (Fintype.card V : R[X])) ^ (Fintype.card V - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel hcard]
  rw [Matrix.charpoly, hcm, Matrix.det_diagonal_add_vecMulVec_prod_erase]
  simp only [Finset.prod_const, Finset.card_univ, one_mul,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.sum_const, nsmul_eq_mul, hpow]
  ring

private lemma degree_sum_inl' {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [LocallyFinite G] [LocallyFinite (G ⊕g H)] (v : V) :
    (G ⊕g H).degree (.inl v) = G.degree v := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun (u : V) _ ↦ (Sum.inl u : V ⊕ W)) ?_ ?_ ?_).symm
  · intro u hu
    exact ((G ⊕g H).mem_neighborFinset (.inl v) (.inl u)).mpr
      (sum_adj_inl.mpr ((G.mem_neighborFinset v u).mp hu))
  · intro u₁ _ u₂ _ h
    exact Sum.inl.inj h
  · intro x hx
    rcases x with u | w
    · exact ⟨u, (G.mem_neighborFinset v u).mpr
        (sum_adj_inl.mp (((G ⊕g H).mem_neighborFinset (.inl v) (.inl u)).mp hx)), rfl⟩
    · exact False.elim (not_adj_sum_inl_inr v w
        (((G ⊕g H).mem_neighborFinset (.inl v) (.inr w)).mp hx))

private lemma degree_sum_inr' {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W)
    [LocallyFinite H] [LocallyFinite (G ⊕g H)] (w : W) :
    (G ⊕g H).degree (.inr w) = H.degree w := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine (Finset.card_bij (fun (u : W) _ ↦ (Sum.inr u : V ⊕ W)) ?_ ?_ ?_).symm
  · intro u hu
    exact ((G ⊕g H).mem_neighborFinset (.inr w) (.inr u)).mpr
      (sum_adj_inr.mpr ((H.mem_neighborFinset w u).mp hu))
  · intro u₁ _ u₂ _ h
    exact Sum.inr.inj h
  · intro x hx
    rcases x with v | u
    · exact False.elim (not_adj_sum_inl_inr v w
        (((G ⊕g H).mem_neighborFinset (.inr w) (.inl v)).mp hx).symm)
    · exact ⟨u, (H.mem_neighborFinset w u).mpr
        (sum_adj_inr.mp (((G ⊕g H).mem_neighborFinset (.inr w) (.inr u)).mp hx)), rfl⟩

/-- Over any ring `R`, the combinatorial Laplacian of the complement graph `Gᶜ` satisfies
`Gᶜ.lapMatrix R = |V| • 1 - J - G.lapMatrix R`, where `J` is the all-ones matrix. -/
private theorem lapMatrix_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [Ring R] :
    Gᶜ.lapMatrix R =
      (Fintype.card V : R) • (1 : Matrix V V R) - Matrix.of (fun _ _ ↦ 1) - G.lapMatrix R := by
  refine Matrix.ext fun i j ↦ ?_
  by_cases hij : i = j
  · subst hij
    have hlt : G.degree i < Fintype.card V := G.degree_lt_card_verts i
    have hdeg : (Gᶜ.degree i : R) = (Fintype.card V : R) - 1 - (G.degree i : R) := by
      rw [G.degree_compl i, Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
    simp [lapMatrix, degMatrix, adjMatrix_apply, hdeg]
  · by_cases hadj : G.Adj i j
    · simp [lapMatrix, degMatrix, adjMatrix_apply, hij, hadj, compl_adj]
    · simp [lapMatrix, degMatrix, adjMatrix_apply, hij, hadj, compl_adj]

/-- **Kelmans–Merris complement Laplacian characteristic-polynomial identity**: over any
commutative ring `R` and on any finite vertex type `V` (including empty `V`),
`(X - |V|) * (Gᶜ.lapMatrix R).charpoly = (-1)^|V| * X * ((G.lapMatrix R).charpoly).comp (|V| - X)`.
-/
theorem mul_charpoly_lapMatrix_compl {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Type*) [CommRing R] :
    (Polynomial.X - (Fintype.card V : R[X])) * (Gᶜ.lapMatrix R).charpoly =
      (-1 : R[X]) ^ Fintype.card V * Polynomial.X *
        ((G.lapMatrix R).charpoly).comp ((Fintype.card V : R[X]) - Polynomial.X) := by
  let q : R[X] := (Fintype.card V : R[X]) - Polynomial.X
  let N : Matrix V V R[X] := ((G.lapMatrix R).charmatrix).map (fun p : R[X] ↦ p.comp q)
  let ones : V → R[X] := fun _ ↦ 1
  have hN_det : N.det = ((G.lapMatrix R).charpoly).comp q := by
    have hring : (Polynomial.compRingHom q).mapMatrix ((G.lapMatrix R).charmatrix) = N := by
      refine Matrix.ext fun i j ↦ ?_
      rfl
    have heval : ((G.lapMatrix R).charpoly).comp q =
        (Polynomial.compRingHom q) ((G.lapMatrix R).charmatrix.det) := rfl
    rw [heval, RingHom.map_det, hring]
  have hcm_compl : (Gᶜ.lapMatrix R).charmatrix = -(N - Matrix.vecMulVec ones ones) := by
    rw [lapMatrix_compl]
    refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.charmatrix_apply_eq, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, Matrix.of_apply, Matrix.neg_apply, Matrix.map_apply,
        Matrix.vecMulVec_apply, ones, q, N, smul_eq_mul, mul_one, map_sub, map_natCast, map_one,
        Polynomial.sub_comp, Polynomial.X_comp, Polynomial.C_comp]
      ring
    · simp only [Matrix.charmatrix_apply_ne _ _ _ hij, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_ne hij, Matrix.of_apply, Matrix.neg_apply, Matrix.map_apply,
        Matrix.vecMulVec_apply, ones, q, N, smul_eq_mul, mul_zero, zero_sub, map_sub, map_neg,
        map_one, Polynomial.neg_comp, Polynomial.C_comp]
      ring
  have hN_ones : N *ᵥ ones = q • ones := by
    have hlap_ones : G.lapMatrix R *ᵥ (1 : V → R) = 0 := lapMatrix_mulVec_one_eq_zero R G
    funext i
    have hrow : ∑ j : V, G.lapMatrix R i j = 0 := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hlap_ones i
    have hN_entry : ∀ j : V,
        N i j = (if i = j then q else 0) - Polynomial.C (G.lapMatrix R i j) := by
      intro j
      by_cases hij : i = j
      · subst hij
        simp [N, Matrix.charmatrix_apply_eq, Polynomial.sub_comp, Polynomial.X_comp,
          Polynomial.C_comp]
      · simp [N, hij, Polynomial.neg_comp, Polynomial.C_comp]
    simp only [Matrix.mulVec, dotProduct, ones, mul_one, Pi.smul_apply, smul_eq_mul]
    simp_rw [hN_entry, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
      ← map_sum, hrow, map_zero, sub_zero]
  have hadj_quad : q * (ones ⬝ᵥ (N.adjugate *ᵥ ones)) = (Fintype.card V : R[X]) * N.det := by
    have h1 : q * (ones ⬝ᵥ (N.adjugate *ᵥ ones)) = ones ⬝ᵥ (N.adjugate *ᵥ (q • ones)) := by
      rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rw [h1, ← hN_ones, Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec]
    simp [ones, dotProduct, nsmul_eq_mul, mul_comm]
  have hdet_compl : (Gᶜ.lapMatrix R).charpoly =
      (-1 : R[X]) ^ Fintype.card V * (N.det - ones ⬝ᵥ (N.adjugate *ᵥ ones)) := by
    rw [Matrix.charpoly, hcm_compl, Matrix.det_neg, Matrix.det_sub_vecMulVec_adjugate]
  have hxq : Polynomial.X - (Fintype.card V : R[X]) = -q := by simp [q]
  rw [hdet_compl, hxq]
  calc
    -q * ((-1 : R[X]) ^ Fintype.card V * (N.det - ones ⬝ᵥ (N.adjugate *ᵥ ones)))
        = (-1 : R[X]) ^ Fintype.card V *
            (q * (ones ⬝ᵥ (N.adjugate *ᵥ ones)) - q * N.det) := by ring
    _ = (-1 : R[X]) ^ Fintype.card V *
            ((Fintype.card V : R[X]) * N.det - q * N.det) := by rw [hadj_quad]
    _ = (-1 : R[X]) ^ Fintype.card V * Polynomial.X * N.det := by simp only [q]; ring
    _ = (-1 : R[X]) ^ Fintype.card V * Polynomial.X *
            ((G.lapMatrix R).charpoly).comp q := by rw [hN_det]

end CanonicalCharpoly

/-! ### 3. Laplacian Integral Graphs and Merris's Cograph Theorem -/

section LaplacianIntegral

/-- Characterization of `SimpleGraph.IsLaplacianIntegral` via polynomial roots
`((G.lapMatrix ℝ).charpoly).IsRoot μ`. -/
theorem isLaplacianIntegral_iff_isRoot {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsLaplacianIntegral ↔
      ∀ μ : ℝ, ((G.lapMatrix ℝ).charpoly).IsRoot μ → ∃ z : ℤ, (z : ℝ) = μ := by
  rw [isLaplacianIntegral_iff]
  refine ⟨fun h μ hμ ↦ ?_, fun h μ hμ ↦ ?_⟩
  · obtain ⟨k, hk⟩ := h μ ((Polynomial.mem_roots (G.lapMatrix ℝ).charpoly_monic.ne_zero).mpr hμ)
    exact ⟨k, hk.symm⟩
  · obtain ⟨z, hz⟩ := h μ ((Polynomial.mem_roots (G.lapMatrix ℝ).charpoly_monic.ne_zero).mp hμ)
    exact ⟨z, hz.symm⟩

-- `@[simp]` is omitted on the structural `IsLaplacianIntegral` lemmas below because
-- `SimpleGraph.isLaplacianIntegral_iff` in `DiameterTwo` is `@[simp]`.
/-- Every edgeless graph `⊥` on a finite vertex type `V` is Laplacian integral. -/
theorem isLaplacianIntegral_bot {V : Type*} [Fintype V] [DecidableEq V] :
    (⊥ : SimpleGraph V).IsLaplacianIntegral := by
  rw [isLaplacianIntegral_iff_isRoot]
  intro μ hμ
  rw [charpoly_lapMatrix_bot, Polynomial.IsRoot.def, Polynomial.eval_pow, Polynomial.eval_X,
    pow_eq_zero_iff'] at hμ
  exact ⟨0, by simp [hμ.1]⟩

/-- Every simple graph on a subsingleton vertex type (`|V| ≤ 1`) is Laplacian integral. -/
theorem isLaplacianIntegral_of_subsingleton {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Subsingleton V] : G.IsLaplacianIntegral := by
  have hbot : G = ⊥ := by
    ext u v
    simp [Subsingleton.elim u v]
  convert (isLaplacianIntegral_bot (V := V))

/-- Every complete graph `⊤` on a finite vertex type `V` is Laplacian integral. -/
theorem isLaplacianIntegral_top {V : Type*} [Fintype V] [DecidableEq V] :
    (⊤ : SimpleGraph V).IsLaplacianIntegral := by
  by_cases hne : Nonempty V
  · rw [isLaplacianIntegral_iff_isRoot]
    intro μ hμ
    rw [charpoly_lapMatrix_top, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
      mul_eq_zero, pow_eq_zero_iff'] at hμ
    rcases hμ with rfl | ⟨hsub, _⟩
    · exact ⟨0, by simp⟩
    · exact ⟨Fintype.card V, by simp [sub_eq_zero.mp hsub]⟩
  · have hEmpty : IsEmpty V := not_nonempty_iff.mp hne
    exact isLaplacianIntegral_of_subsingleton ⊤

/-- A disjoint sum `G ⊕g H` of finite simple graphs is Laplacian integral if and only if both
summands `G` and `H` are Laplacian integral. -/
theorem isLaplacianIntegral_sum_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj] :
    (G ⊕g H).IsLaplacianIntegral ↔ G.IsLaplacianIntegral ∧ H.IsLaplacianIntegral := by
  rw [isLaplacianIntegral_iff_isRoot, G.isLaplacianIntegral_iff_isRoot,
    H.isLaplacianIntegral_iff_isRoot]
  have hcp := charpoly_lapMatrix_sum G H ℝ
  constructor
  · intro hsum
    refine ⟨fun μ hμ ↦ hsum μ ?_, fun μ hμ ↦ hsum μ ?_⟩
    · rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_mul, hμ.eq_zero, zero_mul]
    · rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_mul, hμ.eq_zero, mul_zero]
  · rintro ⟨hG, hH⟩ μ hμ
    rw [hcp, Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero] at hμ
    exact hμ.elim (hG μ) (hH μ)

/-- Disjoint sums preserve Laplacian integrality. -/
theorem IsLaplacianIntegral.sum {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G ⊕g H).Adj]
    (hG : G.IsLaplacianIntegral) (hH : H.IsLaplacianIntegral) :
    (G ⊕g H).IsLaplacianIntegral :=
  isLaplacianIntegral_sum_iff.mpr ⟨hG, hH⟩

/-- Graph complementation preserves Laplacian integrality: if every Laplacian eigenvalue of `G` is
an integer, then every Laplacian eigenvalue of `Gᶜ` is an integer (`0`, `|V|`, or `|V| - μ` for an
integral eigenvalue `μ` of `G`). -/
theorem IsLaplacianIntegral.compl {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsLaplacianIntegral) : Gᶜ.IsLaplacianIntegral := by
  rw [isLaplacianIntegral_iff_isRoot] at hG ⊢
  intro μ hμ
  by_cases hμ0 : μ = 0
  · exact ⟨0, by simp [hμ0]⟩
  by_cases hμn : μ = (Fintype.card V : ℝ)
  · exact ⟨Fintype.card V, by simp [hμn]⟩
  have hid := congrArg (Polynomial.eval μ) (mul_charpoly_lapMatrix_compl G ℝ)
  simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_natCast,
    Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_one, Polynomial.eval_comp,
    hμ.eq_zero, mul_zero] at hid
  have hsign : (-1 : ℝ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (by norm_num)
  have hroot : ((G.lapMatrix ℝ).charpoly).IsRoot ((Fintype.card V : ℝ) - μ) := by
    rw [Polynomial.IsRoot.def]
    rcases mul_eq_zero.mp hid.symm with hleft | heval
    · exact False.elim ((mul_ne_zero hsign hμ0) hleft)
    · exact heval
  obtain ⟨z, hz⟩ := hG ((Fintype.card V : ℝ) - μ) hroot
  refine ⟨(Fintype.card V : ℤ) - z, ?_⟩
  push_cast
  linarith

/-- A finite simple graph's complement `Gᶜ` is Laplacian integral if and only if `G` is Laplacian
integral. -/
theorem isLaplacianIntegral_compl_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] :
    Gᶜ.IsLaplacianIntegral ↔ G.IsLaplacianIntegral := by
  refine ⟨fun h ↦ ?_, IsLaplacianIntegral.compl⟩
  convert h.compl
  exact (compl_compl G).symm

/-- A complete join `G.join H` of finite simple graphs is Laplacian integral if and only if both
`G` and `H` are Laplacian integral. -/
theorem isLaplacianIntegral_join_iff {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.join H).Adj] :
    (G.join H).IsLaplacianIntegral ↔ G.IsLaplacianIntegral ∧ H.IsLaplacianIntegral := by
  classical
  have hcongr : (G.join H)ᶜ.IsLaplacianIntegral ↔ (Gᶜ ⊕g Hᶜ).IsLaplacianIntegral := by
    refine Iso.isLaplacianIntegral_iff
      { toEquiv := Equiv.refl _
        map_rel_iff' := by
          intro u v
          rw [compl_join_eq_sum_compl]
          rfl }
  rw [← isLaplacianIntegral_compl_iff, hcongr, isLaplacianIntegral_sum_iff,
    isLaplacianIntegral_compl_iff, isLaplacianIntegral_compl_iff]

/-- Complete joins preserve Laplacian integrality. -/
theorem IsLaplacianIntegral.join {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel (G.join H).Adj]
    (hG : G.IsLaplacianIntegral) (hH : H.IsLaplacianIntegral) :
    (G.join H).IsLaplacianIntegral :=
  isLaplacianIntegral_join_iff.mpr ⟨hG, hH⟩

/-- **Merris's Theorem** (1998): every finite cograph (`P₄`-free simple graph) is Laplacian
integral. -/
theorem IsCograph.isLaplacianIntegral {V : Type u} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsCograph) : G.IsLaplacianIntegral := by
  suffices ∀ {W : Type u} {H : SimpleGraph W}, H.IsCotree →
      ∀ [Fintype W] [DecidableEq W] [DecidableRel H.Adj], H.IsLaplacianIntegral
    from this hG.isCotree
  intro W H hcot
  induction hcot with
  | of_subsingleton K =>
    intro _ _ _
    exact isLaplacianIntegral_of_subsingleton K
  | @sum U₁ U₂ K₁ K₂ _ _ ih₁ ih₂ =>
    intro hfin hdec hadj
    have hfin_sum : Finite (U₁ ⊕ U₂) := Finite.of_fintype (U₁ ⊕ U₂)
    have hfin₁ : Finite U₁ := Finite.of_injective (Sum.inl : U₁ → U₁ ⊕ U₂) Sum.inl_injective
    have hfin₂ : Finite U₂ := Finite.of_injective (Sum.inr : U₂ → U₁ ⊕ U₂) Sum.inr_injective
    let f₁ : Fintype U₁ := Fintype.ofFinite U₁
    let f₂ : Fintype U₂ := Fintype.ofFinite U₂
    let d₁ : DecidableEq U₁ := Classical.decEq U₁
    let d₂ : DecidableEq U₂ := Classical.decEq U₂
    let r₁ : DecidableRel K₁.Adj := Classical.decRel K₁.Adj
    let r₂ : DecidableRel K₂.Adj := Classical.decRel K₂.Adj
    let rsum : DecidableRel (K₁ ⊕g K₂).Adj := Classical.decRel _
    have hres : @IsLaplacianIntegral (U₁ ⊕ U₂) (@instFintypeSum U₁ U₂ f₁ f₂)
        (@instDecidableEqSum U₁ U₂ d₁ d₂) (K₁ ⊕g K₂) rsum :=
      @IsLaplacianIntegral.sum U₁ U₂ f₁ d₁ f₂ d₂ K₁ K₂ r₁ r₂ rsum (@ih₁ f₁ d₁ r₁) (@ih₂ f₂ d₂ r₂)
    convert hres
  | @join U₁ U₂ K₁ K₂ _ _ ih₁ ih₂ =>
    intro hfin hdec hadj
    have hfin_sum : Finite (U₁ ⊕ U₂) := Finite.of_fintype (U₁ ⊕ U₂)
    have hfin₁ : Finite U₁ := Finite.of_injective (Sum.inl : U₁ → U₁ ⊕ U₂) Sum.inl_injective
    have hfin₂ : Finite U₂ := Finite.of_injective (Sum.inr : U₂ → U₁ ⊕ U₂) Sum.inr_injective
    let f₁ : Fintype U₁ := Fintype.ofFinite U₁
    let f₂ : Fintype U₂ := Fintype.ofFinite U₂
    let d₁ : DecidableEq U₁ := Classical.decEq U₁
    let d₂ : DecidableEq U₂ := Classical.decEq U₂
    let r₁ : DecidableRel K₁.Adj := Classical.decRel K₁.Adj
    let r₂ : DecidableRel K₂.Adj := Classical.decRel K₂.Adj
    let rjoin : DecidableRel (K₁.join K₂).Adj := Classical.decRel _
    have hres : @IsLaplacianIntegral (U₁ ⊕ U₂) (@instFintypeSum U₁ U₂ f₁ f₂)
        (@instDecidableEqSum U₁ U₂ d₁ d₂) (K₁.join K₂) rjoin :=
      @IsLaplacianIntegral.join U₁ U₂ f₁ d₁ f₂ d₂ K₁ K₂ r₁ r₂ rjoin
        (@ih₁ f₁ d₁ r₁) (@ih₂ f₂ d₂ r₂)
    convert hres
  | @of_iso U₁ U₂ K₁ K₂ e _ ih =>
    intro hfin hdec hadj
    let f₁ : Fintype U₁ := Fintype.ofEquiv U₂ e.toEquiv.symm
    let d₁ : DecidableEq U₁ := Classical.decEq U₁
    let r₁ : DecidableRel K₁.Adj := Classical.decRel K₁.Adj
    exact (@Iso.isLaplacianIntegral_iff U₁ f₁ d₁ U₂ hfin hdec K₁ K₂ r₁ hadj e).mp
      (@ih f₁ d₁ r₁)

end LaplacianIntegral

/-! ### 4. Cartesian-Product Primality and Common-Neighbor Fiber Obstructions -/

section BoxProdPrime

/-- A simple graph `G` on `V : Type u` is *Cartesian-product prime* (`IsBoxProdPrime`) if `V` is
nontrivial (`|V| ≥ 2`) and every Cartesian decomposition `G ≃g H₁ □ H₂` with `W₁, W₂ : Type u` has
a subsingleton factor (`Subsingleton W₁ ∨ Subsingleton W₂`). Quantifying over `Type u` keeps a
single universe parameter on `IsBoxProdPrime`, while `IsBoxProdPrime.subsingleton_or_subsingleton`
eliminates into factors in arbitrary universes `Type v` and `Type w`. -/
def IsBoxProdPrime {V : Type u} (G : SimpleGraph V) : Prop :=
  Nontrivial V ∧ ∀ ⦃W₁ W₂ : Type u⦄ (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
    Nonempty (G ≃g H₁ □ H₂) → Subsingleton W₁ ∨ Subsingleton W₂

/-- Explicit unfolding of `SimpleGraph.IsBoxProdPrime`. -/
theorem isBoxProdPrime_def {V : Type u} (G : SimpleGraph V) :
    G.IsBoxProdPrime ↔
      Nontrivial V ∧ ∀ ⦃W₁ W₂ : Type u⦄ (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
        Nonempty (G ≃g H₁ □ H₂) → Subsingleton W₁ ∨ Subsingleton W₂ := by
  rfl

/-- Characterization of `SimpleGraph.IsBoxProdPrime`. -/
@[simp, grind =]
theorem isBoxProdPrime_iff {V : Type u} (G : SimpleGraph V) :
    G.IsBoxProdPrime ↔
      Nontrivial V ∧ ∀ ⦃W₁ W₂ : Type u⦄ (H₁ : SimpleGraph W₁) (H₂ : SimpleGraph W₂),
        Nonempty (G ≃g H₁ □ H₂) → Subsingleton W₁ ∨ Subsingleton W₂ := by
  rfl

/-- Every Cartesian-product prime graph has a nontrivial vertex type. -/
theorem IsBoxProdPrime.nontrivial {V : Type u} {G : SimpleGraph V} (hG : G.IsBoxProdPrime) :
    Nontrivial V :=
  hG.1

/-- Universe-polymorphic elimination for `SimpleGraph.IsBoxProdPrime`: if `G : SimpleGraph V`
(`V : Type u`) is Cartesian-product prime and `e : G ≃g H₁ □ H₂` with `W₁ : Type v` and
`W₂ : Type w` in arbitrary universes, then `Subsingleton W₁ ∨ Subsingleton W₂`. -/
theorem IsBoxProdPrime.subsingleton_or_subsingleton {V : Type u} {W₁ : Type v} {W₂ : Type w}
    {G : SimpleGraph V} {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂}
    (hG : G.IsBoxProdPrime) (e : G ≃g H₁ □ H₂) :
    Subsingleton W₁ ∨ Subsingleton W₂ := by
  have hnt : Nontrivial V := hG.1
  obtain ⟨v₀⟩ := (inferInstance : Nonempty V)
  let w₁₀ : W₁ := (e v₀).1
  let w₂₀ : W₂ := (e v₀).2
  let f₁ : W₁ → V := fun x ↦ e.symm (x, w₂₀)
  let f₂ : W₂ → V := fun y ↦ e.symm (w₁₀, y)
  have hf₁ : Function.Injective f₁ := fun a b h ↦
    (Prod.mk.inj (e.symm.injective h)).1
  have hf₂ : Function.Injective f₂ := fun a b h ↦
    (Prod.mk.inj (e.symm.injective h)).2
  let e₁ : W₁ ≃ Set.range f₁ := Equiv.ofInjective f₁ hf₁
  let e₂ : W₂ ≃ Set.range f₂ := Equiv.ofInjective f₂ hf₂
  let H₁' : SimpleGraph (Set.range f₁) := H₁.comap e₁.symm
  let H₂' : SimpleGraph (Set.range f₂) := H₂.comap e₂.symm
  let isoProd : H₁ □ H₂ ≃g H₁' □ H₂' :=
    { toEquiv := Equiv.prodCongr e₁ e₂
      map_rel_iff' := by
        intro x y
        simp [boxProd_adj, H₁', H₂'] }
  rcases hG.2 H₁' H₂' ⟨e.trans isoProd⟩ with hsub₁ | hsub₂
  · exact Or.inl e₁.subsingleton
  · exact Or.inr e₂.subsingleton

/-- Graph isomorphisms across arbitrary universes preserve and reflect Cartesian-product primality.
-/
theorem Iso.isBoxProdPrime_iff {V : Type u} {W : Type v}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.IsBoxProdPrime ↔ H.IsBoxProdPrime := by
  refine ⟨fun hG ↦ ?_, fun hH ↦ ?_⟩
  · have hnt : Nontrivial V := hG.1
    exact ⟨e.toEquiv.symm.nontrivial, fun W₁ W₂ H₁ H₂ ⟨eH⟩ ↦
      hG.subsingleton_or_subsingleton (e.trans eH)⟩
  · have hnt : Nontrivial W := hH.1
    exact ⟨e.toEquiv.nontrivial, fun W₁ W₂ H₁ H₂ ⟨eG⟩ ↦
      hH.subsingleton_or_subsingleton (e.symm.trans eG)⟩

private lemma exists_adj_of_connected_nontrivial {W : Type*} {H : SimpleGraph W}
    (hconn : H.Connected) [Nontrivial W] (w : W) : ∃ w' : W, H.Adj w w' := by
  obtain ⟨y, hy⟩ := exists_ne w
  obtain ⟨p⟩ := hconn w y
  cases p with
  | nil => exact False.elim (hy rfl)
  | @cons _ z _ hadj _ => exact ⟨z, hadj⟩

/-- **Common-neighbor fiber obstruction for Cartesian products**: if `G` is a connected nontrivial
simple graph possessing a base vertex `u : V` and a fiber labeling `π : V → α` such that
(i) at least two neighbors of `u` lie in distinct `π`-fibers, while
(ii) any two neighbors of `u` sharing a common neighbor `z ≠ u` lie in the same `π`-fiber,
then `G` is Cartesian-product prime (`G.IsBoxProdPrime`). -/
theorem isBoxProdPrime_of_no_cross_common_neighbor {V : Type u} {α : Type*} {G : SimpleGraph V}
    (hconn : G.Connected) (hnt : Nontrivial V) (u : V) (π : V → α)
    (hdiff : ∃ x₁ x₂ : V, G.Adj u x₁ ∧ G.Adj u x₂ ∧ π x₁ ≠ π x₂)
    (hsame : ∀ x y z : V, G.Adj u x → G.Adj u y → z ≠ u → G.Adj x z → G.Adj y z → π x = π y) :
    G.IsBoxProdPrime := by
  refine ⟨hnt, fun W₁ W₂ H₁ H₂ ⟨e⟩ ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hnt₁, hnt₂⟩ := hnot
  have hprod_conn : (H₁ □ H₂).Connected := e.connected_iff.mp hconn
  obtain ⟨hconn₁, hconn₂⟩ := connected_boxProd.mp hprod_conn
  let w₁ : W₁ := (e u).1
  let w₂ : W₂ := (e u).2
  have heu : e u = (w₁, w₂) := Prod.ext rfl rfl
  have hsymm_u : e.symm (w₁, w₂) = u := by rw [← heu, e.symm_apply_apply]
  obtain ⟨w₁', hw₁'⟩ := exists_adj_of_connected_nontrivial hconn₁ w₁
  obtain ⟨w₂', hw₂'⟩ := exists_adj_of_connected_nontrivial hconn₂ w₂
  have hcross : ∀ (a : W₁) (b : W₂), H₁.Adj w₁ a → H₂.Adj w₂ b →
      π (e.symm (a, w₂)) = π (e.symm (w₁, b)) := by
    intro a b ha hb
    refine hsame (e.symm (a, w₂)) (e.symm (w₁, b)) (e.symm (a, b)) ?_ ?_ ?_ ?_ ?_
    · rw [← hsymm_u, e.symm.map_adj_iff]
      exact boxProd_adj_left.mpr ha
    · rw [← hsymm_u, e.symm.map_adj_iff]
      exact boxProd_adj_right.mpr hb
    · intro hzu
      have hab : (a, b) = (w₁, w₂) := by
        simpa [heu] using congrArg e hzu
      exact H₁.ne_of_adj ha (Prod.mk.inj hab).1.symm
    · rw [e.symm.map_adj_iff]
      exact boxProd_adj_right.mpr hb
    · rw [e.symm.map_adj_iff]
      exact boxProd_adj_left.mpr ha
  have hall_eq : ∀ v : V, G.Adj u v → π v = π (e.symm (w₁', w₂)) := by
    intro v hv
    have hadj_prod : (H₁ □ H₂).Adj (w₁, w₂) (e v) := by
      rw [← heu]
      exact e.map_adj_iff.mpr hv
    have hv_eq : v = e.symm ((e v).1, (e v).2) := by simp
    rcases boxProd_adj.mp hadj_prod with ⟨ha, hb⟩ | ⟨hb, ha⟩
    · rw [hv_eq, ← hb, hcross (e v).1 w₂' ha hw₂', ← hcross w₁' w₂' hw₁' hw₂']
    · rw [hv_eq, ← ha, ← hcross w₁' (e v).2 hw₁' hb]
  obtain ⟨x₁, x₂, hx₁, hx₂, hne⟩ := hdiff
  exact hne ((hall_eq x₁ hx₁).trans (hall_eq x₂ hx₂).symm)

end BoxProdPrime

/-! ### 5. Concrete Benchmark Witnesses -/

section BenchmarkWitnesses

/-- The complete graph `K₃ = completeGraph (Fin 3)` is Cartesian-product prime. -/
theorem isBoxProdPrime_completeGraph_fin_three : (completeGraph (Fin 3)).IsBoxProdPrime := by
  have hconn : (completeGraph (Fin 3)).Connected := by
    refine Connected.mk fun u v ↦ ?_
    by_cases huv : u = v
    · subst huv; exact Reachable.refl _
    · exact Adj.reachable huv
  exact isBoxProdPrime_of_no_cross_common_neighbor hconn inferInstance 0 id
    ⟨1, 2, by decide, by decide, by decide⟩ (by decide)

/-- The `3`-vertex path graph `pathGraph 3` is Cartesian-product prime. -/
theorem isBoxProdPrime_pathGraph_three : (pathGraph 3).IsBoxProdPrime := by
  have h0 : ∀ v : Fin 3, (pathGraph 3).Reachable 0 v := by
    intro v
    fin_cases v
    · exact Reachable.refl 0
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (v := (1 : Fin 3)) (by decide)).trans (Adj.reachable (by decide))
  have hconn : (pathGraph 3).Connected :=
    Connected.mk fun u v ↦ (h0 u).symm.trans (h0 v)
  exact isBoxProdPrime_of_no_cross_common_neighbor hconn inferInstance 1 id
    ⟨0, 2, by decide, by decide, by decide⟩ (by decide)

/-- Explicit graph isomorphism `cycleGraph 4 ≃g completeGraph (Fin 2) □ completeGraph (Fin 2)`
sending `0, 1, 2, 3` along the Gray-code `4`-cycle `(0, 0), (0, 1), (1, 1), (1, 0)`. -/
def cycleGraphFourIsoBoxProd :
    cycleGraph 4 ≃g completeGraph (Fin 2) □ completeGraph (Fin 2) where
  toFun i :=
    if i = 0 then (0, 0)
    else if i = 1 then (0, 1)
    else if i = 2 then (1, 1)
    else (1, 0)
  invFun p :=
    if p.1 = 0 then (if p.2 = 0 then 0 else 1)
    else (if p.2 = 1 then 2 else 3)
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by decide

/-- Evaluation of `SimpleGraph.cycleGraphFourIsoBoxProd` on `Fin 4`. -/
@[simp]
theorem cycleGraphFourIsoBoxProd_apply (i : Fin 4) :
    cycleGraphFourIsoBoxProd i =
      if i = 0 then (0, 0)
      else if i = 1 then (0, 1)
      else if i = 2 then (1, 1)
      else (1, 0) := by
  rfl

/-- Evaluation of `SimpleGraph.cycleGraphFourIsoBoxProd.symm` on `Fin 2 × Fin 2`. -/
@[simp]
theorem cycleGraphFourIsoBoxProd_symm_apply (p : Fin 2 × Fin 2) :
    cycleGraphFourIsoBoxProd.symm p =
      if p.1 = 0 then (if p.2 = 0 then 0 else 1)
      else (if p.2 = 1 then 2 else 3) := by
  rfl

/-- The `4`-cycle `cycleGraph 4` is not Cartesian-product prime, as it decomposes as
`completeGraph (Fin 2) □ completeGraph (Fin 2)`. -/
theorem not_isBoxProdPrime_cycleGraph_four : ¬ (cycleGraph 4).IsBoxProdPrime := by
  intro hprime
  rcases hprime.2 (completeGraph (Fin 2)) (completeGraph (Fin 2)) ⟨cycleGraphFourIsoBoxProd⟩ with
    hsub | hsub
  · exact absurd (@Subsingleton.elim (Fin 2) hsub 0 1) (by decide)
  · exact absurd (@Subsingleton.elim (Fin 2) hsub 0 1) (by decide)

/-- Over any commutative ring `R`, the Laplacian characteristic polynomial of `pathGraph 3` is
`X * (X - 1) * (X - 3)`. -/
theorem charpoly_lapMatrix_pathGraph_three_ring (R : Type*) [CommRing R] :
    ((pathGraph 3).lapMatrix R).charpoly =
      Polynomial.X * (Polynomial.X - 1) * (Polynomial.X - 3) := by
  have hd0 : (pathGraph 3).degree 0 = 1 := by decide
  have hd1 : (pathGraph 3).degree 1 = 2 := by decide
  have hd2 : (pathGraph 3).degree 2 = 1 := by decide
  have ha01 : (pathGraph 3).Adj 0 1 := by decide
  have ha10 : (pathGraph 3).Adj 1 0 := by decide
  have ha12 : (pathGraph 3).Adj 1 2 := by decide
  have ha21 : (pathGraph 3).Adj 2 1 := by decide
  have hna02 : ¬ (pathGraph 3).Adj 0 2 := by decide
  have hna20 : ¬ (pathGraph 3).Adj 2 0 := by decide
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Fin.isValue, Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.sub_apply,
    lapMatrix, degMatrix, adjMatrix_apply, SimpleGraph.irrefl, hd0, hd1, hd2, ha01, ha10, ha12,
    ha21, hna02, hna20, Fin.reduceEq, ite_true, ite_false, Nat.cast_one, Nat.cast_ofNat,
    sub_zero, zero_sub, map_neg, map_zero, map_one, map_ofNat]
  ring

/-- The `4`-cycle `cycleGraph 4` is Laplacian integral (via Merris's cograph theorem, even though
it is not Cartesian-product prime). -/
theorem isLaplacianIntegral_cycleGraph_four : (cycleGraph 4).IsLaplacianIntegral :=
  isCograph_cycleGraph_four.isLaplacianIntegral

/-- Over any commutative ring `R`, the Laplacian characteristic polynomial of `pathGraph 4` is
`X * (X - 2) * (X ^ 2 - 4 * X + 2)`. -/
theorem charpoly_lapMatrix_pathGraph_four (R : Type*) [CommRing R] :
    ((pathGraph 4).lapMatrix R).charpoly =
      Polynomial.X * (Polynomial.X - 2) * (Polynomial.X ^ 2 - 4 * Polynomial.X + 2) := by
  let M : Matrix (Fin 4) (Fin 4) R[X] := ((pathGraph 4).lapMatrix R).charmatrix
  have hM02 : M 0 2 = 0 := by
    have hna02 : ¬ (pathGraph 4).Adj 0 2 := by decide
    simp [M, lapMatrix, degMatrix, adjMatrix_apply, hna02]
  have hM03 : M 0 3 = 0 := by
    have hna03 : ¬ (pathGraph 4).Adj 0 3 := by decide
    simp [M, lapMatrix, degMatrix, adjMatrix_apply, hna03]
  have hs00 : Fin.succ (0 : Fin 3) = 1 := rfl
  have hs01 : Fin.succ (1 : Fin 3) = 2 := rfl
  have hs02 : Fin.succ (2 : Fin 3) = 3 := rfl
  have hsa0 : (1 : Fin 4).succAbove 0 = 0 := rfl
  have hsa1 : (1 : Fin 4).succAbove 1 = 2 := rfl
  have hsa2 : (1 : Fin 4).succAbove 2 = 3 := rfl
  have hd0 : (pathGraph 4).degree 0 = 1 := by decide
  have hd1 : (pathGraph 4).degree 1 = 2 := by decide
  have hd2 : (pathGraph 4).degree 2 = 2 := by decide
  have hd3 : (pathGraph 4).degree 3 = 1 := by decide
  have ha01 : (pathGraph 4).Adj 0 1 := by decide
  have ha10 : (pathGraph 4).Adj 1 0 := by decide
  have ha12 : (pathGraph 4).Adj 1 2 := by decide
  have ha21 : (pathGraph 4).Adj 2 1 := by decide
  have ha23 : (pathGraph 4).Adj 2 3 := by decide
  have ha32 : (pathGraph 4).Adj 3 2 := by decide
  have hna20 : ¬ (pathGraph 4).Adj 2 0 := by decide
  have hna30 : ¬ (pathGraph 4).Adj 3 0 := by decide
  have hna13 : ¬ (pathGraph 4).Adj 1 3 := by decide
  have hna31 : ¬ (pathGraph 4).Adj 3 1 := by decide
  change M.det = _
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Fin.isValue, hM02, hM03, mul_zero, zero_mul, add_zero, Fin.val_zero, Fin.val_one,
    pow_zero, pow_one, one_mul, Fin.succAbove_zero, Matrix.det_fin_three, Matrix.submatrix_apply,
    hs00, hs01, hs02, hsa0, hsa1, hsa2]
  simp only [M, Fin.isValue, Matrix.charmatrix_apply, Matrix.diagonal_apply, Matrix.sub_apply,
    lapMatrix, degMatrix, adjMatrix_apply, SimpleGraph.irrefl, hd0, hd1, hd2, hd3, ha01, ha10,
    ha12, ha21, ha23, ha32, hna20, hna30, hna13, hna31, Fin.reduceEq, ite_true, ite_false,
    Nat.cast_one, Nat.cast_ofNat, sub_zero, zero_sub, map_neg, map_zero, map_one, map_ofNat]
  ring

/-- The `4`-vertex path graph `pathGraph 4` is not Laplacian integral: `2 - √2 ∈ (0, 1)` is a root
of `((pathGraph 4).lapMatrix ℝ).charpoly` that does not belong to `ℤ`. -/
theorem not_isLaplacianIntegral_pathGraph_four : ¬ (pathGraph 4).IsLaplacianIntegral := by
  rw [isLaplacianIntegral_iff_isRoot]
  intro hint
  have hroot : (((pathGraph 4).lapMatrix ℝ).charpoly).IsRoot (2 - Real.sqrt 2) := by
    rw [charpoly_lapMatrix_pathGraph_four ℝ, Polynomial.IsRoot.def]
    simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    have hsq : (2 - Real.sqrt 2) ^ 2 - 4 * (2 - Real.sqrt 2) + 2 = 0 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [hsq, mul_zero]
  obtain ⟨z, hz⟩ := hint (2 - Real.sqrt 2) hroot
  have hgt1 : (1 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hlt2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hz_pos : (0 : ℤ) < z := by
    exact_mod_cast (show (0 : ℝ) < (z : ℝ) by linarith)
  have hz_lt1 : z < (1 : ℤ) := by
    exact_mod_cast (show (z : ℝ) < (1 : ℝ) by linarith)
  omega

end BenchmarkWitnesses

end SimpleGraph
