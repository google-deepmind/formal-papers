/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.DenseGraphLimits.FractionalIsomorphism.TreeMoments
public import PaperLib.LinearAlgebra.Matrix.EquitablePartition
public import Mathlib.Analysis.Convex.DoublyStochasticMatrix
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import TauCeti.Combinatorics.DenseGraphLimits.HomDensity.Structural

/-!
# Fractional Isomorphism, Equitable Partitions, and Regularization

This module develops finite fractional isomorphism of simple graphs
(`SimpleGraph.AreFractionallyIsomorphic`), the realization of any finite tree as a syntactic
`RootedTree` (`SimpleGraph.IsTree.exists_rootedTree_iso`), the syntactic characterization of
graphon fractional isomorphism and equitable finite-graph graphons, and unconditional
$\ell_1$-bounded switching regularization for simple graphs, bipartite Boolean matrices, and
block-equitable graphs.

## Main declarations

- `SimpleGraph.AreFractionallyIsomorphic`, `.refl`, `.symm`, `.trans`, `.card_eq`,
  `.sum_degree_eq`, `.degree_le_of_forall_degree_le`,
  `areFractionallyIsomorphic_iff_exists_doublyStochastic`,
  `AreFractionallyIsomorphic.of_isEquitablePartition`.
- `SimpleGraph.IsTree.exists_rootedTree_iso`,
  `DenseGraphLimits.areFractionallyIsomorphic_iff_forall_rootedTree`,
  `DenseGraphLimits.AreFractionallyIsomorphic.of_commonEquitablePartition`,
  `DenseGraphLimits.AreFractionallyIsomorphic.of_commonEquitablePartition_of_card_eq`.
- `SimpleGraph.exists_regular_of_degree_hamming_le`,
  `Matrix.exists_bipartite_regular_hamming_le`,
  `SimpleGraph.exists_equitable_of_block_sizes_le`.
- `SimpleGraph.disjointTriangles`, `SimpleGraph.starFive`, `SimpleGraph.cycleFourPlusIso`,
  `SimpleGraph.twoMatching` and concrete non-vacuity, separation, and regularization witnesses.

## References

* Jan Hladký, Daniel Iľkovič, Jared León, Xichao Shu, *On cospectral graphons*, arXiv:2411.13229
  (2024) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section ComputableWitnesses

/-- Disjoint union of two triangles `2 K₃` on `Fin 6`. -/
def disjointTriangles : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, h.elim (fun ⟨a, b⟩ ↦ Or.inl ⟨b, a⟩)
    (fun ⟨a, b⟩ ↦ Or.inr ⟨b, a⟩)⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩
instance instDecidableRelDisjointTriangles : DecidableRel disjointTriangles.Adj := fun u v ↦
  inferInstanceAs (Decidable (u ≠ v ∧ ((u.val < 3 ∧ v.val < 3) ∨ (3 ≤ u.val ∧ 3 ≤ v.val))))

/-- The five-vertex star graph `K_{1,4}` centered at `0 : Fin 5`. -/
def starFive : SimpleGraph (Fin 5) where
  Adj u v := (u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨rfl, hne⟩ | ⟨rfl, hne⟩ <;> exact hne rfl⟩
instance instDecidableRelStarFive : DecidableRel starFive.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v ≠ 0) ∨ (v = 0 ∧ u ≠ 0)))

/-- Disjoint union `C₄ + K₁` on `Fin 5`, with an isolated vertex at `4`. -/
def cycleFourPlusIso : SimpleGraph (Fin 5) where
  Adj u v := ∃ (a b : Fin 4), u = a.castSucc ∧ v = b.castSucc ∧ (cycleGraph 4).Adj a b
  symm := ⟨fun _ _ ⟨a, b, hu, hv, hadj⟩ ↦ ⟨b, a, hv, hu, hadj.symm⟩⟩
  loopless := ⟨fun _ ⟨a, b, hu, hv, hadj⟩ ↦ by
    have hab : a = b := Fin.castSucc_inj.mp (hu.symm.trans hv)
    exact (cycleGraph 4).loopless.irrefl a (hab ▸ hadj)⟩
instance instDecidableRelCycleFourPlusIso : DecidableRel cycleFourPlusIso.Adj := fun u v ↦
  inferInstanceAs (Decidable (∃ (a b : Fin 4), u = a.castSucc ∧ v = b.castSucc ∧
    (cycleGraph 4).Adj a b))

/-- The two-edge matching `2 K₂` on `Fin 4`. -/
def twoMatching : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> exact absurd h1 (by decide)⟩
instance instDecidableRelTwoMatching : DecidableRel twoMatching.Adj := fun u v ↦
  inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨
    (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2)))
end ComputableWitnesses
end SimpleGraph

noncomputable section

open Finset Matrix

/-! ### 1. Finite Fractional Isomorphism and Equitable Partitions -/

namespace SimpleGraph
section FiniteFractionalIso

/-- Two finite simple graphs `G` and `H` are **fractionally isomorphic** if there exists a
doubly stochastic matrix `S : Matrix V₁ V₂ ℝ` intertwining their adjacency matrices:
`G.adjMatrix ℝ * S = S * H.adjMatrix ℝ`. -/
def AreFractionallyIsomorphic {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [DecidableRel G.Adj] [DecidableRel H.Adj] : Prop :=
  ∃ S : Matrix V₁ V₂ ℝ, (∀ u v, 0 ≤ S u v) ∧ (∀ u, ∑ v, S u v = 1) ∧
    (∀ v, ∑ u, S u v = 1) ∧ G.adjMatrix ℝ * S = S * H.adjMatrix ℝ

/-- Definitional unfolding of `SimpleGraph.AreFractionallyIsomorphic`. -/
theorem areFractionallyIsomorphic_def {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
      G.AreFractionallyIsomorphic H ↔
      ∃ S : Matrix V₁ V₂ ℝ, (∀ u v, 0 ≤ S u v) ∧ (∀ u, ∑ v, S u v = 1) ∧
        (∀ v, ∑ u, S u v = 1) ∧ G.adjMatrix ℝ * S = S * H.adjMatrix ℝ := Iff.rfl

/-- Characterization of `SimpleGraph.AreFractionallyIsomorphic` in terms of doubly stochastic
intertwiners. -/
@[simp, grind =]
theorem areFractionallyIsomorphic_iff {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (G : SimpleGraph V₁) (H : SimpleGraph V₂)
    [DecidableRel G.Adj] [DecidableRel H.Adj] :
      G.AreFractionallyIsomorphic H ↔
      ∃ S : Matrix V₁ V₂ ℝ, (∀ u v, 0 ≤ S u v) ∧ (∀ u, ∑ v, S u v = 1) ∧
        (∀ v, ∑ u, S u v = 1) ∧ G.adjMatrix ℝ * S = S * H.adjMatrix ℝ := Iff.rfl

/-- Every finite simple graph is fractionally isomorphic to itself. -/
theorem AreFractionallyIsomorphic.refl {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : G.AreFractionallyIsomorphic G := by
  classical
  exact ⟨1, fun u v ↦ by by_cases h : u = v <;> simp [Matrix.one_apply, h],
    fun _ ↦ by simp [Matrix.one_apply], fun _ ↦ by simp [Matrix.one_apply], by simp⟩

/-- Fractional isomorphism of finite simple graphs is symmetric. -/
theorem AreFractionallyIsomorphic.symm {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreFractionallyIsomorphic H) :
    H.AreFractionallyIsomorphic G := by
  obtain ⟨S, hnn, hrow, hcol, hint⟩ := h
  refine ⟨Sᵀ, fun v u ↦ hnn u v, hcol, hrow, ?_⟩
  have ht := congrArg Matrix.transpose hint
  rwa [Matrix.transpose_mul, Matrix.transpose_mul, G.transpose_adjMatrix,
    H.transpose_adjMatrix, eq_comm] at ht

/-- Fractional isomorphism of finite simple graphs is transitive. -/
theorem AreFractionallyIsomorphic.trans {V₁ V₂ V₃ : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} {K : SimpleGraph V₃}
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj]
    (hGH : G.AreFractionallyIsomorphic H) (hHK : H.AreFractionallyIsomorphic K) :
    G.AreFractionallyIsomorphic K := by
  obtain ⟨S₁, hnn₁, hrow₁, hcol₁, hint₁⟩ := hGH; obtain ⟨S₂, hnn₂, hrow₂, hcol₂, hint₂⟩ := hHK
  refine ⟨S₁ * S₂, fun u w ↦ Finset.sum_nonneg fun v _ ↦ mul_nonneg (hnn₁ u v) (hnn₂ v w),
    fun u ↦ ?_, fun w ↦ ?_, by rw [← Matrix.mul_assoc, hint₁, Matrix.mul_assoc, hint₂,
      Matrix.mul_assoc]⟩
  · simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hrow₂, mul_one, hrow₁]
  · simp only [Matrix.mul_apply]; rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hcol₁, one_mul, hcol₂]

/-- Fractionally isomorphic finite simple graphs have the same number of vertices. -/
theorem AreFractionallyIsomorphic.card_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreFractionallyIsomorphic H) :
    Fintype.card V₁ = Fintype.card V₂ := by
  obtain ⟨S, _, hrow, hcol, _⟩ := h
  exact Nat.cast_injective (R := ℝ) (by
    calc (Fintype.card V₁ : ℝ) = ∑ u : V₁, ∑ v : V₂, S u v := by simp [hrow]
      _ = ∑ v : V₂, ∑ u : V₁, S u v := Finset.sum_comm
      _ = Fintype.card V₂ := by simp [hcol])
private lemma card_filter_adj_eq_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (Finset.univ.filter fun v : V ↦ G.Adj u v).card = G.degree u := by
  rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
private lemma adjMatrix_mulVec_one {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (u : V) :
    (G.adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ))) u = (G.degree u : ℝ) := by
  simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, mul_one]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, card_filter_adj_eq_degree]
private lemma degree_eq_sum_intertwiner_mul_degree {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {S : Matrix V₁ V₂ ℝ} (hrow : ∀ u, ∑ v, S u v = 1)
    (hint : G.adjMatrix ℝ * S = S * H.adjMatrix ℝ) (u : V₁) :
    (G.degree u : ℝ) = ∑ v : V₂, S u v * (H.degree v : ℝ) := by
  have hS1 : S *ᵥ (fun _ ↦ (1 : ℝ)) = fun _ ↦ 1 :=
    funext fun x ↦ by simp [Matrix.mulVec, dotProduct, hrow x]
  have hmul : ((G.adjMatrix ℝ * S) *ᵥ (fun _ ↦ (1 : ℝ))) u =
      ((S * H.adjMatrix ℝ) *ᵥ (fun _ ↦ (1 : ℝ))) u := by rw [hint]
  rw [← Matrix.mulVec_mulVec, hS1, adjMatrix_mulVec_one, ← Matrix.mulVec_mulVec] at hmul
  exact hmul.trans (Finset.sum_congr rfl fun v _ ↦ by rw [← adjMatrix_mulVec_one H v])

/-- Fractionally isomorphic finite simple graphs have equal degree sums (hence equal edge
counts). -/
theorem AreFractionallyIsomorphic.sum_degree_eq {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreFractionallyIsomorphic H) :
    ∑ u : V₁, G.degree u = ∑ v : V₂, H.degree v := by
  obtain ⟨S, _, hrow, hcol, hint⟩ := h
  exact_mod_cast (by
    simp_rw [degree_eq_sum_intertwiner_mul_degree hrow hint]
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, hcol, one_mul] :
    (∑ u : V₁, (G.degree u : ℝ)) = ∑ v : V₂, (H.degree v : ℝ))

/-- If `G` is fractionally isomorphic to `H` and every vertex of `H` has degree at most `d`,
then every vertex of `G` has degree at most `d`. -/
theorem AreFractionallyIsomorphic.degree_le_of_forall_degree_le {V₁ V₂ : Type*} [Fintype V₁]
    [Fintype V₂] {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (h : G.AreFractionallyIsomorphic H) {d : ℕ}
    (hd : ∀ v : V₂, H.degree v ≤ d) (u : V₁) : G.degree u ≤ d := by
  obtain ⟨S, hnn, hrow, _, hint⟩ := h; exact_mod_cast (by
    rw [degree_eq_sum_intertwiner_mul_degree hrow hint]
    calc ∑ v : V₂, S u v * (H.degree v : ℝ)
        ≤ ∑ v : V₂, S u v * (d : ℝ) := Finset.sum_le_sum fun v _ ↦
          mul_le_mul_of_nonneg_left (by exact_mod_cast hd v) (hnn u v)
      _ = (d : ℝ) := by rw [← Finset.sum_mul, hrow u, one_mul] :
    (G.degree u : ℝ) ≤ (d : ℝ))

/-- On a shared finite vertex type `V` (in particular `Fin n`), `G.AreFractionallyIsomorphic H`
holds if and only if there exists `S ∈ doublyStochastic ℝ V` intertwining their adjacency
matrices. -/
theorem areFractionallyIsomorphic_iff_exists_doublyStochastic {V : Type*} [Fintype V]
    [DecidableEq V] (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] :
    G.AreFractionallyIsomorphic H ↔
      ∃ S ∈ doublyStochastic ℝ V, G.adjMatrix ℝ * S = S * H.adjMatrix ℝ := by
  simp only [areFractionallyIsomorphic_iff, mem_doublyStochastic_iff_sum, and_assoc]
private lemma card_fiber_mul_quotient_adjMatrix_eq {V k : Type*} [Fintype V] [DecidableEq k]
    (G : SimpleGraph V) [DecidableRel G.Adj] {π : V → k} {M : Matrix k k ℝ}
    (h : Matrix.IsEquitablePartition π M (G.adjMatrix ℝ)) (a b : k) :
    ((Finset.univ.filter fun u : V ↦ π u = a).card : ℝ) * M a b =
      ((Finset.univ.filter fun v : V ↦ π v = b).card : ℝ) * M b a := by
  have hsum : ∀ x y : k, (∑ u ∈ Finset.univ.filter (fun u : V ↦ π u = x),
        ∑ v ∈ Finset.univ.filter (fun v : V ↦ π v = y), G.adjMatrix ℝ u v) =
      ((Finset.univ.filter fun u : V ↦ π u = x).card : ℝ) * M x y := fun x y ↦ by
    rw [Finset.sum_congr rfl fun u hu ↦ by rw [h u y, (Finset.mem_filter.mp hu).2],
      Finset.sum_const, nsmul_eq_mul]
  rw [← hsum a b, Finset.sum_comm (f := fun u v ↦ G.adjMatrix ℝ u v)]
  simp_rw [show ∀ v u : V, G.adjMatrix ℝ u v = G.adjMatrix ℝ v u from
    fun _ _ ↦ by simp [SimpleGraph.adjMatrix_apply, G.adj_comm]]
  exact hsum b a

/-- Two finite graphs admitting equitable partitions with the same quotient matrix `M` and equal
cell cardinalities are fractionally isomorphic via the block-uniform doubly stochastic
intertwiner. -/
theorem AreFractionallyIsomorphic.of_isEquitablePartition {V₁ V₂ k : Type*}
    [Fintype V₁] [Fintype V₂] [DecidableEq k]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {π₁ : V₁ → k} {π₂ : V₂ → k} {M : Matrix k k ℝ}
    (h₁ : Matrix.IsEquitablePartition π₁ M (G.adjMatrix ℝ))
    (h₂ : Matrix.IsEquitablePartition π₂ M (H.adjMatrix ℝ))
    (hcard : ∀ c : k, (Finset.univ.filter fun u : V₁ ↦ π₁ u = c).card =
      (Finset.univ.filter fun v : V₂ ↦ π₂ v = c).card) :
    G.AreFractionallyIsomorphic H := by
  let c₁ : k → ℕ := fun c ↦ (Finset.univ.filter fun u : V₁ ↦ π₁ u = c).card
  let c₂ : k → ℕ := fun c ↦ (Finset.univ.filter fun v : V₂ ↦ π₂ v = c).card
  let S : Matrix V₁ V₂ ℝ := Matrix.of fun u v ↦ if π₁ u = π₂ v then ((c₁ (π₁ u) : ℝ)⁻¹) else 0
  have hc₁_pos : ∀ u : V₁, 0 < (c₁ (π₁ u) : ℝ) := fun u ↦ by
    exact_mod_cast (Finset.card_pos (s := Finset.univ.filter fun x : V₁ ↦ π₁ x = π₁ u)).mpr
      ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, rfl⟩⟩
  have hc₂_pos : ∀ v : V₂, 0 < (c₂ (π₂ v) : ℝ) := fun v ↦ by
    exact_mod_cast (Finset.card_pos (s := Finset.univ.filter fun x : V₂ ↦ π₂ x = π₂ v)).mpr
      ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  refine ⟨S, fun u v ↦ by dsimp only [S, Matrix.of_apply]; split_ifs <;> positivity,
    fun u ↦ ?_, fun v ↦ ?_, ?_⟩
  · calc ∑ v : V₂, S u v = ∑ v ∈ Finset.univ.filter (fun v : V₂ ↦ π₂ v = π₁ u),
          ((c₁ (π₁ u) : ℝ)⁻¹) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun v _ ↦ ?_
          dsimp only [S, Matrix.of_apply]; by_cases huv : π₁ u = π₂ v <;> simp [huv, eq_comm]
      _ = (c₂ (π₁ u) : ℝ) * (c₁ (π₁ u) : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
          have heq : (c₂ (π₁ u) : ℝ) = c₁ (π₁ u) := by exact_mod_cast (hcard (π₁ u)).symm
          rw [heq, mul_inv_cancel₀ (hc₁_pos u).ne']
  · calc ∑ u : V₁, S u v = ∑ u ∈ Finset.univ.filter (fun u : V₁ ↦ π₁ u = π₂ v),
          ((c₁ (π₂ v) : ℝ)⁻¹) := by
          rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun u _ ↦ ?_
          dsimp only [S, Matrix.of_apply]; by_cases huv : π₁ u = π₂ v <;> simp [huv]
      _ = (c₁ (π₂ v) : ℝ) * (c₁ (π₂ v) : ℝ)⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = 1 := by
          have hpos : 0 < (c₁ (π₂ v) : ℝ) := by simpa [c₁, c₂, hcard (π₂ v)] using hc₂_pos v
          rw [mul_inv_cancel₀ hpos.ne']
  · ext u v
    have hlhs : (G.adjMatrix ℝ * S) u v = M (π₁ u) (π₂ v) * (c₁ (π₂ v) : ℝ)⁻¹ := by
      rw [Matrix.mul_apply, ← h₁ u (π₂ v), Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      dsimp only [S, Matrix.of_apply]; by_cases hxv : π₁ x = π₂ v <;> simp [hxv]
    have hrhs : (S * H.adjMatrix ℝ) u v = (c₁ (π₁ u) : ℝ)⁻¹ * M (π₂ v) (π₁ u) := by
      rw [Matrix.mul_apply, ← h₂ v (π₁ u), Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ ↦ ?_; dsimp only [S, Matrix.of_apply]
      by_cases huy : π₁ u = π₂ y <;> simp [huy, eq_comm, SimpleGraph.adjMatrix_apply, H.adj_comm]
    have hbal := card_fiber_mul_quotient_adjMatrix_eq G h₁ (π₁ u) (π₂ v)
    have hb : (c₁ (π₂ v) : ℝ) ≠ 0 :=
      (by simpa [c₁, c₂, hcard (π₂ v)] using hc₂_pos v : 0 < (c₁ (π₂ v) : ℝ)).ne'
    have hdiv : M (π₁ u) (π₂ v) / (c₁ (π₂ v) : ℝ) = M (π₂ v) (π₁ u) / (c₁ (π₁ u) : ℝ) :=
      (div_eq_div_iff hb (hc₁_pos u).ne').mpr (by linarith)
    rw [hlhs, hrhs]; simpa [div_eq_mul_inv, mul_comm] using hdiv
end FiniteFractionalIso
end SimpleGraph

/-! ### 2. Rooted Tree Realization and Graphon Characterization -/

namespace SimpleGraph
section RootedTreeIso
open TauCeti.DenseGraphLimits DenseGraphLimits
private def walkInduce {V : Type*} {G : SimpleGraph V} {s : Set V} :
    ∀ {a c : V} (p : G.Walk a c), (∀ z ∈ p.support, z ∈ s) →
      ∀ ha : a ∈ s, ∀ hc : c ∈ s, (G.induce s).Walk ⟨a, ha⟩ ⟨c, hc⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons (v := b) hadj q, hmem, _ha, hc =>
    Walk.cons (G := G.induce s)
      (v := ⟨b, hmem b (List.mem_cons_of_mem _ (Walk.start_mem_support q))⟩) hadj
      (walkInduce q (fun z hz ↦ hmem z (List.mem_cons_of_mem _ hz)) _ hc)
private lemma walk_induce_not_mem_root {V : Type*} {G : SimpleGraph V} {r : V}
    {a b : ({r}ᶜ : Set V)} (q : (G.induce ({r}ᶜ : Set V)).Walk a b) :
    ∀ z ∈ (q.map (@Embedding.induce V G ({r}ᶜ : Set V)).toHom).support, z ≠ r := by
  intro z hz hzr; rw [Walk.support_map, List.mem_map] at hz; obtain ⟨w, _, rfl⟩ :=
      hz; exact w.property hzr
private lemma existsUnique_adj_of_induce_compl {V : Type*} {F : SimpleGraph V} (hF : F.IsTree)
    (r : V) (C : (F.induce ({r}ᶜ : Set V)).ConnectedComponent) : ∃! u : C, F.Adj r u.val.val := by
  classical
  let S : Set V := {r}ᶜ; let F' : SimpleGraph S := F.induce S
  obtain ⟨w, hw⟩ := C.exists_rep; obtain ⟨p⟩ := hF.connected r w.val
  let q : F.Walk r w.val := p.toPath.val
  have hq_path : q.IsPath := p.toPath.property
  have hq_not_nil : ¬ q.Nil := Walk.not_nil_of_ne (fun heq ↦ w.property heq.symm)
  have hadj_snd : F.Adj r q.snd := q.adj_snd hq_not_nil
  have htail_mem : ∀ z ∈ q.tail.support, z ∈ S := by
    intro z hz hzr; have hnodup := hq_path.support_nodup
    rw [← q.cons_tail_eq hq_not_nil, Walk.support_cons, List.nodup_cons] at hnodup
    exact hnodup.1 (hzr ▸ hz)
  have hsnd_mem : q.snd ∈ S := htail_mem q.snd (Walk.start_mem_support _)
  have hsnd_in_C : ⟨q.snd, hsnd_mem⟩ ∈ C.supp := by
    rw [ConnectedComponent.mem_supp_iff, ← hw]
    exact ConnectedComponent.eq.mpr (Walk.reachable
        (walkInduce q.tail htail_mem hsnd_mem w.property))
  refine ⟨⟨⟨q.snd, hsnd_mem⟩, hsnd_in_C⟩, hadj_snd, ?_⟩
  rintro ⟨⟨u, huS⟩, huC⟩ hadj_u; dsimp only at hadj_u
  let p' := (C.reachable_of_mem_supp huC hsnd_in_C).some.toPath
  let qF : F.Walk u q.snd := p'.val.map (@Embedding.induce V F S).toHom
  have h1_path : (Walk.cons hadj_u qF).IsPath := (Walk.cons_isPath_iff hadj_u qF).mpr
    ⟨p'.property.map (@Embedding.induce V F S).injective, fun hr ↦ walk_induce_not_mem_root p'.val
        r hr rfl⟩
  have h2_path : (Walk.cons hadj_snd Walk.nil).IsPath :=
    (Walk.cons_isPath_iff hadj_snd Walk.nil).mpr ⟨Walk.IsPath.nil, by simp [F.ne_of_adj hadj_snd]⟩
  have hval : Walk.cons hadj_u qF = Walk.cons hadj_snd Walk.nil := congrArg Subtype.val
    ((hF.isAcyclic.subsingleton_path r q.snd).elim
      (⟨Walk.cons hadj_u qF, h1_path⟩ : F.Path r q.snd) ⟨Walk.cons hadj_snd Walk.nil, h2_path⟩)
  have hsnd_eq : u = q.snd := by
    have h1 := congrArg (fun p : F.Walk r q.snd ↦ p.getVert 1) hval
    simpa [Walk.getVert] using h1
  exact Subtype.ext (Subtype.ext hsnd_eq)
private def toGraphIsoOfEq {T₁ T₂ : RootedTree} (h : T₁ = T₂) : T₁.toGraph ≃g T₂.toGraph :=
  h ▸ SimpleGraph.Iso.refl
private lemma toGraphIsoOfEq_root {T₁ T₂ : RootedTree} (h : T₁ = T₂) :
    (toGraphIsoOfEq h) T₁.root = T₂.root := by subst h; rfl
private theorem exists_rootedTree_iso_aux (n : ℕ) :
    ∀ {V : Type*} [Finite V] (F : SimpleGraph V),
      Nat.card V = n → F.IsTree → ∀ r : V,
        ∃ T : RootedTree, ∃ e : T.toGraph ≃g F, e T.root = r := by classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ F hn hF r; have : Fintype V := Fintype.ofFinite V
    let S : Set V := {r}ᶜ; let F' : SimpleGraph S := F.induce S
    let comps : List F'.ConnectedComponent := Finset.univ.toList
    have hcomps_nodup : comps.Nodup := Finset.nodup_toList Finset.univ
    have hsub : ∀ C : F'.ConnectedComponent,
        ∃ T : RootedTree, ∃ e : T.toGraph ≃g C.toSimpleGraph, F.Adj r (e T.root).val.val := by
      intro C; obtain ⟨uC, huC_adj, _⟩ := existsUnique_adj_of_induce_compl hF r C
      have hcard_lt : Nat.card C < n := by
        rw [Nat.card_eq_fintype_card]; rw [Nat.card_eq_fintype_card] at hn
        have := Fintype.card_le_of_injective (fun x : C ↦ x.val) Subtype.coe_injective
        have := Fintype.card_subtype_lt (p := (· ∈ S)) (x := r) (by simp [S])
        have hS_eq : Fintype.card ↑S = Fintype.card { x // x ∈ S } := rfl
        omega
      exact (ih (Nat.card C) hcard_lt C.toSimpleGraph rfl
        ((hF.isAcyclic.induce S).isTree_connectedComponent C) uC).imp fun T ⟨e, he⟩ ↦
        ⟨e, he ▸ huC_adj⟩
    choose T_of e_of h_adj_of using fun i : Fin comps.length ↦ hsub comps[i]
    let cs : List RootedTree := List.ofFn T_of
    have hlen : cs.length = comps.length := List.length_ofFn
    let idxOf : Fin cs.length → Fin comps.length := fun i ↦ ⟨i.val, hlen ▸ i.isLt⟩
    let φ : ∀ i : Fin cs.length, (cs[i]).toGraph ≃g (comps[idxOf i]).toSimpleGraph := fun i ↦
      (e_of (idxOf i)).comp (toGraphIsoOfEq (by simp [cs, idxOf]))
    have hφ_root : ∀ i : Fin cs.length, φ i (cs[i]).root = e_of (idxOf i) (T_of (idxOf i)).root :=
      fun i ↦ congrArg (e_of (idxOf i)) (toGraphIsoOfEq_root _)
    let f : (RootedTree.node cs).Vertex → V
      | .root _ => r
      | .child i w => (φ i w).val.val
    have hf_inj : Function.Injective f := by
      intro a b hab; cases a with
      | root _ => cases b with
        | root _ => rfl
        | child j w => exact False.elim ((φ j w).val.property hab.symm)
      | child i u => cases b with
        | root _ => exact False.elim ((φ i u).val.property hab)
        | child j w =>
          have hval : (φ i u).val = (φ j w).val := Subtype.ext hab
          have hij_idx : idxOf i = idxOf j := Fin.ext ((List.Nodup.getElem_inj_iff hcomps_nodup).mp
            (ConnectedComponent.eq_of_common_vertex (φ i u).property (hval ▸ (φ j w).property)))
          have hij : i = j := by cases i; cases j; exact Fin.ext (Fin.mk.inj hij_idx)
          subst hij; rw [(φ i).injective (Subtype.ext hval)]
    have hf_surj : Function.Surjective f := by
      intro v; by_cases hv : v = r
      · subst hv; exact ⟨.root cs, rfl⟩
      · obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp
          (Finset.mem_toList.mpr (Finset.mem_univ (F'.connectedComponentMk ⟨v, hv⟩)))
        let i : Fin cs.length := ⟨j, hlen ▸ hj_lt⟩
        have hv_in : (⟨v, hv⟩ : S) ∈ comps[idxOf i] := by
          change (⟨v, hv⟩ : S) ∈ comps[j]; rw [hj_eq]; rfl
        exact ⟨.child i ((φ i).symm ⟨⟨v, hv⟩, hv_in⟩), by dsimp only [f]; simp⟩
    let equiv : (RootedTree.node cs).Vertex ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
    have hroot_child : ∀ (i : Fin cs.length) (w : (cs[i]).Vertex),
        w = (cs[i]).root ↔ F.Adj r (φ i w).val.val := fun i w ↦ by
      obtain ⟨uC, huC_adj, huC_uniq⟩ := existsUnique_adj_of_induce_compl hF r (comps[idxOf i])
      have hφ_eq : φ i (cs[i]).root = uC := by rw [hφ_root, huC_uniq _ (h_adj_of (idxOf i))]
      exact ⟨by rintro rfl; rw [hφ_eq]; exact huC_adj,
        fun hadj ↦ (φ i).injective (hφ_eq.symm ▸ huC_uniq (φ i w) hadj)⟩
    have hmap : ∀ a b : (RootedTree.node cs).Vertex,
        (RootedTree.node cs).toGraph.Adj a b ↔ F.Adj (equiv a) (equiv b) := by
      intro a b; cases a with
      | root _ => cases b with
        | root _ => simp [equiv, f]
        | child j w =>
          change (RootedTree.node cs).toGraph.Adj (.root cs) (.child j w) ↔ F.Adj r (φ j w).val.val
          rw [RootedTree.toGraph_adj_root_child]; exact hroot_child j w
      | child i u => cases b with
        | root _ =>
          change (RootedTree.node cs).toGraph.Adj (.child i u) (.root cs) ↔ F.Adj (φ i u).val.val r
          rw [RootedTree.toGraph_adj_child_root, F.adj_comm]; exact hroot_child i u
        | child j w =>
          change (RootedTree.node cs).toGraph.Adj (.child i u) (.child j w) ↔
            F.Adj (φ i u).val.val (φ j w).val.val
          by_cases hij : i = j
          · subst hij; rw [RootedTree.toGraph_adj_child_child_same]; exact (φ i).map_rel_iff.symm
          · refine ⟨fun h ↦ False.elim (hij (RootedTree.eq_of_toGraph_adj_child_child h)),
              fun hadj ↦ ?_⟩
            have hcomp_eq : comps[idxOf i] = comps[idxOf j] := by
              rw [((ConnectedComponent.mem_supp_iff _ _).mp (φ i u).property).symm,
                ((ConnectedComponent.mem_supp_iff _ _).mp (φ j w).property).symm]
              exact ConnectedComponent.connectedComponentMk_eq_of_adj hadj
            have hij_idx : idxOf i = idxOf j :=
              Fin.ext ((List.Nodup.getElem_inj_iff hcomps_nodup).mp hcomp_eq)
            exact False.elim (hij (by cases i; cases j; exact Fin.ext (Fin.mk.inj hij_idx)))
    exact ⟨.node cs, ⟨equiv, fun {a b} ↦ (hmap a b).symm⟩, by simp [equiv, f]⟩

/-- Every finite tree `F` rooted at an arbitrary vertex `r` is graph-isomorphic to `T.toGraph`
for some syntactic `RootedTree` `T`, sending `T.root` to `r`. -/
theorem IsTree.exists_rootedTree_iso {V : Type*} [Finite V]
    {F : SimpleGraph V} (hF : F.IsTree) (r : V) :
    ∃ T : RootedTree, ∃ e : T.toGraph ≃g F, e T.root = r :=
  exists_rootedTree_iso_aux (Nat.card V) F rfl hF r
end RootedTreeIso
end SimpleGraph

namespace DenseGraphLimits
section GraphonRootedTree

open MeasureTheory TauCeti.DenseGraphLimits
open _root_.SimpleGraph
open scoped _root_.unitInterval

/-- Two graphons on possibly distinct probability spaces are fractionally isomorphic if and only
if they agree on the homomorphism density of every syntactic `RootedTree`. -/
theorem areFractionallyIsomorphic_iff_forall_rootedTree
    {Ω₁ Ω₂ : Type*} [MeasurableSpace Ω₁] [MeasurableSpace Ω₂]
    {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (U : Graphon Ω₁ μ₁) (W : Graphon Ω₂ μ₂) :
      AreFractionallyIsomorphic U W ↔
      ∀ T : RootedTree, homDensity T.toGraph U = homDensity T.toGraph W := by classical
  refine ⟨fun h T ↦ h.homDensity_toGraph_eq T, fun h ↦ ?_⟩
  rw [areFractionallyIsomorphic_iff]; intro n F _ hF
  obtain ⟨r⟩ := hF.connected.nonempty; obtain ⟨T, e, _⟩ := hF.exists_rootedTree_iso r
  rw [homDensity_eq_of_iso e U, homDensity_eq_of_iso e W]; exact h T
private def quotientTreeDensity {k : Type*} (s : Finset k) (Q : Matrix k k ℝ) :
    RootedTree → (k → ℝ)
  | .node [] => fun _ ↦ 1
  | .node (c :: cs) => fun a ↦
      (∑ b ∈ s, Q a b * quotientTreeDensity s Q c b) * quotientTreeDensity s Q (.node cs) a
private lemma integral_cellFin_eq_inv_mul_sum {m : ℕ} [NeZero m] (g : Fin m → ℝ) :
    ∫ x : I, g (TauCeti.unitInterval.cellFin m x) = (m : ℝ)⁻¹ * ∑ j : Fin m, g j := by
  have hmp : MeasurePreserving (TauCeti.unitInterval.cellFin m)
      volume (ProbabilityTheory.uniformOn Set.univ) :=
    TauCeti.unitInterval.measurePreserving_cellFin
  have hint : Integrable g (ProbabilityTheory.uniformOn Set.univ) := Integrable.of_finite
  have h_int : ∫ x : I, g (TauCeti.unitInterval.cellFin m x) =
      ∫ j : Fin m, g j ∂(ProbabilityTheory.uniformOn Set.univ) := by
    have hmap := hmp.map_eq
    have hae : AEStronglyMeasurable g (Measure.map (TauCeti.unitInterval.cellFin m) volume) := by
      rw [hmap]; exact hint.aestronglyMeasurable
    rw [← hmap, integral_map hmp.measurable.aemeasurable hae]
  rw [h_int, integral_fintype Integrable.of_finite]
  simp_rw [show ∀ j : Fin m, (ProbabilityTheory.uniformOn (Set.univ : Set (Fin m))).real {j} =
    (m : ℝ)⁻¹ from fun _ ↦ by
    simp [measureReal_def, ProbabilityTheory.uniformOn_univ, ENNReal.toReal_inv], smul_eq_mul]
  rw [← Finset.mul_sum]
private theorem treeDensity_finiteGraphGraphon_eq_quotientTreeDensity
    {m : ℕ} {k : Type*} [DecidableEq k] [NeZero m]
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {π : Fin m → k} {M : Matrix k k ℝ} (s : Finset k) (hs : ∀ j : Fin m, π j ∈ s)
    (h : Matrix.IsEquitablePartition π M (G.adjMatrix ℝ)) :
      ∀ (T : RootedTree) (x : I),
      T.treeDensity (finiteGraphGraphon G) x =
        quotientTreeDensity s (((m : ℝ)⁻¹) • M) T (π (TauCeti.unitInterval.cellFin m x)) := by
  intro T; match T with
  | .node [] => intro x; simp [quotientTreeDensity]
  | .node (c :: cs) =>
    intro x
    have ih₁ := treeDensity_finiteGraphGraphon_eq_quotientTreeDensity G s hs h c
    have ih₂ := treeDensity_finiteGraphGraphon_eq_quotientTreeDensity G s hs h (.node cs)
    rw [RootedTree.treeDensity_cons, ih₂ x, quotientTreeDensity]; congr 1
    let g : Fin m → ℝ := fun j ↦ (if G.Adj (TauCeti.unitInterval.cellFin m x) j then (1 : ℝ) else 0)
      * quotientTreeDensity s (((m : ℝ)⁻¹) • M) c (π j)
    have hfn : (fun y : I ↦ finiteGraphGraphon G x y * c.treeDensity (finiteGraphGraphon G) y) =
        fun y : I ↦ g (TauCeti.unitInterval.cellFin m y) := funext fun y ↦ by
      conv_lhs =>
        arg 1; rw [finiteGraphGraphon_eq_comap, Graphon.comap_apply, finiteGraphGraphonOnFin_apply]
      rw [ih₁ y]; simp [g]
    rw [hfn, integral_cellFin_eq_inv_mul_sum,
      ← Finset.sum_fiberwise_of_maps_to (t := s) (fun j _ ↦ hs j), Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hsum_j : ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ π j = b), g j =
        (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ π j = b),
          G.adjMatrix ℝ (TauCeti.unitInterval.cellFin m x) j) *
          quotientTreeDensity s (((m : ℝ)⁻¹) • M) c b := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      simp only [g, SimpleGraph.adjMatrix_apply, (Finset.mem_filter.mp hj).2]
    rw [hsum_j, h (TauCeti.unitInterval.cellFin m x) b]
    simp [Matrix.smul_apply, smul_eq_mul, mul_assoc]
private theorem homDensity_toGraph_finiteGraphGraphon_eq
    {m : ℕ} {k : Type*} [DecidableEq k] (hm : 0 < m)
    (G : SimpleGraph (Fin m)) [DecidableRel G.Adj]
    {π : Fin m → k} {M : Matrix k k ℝ} (s : Finset k) (hs : ∀ u : Fin m, π u ∈ s)
    (h : Matrix.IsEquitablePartition π M (G.adjMatrix ℝ)) (T : RootedTree) :
    homDensity T.toGraph (finiteGraphGraphon G) =
      ∑ c ∈ s, ((Finset.univ.filter fun u : Fin m ↦ π u = c).card : ℝ) / (m : ℝ) *
        quotientTreeDensity s (((m : ℝ)⁻¹) • M) T c := by
  have hnz : NeZero m := ⟨hm.ne'⟩
  rw [← RootedTree.integral_treeDensity_eq_homDensity T (finiteGraphGraphon G)]
  let g : Fin m → ℝ := fun u ↦ quotientTreeDensity s (((m : ℝ)⁻¹) • M) T (π u)
  have hfn : (fun x : I ↦ T.treeDensity (finiteGraphGraphon G) x) =
      fun x : I ↦ g (TauCeti.unitInterval.cellFin m x) :=
    funext (treeDensity_finiteGraphGraphon_eq_quotientTreeDensity G s hs h T)
  rw [hfn, integral_cellFin_eq_inv_mul_sum,
    ← Finset.sum_fiberwise_of_maps_to (t := s) (fun u _ ↦ hs u), Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hfiber : (∑ u ∈ Finset.univ.filter (fun u : Fin m ↦ π u = c), g u) =
      ((Finset.univ.filter fun u : Fin m ↦ π u = c).card : ℝ) *
        quotientTreeDensity s (((m : ℝ)⁻¹) • M) T c := by
    rw [Finset.sum_congr rfl (g := fun _ ↦ quotientTreeDensity s (((m : ℝ)⁻¹) • M) T c)
      fun u hu ↦ by simp [g, (Finset.mem_filter.mp hu).2]]
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hfiber, div_eq_inv_mul]; ring

/-- Two finite graphs admitting equitable partitions with matched cell proportions and matched
normalized quotient matrices induce fractionally isomorphic graphons. -/
theorem AreFractionallyIsomorphic.of_commonEquitablePartition
    {m n : ℕ} {k : Type*} [DecidableEq k] (hm : 0 < m) (hn : 0 < n)
    {G : SimpleGraph (Fin m)} [DecidableRel G.Adj] {H : SimpleGraph (Fin n)} [DecidableRel H.Adj]
    {π₁ : Fin m → k} {π₂ : Fin n → k} {M₁ M₂ : Matrix k k ℝ}
    (h₁ : Matrix.IsEquitablePartition π₁ M₁ (G.adjMatrix ℝ))
    (h₂ : Matrix.IsEquitablePartition π₂ M₂ (H.adjMatrix ℝ))
      (hprop : ∀ c : k,
      ((Finset.univ.filter fun u : Fin m ↦ π₁ u = c).card : ℝ) / (m : ℝ) =
        ((Finset.univ.filter fun v : Fin n ↦ π₂ v = c).card : ℝ) / (n : ℝ))
    (hM : ((m : ℝ)⁻¹) • M₁ = ((n : ℝ)⁻¹) • M₂) :
    AreFractionallyIsomorphic (finiteGraphGraphon G) (finiteGraphGraphon H) := by
  let s : Finset k := Finset.univ.image π₁ ∪ Finset.univ.image π₂
  have hs₁ : ∀ u : Fin m, π₁ u ∈ s := fun u ↦
    Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ u))
  have hs₂ : ∀ v : Fin n, π₂ v ∈ s := fun v ↦
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  rw [areFractionallyIsomorphic_iff_forall_rootedTree]; intro T
  rw [homDensity_toGraph_finiteGraphGraphon_eq hm G s hs₁ h₁ T,
    homDensity_toGraph_finiteGraphGraphon_eq hn H s hs₂ h₂ T, hM]
  exact Finset.sum_congr rfl fun c _ ↦ by rw [hprop c]

/-- Equal-order specialization of `AreFractionallyIsomorphic.of_commonEquitablePartition` for
graphs of size `n > 0` with identical equitable quotient matrix and cell counts. -/
theorem AreFractionallyIsomorphic.of_commonEquitablePartition_of_card_eq
    {n : ℕ} {k : Type*} [DecidableEq k] (hn : 0 < n)
    {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {π₁ π₂ : Fin n → k} {M : Matrix k k ℝ}
    (h₁ : Matrix.IsEquitablePartition π₁ M (G.adjMatrix ℝ))
    (h₂ : Matrix.IsEquitablePartition π₂ M (H.adjMatrix ℝ))
    (hcard : ∀ c : k, (Finset.univ.filter fun u : Fin n ↦ π₁ u = c).card =
      (Finset.univ.filter fun v : Fin n ↦ π₂ v = c).card) :
    AreFractionallyIsomorphic (finiteGraphGraphon G) (finiteGraphGraphon H) :=
  AreFractionallyIsomorphic.of_commonEquitablePartition hn hn h₁ h₂
    (fun c ↦ by rw [hcard c]) rfl
end GraphonRootedTree
end DenseGraphLimits

/-! ### 3. Unconditional $\ell_1$-Bounded Switching Regularization -/

section HammingHelpers
private lemma hamming_triangle {α : Type*} [Fintype α] (f g h : α → Bool) :
    (Finset.univ.filter fun x ↦ f x ≠ h x).card ≤
      (Finset.univ.filter fun x ↦ f x ≠ g x).card +
        (Finset.univ.filter fun x ↦ g x ≠ h x).card := by
  simp only [Finset.card_filter]; rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  by_cases hfg : f x = g x <;> by_cases hgh : g x = h x <;>
    by_cases hfh : f x = h x <;> simp [hfg, hgh, hfh]
private lemma sum_update_one {α : Type*} [Fintype α] (g g' : α → ℕ)
    (a : α) (hrest : ∀ x, x ≠ a → g' x = g x) : ∑ x, g' x + g a = ∑ x, g x + g' a := by
  classical
  rw [← Finset.add_sum_erase Finset.univ g' (Finset.mem_univ a),
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a)]
  have h := Finset.sum_congr (s₁ := Finset.univ.erase a) (s₂ := Finset.univ.erase a) rfl
    (fun x hx ↦ hrest x (Finset.mem_erase.mp hx).1); linarith
private lemma sum_update_two {α : Type*} [Fintype α] (g g' : α → ℕ)
    {a b : α} (hab : a ≠ b) (hrest : ∀ x, x ≠ a → x ≠ b → g' x = g x) :
    ∑ x, g' x + (g a + g b) = ∑ x, g x + (g' a + g' b) := by classical
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
  rw [← Finset.add_sum_erase Finset.univ g' (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) g' hb,
    ← Finset.add_sum_erase Finset.univ g (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) g hb]
  have h := Finset.sum_congr (s₁ := (Finset.univ.erase a).erase b)
    (s₂ := (Finset.univ.erase a).erase b) rfl (fun x hx ↦
      hrest x (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1 (Finset.mem_erase.mp hx).1)
  linarith
private lemma le_sum_two {α : Type*} [Fintype α] (g : α → ℕ)
    {a b : α} (hab : a ≠ b) : g a + g b ≤ ∑ x, g x := by classical
  rw [← Finset.add_sum_erase _ g (Finset.mem_univ a),
    ← Finset.add_sum_erase _ g (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩)]; omega
private lemma exists_gt_and_lt_of_sum_eq {α : Type*} [Fintype α] (f : α → ℕ) (d : ℕ)
    (hsum : ∑ x : α, f x = Fintype.card α * d) (hne : ∃ x : α, f x ≠ d) :
    (∃ u : α, d < f u) ∧ (∃ v : α, f v < d) := by
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨?_, ?_⟩
  · by_contra h; push Not at h
    have := Finset.sum_lt_sum (fun x _ ↦ h x) ⟨x₀, Finset.mem_univ x₀, lt_of_le_of_ne (h x₀) hx₀⟩
    simp [hsum] at this
  · by_contra h; push Not at h
    have := Finset.sum_lt_sum (fun x _ ↦ h x)
      ⟨x₀, Finset.mem_univ x₀, lt_of_le_of_ne (h x₀) hx₀.symm⟩
    simp [hsum] at this
end HammingHelpers

namespace SimpleGraph
section RegularHamming
private def toggleEdge {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (huv : u ≠ v) :
    SimpleGraph (Fin n) where
  Adj x y := if s(x, y) = s(u, v) then ¬ G.Adj x y else G.Adj x y
  symm := ⟨fun x y h ↦ by
    by_cases hs : s(x, y) = s(u, v)
    · have hs' : s(y, x) = s(u, v) := Sym2.eq_swap.trans hs
      simp only [hs, hs', ↓reduceIte] at h ⊢; exact fun h' ↦ h h'.symm
    · have hs' : s(y, x) ≠ s(u, v) := fun h' ↦ hs (Sym2.eq_swap.trans h')
      simp only [hs, hs', ↓reduceIte] at h ⊢; exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    by_cases hs : s(x, x) = s(u, v)
    · have hd : s(x, x).IsDiag := Sym2.mk_isDiag_iff.mpr rfl
      rw [hs, Sym2.mk_isDiag_iff] at hd; exact huv hd
    · simp only [hs, ↓reduceIte] at h; exact G.loopless.irrefl x h⟩
private lemma sum_eq_diag_add_off {α : Type*} [Fintype α] [DecidableEq α] (f : α → α → ℕ) :
    ∑ i : α, ∑ j : α, f i j = (∑ i : α, f i i) + ∑ i : α, ∑ j ∈ Finset.univ.erase i, f i j := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
private instance instDecidableRelToggleEdge {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (u v : Fin n) (huv : u ≠ v) :
    DecidableRel (toggleEdge G u v huv).Adj := fun x y ↦
  inferInstanceAs (Decidable (if s(x, y) = s(u, v) then ¬ G.Adj x y else G.Adj x y))
private lemma toggleEdge_adj {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) (huv : u ≠ v)
    (x y : Fin n) :
    (toggleEdge G u v huv).Adj x y ↔ if s(x, y) = s(u, v) then ¬ G.Adj x y else G.Adj x y := Iff.rfl
private lemma hamming_toggleEdge_le {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (u v : Fin n) (huv : u ≠ v) :
      (Finset.univ.filter fun p : Fin n × Fin n ↦
      (toggleEdge G u v huv).Adj p.1 p.2 ≠ G.Adj p.1 p.2).card ≤ 2 := by
  refine (Finset.card_le_card (t := {(u, v), (v, u)}) fun p hp ↦ ?_).trans Finset.card_le_two
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  by_cases hs : s(p.1, p.2) = s(u, v)
  · rw [Sym2.eq_iff] at hs; rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [Prod.ext_iff, h1, h2]
  · exact False.elim (hp (by simp [toggleEdge_adj, hs]))
private lemma sym2_ne_of_ne_right {α : Type*} {u v w : α} (huv : u ≠ v) (hwv : w ≠ v) :
    s(u, w) ≠ s(u, v) := fun h ↦ by
  rw [Sym2.eq_iff] at h; rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
  · exact hwv h2
  · exact huv h1
private lemma neighborFinset_toggleEdge_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v z : Fin n} (huv : u ≠ v) (hzu : z ≠ u) (hzv : z ≠ v) :
    (toggleEdge G u v huv).neighborFinset z = G.neighborFinset z := by
  ext w; have hs : s(z, w) ≠ s(u, v) := fun h ↦ by
    have hz : z ∈ s(u, v) := h ▸ by simp
    simp [hzu, hzv] at hz
  simp [SimpleGraph.mem_neighborFinset, toggleEdge_adj, hs]
private lemma neighborFinset_toggleEdge_symm {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {u v : Fin n} (huv : u ≠ v) :
    (toggleEdge G u v huv).neighborFinset v = (toggleEdge G v u huv.symm).neighborFinset v := by
  ext w; simp [SimpleGraph.mem_neighborFinset, toggleEdge_adj, Sym2.eq_swap]
private lemma neighborFinset_toggleEdge_add_fst {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {u v : Fin n} (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    (toggleEdge G u v huv).neighborFinset u = insert v (G.neighborFinset u) := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_insert, toggleEdge_adj]
  by_cases hwv : w = v
  · subst hwv; simp [hn]
  · simp [sym2_ne_of_ne_right huv hwv, hwv]
private lemma neighborFinset_toggleEdge_del_fst {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] {u v : Fin n} (huv : u ≠ v) (ha : G.Adj u v) :
    (toggleEdge G u v huv).neighborFinset u = (G.neighborFinset u).erase v := by
  ext w; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, toggleEdge_adj]
  by_cases hwv : w = v
  · subst hwv; simp [ha]
  · simp [sym2_ne_of_ne_right huv hwv, hwv]
private lemma degree_toggleEdge_add {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (hn : ¬ G.Adj u v) :
    (toggleEdge G u v huv).degree u = G.degree u + 1 ∧
      (toggleEdge G u v huv).degree v = G.degree v + 1 ∧
      ∀ z : Fin n, z ≠ u → z ≠ v → (toggleEdge G u v huv).degree z = G.degree z := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine ⟨?_, ?_, fun z h1 h2 ↦ by rw [neighborFinset_toggleEdge_eq G huv h1 h2]⟩
  · rw [neighborFinset_toggleEdge_add_fst G huv hn, Finset.card_insert_of_notMem (by simp [hn])]
  · rw [neighborFinset_toggleEdge_symm G huv,
      neighborFinset_toggleEdge_add_fst G huv.symm (fun h ↦ hn h.symm),
      Finset.card_insert_of_notMem (by simp [G.adj_comm, hn])]
private lemma degree_toggleEdge_del {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    {u v : Fin n} (huv : u ≠ v) (ha : G.Adj u v) :
    (toggleEdge G u v huv).degree u = G.degree u - 1 ∧
      (toggleEdge G u v huv).degree v = G.degree v - 1 ∧
      ∀ z : Fin n, z ≠ u → z ≠ v → (toggleEdge G u v huv).degree z = G.degree z := by
  simp only [← SimpleGraph.card_neighborFinset_eq_degree]
  refine ⟨?_, ?_, fun z h1 h2 ↦ by rw [neighborFinset_toggleEdge_eq G huv h1 h2]⟩
  · rw [neighborFinset_toggleEdge_del_fst G huv ha, Finset.card_erase_of_mem (by simp [ha])]
  · rw [neighborFinset_toggleEdge_symm G huv,
      neighborFinset_toggleEdge_del_fst G huv.symm ha.symm,
      Finset.card_erase_of_mem (by simp [ha.symm])]
private lemma hamming_graph_triangle {n : ℕ} (G H K : SimpleGraph (Fin n))
    [DecidableRel G.Adj] [DecidableRel H.Adj] [DecidableRel K.Adj] :
    (Finset.univ.filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2 ≠ K.Adj p.1 p.2).card ≤
      (Finset.univ.filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2 ≠ H.Adj p.1 p.2).card +
        (Finset.univ.filter fun p : Fin n × Fin n ↦ H.Adj p.1 p.2 ≠ K.Adj p.1 p.2).card := by
  simpa [decide_eq_decide] using hamming_triangle (fun p : Fin n × Fin n ↦ decide (G.Adj p.1 p.2))
    (fun p ↦ decide (H.Adj p.1 p.2)) (fun p ↦ decide (K.Adj p.1 p.2))
private lemma degree_l1_update_two {n d : ℕ} (G₀ G₁ : SimpleGraph (Fin n))
    [DecidableRel G₀.Adj] [DecidableRel G₁.Adj] {u v : Fin n} (huv : u ≠ v)
    (hdz : ∀ z : Fin n, z ≠ u → z ≠ v → G₁.degree z = G₀.degree z) :
    (∑ z : Fin n, G₁.degree z + (G₀.degree u + G₀.degree v) =
      ∑ z : Fin n, G₀.degree z + (G₁.degree u + G₁.degree v)) ∧
    (∑ z : Fin n, Int.natAbs ((G₁.degree z : ℤ) - d) +
        (Int.natAbs ((G₀.degree u : ℤ) - d) + Int.natAbs ((G₀.degree v : ℤ) - d)) =
      ∑ z : Fin n, Int.natAbs ((G₀.degree z : ℤ) - d) +
        (Int.natAbs ((G₁.degree u : ℤ) - d) + Int.natAbs ((G₁.degree v : ℤ) - d))) :=
  ⟨sum_update_two (fun z ↦ G₀.degree z) (fun z ↦ G₁.degree z) huv hdz,
    sum_update_two (fun z ↦ Int.natAbs ((G₀.degree z : ℤ) - d))
      (fun z ↦ Int.natAbs ((G₁.degree z : ℤ) - d)) huv (fun z h1 h2 ↦ by rw [hdz z h1 h2])⟩
private lemma sum_deg_adjust_step {n d : ℕ} (hd : d < n) (heven : Even (n * d))
    (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj] (hne : ∑ v : Fin n, G₀.degree v ≠ n * d) :
    ∃ (G₁ : SimpleGraph (Fin n)) (_ : DecidableRel G₁.Adj),
      Int.natAbs (((∑ v : Fin n, G₁.degree v : ℕ) : ℤ) - ((n * d : ℕ) : ℤ)) + 2 =
        Int.natAbs (((∑ v : Fin n, G₀.degree v : ℕ) : ℤ) - ((n * d : ℕ) : ℤ)) ∧
      (∑ v : Fin n, Int.natAbs ((G₁.degree v : ℤ) - (d : ℤ)) ≤
        ∑ v : Fin n, Int.natAbs ((G₀.degree v : ℤ) - (d : ℤ))) ∧
      (Finset.univ.filter fun p : Fin n × Fin n ↦ G₁.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card ≤ 2 := by
  obtain ⟨a, ha⟩ := show Even (∑ v : Fin n, G₀.degree v) by
    rw [G₀.sum_degrees_eq_twice_card_edges]; exact even_two_mul _
  obtain ⟨b, hb⟩ := heven; rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨u, hu⟩ : ∃ u : Fin n, G₀.degree u < d := by
      by_contra hnone; push Not at hnone
      have : n * d ≤ ∑ v : Fin n, G₀.degree v :=
        (by simp : n * d = ∑ _v : Fin n, d).trans_le (Finset.sum_le_sum fun v _ ↦ hnone v); omega
    have hlt_erase : (G₀.neighborFinset u).card < (Finset.univ.erase u).card := by
      rw [G₀.card_neighborFinset_eq_degree, Finset.card_erase_of_mem (Finset.mem_univ u),
        Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨v, hv⟩ : ((Finset.univ.erase u) \ G₀.neighborFinset u).Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]; intro h
      exact hlt_erase.not_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h))
    rw [Finset.mem_sdiff, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hv
    have huv : u ≠ v := hv.1.1.symm; let G₁ := toggleEdge G₀ u v huv
    obtain ⟨hdu, hdv, hdz⟩ := degree_toggleEdge_add G₀ huv hv.2
    obtain ⟨hsum₁, hL₁⟩ := degree_l1_update_two (d := d) G₀ G₁ huv hdz
    rw [hdu, hdv] at hsum₁ hL₁
    exact ⟨G₁, inferInstance, by omega, by omega, hamming_toggleEdge_le G₀ u v huv⟩
  · obtain ⟨u, hu⟩ : ∃ u : Fin n, d < G₀.degree u := by
      by_contra hnone; push Not at hnone
      have : ∑ v : Fin n, G₀.degree v ≤ n * d :=
        (Finset.sum_le_sum fun v _ ↦ hnone v).trans_eq (by simp); omega
    obtain ⟨v, hv⟩ := (by rw [← Finset.card_pos, G₀.card_neighborFinset_eq_degree]; omega :
      (G₀.neighborFinset u).Nonempty)
    rw [SimpleGraph.mem_neighborFinset] at hv
    have huv : u ≠ v := G₀.ne_of_adj hv; let G₁ := toggleEdge G₀ u v huv
    obtain ⟨hdu, hdv, hdz⟩ := degree_toggleEdge_del G₀ huv hv
    have hdv_pos : 0 < G₀.degree v := by
      rw [← G₀.card_neighborFinset_eq_degree, Finset.card_pos]; exact ⟨u, by simp [hv.symm]⟩
    obtain ⟨hsum₁, hL₁⟩ := degree_l1_update_two (d := d) G₀ G₁ huv hdz
    rw [hdu, hdv] at hsum₁ hL₁
    exact ⟨G₁, inferInstance, by omega, by omega, hamming_toggleEdge_le G₀ u v huv⟩
private lemma sum_deg_adjust_aux (k : ℕ) :
    ∀ {n d : ℕ}, d < n → Even (n * d) →
      ∀ (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj],
        Int.natAbs (((∑ v : Fin n, G₀.degree v : ℕ) : ℤ) - ((n * d : ℕ) : ℤ)) = k →
        ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
          (∑ v : Fin n, G.degree v = n * d) ∧
          (∑ v : Fin n, Int.natAbs ((G.degree v : ℤ) - (d : ℤ)) ≤
            ∑ v : Fin n, Int.natAbs ((G₀.degree v : ℤ) - (d : ℤ))) ∧
          (Finset.univ.filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card ≤ k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro n d hd heven G₀ _ hk
    by_cases hk0 : k = 0
    · exact ⟨G₀, inferInstance, by omega, le_rfl, by simp⟩
    · obtain ⟨G₁, _, hk₁, hL₁, hH₁⟩ := sum_deg_adjust_step hd heven G₀ (by omega)
      obtain ⟨G, _, hG_sum, hG_L, hG_H⟩ := ih (k - 2) (by omega) hd heven G₁ (by omega)
      exact ⟨G, inferInstance, hG_sum, hG_L.trans hL₁,
        le_trans (hamming_graph_triangle G G₁ G₀) (by omega)⟩
private lemma natAbs_sum_sub_le (n : ℕ) (f : Fin n → ℕ) (d : ℕ) :
    Int.natAbs (((∑ v : Fin n, f v : ℕ) : ℤ) - ((n * d : ℕ) : ℤ)) ≤
      ∑ v : Fin n, Int.natAbs ((f v : ℤ) - (d : ℤ)) := by
  have h1 : ((∑ v : Fin n, f v : ℕ) : ℤ) - ((n * d : ℕ) : ℤ) =
      ∑ v : Fin n, ((f v : ℤ) - (d : ℤ)) := by simp [Finset.sum_sub_distrib]
  rw [h1]; exact_mod_cast (by simpa [Int.natAbs_natCast] using
    (Finset.abs_sum_le_sum_abs (fun v : Fin n ↦ ((f v : ℤ) - (d : ℤ))) Finset.univ) :
    (Int.natAbs (∑ v : Fin n, ((f v : ℤ) - (d : ℤ))) : ℤ) ≤
      ∑ v : Fin n, (Int.natAbs ((f v : ℤ) - (d : ℤ)) : ℤ))
private lemma singleSwitch_phase_aux (L : ℕ) :
    ∀ {n d : ℕ} (G₀ : SimpleGraph (Fin n)) [DecidableRel G₀.Adj],
      ∑ v : Fin n, G₀.degree v = n * d →
      ∑ v : Fin n, Int.natAbs ((G₀.degree v : ℤ) - (d : ℤ)) = L →
      ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
        (∀ v : Fin n, G.degree v = d) ∧
          (Finset.univ.filter fun p : Fin n × Fin n ↦
          G.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card ≤ 2 * L := by
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro n d G₀ _ hsum hL; by_cases hL0 : L = 0
    · refine ⟨G₀, inferInstance, fun v ↦ ?_, by simp⟩
      have := Finset.single_le_sum (f := fun v : Fin n ↦ Int.natAbs ((G₀.degree v : ℤ) - d))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v); omega
    · have hex_ne : ∃ v : Fin n, G₀.degree v ≠ d := by
        by_contra hnone; push Not at hnone
        exact hL0 (hL ▸ Finset.sum_eq_zero fun v _ ↦ by simp [hnone v])
      obtain ⟨⟨u_pos, hu_pos⟩, ⟨u_neg, hu_neg⟩⟩ := exists_gt_and_lt_of_sum_eq
        (fun v ↦ G₀.degree v) d (by simpa using hsum) hex_ne
      have hne_u : u_pos ≠ u_neg := fun h ↦ by subst h; omega
      have hcard_lt : ((G₀.neighborFinset u_neg).erase u_pos).card <
          ((G₀.neighborFinset u_pos).erase u_neg).card := by
        by_cases hadj : G₀.Adj u_pos u_neg
        · rw [Finset.card_erase_of_mem (by simp [hadj.symm]),
            Finset.card_erase_of_mem (by simp [hadj]),
            G₀.card_neighborFinset_eq_degree, G₀.card_neighborFinset_eq_degree]; omega
        · rw [Finset.erase_eq_self.mpr (by simp [G₀.adj_comm, hadj]),
            Finset.erase_eq_self.mpr (by simp [hadj]),
            G₀.card_neighborFinset_eq_degree, G₀.card_neighborFinset_eq_degree]; omega
      obtain ⟨w, hw⟩ : (((G₀.neighborFinset u_pos).erase u_neg) \
          ((G₀.neighborFinset u_neg).erase u_pos)).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]; intro h
        exact hcard_lt.not_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h))
      rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_erase,
        SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hw
      have hwu_neg : w ≠ u_neg := hw.1.1; have hadj_w : G₀.Adj u_pos w := hw.1.2
      have hwu_pos : w ≠ u_pos := (G₀.ne_of_adj hadj_w).symm
      have hnadj_w : ¬ G₀.Adj u_neg w := fun hadj ↦ hw.2 ⟨hwu_pos, hadj⟩
      let G₁ := toggleEdge G₀ u_pos w hwu_pos.symm; let G₂ := toggleEdge G₁ u_neg w hwu_neg.symm
      have hnadj₁ : ¬ G₁.Adj u_neg w := by
        have hs : s(u_neg, w) ≠ s(u_pos, w) := fun h ↦ by
          rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hne_u h1.symm
          · exact hwu_neg h1.symm
        simp [G₁, toggleEdge_adj, hs, hnadj_w]
      obtain ⟨h1_pos, h1_w, h1_z⟩ := degree_toggleEdge_del G₀ hwu_pos.symm hadj_w
      obtain ⟨h2_neg, h2_w, h2_z⟩ := degree_toggleEdge_add G₁ hwu_neg.symm hnadj₁
      have hw_pos : 0 < G₀.degree w := by
        rw [← G₀.card_neighborFinset_eq_degree, Finset.card_pos]
        exact ⟨u_pos, by simp [hadj_w.symm]⟩
      have hdeg_pos : G₂.degree u_pos = G₀.degree u_pos - 1 := by
        rw [h2_z u_pos hne_u hwu_pos.symm, h1_pos]
      have hdeg_neg : G₂.degree u_neg = G₀.degree u_neg + 1 := by
        rw [h2_neg, h1_z u_neg hne_u.symm hwu_neg.symm]
      have hdeg_other : ∀ z : Fin n, z ≠ u_pos → z ≠ u_neg → G₂.degree z = G₀.degree z := by
        intro z hz1 hz2; by_cases hzw : z = w
        · subst hzw; rw [h2_w, h1_w]; omega
        · rw [h2_z z hz2 hzw, h1_z z hz1 hzw]
      obtain ⟨hsum₂, hL₂⟩ := degree_l1_update_two (d := d) G₀ G₂ hne_u hdeg_other
      have hle_L := le_sum_two (fun z ↦ Int.natAbs ((G₀.degree z : ℤ) - (d : ℤ))) hne_u
      have hcast_pos : ((G₀.degree u_pos - 1 : ℕ) : ℤ) = (G₀.degree u_pos : ℤ) - 1 := by omega
      rw [hdeg_pos, hdeg_neg] at hsum₂ hL₂; rw [hL] at hL₂ hle_L
      obtain ⟨G, _, hG_deg, hG_H⟩ := ih (L - 2) (by omega) (d := d) G₂ (by omega) (by omega)
      have h21 := hamming_toggleEdge_le G₁ u_neg w hwu_neg.symm
      have h10 := hamming_toggleEdge_le G₀ u_pos w hwu_pos.symm
      change (Finset.univ.filter fun p : Fin n × Fin n ↦ G₂.Adj p.1 p.2 ≠ G₁.Adj p.1 p.2).card ≤ 2
        at h21
      change (Finset.univ.filter fun p : Fin n × Fin n ↦ G₁.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card ≤ 2
        at h10
      have h20 :
          (Finset.univ.filter fun p : Fin n × Fin n ↦ G₂.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card ≤ 4 :=
        le_trans (hamming_graph_triangle G₂ G₁ G₀) (by omega)
      exact ⟨G, inferInstance, hG_deg, le_trans (hamming_graph_triangle G G₂ G₀) (by omega)⟩

/-- **Unconditional switching regularization**: given any graph `G₀` on `Fin n` and target degree
`d < n` with `Even (n * d)`, there exists a `d`-regular graph `G` on `Fin n` whose ordered-pair
Hamming distance from `G₀` is at most `5 * ∑ v, |(G₀.degree v : ℤ) - d|`. -/
theorem exists_regular_of_degree_hamming_le {n : ℕ} (G₀ : SimpleGraph (Fin n))
    [DecidableRel G₀.Adj] {d : ℕ} (hd : d < n) (heven : Even (n * d)) :
    ∃ (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      (∀ v : Fin n, G.degree v = d) ∧
      (Finset.univ.filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card ≤
        5 * ∑ v : Fin n, Int.natAbs ((G₀.degree v : ℤ) - (d : ℤ)) := by
  obtain ⟨G₁, _, hG₁_sum, hG₁_L, hG₁_H⟩ := sum_deg_adjust_aux _ hd heven G₀ rfl
  obtain ⟨G, _, hG_deg, hG_H⟩ := singleSwitch_phase_aux _ G₁ hG₁_sum rfl
  have := natAbs_sum_sub_le n (fun v ↦ G₀.degree v) d
  exact ⟨G, inferInstance, hG_deg, le_trans (hamming_graph_triangle G G₁ G₀) (by omega)⟩
end RegularHamming
end SimpleGraph

namespace Matrix
section BipartiteRegular
private def rowDeg {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i : Fin m) : ℕ :=
  (Finset.univ.filter fun j : Fin n ↦ A i j).card
private def colDeg {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (j : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin m ↦ A i j).card
private lemma colDeg_eq_rowDeg_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (j : Fin n) :
    colDeg A j = rowDeg Aᵀ j := rfl
private lemma sum_rowDeg_eq_sum_colDeg {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) :
    ∑ i : Fin m, rowDeg A i = ∑ j : Fin n, colDeg A j := by
  simp only [rowDeg, colDeg, Finset.card_filter]; exact Finset.sum_comm
private def flipEntry {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool) (i₀ : Fin m) (j₀ : Fin n)
    (b : Bool) : Matrix (Fin m) (Fin n) Bool :=
  Matrix.of fun i j ↦ if i = i₀ ∧ j = j₀ then b else A i j
private lemma flipEntry_transpose {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (i₀ : Fin m) (j₀ : Fin n) (b : Bool) :
    (flipEntry A i₀ j₀ b)ᵀ = flipEntry Aᵀ j₀ i₀ b := by ext j i; simp [flipEntry, and_comm]
private lemma hamming_flipEntry_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (i₀ : Fin m) (j₀ : Fin n) (b : Bool) :
      (Finset.univ.filter fun p : Fin m × Fin n ↦
      flipEntry A i₀ j₀ b p.1 p.2 ≠ A p.1 p.2).card ≤ 1 := by
  refine (Finset.card_le_card (t := {(i₀, j₀)}) fun p hp ↦ ?_).trans (Finset.card_singleton _).le
  rw [Finset.mem_filter] at hp; by_cases h : p.1 = i₀ ∧ p.2 = j₀
  · simp [Prod.ext_iff, h]
  · exact False.elim (hp.2 (by simp [flipEntry, h]))
private lemma rowDeg_flipEntry_of_ne {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    {i₀ i : Fin m} (j₀ : Fin n) (b : Bool) (hi : i ≠ i₀) :
    rowDeg (flipEntry A i₀ j₀ b) i = rowDeg A i := by simp [rowDeg, flipEntry, hi]
private lemma rowDeg_flipEntry_true {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (i₀ : Fin m) (j₀ : Fin n) (hf : A i₀ j₀ = false) :
    rowDeg (flipEntry A i₀ j₀ true) i₀ = rowDeg A i₀ + 1 := by
  rw [rowDeg, show Finset.univ.filter (fun j : Fin n ↦ (flipEntry A i₀ j₀ true) i₀ j = true) =
      insert j₀ (Finset.univ.filter fun j : Fin n ↦ A i₀ j = true) by
    ext j; by_cases hj : j = j₀ <;> simp [flipEntry, hj, hf],
    Finset.card_insert_of_notMem (by simp [hf]), rowDeg]
private lemma rowDeg_flipEntry_false {m n : ℕ} (A : Matrix (Fin m) (Fin n) Bool)
    (i₀ : Fin m) (j₀ : Fin n) (ht : A i₀ j₀ = true) :
    rowDeg (flipEntry A i₀ j₀ false) i₀ = rowDeg A i₀ - 1 := by
  rw [rowDeg, show Finset.univ.filter (fun j : Fin n ↦ (flipEntry A i₀ j₀ false) i₀ j = true) =
      (Finset.univ.filter fun j : Fin n ↦ A i₀ j = true).erase j₀ by
    ext j; by_cases hj : j = j₀ <;> simp [flipEntry, hj, ht],
    Finset.card_erase_of_mem (by simp [ht]), rowDeg]
private lemma hamming_matrix_triangle {m n : ℕ} (A B C : Matrix (Fin m) (Fin n) Bool) :
    (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ C p.1 p.2).card ≤
      (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ B p.1 p.2).card +
        (Finset.univ.filter fun p : Fin m × Fin n ↦ B p.1 p.2 ≠ C p.1 p.2).card :=
  hamming_triangle (fun p : Fin m × Fin n ↦ A p.1 p.2) (fun p ↦ B p.1 p.2) (fun p ↦ C p.1 p.2)
private lemma bipartite_rows_step {m n dR dC : ℕ} (hdR : dR ≤ n)
    (A₀ : Matrix (Fin m) (Fin n) Bool) (hex : ∃ i₀ : Fin m, rowDeg A₀ i₀ ≠ dR) :
    ∃ A₁ : Matrix (Fin m) (Fin n) Bool,
      (∑ i : Fin m, Int.natAbs ((rowDeg A₁ i : ℤ) - (dR : ℤ))) + 1 =
        ∑ i : Fin m, Int.natAbs ((rowDeg A₀ i : ℤ) - (dR : ℤ)) ∧
      (∑ j : Fin n, Int.natAbs ((colDeg A₁ j : ℤ) - (dC : ℤ)) ≤
        ∑ j : Fin n, Int.natAbs ((colDeg A₀ j : ℤ) - (dC : ℤ)) + 1) ∧
      (Finset.univ.filter fun p : Fin m × Fin n ↦ A₁ p.1 p.2 ≠ A₀ p.1 p.2).card ≤ 1 := by
  obtain ⟨i₀, hi₀⟩ := hex
  rcases lt_or_gt_of_ne hi₀ with hlt | hgt
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, A₀ i₀ j₀ = false := by
      by_contra hnone; push Not at hnone
      have : rowDeg A₀ i₀ = n := by
        rw [rowDeg, Finset.filter_true_of_mem]; · simp
        · intro j _; exact Bool.eq_true_of_not_eq_false (fun hj ↦ hnone j hj)
      omega
    let A₁ := flipEntry A₀ i₀ j₀ true
    have hr₁ := sum_update_one (fun i ↦ Int.natAbs ((rowDeg A₀ i : ℤ) - dR))
      (fun i ↦ Int.natAbs ((rowDeg A₁ i : ℤ) - dR)) i₀
      (fun i hi ↦ by rw [rowDeg_flipEntry_of_ne A₀ j₀ true hi])
    have hc₁ := sum_update_one (fun j ↦ Int.natAbs ((colDeg A₀ j : ℤ) - dC))
      (fun j ↦ Int.natAbs ((colDeg A₁ j : ℤ) - dC)) j₀ (fun j hj ↦ by
        simp only [A₁, colDeg_eq_rowDeg_transpose, flipEntry_transpose]
        rw [rowDeg_flipEntry_of_ne _ i₀ true hj])
    have hj₀_col : colDeg A₁ j₀ = colDeg A₀ j₀ + 1 := by
      simp only [A₁, colDeg_eq_rowDeg_transpose, flipEntry_transpose]
      exact rowDeg_flipEntry_true A₀ᵀ j₀ i₀ hj₀
    rw [rowDeg_flipEntry_true A₀ i₀ j₀ hj₀] at hr₁; rw [hj₀_col] at hc₁
    exact ⟨A₁, by omega, by omega, hamming_flipEntry_le A₀ i₀ j₀ true⟩
  · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin n, A₀ i₀ j₀ = true := by
      by_contra hnone; push Not at hnone
      have : rowDeg A₀ i₀ = 0 := by
        rw [rowDeg, Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro j _ hj; exact hnone j hj
      omega
    let A₁ := flipEntry A₀ i₀ j₀ false
    have hpos_r : 0 < rowDeg A₀ i₀ := by omega
    have hpos_c : 0 < colDeg A₀ j₀ := by
      rw [colDeg, Finset.card_pos]; exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj₀⟩⟩
    have hr₁ := sum_update_one (fun i ↦ Int.natAbs ((rowDeg A₀ i : ℤ) - dR))
      (fun i ↦ Int.natAbs ((rowDeg A₁ i : ℤ) - dR)) i₀
      (fun i hi ↦ by rw [rowDeg_flipEntry_of_ne A₀ j₀ false hi])
    have hc₁ := sum_update_one (fun j ↦ Int.natAbs ((colDeg A₀ j : ℤ) - dC))
      (fun j ↦ Int.natAbs ((colDeg A₁ j : ℤ) - dC)) j₀ (fun j hj ↦ by
        simp only [A₁, colDeg_eq_rowDeg_transpose, flipEntry_transpose]
        rw [rowDeg_flipEntry_of_ne _ i₀ false hj])
    have hj₀_col : colDeg A₁ j₀ = colDeg A₀ j₀ - 1 := by
      simp only [A₁, colDeg_eq_rowDeg_transpose, flipEntry_transpose]
      exact rowDeg_flipEntry_false A₀ᵀ j₀ i₀ hj₀
    rw [rowDeg_flipEntry_false A₀ i₀ j₀ hj₀] at hr₁; rw [hj₀_col] at hc₁
    exact ⟨A₁, by omega, by omega, hamming_flipEntry_le A₀ i₀ j₀ false⟩
private lemma bipartite_rows_phase (R : ℕ) :
    ∀ {m n dR dC : ℕ}, dR ≤ n → ∀ A₀ : Matrix (Fin m) (Fin n) Bool,
      ∑ i : Fin m, Int.natAbs ((rowDeg A₀ i : ℤ) - (dR : ℤ)) = R →
      ∃ A : Matrix (Fin m) (Fin n) Bool, (∀ i : Fin m, rowDeg A i = dR) ∧
        (∑ j : Fin n, Int.natAbs ((colDeg A j : ℤ) - (dC : ℤ)) ≤
          ∑ j : Fin n, Int.natAbs ((colDeg A₀ j : ℤ) - (dC : ℤ)) + R) ∧
        (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ A₀ p.1 p.2).card ≤ R := by
  induction R with
  | zero =>
    intro m n dR dC _ A₀ hR; refine ⟨A₀, fun i ↦ ?_, by simp, by simp⟩
    have := Finset.single_le_sum (f := fun i : Fin m ↦ Int.natAbs ((rowDeg A₀ i : ℤ) - dR))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega
  | succ R ih =>
    intro m n dR dC hdR A₀ hR
    have hex : ∃ i₀ : Fin m, rowDeg A₀ i₀ ≠ dR := by
      by_contra hnone; push Not at hnone
      exact absurd (hR ▸ Finset.sum_eq_zero fun i _ ↦ by simp [hnone i]) (by omega)
    obtain ⟨A₁, hR₁, hC₁, hH₁⟩ := bipartite_rows_step (dC := dC) hdR A₀ hex
    obtain ⟨A, hA_row, hA_C, hA_H⟩ := ih (dR := dR) (dC := dC) hdR A₁ (by omega)
    exact ⟨A, hA_row, hA_C.trans (by omega), le_trans (hamming_matrix_triangle A A₁ A₀) (by omega)⟩
private lemma bipartite_cols_phase (C : ℕ) :
    ∀ {m n dR dC : ℕ}, m * dR = n * dC → ∀ A₀ : Matrix (Fin m) (Fin n) Bool,
      (∀ i : Fin m, rowDeg A₀ i = dR) →
      ∑ j : Fin n, Int.natAbs ((colDeg A₀ j : ℤ) - (dC : ℤ)) = C →
      ∃ A : Matrix (Fin m) (Fin n) Bool,
        (∀ i : Fin m, rowDeg A i = dR) ∧ (∀ j : Fin n, colDeg A j = dC) ∧
        (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ A₀ p.1 p.2).card ≤ C := by
  induction C using Nat.strong_induction_on with
  | ind C ih =>
    intro m n dR dC hbal A₀ hrow hC; by_cases hC0 : C = 0
    · refine ⟨A₀, hrow, fun j ↦ ?_, by simp⟩
      have := Finset.single_le_sum (f := fun j : Fin n ↦ Int.natAbs ((colDeg A₀ j : ℤ) - dC))
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j); omega
    · have hsum_col : ∑ j : Fin n, colDeg A₀ j = Fintype.card (Fin n) * dC := by
        rw [← sum_rowDeg_eq_sum_colDeg, Fintype.card_fin]
        calc ∑ i : Fin m, rowDeg A₀ i = ∑ _i : Fin m, dR := Finset.sum_congr rfl fun i _ ↦ hrow i
          _ = m * dR := by simp
          _ = n * dC := hbal
      have hex_ne : ∃ j : Fin n, colDeg A₀ j ≠ dC := by
        by_contra hnone; push Not at hnone
        exact hC0 (hC ▸ Finset.sum_eq_zero fun j _ ↦ by simp [hnone j])
      obtain ⟨⟨j_pos, hj_pos⟩, ⟨j_neg, hj_neg⟩⟩ := exists_gt_and_lt_of_sum_eq
        (fun j ↦ colDeg A₀ j) dC hsum_col hex_ne
      have hj_ne : j_pos ≠ j_neg := fun h ↦ by subst h; omega
      have hcard_lt : (Finset.univ.filter fun i : Fin m ↦ A₀ i j_neg = true).card <
          (Finset.univ.filter fun i : Fin m ↦ A₀ i j_pos = true).card := by
        change colDeg A₀ j_neg < colDeg A₀ j_pos; omega
      obtain ⟨i₀, hi₀⟩ : ((Finset.univ.filter fun i : Fin m ↦ A₀ i j_pos = true) \
          (Finset.univ.filter fun i : Fin m ↦ A₀ i j_neg = true)).Nonempty := by
        rw [← Finset.ne_empty_iff_nonempty]; intro h
        exact hcard_lt.not_ge (Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp h))
      rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter] at hi₀
      have h_t : A₀ i₀ j_pos = true := hi₀.1.2
      have h_f : A₀ i₀ j_neg = false := Bool.eq_false_iff.mpr fun h ↦ hi₀.2 ⟨Finset.mem_univ _, h⟩
      let A₁ := flipEntry A₀ i₀ j_pos false; let A₂ := flipEntry A₁ i₀ j_neg true
      have hf₁ : A₁ i₀ j_neg = false := by simp [A₁, flipEntry, hj_ne.symm, h_f]
      have hrow₂ : ∀ i : Fin m, rowDeg A₂ i = dR := fun i ↦ by
        by_cases hi : i = i₀
        · subst hi
          have : 0 < rowDeg A₀ i := by rw [rowDeg, Finset.card_pos]; exact ⟨j_pos, by simp [h_t]⟩
          rw [rowDeg_flipEntry_true A₁ i j_neg hf₁, rowDeg_flipEntry_false A₀ i j_pos h_t]
          have := hrow i; omega
        · rw [rowDeg_flipEntry_of_ne A₁ j_neg true hi, rowDeg_flipEntry_of_ne A₀ j_pos false hi,
            hrow i]
      have hC₂ := sum_update_two (fun j ↦ Int.natAbs ((colDeg A₀ j : ℤ) - (dC : ℤ)))
        (fun j ↦ Int.natAbs ((colDeg A₂ j : ℤ) - (dC : ℤ))) hj_ne (fun j h1 h2 ↦ by
          simp only [A₂, A₁, colDeg_eq_rowDeg_transpose, flipEntry_transpose]
          rw [rowDeg_flipEntry_of_ne _ i₀ true h2, rowDeg_flipEntry_of_ne _ i₀ false h1])
      have hle_C := le_sum_two (fun j ↦ Int.natAbs ((colDeg A₀ j : ℤ) - (dC : ℤ))) hj_ne
      simp only [A₂, A₁, colDeg_eq_rowDeg_transpose, flipEntry_transpose] at hC₂ hle_C
      have hf₁_tr : (A₀ᵀ.flipEntry j_pos i₀ false) j_neg i₀ = false := by
        simpa [A₁, flipEntry] using hf₁
      rw [rowDeg_flipEntry_of_ne _ (i₀ := j_neg) i₀ true hj_ne,
        rowDeg_flipEntry_false A₀ᵀ j_pos i₀ h_t,
        rowDeg_flipEntry_true (A₀ᵀ.flipEntry j_pos i₀ false) j_neg i₀ hf₁_tr,
        rowDeg_flipEntry_of_ne _ (i₀ := j_pos) i₀ false hj_ne.symm] at hC₂
      simp only [← colDeg_eq_rowDeg_transpose, ← flipEntry_transpose] at hC₂ hle_C
      rw [hC] at hC₂ hle_C
      change ∑ j, Int.natAbs ((colDeg A₂ j : ℤ) - (dC : ℤ)) + _ = _ at hC₂
      have hpos_jpos : 0 < colDeg A₀ j_pos := by omega
      obtain ⟨A, hA_row, hA_col, hA_H⟩ := ih (C - 2) (by omega) hbal A₂ hrow₂ (by omega)
      have ha := hamming_flipEntry_le A₁ i₀ j_neg true
      have hb := hamming_flipEntry_le A₀ i₀ j_pos false
      change (Finset.univ.filter fun p : Fin m × Fin n ↦ A₂ p.1 p.2 ≠ A₁ p.1 p.2).card ≤ 1 at ha
      change (Finset.univ.filter fun p : Fin m × Fin n ↦ A₁ p.1 p.2 ≠ A₀ p.1 p.2).card ≤ 1 at hb
      have h20 :
          (Finset.univ.filter fun p : Fin m × Fin n ↦ A₂ p.1 p.2 ≠ A₀ p.1 p.2).card ≤ 2 :=
        le_trans (hamming_matrix_triangle A₂ A₁ A₀) (by omega)
      exact ⟨A, hA_row, hA_col, le_trans (hamming_matrix_triangle A A₂ A₀) (by omega)⟩
private lemma exists_bipartite_regular_hamming_le_rowsFirst {m n : ℕ}
    (A₀ : Matrix (Fin m) (Fin n) Bool) {dR dC : ℕ} (hdR : dR ≤ n) (hbal : m * dR = n * dC) :
    ∃ A : Matrix (Fin m) (Fin n) Bool,
      (∀ i : Fin m, rowDeg A i = dR) ∧ (∀ j : Fin n, colDeg A j = dC) ∧
      (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ A₀ p.1 p.2).card ≤
        2 * ∑ i : Fin m, Int.natAbs ((rowDeg A₀ i : ℤ) - dR) +
          ∑ j : Fin n, Int.natAbs ((colDeg A₀ j : ℤ) - dC) := by
  obtain ⟨A₁, h1_row, h1_C, h1_H⟩ := bipartite_rows_phase _ (dC := dC) hdR A₀ rfl
  obtain ⟨A, hA_row, hA_col, hA_H⟩ := bipartite_cols_phase _ hbal A₁ h1_row rfl
  exact ⟨A, hA_row, hA_col, le_trans (hamming_matrix_triangle A A₁ A₀) (by omega)⟩
private lemma hamming_transpose {m n : ℕ} (B : Matrix (Fin n) (Fin m) Bool)
    (A₀ : Matrix (Fin m) (Fin n) Bool) :
    (Finset.univ.filter fun p : Fin m × Fin n ↦ Bᵀ p.1 p.2 ≠ A₀ p.1 p.2).card =
      (Finset.univ.filter fun q : Fin n × Fin m ↦ B q.1 q.2 ≠ A₀ᵀ q.1 q.2).card :=
  Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by rw [Finset.mem_filter] at hp ⊢; exact ⟨Finset.mem_univ _, hp.2⟩)
    (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
    (fun q hq ↦ ⟨q.swap, by rw [Finset.mem_filter] at hq ⊢; exact ⟨Finset.mem_univ _, hq.2⟩,
      Prod.swap_swap q⟩)
private lemma exists_bipartite_regular_hamming_le_symm {m n : ℕ}
    (A₀ : Matrix (Fin m) (Fin n) Bool) {dR dC : ℕ} (hdR : dR ≤ n) (hdC : dC ≤ m)
    (hbal : m * dR = n * dC) :
      ∃ A : Matrix (Fin m) (Fin n) Bool,
      (∀ i : Fin m, rowDeg A i = dR) ∧ (∀ j : Fin n, colDeg A j = dC) ∧
      (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ A₀ p.1 p.2).card ≤
        (∑ i : Fin m, Int.natAbs ((rowDeg A₀ i : ℤ) - dR)) +
          (∑ j : Fin n, Int.natAbs ((colDeg A₀ j : ℤ) - dC)) +
          min (∑ i : Fin m, Int.natAbs ((rowDeg A₀ i : ℤ) - dR))
            (∑ j : Fin n, Int.natAbs ((colDeg A₀ j : ℤ) - dC)) := by
  set R := ∑ i : Fin m, Int.natAbs ((rowDeg A₀ i : ℤ) - dR)
  set C := ∑ j : Fin n, Int.natAbs ((colDeg A₀ j : ℤ) - dC)
  rcases le_or_gt R C with hRC | hCR
  · obtain ⟨A, h1, h2, h3⟩ := exists_bipartite_regular_hamming_le_rowsFirst A₀ hdR hbal
    have := min_eq_left hRC; exact ⟨A, h1, h2, by omega⟩
  · obtain ⟨B, h1, h2, h3⟩ := exists_bipartite_regular_hamming_le_rowsFirst A₀ᵀ hdC hbal.symm
    refine ⟨Bᵀ, fun i ↦ h2 i, fun j ↦ h1 j, ?_⟩
    rw [hamming_transpose]; have := min_eq_right hCR.le
    change (Finset.univ.filter fun q : Fin n × Fin m ↦ B q.1 q.2 ≠ A₀ᵀ q.1 q.2).card ≤
      R + C + min R C
    change _ ≤ 2 * C + R at h3; omega

/-- **Unconditional bipartite regularization**: given a Boolean matrix
`A₀ : Matrix (Fin m) (Fin n) Bool` and feasible target row/column sums `dR ≤ n`, `dC ≤ m`
satisfying `m * dR = n * dC`, there exists a `(dR, dC)`-biregular Boolean matrix `A` within
Hamming distance at most `3 * R + C`, where `R` and `C` are the row and column $\ell_1$ degree
discrepancies of `A₀`. -/
theorem exists_bipartite_regular_hamming_le {m n : ℕ} (A₀ : Matrix (Fin m) (Fin n) Bool)
    {dR dC : ℕ} (hdR : dR ≤ n) (hdC : dC ≤ m) (hbal : m * dR = n * dC) :
    ∃ A : Matrix (Fin m) (Fin n) Bool,
      (∀ i : Fin m, (Finset.univ.filter fun j : Fin n ↦ A i j).card = dR) ∧
      (∀ j : Fin n, (Finset.univ.filter fun i : Fin m ↦ A i j).card = dC) ∧
      (Finset.univ.filter fun p : Fin m × Fin n ↦ A p.1 p.2 ≠ A₀ p.1 p.2).card ≤
        3 * ∑ i : Fin m,
            Int.natAbs ((Finset.univ.filter fun j : Fin n ↦ A₀ i j).card - (dR : ℤ)) +
          ∑ j : Fin n,
            Int.natAbs ((Finset.univ.filter fun i : Fin m ↦ A₀ i j).card - (dC : ℤ)) := by
  obtain ⟨A, h1, h2, h3⟩ := exists_bipartite_regular_hamming_le_symm A₀ hdR hdC hbal
  refine ⟨A, h1, h2, ?_⟩
  have := min_le_left
    (∑ i : Fin m, Int.natAbs ((rowDeg A₀ i : ℤ) - dR))
    (∑ j : Fin n, Int.natAbs ((colDeg A₀ j : ℤ) - dC))
  change _ ≤ 3 * ∑ i : Fin m, Int.natAbs ((rowDeg A₀ i : ℤ) - dR) +
    ∑ j : Fin n, Int.natAbs ((colDeg A₀ j : ℤ) - dC)
  omega
end BipartiteRegular
end Matrix

namespace SimpleGraph
section EquitableRegularization
private def assembleBlockGraph {k : ℕ} {n : Fin k → ℕ}
    (G_diag : ∀ i : Fin k, SimpleGraph (Fin (n i)))
    (A_off : ∀ i j : Fin k, i < j → Matrix (Fin (n i)) (Fin (n j)) Bool) :
    SimpleGraph (Σ i : Fin k, Fin (n i)) where
  Adj x y :=
    if h : x.1 = y.1 then (G_diag x.1).Adj x.2 (h ▸ y.2)
    else if hlt : x.1 < y.1 then A_off x.1 y.1 hlt x.2 y.2 = true
    else A_off y.1 x.1 (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm h)) y.2 x.2 = true
  symm := ⟨fun ⟨i, u⟩ ⟨j, v⟩ h ↦ by
    dsimp only at h ⊢; by_cases hij : i = j
    · subst hij; simp only [↓reduceDIte] at h ⊢; exact h.symm
    · by_cases hlt : i < j
      · have hjnlt : ¬ j < i := not_lt.mpr hlt.le
        simp only [hij, ↓reduceDIte, hlt] at h; simp only [Ne.symm hij, ↓reduceDIte, hjnlt]; exact h
      · have hjlt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
        simp only [hij, ↓reduceDIte, hlt] at h; simp only [Ne.symm hij, ↓reduceDIte, hjlt]; exact h⟩
  loopless := ⟨fun ⟨i, u⟩ h ↦ by simp only [↓reduceDIte] at h; exact (G_diag i).loopless.irrefl u h⟩
private instance instDecidableRelAssembleBlockGraph {k : ℕ} {n : Fin k → ℕ}
    (G_diag : ∀ i : Fin k, SimpleGraph (Fin (n i))) [∀ i : Fin k, DecidableRel (G_diag i).Adj]
    (A_off : ∀ i j : Fin k, i < j → Matrix (Fin (n i)) (Fin (n j)) Bool) :
    DecidableRel (assembleBlockGraph G_diag A_off).Adj := fun _ _ ↦ by
  dsimp [assembleBlockGraph]; infer_instance
private lemma hamming_block_transpose {k : ℕ} {n : Fin k → ℕ}
    (G G₀ : SimpleGraph (Σ i : Fin k, Fin (n i))) [DecidableRel G.Adj] [DecidableRel G₀.Adj]
    (i j : Fin k) :
      (Finset.univ.filter fun p : Fin (n i) × Fin (n j) ↦
      G.Adj ⟨i, p.1⟩ ⟨j, p.2⟩ ≠ G₀.Adj ⟨i, p.1⟩ ⟨j, p.2⟩).card =
    (Finset.univ.filter fun q : Fin (n j) × Fin (n i) ↦
      G.Adj ⟨j, q.1⟩ ⟨i, q.2⟩ ≠ G₀.Adj ⟨j, q.1⟩ ⟨i, q.2⟩).card :=
  Finset.card_bij (fun p _ ↦ p.swap)
    (fun p hp ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.fst_swap, Prod.snd_swap] at hp ⊢; rwa [G.adj_comm, G₀.adj_comm])
    (fun _ _ _ _ h ↦ Prod.swap_inj.mp h)
    (fun q hq ↦ ⟨q.swap, by simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      Prod.fst_swap, Prod.snd_swap] at hq ⊢; rwa [G.adj_comm, G₀.adj_comm], Prod.swap_swap q⟩)
private def diagSubgraph {k : ℕ} {n : Fin k → ℕ}
    (G₀ : SimpleGraph (Σ i : Fin k, Fin (n i))) (i : Fin k) : SimpleGraph (Fin (n i)) where
  Adj u v := G₀.Adj ⟨i, u⟩ ⟨i, v⟩
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun u h ↦ G₀.loopless.irrefl ⟨i, u⟩ h⟩
private instance instDecidableRelDiagSubgraph {k : ℕ} {n : Fin k → ℕ}
    (G₀ : SimpleGraph (Σ i : Fin k, Fin (n i))) [DecidableRel G₀.Adj] (i : Fin k) :
    DecidableRel (diagSubgraph G₀ i).Adj := fun u v ↦
  inferInstanceAs (Decidable (G₀.Adj ⟨i, u⟩ ⟨i, v⟩))
private lemma sum_ite_one_eq_card_filter {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (∑ x : α, if p x then (1 : ℝ) else 0) = ((Finset.univ.filter p).card : ℝ) := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Unconditional block-equitable regularization**: given block sizes `n : Fin k → ℕ`, a
degree matrix `d : Matrix (Fin k) (Fin k) ℕ` satisfying parity, block-bound, and symmetry
conditions, and any initial graph `G₀` on `Σ i : Fin k, Fin (n i)`, there exists a graph `G`
for which `Sigma.fst` is an equitable partition with quotient `(d i j : ℝ)` and ordered-pair
Hamming distance at most `5 * ∑ i u j, |deg_{G₀}(⟨i, u⟩, j) - d i j|`. -/
theorem exists_equitable_of_block_sizes_le {k : ℕ} {n : Fin k → ℕ} {d : Matrix (Fin k) (Fin k) ℕ}
    (hdiag : ∀ i : Fin k, Even (n i * d i i) ∧ d i i < n i)
    (hoff : ∀ i j : Fin k, i ≠ j → d i j ≤ n j)
    (hsym : ∀ i j : Fin k, n i * d i j = n j * d j i)
    (G₀ : SimpleGraph (Σ i : Fin k, Fin (n i))) [DecidableRel G₀.Adj] :
    ∃ (G : SimpleGraph (Σ i : Fin k, Fin (n i))) (_ : DecidableRel G.Adj),
      Matrix.IsEquitablePartition Sigma.fst (fun i j ↦ (d i j : ℝ)) (G.adjMatrix ℝ) ∧
      (Finset.univ.filter fun p : (Σ i : Fin k, Fin (n i)) × (Σ i : Fin k, Fin (n i)) ↦
          G.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card ≤
        5 * ∑ i : Fin k, ∑ u : Fin (n i), ∑ j : Fin k,
          Int.natAbs (((Finset.univ.filter fun v : Fin (n j) ↦
            G₀.Adj ⟨i, u⟩ ⟨j, v⟩).card : ℤ) - (d i j : ℤ)) := by
  choose G_diag _ hG_diag_deg hG_diag_H using
    fun i ↦ exists_regular_of_degree_hamming_le (diagSubgraph G₀ i) (hdiag i).2 (hdiag i).1
  let A₀_off : ∀ i j : Fin k, i < j → Matrix (Fin (n i)) (Fin (n j)) Bool := fun i j _ ↦
    Matrix.of fun u v ↦ decide (G₀.Adj ⟨i, u⟩ ⟨j, v⟩)
  have hoff_res : ∀ (i j : Fin k) (hij : i < j),
      ∃ A : Matrix (Fin (n i)) (Fin (n j)) Bool,
        (∀ u : Fin (n i), (Finset.univ.filter fun v : Fin (n j) ↦ A u v).card = d i j) ∧
        (∀ v : Fin (n j), (Finset.univ.filter fun u : Fin (n i) ↦ A u v).card = d j i) ∧
        (Finset.univ.filter fun p : Fin (n i) × Fin (n j) ↦
            A p.1 p.2 ≠ A₀_off i j hij p.1 p.2).card ≤
          2 * ((∑ u : Fin (n i), Int.natAbs (((Finset.univ.filter fun v ↦
              A₀_off i j hij u v).card : ℤ) - d i j)) +
            (∑ v : Fin (n j), Int.natAbs (((Finset.univ.filter fun u ↦
              A₀_off i j hij u v).card : ℤ) - d j i))) := by
    intro i j hij
    obtain ⟨A, hA1, hA2, hA3⟩ := Matrix.exists_bipartite_regular_hamming_le_symm (A₀_off i j hij)
      (hoff i j hij.ne) (hoff j i hij.ne.symm) (hsym i j)
    refine ⟨A, hA1, hA2, hA3.trans ?_⟩
    set R := ∑ u : Fin (n i), Int.natAbs ((Matrix.rowDeg (A₀_off i j hij) u : ℤ) - d i j)
    set C := ∑ v : Fin (n j), Int.natAbs ((Matrix.colDeg (A₀_off i j hij) v : ℤ) - d j i)
    have := min_le_left R C; have := min_le_right R C; change _ ≤ 2 * (R + C); omega
  choose A_off hA_row hA_col hA_H using hoff_res
  let G := assembleBlockGraph G_diag A_off
  refine ⟨G, inferInstance, ?_, ?_⟩
  · intro ⟨i, u⟩ j
    have hsum_j : ∑ y ∈ Finset.univ.filter (fun y : Σ a : Fin k, Fin (n a) ↦ y.1 = j),
        G.adjMatrix ℝ ⟨i, u⟩ y = ∑ v : Fin (n j), G.adjMatrix ℝ ⟨i, u⟩ ⟨j, v⟩ := by
      rw [Finset.sum_filter, Fintype.sum_sigma, Finset.sum_eq_single j]
      · simp
      · intro b _ hbj; exact Finset.sum_eq_zero fun v _ ↦ by simp [hbj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hsum_j]; by_cases hij : i = j
    · subst hij; simp only [SimpleGraph.adjMatrix_apply, G, assembleBlockGraph, ↓reduceDIte]
      rw [sum_ite_one_eq_card_filter, card_filter_adj_eq_degree, hG_diag_deg i u]
    · rcases lt_or_gt_of_ne hij with hlt | hgt
      · simp only [SimpleGraph.adjMatrix_apply, G, assembleBlockGraph, hij, hlt, ↓reduceDIte]
        rw [sum_ite_one_eq_card_filter, hA_row i j hlt u]
      · have hnlt : ¬ i < j := not_lt.mpr hgt.le
        simp only [SimpleGraph.adjMatrix_apply, G, assembleBlockGraph, hij, hnlt, ↓reduceDIte]
        rw [sum_ite_one_eq_card_filter, hA_col j i hgt u]
  · let H : Fin k → Fin k → ℕ := fun i j ↦ (Finset.univ.filter fun p : Fin (n i) × Fin (n j) ↦
      G.Adj ⟨i, p.1⟩ ⟨j, p.2⟩ ≠ G₀.Adj ⟨i, p.1⟩ ⟨j, p.2⟩).card
    let err : Fin k → Fin k → ℕ := fun i j ↦ ∑ u : Fin (n i),
      Int.natAbs (((Finset.univ.filter fun v : Fin (n j) ↦ G₀.Adj ⟨i, u⟩ ⟨j, v⟩).card : ℤ) - d i j)
    have hsplit : (Finset.univ.filter fun p : (Σ i : Fin k, Fin (n i)) × (Σ i : Fin k, Fin (n i)) ↦
          G.Adj p.1 p.2 ≠ G₀.Adj p.1 p.2).card = ∑ i : Fin k, ∑ j : Fin k, H i j := by
      rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ ?_; simp_rw [Fintype.sum_sigma]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_; dsimp only [H]
      rw [Finset.card_filter, Fintype.sum_prod_type]
    have hdiag_le : ∀ i : Fin k, H i i ≤ 5 * err i i := fun i ↦ by
      have hH : H i i = (Finset.univ.filter fun p : Fin (n i) × Fin (n i) ↦
          (G_diag i).Adj p.1 p.2 ≠ (diagSubgraph G₀ i).Adj p.1 p.2).card := by
        dsimp only [H]; congr 1; ext ⟨u, v⟩; simp [G, assembleBlockGraph, diagSubgraph]
      have herr : err i i =
          ∑ u : Fin (n i), Int.natAbs (((diagSubgraph G₀ i).degree u : ℤ) - d i i) :=
        Finset.sum_congr rfl fun u _ ↦ by
          rw [← card_filter_adj_eq_degree (diagSubgraph G₀ i) u]; rfl
      rw [hH, herr]; exact hG_diag_H i
    have hoff_lt_le : ∀ {i j : Fin k} (hij : i < j), H i j ≤ 2 * (err i j + err j i) := by
      intro i j hij
      have hH : H i j = (Finset.univ.filter fun p : Fin (n i) × Fin (n j) ↦
          A_off i j hij p.1 p.2 ≠ A₀_off i j hij p.1 p.2).card := by
        dsimp only [H]; congr 1; ext ⟨u, v⟩; rw [Finset.mem_filter, Finset.mem_filter]
        simp only [Finset.mem_univ, true_and, ne_eq, G, assembleBlockGraph,
          A₀_off, hij.ne, hij, ↓reduceDIte, Matrix.of_apply]
        cases A_off i j hij u v <;> simp
      have herr₁ : err i j = ∑ u : Fin (n i),
          Int.natAbs (((Finset.univ.filter fun v ↦ A₀_off i j hij u v).card : ℤ) - d i j) :=
        Finset.sum_congr rfl fun u _ ↦ by simp [A₀_off]
      have herr₂ : err j i = ∑ v : Fin (n j),
          Int.natAbs (((Finset.univ.filter fun u ↦ A₀_off i j hij u v).card : ℤ) - d j i) :=
        Finset.sum_congr rfl fun v _ ↦ by
          have hc : (Finset.univ.filter fun u : Fin (n i) ↦ G₀.Adj ⟨j, v⟩ ⟨i, u⟩).card =
              (Finset.univ.filter fun u : Fin (n i) ↦ A₀_off i j hij u v = true).card := by
            congr 1; ext u; simp [A₀_off, G₀.adj_comm]
          rw [hc]
      rw [hH, herr₁, herr₂]; exact hA_H i j hij
    have hoff_ne_le : ∀ i j : Fin k, i ≠ j → H i j ≤ 2 * (err i j + err j i) := fun i j hij ↦ by
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact hoff_lt_le hlt
      · dsimp only [H]; rw [hamming_block_transpose G G₀ i j, add_comm]; exact hoff_lt_le hgt
    have hdiag_sum : ∑ i : Fin k, H i i ≤ 5 * ∑ i : Fin k, err i i := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun i _ ↦ hdiag_le i
    have hoff_sum : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, H i j ≤
        5 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, err i j := by
      have hstep : ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, H i j ≤
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (2 * err i j + 2 * err j i) :=
        Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j hj ↦ by
          have := hoff_ne_le i j (Finset.mem_erase.mp hj).1.symm; omega
      have hswap : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, err j i) =
          ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, err i j := by
        have herase : ∀ f : Fin k → Fin k → ℕ,
            (∑ i : Fin k, ∑ j : Fin k, (if i = j then 0 else f i j)) =
              ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, f i j := fun f ↦
          Finset.sum_congr rfl fun i _ ↦ by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]; simp only [↓reduceIte, zero_add]
            exact Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
              absurd h.symm (Finset.mem_erase.mp hj).1
        rw [← herase (fun i j ↦ err j i), ← herase err, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : i = j <;> simp [h, eq_comm]
      have hdist : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, (2 * err i j + 2 * err j i)) =
          4 * ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, err i j := by
        simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]; rw [hswap]; ring
      omega
    have hcomm_err : ∑ i : Fin k, ∑ u : Fin (n i), ∑ j : Fin k,
          Int.natAbs (((Finset.univ.filter fun v : Fin (n j) ↦
            G₀.Adj ⟨i, u⟩ ⟨j, v⟩).card : ℤ) - (d i j : ℤ)) =
        ∑ i : Fin k, ∑ j : Fin k, err i j := Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsplit, hcomm_err, sum_eq_diag_add_off H, sum_eq_diag_add_off err]; omega
end EquitableRegularization
end SimpleGraph

/-! ### 4. Concrete Non-Vacuity, Separation, and Regularization Witnesses -/

namespace SimpleGraph
section Witnesses
private lemma isEquitablePartition_regular {n : ℕ} (d : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hdeg : ∀ u : Fin n, G.degree u = d) :
    Matrix.IsEquitablePartition (fun _ : Fin n ↦ ())
      (Matrix.of fun _ _ : Unit ↦ (d : ℝ)) (G.adjMatrix ℝ) := by
  intro u _; simp only [Matrix.of_apply, Finset.filter_true]
  rw [← show (G.adjMatrix ℝ *ᵥ (fun _ ↦ (1 : ℝ))) u = ∑ v : Fin n, G.adjMatrix ℝ u v by
    simp [Matrix.mulVec, dotProduct], adjMatrix_mulVec_one, hdeg u]
private lemma isEquitablePartition_cycleGraph_six :
    Matrix.IsEquitablePartition (fun _ : Fin 6 ↦ ()) (Matrix.of fun _ _ : Unit ↦ (2 : ℝ))
      ((cycleGraph 6).adjMatrix ℝ) :=
  isEquitablePartition_regular 2 (cycleGraph 6) fun _ ↦ cycleGraph_degree_three_le
private lemma isEquitablePartition_disjointTriangles :
    Matrix.IsEquitablePartition (fun _ : Fin 6 ↦ ()) (Matrix.of fun _ _ : Unit ↦ (2 : ℝ))
      (disjointTriangles.adjMatrix ℝ) :=
  isEquitablePartition_regular 2 disjointTriangles fun u ↦ by
    simp only [← card_filter_adj_eq_degree]; fin_cases u <;> decide
private lemma edgeFinset_card_of_sum_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) (h : (∑ v : Fin n, (Finset.univ.filter fun w : Fin n ↦ G.Adj v w).card) = 2 * m) :
    G.edgeFinset.card = m := by
  have h2 := G.sum_degrees_eq_twice_card_edges
  simp only [← card_filter_adj_eq_degree] at h2; omega

/-- **Positive fractional isomorphism witness (`C₆` vs `2 K₃`)**: `cycleGraph 6` and
`disjointTriangles` are fractionally isomorphic (both are 2-regular on 6 vertices) yet are not
graph-isomorphic (`C₆` is connected whereas `2 K₃` is disconnected). -/
theorem areFractionallyIsomorphic_cycleGraph_six_disjointTriangles :
    (cycleGraph 6).AreFractionallyIsomorphic disjointTriangles ∧
      IsEmpty ((cycleGraph 6) ≃g disjointTriangles) := by
  refine ⟨AreFractionallyIsomorphic.of_isEquitablePartition isEquitablePartition_cycleGraph_six
    isEquitablePartition_disjointTriangles fun _ ↦ rfl, ⟨fun φ ↦ ?_⟩⟩
  obtain ⟨w⟩ := ((φ.connected_iff).mp connected_cycleGraph_add_one) 0 3
  have hwalk : ∀ {a b : Fin 6} (p : disjointTriangles.Walk a b), a.val < 3 → b.val < 3 := by
    intro a b p ha; induction p with
    | nil => exact ha
    | @cons u v _ hadj _ ih => apply ih; rcases hadj.2 with ⟨_, hv⟩ | ⟨hu, _⟩ <;> omega
  have h3 : (3 : Fin 6).val < 3 := hwalk w (by decide); omega

/-- **Negative separation witness (`K_{1,4}` vs `C₄ + K₁`)**: `starFive` and `cycleFourPlusIso`
share the same vertex count (`5`) and edge count (`4`), yet are not fractionally isomorphic
because `starFive` has maximum degree `4` whereas `cycleFourPlusIso` has maximum degree `2`. -/
theorem not_areFractionallyIsomorphic_starFive_cycleFourPlusIso :
    Fintype.card (Fin 5) = Fintype.card (Fin 5) ∧
      starFive.edgeFinset.card = 4 ∧ cycleFourPlusIso.edgeFinset.card = 4 ∧
      ¬ starFive.AreFractionallyIsomorphic cycleFourPlusIso := by
  refine ⟨rfl, edgeFinset_card_of_sum_deg starFive 4 (by decide),
    edgeFinset_card_of_sum_deg cycleFourPlusIso 4 (by decide), fun h ↦ ?_⟩
  have hd : ∀ v : Fin 5, cycleFourPlusIso.degree v ≤ 2 := fun v ↦ by
    simp only [← card_filter_adj_eq_degree]; fin_cases v <;> decide
  have h0 := h.degree_le_of_forall_degree_le hd 0
  have hdeg0 : starFive.degree 0 = 4 := by simp only [← card_filter_adj_eq_degree]; decide
  omega

/-- **Negative separation witness (`C₄` vs `2 K₂`)**: `cycleGraph 4` and `twoMatching` are not
fractionally isomorphic because their degree sums (`8` vs `4`) differ. -/
theorem not_areFractionallyIsomorphic_cycleFour_twoMatching :
    ¬ (cycleGraph 4).AreFractionallyIsomorphic twoMatching := by
  intro h; have hsum := h.sum_degree_eq
  have h1 : ∑ u : Fin 4, (cycleGraph 4).degree u = 8 := by
    simp only [cycleGraph_degree_three_le]; decide
  have h2 : ∑ v : Fin 4, twoMatching.degree v = 4 := by
    simp only [← card_filter_adj_eq_degree]; decide
  omega

/-- **Regularization non-vacuity witness**: regularizing `starFive` (`K_{1,4}`) to degree `2`
produces a `2`-regular graph on `Fin 5` within Hamming distance `≤ 30`. -/
theorem exists_regular_witness_starFive :
    ∃ (G : SimpleGraph (Fin 5)) (_ : DecidableRel G.Adj),
      (∀ v : Fin 5, G.degree v = 2) ∧
        (Finset.univ.filter fun p : Fin 5 × Fin 5 ↦
        G.Adj p.1 p.2 ≠ starFive.Adj p.1 p.2).card ≤ 30 := by
  obtain ⟨G, _, hdeg, hH⟩ :=
    exists_regular_of_degree_hamming_le starFive (d := 2) (by decide) ⟨5, rfl⟩
  simp only [Nat.cast_ofNat] at hH
  rw [show ∑ v : Fin 5, Int.natAbs ((starFive.degree v : ℤ) - 2) = 6 by
    simp only [← card_filter_adj_eq_degree]; decide] at hH
  exact ⟨G, inferInstance, hdeg, hH⟩

/-- **Block-equitable regularization non-vacuity witness**: applying
`exists_equitable_of_block_sizes_le` to two blocks of size `3` with intra-block degree `2` and
inter-block degree `1` yields a nontrivial equitable partition on `Σ _ : Fin 2, Fin 3`. -/
theorem exists_equitable_witness_twoBlocks :
    ∃ (G : SimpleGraph (Σ _ : Fin 2, Fin 3)) (_ : DecidableRel G.Adj),
      Matrix.IsEquitablePartition Sigma.fst (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)
        (G.adjMatrix ℝ) := by
  let d : Matrix (Fin 2) (Fin 2) ℕ := fun i j ↦ if i = j then 2 else 1
  obtain ⟨G, _, heq, _⟩ := exists_equitable_of_block_sizes_le (k := 2) (n := fun _ ↦ 3) (d := d)
    (fun i ↦ by simp only [d, ↓reduceIte]; exact ⟨⟨3, rfl⟩, by decide⟩)
    (fun i j hij ↦ by simp only [d, hij, ↓reduceIte]; decide)
    (fun i j ↦ by by_cases h : i = j <;> simp [d, h, Ne.symm]) (⊥ : SimpleGraph _)
  exact ⟨G, inferInstance, by simpa [d] using heq⟩
end Witnesses
end SimpleGraph

namespace DenseGraphLimits
section GraphonWitnesses
open TauCeti.DenseGraphLimits _root_.SimpleGraph

/-- **Positive graphon fractional isomorphism witness across different vertex counts (`K₂` vs
`C₄`)**: `finiteGraphGraphon (⊤ : SimpleGraph (Fin 2))` and `finiteGraphGraphon (cycleGraph 4)` are
fractionally isomorphic because both have a 1-cell proportional equitable partition of density
`1/2`. -/
theorem areFractionallyIsomorphic_finiteGraphGraphon_top_two_cycleGraph_four :
    AreFractionallyIsomorphic
      (finiteGraphGraphon (⊤ : SimpleGraph (Fin 2)))
        (finiteGraphGraphon (cycleGraph 4)) := by
  have h1 := isEquitablePartition_regular 1 (⊤ : SimpleGraph (Fin 2)) fun u ↦ by
    simp only [← card_filter_adj_eq_degree]; fin_cases u <;> decide
  have h2 := isEquitablePartition_regular 2 (cycleGraph 4) fun _ ↦ cycleGraph_degree_three_le
  refine AreFractionallyIsomorphic.of_commonEquitablePartition (by decide) (by decide)
    h1 h2 (fun _ ↦ by norm_num) ?_
  ext _ _; simp [Matrix.smul_apply, smul_eq_mul]; norm_num

/-- **Positive equal-order graphon witness (`C₆` vs `2 K₃`)**: `finiteGraphGraphon (cycleGraph 6)`
and `finiteGraphGraphon disjointTriangles` are fractionally isomorphic graphons. -/
theorem areFractionallyIsomorphic_finiteGraphGraphon_cycleGraph_six_disjointTriangles :
    AreFractionallyIsomorphic
      (finiteGraphGraphon (cycleGraph 6))
        (finiteGraphGraphon disjointTriangles) :=
  AreFractionallyIsomorphic.of_commonEquitablePartition_of_card_eq (by decide)
    isEquitablePartition_cycleGraph_six isEquitablePartition_disjointTriangles fun _ ↦ rfl
end GraphonWitnesses
end DenseGraphLimits
