/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Matrix.Interlacing
public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import PaperLib.Combinatorics.SimpleGraph.Energy
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum

/-!
# Spectral Triangle Counting, Subgraph Interlacing, and Integer Eigenvalue Certification

This module develops spectral triangle-counting identities, induced-subgraph adjacency eigenvalue
interlacing, Courant–Fischer integer diagonal-dominance eigenvalue certification, and the
Bollobás–Nikiforov spectral Turán conjecture on finite simple graphs.

## Main declarations

- **Spectral radius size bound and shifted eigenvalue nonnegativity**:
  `SimpleGraph.adjSpectralRadius_sq_le_two_mul_card_edgeFinset`,
  `SimpleGraph.adjSpectralRadius_le_sqrt_two_mul_card_edgeFinset`,
  `SimpleGraph.adjSpectralRadius_add_adjEigenvalues_nonneg`,
  `SimpleGraph.adjSpectralRadius_add_adjEigenvalues_mul_sq_nonneg`.
- **Ning–Zhai spectral triangle counting identity**:
  `SimpleGraph.six_mul_triangleCount_eq_ningZhai`,
  `SimpleGraph.triangleCount_eq_ningZhai`,
  `SimpleGraph.CliqueFree.sum_adjSpectralRadius_add_adjEigenvalues_mul_sq_eq`,
  `SimpleGraph.sum_erase_zero_adjSpectralRadius_add_adjEigenvalues_mul_sq_nonneg`,
  `SimpleGraph.two_mul_adjSpectralRadius_sq_sub_card_edgeFinset_mul_le_six_mul_triangleCount`,
  `SimpleGraph.one_third_mul_adjSpectralRadius_sq_sub_card_edgeFinset_mul_le_triangleCount`.
- **Induced subgraph eigenvalue interlacing** (using
  `SimpleGraph.Embedding.adjEigenvalues_le` and `SimpleGraph.Embedding.le_adjEigenvalues` from
  `TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Eigenvalues`):
  `SimpleGraph.Embedding.card_le`,
  `SimpleGraph.Embedding.interlaces_adjMatrix`,
  `SimpleGraph.interlaces_induce_adjMatrix`,
  `SimpleGraph.induce_adjEigenvalues_le`,
  `SimpleGraph.le_induce_adjEigenvalues`.
- **Courant–Fischer integer diagonal-dominance eigenvalue certification**:
  `SimpleGraph.le_adjEigenvalues_of_int_diag_dominant`,
  `SimpleGraph.adjEigenvalues_le_of_int_diag_dominant`.
- **Bollobás–Nikiforov conjecture and concrete benchmarks**:
  `SimpleGraph.BollobasNikiforovCliqueFreeConjecture`,
  `SimpleGraph.bollobasNikiforovCliqueFreeConjecture_def`,
  `SimpleGraph.bollobasNikiforovCliqueFreeConjecture_iff`,
  `SimpleGraph.BollobasNikiforovCliqueFreeConjecture.adjEigenvalues_zero_sq_add_one_sq_le`,
  `SimpleGraph.bollobasNikiforovCliqueFreeConjecture_iff_forall_fintype`,
  `SimpleGraph.CliqueFree.adjEigenvalues_zero_sq_add_one_sq_eq_zero_of_cliqueFree_two`,
  `SimpleGraph.CliqueFree.adjEigenvalues_zero_sq_add_one_sq_le_of_cliqueFree_two`,
  `SimpleGraph.not_adjEigenvalues_zero_sq_add_one_sq_le_completeGraph_fin_two`,
  `SimpleGraph.ningZhai_completeGraph_fin_three`,
  `SimpleGraph.ningZhai_cycleGraph_five`,
  `SimpleGraph.adjEigenvalues_one_cycleGraph_five_bounds`.

## References

* Yongtao Li, Lihua Feng, Yuejian Peng, *A Spectral Extremal Problem on Non-Bipartite
  Triangle-Free Graphs*, arXiv:2304.00716 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped Matrix

namespace SimpleGraph

/-! ### 1. Spectral Radius Size Bound and Shifted Eigenvalue Nonnegativity -/

section SpectralRadiusSizeBound

/-- For every finite simple graph `G`, the square of its adjacency spectral radius is at most
twice the number of edges of `G`. -/
theorem adjSpectralRadius_sq_le_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ^ 2 ≤ 2 * (G.edgeFinset.card : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty]
    simp
  · have hcard : (@edgeFinset V G inferInstance).card = G.edgeFinset.card :=
      congrArg Finset.card (by ext e; simp [mem_edgeFinset])
    rw [G.adjSpectralRadius_eq_adjEigenvalues_zero, ← hcard,
      ← G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg (G.adjEigenvalues i)) (Finset.mem_univ _)

/-- For every finite simple graph `G`, its adjacency spectral radius is at most
`Real.sqrt (2 * #G.edgeFinset)`. -/
theorem adjSpectralRadius_le_sqrt_two_mul_card_edgeFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.adjSpectralRadius ≤ Real.sqrt (2 * (G.edgeFinset.card : ℝ)) :=
  Real.le_sqrt_of_sq_le G.adjSpectralRadius_sq_le_two_mul_card_edgeFinset

/-- Every real adjacency eigenvalue `G.adjEigenvalues i` satisfies
`0 ≤ G.adjSpectralRadius + G.adjEigenvalues i`. -/
theorem adjSpectralRadius_add_adjEigenvalues_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    0 ≤ G.adjSpectralRadius + G.adjEigenvalues i := by
  linarith [G.neg_adjSpectralRadius_le_adjEigenvalues i]

/-- For every index `i`, the Ning–Zhai summand
`(G.adjSpectralRadius + G.adjEigenvalues i) * (G.adjEigenvalues i) ^ 2` is nonnegative. -/
theorem adjSpectralRadius_add_adjEigenvalues_mul_sq_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (i : Fin (Fintype.card V)) :
    0 ≤ (G.adjSpectralRadius + G.adjEigenvalues i) * (G.adjEigenvalues i) ^ 2 :=
  mul_nonneg (G.adjSpectralRadius_add_adjEigenvalues_nonneg i) (sq_nonneg _)

end SpectralRadiusSizeBound

/-! ### 2. Ning–Zhai Spectral Triangle Counting Identity -/

section NingZhai

/-- **Ning–Zhai spectral triangle counting identity** (Ning & Zhai, *European J. Combin.* 110
(2023), 103685): for any finite simple graph `G` on a nonempty vertex type, six times the triangle
count of `G` decomposes into the nonnegative spectral sum over non-leading eigenvalues plus the
excess `2 * (ρ(G)^2 - |E(G)|) * ρ(G)`. -/
theorem six_mul_triangleCount_eq_ningZhai {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    6 * (G.triangleCount : ℝ) =
      (∑ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
        (G.adjSpectralRadius + G.adjEigenvalues i) * (G.adjEigenvalues i) ^ 2) +
        2 * (G.adjSpectralRadius ^ 2 - (G.edgeFinset.card : ℝ)) * G.adjSpectralRadius := by
  set i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
  have hρ : G.adjEigenvalues i₀ = G.adjSpectralRadius :=
    G.adjSpectralRadius_eq_adjEigenvalues_zero.symm
  have hsq :
      (∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2) =
        2 * (G.edgeFinset.card : ℝ) - G.adjSpectralRadius ^ 2 := by
    have h := Finset.add_sum_erase Finset.univ (fun i ↦ G.adjEigenvalues i ^ 2)
      (Finset.mem_univ i₀)
    rw [G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset, hρ] at h
    linarith
  have hcube :
      (∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 3) =
        6 * (G.triangleCount : ℝ) - G.adjSpectralRadius ^ 3 := by
    have h := Finset.add_sum_erase Finset.univ (fun i ↦ G.adjEigenvalues i ^ 3)
      (Finset.mem_univ i₀)
    rw [G.sum_adjEigenvalues_cube_eq_six_mul_triangleCount, hρ] at h
    linarith
  have hsplit :
      (∑ i ∈ Finset.univ.erase i₀,
          (G.adjSpectralRadius + G.adjEigenvalues i) * (G.adjEigenvalues i) ^ 2) =
        G.adjSpectralRadius * (∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 2) +
          ∑ i ∈ Finset.univ.erase i₀, G.adjEigenvalues i ^ 3 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsplit, hsq, hcube]
  ring

/-- Normalized **Ning–Zhai spectral triangle counting identity** expressing `(G.triangleCount : ℝ)`
in terms of the adjacency spectral radius, edge count, and non-leading adjacency eigenvalues. -/
theorem triangleCount_eq_ningZhai {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.triangleCount : ℝ) =
      (1 / 6 : ℝ) *
        (∑ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          (G.adjSpectralRadius + G.adjEigenvalues i) * (G.adjEigenvalues i) ^ 2) +
        (1 / 3 : ℝ) * (G.adjSpectralRadius ^ 2 - (G.edgeFinset.card : ℝ)) *
          G.adjSpectralRadius := by
  have h := G.six_mul_triangleCount_eq_ningZhai
  linarith

/-- Triangle-free specialization of the Ning–Zhai identity: if `G` is triangle-free on a nonempty
finite vertex type, then the Ning–Zhai spectral sum plus `2 * (ρ(G)^2 - |E(G)|) * ρ(G)` vanishes.
-/
theorem CliqueFree.sum_adjSpectralRadius_add_adjEigenvalues_mul_sq_eq {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hcf : G.CliqueFree 3) :
    (∑ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
      (G.adjSpectralRadius + G.adjEigenvalues i) * (G.adjEigenvalues i) ^ 2) +
      2 * (G.adjSpectralRadius ^ 2 - (G.edgeFinset.card : ℝ)) * G.adjSpectralRadius = 0 := by
  have h0 : G.triangleCount = 0 := (G.triangleCount_eq_zero_iff).mpr hcf
  have h := G.six_mul_triangleCount_eq_ningZhai
  rw [h0, Nat.cast_zero, mul_zero] at h
  exact h.symm

/-- Nonnegativity of the Ning–Zhai non-leading spectral sum on any nonempty finite simple graph. -/
theorem sum_erase_zero_adjSpectralRadius_add_adjEigenvalues_mul_sq_nonneg {V : Type*} [Fintype V]
    [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    0 ≤ ∑ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
      (G.adjSpectralRadius + G.adjEigenvalues i) * (G.adjEigenvalues i) ^ 2 :=
  Finset.sum_nonneg fun i _ ↦ G.adjSpectralRadius_add_adjEigenvalues_mul_sq_nonneg i

/-- Spectral triangle-supersaturation lower bound: for every finite simple graph `G` (including on
an empty vertex type), `2 * (ρ(G)^2 - |E(G)|) * ρ(G) ≤ 6 * t(G)`. -/
theorem two_mul_adjSpectralRadius_sq_sub_card_edgeFinset_mul_le_six_mul_triangleCount
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * (G.adjSpectralRadius ^ 2 - (G.edgeFinset.card : ℝ)) * G.adjSpectralRadius ≤
      6 * (G.triangleCount : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [adjSpectralRadius_isEmpty]
    simp
  · linarith [G.six_mul_triangleCount_eq_ningZhai,
      G.sum_erase_zero_adjSpectralRadius_add_adjEigenvalues_mul_sq_nonneg]

/-- Normalized spectral triangle-supersaturation lower bound:
`(1 / 3) * (ρ(G)^2 - |E(G)|) * ρ(G) ≤ t(G)` for every finite simple graph `G`. -/
theorem one_third_mul_adjSpectralRadius_sq_sub_card_edgeFinset_mul_le_triangleCount
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 / 3 : ℝ) * (G.adjSpectralRadius ^ 2 - (G.edgeFinset.card : ℝ)) * G.adjSpectralRadius ≤
      (G.triangleCount : ℝ) := by
  linarith [G.two_mul_adjSpectralRadius_sq_sub_card_edgeFinset_mul_le_six_mul_triangleCount]

end NingZhai

/-! ### 3. Induced Subgraph Eigenvalue Interlacing -/

section SubgraphInterlacing

private lemma adjMatrix_eq_submatrix_of_embedding {W V : Type*}
    {H : SimpleGraph W} {G : SimpleGraph V} [DecidableRel H.Adj] [DecidableRel G.Adj]
    (f : H ↪g G) :
    H.adjMatrix ℝ = (G.adjMatrix ℝ).submatrix f.toEmbedding f.toEmbedding := by
  ext u v
  simp only [adjMatrix_apply, Matrix.submatrix_apply, RelEmbedding.coe_toEmbedding, f.map_adj_iff]

/-- Any graph embedding `f : H ↪g G` between finite simple graphs satisfies
`Fintype.card W ≤ Fintype.card V`. -/
theorem Embedding.card_le {W V : Type*} [Fintype W] [Fintype V]
    {H : SimpleGraph W} {G : SimpleGraph V} (f : H ↪g G) :
    Fintype.card W ≤ Fintype.card V :=
  Fintype.card_le_of_injective f f.injective

/-- **Cauchy eigenvalue interlacing for graph embeddings**: if `f : H ↪g G` is a graph embedding,
then the real adjacency matrix of `H` interlaces that of `G`. -/
theorem Embedding.interlaces_adjMatrix {W V : Type*} [Fintype W] [DecidableEq W]
    [Fintype V] [DecidableEq V] {H : SimpleGraph W} {G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (f : H ↪g G) :
    Matrix.Interlaces H.isHermitian_adjMatrix_real G.isHermitian_adjMatrix_real := by
  have hsub := Matrix.Interlaces.submatrix G.isHermitian_adjMatrix_real f.toEmbedding
  have hmat := adjMatrix_eq_submatrix_of_embedding f
  have heig : H.isHermitian_adjMatrix_real.eigenvaluesInc =
      (G.isHermitian_adjMatrix_real.submatrix f.toEmbedding).eigenvaluesInc :=
    Matrix.IsHermitian.eigenvaluesInc_congr hmat _ _
  rw [Matrix.interlaces_iff] at hsub ⊢
  obtain ⟨hcard, hbounds⟩ := hsub
  exact ⟨hcard, fun i ↦ by rw [heig]; exact hbounds i⟩

/-- Adjacency matrix interlacing for the induced subgraph `G.induce s` on a subset `s : Set V`. -/
theorem interlaces_induce_adjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) [Fintype s]
    [DecidableRel (G.induce s).Adj] :
    Matrix.Interlaces (G.induce s).isHermitian_adjMatrix_real G.isHermitian_adjMatrix_real :=
  (Embedding.induce (G := G) s).interlaces_adjMatrix

/-- Upper Cauchy interlacing inequality for the induced subgraph `G.induce s`:
`(G.induce s).adjEigenvalues i ≤ G.adjEigenvalues ⟨i.1, ...⟩`. -/
theorem induce_adjEigenvalues_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) [Fintype s]
    [DecidableRel (G.induce s).Adj] (i : Fin (Fintype.card s)) :
    (G.induce s).adjEigenvalues i ≤
      G.adjEigenvalues ⟨i.val, lt_of_lt_of_le i.isLt (Embedding.induce (G := G) s).card_le⟩ :=
  (Embedding.induce (G := G) s).adjEigenvalues_le i

/-- Lower Cauchy interlacing inequality for the induced subgraph `G.induce s`:
`G.adjEigenvalues ⟨|V| - |s| + i.1, ...⟩ ≤ (G.induce s).adjEigenvalues i`. -/
theorem le_induce_adjEigenvalues {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (s : Set V) [Fintype s]
    [DecidableRel (G.induce s).Adj] (i : Fin (Fintype.card s)) :
    G.adjEigenvalues
        ⟨Fintype.card V - Fintype.card s + i.val, by
          have := (Embedding.induce (G := G) s).card_le; omega⟩ ≤
      (G.induce s).adjEigenvalues i := by
  have h := (Embedding.induce (G := G) s).le_adjEigenvalues i
  have hidx : Fin.cast (Nat.add_sub_of_le (Fintype.card_le_of_injective _
      (Embedding.induce (G := G) s).injective))
      (i.addNat (Fintype.card V - Fintype.card s)) =
      ⟨Fintype.card V - Fintype.card s + i.val, by
        have := (Embedding.induce (G := G) s).card_le; omega⟩ := by
    ext; simp [Nat.add_comm]
  rwa [hidx] at h

end SubgraphInterlacing

/-! ### 4. Courant–Fischer Integer Diagonal-Dominance Eigenvalue Certification -/

section DiagDominanceCertification

private lemma neg_abs_mul_sq_add_sq_le_two_mul (q a b : ℝ) :
    -|q| * (a ^ 2 + b ^ 2) ≤ 2 * (q * (a * b)) := by
  rcases le_total 0 q with hq | hq
  · rw [abs_of_nonneg hq]
    nlinarith [sq_nonneg (a + b)]
  · rw [abs_of_nonpos hq]
    nlinarith [sq_nonneg (a - b)]

private lemma dotProduct_mulVec_pos_of_symm_diag_dominant {r : ℕ} {Q : Matrix (Fin r) (Fin r) ℝ}
    (hQ : Q.IsSymm) (hdom : ∀ i : Fin r, ∑ j ∈ Finset.univ.erase i, |Q i j| < Q i i)
    {x : Fin r → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (Q *ᵥ x) := by
  have hQpos : ∀ i : Fin r, 0 < Q i i := fun i ↦
    lt_of_le_of_lt (Finset.sum_nonneg fun j _ ↦ abs_nonneg (Q i j)) (hdom i)
  have hrow : ∀ i : Fin r,
      2 * (Q i i * x i ^ 2) - ∑ j ∈ Finset.univ.erase i, |Q i j| * (x i ^ 2 + x j ^ 2) ≤
        2 * (x i * (Q *ᵥ x) i) := fun i ↦ by
    have hsplit : x i * (Q *ᵥ x) i =
        Q i i * x i ^ 2 + ∑ j ∈ Finset.univ.erase i, Q i j * (x i * x j) := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        ring
    rw [hsplit, mul_add, Finset.mul_sum]
    have hsum_le :
        -(∑ j ∈ Finset.univ.erase i, |Q i j| * (x i ^ 2 + x j ^ 2)) ≤
          ∑ j ∈ Finset.univ.erase i, 2 * (Q i j * (x i * x j)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      simpa only [neg_mul] using neg_abs_mul_sq_add_sq_le_two_mul (Q i j) (x i) (x j)
    linarith
  have herase : ∀ i : Fin r,
      (∑ j ∈ Finset.univ.erase i, |Q i j| * (x i ^ 2 + x j ^ 2)) =
        (∑ j : Fin r, |Q i j| * (x i ^ 2 + x j ^ 2)) - 2 * (Q i i * x i ^ 2) := fun i ↦ by
    have h := Finset.add_sum_erase Finset.univ
      (fun j ↦ |Q i j| * (x i ^ 2 + x j ^ 2)) (Finset.mem_univ i)
    have hii : |Q i i| * (x i ^ 2 + x i ^ 2) = 2 * (Q i i * x i ^ 2) := by
      rw [abs_of_pos (hQpos i)]
      ring
    linarith
  have hdouble :
      (∑ i : Fin r, ∑ j : Fin r, |Q i j| * (x i ^ 2 + x j ^ 2)) =
        2 * ∑ i : Fin r, (∑ j : Fin r, |Q i j|) * x i ^ 2 := by
    have h1 : (∑ i : Fin r, ∑ j : Fin r, |Q i j| * (x i ^ 2 + x j ^ 2)) =
        (∑ i : Fin r, (∑ j : Fin r, |Q i j|) * x i ^ 2) +
          ∑ i : Fin r, ∑ j : Fin r, |Q i j| * x j ^ 2 := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    have h2 : (∑ i : Fin r, ∑ j : Fin r, |Q i j| * x j ^ 2) =
        ∑ j : Fin r, (∑ i : Fin r, |Q j i|) * x j ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hij : Q i j = Q j i := by simpa [Matrix.transpose_apply] using congrFun₂ hQ j i
      rw [hij]
    linarith
  have htot :
      2 * (∑ i : Fin r, (Q i i - ∑ j ∈ Finset.univ.erase i, |Q i j|) * x i ^ 2) ≤
        2 * (x ⬝ᵥ (Q *ᵥ x)) := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hrow i
    simp_rw [herase] at hsum
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hdouble] at hsum
    have hlhs :
        (∑ i : Fin r, 2 * (Q i i * x i ^ 2)) -
            (2 * ∑ i : Fin r, (∑ j : Fin r, |Q i j|) * x i ^ 2 -
              ∑ i : Fin r, 2 * (Q i i * x i ^ 2)) =
          2 * ∑ i : Fin r, (Q i i - ∑ j ∈ Finset.univ.erase i, |Q i j|) * x i ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, ← sub_add, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfull := Finset.add_sum_erase Finset.univ (fun j ↦ |Q i j|) (Finset.mem_univ i)
      rw [abs_of_pos (hQpos i)] at hfull
      nlinarith
    have hrhs : (∑ i : Fin r, 2 * (x i * (Q *ᵥ x) i)) = 2 * (x ⬝ᵥ (Q *ᵥ x)) := by
      rw [dotProduct, Finset.mul_sum]
    linarith
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hpos_sum :
      0 < ∑ i : Fin r, (Q i i - ∑ j ∈ Finset.univ.erase i, |Q i j|) * x i ^ 2 := by
    refine Finset.sum_pos' (fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hdom i).le) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀,
        mul_pos (sub_pos.mpr (hdom i₀)) (sq_pos_of_ne_zero hi₀)⟩
  linarith

private lemma le_eigenvalues₀_of_int_diag_dominant {V : Type*} [Fintype V] [DecidableEq V]
    {A : Matrix V V ℤ} (hA : (A.map (Int.castRingHom ℝ)).IsHermitian)
    {r : ℕ} (hr : 0 < r) (hrk : r ≤ Fintype.card V)
    {scale : ℤ} (hscale : 0 < scale) (bound : ℤ) (W : Matrix V (Fin r) ℤ)
    (hdom :
      let Q : Matrix (Fin r) (Fin r) ℤ :=
        W.transpose * (scale • A - bound • (1 : Matrix V V ℤ)) * W
      ∀ i : Fin r, ∑ j ∈ Finset.univ.erase i, |Q i j| < Q i i) :
    (bound : ℝ) / (scale : ℝ) ≤ hA.eigenvalues₀ ⟨r - 1, by omega⟩ := by
  set AR : Matrix V V ℝ := A.map (Int.castRingHom ℝ)
  set WR : Matrix V (Fin r) ℝ := W.map (Int.castRingHom ℝ)
  set QZ : Matrix (Fin r) (Fin r) ℤ :=
    W.transpose * (scale • A - bound • (1 : Matrix V V ℤ)) * W
  set QR : Matrix (Fin r) (Fin r) ℝ := QZ.map (Int.castRingHom ℝ)
  have hAsymm : AR.IsSymm := Matrix.isHermitian_iff_isSymm.mp hA
  have hQR_eq : QR = WR.transpose * ((scale : ℝ) • AR - (bound : ℝ) • (1 : Matrix V V ℝ)) * WR := by
    ext i j
    simp only [QR, QZ, WR, AR, Matrix.map_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Int.coe_castRingHom]
    push_cast
    congr 1
  have hQR_symm : QR.IsSymm := by
    rw [hQR_eq, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_transpose, Matrix.transpose_sub, Matrix.transpose_smul,
      Matrix.transpose_smul, Matrix.transpose_one, hAsymm.eq, Matrix.mul_assoc]
  have hQR_dom : ∀ i : Fin r, ∑ j ∈ Finset.univ.erase i, |QR i j| < QR i i := fun i ↦ by
    have hi : ∑ j ∈ Finset.univ.erase i, |QZ i j| < QZ i i := hdom i
    have hcast : ((∑ j ∈ Finset.univ.erase i, |QZ i j| : ℤ) : ℝ) < (QZ i i : ℝ) := by
      exact_mod_cast hi
    simpa only [QR, Matrix.map_apply, Int.coe_castRingHom, Int.cast_sum, Int.cast_abs] using hcast
  have hquad : ∀ x : Fin r → ℝ, x ≠ 0 →
      0 < (scale : ℝ) * ((WR *ᵥ x) ⬝ᵥ (AR *ᵥ (WR *ᵥ x))) -
        (bound : ℝ) * ((WR *ᵥ x) ⬝ᵥ (WR *ᵥ x)) := by
    intro x hx
    have hpos := dotProduct_mulVec_pos_of_symm_diag_dominant hQR_symm hQR_dom hx
    have hid : x ⬝ᵥ (QR *ᵥ x) =
        (scale : ℝ) * ((WR *ᵥ x) ⬝ᵥ (AR *ᵥ (WR *ᵥ x))) -
          (bound : ℝ) * ((WR *ᵥ x) ⬝ᵥ (WR *ᵥ x)) := by
      rw [hQR_eq, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
        Matrix.vecMul_transpose, ← Matrix.mulVec_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul,
        smul_eq_mul, smul_eq_mul]
    linarith
  have hinj : Function.Injective WR.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    by_contra hx0
    have hWx : WR *ᵥ x = 0 := LinearMap.mem_ker.mp hx
    have hpos := hquad x hx0
    simp [hWx] at hpos
  set F : Submodule ℝ (V → ℝ) := LinearMap.range WR.mulVecLin
  have hFdim : Module.finrank ℝ F = r := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have hscale_pos : (0 : ℝ) < (scale : ℝ) := by exact_mod_cast hscale
  let x₀ : Fin r → ℝ := Pi.single ⟨0, hr⟩ 1
  have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
    have := congrFun h0 ⟨0, hr⟩
    simp [x₀] at this
  have hy₀_mem : WR *ᵥ x₀ ∈ F := ⟨x₀, rfl⟩
  have hy₀_ne : WR *ᵥ x₀ ≠ 0 := fun h0 ↦ hx₀_ne (hinj (by simpa using h0))
  have hFinf :
      (bound : ℝ) / (scale : ℝ) ≤ Matrix.subspaceInfNonZero (Matrix.rayleighQuotient AR) F := by
    rw [Matrix.subspaceInfNonZero_def]
    refine le_csInf ⟨_, WR *ᵥ x₀, hy₀_mem, hy₀_ne, rfl⟩ ?_
    rintro _ ⟨y, ⟨x, rfl⟩, hy0, rfl⟩
    have hx0 : x ≠ 0 := fun h0 ↦ hy0 (by simp [h0])
    have hy0' : WR *ᵥ x ≠ 0 := by simpa using hy0
    change (bound : ℝ) / (scale : ℝ) ≤ Matrix.rayleighQuotient AR (WR *ᵥ x)
    rw [Matrix.le_rayleighQuotient_iff hy0']
    have hpos := hquad x hx0
    rw [div_mul_eq_mul_div, div_le_iff₀ hscale_pos]
    linarith
  have : Nonempty V := Fintype.card_pos_iff.mp (lt_of_lt_of_le hr hrk)
  have hbdd : BddAbove {t : ℝ | ∃ G' : Submodule ℝ (V → ℝ),
      Module.finrank ℝ G' = r ∧ Matrix.subspaceInfNonZero (Matrix.rayleighQuotient AR) G' = t} := by
    refine ⟨hA.eigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩, ?_⟩
    rintro _ ⟨G', hG'dim, rfl⟩
    have hG'ne : G' ≠ ⊥ := fun hbot ↦ by
      rw [hbot, finrank_bot] at hG'dim
      omega
    obtain ⟨z, hzG', hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hG'ne
    calc Matrix.subspaceInfNonZero (Matrix.rayleighQuotient AR) G'
        ≤ Matrix.rayleighQuotient AR z :=
          csInf_le (hA.bddBelow_rayleighQuotient G') ⟨z, hzG', hz0, rfl⟩
      _ ≤ hA.eigenvaluesInc ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩ :=
          hA.rayleighQuotient_le_eigenvaluesInc_last hz0
  set idx : Fin (Fintype.card V) := ⟨r - 1, by omega⟩
  have hcf := hA.eigenvaluesInc_eq_maxMinFunctional idx.rev
  have hdim : Fintype.card V - idx.rev.val = r := by
    simp only [Fin.val_rev, idx]
    omega
  rw [Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀, hdim] at hcf
  rw [hcf, Matrix.maxMinFunctional_def]
  exact hFinf.trans (le_csSup hbdd ⟨F, hFdim, rfl⟩)

/-- **Courant–Fischer integer diagonal-dominance lower certification**: if `W` is a `V × Fin r`
integer test matrix such that `Q = Wᵀ * (scale • A(G) - bound • I) * W` is strictly diagonally
dominant (`∑_{j ≠ i} |Q_{i,j}| < Q_{i,i}` for each `i`), then `bound / scale ≤ λ_{r - 1}(G)`. -/
theorem le_adjEigenvalues_of_int_diag_dominant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r) (hrk : r ≤ Fintype.card V)
    {scale : ℤ} (hscale : 0 < scale) (bound : ℤ) (W : Matrix V (Fin r) ℤ)
    (hdom :
      let Q : Matrix (Fin r) (Fin r) ℤ :=
        W.transpose * (scale • G.adjMatrix ℤ - bound • (1 : Matrix V V ℤ)) * W
      ∀ i : Fin r, ∑ j ∈ Finset.univ.erase i, |Q i j| < Q i i) :
    (bound : ℝ) / (scale : ℝ) ≤ G.adjEigenvalues ⟨r - 1, by omega⟩ := by
  have hmap : (G.adjMatrix ℤ).map (Int.castRingHom ℝ) = G.adjMatrix ℝ := by
    ext u v
    simp only [Matrix.map_apply, adjMatrix_apply]
    split_ifs <;> simp
  have hH : ((G.adjMatrix ℤ).map (Int.castRingHom ℝ)).IsHermitian := by
    rw [hmap]
    exact G.isHermitian_adjMatrix_real
  have hle := le_eigenvalues₀_of_int_diag_dominant hH hr hrk hscale bound W hdom
  have heq : hH.eigenvalues₀ = G.adjEigenvalues := by
    rw [adjEigenvalues_def]
    congr 1
  rwa [heq] at hle

/-- **Courant–Fischer integer diagonal-dominance upper certification**: if `W` is a `V × Fin r`
integer test matrix such that `Q = Wᵀ * (-(scale • A(G)) + bound • I) * W` is strictly diagonally
dominant (`∑_{j ≠ i} |Q_{i,j}| < Q_{i,i}` for each `i`), then `λ_{|V| - r}(G) ≤ bound / scale`. -/
theorem adjEigenvalues_le_of_int_diag_dominant {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 0 < r) (hrk : r ≤ Fintype.card V)
    {scale : ℤ} (hscale : 0 < scale) (bound : ℤ) (W : Matrix V (Fin r) ℤ)
    (hdom :
      let Q : Matrix (Fin r) (Fin r) ℤ :=
        W.transpose * (-(scale • G.adjMatrix ℤ) + bound • (1 : Matrix V V ℤ)) * W
      ∀ i : Fin r, ∑ j ∈ Finset.univ.erase i, |Q i j| < Q i i) :
    G.adjEigenvalues ⟨Fintype.card V - r, by omega⟩ ≤ (bound : ℝ) / (scale : ℝ) := by
  have hmap : (-G.adjMatrix ℤ).map (Int.castRingHom ℝ) = -G.adjMatrix ℝ := by
    ext u v
    simp only [Matrix.map_apply, Matrix.neg_apply, adjMatrix_apply]
    split_ifs <;> simp
  have hH : ((-G.adjMatrix ℤ).map (Int.castRingHom ℝ)).IsHermitian := by
    rw [hmap]
    exact G.isHermitian_adjMatrix_real.neg
  have hQeq :
      scale • (-G.adjMatrix ℤ) - (-bound) • (1 : Matrix V V ℤ) =
        -(scale • G.adjMatrix ℤ) + bound • (1 : Matrix V V ℤ) := by
    ext u v
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hdom' :
      let Q : Matrix (Fin r) (Fin r) ℤ :=
        W.transpose * (scale • (-G.adjMatrix ℤ) - (-bound) • (1 : Matrix V V ℤ)) * W
      ∀ i : Fin r, ∑ j ∈ Finset.univ.erase i, |Q i j| < Q i i := by
    simpa only [hQeq] using hdom
  have hle := le_eigenvalues₀_of_int_diag_dominant hH hr hrk hscale (-bound) W hdom'
  have hneg_eig :
      hH.eigenvalues₀ ⟨r - 1, by omega⟩ =
        -G.adjEigenvalues ⟨Fintype.card V - r, by omega⟩ := by
    have hcongr : hH.eigenvaluesInc = G.isHermitian_adjMatrix_real.neg.eigenvaluesInc :=
      Matrix.IsHermitian.eigenvaluesInc_congr hmap _ _
    rw [← Matrix.IsHermitian.eigenvaluesInc_rev_eq_eigenvalues₀, hcongr,
      G.isHermitian_adjMatrix_real.eigenvaluesInc_neg, Fin.rev_rev,
      Matrix.IsHermitian.eigenvaluesInc_def, ← adjEigenvalues_def]
    congr 2
    ext
    simp only [Fin.val_rev]
    omega
  rw [hneg_eig, Int.cast_neg, neg_div] at hle
  linarith

end DiagDominanceCertification

/-! ### 5. Bollobás–Nikiforov Conjecture and Concrete Benchmarks -/

section BollobasNikiforov

/-- **Bollobás–Nikiforov Conjecture** (Bollobás & Nikiforov, *J. Combin. Theory Ser. B* 97 (2007),
859–865, Conjecture 1): for every `K_{r+1}`-free simple graph `G` on `n ≥ r + 1` vertices
(`r ≥ 1`), the sum of squares of its two largest adjacency eigenvalues satisfies
`λ_1(G)^2 + λ_2(G)^2 ≤ 2 * (1 - 1 / r) * |E(G)|`. -/
def BollobasNikiforovCliqueFreeConjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) (hr : 1 ≤ r) (hn : r + 1 ≤ n),
    G.CliqueFree (r + 1) →
      G.adjEigenvalues ⟨0, by rw [Fintype.card_fin]; omega⟩ ^ 2 +
          G.adjEigenvalues ⟨1, by rw [Fintype.card_fin]; omega⟩ ^ 2 ≤
        2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ)

/-- Definitional equality for `SimpleGraph.BollobasNikiforovCliqueFreeConjecture`. -/
theorem bollobasNikiforovCliqueFreeConjecture_def :
    BollobasNikiforovCliqueFreeConjecture =
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) (hr : 1 ≤ r)
        (hn : r + 1 ≤ n),
        G.CliqueFree (r + 1) →
          G.adjEigenvalues ⟨0, by rw [Fintype.card_fin]; omega⟩ ^ 2 +
              G.adjEigenvalues ⟨1, by rw [Fintype.card_fin]; omega⟩ ^ 2 ≤
            2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) := by
  rfl

/-- Unfolding equivalence for `SimpleGraph.BollobasNikiforovCliqueFreeConjecture`. -/
@[simp, grind =]
theorem bollobasNikiforovCliqueFreeConjecture_iff :
    BollobasNikiforovCliqueFreeConjecture ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (r : ℕ) (hr : 1 ≤ r)
        (hn : r + 1 ≤ n),
        G.CliqueFree (r + 1) →
          G.adjEigenvalues ⟨0, by rw [Fintype.card_fin]; omega⟩ ^ 2 +
              G.adjEigenvalues ⟨1, by rw [Fintype.card_fin]; omega⟩ ^ 2 ≤
            2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) := by
  rfl

/-- Universe-polymorphic transfer of `SimpleGraph.BollobasNikiforovCliqueFreeConjecture` to
arbitrary finite vertex types `V`. -/
theorem BollobasNikiforovCliqueFreeConjecture.adjEigenvalues_zero_sq_add_one_sq_le
    (hBN : BollobasNikiforovCliqueFreeConjecture) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : ℕ} (hr : 1 ≤ r) (hn : r + 1 ≤ Fintype.card V)
    (hcf : G.CliqueFree (r + 1)) :
    G.adjEigenvalues ⟨0, by omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by omega⟩ ^ 2 ≤
      2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) := by
  set n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  let G' : SimpleGraph (Fin n) := G.comap e.symm
  let : DecidableRel G'.Adj := fun x y ↦
    decidable_of_iff (G.Adj (e.symm x) (e.symm y)) (by simp [G'])
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro u v
        simp [G', comap_adj] }
  have hcf' : G'.CliqueFree (r + 1) := by
    intro s hs
    refine hcf (s.map e.symm.toEmbedding) ⟨?_, by simp [hs.card_eq]⟩
    intro u hu v hv huv
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg _ h)
    simpa [G'] using hs.isClique hx hy hxy
  have heig := iso.adjEigenvalues_eq
  have h0 : G.adjEigenvalues ⟨0, by omega⟩ =
      G'.adjEigenvalues ⟨0, by rw [Fintype.card_fin]; omega⟩ := by
    refine (congrFun heig ⟨0, by omega⟩).trans (congrArg G'.adjEigenvalues ?_)
    ext; simp
  have h1 : G.adjEigenvalues ⟨1, by omega⟩ =
      G'.adjEigenvalues ⟨1, by rw [Fintype.card_fin]; omega⟩ := by
    refine (congrFun heig ⟨1, by omega⟩).trans (congrArg G'.adjEigenvalues ?_)
    ext; simp
  have hedge : (G.edgeFinset.card : ℝ) = (G'.edgeFinset.card : ℝ) := by
    have hsqG := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
    have hsqG' := G'.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
    have hsum :
        (∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2) =
          ∑ j : Fin (Fintype.card (Fin n)), G'.adjEigenvalues j ^ 2 := by
      refine Fintype.sum_equiv (finCongr (Fintype.card_congr iso.toEquiv)) _ _ fun i ↦ ?_
      have hi := congrFun heig i
      simpa [Function.comp_apply] using congrArg (· ^ 2) hi
    linarith
  rw [h0, h1, hedge]
  exact bollobasNikiforovCliqueFreeConjecture_iff.mp hBN n G' r hr hn hcf'

/-- Universe-polymorphic equivalence between `SimpleGraph.BollobasNikiforovCliqueFreeConjecture`
and its formulation over arbitrary finite vertex types `V : Type u`. -/
theorem bollobasNikiforovCliqueFreeConjecture_iff_forall_fintype.{u} :
    BollobasNikiforovCliqueFreeConjecture ↔
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
        (r : ℕ) (hr : 1 ≤ r) (hn : r + 1 ≤ Fintype.card V),
        G.CliqueFree (r + 1) →
          G.adjEigenvalues ⟨0, by omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by omega⟩ ^ 2 ≤
            2 * (1 - 1 / (r : ℝ)) * (G.edgeFinset.card : ℝ) := by
  refine ⟨fun hBN V _ _ G _ r hr hn hcf ↦
    hBN.adjEigenvalues_zero_sq_add_one_sq_le G hr hn hcf, fun h ↦ ?_⟩
  rw [bollobasNikiforovCliqueFreeConjecture_iff]
  intro n G _ r hr hn hcf
  let G' : SimpleGraph (ULift.{u} (Fin n)) := G.comap Equiv.ulift
  let : DecidableRel G'.Adj := fun x y ↦
    decidable_of_iff (G.Adj (Equiv.ulift x) (Equiv.ulift y)) (by simp [G'])
  let iso : G ≃g G' :=
    { toEquiv := Equiv.ulift.symm
      map_rel_iff' := by intro u v; simp [G', comap_adj] }
  have hcard : Fintype.card (ULift.{u} (Fin n)) = n := by
    rw [Fintype.card_ulift, Fintype.card_fin]
  have hcf' : G'.CliqueFree (r + 1) := by
    intro s hs
    refine hcf (s.map Equiv.ulift.toEmbedding) ⟨?_, by simp [hs.card_eq]⟩
    intro u hu v hv huv
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hu) with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp (Finset.mem_coe.mp hv) with ⟨y, hy, rfl⟩
    have hxy : x ≠ y := fun h ↦ huv (congrArg _ h)
    simpa [G'] using hs.isClique hx hy hxy
  have hbound := h (ULift.{u} (Fin n)) G' r hr (by omega) hcf'
  have heig := iso.adjEigenvalues_eq
  have h0 : G.adjEigenvalues ⟨0, by rw [Fintype.card_fin]; omega⟩ =
      G'.adjEigenvalues ⟨0, by omega⟩ := by
    refine (congrFun heig ⟨0, by rw [Fintype.card_fin]; omega⟩).trans
      (congrArg G'.adjEigenvalues ?_)
    ext; simp
  have h1 : G.adjEigenvalues ⟨1, by rw [Fintype.card_fin]; omega⟩ =
      G'.adjEigenvalues ⟨1, by omega⟩ := by
    refine (congrFun heig ⟨1, by rw [Fintype.card_fin]; omega⟩).trans
      (congrArg G'.adjEigenvalues ?_)
    ext; simp
  have hedge : (G.edgeFinset.card : ℝ) = (G'.edgeFinset.card : ℝ) := by
    have hsqG := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
    have hsqG' := G'.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
    have hsum :
        (∑ i : Fin (Fintype.card (Fin n)), G.adjEigenvalues i ^ 2) =
          ∑ j : Fin (Fintype.card (ULift.{u} (Fin n))), G'.adjEigenvalues j ^ 2 := by
      refine Fintype.sum_equiv (finCongr (Fintype.card_congr iso.toEquiv)) _ _ fun i ↦ ?_
      exact congrArg (· ^ 2) (congrFun heig i)
    linarith
  rwa [h0, h1, hedge]

/-- Unconditional `r = 1` base case of the Bollobás–Nikiforov inequality: if `G` is `K_2`-free on
at least two vertices, then `G` is edgeless and `λ_1(G)^2 + λ_2(G)^2 = 0`. -/
theorem CliqueFree.adjEigenvalues_zero_sq_add_one_sq_eq_zero_of_cliqueFree_two
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hcf : G.CliqueFree 2) :
    G.adjEigenvalues ⟨0, by omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by omega⟩ ^ 2 = 0 := by
  have hempty : G.edgeFinset = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    rw [mem_edgeFinset] at he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at he
      exact hcf {u, v} ⟨by simp [isClique_iff, Set.Pairwise, he, he.symm],
        Finset.card_pair he.ne⟩
  have hsum := G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
  rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero] at hsum
  have h0 : G.adjEigenvalues ⟨0, by omega⟩ ^ 2 ≤ 0 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ _)
  have h1 : G.adjEigenvalues ⟨1, by omega⟩ ^ 2 ≤ 0 := by
    rw [← hsum]
    exact Finset.single_le_sum (fun i _ ↦ sq_nonneg _) (Finset.mem_univ _)
  linarith [sq_nonneg (G.adjEigenvalues ⟨0, by omega⟩),
    sq_nonneg (G.adjEigenvalues ⟨1, by omega⟩)]

/-- Unconditional `r = 1` Bollobás–Nikiforov inequality for `K_2`-free graphs on `≥ 2` vertices. -/
theorem CliqueFree.adjEigenvalues_zero_sq_add_one_sq_le_of_cliqueFree_two
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (hcf : G.CliqueFree 2) :
    G.adjEigenvalues ⟨0, by omega⟩ ^ 2 + G.adjEigenvalues ⟨1, by omega⟩ ^ 2 ≤
      2 * (1 - 1 / (1 : ℝ)) * (G.edgeFinset.card : ℝ) := by
  rw [hcf.adjEigenvalues_zero_sq_add_one_sq_eq_zero_of_cliqueFree_two hn]
  norm_num

/-- Hypothesis-sharpness counterexample for `r + 1 ≤ n` in
`SimpleGraph.BollobasNikiforovCliqueFreeConjecture`: on `K_2 = completeGraph (Fin 2)` with `r = 2`
(`n = 2 < 3 = r + 1`), `K_2` is triangle-free (`CliqueFree 3`), yet
`λ_1(K_2)^2 + λ_2(K_2)^2 = 2 > 1 = 2 * (1 - 1 / 2) * |E(K_2)|`. -/
theorem not_adjEigenvalues_zero_sq_add_one_sq_le_completeGraph_fin_two :
    (completeGraph (Fin 2)).CliqueFree 3 ∧
      ¬ ((completeGraph (Fin 2)).adjEigenvalues ⟨0, by simp⟩ ^ 2 +
          (completeGraph (Fin 2)).adjEigenvalues ⟨1, by simp⟩ ^ 2 ≤
        2 * (1 - 1 / (2 : ℝ)) * ((completeGraph (Fin 2)).edgeFinset.card : ℝ)) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    have hcard := Finset.card_le_univ s
    have hs3 := hs.card_eq
    simp only [Fintype.card_fin] at hcard
    omega
  · have hsum := (completeGraph (Fin 2)).sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset
    have hedge : (completeGraph (Fin 2)).edgeFinset.card = 1 := by decide
    have hfin : (∑ i : Fin (Fintype.card (Fin 2)),
        (completeGraph (Fin 2)).adjEigenvalues i ^ 2) =
        (completeGraph (Fin 2)).adjEigenvalues ⟨0, by simp⟩ ^ 2 +
          (completeGraph (Fin 2)).adjEigenvalues ⟨1, by simp⟩ ^ 2 := by
      have hcard : Fintype.card (Fin 2) = 2 := Fintype.card_fin 2
      rw [← Fin.sum_congr' _ hcard.symm, Fin.sum_univ_two]
      rfl
    rw [hfin, hedge, Nat.cast_one] at hsum
    rw [hedge, Nat.cast_one, hsum]
    norm_num

/-- Concrete Ning–Zhai benchmark on `completeGraph (Fin 3)` (`K_3`): `t(K_3) = 1`, `ρ(K_3) = 2`,
`|E(K_3)| = 3`, and the Ning–Zhai formula evaluates to `1`. -/
theorem ningZhai_completeGraph_fin_three :
    (completeGraph (Fin 3)).triangleCount = 1 ∧
      (1 / 6 : ℝ) *
        (∑ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
          ((completeGraph (Fin 3)).adjSpectralRadius +
            (completeGraph (Fin 3)).adjEigenvalues i) *
            ((completeGraph (Fin 3)).adjEigenvalues i) ^ 2) +
        (1 / 3 : ℝ) * ((completeGraph (Fin 3)).adjSpectralRadius ^ 2 -
          ((completeGraph (Fin 3)).edgeFinset.card : ℝ)) *
          (completeGraph (Fin 3)).adjSpectralRadius = 1 := by
  refine ⟨triangleCount_completeGraph_fin_three, ?_⟩
  rw [← (completeGraph (Fin 3)).triangleCount_eq_ningZhai,
    triangleCount_completeGraph_fin_three, Nat.cast_one]

/-- Concrete Ning–Zhai benchmark on `cycleGraph 5` (`C_5`): `t(C_5) = 0` and the Ning–Zhai
spectral sum cancels the negative edge-excess term `2 * (ρ(C_5)^2 - |E(C_5)|) * ρ(C_5)`. -/
theorem ningZhai_cycleGraph_five :
    (cycleGraph 5).triangleCount = 0 ∧
      (∑ i ∈ Finset.univ.erase ⟨0, Fintype.card_pos⟩,
        ((cycleGraph 5).adjSpectralRadius + (cycleGraph 5).adjEigenvalues i) *
          ((cycleGraph 5).adjEigenvalues i) ^ 2) +
        2 * ((cycleGraph 5).adjSpectralRadius ^ 2 - ((cycleGraph 5).edgeFinset.card : ℝ)) *
          (cycleGraph 5).adjSpectralRadius = 0 := by
  have ht : (cycleGraph 5).triangleCount = 0 := triangleCount_cycleGraph_five
  have hcf : (cycleGraph 5).CliqueFree 3 := ((cycleGraph 5).triangleCount_eq_zero_iff).mp ht
  exact ⟨ht, hcf.sum_adjSpectralRadius_add_adjEigenvalues_mul_sq_eq⟩

/-- Concrete Courant–Fischer integer diagonal-dominance benchmark bracketing the second eigenvalue
`λ_1(C_5) = (√5 - 1) / 2 ≈ 0.618` of `cycleGraph 5` inside `[3 / 5, 2 / 3]` via pure integer
arithmetic. -/
theorem adjEigenvalues_one_cycleGraph_five_bounds :
    (3 : ℝ) / 5 ≤ (cycleGraph 5).adjEigenvalues ⟨1, by simp⟩ ∧
      (cycleGraph 5).adjEigenvalues ⟨1, by simp⟩ ≤ (2 : ℝ) / 3 := by
  refine ⟨?_, ?_⟩
  · let Wlo : Matrix (Fin 5) (Fin 2) ℤ := Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 1 | 0, 1 => 4
      | 1, 0 => 1 | 1, 1 => 1
      | 2, 0 => 1 | 2, 1 => -3
      | 3, 0 => 1 | 3, 1 => -3
      | _, 0 => 1 | _, _ => 1
    simpa using le_adjEigenvalues_of_int_diag_dominant (cycleGraph 5) (r := 2) (by decide)
      (by simp) (scale := 5) (by decide) 3 Wlo (by decide)
  · let Whi : Matrix (Fin 5) (Fin 4) ℤ := Matrix.of fun i j ↦
      match i.val, j.val with
      | 0, 0 => 24 | 0, 1 => 0  | 0, 2 => 8  | 0, _ => 0
      | 1, 0 => 6  | 1, 1 => 9  | 1, 2 => -7 | 1, _ => 2
      | 2, 0 => -18 | 2, 1 => 6 | 2, 2 => 3  | 2, _ => -3
      | 3, 0 => -18 | 3, 1 => -6 | 3, 2 => 3 | 3, _ => 3
      | _, 0 => 6  | _, 1 => -9 | _, 2 => -7 | _, _ => -2
    have hidx : (⟨Fintype.card (Fin 5) - 4, by simp⟩ : Fin (Fintype.card (Fin 5))) =
        ⟨1, by simp⟩ := by
      ext; simp
    rw [← hidx]
    simpa using adjEigenvalues_le_of_int_diag_dominant (cycleGraph 5) (r := 4) (by decide)
      (by simp) (scale := 3) (by decide) 2 Whi (by decide)

end BollobasNikiforov

end SimpleGraph
