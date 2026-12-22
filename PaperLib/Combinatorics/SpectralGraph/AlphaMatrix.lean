/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.ConvexAdjRadius
public import PaperLib.Combinatorics.SpectralGraph.ProductMatrix

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Convex Adjacency Spectral Radius: Quadratic Forms, Monotonicity, and Join Bounds

This module extends the canonical convex adjacency matrix `SimpleGraph.convexAdjMatrix`
($A_\alpha(G) = \alpha D(G) + (1 - \alpha) A(G)$) and its real spectral radius
`SimpleGraph.convexAdjSpectralRadius` ($\lambda_\alpha(G)$) with Perron–Frobenius eigenvector
wrappers directly stated in terms of `convexAdjSpectralRadius`, regular-graph evaluations,
exact quadratic-form and second-order eigenvector identities, subgraph monotonicity and
Nikiforov's general bounds, asymptotic lower bounds for $K_k \vee \overline{K_{n-k}}$, and
concrete `[Nontrivial]` and sharpness witnesses.

## Main declarations

- **Decidability congruence, Perron–Frobenius wrappers, and regular graphs**:
  `convexAdjSpectralRadius_congr_decidable`,
  `exists_unit_nonneg_eigenvector_convexAdjSpectralRadius`,
  `Connected.eq_convexAdjSpectralRadius_of_nonneg_mulVec_eq_smul`,
  `Connected.exists_pos_unit_eigenvector_convexAdjSpectralRadius`,
  `IsRegularOfDegree.convexAdjSpectralRadius_eq`, `convexAdjSpectralRadius_top`.
- **Quadratic forms and second-order eigenvector identity**:
  `dotProduct_convexAdjMatrix_mulVec_eq_sum`,
  `dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset`,
  `dotProduct_convexAdjMatrix_sub_mulVec_self`, `convexAdjMatrix_mulVec_sq_apply`.
- **Monotonicity, edge perturbation, and Nikiforov bounds**:
  `convexAdjSpectralRadius_mono`, `Connected.convexAdjSpectralRadius_eq_iff_eq_of_le_right`,
  `Connected.convexAdjSpectralRadius_eq_iff_eq_of_le_left`,
  `Connected.convexAdjSpectralRadius_lt_of_lt_right`,
  `Connected.convexAdjSpectralRadius_lt_of_lt_left`,
  `convexAdjSpectralRadius_lt_of_quad_sub_pos`,
  `alpha_mul_maxDegree_le_convexAdjSpectralRadius`,
  `convexAdjSpectralRadius_le_alpha_mul_maxDegree_add`,
  `convexAdjSpectralRadius_le_maxDegree`.
- **Join lower bounds and witnesses**:
  `le_convexAdjSpectralRadius_join_top_bot_of_mul_le`,
  `alpha_mul_sub_one_le_convexAdjSpectralRadius_join_top_bot`,
  `le_convexAdjSpectralRadius_join_top_bot_of_le_mul`,
  `exists_le_convexAdjSpectralRadius_join_top_bot`,
  `exists_sub_alpha_le_convexAdjSpectralRadius_join_top_bot`,
  `convexAdjSpectralRadius_top_fin_two_half`,
  `convexAdjSpectralRadius_pathGraph_three_lt_completeGraph_fin_three`,
  `convexAdjSpectralRadius_pathGraph_three_half`,
  `convexAdjSpectralRadius_completeGraph_fin_three`,
  `convexAdjSpectralRadius_pathGraph_three_one_eq_completeGraph_fin_three_one`,
  `join_top_bot_fin_one_fin_hundred_half_witness`.

## References

* John Byrne, Dheer Noal Desai, Michael Tait, *A general theorem in spectral extremal graph
  theory*, arXiv:2401.07266 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal ENNReal Matrix

namespace SimpleGraph

/-! ### 1. Decidability Congruence, Perron–Frobenius Wrappers, and Regular Graphs -/

section PerronFrobeniusAndRegular

variable {V : Type*} [Fintype V]

/-- `SimpleGraph.convexAdjSpectralRadius` is independent of both `DecidableEq V` and
`DecidableRel G.Adj`. -/
theorem convexAdjSpectralRadius_congr_decidable {G : SimpleGraph V}
    (d₁ d₂ : DecidableEq V) (r₁ r₂ : DecidableRel G.Adj) (α : ℝ) :
    @convexAdjSpectralRadius V _ d₁ G r₁ α = @convexAdjSpectralRadius V _ d₂ G r₂ α := by
  have hd : d₁ = d₂ := Subsingleton.elim d₁ d₂
  have hr : r₁ = r₂ := funext₂ fun _ _ ↦ Subsingleton.elim _ _
  subst hd hr; rfl

variable [DecidableEq V]

/-- Every finite simple graph on a nonempty vertex type admits, for `0 ≤ α` and `α ≤ 1`, a
nonnegative unit eigenvector for `G.convexAdjSpectralRadius α`. -/
theorem exists_unit_nonneg_eigenvector_convexAdjSpectralRadius [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ v : V → ℝ, (∀ i, 0 ≤ v i) ∧ v ⬝ᵥ v = 1 ∧
      G.convexAdjMatrix α *ᵥ v = G.convexAdjSpectralRadius α • v := by
  rw [G.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1]
  exact G.exists_unit_nonneg_eigenvector_convexAdjMatrix hα0 hα1

/-- For a connected finite simple graph and `0 ≤ α < 1`, every nonzero nonnegative eigenvector of
`G.convexAdjMatrix α` corresponds to the eigenvalue `G.convexAdjSpectralRadius α`. -/
theorem Connected.eq_convexAdjSpectralRadius_of_nonneg_mulVec_eq_smul {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hw0 : w ≠ 0) {r : ℝ} (heig : G.convexAdjMatrix α *ᵥ w = r • w) :
    r = G.convexAdjSpectralRadius α := by
  have : Nonempty V := hG.nonempty
  rw [G.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1.le]
  exact hG.eq_maxEigenvalue_of_convexAdjMatrix_mulVec_eq_smul hα0 hα1 hw hw0 heig

/-- Every connected finite simple graph admits, for `0 ≤ α < 1`, a strictly positive unit
eigenvector for `G.convexAdjSpectralRadius α`. -/
theorem Connected.exists_pos_unit_eigenvector_convexAdjSpectralRadius {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ∃ v : V → ℝ, (∀ i, 0 < v i) ∧ v ⬝ᵥ v = 1 ∧
      G.convexAdjMatrix α *ᵥ v = G.convexAdjSpectralRadius α • v := by
  have : Nonempty V := hG.nonempty
  rw [G.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1.le]
  exact hG.exists_pos_unit_eigenvector_convexAdjMatrix hα0 hα1

/-- A `d`-regular finite simple graph on a nonempty vertex type has $\alpha$-spectral radius `d`
for all `0 ≤ α` and `α ≤ 1`. -/
theorem IsRegularOfDegree.convexAdjSpectralRadius_eq [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} (hd : G.IsRegularOfDegree d) {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α ≤ 1) :
    G.convexAdjSpectralRadius α = (d : ℝ) := by
  have heig : G.convexAdjMatrix α *ᵥ (1 : V → ℝ) = (d : ℝ) • (1 : V → ℝ) := by
    ext v; simp only [convexAdjMatrix_mulVec_apply, Pi.one_apply, mul_one, Finset.sum_const,
      card_neighborFinset_eq_degree, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, hd.degree_eq v]; ring
  rw [convexAdjSpectralRadius_def]
  exact Matrix.realSpectralRadius_eq_of_mulVec_eq_smul
    (G.convexAdjMatrix_nonneg hα0 hα1) (fun _ ↦ zero_lt_one) heig

/-- On a nonempty finite vertex type, the complete graph `⊤ : SimpleGraph V` has
$\alpha$-spectral radius `Fintype.card V - 1` for all `0 ≤ α` and `α ≤ 1`. -/
theorem convexAdjSpectralRadius_top [Nonempty V] [DecidableRel (⊤ : SimpleGraph V).Adj] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (⊤ : SimpleGraph V).convexAdjSpectralRadius α = (Fintype.card V : ℝ) - 1 := by
  have hreg : (⊤ : SimpleGraph V).IsRegularOfDegree (Fintype.card V - 1) := fun v ↦
    ((⊤ : SimpleGraph V).degree_eq_card_sub_one v).mpr fun _ h ↦ (top_adj v _).mpr h
  rw [hreg.convexAdjSpectralRadius_eq hα0 hα1, Nat.cast_sub Fintype.card_pos, Nat.cast_one]

end PerronFrobeniusAndRegular

/-! ### 2. Quadratic Forms and Second-Order Eigenvector Identity -/

section QuadraticAndSecondOrder

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Double-sum quadratic-form identity for `G.convexAdjMatrix α` over any commutative ring `R`. -/
theorem dotProduct_convexAdjMatrix_mulVec_eq_sum {R : Type*} [CommRing R] (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : R) (x : V → R) :
    x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) =
      α * ∑ v : V, (G.degree v : R) * x v ^ 2 +
        (1 - α) * ∑ u : V, ∑ v : V, (if G.Adj u v then x u * x v else 0) := by
  rw [convexAdjMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    dotProduct_mulVec_degMatrix]
  congr 1
  · congr 1; exact Finset.sum_congr rfl fun v _ ↦ by ring
  · congr 1; simp only [dotProduct, Matrix.mulVec, adjMatrix_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring

/-- Undirected `edgeFinset` quadratic-form identity for `G.convexAdjMatrix α` over `ℝ`. -/
theorem dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] (α : ℝ) (x : V → ℝ) :
    x ⬝ᵥ (G.convexAdjMatrix α *ᵥ x) =
      ∑ e ∈ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * (x u * x v),
          fun _ _ ↦ by ring⟩ e := by
  let y : V → ℝ := fun v ↦ x v ^ 2
  have hdeg : ∑ v : V, (G.degree v : ℝ) * x v ^ 2 = (1 : V → ℝ) ⬝ᵥ (G.adjMatrix ℝ *ᵥ y) := by
    simp only [dotProduct, adjMatrix_mulVec_apply, Pi.one_apply, one_mul,
      neighborFinset_eq_filter, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [G.degree_eq_sum_if_adj (R := ℝ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [if_congr (G.adj_comm v u) rfl rfl]; split_ifs <;> simp [y]
  have hadj_deg : ∑ v : V, (G.degree v : ℝ) * x v ^ 2 =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ x u ^ 2 + x v ^ 2, fun _ _ ↦ add_comm _ _⟩ e := by
    rw [hdeg, G.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset y 1]; simp [y, add_comm]
  have hadj_xx : ∑ u : V, ∑ v : V, (if G.Adj u v then x u * x v else 0) =
      ∑ e ∈ G.edgeFinset, Sym2.lift ⟨fun u v ↦ 2 * (x u * x v), fun _ _ ↦ by ring⟩ e := by
    have h1 : x ⬝ᵥ (G.adjMatrix ℝ *ᵥ x) =
        ∑ u : V, ∑ v : V, (if G.Adj u v then x u * x v else 0) := by
      simp only [dotProduct, Matrix.mulVec, adjMatrix_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ by split_ifs <;> ring
    rw [← h1, G.dotProduct_adjMatrix_mulVec_eq_sum_edgeFinset x x]
    exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ a b => simp; ring
  rw [G.dotProduct_convexAdjMatrix_mulVec_eq_sum α x, hadj_deg, hadj_xx, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun e _ ↦ by induction e using Sym2.ind with | _ a b => simp; ring

/-- Edge-difference quadratic-form perturbation formula over `H.edgeFinset \ G.edgeFinset` and
`G.edgeFinset \ H.edgeFinset`. -/
theorem dotProduct_convexAdjMatrix_sub_mulVec_self (G H : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (α : ℝ) (x : V → ℝ) :
    x ⬝ᵥ ((H.convexAdjMatrix α - G.convexAdjMatrix α) *ᵥ x) =
      (∑ e ∈ H.edgeFinset \ G.edgeFinset,
        Sym2.lift ⟨fun u v ↦ α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * (x u * x v),
          fun _ _ ↦ by ring⟩ e) -
        ∑ e ∈ G.edgeFinset \ H.edgeFinset,
          Sym2.lift ⟨fun u v ↦ α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * (x u * x v),
            fun _ _ ↦ by ring⟩ e := by
  let f : Sym2 V → ℝ := Sym2.lift ⟨fun u v ↦ α * (x u ^ 2 + x v ^ 2) + 2 * (1 - α) * (x u * x v),
    fun _ _ ↦ by ring⟩
  rw [Matrix.sub_mulVec, dotProduct_sub, H.dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset α x,
    G.dotProduct_convexAdjMatrix_mulVec_eq_sum_edgeFinset α x]
  change (∑ e ∈ H.edgeFinset, f e) - (∑ e ∈ G.edgeFinset, f e) =
    (∑ e ∈ H.edgeFinset \ G.edgeFinset, f e) - ∑ e ∈ G.edgeFinset \ H.edgeFinset, f e
  have hH := (Finset.sum_sdiff (s₁ := G.edgeFinset ∩ H.edgeFinset) (s₂ := H.edgeFinset)
    Finset.inter_subset_right (f := f)).symm
  have hG := (Finset.sum_sdiff (s₁ := G.edgeFinset ∩ H.edgeFinset) (s₂ := G.edgeFinset)
    Finset.inter_subset_left (f := f)).symm
  rw [Finset.sdiff_inter_self_right, Finset.inter_comm] at hH
  rw [Finset.inter_comm, Finset.sdiff_inter_self_right] at hG; linarith

/-- **Second-order eigenvector identity**: for any eigenvector `y` satisfying
`G.convexAdjMatrix α *ᵥ y = r • y`, expands `r ^ 2 * y v` into degree-weighted neighbor sums
and two-step walk sums. -/
theorem convexAdjMatrix_mulVec_sq_apply {R : Type*} [CommRing R] {G : SimpleGraph V}
    [DecidableRel G.Adj] {α r : R} {y : V → R} (hy : G.convexAdjMatrix α *ᵥ y = r • y) (v : V) :
    r ^ 2 * y v =
      α * (G.degree v : R) * r * y v +
        α * (1 - α) * ∑ u ∈ G.neighborFinset v, (G.degree u : R) * y u +
        (1 - α) ^ 2 * ∑ w ∈ G.neighborFinset v, ∑ u ∈ G.neighborFinset w, y u := by
  have hrow : ∀ w : V,
      r * y w = α * (G.degree w : R) * y w + (1 - α) * ∑ u ∈ G.neighborFinset w, y u := fun w ↦ by
    have hw := congrFun hy w
    rw [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hw
    exact hw.symm
  have hdist : r * ((1 - α) * ∑ w ∈ G.neighborFinset v, y w) =
      (1 - α) * ∑ w ∈ G.neighborFinset v, r * y w := by
    rw [← mul_assoc r (1 - α), mul_comm r (1 - α), mul_assoc (1 - α) r, Finset.mul_sum]
  calc r ^ 2 * y v = r * (r * y v) := by ring
    _ = α * (G.degree v : R) * r * y v + (1 - α) * ∑ w ∈ G.neighborFinset v, r * y w := by
        rw [hrow v, mul_add, hdist]; ring_nf
    _ = α * (G.degree v : R) * r * y v + (1 - α) * ∑ w ∈ G.neighborFinset v,
          (α * (G.degree w : R) * y w + (1 - α) * ∑ u ∈ G.neighborFinset w, y u) := by
        congr 2; exact Finset.sum_congr rfl fun w _ ↦ hrow w
    _ = α * (G.degree v : R) * r * y v +
          α * (1 - α) * ∑ u ∈ G.neighborFinset v, (G.degree u : R) * y u +
          (1 - α) ^ 2 * ∑ w ∈ G.neighborFinset v, ∑ u ∈ G.neighborFinset w, y u := by
        simp_rw [Finset.sum_add_distrib, mul_assoc α, ← Finset.mul_sum]; ring

end QuadraticAndSecondOrder

/-! ### 3. Monotonicity, Edge Perturbation, and Nikiforov's General Bounds -/

section MonotonicityAndBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma convexAdjMatrix_le_of_le {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hHG : H ≤ G) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (i j : V) :
    H.convexAdjMatrix α i j ≤ G.convexAdjMatrix α i j := by
  by_cases h : i = j
  · subst h; rw [convexAdjMatrix_apply_self, convexAdjMatrix_apply_self]
    have hdeg : H.degree i ≤ G.degree i := by
      rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
      exact Finset.card_le_card fun u hu ↦ by rw [mem_neighborFinset] at hu ⊢; exact hHG hu
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdeg) hα0
  · rw [convexAdjMatrix_apply_ne H α h, convexAdjMatrix_apply_ne G α h]
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (hHG h1) h2
    · exact sub_nonneg.mpr hα1
    · exact le_rfl

private lemma dotProduct_convexAdjMatrix_mulVec_le_of_le {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hHG : H ≤ G) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {v : V → ℝ} (hv : ∀ i, 0 ≤ v i) :
    v ⬝ᵥ (H.convexAdjMatrix α *ᵥ v) ≤ v ⬝ᵥ (G.convexAdjMatrix α *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (convexAdjMatrix_le_of_le hHG hα0 hα1 i j) (hv j))
    (hv i)

/-- Subgraph monotonicity of `SimpleGraph.convexAdjSpectralRadius` for `0 ≤ α` and `α ≤ 1`:
if `H ≤ G`, then `H.convexAdjSpectralRadius α ≤ G.convexAdjSpectralRadius α`. -/
theorem convexAdjSpectralRadius_mono {H G : SimpleGraph V} [DecidableRel H.Adj]
    [DecidableRel G.Adj] (hHG : H ≤ G) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    H.convexAdjSpectralRadius α ≤ G.convexAdjSpectralRadius α := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [convexAdjSpectralRadius_isEmpty, convexAdjSpectralRadius_isEmpty]
  · obtain ⟨v, hv_nn, hv1, heig⟩ :=
      H.exists_unit_nonneg_eigenvector_convexAdjSpectralRadius hα0 hα1
    have hle := dotProduct_convexAdjMatrix_mulVec_le_of_le hHG hα0 hα1 hv_nn
    rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one] at hle
    exact hle.trans (by simpa [hv1] using G.convexAdjSpectralRadius_dotProduct_mulVec_le α v)

/-- **Strict monotonicity equality criterion (connected supergraph)**: if `H ≤ G`, `G` is
connected, and `0 ≤ α < 1`, then
`H.convexAdjSpectralRadius α = G.convexAdjSpectralRadius α ↔ H = G`. -/
theorem Connected.convexAdjSpectralRadius_eq_iff_eq_of_le_right {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected) (hHG : H ≤ G) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    H.convexAdjSpectralRadius α = G.convexAdjSpectralRadius α ↔ H = G := by
  refine ⟨fun heq ↦ ?_,
    fun h_eq ↦ by subst h_eq; exact convexAdjSpectralRadius_congr_decidable _ _ _ _ α⟩
  have : Nonempty V := hG.nonempty
  obtain ⟨v, hv_nn, hv1, heigH⟩ :=
    H.exists_unit_nonneg_eigenvector_convexAdjSpectralRadius hα0 hα1.le
  have hH_ray : v ⬝ᵥ (H.convexAdjMatrix α *ᵥ v) = G.convexAdjSpectralRadius α := by
    rw [heigH, dotProduct_smul, smul_eq_mul, hv1, mul_one, heq]
  have hG_att : v ⬝ᵥ (G.convexAdjMatrix α *ᵥ v) =
      (G.isSymm_convexAdjMatrix α).maxEigenvalue * (v ⬝ᵥ v) := by
    rw [← G.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1.le, hv1, mul_one]
    exact le_antisymm (by simpa [hv1] using G.convexAdjSpectralRadius_dotProduct_mulVec_le α v)
      (hH_ray ▸ dotProduct_convexAdjMatrix_mulVec_le_of_le hHG hα0 hα1.le hv_nn)
  have heigG : G.convexAdjMatrix α *ᵥ v = G.convexAdjSpectralRadius α • v := by
    rw [G.convexAdjSpectralRadius_eq_maxEigenvalue hα0 hα1.le]
    exact (G.isSymm_convexAdjMatrix α).mulVec_eq_maxEigenvalue_smul_of_dotProduct hG_att
  have hv_pos := hG.pos_of_convexAdjMatrix_mulVec_eq_smul hα0 hα1 hv_nn
    (fun h0 ↦ by simp [h0] at hv1) heigG
  have hdiff_zero : v ⬝ᵥ ((G.convexAdjMatrix α - H.convexAdjMatrix α) *ᵥ v) = 0 := by
    rw [Matrix.sub_mulVec, dotProduct_sub, hH_ray, heigG, dotProduct_smul, smul_eq_mul, hv1,
      mul_one, sub_self]
  simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply] at hdiff_zero
  have hrow := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_nonneg (hv_nn i)
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg
      (sub_nonneg.mpr (convexAdjMatrix_le_of_le hHG hα0 hα1.le i j)) (hv_nn j))).mp hdiff_zero
  ext i j; refine ⟨fun hij ↦ hHG hij, fun hij ↦ ?_⟩
  have hrow_i := (mul_eq_zero.mp (hrow i (Finset.mem_univ i))).resolve_left (hv_pos i).ne'
  have hcol := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ mul_nonneg
    (sub_nonneg.mpr (convexAdjMatrix_le_of_le hHG hα0 hα1.le i k)) (hv_nn k)).mp
    hrow_i j (Finset.mem_univ j)
  have hsub0 := (mul_eq_zero.mp hcol).resolve_right (hv_pos j).ne'
  by_contra hnH; have hij_ne := G.ne_of_adj hij
  rw [convexAdjMatrix_apply_ne G α hij_ne, convexAdjMatrix_apply_ne H α hij_ne] at hsub0
  simp only [hij, ↓reduceIte, hnH, sub_zero] at hsub0; linarith

/-- **Strict monotonicity equality criterion (connected subgraph)**: if `H ≤ G`, `H` is
connected, and `0 ≤ α < 1`, then
`H.convexAdjSpectralRadius α = G.convexAdjSpectralRadius α ↔ H = G`. -/
theorem Connected.convexAdjSpectralRadius_eq_iff_eq_of_le_left {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hH : H.Connected) (hHG : H ≤ G) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    H.convexAdjSpectralRadius α = G.convexAdjSpectralRadius α ↔ H = G :=
  (hH.mono hHG).convexAdjSpectralRadius_eq_iff_eq_of_le_right hHG hα0 hα1

/-- Strict subgraph monotonicity of `SimpleGraph.convexAdjSpectralRadius` when `G` is connected
and `0 ≤ α < 1`: `H < G → H.convexAdjSpectralRadius α < G.convexAdjSpectralRadius α`. -/
theorem Connected.convexAdjSpectralRadius_lt_of_lt_right {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hG : G.Connected) (hHG : H < G) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    H.convexAdjSpectralRadius α < G.convexAdjSpectralRadius α :=
  (convexAdjSpectralRadius_mono hHG.le hα0 hα1.le).lt_of_ne
    (mt (hG.convexAdjSpectralRadius_eq_iff_eq_of_le_right hHG.le hα0 hα1).mp hHG.ne)

/-- Strict subgraph monotonicity of `SimpleGraph.convexAdjSpectralRadius` when `H` is connected
and `0 ≤ α < 1`: `H < G → H.convexAdjSpectralRadius α < G.convexAdjSpectralRadius α`. -/
theorem Connected.convexAdjSpectralRadius_lt_of_lt_left {H G : SimpleGraph V}
    [DecidableRel H.Adj] [DecidableRel G.Adj] (hH : H.Connected) (hHG : H < G) {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    H.convexAdjSpectralRadius α < G.convexAdjSpectralRadius α :=
  (hH.mono hHG.le).convexAdjSpectralRadius_lt_of_lt_right hHG hα0 hα1

/-- Quadratic strict comparison: if a nonzero eigenvector `x` of `G.convexAdjMatrix α` for
`G.convexAdjSpectralRadius α` satisfies
`0 < x ⬝ᵥ ((H.convexAdjMatrix α - G.convexAdjMatrix α) *ᵥ x)`, then
`G.convexAdjSpectralRadius α < H.convexAdjSpectralRadius α`. -/
theorem convexAdjSpectralRadius_lt_of_quad_sub_pos {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] {α : ℝ} {x : V → ℝ} (hx_ne : x ≠ 0)
    (hx : G.convexAdjMatrix α *ᵥ x = G.convexAdjSpectralRadius α • x)
    (hpos : 0 < x ⬝ᵥ ((H.convexAdjMatrix α - G.convexAdjMatrix α) *ᵥ x)) :
    G.convexAdjSpectralRadius α < H.convexAdjSpectralRadius α := by
  have hxx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx_ne
  rw [Matrix.sub_mulVec, dotProduct_sub, hx, dotProduct_smul, smul_eq_mul] at hpos
  exact lt_of_mul_lt_mul_right (by linarith [H.convexAdjSpectralRadius_dotProduct_mulVec_le α x])
    hxx_pos.le

/-- **Nikiforov's (2017) maximum-degree lower bound**:
`α * G.maxDegree ≤ G.convexAdjSpectralRadius α`. -/
theorem alpha_mul_maxDegree_le_convexAdjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj]
    (α : ℝ) : α * (G.maxDegree : ℝ) ≤ G.convexAdjSpectralRadius α := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [maxDegree_of_subsingleton]
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    let δ : V → ℝ := Pi.single v 1
    have hδ_ne : δ ≠ 0 := fun h0 ↦ by have := congrFun h0 v; simp [δ] at this
    refine G.le_convexAdjSpectralRadius_of_dotProduct_mulVec α hδ_ne ?_
    simp [δ, dotProduct, Matrix.mulVec, Pi.single_apply, hv]

/-- **Nikiforov's (2017) convex degree-adjacency upper bound** (`0 ≤ α ≤ 1`):
`G.convexAdjSpectralRadius α ≤ α * G.maxDegree + (1 - α) * G.adjSpectralRadius`. -/
theorem convexAdjSpectralRadius_le_alpha_mul_maxDegree_add (G : SimpleGraph V)
    [DecidableRel G.Adj] {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    G.convexAdjSpectralRadius α ≤ α * (G.maxDegree : ℝ) + (1 - α) * G.adjSpectralRadius := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [convexAdjSpectralRadius_isEmpty, adjSpectralRadius_isEmpty]
    simp [maxDegree_of_subsingleton]
  · obtain ⟨v, -, hv1, heig⟩ := G.exists_unit_nonneg_eigenvector_convexAdjSpectralRadius hα0 hα1
    have hdeg_le : ∑ u : V, (G.degree u : ℝ) * v u ^ 2 ≤ (G.maxDegree : ℝ) := by
      calc ∑ u : V, (G.degree u : ℝ) * v u ^ 2
          ≤ ∑ u : V, (G.maxDegree : ℝ) * v u ^ 2 := Finset.sum_le_sum fun u _ ↦
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree u)) (sq_nonneg _)
        _ = (G.maxDegree : ℝ) := by
            rw [← Finset.mul_sum, show ∑ u : V, v u ^ 2 = v ⬝ᵥ v by simp [dotProduct, sq],
              hv1, mul_one]
    have hsplit : G.convexAdjSpectralRadius α =
        α * ∑ u : V, (G.degree u : ℝ) * v u ^ 2 + (1 - α) * (v ⬝ᵥ (G.adjMatrix ℝ *ᵥ v)) := by
      rw [← show v ⬝ᵥ (G.convexAdjMatrix α *ᵥ v) = G.convexAdjSpectralRadius α from by
        rw [heig, dotProduct_smul, smul_eq_mul, hv1, mul_one], convexAdjMatrix_def,
        Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_smul, smul_eq_mul, smul_eq_mul, dotProduct_mulVec_degMatrix]
      congr 2; exact Finset.sum_congr rfl fun u _ ↦ by ring
    rw [hsplit]
    exact add_le_add (mul_le_mul_of_nonneg_left hdeg_le hα0)
      (mul_le_mul_of_nonneg_left
        (by simpa [hv1] using G.adjSpectralRadius_dotProduct_mulVec_le v) (sub_nonneg.mpr hα1))

/-- For `0 ≤ α` and `α ≤ 1`, `G.convexAdjSpectralRadius α ≤ G.maxDegree`. -/
theorem convexAdjSpectralRadius_le_maxDegree (G : SimpleGraph V) [DecidableRel G.Adj] {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) : G.convexAdjSpectralRadius α ≤ (G.maxDegree : ℝ) := by
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [convexAdjSpectralRadius_isEmpty]; exact Nat.cast_nonneg _
  · obtain ⟨v, hv_nn, hv1, heig⟩ :=
      G.exists_unit_nonneg_eigenvector_convexAdjSpectralRadius hα0 hα1
    obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ v Finset.univ_nonempty
    have hi₀_pos : 0 < v i₀ := by
      by_contra hle; push Not at hle
      have hv0 : v = 0 := funext fun j ↦
        le_antisymm ((hmax j (Finset.mem_univ j)).trans hle) (hv_nn j)
      simp [hv0] at hv1
    have hrow := congrFun heig i₀
    simp only [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul] at hrow
    have hsum : ∑ u ∈ G.neighborFinset i₀, v u ≤ (G.degree i₀ : ℝ) * v i₀ :=
      (Finset.sum_le_sum fun u _ ↦ hmax u (Finset.mem_univ u)).trans_eq
        (by rw [Finset.sum_const, nsmul_eq_mul, card_neighborFinset_eq_degree])
    exact le_of_mul_le_mul_right (by
      linarith [mul_le_mul_of_nonneg_left hsum (sub_nonneg.mpr hα1),
        mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (G.degree_le_maxDegree i₀)) hi₀_pos.le])
      hi₀_pos

end MonotonicityAndBounds

/-! ### 4. Lower Bounds on `λ_α(K_k ∨ \overline{K_{n-k}})` -/

section JoinLowerBounds

private lemma degree_top_fin {m : ℕ} (u : Fin m) : (⊤ : SimpleGraph (Fin m)).degree u = m - 1 := by
  simp [← card_neighborFinset_eq_degree, neighborFinset_top, Finset.card_compl]

private lemma degree_join_top_bot_inl {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (u : Fin k) :
    ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))).degree (.inl u) = n - 1 := by
  rw [degree_join_inl u, degree_top_fin u, Fintype.card_fin]; omega

private lemma degree_join_top_bot_inr {k n : ℕ} (w : Fin (n - k)) :
    ((⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))).degree (.inr w) = k := by
  rw [degree_join_inr w, ← card_neighborFinset_eq_degree]; simp

/-- Quadratic block-vector lower-bound criterion for the $\alpha$-spectral radius of the complete
join `K_k ∨ \overline{K_{n-k}}` (`1 ≤ k ≤ n`): if `α * k < r` and
`(r - (α * (n - 1) + (k - 1) * (1 - α))) * (r - α * k) ≤ k * (n - k) * (1 - α) ^ 2`,
then `r ≤ λ_α(K_k ∨ \overline{K_{n-k}})`. -/
theorem le_convexAdjSpectralRadius_join_top_bot_of_mul_le {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    {α r : ℝ} (hkr : α * (k : ℝ) < r)
    (hquad :
      (r - (α * ((n : ℝ) - 1) + ((k : ℝ) - 1) * (1 - α))) * (r - α * (k : ℝ)) ≤
        (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (1 - α) ^ 2) :
    r ≤
      ((⊤ : SimpleGraph (Fin k)).join
        (⊥ : SimpleGraph (Fin (n - k)))).convexAdjSpectralRadius α := by
  let G := (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))
  let a : ℝ := r - α * (k : ℝ); let b : ℝ := (k : ℝ) * (1 - α)
  let v : Fin k ⊕ Fin (n - k) → ℝ := Sum.elim (fun _ ↦ a) (fun _ ↦ b)
  have ha_pos : 0 < a := sub_pos.mpr hkr
  have hv_ne : v ≠ 0 := fun h0 ↦ by
    have := congrFun h0 (.inl ⟨0, hk⟩); simp only [v, Sum.elim_inl, Pi.zero_apply] at this; linarith
  have hAv_inl : ∀ u : Fin k, (G.convexAdjMatrix α *ᵥ v) (.inl u) =
      (α * ((n : ℝ) - 1) + ((k : ℝ) - 1) * (1 - α)) * a + ((n : ℝ) - (k : ℝ)) * (1 - α) * b :=
    fun u ↦ by
    rw [convexAdjMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      degMatrix_mulVec_apply, degree_join_top_bot_inl hk hkn u, Nat.cast_sub (hk.trans hkn),
      Nat.cast_one]
    have hmul : ((⊤ : SimpleGraph (Fin k)).adjMatrix ℝ *ᵥ Function.const (Fin k) a) u =
        ((k : ℝ) - 1) * a := by
      rw [adjMatrix_mulVec_const_apply, degree_top_fin u, Nat.cast_sub hk, Nat.cast_one]
    have hA : (G.adjMatrix ℝ *ᵥ v) (.inl u) = ((k : ℝ) - 1) * a + ((n : ℝ) - (k : ℝ)) * b := by
      simp only [G, adjMatrix_join, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.of_apply, one_mul,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, v, Sum.elim_inl,
        Sum.elim_inr]
      rw [show (∑ x : Fin k, (⊤ : SimpleGraph (Fin k)).adjMatrix ℝ u x * a) = ((k : ℝ) - 1) * a
        from by simpa [Matrix.mulVec, dotProduct, Function.const_apply] using hmul,
        Nat.cast_sub hkn]
    rw [hA]; dsimp only [v, Sum.elim_inl]; ring
  have hAv_inr : ∀ w : Fin (n - k), (G.convexAdjMatrix α *ᵥ v) (.inr w) = r * b := fun w ↦ by
    rw [convexAdjMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      degMatrix_mulVec_apply, degree_join_top_bot_inr w,
      show (G.adjMatrix ℝ *ᵥ v) (.inr w) = (k : ℝ) * a by
        simp [G, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, v]]
    dsimp only [v, Sum.elim_inr, a, b]; ring
  refine G.le_convexAdjSpectralRadius_of_dotProduct_mulVec α hv_ne ?_
  rw [dotProduct, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type, mul_add,
    Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun u _ ↦ ?_) (le_of_eq (Finset.sum_congr rfl fun w _ ↦ ?_))
  · simp only [v, Sum.elim_inl]
    nlinarith [show r * a ≤ (G.convexAdjMatrix α *ᵥ v) (.inl u) by
      rw [hAv_inl u]; dsimp only [a, b] at hquad ⊢; linarith]
  · simp only [v, Sum.elim_inr, hAv_inr w]; ring

/-- Universal degree lower bound for `K_k ∨ \overline{K_{n-k}}`: for all `1 ≤ k ≤ n` and `α : ℝ`,
`α * (n - 1)` is at most the $\alpha$-spectral radius of `(⊤ : SimpleGraph (Fin k)).join ⊥`. -/
theorem alpha_mul_sub_one_le_convexAdjSpectralRadius_join_top_bot {k n : ℕ} (hk : 1 ≤ k)
    (hkn : k ≤ n) (α : ℝ) :
    α * ((n : ℝ) - 1) ≤
      ((⊤ : SimpleGraph (Fin k)).join
        (⊥ : SimpleGraph (Fin (n - k)))).convexAdjSpectralRadius α := by
  let G := (⊤ : SimpleGraph (Fin k)).join (⊥ : SimpleGraph (Fin (n - k)))
  have hmax : G.maxDegree = n - 1 := by
    refine le_antisymm (G.maxDegree_le_of_forall_degree_le (n - 1) fun x ↦ ?_) ?_
    · rcases x with u | w
      · exact (degree_join_top_bot_inl hk hkn u).le
      · rw [degree_join_top_bot_inr w]; have := Fin.pos w; omega
    · exact (degree_join_top_bot_inl hk hkn ⟨0, hk⟩).symm.le.trans
        (G.degree_le_maxDegree (.inl ⟨0, hk⟩))
  have hle := G.alpha_mul_maxDegree_le_convexAdjSpectralRadius α
  rwa [hmax, Nat.cast_sub (hk.trans hkn), Nat.cast_one] at hle

private lemma join_top_bot_den_and_err_le_alpha {k n : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 6 * (k : ℝ) + 4 + 2 * (k : ℝ) * ((k : ℝ) + 1) / α ^ 3 ≤ α * (n : ℝ)) :
    let s := α * (n : ℝ) + (k : ℝ) / α - (k : ℝ) - 1 - α
    let den := α ^ 3 * (n : ℝ) - α ^ 2 * ((k : ℝ) + 1 + α) + α * (k : ℝ)
    den = α ^ 2 * s ∧ α * (k : ℝ) < s ∧ 0 < den ∧ 2 * (k : ℝ) * ((k : ℝ) + 1) / den ≤ α := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hka_pos : 0 < (k : ℝ) / α := div_pos hk_pos hα0
  have h2_nn : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) + 1) / α ^ 3 := by positivity
  set s := α * (n : ℝ) + (k : ℝ) / α - (k : ℝ) - 1 - α
  set den := α ^ 3 * (n : ℝ) - α ^ 2 * ((k : ℝ) + 1 + α) + α * (k : ℝ)
  have hs_eq : den = α ^ 2 * s := by dsimp only [den, s]; field_simp [hα0.ne']; ring
  have hs_gt : α * (k : ℝ) < s := by
    have hk_le : α * (k : ℝ) < (k : ℝ) := mul_lt_of_lt_one_left hk_pos hα1
    dsimp only [s]; linarith
  have hden_pos : 0 < den :=
    hs_eq ▸ mul_pos (sq_pos_of_pos hα0) (lt_trans (mul_pos hα0 hk_pos) hs_gt)
  have hmul : 2 * (k : ℝ) * ((k : ℝ) + 1) ≤ α * den := by
    rw [hs_eq, show α * (α ^ 2 * s) = α ^ 3 * s by ring]
    have h := mul_le_mul_of_nonneg_left (by dsimp only [s]; linarith :
      2 * (k : ℝ) * ((k : ℝ) + 1) / α ^ 3 ≤ s) (pow_nonneg hα0.le 3)
    rwa [mul_div_cancel₀ _ (pow_ne_zero 3 hα0.ne')] at h
  exact ⟨hs_eq, hs_gt, hden_pos, (div_le_iff₀ hden_pos).mpr hmul⟩

/-- Explicit-threshold asymptotic lower bound on $\lambda_\alpha(K_k \vee \overline{K_{n-k}})$. -/
theorem le_convexAdjSpectralRadius_join_top_bot_of_le_mul {k n : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1)
    (hn : 6 * (k : ℝ) + 4 + 2 * (k : ℝ) * ((k : ℝ) + 1) / α ^ 3 ≤ α * (n : ℝ)) :
    α * (n : ℝ) + (k : ℝ) / α - (k : ℝ) - 1 -
        2 * (k : ℝ) * ((k : ℝ) + 1) /
          (α ^ 3 * (n : ℝ) - α ^ 2 * ((k : ℝ) + 1 + α) + α * (k : ℝ)) ≤
      ((⊤ : SimpleGraph (Fin k)).join
        (⊥ : SimpleGraph (Fin (n - k)))).convexAdjSpectralRadius α := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have h2_nn : 0 ≤ 2 * (k : ℝ) * ((k : ℝ) + 1) / α ^ 3 := by positivity
  have hkn : k ≤ n := Nat.cast_le.mp (by nlinarith : (k : ℝ) ≤ (n : ℝ))
  let M₀₀ : ℝ := α * ((n : ℝ) - 1) + ((k : ℝ) - 1) * (1 - α)
  let r₀ : ℝ := α * (n : ℝ) + (k : ℝ) / α - (k : ℝ) - 1; let s : ℝ := r₀ - α
  let den : ℝ := α ^ 3 * (n : ℝ) - α ^ 2 * ((k : ℝ) + 1 + α) + α * (k : ℝ)
  let ε : ℝ := 2 * (k : ℝ) * ((k : ℝ) + 1) / den
  obtain ⟨hs_eq_den, hs_gt_ak, hden_pos, hε_le_α⟩ := join_top_bot_den_and_err_le_alpha hk hα0 hα1 hn
  have hs_pos : 0 < s := lt_trans (mul_pos hα0 hk_pos) hs_gt_ak
  have hPr0_le : (r₀ - M₀₀) * (r₀ - α * (k : ℝ)) -
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (1 - α) ^ 2 ≤ (k : ℝ) * ((k : ℝ) + 1) / α ^ 2 := by
    rw [show (r₀ - M₀₀) * (r₀ - α * (k : ℝ)) - (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (1 - α) ^ 2 =
        (k : ℝ) * (1 - α) ^ 2 * ((k : ℝ) - ((k : ℝ) + 1) * α) / α ^ 2 from by
      dsimp only [r₀, M₀₀]; field_simp [hα0.ne']; ring]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg α)
    have h1 := mul_le_mul_of_nonneg_left (by nlinarith : (k : ℝ) - ((k : ℝ) + 1) * α ≤ (k : ℝ))
      (mul_nonneg hk_pos.le (sq_nonneg (1 - α)))
    have h2 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by nlinarith : (1 - α) ^ 2 ≤ 1) hk_pos.le) hk_pos.le
    nlinarith [h1.trans h2]
  have hslope_ge : s / 2 ≤ (r₀ - M₀₀) + (r₀ - α * (k : ℝ)) - ε := by
    rw [show (r₀ - M₀₀) + (r₀ - α * (k : ℝ)) =
        α * (n : ℝ) + 2 * ((k : ℝ) / α) - 3 * (k : ℝ) - 1 from by dsimp only [r₀, M₀₀]; ring]
    have hka_pos : 0 < (k : ℝ) / α := div_pos hk_pos hα0
    have hε_le : ε ≤ α := hε_le_α
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk
    dsimp only [s, r₀]; linarith
  have hprod_ge : (k : ℝ) * ((k : ℝ) + 1) / α ^ 2 ≤
      ε * ((r₀ - M₀₀) + (r₀ - α * (k : ℝ)) - ε) := by
    have hleft : (k : ℝ) * ((k : ℝ) + 1) / α ^ 2 = ε * (s / 2) := by
      have hs_eq' : den = α ^ 2 * (α * (n : ℝ) + (k : ℝ) / α - (k : ℝ) - 1 - α) := hs_eq_den
      have hε_eq : ε = 2 * (k : ℝ) * ((k : ℝ) + 1) / (α ^ 2 * s) := by dsimp only [ε]; rw [hs_eq']
      rw [hε_eq]; field_simp [hα0.ne', hs_pos.ne']
    exact hleft ▸ mul_le_mul_of_nonneg_left hslope_ge (div_nonneg (by positivity) hden_pos.le)
  have hquad : ((r₀ - ε) - M₀₀) * ((r₀ - ε) - α * (k : ℝ)) ≤
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (1 - α) ^ 2 := by
    have hid : ((r₀ - ε) - M₀₀) * ((r₀ - ε) - α * (k : ℝ)) -
          (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (1 - α) ^ 2 =
        ((r₀ - M₀₀) * (r₀ - α * (k : ℝ)) - (k : ℝ) * ((n : ℝ) - (k : ℝ)) * (1 - α) ^ 2) -
          ε * ((r₀ - M₀₀) + (r₀ - α * (k : ℝ)) - ε) := by ring
    linarith
  exact le_convexAdjSpectralRadius_join_top_bot_of_mul_le hk hkn
    (lt_of_lt_of_le hs_gt_ak (by linarith)) hquad

private lemma exists_nat_threshold_join (k : ℕ) {α : ℝ} (hα0 : 0 < α) :
    ∃ N : ℕ, k ≤ N ∧ ∀ n : ℕ, N ≤ n →
      6 * (k : ℝ) + 4 + 2 * (k : ℝ) * ((k : ℝ) + 1) / α ^ 3 ≤ α * (n : ℝ) := by
  let B : ℝ := (6 * (k : ℝ) + 4 + 2 * (k : ℝ) * ((k : ℝ) + 1) / α ^ 3) / α
  obtain ⟨M, hM⟩ := exists_nat_ge B
  refine ⟨max k M, le_max_left k M, fun n hn ↦ ?_⟩
  have hmul := mul_le_mul_of_nonneg_left
    (hM.trans (Nat.cast_le.mpr ((le_max_right k M).trans hn))) hα0.le
  dsimp only [B] at hmul; rwa [mul_div_cancel₀ _ hα0.ne'] at hmul

/-- Asymptotic lower bound on $\lambda_\alpha(K_k \vee \overline{K_{n-k}})$ for `1 ≤ k`,
`0 < α < 1`, and sufficiently large `n`. -/
theorem exists_le_convexAdjSpectralRadius_join_top_bot {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ N : ℕ, k ≤ N ∧ ∀ n : ℕ, N ≤ n →
      α * (n : ℝ) + (k : ℝ) / α - (k : ℝ) - 1 -
          2 * (k : ℝ) * ((k : ℝ) + 1) /
            (α ^ 3 * (n : ℝ) - α ^ 2 * ((k : ℝ) + 1 + α) + α * (k : ℝ)) ≤
        ((⊤ : SimpleGraph (Fin k)).join
          (⊥ : SimpleGraph (Fin (n - k)))).convexAdjSpectralRadius α := by
  obtain ⟨N, hN, hbound⟩ := exists_nat_threshold_join k hα0
  exact ⟨N, hN, fun n hn ↦
    le_convexAdjSpectralRadius_join_top_bot_of_le_mul hk hα0 hα1 (hbound n hn)⟩

/-- Asymptotic `- α` lower bound on $\lambda_\alpha(K_k \vee \overline{K_{n-k}})$ for `1 ≤ k`,
`0 < α < 1`, and sufficiently large `n`. -/
theorem exists_sub_alpha_le_convexAdjSpectralRadius_join_top_bot {k : ℕ} (hk : 1 ≤ k) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ N : ℕ, k ≤ N ∧ ∀ n : ℕ, N ≤ n →
      α * (n : ℝ) + (k : ℝ) / α - (k : ℝ) - 1 - α ≤
        ((⊤ : SimpleGraph (Fin k)).join
          (⊥ : SimpleGraph (Fin (n - k)))).convexAdjSpectralRadius α := by
  obtain ⟨N, hN, hbound⟩ := exists_nat_threshold_join k hα0
  refine ⟨N, hN, fun n hn ↦ ?_⟩
  have hmain := le_convexAdjSpectralRadius_join_top_bot_of_le_mul hk hα0 hα1 (hbound n hn)
  obtain ⟨-, -, -, hε_le⟩ := join_top_bot_den_and_err_le_alpha hk hα0 hα1 (hbound n hn)
  linarith

end JoinLowerBounds

/-! ### 5. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` witness on `K₂` at `α = 1 / 2`: `A_{1/2}(K₂)` is irreducible and
`(⊤ : SimpleGraph (Fin 2)).convexAdjSpectralRadius (1 / 2) = 1`. -/
theorem convexAdjSpectralRadius_top_fin_two_half :
    ((⊤ : SimpleGraph (Fin 2)).convexAdjMatrix (1 / 2 : ℝ)).IsIrreducible ∧
      (⊤ : SimpleGraph (Fin 2)).convexAdjSpectralRadius (1 / 2) = 1 := by
  refine ⟨(connected_top (V := Fin 2)).isIrreducible_convexAdjMatrix (by norm_num) (by norm_num),
    ?_⟩
  rw [convexAdjSpectralRadius_top (by norm_num) (by norm_num), Fintype.card_fin]; norm_num

/-- Strict subgraph monotonicity witness for `0 ≤ α < 1` on `Fin 3` (`P₃ < K₃`). -/
theorem convexAdjSpectralRadius_pathGraph_three_lt_completeGraph_fin_three {α : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α < 1) :
    (pathGraph 3).convexAdjSpectralRadius α < (completeGraph (Fin 3)).convexAdjSpectralRadius α :=
  (connected_top (V := Fin 3)).convexAdjSpectralRadius_lt_of_lt_right
    pathGraph_three_lt_completeGraph_fin_three hα0 hα1

/-- Exact value `(pathGraph 3).convexAdjSpectralRadius (1 / 2) = 3 / 2`. -/
theorem convexAdjSpectralRadius_pathGraph_three_half :
    (pathGraph 3).convexAdjSpectralRadius (1 / 2) = 3 / 2 := by
  let v : Fin 3 → ℝ := ![1, 2, 1]
  have heig : (pathGraph 3).convexAdjMatrix (1 / 2 : ℝ) *ᵥ v = (3 / 2 : ℝ) • v := by
    ext i; simp only [convexAdjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
      degree_eq_sum_if_adj, neighborFinset_eq_filter, Finset.sum_filter, Fin.sum_univ_three,
      pathGraph_adj]; fin_cases i <;> norm_num [v]
  exact ((connected_pathGraph_add_one 2).eq_convexAdjSpectralRadius_of_nonneg_mulVec_eq_smul
    (by norm_num) (by norm_num) (fun i ↦ by fin_cases i <;> norm_num [v])
    (fun h0 ↦ by have := congrFun h0 0; norm_num [v] at this) heig).symm

/-- Exact value `(completeGraph (Fin 3)).convexAdjSpectralRadius α = 2` for `0 ≤ α ≤ 1`. -/
theorem convexAdjSpectralRadius_completeGraph_fin_three {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    (completeGraph (Fin 3)).convexAdjSpectralRadius α = 2 := by
  rw [convexAdjSpectralRadius_top hα0 hα1, Fintype.card_fin]; norm_num

/-- Sharpness witness for `α < 1` in `Connected.convexAdjSpectralRadius_lt_of_lt_right`: on `Fin 3`,
`pathGraph 3 < completeGraph (Fin 3)` and `completeGraph (Fin 3)` is connected, yet at `α = 1`
both have $\alpha$-spectral radius `2`. -/
theorem convexAdjSpectralRadius_pathGraph_three_one_eq_completeGraph_fin_three_one :
    pathGraph 3 < completeGraph (Fin 3) ∧ (completeGraph (Fin 3)).Connected ∧
      (pathGraph 3).convexAdjSpectralRadius 1 =
        (completeGraph (Fin 3)).convexAdjSpectralRadius 1 := by
  have hmaxP3 : (pathGraph 3).maxDegree = 2 :=
    le_antisymm
      ((pathGraph 3).maxDegree_le_of_forall_degree_le 2 fun v ↦ by fin_cases v <;> decide)
      ((by decide : (2 : ℕ) = (pathGraph 3).degree 1) ▸ (pathGraph 3).degree_le_maxDegree 1)
  have hmaxK3 : (completeGraph (Fin 3)).maxDegree = 2 := by rw [maxDegree_top, Fintype.card_fin]
  refine ⟨pathGraph_three_lt_completeGraph_fin_three, connected_top, ?_⟩
  rw [convexAdjSpectralRadius_one, convexAdjSpectralRadius_one, hmaxP3, hmaxK3]

/-- Concrete `[Nontrivial]` non-vacuity witness for the `K_k ∨ \overline{K_{n-k}}` lower bounds:
at `k = 1`, `n = 100`, `α = 1 / 2`. -/
theorem join_top_bot_fin_one_fin_hundred_half_witness :
    let G := (⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin (100 - 1)))
    (1 / 2 : ℝ) * ((100 : ℝ) - 1) ≤ G.convexAdjSpectralRadius (1 / 2) ∧
      (1 / 2 : ℝ) * (100 : ℝ) + (1 : ℝ) / (1 / 2 : ℝ) - 1 - 1 - (1 / 2 : ℝ) ≤
        G.convexAdjSpectralRadius (1 / 2) ∧
      (1 / 2 : ℝ) * (100 : ℝ) + (1 : ℝ) / (1 / 2 : ℝ) - 1 - 1 -
          2 * (1 : ℝ) * ((1 : ℝ) + 1) /
            ((1 / 2 : ℝ) ^ 3 * (100 : ℝ) - (1 / 2 : ℝ) ^ 2 * ((1 : ℝ) + 1 + 1 / 2) +
              (1 / 2 : ℝ) * (1 : ℝ)) ≤
        G.convexAdjSpectralRadius (1 / 2) := by
  have h1 := alpha_mul_sub_one_le_convexAdjSpectralRadius_join_top_bot (k := 1) (n := 100)
    (by decide) (by decide) (1 / 2)
  have h3 := le_convexAdjSpectralRadius_join_top_bot_of_le_mul (k := 1) (n := 100) (by decide)
    (α := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h1 h3
  refine ⟨by norm_num; exact h1, by norm_num; linarith, by norm_num; exact h3⟩

end Witnesses

end SimpleGraph
