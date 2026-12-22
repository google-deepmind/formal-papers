/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacianPerron
public import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
public import PaperLib.Combinatorics.TopologicalIndex.Degree
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Signless Laplacian Maximum-Degree Bounds, Edge Perturbations, and Edge Rotation

This module develops signless Laplacian spectral-radius bounds and perturbation inequalities on
finite simple graphs `G : SimpleGraph V` (`[Fintype V]`):

1. **Maximum-degree upper bound and regularity characterization (Cvetković–Rowlinson–Simić
   2007)**: `G.signlessLapSpectralRadius ≤ 2 * G.maxDegree`, with equality for connected `G` if
   and only if `G.IsRegular`.
2. **Quadratic signless Laplacian perturbation formulas**: edge-difference quadratic expansion for
   `H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ` (via `TauCeti`'s
   `SimpleGraph.dotProduct_mulVec_signlessLapMatrix_self`), and strict spectral increase criteria
   from strictly positive quadratic forms or nonnegative quadratic forms with a strictly increased
   row sum.
3. **Signless Laplacian edge-rotation theorem (Hong–Zhang 2005)**: exact quadratic perturbation
   identity for `G.rotateEdges u v S` and strict increase
   `G.signlessLapSpectralRadius < (G.rotateEdges u v S).signlessLapSpectralRadius` when `G` is
   connected, `x` is a nonzero nonnegative Perron eigenvector with `x v ≤ x u`, and `S` is a
   nonempty subset of `G.neighborSet v \ insert u (G.neighborSet u)`.
4. **Concrete `[Nontrivial]` and sharpness witnesses**: equality on `cycleGraph 4`, strict
   inequality on `pathGraph 3`, strict edge-rotation increase on `pathGraph 4`, and a sharpness
   witness on `completeGraph (Fin 3) ⊕g pathGraph 3` showing that connectedness (positivity of the
   Perron eigenvector) cannot be dropped in the edge-rotation theorem.

## Main declarations

- **Maximum-degree bound (`SimpleGraph`)**:
  `SimpleGraph.signlessLapSpectralRadius_le_two_mul_maxDegree`,
  `SimpleGraph.IsRegular.signlessLapSpectralRadius_eq_two_mul_maxDegree`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_eq_two_mul_maxDegree_iff`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_lt_two_mul_maxDegree_of_not_isRegular`.
- **Quadratic perturbation comparisons (`SimpleGraph`)**:
  `SimpleGraph.dotProduct_signlessLapMatrix_sub_mulVec_eq_sum_sdiff_edgeFinset`,
  `SimpleGraph.signlessLapSpectralRadius_lt_of_quad_sub_pos`,
  `SimpleGraph.signlessLapSpectralRadius_lt_of_quad_sub_nonneg_of_row_lt`.
- **Edge rotation (`SimpleGraph`)**:
  `SimpleGraph.dotProduct_signlessLapMatrix_rotateEdges_sub_mulVec_self`,
  `SimpleGraph.signlessLapSpectralRadius_lt_rotateEdges`,
  `SimpleGraph.Connected.signlessLapSpectralRadius_lt_rotateEdges`.
- **Concrete `[Nontrivial]` and sharpness witnesses (`SimpleGraph`)**:
  `SimpleGraph.cycleGraph_four_signlessLapSpectralRadius_eq_two_mul_maxDegree`,
  `SimpleGraph.pathGraph_three_signlessLapSpectralRadius_lt_two_mul_maxDegree`,
  `SimpleGraph.pathGraph_four_signlessLapSpectralRadius_lt_rotateEdges`,
  `SimpleGraph.completeThreeSumPathThree_signlessLapSpectralRadius_eq_rotateEdges`.

## References

* Yanting Zhang, Zhenzhen Lou, *Maxima of the Q-index: Graphs with no K1,t-minor*,
  arXiv:2202.09569 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Matrix

namespace SimpleGraph

/-! ### 1. Maximum-Degree Upper Bound and Regularity Equality -/

section MaxDegreeBound

variable {V : Type*} [Fintype V]

/-- **Cvetković–Rowlinson–Simić maximum-degree bound**: for any finite simple graph `G`,
`G.signlessLapSpectralRadius ≤ 2 * G.maxDegree`. -/
theorem signlessLapSpectralRadius_le_two_mul_maxDegree (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.signlessLapSpectralRadius ≤ 2 * (G.maxDegree : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [signlessLapSpectralRadius_isEmpty]
    positivity
  · rw [signlessLapSpectralRadius_eq_eigenvalues₀_zero]
    exact (congrFun G.signlessLapEigenvalues_def ⟨0, Fintype.card_pos⟩).symm.trans_le
      (G.signlessLapEigenvalues_le_two_mul_maxDegree ⟨0, Fintype.card_pos⟩)

/-- For a nonempty regular finite simple graph `G`, `G.signlessLapSpectralRadius = 2 * G.maxDegree`.
-/
theorem IsRegular.signlessLapSpectralRadius_eq_two_mul_maxDegree [Nonempty V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegular) :
    G.signlessLapSpectralRadius = 2 * (G.maxDegree : ℝ) := by
  obtain ⟨d, hd⟩ := hreg
  rw [hd.signlessLapSpectralRadius_eq, hd.maxDegree_eq]

omit [Fintype V] in
private lemma walk_mem_of_adj_closed {G : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u v : V, G.Adj u v → u ∈ S → v ∈ S) :
    ∀ {a b : V}, G.Walk a b → a ∈ S → b ∈ S
  | _, _, .nil, ha => ha
  | _, _, .cons hab p, ha => walk_mem_of_adj_closed hclosed p (hclosed _ _ hab ha)

/-- **Cvetković–Rowlinson–Simić regularity equality criterion**: for a connected finite simple graph
`G`, `G.signlessLapSpectralRadius = 2 * G.maxDegree` if and only if `G` is regular. -/
theorem Connected.signlessLapSpectralRadius_eq_two_mul_maxDegree_iff {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    G.signlessLapSpectralRadius = 2 * (G.maxDegree : ℝ) ↔ G.IsRegular := by
  classical
  have : Nonempty V := hG.nonempty
  refine ⟨fun heq ↦ ?_, fun hreg ↦ hreg.signlessLapSpectralRadius_eq_two_mul_maxDegree⟩
  obtain ⟨x, hx_pos, _, heig⟩ := hG.exists_pos_unit_eigenvector_signlessLapSpectralRadius
  obtain ⟨u₀, _, hu₀_max⟩ := Finset.exists_max_image Finset.univ x Finset.univ_nonempty
  set m : ℝ := x u₀
  have hm_pos : 0 < m := hx_pos u₀
  have hx_le : ∀ w : V, x w ≤ m := fun w ↦ hu₀_max w (Finset.mem_univ w)
  have hstep : ∀ w : V, x w = m →
      G.degree w = G.maxDegree ∧ ∀ v : V, G.Adj w v → x v = m := by
    intro w hwm
    have hrow := congrFun heig w
    rw [signlessLapMatrix_mulVec_apply, Finset.sum_add_distrib, Finset.sum_const,
      card_neighborFinset_eq_degree, nsmul_eq_mul, Pi.smul_apply, smul_eq_mul, heq, hwm] at hrow
    have hsum_le : ∑ v ∈ G.neighborFinset w, x v ≤ (G.degree w : ℝ) * m := by
      calc ∑ v ∈ G.neighborFinset w, x v
          ≤ ∑ _v ∈ G.neighborFinset w, m :=
              Finset.sum_le_sum fun v _ ↦ hx_le v
        _ = (G.degree w : ℝ) * m := by
              rw [Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul]
    have hdeg_le : (G.degree w : ℝ) ≤ (G.maxDegree : ℝ) :=
      Nat.cast_le.mpr (G.degree_le_maxDegree w)
    have hdeg_eq : G.degree w = G.maxDegree := by
      have h2m : 2 * (G.maxDegree : ℝ) * m ≤ 2 * (G.degree w : ℝ) * m := by linarith
      have hle' : (G.maxDegree : ℝ) ≤ (G.degree w : ℝ) :=
        le_of_mul_le_mul_right (by linarith : (G.maxDegree : ℝ) * m ≤ (G.degree w : ℝ) * m)
          hm_pos
      exact Nat.cast_injective (R := ℝ) (le_antisymm hdeg_le hle')
    refine ⟨hdeg_eq, fun v hwv ↦ ?_⟩
    have hsum_eq : ∑ z ∈ G.neighborFinset w, (m - x z) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, card_neighborFinset_eq_degree, nsmul_eq_mul,
        hdeg_eq]
      rw [hdeg_eq] at hrow
      linarith
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun z _ ↦ sub_nonneg.mpr (hx_le z)).mp hsum_eq
    exact (sub_eq_zero.mp (hzero v ((G.mem_neighborFinset w v).mpr hwv))).symm
  have hx_const : ∀ w : V, x w = m := fun w ↦
    walk_mem_of_adj_closed (S := {z : V | x z = m})
      (fun a b hab ha ↦ (hstep a ha).2 b hab) (hG u₀ w).some rfl
  exact ⟨G.maxDegree, fun w ↦ (hstep w (hx_const w)).1⟩

/-- Strict maximum-degree bound for connected non-regular finite simple graphs: if `G` is
connected and not regular, then `G.signlessLapSpectralRadius < 2 * G.maxDegree`. -/
theorem Connected.signlessLapSpectralRadius_lt_two_mul_maxDegree_of_not_isRegular
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (hreg : ¬ G.IsRegular) :
    G.signlessLapSpectralRadius < 2 * (G.maxDegree : ℝ) :=
  G.signlessLapSpectralRadius_le_two_mul_maxDegree.lt_of_ne
    (mt hG.signlessLapSpectralRadius_eq_two_mul_maxDegree_iff.mp hreg)

end MaxDegreeBound

/-! ### 2. Quadratic Signless Laplacian Perturbation Formulas -/

section Perturbation

variable {V : Type*} [Fintype V]

/-- Edge-switching quadratic perturbation formula for the signless Laplacian:
`x ⬝ᵥ ((H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x)` equals the edge-weight sum over
added edges `H.edgeFinset \ G.edgeFinset` minus deleted edges `G.edgeFinset \ H.edgeFinset`. -/
theorem dotProduct_signlessLapMatrix_sub_mulVec_eq_sum_sdiff_edgeFinset [DecidableEq V]
    (G H : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel H.Adj] (x : V → ℝ) :
    x ⬝ᵥ ((H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) =
      (∑ e ∈ H.edgeFinset \ G.edgeFinset,
          Sym2.lift ⟨fun a b ↦ (x a + x b) ^ 2, fun a b ↦ by simp only [add_comm]⟩ e) -
        ∑ e ∈ G.edgeFinset \ H.edgeFinset,
          Sym2.lift ⟨fun a b ↦ (x a + x b) ^ 2, fun a b ↦ by simp only [add_comm]⟩ e := by
  let f : Sym2 V → ℝ :=
    Sym2.lift ⟨fun a b ↦ (x a + x b) ^ 2, fun a b ↦ by simp only [add_comm]⟩
  rw [Matrix.sub_mulVec, dotProduct_sub,
    H.dotProduct_mulVec_signlessLapMatrix_self x,
    G.dotProduct_mulVec_signlessLapMatrix_self x]
  change (∑ e ∈ H.edgeFinset, f e) - (∑ e ∈ G.edgeFinset, f e) =
    (∑ e ∈ H.edgeFinset \ G.edgeFinset, f e) - ∑ e ∈ G.edgeFinset \ H.edgeFinset, f e
  have hH : ∑ e ∈ H.edgeFinset, f e =
      (∑ e ∈ H.edgeFinset \ G.edgeFinset, f e) +
        ∑ e ∈ H.edgeFinset ∩ G.edgeFinset, f e := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter H.edgeFinset G.edgeFinset),
      Finset.sdiff_union_inter]
  have hG : ∑ e ∈ G.edgeFinset, f e =
      (∑ e ∈ G.edgeFinset \ H.edgeFinset, f e) +
        ∑ e ∈ H.edgeFinset ∩ G.edgeFinset, f e := by
    rw [Finset.inter_comm,
      ← Finset.sum_union (Finset.disjoint_sdiff_inter G.edgeFinset H.edgeFinset),
      Finset.sdiff_union_inter]
  linarith

/-- Strict quadratic signless Laplacian perturbation comparison: if a nonzero eigenvector `x` of
`Q(G)` for `q(G)` satisfies `0 < x ⬝ᵥ ((Q(H) - Q(G)) *ᵥ x)`, then
`G.signlessLapSpectralRadius < H.signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_lt_of_quad_sub_pos [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {x : V → ℝ}
    (hx_ne : x ≠ 0) (hx : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (hpos : 0 < x ⬝ᵥ ((H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x)) :
    G.signlessLapSpectralRadius < H.signlessLapSpectralRadius := by
  have hxx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx_ne
  rw [Matrix.sub_mulVec, dotProduct_sub, hx, dotProduct_smul, smul_eq_mul] at hpos
  have hray := H.signlessLapSpectralRadius_dotProduct_mulVec_le x
  exact lt_of_mul_lt_mul_right (by linarith : G.signlessLapSpectralRadius * (x ⬝ᵥ x) < _)
    hxx_pos.le

/-- Strict signless Laplacian comparison under nonnegative quadratic perturbation: if `x` is a
nonzero eigenvector of `Q(G)` for `q(G)` such that `0 ≤ x ⬝ᵥ ((Q(H) - Q(G)) *ᵥ x)` and
`(Q(G) *ᵥ x) u < (Q(H) *ᵥ x) u` at some vertex `u`, then
`G.signlessLapSpectralRadius < H.signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_lt_of_quad_sub_nonneg_of_row_lt [Nonempty V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj] {x : V → ℝ}
    (hx_ne : x ≠ 0) (hx : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (hnn : 0 ≤ x ⬝ᵥ ((H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x))
    {u : V} (hlt : (G.signlessLapMatrix ℝ *ᵥ x) u < (H.signlessLapMatrix ℝ *ᵥ x) u) :
    G.signlessLapSpectralRadius < H.signlessLapSpectralRadius := by
  have hxx_pos : 0 < x ⬝ᵥ x := by
    simpa only [star_trivial] using (Matrix.dotProduct_self_star_pos_iff (v := x)).mpr hx_ne
  rw [Matrix.sub_mulVec, dotProduct_sub, hx, dotProduct_smul, smul_eq_mul] at hnn
  have hq_le : G.signlessLapSpectralRadius ≤ H.signlessLapSpectralRadius := by
    refine H.le_signlessLapSpectralRadius_of_dotProduct_mulVec hx_ne ?_
    linarith
  refine hq_le.lt_of_ne fun heq ↦ ?_
  have hH_ray := H.signlessLapSpectralRadius_dotProduct_mulVec_le x
  have hH_att :
      x ⬝ᵥ (H.signlessLapMatrix ℝ *ᵥ x) =
        (H.isSymm_signlessLapMatrix ℝ).maxEigenvalue * (x ⬝ᵥ x) := by
    rw [← H.signlessLapSpectralRadius_eq_maxEigenvalue]
    exact le_antisymm hH_ray (by rw [← heq]; linarith)
  have hHeig : H.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x := by
    rw [heq, H.signlessLapSpectralRadius_eq_maxEigenvalue]
    exact (H.isSymm_signlessLapMatrix ℝ).mulVec_eq_maxEigenvalue_smul_of_dotProduct hH_att
  have hrow_eq : (H.signlessLapMatrix ℝ *ᵥ x) u = (G.signlessLapMatrix ℝ *ᵥ x) u := by
    rw [hHeig, hx]
  exact hlt.ne hrow_eq.symm

end Perturbation

/-! ### 3. Signless Laplacian Edge-Rotation Theorem (Hong–Zhang 2005) -/

section RotateEdges

variable {V : Type*}

private lemma sym2_mk_injOn {p : V} {s : Set V} (hs : ∀ a ∈ s, a ≠ p) :
    Set.InjOn (fun w ↦ s(p, w)) s := fun a ha b _ hab ↦ by
  simp only [Sym2.eq, Sym2.rel_iff', Prod.mk.injEq, Prod.swap_prod_mk] at hab
  rcases hab with ⟨_, rfl⟩ | ⟨_, h⟩
  · rfl
  · exact absurd h (hs a ha)

private lemma rotateEdges_edgeFinset_sdiff [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (u v : V) (S : Set V) [DecidableRel G.Adj] [DecidableRel (G.rotateEdges u v S).Adj]
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    (G.rotateEdges u v S).edgeFinset \ G.edgeFinset =
      (Finset.univ.filter fun w ↦
        w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u))).image (fun w ↦ s(u, w)) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, rotateEdges_adj, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_sdiff,
      mem_neighborSet, Set.mem_insert_iff, not_or, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    constructor
    · rintro ⟨hrot, hnab⟩
      rcases hrot with
        ⟨hab, _⟩ | ⟨rfl, hbS, hvb, hbu, hnub⟩ | ⟨rfl, haS, hva, hau, hnua⟩
      · exact absurd hab hnab
      · exact ⟨b, ⟨hbS, hvb, hbu, hnub⟩, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨a, ⟨haS, hva, hau, hnua⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, ⟨hwS, hvw, hwu, hnuw⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨Or.inr (Or.inl ⟨rfl, hwS, hvw, hwu, hnuw⟩), hnuw⟩
      · exact ⟨Or.inr (Or.inr ⟨rfl, hwS, hvw, hwu, hnuw⟩), fun h ↦ hnuw h.symm⟩

private lemma edgeFinset_sdiff_rotateEdges [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (u v : V) (S : Set V) [DecidableRel G.Adj] [DecidableRel (G.rotateEdges u v S).Adj]
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    G.edgeFinset \ (G.rotateEdges u v S).edgeFinset =
      (Finset.univ.filter fun w ↦
        w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u))).image (fun w ↦ s(v, w)) := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Finset.mem_sdiff, mem_edgeFinset, mem_edgeSet, rotateEdges_adj, Finset.mem_image,
      Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff, Set.mem_sdiff,
      mem_neighborSet, Set.mem_insert_iff, not_or, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
      Prod.swap_prod_mk]
    constructor
    · rintro ⟨hab, hnrot1, _, _⟩
      by_contra hnot
      refine hnrot1 ⟨hab, ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩⟩
      · rcases h1 with ⟨rfl, hbS, hvb, hbu, hnub⟩
        exact hnot ⟨b, ⟨hbS, hvb, hbu, hnub⟩, Or.inl ⟨rfl, rfl⟩⟩
      · rcases h2 with ⟨rfl, haS, hva, hau, hnua⟩
        exact hnot ⟨a, ⟨haS, hva, hau, hnua⟩, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨w, ⟨hwS, hvw, hwu, hnuw⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact ⟨hvw,
          ⟨fun ⟨_, hndel, _⟩ ↦ hndel ⟨rfl, hwS, hvw, hwu, hnuw⟩,
           fun ⟨rfl, _, _, _, _⟩ ↦ hnuw hvw, fun ⟨rfl, _, _, _, _⟩ ↦ hwu rfl⟩⟩
      · exact ⟨hvw.symm,
          ⟨fun ⟨_, _, hndel⟩ ↦ hndel ⟨rfl, hwS, hvw, hwu, hnuw⟩,
           fun ⟨rfl, _, _, _, _⟩ ↦ hwu rfl, fun ⟨rfl, _, _, _, _⟩ ↦ hnuw hvw⟩⟩

private lemma rotateEdges_injOn_u [Fintype V] (G : SimpleGraph V) (u v : V) (S : Set V)
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    Set.InjOn (fun w ↦ s(u, w))
      ((Finset.univ.filter fun w ↦
        w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)) : Finset V) : Set V) :=
  sym2_mk_injOn fun _ ha ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_sdiff, Set.mem_insert_iff, not_or] at ha
    exact ha.2.2.1

private lemma rotateEdges_injOn_v [Fintype V] (G : SimpleGraph V) (u v : V) (S : Set V)
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] :
    Set.InjOn (fun w ↦ s(v, w))
      ((Finset.univ.filter fun w ↦
        w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)) : Finset V) : Set V) :=
  sym2_mk_injOn fun _ ha ↦ by
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_sdiff, mem_neighborSet] at ha
    exact ha.2.1.ne'

/-- Exact quadratic-form perturbation identity for `Q(G.rotateEdges u v S) - Q(G)`. -/
theorem dotProduct_signlessLapMatrix_rotateEdges_sub_mulVec_self [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (u v : V) (S : Set V) [DecidableRel G.Adj]
    [DecidableRel (G.rotateEdges u v S).Adj]
    [DecidablePred (· ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u)))] (x : V → ℝ) :
    x ⬝ᵥ (((G.rotateEdges u v S).signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) =
      (x u - x v) *
        ∑ w ∈ Finset.univ.filter (fun w ↦
          w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u))), (x u + x v + 2 * x w) := by
  classical
  rw [dotProduct_signlessLapMatrix_sub_mulVec_eq_sum_sdiff_edgeFinset,
    rotateEdges_edgeFinset_sdiff G u v S, edgeFinset_sdiff_rotateEdges G u v S,
    Finset.sum_image (rotateEdges_injOn_u G u v S),
    Finset.sum_image (rotateEdges_injOn_v G u v S)]
  simp only [Sym2.lift_mk, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  ring

/-- **Hong–Zhang edge-rotation theorem (positive-eigenvector form)**: if `x` is a strictly
positive eigenvector of `Q(G)` for `q(G)` with `x v ≤ x u`, and `S` is a nonempty subset of
`G.neighborSet v \ insert u (G.neighborSet u)`, then
`G.signlessLapSpectralRadius < (G.rotateEdges u v S).signlessLapSpectralRadius`. -/
theorem signlessLapSpectralRadius_lt_rotateEdges [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} {S : Set V}
    [DecidableRel (G.rotateEdges u v S).Adj] {x : V → ℝ}
    (hx_pos : ∀ i, 0 < x i)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (hvu : x v ≤ x u) (hS : S ⊆ G.neighborSet v \ insert u (G.neighborSet u))
    (hS_ne : S.Nonempty) :
    G.signlessLapSpectralRadius < (G.rotateEdges u v S).signlessLapSpectralRadius := by
  classical
  let H := G.rotateEdges u v S
  let Tfin : Finset V := Finset.univ.filter fun w ↦
    w ∈ S ∩ (G.neighborSet v \ insert u (G.neighborSet u))
  obtain ⟨w₀, hw₀S⟩ := hS_ne
  have : Nonempty V := ⟨w₀⟩
  have hw₀T : w₀ ∈ Tfin :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ w₀, ⟨hw₀S, hS hw₀S⟩⟩
  have hx_ne : x ≠ 0 := Function.ne_iff.mpr ⟨w₀, (hx_pos w₀).ne'⟩
  have hsum_pos : 0 < ∑ w ∈ Tfin, (x u + x v + 2 * x w) := by
    have hterm_nn : ∀ w : V, 0 ≤ x u + x v + 2 * x w := fun w ↦ by
      linarith [hx_pos u, hx_pos v, hx_pos w]
    have hw₀_pos : 0 < x u + x v + 2 * x w₀ := by linarith [hx_pos u, hx_pos v, hx_pos w₀]
    exact lt_of_lt_of_le hw₀_pos (Finset.single_le_sum (fun w _ ↦ hterm_nn w) hw₀T)
  have hquad :
      x ⬝ᵥ ((H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) =
        (x u - x v) * ∑ w ∈ Tfin, (x u + x v + 2 * x w) :=
    dotProduct_signlessLapMatrix_rotateEdges_sub_mulVec_self G u v S x
  have hnn : 0 ≤ x ⬝ᵥ ((H.signlessLapMatrix ℝ - G.signlessLapMatrix ℝ) *ᵥ x) := by
    rw [hquad]
    exact mul_nonneg (sub_nonneg.mpr hvu) hsum_pos.le
  have hnbr_u : H.neighborFinset u = G.neighborFinset u ∪ Tfin := by
    ext w
    simpa [H, Tfin, mem_neighborSet] using Set.ext_iff.mp (G.rotateEdges_neighborSet_u u v S) w
  have hdisj : Disjoint (G.neighborFinset u) Tfin := by
    rw [Finset.disjoint_left]
    intro w hwu hwT
    simp only [Tfin, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_inter_iff,
      Set.mem_sdiff, Set.mem_insert_iff, not_or] at hwT
    rw [mem_neighborFinset] at hwu
    exact hwT.2.2.2 hwu
  have hrow_lt : (G.signlessLapMatrix ℝ *ᵥ x) u < (H.signlessLapMatrix ℝ *ᵥ x) u := by
    rw [signlessLapMatrix_mulVec_apply, signlessLapMatrix_mulVec_apply, hnbr_u,
      Finset.sum_union hdisj]
    have hsum_T_pos : 0 < ∑ w ∈ Tfin, (x u + x w) :=
      lt_of_lt_of_le (add_pos (hx_pos u) (hx_pos w₀))
        (Finset.single_le_sum (fun w _ ↦ (add_pos (hx_pos u) (hx_pos w)).le) hw₀T)
    linarith
  exact signlessLapSpectralRadius_lt_of_quad_sub_nonneg_of_row_lt hx_ne hx_eig hnn hrow_lt

/-- **Hong–Zhang edge-rotation theorem (connected form)**: if `G` is connected, `x` is a
nonzero nonnegative eigenvector of `Q(G)` for `q(G)` with `x v ≤ x u`, and `S` is a nonempty
subset of `G.neighborSet v \ insert u (G.neighborSet u)`, then
`G.signlessLapSpectralRadius < (G.rotateEdges u v S).signlessLapSpectralRadius`. -/
theorem Connected.signlessLapSpectralRadius_lt_rotateEdges [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {u v : V} {S : Set V}
    [DecidableRel (G.rotateEdges u v S).Adj] {x : V → ℝ}
    (hx_nn : ∀ i, 0 ≤ x i) (hx_ne : x ≠ 0)
    (hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x)
    (hvu : x v ≤ x u) (hS : S ⊆ G.neighborSet v \ insert u (G.neighborSet u))
    (hS_ne : S.Nonempty) :
    G.signlessLapSpectralRadius < (G.rotateEdges u v S).signlessLapSpectralRadius :=
  SimpleGraph.signlessLapSpectralRadius_lt_rotateEdges G
    (hG.pos_of_signlessLapMatrix_mulVec_eq_smul hx_nn hx_ne hx_eig) hx_eig hvu hS hS_ne

end RotateEdges

/-! ### 4. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- Equality witness for the maximum-degree bound on `cycleGraph 4` (`C₄`): `C₄` is connected and
`2`-regular, so `(cycleGraph 4).signlessLapSpectralRadius = 2 * (cycleGraph 4).maxDegree = 4`. -/
theorem cycleGraph_four_signlessLapSpectralRadius_eq_two_mul_maxDegree :
    (cycleGraph 4).signlessLapSpectralRadius = 2 * ((cycleGraph 4).maxDegree : ℝ) ∧
      (cycleGraph 4).signlessLapSpectralRadius = 4 := by
  have hreg : (cycleGraph 4).IsRegularOfDegree 2 := by
    intro v
    rw [← card_neighborFinset_eq_degree]
    fin_cases v <;> decide
  have hconn : (cycleGraph 4).Connected := ⟨preconnected_cycleGraph⟩
  have h1 := hconn.signlessLapSpectralRadius_eq_two_mul_maxDegree_iff.mpr ⟨2, hreg⟩
  have h2 : (cycleGraph 4).signlessLapSpectralRadius = 4 := by
    simpa using hreg.signlessLapSpectralRadius_eq.trans (by norm_num)
  exact ⟨h1, h2⟩

/-- Non-regular connected strict-inequality witness for the maximum-degree bound on `pathGraph 3`
(`P₃`): `(pathGraph 3).signlessLapSpectralRadius < 2 * (pathGraph 3).maxDegree`. -/
theorem pathGraph_three_signlessLapSpectralRadius_lt_two_mul_maxDegree :
    (pathGraph 3).signlessLapSpectralRadius < 2 * ((pathGraph 3).maxDegree : ℝ) := by
  have hconn : (pathGraph 3).Connected := connected_pathGraph_add_one 2
  refine hconn.signlessLapSpectralRadius_lt_two_mul_maxDegree_of_not_isRegular fun ⟨d, hd⟩ ↦ ?_
  have h0 : (pathGraph 3).degree 0 = 1 := by decide
  have h1 : (pathGraph 3).degree 1 = 2 := by decide
  have hd0 := h0.symm.trans (hd 0)
  have hd1 := h1.symm.trans (hd 1)
  omega

/-- Strict edge-rotation increase witness on `pathGraph 4` (`P₄`): rotating `s(2, 3)` to
`s(1, 3)` yields `(pathGraph 4).signlessLapSpectralRadius <
((pathGraph 4).rotateEdges 1 2 {3}).signlessLapSpectralRadius`. -/
theorem pathGraph_four_signlessLapSpectralRadius_lt_rotateEdges :
    let _ := Classical.decRel ((pathGraph 4).rotateEdges 1 2 {3}).Adj
    (pathGraph 4).signlessLapSpectralRadius <
      ((pathGraph 4).rotateEdges 1 2 {3}).signlessLapSpectralRadius := by
  intro _
  have hconn : (pathGraph 4).Connected := connected_pathGraph_add_one 3
  have hq_gt2 : 2 < (pathGraph 4).signlessLapSpectralRadius := by
    let v : Fin 4 → ℝ := ![1, 2, 2, 1]
    have hv_ne : v ≠ 0 := fun h0 ↦ by have := congrFun h0 0; norm_num [v] at this
    have hv_ray := (pathGraph 4).le_signlessLapSpectralRadius_of_dotProduct_mulVec hv_ne
      (r := (3 : ℝ)) (by
        rw [(pathGraph 4).dotProduct_signlessLapMatrix_mulVec]
        simp only [v, dotProduct, Fin.sum_univ_four, pathGraph_adj]
        norm_num)
    linarith
  obtain ⟨x, hx_nn, hx1, heig⟩ :=
    (pathGraph 4).exists_unit_nonneg_eigenvector_signlessLapSpectralRadius
  have hx_ne : x ≠ 0 := fun h0 ↦ by simp [h0] at hx1
  have hrow : ∀ i : Fin 4,
      ∑ j ∈ (pathGraph 4).neighborFinset i, (x i + x j) =
        (pathGraph 4).signlessLapSpectralRadius * x i := fun i ↦ by
    simpa [signlessLapMatrix_mulVec_apply] using congrFun heig i
  have hr0 := hrow 0
  have hr1 := hrow 1
  have hr2 := hrow 2
  have hr3 := hrow 3
  have hn0 : (pathGraph 4).neighborFinset 0 = {1} := by decide
  have hn1 : (pathGraph 4).neighborFinset 1 = {0, 2} := by decide
  have hn2 : (pathGraph 4).neighborFinset 2 = {1, 3} := by decide
  have hn3 : (pathGraph 4).neighborFinset 3 = {2} := by decide
  rw [hn0, Finset.sum_singleton] at hr0
  rw [hn1, Finset.sum_pair (by decide)] at hr1
  rw [hn2, Finset.sum_pair (by decide)] at hr2
  rw [hn3, Finset.sum_singleton] at hr3
  set q := (pathGraph 4).signlessLapSpectralRadius
  have hx03 : (q - 1) * (x 0 - x 3) = x 1 - x 2 := by linarith
  have hx12 : (q - 1) * (x 1 - x 2) = x 0 - x 3 := by linarith
  have hmul : ((q - 1) ^ 2 - 1) * (x 0 - x 3) = 0 := by
    calc ((q - 1) ^ 2 - 1) * (x 0 - x 3)
        = (q - 1) * ((q - 1) * (x 0 - x 3)) - (x 0 - x 3) := by ring
      _ = (q - 1) * (x 1 - x 2) - (x 0 - x 3) := by rw [hx03]
      _ = 0 := by rw [hx12, sub_self]
  have hq_sq : (q - 1) ^ 2 - 1 ≠ 0 := by nlinarith
  have hx0_eq : x 0 - x 3 = 0 := (mul_eq_zero.mp hmul).resolve_left hq_sq
  have hx2_le_1 : x 2 ≤ x 1 := by
    have h12_eq : x 1 - x 2 = 0 := by rw [← hx03, hx0_eq, mul_zero]
    linarith
  have hS : ({3} : Set (Fin 4)) ⊆
      (pathGraph 4).neighborSet 2 \ insert 1 ((pathGraph 4).neighborSet 1) := by
    intro w hw
    rw [Set.mem_singleton_iff] at hw; subst hw
    simp [mem_neighborSet, pathGraph_adj]
  exact hconn.signlessLapSpectralRadius_lt_rotateEdges hx_nn hx_ne heig hx2_le_1 hS
    (Set.singleton_nonempty 3)

/-- Sharpness witness for connectedness in `Connected.signlessLapSpectralRadius_lt_rotateEdges`:
on `Fin 3 ⊕ Fin 3`, the disconnected graph `G = completeGraph (Fin 3) ⊕g pathGraph 3` admits a
nonzero nonnegative unit Perron eigenvector `x` with `x (.inr 1) ≤ x (.inr 0)` (`0 ≤ 0`) and
nonempty `S = {Sum.inr 2} ⊆ G.neighborSet (.inr 1) \ insert (.inr 0) (G.neighborSet (.inr 0))`,
yet `((G.rotateEdges (.inr 0) (.inr 1) {Sum.inr 2}).signlessLapSpectralRadius =
G.signlessLapSpectralRadius)`. -/
theorem completeThreeSumPathThree_signlessLapSpectralRadius_eq_rotateEdges :
    let _ := Classical.decRel (completeGraph (Fin 3) ⊕g pathGraph 3).Adj
    let _ := Classical.decRel ((completeGraph (Fin 3) ⊕g pathGraph 3).rotateEdges
      (Sum.inr 0) (Sum.inr 1) {Sum.inr 2}).Adj
    ∃ x : Fin 3 ⊕ Fin 3 → ℝ, (∀ i, 0 ≤ x i) ∧ x ≠ 0 ∧
      (completeGraph (Fin 3) ⊕g pathGraph 3).signlessLapMatrix ℝ *ᵥ x =
        (completeGraph (Fin 3) ⊕g pathGraph 3).signlessLapSpectralRadius • x ∧
      x (Sum.inr 1) ≤ x (Sum.inr 0) ∧
      ({Sum.inr 2} : Set (Fin 3 ⊕ Fin 3)) ⊆
        (completeGraph (Fin 3) ⊕g pathGraph 3).neighborSet (Sum.inr 1) \
          insert (Sum.inr 0) ((completeGraph (Fin 3) ⊕g pathGraph 3).neighborSet (Sum.inr 0)) ∧
      ((completeGraph (Fin 3) ⊕g pathGraph 3).rotateEdges
        (Sum.inr 0) (Sum.inr 1) {Sum.inr 2}).signlessLapSpectralRadius =
          (completeGraph (Fin 3) ⊕g pathGraph 3).signlessLapSpectralRadius := by
  intro _ _
  let G := completeGraph (Fin 3) ⊕g pathGraph 3
  let H := G.rotateEdges (Sum.inr 0) (Sum.inr 1) {Sum.inr 2}
  have hG_max : (G.maxDegree : ℝ) ≤ 2 := by
    refine Nat.cast_le.mpr (G.maxDegree_le_of_forall_degree_le 2 fun v ↦ ?_)
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    rcases v with i | i
    · let S : Finset (Fin 3 ⊕ Fin 3) :=
        ((Finset.univ : Finset (Fin 3)).erase i).map ⟨Sum.inl, Sum.inl_injective⟩
      have hsub : G.neighborSet (Sum.inl i) ⊆ (S : Set (Fin 3 ⊕ Fin 3)) := by
        rintro (j | j) hw
        · rw [mem_neighborSet] at hw
          have hne : i ≠ j := fun h ↦ G.ne_of_adj hw (congrArg Sum.inl h)
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr
            ⟨j, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, rfl⟩)
        · rw [mem_neighborSet] at hw
          exact absurd hw (not_adj_sum_inl_inr i j)
      refine (Set.ncard_le_ncard hsub S.finite_toSet).trans ?_
      rw [Set.ncard_coe_finset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    · let S : Finset (Fin 3 ⊕ Fin 3) :=
        ((Finset.univ : Finset (Fin 3)).erase i).map ⟨Sum.inr, Sum.inr_injective⟩
      have hsub : G.neighborSet (Sum.inr i) ⊆ (S : Set (Fin 3 ⊕ Fin 3)) := by
        rintro (j | j) hw
        · rw [mem_neighborSet] at hw
          exact absurd hw.symm (not_adj_sum_inl_inr j i)
        · rw [mem_neighborSet] at hw
          have hne : i ≠ j := fun h ↦ G.ne_of_adj hw (congrArg Sum.inr h)
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr
            ⟨j, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, rfl⟩)
      refine (Set.ncard_le_ncard hsub S.finite_toSet).trans ?_
      rw [Set.ncard_coe_finset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
  have hH_max : (H.maxDegree : ℝ) ≤ 2 := by
    refine Nat.cast_le.mpr (H.maxDegree_le_of_forall_degree_le 2 fun v ↦ ?_)
    rw [← card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, coe_neighborFinset]
    rcases v with i | i
    · let S : Finset (Fin 3 ⊕ Fin 3) :=
        ((Finset.univ : Finset (Fin 3)).erase i).map ⟨Sum.inl, Sum.inl_injective⟩
      have hsub : H.neighborSet (Sum.inl i) ⊆ (S : Set (Fin 3 ⊕ Fin 3)) := by
        rintro (j | j) hw
        · rw [mem_neighborSet] at hw
          have hne : i ≠ j := fun h ↦ H.ne_of_adj hw (congrArg Sum.inl h)
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr
            ⟨j, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, rfl⟩)
        · simp only [H, mem_neighborSet, rotateEdges_adj, Set.mem_singleton_iff] at hw
          rcases hw with ⟨hadj, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
          · exact absurd hadj (not_adj_sum_inl_inr i j)
          · cases h1
          · cases h2
      refine (Set.ncard_le_ncard hsub S.finite_toSet).trans ?_
      rw [Set.ncard_coe_finset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    · let S : Finset (Fin 3 ⊕ Fin 3) :=
        ((Finset.univ : Finset (Fin 3)).erase i).map ⟨Sum.inr, Sum.inr_injective⟩
      have hsub : H.neighborSet (Sum.inr i) ⊆ (S : Set (Fin 3 ⊕ Fin 3)) := by
        rintro (j | j) hw
        · simp only [H, mem_neighborSet, rotateEdges_adj, Set.mem_singleton_iff] at hw
          rcases hw with ⟨hadj, _⟩ | ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩
          · exact absurd hadj.symm (not_adj_sum_inl_inr j i)
          · cases h2
          · cases h1
        · rw [mem_neighborSet] at hw
          have hne : i ≠ j := fun h ↦ H.ne_of_adj hw (congrArg Sum.inr h)
          exact Finset.mem_coe.mpr (Finset.mem_map.mpr
            ⟨j, Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩, rfl⟩)
      refine (Set.ncard_le_ncard hsub S.finite_toSet).trans ?_
      rw [Set.ncard_coe_finset, Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
  let incl : completeGraph (Fin 3) →g G :=
    ⟨Sum.inl, fun {a b} hab ↦ sum_adj_inl.mpr hab⟩
  let inclH : completeGraph (Fin 3) →g H :=
    ⟨Sum.inl, fun {a b} hab ↦ by
      simp only [H, G, rotateEdges_adj]
      exact Or.inl ⟨sum_adj_inl.mpr hab, by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> cases h⟩⟩
  have hK3_q : (completeGraph (Fin 3)).signlessLapSpectralRadius = 4 := by
    simpa [completeGraph_eq_top] using (signlessLapSpectralRadius_top (V := Fin 3)).trans
      (by norm_num)
  have hG_eq : G.signlessLapSpectralRadius = 4 := by
    have h1 : 4 ≤ G.signlessLapSpectralRadius :=
      hK3_q ▸ incl.signlessLapSpectralRadius_le_of_injective Sum.inl_injective
    have h2 : G.signlessLapSpectralRadius ≤ 4 :=
      G.signlessLapSpectralRadius_le_two_mul_maxDegree.trans (by linarith)
    linarith
  have hH_eq : H.signlessLapSpectralRadius = 4 := by
    have h1 : 4 ≤ H.signlessLapSpectralRadius :=
      hK3_q ▸ inclH.signlessLapSpectralRadius_le_of_injective Sum.inl_injective
    have h2 : H.signlessLapSpectralRadius ≤ 4 :=
      H.signlessLapSpectralRadius_le_two_mul_maxDegree.trans (by linarith)
    linarith
  let x : Fin 3 ⊕ Fin 3 → ℝ := Sum.elim (fun _ ↦ 1) (fun _ ↦ 0)
  have hx_nn : ∀ i, 0 ≤ x i := by rintro (i | j) <;> simp [x]
  have hx_ne : x ≠ 0 := fun h0 ↦ by have := congrFun h0 (Sum.inl 0); simp [x] at this
  have hx_eig : G.signlessLapMatrix ℝ *ᵥ x = G.signlessLapSpectralRadius • x := by
    rw [hG_eq]
    ext (i | j)
    · rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul]
      let S : Finset (Fin 3 ⊕ Fin 3) :=
        ((Finset.univ : Finset (Fin 3)).erase i).map ⟨Sum.inl, Sum.inl_injective⟩
      have heq_set : G.neighborSet (Sum.inl i) = (S : Set (Fin 3 ⊕ Fin 3)) := by
        ext (k | k)
        · simp only [S, mem_neighborSet, Finset.mem_coe, Finset.mem_map, Finset.mem_erase,
            Finset.mem_univ, and_true, Function.Embedding.coeFn_mk]
          refine ⟨fun hadj ↦ ⟨k, (sum_adj_inl.mp hadj).symm, rfl⟩, ?_⟩
          rintro ⟨k', hne, hk⟩
          have hki : k' = k := Sum.inl.inj hk
          subst hki
          exact sum_adj_inl.mpr hne.symm
        · simp only [S, mem_neighborSet, Finset.mem_coe, Finset.mem_map, Finset.mem_erase,
            Finset.mem_univ, and_true, Function.Embedding.coeFn_mk]
          exact ⟨fun h ↦ absurd h (not_adj_sum_inl_inr i k), fun ⟨_, _, h⟩ ↦ by cases h⟩
      rw [Finset.sum_eq_card_nsmul (b := (2 : ℝ)) fun u hu ↦ by
        rw [mem_neighborFinset] at hu
        rcases u with k | k
        · simp [x]; norm_num
        · exact absurd hu (not_adj_sum_inl_inr i k)]
      rw [nsmul_eq_mul, ← Set.ncard_coe_finset, coe_neighborFinset, heq_set, Set.ncard_coe_finset,
        Finset.card_map, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin]
      simp [x]
      norm_num
    · rw [signlessLapMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_eq_zero fun u hu ↦ by
          rw [mem_neighborFinset] at hu
          rcases u with k | k
          · exact absurd hu.symm (not_adj_sum_inl_inr k j)
          · simp [x]]
      simp [x]
  have hsub :
      ({Sum.inr 2} : Set (Fin 3 ⊕ Fin 3)) ⊆
        G.neighborSet (Sum.inr 1) \ insert (Sum.inr 0) (G.neighborSet (Sum.inr 0)) := by
    intro w hw
    rw [Set.mem_singleton_iff] at hw; subst hw
    simp only [Set.mem_sdiff, mem_neighborSet, Set.mem_insert_iff, not_or]
    exact ⟨sum_adj_inr.mpr (by decide), by decide,
      fun h ↦ by have h' := sum_adj_inr.mp h; revert h'; decide⟩
  exact ⟨x, hx_nn, hx_ne, hx_eig, by simp [x], hsub, hH_eq.trans hG_eq.symm⟩

end Witnesses

end SimpleGraph
