/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.SimpleGraph.Energy
public import PaperLib.Combinatorics.SpectralGraph.OddCycleMoments
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius
public import TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic

import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Closed Four-Walks, Degree Squares, and Spectral Four-Cycle Counting

This module connects unoriented $4$-cycle counts (`SimpleGraph.cycleCount G 4`), unlabelled and
labelled subgraph copy counts of $C_4$ and $K_{1, 2}$, common-neighbor cardinalities
`#(G.neighborFinset u ∩ G.neighborFinset v)`, the second degree moment `∑ v, G.degree v ^ 2`, and
the fourth spectral moment `(G.adjMatrix ℝ ^ 4).trace = ∑ i, G.adjEigenvalues i ^ 4` on finite
simple graphs (re-exporting the second-moment trace identities
`SimpleGraph.trace_adjMatrix_sq_eq_two_mul_card_edgeFinset` and
`SimpleGraph.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset` from
`PaperLib.Combinatorics.SimpleGraph.Energy`, and `SimpleGraph.adjMatrix_sq_apply` from
`TauCeti.Combinatorics.SimpleGraph.AdjMatrix.Basic`).

## Main declarations

- **Four-cycle copy bridges and opposite-pair common-neighbor formulas**:
  `SimpleGraph.eight_mul_copyCount_cycleGraph_four_eq_labelledCopyCount`,
  `SimpleGraph.eight_mul_cycleCount_four_eq_labelledCopyCount_cycleGraph_four`,
  `SimpleGraph.cycleCount_four_eq_copyCount_cycleGraph_four`,
  `SimpleGraph.labelledCopyCount_cycleGraph_four_eq_two_mul_sum_choose_two`,
  `SimpleGraph.four_mul_cycleCount_four_eq_sum_choose_two`,
  `SimpleGraph.four_mul_copyCount_cycleGraph_four_eq_sum_choose_two`,
  `SimpleGraph.eight_mul_cycleCount_four_top`,
  `SimpleGraph.cycleCount_four_top`,
  `SimpleGraph.cycleCount_four_completeBipartiteGraph`.
- **Squared adjacency entries, cherry copies, and the second degree moment**:
  `SimpleGraph.adjMatrix_mul_self_apply`,
  `SimpleGraph.adjMatrix_sq_apply_self`,
  `SimpleGraph.sum_offDiag_card_commonNeighbors_eq_two_mul_sum_choose_two`,
  `SimpleGraph.copyCount_completeBipartiteGraph_fin_one_two`,
  `SimpleGraph.sum_sq_degree_eq_two_mul_card_edgeFinset_add_two_mul_sum_choose_two`,
  `SimpleGraph.sum_sq_degree_eq_two_mul_card_edgeFinset_add_two_mul_copyCount`.
- **Closed four-walk trace and spectral four-cycle counting formula**:
  `SimpleGraph.sum_card_closedWalks_four_eq`,
  `SimpleGraph.trace_adjMatrix_pow_four_eq`,
  `SimpleGraph.trace_adjMatrix_pow_four_eq_copyCount`,
  `SimpleGraph.trace_adjMatrix_pow_four_eq_add_sum_sq_degree_sub`,
  `SimpleGraph.sum_adjEigenvalues_pow_four_eq`,
  `SimpleGraph.eight_mul_cycleCount_four_eq`,
  `SimpleGraph.eight_mul_copyCount_cycleGraph_four_eq`,
  `SimpleGraph.cycleCount_four_eq`,
  `SimpleGraph.copyCount_cycleGraph_four_eq`.
- **Spectral radius lower bounds on $c_4(G)$**:
  `SimpleGraph.adjSpectralRadius_pow_four_sub_le_eight_mul_cycleCount_four`,
  `SimpleGraph.le_cycleCount_four_of_adjSpectralRadius`,
  `SimpleGraph.le_copyCount_cycleGraph_four_of_adjSpectralRadius`,
  `SimpleGraph.IsBipartite.le_eight_mul_cycleCount_four`,
  `SimpleGraph.IsBipartite.le_cycleCount_four`,
  `SimpleGraph.IsBipartite.le_eight_mul_copyCount_cycleGraph_four`,
  `SimpleGraph.IsBipartite.le_copyCount_cycleGraph_four`.
- **Concrete `[Nontrivial]` and sharpness witnesses**:
  `SimpleGraph.cycleCount_four_cycleGraph_four`,
  `SimpleGraph.copyCount_cycleGraph_four_self`,
  `SimpleGraph.trace_adjMatrix_pow_four_cycleGraph_four`,
  `SimpleGraph.cycleCount_four_top_fin_four`,
  `SimpleGraph.trace_adjMatrix_pow_four_top_fin_four`,
  `SimpleGraph.eight_mul_cycleCount_four_lt_two_mul_adjSpectralRadius_top_fin_four`,
  `SimpleGraph.cycleCount_four_completeBipartiteGraph_fin_one_three`,
  `SimpleGraph.trace_adjMatrix_pow_four_completeBipartiteGraph_fin_one_three`.

## References

* Yongtao Li, Hong Liu, Shengtong Zhang, *More on Nosal's spectral theorem: Books and
  $4$-cycles*, arXiv:2508.14366 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset
open scoped Matrix

namespace SimpleGraph

/-! ### 1. Combinatorial Binomial Helpers and Ordered Four-Cycle Tuples -/

section Helpers

private lemma two_mul_choose_two (c : ℕ) : 2 * c.choose 2 = c * (c - 1) := by
  rw [Nat.choose_two_right, Nat.mul_div_cancel' (Nat.even_mul_pred_self c).two_dvd]

private lemma sq_eq_add_two_mul_choose_two (c : ℕ) : c ^ 2 = c + 2 * c.choose 2 := by
  rw [two_mul_choose_two]
  rcases c with _ | c
  · rfl
  · simp only [Nat.add_sub_cancel]
    ring

private lemma card_sigma_erase {α : Type*} [DecidableEq α] (S : Finset α) :
    Fintype.card (Σ x : S, (S.erase x : Finset α)) = 2 * (#S).choose 2 := by
  rw [Fintype.card_sigma, two_mul_choose_two]
  have hterm : ∀ x : S, Fintype.card (S.erase x : Finset α) = #S - 1 := fun x ↦ by
    rw [Fintype.card_coe, Finset.card_erase_of_mem x.property]
  simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul]

private def FourCycleTuple {V : Type*} (G : SimpleGraph V) : Type _ :=
  {t : V × V × V × V //
    G.Adj t.1 t.2.1 ∧ G.Adj t.2.1 t.2.2.1 ∧ G.Adj t.2.2.1 t.2.2.2 ∧ G.Adj t.2.2.2 t.1 ∧
      t.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2}

private def copyCycleGraphFourEquivFourCycleTuple {V : Type*} (G : SimpleGraph V) :
    Copy (cycleGraph 4) G ≃ FourCycleTuple G where
  toFun f :=
    ⟨(f 0, f 1, f 2, f 3),
      f.toHom.map_rel (by decide : (cycleGraph 4).Adj 0 1),
      f.toHom.map_rel (by decide : (cycleGraph 4).Adj 1 2),
      f.toHom.map_rel (by decide : (cycleGraph 4).Adj 2 3),
      f.toHom.map_rel (by decide : (cycleGraph 4).Adj 3 0),
      f.injective.ne (by decide : (0 : Fin 4) ≠ 2),
      f.injective.ne (by decide : (1 : Fin 4) ≠ 3)⟩
  invFun t :=
    { toHom :=
        { toFun := ![t.val.1, t.val.2.1, t.val.2.2.1, t.val.2.2.2]
          map_rel' := by
            rcases t with ⟨⟨u, x, v, y⟩, hux, hxv, hvy, hyu, _, _⟩
            intro i j hij
            fin_cases i <;> fin_cases j
            · exact absurd hij (by decide)
            · exact hux
            · exact absurd hij (by decide)
            · exact hyu.symm
            · exact hux.symm
            · exact absurd hij (by decide)
            · exact hxv
            · exact absurd hij (by decide)
            · exact absurd hij (by decide)
            · exact hxv.symm
            · exact absurd hij (by decide)
            · exact hvy
            · exact hyu
            · exact absurd hij (by decide)
            · exact hvy.symm
            · exact absurd hij (by decide) }
      injective' := by
        rcases t with ⟨⟨u, x, v, y⟩, hux, hxv, hvy, hyu, huv, hxy⟩
        intro i j hij
        fin_cases i <;> fin_cases j
        · rfl
        · exact absurd hij hux.ne
        · exact absurd hij huv
        · exact absurd hij hyu.ne.symm
        · exact absurd hij hux.ne.symm
        · rfl
        · exact absurd hij hxv.ne
        · exact absurd hij hxy
        · exact absurd hij huv.symm
        · exact absurd hij hxv.ne.symm
        · rfl
        · exact absurd hij hvy.ne
        · exact absurd hij hyu.ne
        · exact absurd hij hxy.symm
        · exact absurd hij hvy.ne.symm
        · rfl }
  left_inv f := by
    ext i
    fin_cases i <;> rfl
  right_inv _ := rfl

private lemma isCycle_four_walk_of_tuple {V : Type*} {G : SimpleGraph V} {u x v y : V}
    (hux : G.Adj u x) (hxv : G.Adj x v) (hvy : G.Adj v y) (hyu : G.Adj y u)
    (huv : u ≠ v) (hxy : x ≠ y) :
    (Walk.cons hux (Walk.cons hxv (Walk.cons hvy (Walk.cons hyu .nil)))).IsCycle := by
  rw [Walk.cons_isCycle_iff]
  refine ⟨Walk.IsPath.mk' ?_, ?_⟩
  · simp [hxv.ne, hxy, hux.ne.symm, hvy.ne, huv.symm, hyu.ne]
  · simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil, or_false,
      Sym2.eq_iff]
    rintro ((⟨h1, _⟩ | ⟨h1, _⟩) | (⟨h1, _⟩ | ⟨_, h2⟩) | (⟨h1, _⟩ | ⟨_, h2⟩))
    · exact hux.ne h1
    · exact huv h1
    · exact huv h1
    · exact hxv.ne h2
    · exact hyu.ne.symm h1
    · exact hxy h2

private noncomputable def fourCycleTupleEquivCycleWalks {V : Type*} (G : SimpleGraph V) :
    FourCycleTuple G ≃ {z : Σ u : V, {w : G.Walk u u // w.length = 4} // z.2.val.IsCycle} := by
  let toWalk : FourCycleTuple G →
      {z : Σ u : V, {w : G.Walk u u // w.length = 4} // z.2.val.IsCycle} :=
    fun ⟨⟨u, x, v, y⟩, hux, hxv, hvy, hyu, huv, hxy⟩ ↦
      ⟨⟨u, ⟨Walk.cons hux (Walk.cons hxv (Walk.cons hvy (Walk.cons hyu .nil))), rfl⟩⟩,
        isCycle_four_walk_of_tuple hux hxv hvy hyu huv hxy⟩
  refine Equiv.ofBijective toWalk ⟨?_, ?_⟩
  · rintro ⟨⟨u₁, x₁, v₁, y₁⟩, h₁⟩ ⟨⟨u₂, x₂, v₂, y₂⟩, h₂⟩ heq
    have hu : u₁ = u₂ := congrArg (fun z ↦ z.val.1) heq
    subst hu
    have hw := (Sigma.ext_iff.mp (Subtype.ext_iff.mp heq)).2
    simp only [toWalk, heq_eq_eq, Subtype.ext_iff, Walk.cons.injEq] at hw
    obtain ⟨rfl, hw'⟩ := hw
    simp only [heq_eq_eq, Walk.cons.injEq] at hw'
    obtain ⟨rfl, hw''⟩ := hw'
    simp only [heq_eq_eq, Walk.cons.injEq] at hw''
    obtain ⟨rfl, _⟩ := hw''
    rfl
  · rintro ⟨⟨u, ⟨w, hlen⟩⟩, hc⟩
    rcases w with _ | ⟨hux, w₁⟩; · simp at hlen
    rcases w₁ with _ | ⟨hxv, w₂⟩; · simp at hlen
    rcases w₂ with _ | ⟨hvy, w₃⟩; · simp at hlen
    rcases w₃ with _ | ⟨hyu, w₄⟩; · simp at hlen
    rcases w₄ with _ | ⟨_, _⟩
    · have hnd := hc.support_nodup
      simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
        List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
      refine ⟨⟨(u, _, _, _), hux, hxv, hvy, hyu, Ne.symm hnd.2.1.2, hnd.1.2.1⟩, ?_⟩
      rfl
    · simp at hlen

private def fourCycleTupleEquivCommonNeighborSigma {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    FourCycleTuple G ≃
      Σ (u : V) (v : (Finset.univ.erase u : Finset V))
        (x : (G.neighborFinset u ∩ G.neighborFinset v.val : Finset V)),
        ((G.neighborFinset u ∩ G.neighborFinset v.val).erase x.val : Finset V) where
  toFun
    | ⟨(u, x, v, y), hux, hxv, hvy, hyu, huv, hxy⟩ =>
      ⟨u, ⟨v, Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩⟩,
        ⟨x, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset u x).mpr hux, (G.mem_neighborFinset v x).mpr hxv.symm⟩⟩,
        ⟨y, Finset.mem_erase.mpr ⟨hxy.symm, Finset.mem_inter.mpr
          ⟨(G.mem_neighborFinset u y).mpr hyu.symm, (G.mem_neighborFinset v y).mpr hvy⟩⟩⟩⟩
  invFun
    | ⟨u, ⟨v, hv⟩, ⟨x, hx⟩, ⟨y, hy⟩⟩ =>
      ⟨(u, x, v, y),
        (G.mem_neighborFinset u x).mp (Finset.mem_inter.mp hx).1,
        ((G.mem_neighborFinset v x).mp (Finset.mem_inter.mp hx).2).symm,
        (G.mem_neighborFinset v y).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).2,
        ((G.mem_neighborFinset u y).mp (Finset.mem_inter.mp (Finset.mem_erase.mp hy).2).1).symm,
        (Finset.mem_erase.mp hv).1.symm,
        (Finset.mem_erase.mp hy).1.symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

private lemma labelledCopyCount_eq_natCard_copy {U V : Type*} [Fintype U] [Fintype V]
    (F : SimpleGraph U) (G : SimpleGraph V) :
    G.labelledCopyCount F = Nat.card (Copy F G) := by
  rw [← card_injective_hom_eq_labelledCopyCount]
  exact Nat.card_congr
    { toFun := fun φ ↦ ⟨φ.val, φ.property⟩
      invFun := fun c ↦ ⟨c.toHom, c.injective'⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

end Helpers

/-! ### 2. Four-Cycle Copy Bridges and Opposite-Pair Common-Neighbor Formula -/

section FourCycleBridges

/-- Eight times the unlabelled `C₄`-copy count of a finite simple graph `G` equals its labelled
`C₄`-copy count. -/
theorem eight_mul_copyCount_cycleGraph_four_eq_labelledCopyCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    8 * G.copyCount (cycleGraph 4) = G.labelledCopyCount (cycleGraph 4) := by
  simpa using (G.labelledCopyCount_cycleGraph_eq (r := 4) (by decide)).symm

/-- Eight times the unoriented `4`-cycle count `G.cycleCount 4` equals the labelled `C₄`-copy count
`G.labelledCopyCount (cycleGraph 4)`. -/
theorem eight_mul_cycleCount_four_eq_labelledCopyCount_cycleGraph_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    8 * G.cycleCount 4 = G.labelledCopyCount (cycleGraph 4) := by
  have hwalk := G.card_isCycle_closedWalks_eq_two_mul 4
  have heq :
      Nat.card {z : Σ u : V, {w : G.Walk u u // w.length = 4} // z.2.val.IsCycle} =
        G.labelledCopyCount (cycleGraph 4) := by
    rw [labelledCopyCount_eq_natCard_copy]
    exact Nat.card_congr
      ((copyCycleGraphFourEquivFourCycleTuple G).trans (fourCycleTupleEquivCycleWalks G)).symm
  omega

/-- The unoriented `4`-cycle count `G.cycleCount 4` coincides with the unlabelled subgraph copy
count `G.copyCount (cycleGraph 4)`. -/
theorem cycleCount_four_eq_copyCount_cycleGraph_four {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    G.cycleCount 4 = G.copyCount (cycleGraph 4) := by
  have h1 := G.eight_mul_cycleCount_four_eq_labelledCopyCount_cycleGraph_four
  have h2 := G.eight_mul_copyCount_cycleGraph_four_eq_labelledCopyCount
  omega

/-- The labelled `C₄`-copy count of `G` equals twice the sum of `(#(N(u) ∩ N(v))).choose 2` over
all ordered pairs of distinct vertices `(u, v)`. -/
theorem labelledCopyCount_cycleGraph_four_eq_two_mul_sum_choose_two {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.labelledCopyCount (cycleGraph 4) =
      2 * ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2 := by
  rw [labelledCopyCount_eq_natCard_copy,
    Nat.card_congr
      ((copyCycleGraphFourEquivFourCycleTuple G).trans (fourCycleTupleEquivCommonNeighborSigma G)),
    Nat.card_eq_fintype_card, Fintype.card_sigma]
  have h_inner : ∀ u : V,
      Fintype.card
        (Σ (v : (Finset.univ.erase u : Finset V))
          (x : (G.neighborFinset u ∩ G.neighborFinset v.val : Finset V)),
          ((G.neighborFinset u ∩ G.neighborFinset v.val).erase x.val : Finset V)) =
      2 * ∑ v ∈ Finset.univ.erase u,
        (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2 := fun u ↦ by
    rw [Fintype.card_sigma]
    simp_rw [card_sigma_erase, ← Finset.mul_sum]
    congr 1
    exact Finset.sum_coe_sort (Finset.univ.erase u)
      (fun v ↦ (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2)
  simp_rw [h_inner, ← Finset.mul_sum]

/-- **Opposite-pair common-neighbor formula for $c_4(G)$**: four times `G.cycleCount 4` equals the
sum of `(#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2` over all ordered pairs of distinct
vertices `(u, v)`. -/
theorem four_mul_cycleCount_four_eq_sum_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * G.cycleCount 4 =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2 := by
  have h1 := G.eight_mul_cycleCount_four_eq_labelledCopyCount_cycleGraph_four
  have h2 := G.labelledCopyCount_cycleGraph_four_eq_two_mul_sum_choose_two
  omega

/-- Opposite-pair common-neighbor formula for `G.copyCount (cycleGraph 4)`. -/
theorem four_mul_copyCount_cycleGraph_four_eq_sum_choose_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    4 * G.copyCount (cycleGraph 4) =
      ∑ u : V, ∑ v ∈ Finset.univ.erase u,
        (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2 := by
  rw [← G.cycleCount_four_eq_copyCount_cycleGraph_four,
    G.four_mul_cycleCount_four_eq_sum_choose_two]

/-- On the complete graph `⊤ : SimpleGraph V`, eight times the `4`-cycle count equals the falling
factorial `(Fintype.card V).descFactorial 4`. -/
theorem eight_mul_cycleCount_four_top {V : Type*} [Fintype V] :
    8 * (⊤ : SimpleGraph V).cycleCount 4 = (Fintype.card V).descFactorial 4 := by
  rw [eight_mul_cycleCount_four_eq_labelledCopyCount_cycleGraph_four,
    ← card_injective_hom_eq_labelledCopyCount, card_injective_hom_top]
  simp [Nat.card_eq_fintype_card]

/-- On the complete graph `⊤ : SimpleGraph V`, the `4`-cycle count equals
`3 * (Fintype.card V).choose 4`. -/
theorem cycleCount_four_top {V : Type*} [Fintype V] :
    (⊤ : SimpleGraph V).cycleCount 4 = 3 * (Fintype.card V).choose 4 := by
  have h := eight_mul_cycleCount_four_top (V := V)
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h
  have hfac : Nat.factorial 4 = 24 := by decide
  rw [hfac] at h
  omega

/-- On the complete bipartite graph `completeBipartiteGraph α β`, the `4`-cycle count equals
`(Fintype.card α).choose 2 * (Fintype.card β).choose 2`. -/
theorem cycleCount_four_completeBipartiteGraph (α β : Type*) [Fintype α] [Fintype β] :
    (completeBipartiteGraph α β).cycleCount 4 =
      (Fintype.card α).choose 2 * (Fintype.card β).choose 2 := by
  rw [cycleCount_four_eq_copyCount_cycleGraph_four]
  have h := two_mul_mul_copyCount_cycleGraph_two_mul_completeBipartiteGraph
    (α := α) (β := β) (ℓ := 2) (by decide)
  have ha : (Fintype.card α).descFactorial 2 = 2 * (Fintype.card α).choose 2 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
  have hb : (Fintype.card β).descFactorial 2 = 2 * (Fintype.card β).choose 2 := by
    rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
  rw [show 2 * 2 = 4 from rfl, ha, hb] at h
  linarith

end FourCycleBridges

/-! ### 3. Squared Adjacency Entries, Cherries, and the Second Degree Moment -/

section SquaredAdjacency

variable {V R : Type*} [Fintype V] [DecidableEq V]

/-- Over any non-associative semiring `R`, the `(u, v)`-entry of `G.adjMatrix R * G.adjMatrix R`
equals the number of common neighbors `#(G.neighborFinset u ∩ G.neighborFinset v)`. -/
theorem adjMatrix_mul_self_apply [NonAssocSemiring R] (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) :
    (G.adjMatrix R * G.adjMatrix R) u v =
      (#(G.neighborFinset u ∩ G.neighborFinset v) : R) := by
  rw [adjMatrix_mul_apply]
  have hcongr :
      ∑ w ∈ G.neighborFinset u, G.adjMatrix R w v =
        ∑ w ∈ G.neighborFinset u, if w ∈ G.neighborFinset v then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [adjMatrix_apply, adj_comm]
  rw [hcongr, Finset.sum_boole, Finset.filter_mem_eq_inter]

/-- Over any semiring `R`, the diagonal `(u, u)`-entry of `G.adjMatrix R ^ 2` equals `G.degree u`.
-/
theorem adjMatrix_sq_apply_self [Semiring R] (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    (G.adjMatrix R ^ 2) u u = (G.degree u : R) := by
  rw [sq, G.adjMatrix_mul_self_apply_self]

/-- Double-counting common neighbors over all ordered off-diagonal pairs `(u, v)` yields twice the
sum of `(G.degree v).choose 2`. -/
theorem sum_offDiag_card_commonNeighbors_eq_two_mul_sum_choose_two (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ u : V, ∑ v ∈ Finset.univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v) =
      2 * ∑ v : V, (G.degree v).choose 2 := by
  have h1 : ∀ u v : V,
      #(G.neighborFinset u ∩ G.neighborFinset v) =
        ∑ w : V, if G.Adj w u ∧ G.Adj w v then 1 else 0 := fun u v ↦ by
    rw [Finset.sum_boole]
    congr 1
    ext w
    simp [adj_comm]
  have h2 :
      ∑ u : V, ∑ v ∈ Finset.univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v) =
        ∑ u : V, ∑ v : V, ∑ w : V, if v ≠ u ∧ G.Adj w u ∧ G.Adj w v then 1 else 0 := by
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have herase :
        ∑ v ∈ Finset.univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v) =
          ∑ v : V, if v ≠ u then #(G.neighborFinset u ∩ G.neighborFinset v) else 0 := by
      rw [← Finset.sum_filter]
      congr 1
      ext v
      simp
    rw [herase]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hvu : v = u
    · simp [hvu]
    · simp [hvu, h1]
  rw [h2]
  calc
    ∑ u : V, ∑ v : V, ∑ w : V, (if v ≠ u ∧ G.Adj w u ∧ G.Adj w v then 1 else 0)
        = ∑ u : V, ∑ w : V, ∑ v : V, (if v ≠ u ∧ G.Adj w u ∧ G.Adj w v then 1 else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ w : V, ∑ u : V, ∑ v : V, (if v ≠ u ∧ G.Adj w u ∧ G.Adj w v then 1 else 0) :=
          Finset.sum_comm
    _ = ∑ w : V, 2 * (G.degree w).choose 2 := by
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          have hw :
              (∑ u : V, ∑ v : V, if v ≠ u ∧ G.Adj w u ∧ G.Adj w v then 1 else 0) =
                ∑ u ∈ G.neighborFinset w, #((G.neighborFinset w).erase u) := by
            have hfu :
                ∑ u ∈ G.neighborFinset w, #((G.neighborFinset w).erase u) =
                  ∑ u : V, if G.Adj w u then #((G.neighborFinset w).erase u) else 0 := by
              rw [← Finset.sum_filter]
              congr 1
              ext u
              simp
            rw [hfu]
            refine Finset.sum_congr rfl fun u _ ↦ ?_
            by_cases hwu : G.Adj w u
            · simp only [hwu, true_and, ↓reduceIte, Finset.sum_boole, Nat.cast_id]
              congr 1
              ext v
              simp
            · simp [hwu]
          rw [hw]
          have hcard : ∀ u ∈ G.neighborFinset w,
              #((G.neighborFinset w).erase u) = G.degree w - 1 := fun u hu ↦ by
            rw [Finset.card_erase_of_mem hu, G.card_neighborFinset_eq_degree]
          rw [Finset.sum_congr rfl hcard, Finset.sum_const, G.card_neighborFinset_eq_degree,
            smul_eq_mul, two_mul_choose_two]
    _ = 2 * ∑ w : V, (G.degree w).choose 2 := (Finset.mul_sum _ _ _).symm

end SquaredAdjacency

section SecondDegreeMoment

private def copyCherryEquivSigmaNeighbors {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Copy (completeBipartiteGraph (Fin 1) (Fin 2)) G ≃
      Σ (w : V) (u : G.neighborFinset w), ((G.neighborFinset w).erase u.val : Finset V) where
  toFun f :=
    ⟨f (.inl 0),
      ⟨f (.inr 0), (G.mem_neighborFinset _ _).mpr (f.toHom.map_rel (by simp))⟩,
      ⟨f (.inr 1), Finset.mem_erase.mpr
        ⟨f.injective.ne (by decide),
          (G.mem_neighborFinset _ _).mpr (f.toHom.map_rel (by simp))⟩⟩⟩
  invFun
    | ⟨w, ⟨u, hu⟩, ⟨v, hv⟩⟩ =>
      { toHom :=
          { toFun := fun
              | .inl 0 => w
              | .inr 0 => u
              | .inr 1 => v
            map_rel' := by
              have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp hu
              have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp (Finset.mem_erase.mp hv).2
              rintro (⟨⟨i, hi⟩⟩ | ⟨j⟩) (⟨⟨i', hi'⟩⟩ | ⟨j'⟩) hadj
              · exact absurd hadj (by simp)
              · interval_cases i
                fin_cases j'
                · exact hwu
                · exact hwv
              · interval_cases i'
                fin_cases j
                · exact hwu.symm
                · exact hwv.symm
              · exact absurd hadj (by simp) }
        injective' := by
          have hwu : G.Adj w u := (G.mem_neighborFinset w u).mp hu
          have hwv : G.Adj w v := (G.mem_neighborFinset w v).mp (Finset.mem_erase.mp hv).2
          have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
          rintro (⟨⟨i, hi⟩⟩ | ⟨j⟩) (⟨⟨i', hi'⟩⟩ | ⟨j'⟩) heq
          · interval_cases i; interval_cases i'; rfl
          · interval_cases i
            fin_cases j'
            · exact absurd heq hwu.ne
            · exact absurd heq hwv.ne
          · interval_cases i'
            fin_cases j
            · exact absurd heq hwu.ne.symm
            · exact absurd heq hwv.ne.symm
          · fin_cases j <;> fin_cases j'
            · rfl
            · exact absurd heq hvu.symm
            · exact absurd heq hvu
            · rfl }
  left_inv f := by
    ext x
    rcases x with ⟨i, hi⟩ | j
    · interval_cases i; rfl
    · fin_cases j <;> rfl
  right_inv _ := rfl

private lemma card_aut_cherry :
    Nat.card (completeBipartiteGraph (Fin 1) (Fin 2) ≃g completeBipartiteGraph (Fin 1) (Fin 2)) =
      2 := by
  let K := completeBipartiteGraph (Fin 1) (Fin 2)
  let swapEquiv : (Fin 1 ⊕ Fin 2) ≃ (Fin 1 ⊕ Fin 2) :=
    { toFun := Sum.map id ![1, 0]
      invFun := Sum.map id ![1, 0]
      left_inv := fun x ↦ by
        rcases x with a | j
        · rfl
        · fin_cases j <;> rfl
      right_inv := fun x ↦ by
        rcases x with a | j
        · rfl
        · fin_cases j <;> rfl }
  let swapIso : K ≃g K :=
    { toEquiv := swapEquiv
      map_rel_iff' := by
        rintro (a | b) (a' | b') <;> simp [K, swapEquiv] }
  let e : Bool ≃ (K ≃g K) :=
    { toFun := fun b ↦ if b then swapIso else Iso.refl
      invFun := fun φ ↦ decide (φ (.inr 0) = .inr 1)
      left_inv := fun b ↦ by cases b <;> decide
      right_inv := fun φ ↦ by
        have h0 : φ (.inl 0) = .inl 0 := by
          rcases h : φ (.inl 0) with a | j
          · exact congrArg Sum.inl (Subsingleton.elim a 0)
          · have h1 : K.Adj (φ (.inl 0)) (φ (.inr 0)) := φ.map_rel_iff.mpr (by simp [K])
            have h2 : K.Adj (φ (.inl 0)) (φ (.inr 1)) := φ.map_rel_iff.mpr (by simp [K])
            rw [h] at h1 h2
            rcases hr0 : φ (.inr 0) with a0 | j0
            · rcases hr1 : φ (.inr 1) with a1 | j1
              · have heq : φ (.inr 0) = φ (.inr 1) := by
                  rw [hr0, hr1, Subsingleton.elim a0 a1]
                exact absurd (φ.injective heq) (by decide)
              · simp [K, hr1] at h2
            · simp [K, hr0] at h1
        have hr : ∀ j : Fin 2, ∃ j' : Fin 2, φ (.inr j) = .inr j' := fun j ↦ by
          have hadj : K.Adj (φ (.inl 0)) (φ (.inr j)) := φ.map_rel_iff.mpr (by simp [K])
          rw [h0] at hadj
          rcases hrj : φ (.inr j) with a | j'
          · rw [hrj] at hadj; simp [K] at hadj
          · exact ⟨j', rfl⟩
        obtain ⟨j0, hj0⟩ := hr 0
        obtain ⟨j1, hj1⟩ := hr 1
        have hne : j0 ≠ j1 := fun h ↦ by
          have heq : φ (.inr 0) = φ (.inr 1) := by rw [hj0, hj1, h]
          exact absurd (φ.injective heq) (by decide)
        fin_cases j0 <;> fin_cases j1
        · exact absurd rfl hne
        · ext x
          rcases x with a | j
          · rw [Subsingleton.elim a 0]; simp [hj0, h0]
          · fin_cases j <;> simp [hj0, hj1]
        · ext x
          rcases x with a | j
          · rw [Subsingleton.elim a 0]; simp [hj0, h0, swapIso, swapEquiv]
          · fin_cases j <;> simp [hj0, hj1, swapIso, swapEquiv]
        · exact absurd rfl hne }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The number of unlabelled copies of the cherry `K_{1, 2}` (`completeBipartiteGraph (Fin 1)
(Fin 2)`) in a finite simple graph `G` equals `∑ v : V, (G.degree v).choose 2`. -/
theorem copyCount_completeBipartiteGraph_fin_one_two {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.copyCount (completeBipartiteGraph (Fin 1) (Fin 2)) =
      ∑ v : V, (G.degree v).choose 2 := by
  classical
  have horb :=
    G.labelledCopyCount_eq_card_iso_mul_copyCount (completeBipartiteGraph (Fin 1) (Fin 2))
  rw [card_aut_cherry] at horb
  have hlab : G.labelledCopyCount (completeBipartiteGraph (Fin 1) (Fin 2)) =
      2 * ∑ w : V, (G.degree w).choose 2 := by
    rw [labelledCopyCount_eq_natCard_copy, Nat.card_congr (copyCherryEquivSigmaNeighbors G),
      Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [card_sigma_erase, G.card_neighborFinset_eq_degree, ← Finset.mul_sum]
  omega

/-- **Second degree moment identity**: for every finite simple graph `G`,
`∑ v : V, G.degree v ^ 2 = 2 * #G.edgeFinset + 2 * ∑ v : V, (G.degree v).choose 2`. -/
theorem sum_sq_degree_eq_two_mul_card_edgeFinset_add_two_mul_sum_choose_two {V : Type*}
    [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, G.degree v ^ 2 =
      2 * #G.edgeFinset + 2 * ∑ v : V, (G.degree v).choose 2 := by
  simp_rw [sq_eq_add_two_mul_choose_two]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, G.sum_degrees_eq_twice_card_edges]

/-- Subgraph-copy form of the second degree moment identity:
`∑ v : V, G.degree v ^ 2 = 2 * #G.edgeFinset + 2 * G.copyCount K_{1, 2}`. -/
theorem sum_sq_degree_eq_two_mul_card_edgeFinset_add_two_mul_copyCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ v : V, G.degree v ^ 2 =
      2 * #G.edgeFinset + 2 * G.copyCount (completeBipartiteGraph (Fin 1) (Fin 2)) := by
  rw [G.copyCount_completeBipartiteGraph_fin_one_two,
    G.sum_sq_degree_eq_two_mul_card_edgeFinset_add_two_mul_sum_choose_two]

end SecondDegreeMoment

/-! ### 4. Closed Four-Walk Trace and Spectral Four-Cycle Counting Formula -/

section FourCycleTrace

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_sq_card_commonNeighbors_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, ∑ v : V, #(G.neighborFinset u ∩ G.neighborFinset v) ^ 2 =
      8 * G.cycleCount 4 + 2 * #G.edgeFinset + 4 * ∑ v : V, (G.degree v).choose 2 := by
  have hsplit : ∀ u : V,
      ∑ v : V, #(G.neighborFinset u ∩ G.neighborFinset v) ^ 2 =
        G.degree u ^ 2 +
          ∑ v ∈ Finset.univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v) ^ 2 := fun u ↦ by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ u), Finset.inter_self,
      G.card_neighborFinset_eq_degree]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hoff :
      (∑ u : V, ∑ v ∈ Finset.univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v) ^ 2) =
        8 * G.cycleCount 4 + 2 * ∑ v : V, (G.degree v).choose 2 := by
    have h_inner : ∀ u : V,
        (∑ v ∈ Finset.univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v) ^ 2) =
          (∑ v ∈ Finset.univ.erase u, #(G.neighborFinset u ∩ G.neighborFinset v)) +
            2 * ∑ v ∈ Finset.univ.erase u,
              (#(G.neighborFinset u ∩ G.neighborFinset v)).choose 2 := fun u ↦ by
      simp_rw [sq_eq_add_two_mul_choose_two, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp_rw [h_inner, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [G.sum_offDiag_card_commonNeighbors_eq_two_mul_sum_choose_two,
      ← G.four_mul_cycleCount_four_eq_sum_choose_two]
    omega
  rw [hoff, G.sum_sq_degree_eq_two_mul_card_edgeFinset_add_two_mul_sum_choose_two]
  omega

/-- **Closed four-walk decomposition**: for every finite simple graph `G`,
`Tr(A(G)^4) = 8 * c_4(G) + 2 * |E(G)| + 4 * ∑ v, (G.degree v).choose 2`. -/
theorem trace_adjMatrix_pow_four_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ ^ 4).trace =
      8 * (G.cycleCount 4 : ℝ) + 2 * (#G.edgeFinset : ℝ) +
        4 * ∑ v : V, ((G.degree v).choose 2 : ℝ) := by
  have hpow : G.adjMatrix ℝ ^ 4 = G.adjMatrix ℝ ^ 2 * G.adjMatrix ℝ ^ 2 := by
    rw [← pow_add]
  have hcard : ∀ x y : V,
      Fintype.card (G.commonNeighbors x y) = #(G.neighborFinset x ∩ G.neighborFinset y) := by
    intro x y
    rw [Fintype.card_subtype]
    congr 1
    ext w
    simp [mem_commonNeighbors]
  have htr :
      (G.adjMatrix ℝ ^ 4).trace =
        ((∑ u : V, ∑ v : V, #(G.neighborFinset u ∩ G.neighborFinset v) ^ 2 : ℕ) : ℝ) := by
    rw [hpow, Matrix.trace, Nat.cast_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [G.adjMatrix_sq_apply u v, G.adjMatrix_sq_apply v u, hcard u v, hcard v u,
      Finset.inter_comm (G.neighborFinset v)]
    push_cast
    ring
  rw [htr, G.sum_sq_card_commonNeighbors_eq]
  push_cast
  ring

/-- Closed-walk cardinality form of `SimpleGraph.trace_adjMatrix_pow_four_eq`. -/
theorem sum_card_closedWalks_four_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ u : V, Fintype.card {w : G.Walk u u // w.length = 4} =
      8 * G.cycleCount 4 + 2 * #G.edgeFinset + 4 * ∑ v : V, (G.degree v).choose 2 := by
  have h := (G.trace_adjMatrix_pow_eq_card_closedWalks 4).symm.trans G.trace_adjMatrix_pow_four_eq
  exact_mod_cast h

/-- Subgraph-copy decomposition of `(G.adjMatrix ℝ ^ 4).trace` into `C₄`, `K₂`, and `K_{1, 2}`
copies: `Tr(A(G)^4) = 8 * copy(C₄, G) + 2 * copy(K₂, G) + 4 * copy(K_{1, 2}, G)`. -/
theorem trace_adjMatrix_pow_four_eq_copyCount (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.adjMatrix ℝ ^ 4).trace =
      8 * (G.copyCount (cycleGraph 4) : ℝ) + 2 * (G.copyCount (⊤ : SimpleGraph (Fin 2)) : ℝ) +
        4 * (G.copyCount (completeBipartiteGraph (Fin 1) (Fin 2)) : ℝ) := by
  rw [G.trace_adjMatrix_pow_four_eq, G.cycleCount_four_eq_copyCount_cycleGraph_four,
    G.copyCount_top_fin_two, G.copyCount_completeBipartiteGraph_fin_one_two, Nat.cast_sum]

/-- Second-degree-moment form of `(G.adjMatrix ℝ ^ 4).trace`:
`Tr(A(G)^4) = 8 * c_4(G) + 2 * ∑ v, d(v)^2 - 2 * |E(G)|`. -/
theorem trace_adjMatrix_pow_four_eq_add_sum_sq_degree_sub (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.adjMatrix ℝ ^ 4).trace =
      8 * (G.cycleCount 4 : ℝ) + 2 * ∑ v : V, (G.degree v : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ) := by
  have hdeg :
      ∑ v : V, (G.degree v : ℝ) ^ 2 =
        2 * (#G.edgeFinset : ℝ) + 2 * ∑ v : V, ((G.degree v).choose 2 : ℝ) := by
    exact_mod_cast G.sum_sq_degree_eq_two_mul_card_edgeFinset_add_two_mul_sum_choose_two
  linarith [G.trace_adjMatrix_pow_four_eq]

/-- Fourth adjacency spectral moment formula in terms of `G.cycleCount 4`, vertex degree squares,
and `#G.edgeFinset`. -/
theorem sum_adjEigenvalues_pow_four_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 4 =
      8 * (G.cycleCount 4 : ℝ) + 2 * ∑ v : V, (G.degree v : ℝ) ^ 2 - 2 * (#G.edgeFinset : ℝ) := by
  rw [← G.trace_adjMatrix_pow_eq_sum_adjEigenvalues_pow 4,
    G.trace_adjMatrix_pow_four_eq_add_sum_sq_degree_sub]

/-- **Spectral four-cycle counting identity (cleared-denominator form)**:
`8 * c_4(G) = ∑ i, (λ_i(G)^4 + λ_i(G)^2) - 2 * ∑ v, d(v)^2`. -/
theorem eight_mul_cycleCount_four_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    8 * (G.cycleCount 4 : ℝ) =
      ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i ^ 4 + G.adjEigenvalues i ^ 2) -
        2 * ∑ v : V, (G.degree v : ℝ) ^ 2 := by
  rw [Finset.sum_add_distrib, G.sum_adjEigenvalues_pow_four_eq,
    G.sum_adjEigenvalues_sq_eq_two_mul_card_edgeFinset]
  ring

/-- Cleared-denominator spectral four-cycle counting identity for `G.copyCount (cycleGraph 4)`. -/
theorem eight_mul_copyCount_cycleGraph_four_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    8 * (G.copyCount (cycleGraph 4) : ℝ) =
      ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i ^ 4 + G.adjEigenvalues i ^ 2) -
        2 * ∑ v : V, (G.degree v : ℝ) ^ 2 := by
  rw [← G.cycleCount_four_eq_copyCount_cycleGraph_four, G.eight_mul_cycleCount_four_eq]

/-- **Spectral four-cycle counting formula**:
`c_4(G) = (1 / 8) * ∑ i, (λ_i(G)^4 + λ_i(G)^2) - (1 / 4) * ∑ v, d(v)^2`. -/
theorem cycleCount_four_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.cycleCount 4 : ℝ) =
      (1 / 8 : ℝ) * ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i ^ 4 + G.adjEigenvalues i ^ 2) -
        (1 / 4 : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 := by
  linarith [G.eight_mul_cycleCount_four_eq]

/-- **Spectral four-cycle counting formula (`copyCount` form)**:
`copy(C₄, G) = (1 / 8) * ∑ i, (λ_i(G)^4 + λ_i(G)^2) - (1 / 4) * ∑ v, d(v)^2`. -/
theorem copyCount_cycleGraph_four_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (G.copyCount (cycleGraph 4) : ℝ) =
      (1 / 8 : ℝ) * ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i ^ 4 + G.adjEigenvalues i ^ 2) -
        (1 / 4 : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 := by
  rw [← G.cycleCount_four_eq_copyCount_cycleGraph_four, G.cycleCount_four_eq]

end FourCycleTrace

/-! ### 5. Spectral Radius Lower Bounds on $c_4(G)$ -/

section SpectralRadiusLowerBounds

variable {V : Type*} [Fintype V]

/-- For every finite simple graph `G` (unconditionally, including `IsEmpty V`),
`ρ(G)^4 + ρ(G)^2 - 2 * ∑ v, d(v)^2 ≤ 8 * c_4(G)`. -/
theorem adjSpectralRadius_pow_four_sub_le_eight_mul_cycleCount_four (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    G.adjSpectralRadius ^ 4 + G.adjSpectralRadius ^ 2 - 2 * ∑ v : V, (G.degree v : ℝ) ^ 2 ≤
      8 * (G.cycleCount 4 : ℝ) := by
  classical
  rcases isEmpty_or_nonempty V with hV | hV
  · rw [G.adjSpectralRadius_isEmpty]
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hc : 0 ≤ (G.cycleCount 4 : ℝ) := Nat.cast_nonneg _
    linarith
  · let i₀ : Fin (Fintype.card V) := ⟨0, Fintype.card_pos⟩
    have h0 : G.adjSpectralRadius = G.adjEigenvalues i₀ :=
      G.adjSpectralRadius_eq_adjEigenvalues_zero
    have hle :
        G.adjEigenvalues i₀ ^ 4 + G.adjEigenvalues i₀ ^ 2 ≤
          ∑ i : Fin (Fintype.card V), (G.adjEigenvalues i ^ 4 + G.adjEigenvalues i ^ 2) :=
      Finset.single_le_sum
        (f := fun i : Fin (Fintype.card V) ↦ G.adjEigenvalues i ^ 4 + G.adjEigenvalues i ^ 2)
        (fun i _ ↦ by positivity) (Finset.mem_univ i₀)
    rw [h0]
    linarith [G.eight_mul_cycleCount_four_eq]

/-- Normalized `(1 / 8)` spectral radius lower bound on `G.cycleCount 4` for an arbitrary finite
simple graph `G`. -/
theorem le_cycleCount_four_of_adjSpectralRadius (G : SimpleGraph V) [DecidableRel G.Adj] :
    (1 / 8 : ℝ) * (G.adjSpectralRadius ^ 4 + G.adjSpectralRadius ^ 2) -
        (1 / 4 : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 ≤
      (G.cycleCount 4 : ℝ) := by
  linarith [G.adjSpectralRadius_pow_four_sub_le_eight_mul_cycleCount_four]

/-- Normalized `(1 / 8)` spectral radius lower bound on `G.copyCount (cycleGraph 4)` for an
arbitrary finite simple graph `G`. -/
theorem le_copyCount_cycleGraph_four_of_adjSpectralRadius (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (1 / 8 : ℝ) * (G.adjSpectralRadius ^ 4 + G.adjSpectralRadius ^ 2) -
        (1 / 4 : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 ≤
      (G.copyCount (cycleGraph 4) : ℝ) := by
  rw [← G.cycleCount_four_eq_copyCount_cycleGraph_four]
  exact G.le_cycleCount_four_of_adjSpectralRadius

/-- **Bipartite spectral radius lower bound on $c_4(G)$**: for every finite bipartite simple graph
`G` (unconditional on `Fintype.card V`),
`2 * (ρ(G)^4 + ρ(G)^2) - 2 * ∑ v, d(v)^2 ≤ 8 * c_4(G)`. -/
theorem IsBipartite.le_eight_mul_cycleCount_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) :
    2 * (G.adjSpectralRadius ^ 4 + G.adjSpectralRadius ^ 2) -
        2 * ∑ v : V, (G.degree v : ℝ) ^ 2 ≤
      8 * (G.cycleCount 4 : ℝ) := by
  classical
  rcases subsingleton_or_nontrivial V with hsub | hnt
  · have hmat : G.adjMatrix ℝ = 0 := by
      ext u v
      simp only [adjMatrix_apply, Matrix.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
      intro huv
      exact huv.ne (Subsingleton.elim u v)
    have hρ : G.adjSpectralRadius = 0 := by
      rw [adjSpectralRadius_def, hmat, Matrix.realSpectralRadius_zero]
    have hsum_nn : 0 ≤ ∑ v : V, (G.degree v : ℝ) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hc_nn : 0 ≤ (G.cycleCount 4 : ℝ) := Nat.cast_nonneg _
    rw [hρ]
    linarith
  · have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
    let i₀ : Fin (Fintype.card V) := ⟨0, by omega⟩
    let i₁ : Fin (Fintype.card V) := Fin.rev i₀
    have hne : i₀ ≠ i₁ := by
      intro heq
      have hval := congrArg Fin.val heq
      simp only [i₀, i₁, Fin.val_rev] at hval
      omega
    have heig₀ : G.adjEigenvalues i₀ = G.adjSpectralRadius :=
      G.adjSpectralRadius_eq_adjEigenvalues_zero.symm
    have heig₁ : G.adjEigenvalues i₁ = -G.adjSpectralRadius := by
      rw [hG.adjEigenvalues_rev i₀, heig₀]
    let f : Fin (Fintype.card V) → ℝ := fun i ↦ G.adjEigenvalues i ^ 4 + G.adjEigenvalues i ^ 2
    have hsub_le : ∑ i ∈ ({i₀, i₁} : Finset (Fin (Fintype.card V))), f i ≤ ∑ i, f i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ by
        dsimp [f]; positivity
    have hpair :
        ∑ i ∈ ({i₀, i₁} : Finset (Fin (Fintype.card V))), f i =
          2 * (G.adjSpectralRadius ^ 4 + G.adjSpectralRadius ^ 2) := by
      rw [Finset.sum_pair hne]
      dsimp [f]
      rw [heig₀, heig₁]
      ring
    linarith [hpair ▸ hsub_le, G.eight_mul_cycleCount_four_eq]

/-- Normalized `(1 / 4)` bipartite spectral radius lower bound on `G.cycleCount 4`. -/
theorem IsBipartite.le_cycleCount_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) :
    (1 / 4 : ℝ) * (G.adjSpectralRadius ^ 4 + G.adjSpectralRadius ^ 2) -
        (1 / 4 : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 ≤
      (G.cycleCount 4 : ℝ) := by
  linarith [hG.le_eight_mul_cycleCount_four]

/-- Cleared-denominator bipartite spectral radius lower bound on `G.copyCount (cycleGraph 4)`. -/
theorem IsBipartite.le_eight_mul_copyCount_cycleGraph_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) :
    2 * (G.adjSpectralRadius ^ 4 + G.adjSpectralRadius ^ 2) -
        2 * ∑ v : V, (G.degree v : ℝ) ^ 2 ≤
      8 * (G.copyCount (cycleGraph 4) : ℝ) := by
  rw [← G.cycleCount_four_eq_copyCount_cycleGraph_four]
  exact hG.le_eight_mul_cycleCount_four

/-- Normalized `(1 / 4)` bipartite spectral radius lower bound on `G.copyCount (cycleGraph 4)`. -/
theorem IsBipartite.le_copyCount_cycleGraph_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsBipartite) :
    (1 / 4 : ℝ) * (G.adjSpectralRadius ^ 4 + G.adjSpectralRadius ^ 2) -
        (1 / 4 : ℝ) * ∑ v : V, (G.degree v : ℝ) ^ 2 ≤
      (G.copyCount (cycleGraph 4) : ℝ) := by
  rw [← G.cycleCount_four_eq_copyCount_cycleGraph_four]
  exact hG.le_cycleCount_four

end SpectralRadiusLowerBounds

/-! ### 6. Concrete `[Nontrivial]` and Sharpness Witnesses -/

section Witnesses

/-- The `4`-cycle `cycleGraph 4` has `cycleCount 4 = 1`. -/
theorem cycleCount_four_cycleGraph_four : (cycleGraph 4).cycleCount 4 = 1 := by
  have hpos : 0 < (cycleGraph 4).cycleCount 4 := by
    rw [cycleCount_four_eq_copyCount_cycleGraph_four, copyCount_pos]
    exact IsContained.rfl
  have hle : (cycleGraph 4).cycleCount 4 ≤ 1 := by
    rw [cycleCount_def, Finset.card_le_one]
    intro γ₁ h₁ γ₂ h₂
    rw [mem_cyclesOfLength] at h₁ h₂
    have heq_edges : ∀ γ : SimpleCycle (cycleGraph 4), γ.length = 4 →
        γ.edges = (cycleGraph 4).edgeFinset := fun γ hlen ↦ by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro e he
        exact (cycleGraph 4).mem_edgeFinset.mpr (γ.edges_subset_edgeSet he)
      · have hcard : #(cycleGraph 4).edgeFinset = 4 := by decide
        rw [hcard, ← SimpleCycle.length_def, hlen]
    exact SimpleCycle.ext ((heq_edges γ₁ h₁).trans (heq_edges γ₂ h₂).symm)
  omega

/-- The `4`-cycle `cycleGraph 4` contains exactly `1` unlabelled copy of itself. -/
theorem copyCount_cycleGraph_four_self : (cycleGraph 4).copyCount (cycleGraph 4) = 1 := by
  rw [← cycleCount_four_eq_copyCount_cycleGraph_four, cycleCount_four_cycleGraph_four]

/-- On `Fin 4`, `cycleGraph 4` satisfies `Tr(A(C₄)^4) = 32`. -/
theorem trace_adjMatrix_pow_four_cycleGraph_four :
    ((cycleGraph 4).adjMatrix ℝ ^ 4).trace = 32 := by
  rw [(cycleGraph 4).trace_adjMatrix_pow_four_eq, cycleCount_four_cycleGraph_four]
  have hedges : #(cycleGraph 4).edgeFinset = 4 := by decide
  have hdeg : ∀ v : Fin 4, ((cycleGraph 4).degree v).choose 2 = 1 := fun v ↦ by
    fin_cases v <;> decide
  rw [hedges]
  simp only [hdeg, Nat.cast_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- On `Fin 4`, the complete graph `⊤ : SimpleGraph (Fin 4)` (`K₄`) has `cycleCount 4 = 3`. -/
theorem cycleCount_four_top_fin_four : (⊤ : SimpleGraph (Fin 4)).cycleCount 4 = 3 := by
  rw [cycleCount_four_top, Fintype.card_fin]
  decide

/-- On `Fin 4`, the complete graph `⊤ : SimpleGraph (Fin 4)` (`K₄`) satisfies `Tr(A(K₄)^4) = 84`.
-/
theorem trace_adjMatrix_pow_four_top_fin_four :
    ((⊤ : SimpleGraph (Fin 4)).adjMatrix ℝ ^ 4).trace = 84 := by
  rw [(⊤ : SimpleGraph (Fin 4)).trace_adjMatrix_pow_four_eq, cycleCount_four_top_fin_four]
  have hedges : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by decide
  have hdeg : ∀ v : Fin 4, ((⊤ : SimpleGraph (Fin 4)).degree v).choose 2 = 3 := fun v ↦ by
    fin_cases v <;> decide
  rw [hedges]
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- Sharpness of `G.IsBipartite` in `SimpleGraph.IsBipartite.le_eight_mul_cycleCount_four`: on the
non-bipartite complete graph `⊤ : SimpleGraph (Fin 4)` (`K₄`), `8 * c_4(K₄) = 24 < 108 =
2 * (ρ(K₄)^4 + ρ(K₄)^2) - 2 * ∑ v, d(v)^2`. -/
theorem eight_mul_cycleCount_four_lt_two_mul_adjSpectralRadius_top_fin_four :
    8 * ((⊤ : SimpleGraph (Fin 4)).cycleCount 4 : ℝ) <
      2 * ((⊤ : SimpleGraph (Fin 4)).adjSpectralRadius ^ 4 +
          (⊤ : SimpleGraph (Fin 4)).adjSpectralRadius ^ 2) -
        2 * ∑ v : Fin 4, ((⊤ : SimpleGraph (Fin 4)).degree v : ℝ) ^ 2 := by
  rw [cycleCount_four_top_fin_four, adjSpectralRadius_top, Fintype.card_fin]
  have hdeg : ∀ v : Fin 4, (⊤ : SimpleGraph (Fin 4)).degree v = 3 := fun v ↦ by
    fin_cases v <;> decide
  simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  norm_num

/-- The star `completeBipartiteGraph (Fin 1) (Fin 3)` (`K_{1, 3}`) has `cycleCount 4 = 0`. -/
theorem cycleCount_four_completeBipartiteGraph_fin_one_three :
    (completeBipartiteGraph (Fin 1) (Fin 3)).cycleCount 4 = 0 := by
  rw [cycleCount_four_completeBipartiteGraph, Fintype.card_fin, Fintype.card_fin]
  decide

/-- The star `completeBipartiteGraph (Fin 1) (Fin 3)` (`K_{1, 3}`) satisfies
`Tr(A(K_{1, 3})^4) = 18`. -/
theorem trace_adjMatrix_pow_four_completeBipartiteGraph_fin_one_three
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 3)).Adj] :
    ((completeBipartiteGraph (Fin 1) (Fin 3)).adjMatrix ℝ ^ 4).trace = 18 := by
  let G := completeBipartiteGraph (Fin 1) (Fin 3)
  change (G.adjMatrix ℝ ^ 4).trace = 18
  rw [G.trace_adjMatrix_pow_four_eq, cycleCount_four_completeBipartiteGraph_fin_one_three]
  have hdeg_inl : ∀ a : Fin 1, G.degree (.inl a) = 3 := fun a ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (.inl a) = Finset.univ.image Sum.inr := by
      ext y
      cases y <;> simp [G]
    rw [hset, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_univ,
      Fintype.card_fin]
  have hdeg_inr : ∀ b : Fin 3, G.degree (.inr b) = 1 := fun b ↦ by
    rw [← G.card_neighborFinset_eq_degree]
    have hset : G.neighborFinset (.inr b) = Finset.univ.image Sum.inl := by
      ext y
      rcases y with a | b'
      · simp [G, Subsingleton.elim a 0]
      · simp [G]
    rw [hset, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_univ,
      Fintype.card_fin]
  have hedges : #G.edgeFinset = 3 := by
    have h2 := G.sum_degrees_eq_twice_card_edges
    rw [Fintype.sum_sum_type] at h2
    simp only [hdeg_inl, hdeg_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul] at h2
    omega
  have hc3 : (3 : ℕ).choose 2 = 3 := by decide
  have hc1 : (1 : ℕ).choose 2 = 0 := by decide
  have hsum : ∑ v : Fin 1 ⊕ Fin 3, ((G.degree v).choose 2 : ℝ) = 3 := by
    rw [Fintype.sum_sum_type]
    simp only [hdeg_inl, hdeg_inr, hc3, hc1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hedges, hsum]
  norm_num

end Witnesses

end SimpleGraph
