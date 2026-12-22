module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Zarankiewicz

/-!
# Füredi's Dependent-Neighborhood Upper Bound for $K_{3, t}$-Free and $K_{3, 3}$-Free Graphs

This module formalizes Zoltán Füredi's dependent-neighborhood upper bound (1996) for the
Zarankiewicz function $z(m, m; 3, t)$ and the Turán extremal number $\mathrm{ex}(n, K_{3, t})$,
which refines the Kővári–Sós–Turán leading coefficient from $(t - 1)^{1/3}$ to $(t - 2)^{1/3}$ and
establishes the asymptotically optimal constant $1/2$ for $K_{3, 3}$-free simple graphs:

1. **Dependent-neighborhood common-subset counting**: in any $K_{s, t}$-free bipartite graph
   `G ≤ completeBipartiteGraph V W` (`2 ≤ t`), fixing a right vertex `w: W` restricts common
   $s$-subsets to its neighborhood and bounds the codegree binomial sum over `w' ≠ w` by
   `(t - 2) * (G.degree (Sum.inr w)).choose s`.
2. **Balanced bipartite quadratic and $K_{3, t}$ Zarankiewicz bounds**: combining the cubic
   falling-factorial estimate on codegrees, ordered-cherry Cauchy–Schwarz, and a vertex-wise
   weighted three-variable AM–GM inequality yields the quadratic edge inequality
   `(#G.edgeFinset: ℝ) ^ 2 ≤ (((t - 2)^{1/3} m^{5/3} + m) * #G.edgeFinset + 2 m^3)` for all
   `2 ≤ t`, and the explicit upper bound
   `(#G.edgeFinset: ℝ) ≤ (t - 2)^{1/3} m^{5/3} + 2 m^{4/3} + m` (and the matching bound on
   `SimpleGraph.zarankiewicz m m 3 t`) for all `3 ≤ t`.
3. **General simple-graph extremal bounds and $K_{3, 3}$ benchmarks**: passing through the
   bipartite double cover proves
   `(extremalNumber n (completeBipartiteGraph (Fin 3) (Fin t)): ℝ) ≤ (1/2) (t - 2)^{1/3} n^{5/3}
   + n^{4/3} + (1/2) n` for `3 ≤ t`, specializing at `t = 3` to
   `(1/2) n^{5/3} + n^{4/3} + (1/2) n`, alongside small-order benchmarks `ex(5, K_{3, 3}) = 10`,
   `¬ K_{3, 3}.Free K_6`, `ex(6, K_{3, 3}) ≤ 14`, and `z(3, 3; 3, 3) = 8`.

## Main declarations

- `SimpleGraph.sum_choose_card_commonNeighbors_inr_le`,
  `SimpleGraph.sum_choose_three_card_commonNeighbors_inr_le`
- `SimpleGraph.card_edgeFinset_sq_le_of_free_completeBipartiteGraph_three_bipartite`,
  `SimpleGraph.zarankiewicz_symm_three_sq_le`,
  `SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph_three_bipartite`,
  `SimpleGraph.zarankiewicz_symm_three_le`,
  `SimpleGraph.zarankiewicz_symm_three_three_le`
- `SimpleGraph.extremalNumber_completeBipartiteGraph_three_le`,
  `SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph_three`,
  `SimpleGraph.extremalNumber_completeBipartiteGraph_three_three_le`,
  `SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph_three_three`
- `SimpleGraph.free_completeBipartiteGraph_three_three_of_card_lt_six`,
  `SimpleGraph.extremalNumber_five_completeBipartiteGraph_three_three`,
  `SimpleGraph.not_free_completeBipartiteGraph_three_three_top_fin_six`,
  `SimpleGraph.extremalNumber_six_completeBipartiteGraph_three_three_le`,
  `SimpleGraph.zarankiewicz_three_three_three_three`

## Source correspondence

All labels below refer to Subsection in
`ZarankiewiczBound.tex`:

-
  `SimpleGraph.sum_choose_card_commonNeighbors_inr_le`,
  `SimpleGraph.sum_choose_three_card_commonNeighbors_inr_le`.
-
  `SimpleGraph.card_edgeFinset_sq_le_of_free_completeBipartiteGraph_three_bipartite`,
  `SimpleGraph.zarankiewicz_symm_three_sq_le`,
  `SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph_three_bipartite`,
  `SimpleGraph.zarankiewicz_symm_three_le`,
  `SimpleGraph.zarankiewicz_symm_three_three_le`.
-
  `SimpleGraph.extremalNumber_completeBipartiteGraph_three_le`,
  `SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph_three`,
  `SimpleGraph.extremalNumber_completeBipartiteGraph_three_three_le`,
  `SimpleGraph.card_edgeFinset_le_of_free_completeBipartiteGraph_three_three`.
-
  `SimpleGraph.free_completeBipartiteGraph_three_three_of_card_lt_six`,
  `SimpleGraph.extremalNumber_five_completeBipartiteGraph_three_three`,
  `SimpleGraph.not_free_completeBipartiteGraph_three_three_top_fin_six`,
  `SimpleGraph.extremalNumber_six_completeBipartiteGraph_three_three_le`,
  `SimpleGraph.zarankiewicz_three_three_three_three`.

## References

- Z. Füredi, *New asymptotics for bipartite Turán numbers*, J. Combin. Theory Ser. A **75** (1996),
  141–144.
- Z. Füredi, *An upper bound on Zarankiewicz' problem*, Combin. Probab. Comput. **5** (1996),
  29–33.
- W. G. Brown, *On graphs that do not contain a Thomsen graph*, Canad. Math. Bull. **9** (1966),
  281–285.
* Ivan Livinsky, *A construction for bipatite Tur\'an numbers*, arXiv:2101.06726 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Bipartite Dependent-Neighborhood Common-Subset Counting -/

section DependentCounting

private def leftNbhd {V W : Type*} [Fintype V] (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj]
    (w : W) : Finset V :=
  Finset.univ.filter fun v ↦ G.Adj (Sum.inl v) (Sum.inr w)

private def rightNbhd {V W : Type*} [Fintype W] (G : SimpleGraph (V ⊕ W)) [DecidableRel G.Adj]
    (v : V) : Finset W :=
  Finset.univ.filter fun w ↦ G.Adj (Sum.inl v) (Sum.inr w)

private def rightCommonFinset {V W : Type*} [Fintype V] (G : SimpleGraph (V ⊕ W))
    [DecidableRel G.Adj] (w w' : W) : Finset V :=
  Finset.univ.filter fun v ↦ G.Adj (Sum.inl v) (Sum.inr w) ∧ G.Adj (Sum.inl v) (Sum.inr w')

private lemma isBipartiteWith_range_inl_inr {V W : Type*} {G : SimpleGraph (V ⊕ W)}
    (hG : G ≤ completeBipartiteGraph V W) :
    G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := by
    rw [Set.disjoint_left]
    rintro _ ⟨v, rfl⟩ ⟨w, h⟩
    exact Sum.inl_ne_inr h.symm
  mem_of_adj _ _ huv := (IsBipartiteWith.completeBipartiteGraph V W).mem_of_adj (hG huv)

private lemma sum_degree_inl_eq_edges {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V W) :
    ∑ v : V, G.degree (Sum.inl v) = #G.edgeFinset := by
  let s : Finset (V ⊕ W) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let t : Finset (V ⊕ W) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hb : G.IsBipartiteWith (s : Set (V ⊕ W)) (t : Set (V ⊕ W)) := by
    simpa [s, t] using isBipartiteWith_range_inl_inr hG
  simpa [s] using isBipartiteWith_sum_degrees_eq_card_edges hb

private lemma sum_degree_inr_eq_edges {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V W) :
    ∑ w : W, G.degree (Sum.inr w) = #G.edgeFinset := by
  let s : Finset (V ⊕ W) := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
  let t : Finset (V ⊕ W) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
  have hb : G.IsBipartiteWith (s : Set (V ⊕ W)) (t : Set (V ⊕ W)) := by
    simpa [s, t] using isBipartiteWith_range_inl_inr hG
  simpa [t] using isBipartiteWith_sum_degrees_eq_card_edges' hb

private lemma card_leftNbhd_eq_degree {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V W) (w : W) :
    #(leftNbhd G w) = G.degree (Sum.inr w) := by
  rw [← G.card_neighborFinset_eq_degree]
  have hnb : G.neighborFinset (Sum.inr w) = (leftNbhd G w).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext x
    cases x with
    | inl v =>
      simp only [mem_neighborFinset, leftNbhd, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, exists_eq_right, adj_comm]
    | inr w' =>
      simp only [mem_neighborFinset, mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, iff_false]
      intro hadj
      have hcomp := hG hadj
      simp [completeBipartiteGraph_adj] at hcomp
  rw [hnb, Finset.card_map]

private lemma card_rightNbhd_eq_degree {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V W) (v : V) :
    #(rightNbhd G v) = G.degree (Sum.inl v) := by
  rw [← G.card_neighborFinset_eq_degree]
  have hnb : G.neighborFinset (Sum.inl v) = (rightNbhd G v).map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext x
    cases x with
    | inl v' =>
      simp only [mem_neighborFinset, mem_map, Function.Embedding.coeFn_mk, reduceCtorEq, and_false,
        exists_false, iff_false]
      intro hadj
      have hcomp := hG hadj
      simp [completeBipartiteGraph_adj] at hcomp
    | inr w =>
      simp only [mem_neighborFinset, rightNbhd, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coeFn_mk, Sum.inr.injEq, exists_eq_right]
  rw [hnb, Finset.card_map]

private lemma card_rightCommonFinset_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V W)
    (w w' : W) :
    #(rightCommonFinset G w w') = Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) := by
  rw [← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun v ↦ ⟨Sum.inl v.val, ?_⟩
      invFun := fun x ↦ ⟨match x.val, x.property with
        | Sum.inl v, _ => v
        | Sum.inr u, hx => False.elim (by
            have hcomp := hG hx.1
            simp [completeBipartiteGraph_adj] at hcomp), ?_⟩
      left_inv := fun v ↦ by ext; rfl
      right_inv := fun x ↦ by
        rcases x with ⟨v | u, hx⟩
        · rfl
        · exfalso
          have hcomp := hG hx.1
          simp [completeBipartiteGraph_adj] at hcomp }
  · have hv := (mem_filter.mp v.property).2
    exact ⟨hv.1.symm, hv.2.symm⟩
  · rcases x with ⟨v | u, hx⟩
    · simp only [rightCommonFinset, mem_filter, mem_univ, true_and]
      exact ⟨hx.1.symm, hx.2.symm⟩
    · exfalso
      have hcomp := hG hx.1
      simp [completeBipartiteGraph_adj] at hcomp

/-- Dependent-neighborhood common-subset bound for a $K_{s, t}$-free bipartite graph
`G ≤ completeBipartiteGraph V W` (`2 ≤ t`): for every fixed right vertex `w : W`, the sum of
`(Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w'))).choose s` over `w' ≠ w` is at most
`(t - 2) * (G.degree (Sum.inr w)).choose s`. -/
theorem sum_choose_card_commonNeighbors_inr_le {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {s t : ℕ} (ht : 2 ≤ t)
    (hG : G ≤ completeBipartiteGraph V W)
    (hFree : (completeBipartiteGraph (Fin s) (Fin t)).Free G) (w : W) :
    ∑ w' ∈ Finset.univ.erase w,
        (Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w'))).choose s ≤
      (t - 2) * (G.degree (Sum.inr w)).choose s := by
  have hcount :
      ∑ w' ∈ Finset.univ.erase w,
          (Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w'))).choose s =
        ∑ T ∈ (leftNbhd G w).powersetCard s,
          #((Finset.univ.erase w).filter fun w' ↦ ∀ v ∈ T, G.Adj (Sum.inl v) (Sum.inr w')) := by
    have hrhs :
        ∑ T ∈ (leftNbhd G w).powersetCard s,
            #((Finset.univ.erase w).filter fun w' ↦ ∀ v ∈ T, G.Adj (Sum.inl v) (Sum.inr w')) =
          ∑ w' ∈ Finset.univ.erase w,
            #(((leftNbhd G w).powersetCard s).filter
              fun T ↦ ∀ v ∈ T, G.Adj (Sum.inl v) (Sum.inr w')) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm
    rw [hrhs]
    refine Finset.sum_congr rfl fun w' _ ↦ ?_
    have hfilt :
        ((leftNbhd G w).powersetCard s).filter
            (fun T ↦ ∀ v ∈ T, G.Adj (Sum.inl v) (Sum.inr w')) =
          (rightCommonFinset G w w').powersetCard s := by
      ext T
      simp only [mem_filter, mem_powersetCard, subset_iff, leftNbhd, rightCommonFinset, mem_univ,
        true_and]
      exact ⟨fun ⟨⟨hw, hcard⟩, hw'⟩ ↦ ⟨fun v hv ↦ ⟨hw hv, hw' v hv⟩, hcard⟩,
        fun ⟨hww', hcard⟩ ↦ ⟨⟨fun v hv ↦ (hww' hv).1, hcard⟩, fun v hv ↦ (hww' hv).2⟩⟩
    rw [hfilt, Finset.card_powersetCard, card_rightCommonFinset_eq hG]
  rw [hcount]
  have hterm : ∀ T ∈ (leftNbhd G w).powersetCard s,
      #((Finset.univ.erase w).filter fun w' ↦ ∀ v ∈ T, G.Adj (Sum.inl v) (Sum.inr w')) ≤ t - 2 := by
    intro T hT
    by_contra hlt
    have hge :
        t - 1 ≤
          #((Finset.univ.erase w).filter fun w' ↦ ∀ v ∈ T, G.Adj (Sum.inl v) (Sum.inr w')) := by
      omega
    obtain ⟨U, hUsub, hUcard⟩ := Finset.exists_subset_card_eq hge
    have hw_not_mem : w ∉ U := fun hwU ↦ (mem_erase.mp (mem_filter.mp (hUsub hwU)).1).1 rfl
    apply hFree
    rw [completeBipartiteGraph_isContained_iff]
    refine ⟨T.map ⟨Sum.inl, Sum.inl_injective⟩,
      (insert w U).map ⟨Sum.inr, Sum.inr_injective⟩, ?_, ?_, ?_⟩
    · simp [(mem_powersetCard.mp hT).2]
    · rw [Finset.card_map, Finset.card_insert_of_notMem hw_not_mem, hUcard]
      simp only [Fintype.card_fin]
      omega
    · intro x hx y hy
      rw [mem_coe, mem_map] at hx hy
      rcases hx with ⟨v, hv, rfl⟩
      rcases hy with ⟨u, hu, rfl⟩
      rcases mem_insert.mp hu with rfl | huU
      · exact (mem_filter.mp ((mem_powersetCard.mp hT).1 hv)).2
      · exact (mem_filter.mp (hUsub huU)).2 v hv
  calc
    ∑ T ∈ (leftNbhd G w).powersetCard s,
        #((Finset.univ.erase w).filter fun w' ↦ ∀ v ∈ T, G.Adj (Sum.inl v) (Sum.inr w'))
      ≤ ∑ _T ∈ (leftNbhd G w).powersetCard s, (t - 2) := Finset.sum_le_sum hterm
    _ = (t - 2) * (G.degree (Sum.inr w)).choose s := by
      rw [Finset.sum_const, smul_eq_mul, Finset.card_powersetCard, card_leftNbhd_eq_degree hG,
        mul_comm]

/-- Dependent-neighborhood triple-counting bound for a $K_{3, t}$-free bipartite graph
`G ≤ completeBipartiteGraph V W` (`2 ≤ t`): for every right vertex `w : W`, the number of common
neighbor triples shared with other right vertices `w' ≠ w` is at most
`(t - 2) * (G.degree (Sum.inr w)).choose 3`. -/
theorem sum_choose_three_card_commonNeighbors_inr_le {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hG : G ≤ completeBipartiteGraph V W)
    (hFree : (completeBipartiteGraph (Fin 3) (Fin t)).Free G) (w : W) :
    ∑ w' ∈ Finset.univ.erase w,
        (Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w'))).choose 3 ≤
      (t - 2) * (G.degree (Sum.inr w)).choose 3 :=
  sum_choose_card_commonNeighbors_inr_le ht hG hFree w

end DependentCounting

/-! ### 2. Balanced Bipartite Quadratic and $K_{3, t}$ Zarankiewicz Bounds -/

section BalancedBipartite

private lemma six_mul_choose_three (a : ℕ) :
    6 * a.choose 3 = a * (a - 1) * (a - 2) := by
  calc
    6 * a.choose 3 = Nat.factorial 3 * a.choose 3 := rfl
    _ = a.descFactorial 3 := (Nat.descFactorial_eq_factorial_mul_choose a 3).symm
    _ = (a - 2) * ((a - 1) * a) := by
        simp only [Nat.descFactorial_succ, Nat.descFactorial_zero, Nat.sub_zero, mul_one]
    _ = a * (a - 1) * (a - 2) := by ring

private lemma sub_two_pow_three_le_six_mul_choose_three (a : ℕ) :
    (a - 2) ^ 3 ≤ 6 * a.choose 3 := by
  rw [six_mul_choose_three]
  calc
    (a - 2) ^ 3 = (a - 2) * (a - 2) * (a - 2) := by ring
    _ ≤ a * (a - 1) * (a - 2) :=
      Nat.mul_le_mul_right (a - 2) (Nat.mul_le_mul (Nat.sub_le a 2) (by omega))

private lemma sum_sub_two_pow_three_le {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t)
    (hG : G ≤ completeBipartiteGraph V W)
    (hFree : (completeBipartiteGraph (Fin 3) (Fin t)).Free G) (w : W) :
    ∑ w' ∈ Finset.univ.erase w,
        (Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) - 2) ^ 3 ≤
      (t - 2) *
        (G.degree (Sum.inr w) * (G.degree (Sum.inr w) - 1) * (G.degree (Sum.inr w) - 2)) := by
  calc
    ∑ w' ∈ Finset.univ.erase w,
        (Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) - 2) ^ 3
      ≤ ∑ w' ∈ Finset.univ.erase w,
          6 * (Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w'))).choose 3 :=
        Finset.sum_le_sum fun w' _ ↦ sub_two_pow_three_le_six_mul_choose_three _
    _ = 6 * ∑ w' ∈ Finset.univ.erase w,
          (Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w'))).choose 3 := by
        rw [Finset.mul_sum]
    _ ≤ 6 * ((t - 2) * (G.degree (Sum.inr w)).choose 3) :=
        Nat.mul_le_mul_left 6 (sum_choose_three_card_commonNeighbors_inr_le ht hG hFree w)
    _ = (t - 2) * (6 * (G.degree (Sum.inr w)).choose 3) := by ring
    _ = (t - 2) *
          (G.degree (Sum.inr w) * (G.degree (Sum.inr w) - 1) * (G.degree (Sum.inr w) - 2)) := by
        rw [six_mul_choose_three]

private lemma sum_card_commonNeighbors_inr_eq {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] (hG : G ≤ completeBipartiteGraph V W) :
    ∑ w : W, ∑ w' ∈ Finset.univ.erase w,
        Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) =
      ∑ v : V, G.degree (Sum.inl v) * (G.degree (Sum.inl v) - 1) := by
  simp_rw [← card_rightCommonFinset_eq hG, rightCommonFinset, Finset.card_filter]
  calc
    ∑ w : W, ∑ w' ∈ Finset.univ.erase w,
        ∑ v : V, (if G.Adj (Sum.inl v) (Sum.inr w) ∧ G.Adj (Sum.inl v) (Sum.inr w') then 1 else 0)
      = ∑ w : W, ∑ v : V, ∑ w' ∈ Finset.univ.erase w,
          (if G.Adj (Sum.inl v) (Sum.inr w) ∧ G.Adj (Sum.inl v) (Sum.inr w') then 1 else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ = ∑ v : V, ∑ w : W, ∑ w' ∈ Finset.univ.erase w,
          (if G.Adj (Sum.inl v) (Sum.inr w) ∧ G.Adj (Sum.inl v) (Sum.inr w') then 1 else 0) :=
        Finset.sum_comm
    _ = ∑ v : V, G.degree (Sum.inl v) * (G.degree (Sum.inl v) - 1) := by
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [← card_rightNbhd_eq_degree hG v]
        have hsplit :
            ∑ w : W, ∑ w' ∈ Finset.univ.erase w,
                (if G.Adj (Sum.inl v) (Sum.inr w) ∧ G.Adj (Sum.inl v) (Sum.inr w') then 1 else 0) =
              ∑ w ∈ rightNbhd G v, #((rightNbhd G v).erase w) := by
          have hstep :
              ∑ w : W, ∑ w' ∈ Finset.univ.erase w,
                  (if G.Adj (Sum.inl v) (Sum.inr w) ∧ G.Adj (Sum.inl v) (Sum.inr w') then 1
                  else 0) =
                ∑ w : W,
                  if G.Adj (Sum.inl v) (Sum.inr w) then #((rightNbhd G v).erase w) else 0 := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            by_cases hw : G.Adj (Sum.inl v) (Sum.inr w)
            · simp only [hw, true_and, ↓reduceIte]
              have herase :
                  ((Finset.univ.erase w).filter fun w' ↦ G.Adj (Sum.inl v) (Sum.inr w')) =
                    (rightNbhd G v).erase w := by
                ext w'
                simp only [mem_filter, mem_erase, mem_univ, true_and, and_true, rightNbhd]
              rw [← herase, Finset.card_filter]
            · simp only [hw, false_and, ↓reduceIte, Finset.sum_const_zero]
          rw [hstep, ← Finset.sum_filter]
          rfl
        rw [hsplit]
        have hconst :
            ∑ w ∈ rightNbhd G v, #((rightNbhd G v).erase w) =
              ∑ _w ∈ rightNbhd G v, (#(rightNbhd G v) - 1) :=
          Finset.sum_congr rfl fun w hw ↦ Finset.card_erase_of_mem hw
        rw [hconst, Finset.sum_const, smul_eq_mul]

private lemma sq_sum_le_card_mul_sum_sq_real {α : Type*} (s : Finset α) (g : α → ℝ) :
    (∑ x ∈ s, g x) ^ 2 ≤ (#s : ℝ) * ∑ x ∈ s, g x ^ 2 := by
  have hnonneg : (0 : ℝ) ≤ ∑ x ∈ s, ∑ y ∈ s, (g x - g y) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hexpand :
      ∑ x ∈ s, ∑ y ∈ s, (g x - g y) ^ 2 =
        2 * ((#s : ℝ) * ∑ x ∈ s, g x ^ 2 - (∑ x ∈ s, g x) ^ 2) := by
    have h1 :
        ∑ x ∈ s, ∑ y ∈ s, (g x - g y) ^ 2 =
          ∑ x ∈ s, ((#s : ℝ) * g x ^ 2 - 2 * g x * (∑ y ∈ s, g y) + ∑ y ∈ s, g y ^ 2) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsub :
          ∑ y ∈ s, (g x - g y) ^ 2 =
            (∑ _y ∈ s, g x ^ 2) - (∑ y ∈ s, 2 * g x * g y) + ∑ y ∈ s, g y ^ 2 := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun y _ ↦ by ring
      rw [hsub, Finset.sum_const, nsmul_eq_mul]
      have hmid : ∑ y ∈ s, 2 * g x * g y = 2 * g x * ∑ y ∈ s, g y :=
        (Finset.mul_sum s g (2 * g x)).symm
      rw [hmid]
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha : ∑ x ∈ s, (#s : ℝ) * g x ^ 2 = (#s : ℝ) * ∑ x ∈ s, g x ^ 2 :=
      (Finset.mul_sum s (fun x ↦ g x ^ 2) (#s : ℝ)).symm
    have hb : ∑ x ∈ s, 2 * g x * (∑ y ∈ s, g y) = 2 * (∑ x ∈ s, g x) ^ 2 := by
      calc
        ∑ x ∈ s, 2 * g x * (∑ y ∈ s, g y)
          = (∑ x ∈ s, 2 * g x) * ∑ y ∈ s, g y := (Finset.sum_mul _ _ _).symm
        _ = (2 * ∑ x ∈ s, g x) * ∑ y ∈ s, g y := by rw [← Finset.mul_sum]
        _ = 2 * (∑ x ∈ s, g x) ^ 2 := by ring
    have hc : ∑ _x ∈ s, (∑ y ∈ s, g y ^ 2) = (#s : ℝ) * ∑ x ∈ s, g x ^ 2 := by
      rw [Finset.sum_const, nsmul_eq_mul]
    rw [ha, hb, hc]
    ring
  linarith

private lemma cast_mul_pred_eq_sq_sub (k : ℕ) :
    ((k * (k - 1) : ℕ) : ℝ) = (k : ℝ) ^ 2 - (k : ℝ) := by
  rcases k with _ | k
  · simp
  · push_cast
    ring

private lemma sub_two_le_cast_sub_two (k : ℕ) :
    (k : ℝ) - 2 ≤ ((k - 2 : ℕ) : ℝ) := by
  rcases k with _ | _ | k
  · norm_num
  · norm_num
  · push_cast
    linarith

private lemma furedi_lower_bound {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {m : ℕ}
    (hmV : Fintype.card V = m) (hmW : Fintype.card W = m)
    (hG : G ≤ completeBipartiteGraph V W) :
    (#G.edgeFinset : ℝ) ^ 2 ≤
      (m : ℝ) *
          (∑ w : W, ∑ w' ∈ Finset.univ.erase w,
            ((Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) - 2 : ℕ) : ℝ)) +
        (m : ℝ) * (#G.edgeFinset : ℝ) + 2 * (m : ℝ) ^ 3 := by
  set f : ℝ := (#G.edgeFinset : ℝ)
  set S : ℝ :=
    ∑ w : W, ∑ w' ∈ Finset.univ.erase w,
      ((Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) - 2 : ℕ) : ℝ)
  have hf_sum : ∑ v : V, (G.degree (Sum.inl v) : ℝ) = f := by
    rw [← Nat.cast_sum, sum_degree_inl_eq_edges hG]
  have hcs : f ^ 2 ≤ (m : ℝ) * ∑ v : V, (G.degree (Sum.inl v) : ℝ) ^ 2 := by
    have h := sq_sum_le_card_mul_sum_sq_real (Finset.univ : Finset V) fun v ↦
      (G.degree (Sum.inl v) : ℝ)
    simpa only [Finset.card_univ, hmV, hf_sum] using h
  have hcherry :
      ∑ w : W, ∑ w' ∈ Finset.univ.erase w,
          (Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) : ℝ) =
        (∑ v : V, (G.degree (Sum.inl v) : ℝ) ^ 2) - f := by
    have hnat :
        (∑ w : W, ∑ w' ∈ Finset.univ.erase w,
            (Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) : ℝ)) =
          ∑ v : V, ((G.degree (Sum.inl v) * (G.degree (Sum.inl v) - 1) : ℕ) : ℝ) := by
      exact_mod_cast sum_card_commonNeighbors_inr_eq hG
    rw [hnat]
    simp_rw [cast_mul_pred_eq_sq_sub, Finset.sum_sub_distrib, hf_sum]
  have htrunc :
      ∑ w : W, ∑ w' ∈ Finset.univ.erase w,
          (Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) : ℝ) ≤
        S + 2 * (m : ℝ) ^ 2 := by
    have hstep :
        ∑ w : W, ∑ w' ∈ Finset.univ.erase w,
            ((Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) : ℝ) - 2) ≤ S :=
      Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun w' _ ↦ sub_two_le_cast_sub_two _
    have htwo :
        ∑ w : W, ∑ _w' ∈ Finset.univ.erase w, (2 : ℝ) ≤ 2 * (m : ℝ) ^ 2 := by
      have hm1 : ∀ w : W, (#(Finset.univ.erase w) : ℝ) ≤ (m : ℝ) := fun w ↦ by
        exact_mod_cast (Finset.card_le_univ (Finset.univ.erase w)).trans_eq hmW
      calc
        ∑ w : W, ∑ _w' ∈ Finset.univ.erase w, (2 : ℝ)
          = ∑ w : W, (#(Finset.univ.erase w) : ℝ) * 2 := by
              refine Finset.sum_congr rfl fun w _ ↦ ?_
              rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ _w : W, (m : ℝ) * 2 :=
              Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_right (hm1 w) (by positivity)
        _ = 2 * (m : ℝ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, hmW, nsmul_eq_mul]
              ring
    have hsplit :
        ∑ w : W, ∑ w' ∈ Finset.univ.erase w,
            ((Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) : ℝ) - 2) =
          (∑ w : W, ∑ w' ∈ Finset.univ.erase w,
            (Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) : ℝ)) -
          ∑ w : W, ∑ _w' ∈ Finset.univ.erase w, (2 : ℝ) := by
      simp_rw [Finset.sum_sub_distrib]
    linarith
  have hsum_sq : ∑ v : V, (G.degree (Sum.inl v) : ℝ) ^ 2 ≤ f + S + 2 * (m : ℝ) ^ 2 := by
    linarith
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  calc
    f ^ 2 ≤ (m : ℝ) * ∑ v : V, (G.degree (Sum.inl v) : ℝ) ^ 2 := hcs
    _ ≤ (m : ℝ) * (f + S + 2 * (m : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hsum_sq hm_nonneg
    _ = (m : ℝ) * S + (m : ℝ) * f + 2 * (m : ℝ) ^ 3 := by ring

private lemma three_mul_mul_sq_le_cube_add_two_cube {X Y : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    3 * X * Y ^ 2 ≤ X ^ 3 + 2 * Y ^ 3 := by
  nlinarith [sq_nonneg (X - Y)]

private lemma furedi_term_am_gm {x D lam d : ℝ} (hx : 0 ≤ x) (hD : 0 < D) (hlam : 0 < lam)
    (hd : 0 ≤ d) (hDd : D ≤ d ^ 2) :
    3 * x ≤ x ^ 3 / (D * lam ^ 2) + 2 * d * lam := by
  let denom : ℝ := D ^ ((1 : ℝ) / 3) * lam ^ ((2 : ℝ) / 3)
  have hdenom_pos : 0 < denom := by positivity
  let X : ℝ := x / denom
  let Y : ℝ := D ^ ((1 : ℝ) / 6) * lam ^ ((1 : ℝ) / 3)
  have hX : 0 ≤ X := div_nonneg hx hdenom_pos.le
  have hY : 0 ≤ Y := by positivity
  have hY2 : Y ^ 2 = denom := by
    dsimp [Y, denom]
    rw [mul_pow, ← Real.rpow_natCast (D ^ ((1 : ℝ) / 6)) 2,
      ← Real.rpow_natCast (lam ^ ((1 : ℝ) / 3)) 2, ← Real.rpow_mul hD.le, ← Real.rpow_mul hlam.le]
    norm_num
  have hXY2 : 3 * X * Y ^ 2 = 3 * x := by
    rw [hY2]
    dsimp [X]
    field_simp
  have hdenom3 : denom ^ 3 = D * lam ^ 2 := by
    dsimp [denom]
    rw [mul_pow, ← Real.rpow_natCast (D ^ ((1 : ℝ) / 3)) 3,
      ← Real.rpow_natCast (lam ^ ((2 : ℝ) / 3)) 3, ← Real.rpow_mul hD.le, ← Real.rpow_mul hlam.le]
    norm_num
  have hX3 : X ^ 3 = x ^ 3 / (D * lam ^ 2) := by
    dsimp [X]
    rw [div_pow, hdenom3]
  have hY3_le : Y ^ 3 ≤ d * lam := by
    have hY3 : Y ^ 3 = D ^ ((1 : ℝ) / 2) * lam := by
      dsimp [Y]
      rw [mul_pow, ← Real.rpow_natCast (D ^ ((1 : ℝ) / 6)) 3,
        ← Real.rpow_natCast (lam ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hD.le,
        ← Real.rpow_mul hlam.le]
      norm_num
    have hDhalf : D ^ ((1 : ℝ) / 2) ≤ d := by
      calc
        D ^ ((1 : ℝ) / 2) ≤ (d ^ 2) ^ ((1 : ℝ) / 2) :=
          Real.rpow_le_rpow hD.le hDd (by positivity)
        _ = d := by
          rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd]
          norm_num
    rw [hY3]
    exact mul_le_mul_of_nonneg_right hDhalf hlam.le
  have hamgm := three_mul_mul_sq_le_cube_add_two_cube hX hY
  linarith

private lemma furedi_upper_bound {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {m t : ℕ}
    (hmW : Fintype.card W = m) (ht : 2 ≤ t) (hG : G ≤ completeBipartiteGraph V W)
    (hFree : (completeBipartiteGraph (Fin 3) (Fin t)).Free G) :
    ∑ w : W, ∑ w' ∈ Finset.univ.erase w,
        ((Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) - 2 : ℕ) : ℝ) ≤
      ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) * (#G.edgeFinset : ℝ) := by
  set x : W → W → ℝ := fun w w' ↦
    ((Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) - 2 : ℕ) : ℝ)
  rcases eq_or_ne m 0 with rfl | hm_ne
  · have hW : IsEmpty W := Fintype.card_eq_zero_iff.mp hmW
    simp [Real.zero_rpow (by positivity : ((2 : ℝ) / 3) ≠ 0)]
  rcases eq_or_lt_of_le ht with rfl | ht3
  · have hzero : ∀ w : W, ∀ w' ∈ Finset.univ.erase w, x w w' = 0 := by
      intro w w' hw'
      have hsum := sum_sub_two_pow_three_le (le_rfl : 2 ≤ 2) hG hFree w
      simp only [Nat.sub_self, zero_mul, nonpos_iff_eq_zero, Finset.sum_eq_zero_iff,
        pow_eq_zero_iff', ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, and_true] at hsum
      dsimp only [x]
      exact_mod_cast hsum w' hw'
    rw [Finset.sum_eq_zero fun w _ ↦ Finset.sum_eq_zero (hzero w)]
    positivity
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
    have ht2_pos : (0 : ℝ) < ((t - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < t - 2)
    let lam : ℝ := (((t - 2 : ℕ) : ℝ) / (m : ℝ)) ^ ((1 : ℝ) / 3)
    have hlam_pos : 0 < lam := Real.rpow_pos_of_pos (div_pos ht2_pos hm_pos) _
    have hlam_cube : lam ^ 3 = ((t - 2 : ℕ) : ℝ) / (m : ℝ) := by
      dsimp [lam]
      rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (div_nonneg ht2_pos.le hm_pos.le)]
      norm_num
    have ht2_div_lam2 : ((t - 2 : ℕ) : ℝ) / lam ^ 2 = (m : ℝ) * lam := by
      have ht2_eq : ((t - 2 : ℕ) : ℝ) = (m : ℝ) * lam ^ 3 := by rw [hlam_cube]; field_simp
      rw [ht2_eq]
      field_simp
    have hvertex : ∀ w : W,
        ∑ w' ∈ Finset.univ.erase w, x w w' ≤ (m : ℝ) * lam * (G.degree (Sum.inr w) : ℝ) := by
      intro w
      by_cases hdw : G.degree (Sum.inr w) < 3
      · have hzero : ∀ w' ∈ Finset.univ.erase w, x w w' = 0 := by
          intro w' _
          have hle := G.card_commonNeighbors_le_degree_left (Sum.inr w) (Sum.inr w')
          have hsub : Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) - 2 = 0 := by omega
          dsimp only [x]
          exact_mod_cast hsub
        rw [Finset.sum_eq_zero hzero]
        positivity
      · have hdw3 : 3 ≤ G.degree (Sum.inr w) := Nat.le_of_not_lt hdw
        let d : ℝ := (G.degree (Sum.inr w) : ℝ)
        let D : ℝ := d * ((G.degree (Sum.inr w) - 1 : ℕ) : ℝ)
        have hD_pos : 0 < D := by
          dsimp [D, d]
          have hd_pos : (0 : ℝ) < (G.degree (Sum.inr w) : ℝ) := by exact_mod_cast (by omega)
          have hd1_pos : (0 : ℝ) < ((G.degree (Sum.inr w) - 1 : ℕ) : ℝ) := by
            exact_mod_cast (by omega)
          exact mul_pos hd_pos hd1_pos
        have hDd : D ≤ d ^ 2 := by
          dsimp [D, d]
          have hd1 : ((G.degree (Sum.inr w) - 1 : ℕ) : ℝ) ≤ (G.degree (Sum.inr w) : ℝ) := by
            exact_mod_cast Nat.sub_le _ 1
          nlinarith [Nat.cast_nonneg (α := ℝ) (G.degree (Sum.inr w))]
        have hcubic : ∑ w' ∈ Finset.univ.erase w, x w w' ^ 3 / D ≤ ((t - 2 : ℕ) : ℝ) * d := by
          have hsum_div :
              ∑ w' ∈ Finset.univ.erase w, x w w' ^ 3 / D =
                (∑ w' ∈ Finset.univ.erase w, x w w' ^ 3) / D := by
            simp_rw [div_eq_mul_inv]
            exact (Finset.sum_mul _ _ _).symm
          rw [hsum_div, div_le_iff₀ hD_pos]
          have hnat :
              ∑ w' ∈ Finset.univ.erase w, x w w' ^ 3 ≤
                ((t - 2 : ℕ) : ℝ) *
                  (d * ((G.degree (Sum.inr w) - 1 : ℕ) : ℝ) *
                    ((G.degree (Sum.inr w) - 2 : ℕ) : ℝ)) := by
            dsimp only [d, x]
            exact_mod_cast sum_sub_two_pow_three_le ht hG hFree w
          have hd2_le : ((G.degree (Sum.inr w) - 2 : ℕ) : ℝ) ≤ d := by
            dsimp only [d]
            exact_mod_cast Nat.sub_le (G.degree (Sum.inr w)) 2
          calc
            ∑ w' ∈ Finset.univ.erase w, x w w' ^ 3
              ≤ ((t - 2 : ℕ) : ℝ) * (D * ((G.degree (Sum.inr w) - 2 : ℕ) : ℝ)) := hnat
            _ ≤ ((t - 2 : ℕ) : ℝ) * (D * d) := by gcongr
            _ = ((t - 2 : ℕ) : ℝ) * d * D := by ring
        have hterm : ∀ w' ∈ Finset.univ.erase w,
            3 * x w w' ≤ (x w w' ^ 3 / D) / lam ^ 2 + 2 * d * lam := fun w' _ ↦ by
          have h := furedi_term_am_gm (x := x w w') (d := d) (Nat.cast_nonneg _) hD_pos hlam_pos
            (Nat.cast_nonneg _) hDd
          rwa [div_div]
        have hsum3 : 3 * ∑ w' ∈ Finset.univ.erase w, x w w' ≤ 3 * ((m : ℝ) * lam * d) := by
          have hm1 : (#(Finset.univ.erase w) : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (Finset.card_le_univ (Finset.univ.erase w)).trans_eq hmW
          calc
            3 * ∑ w' ∈ Finset.univ.erase w, x w w'
              = ∑ w' ∈ Finset.univ.erase w, 3 * x w w' := Finset.mul_sum _ _ 3
            _ ≤ ∑ w' ∈ Finset.univ.erase w, ((x w w' ^ 3 / D) / lam ^ 2 + 2 * d * lam) :=
                Finset.sum_le_sum hterm
            _ = (∑ w' ∈ Finset.univ.erase w, x w w' ^ 3 / D) / lam ^ 2 +
                  (#(Finset.univ.erase w) : ℝ) * (2 * d * lam) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
                congr 1
                simp_rw [div_eq_mul_inv (b := lam ^ 2)]
                exact (Finset.sum_mul _ _ _).symm
            _ ≤ (((t - 2 : ℕ) : ℝ) * d) / lam ^ 2 + (m : ℝ) * (2 * d * lam) := by gcongr
            _ = (((t - 2 : ℕ) : ℝ) / lam ^ 2) * d + 2 * (m : ℝ) * lam * d := by ring
            _ = 3 * ((m : ℝ) * lam * d) := by rw [ht2_div_lam2]; ring
        linarith
    have hcoeff :
        (m : ℝ) * lam = ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) := by
      dsimp [lam]
      rw [Real.div_rpow ht2_pos.le hm_pos.le]
      have hm_pow : (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 3) = (m : ℝ) ^ ((2 : ℝ) / 3) := by
        have hsub : ((2 : ℝ) / 3) = 1 - (1 : ℝ) / 3 := by norm_num
        rw [hsub, Real.rpow_sub hm_pos, Real.rpow_one]
      calc
        (m : ℝ) * (((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) / (m : ℝ) ^ ((1 : ℝ) / 3))
          = ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 3)) := by ring
        _ = ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) := by rw [hm_pow]
    have hf_inr : ∑ w : W, (G.degree (Sum.inr w) : ℝ) = (#G.edgeFinset : ℝ) := by
      exact_mod_cast sum_degree_inr_eq_edges hG
    calc
      ∑ w : W, ∑ w' ∈ Finset.univ.erase w, x w w'
        ≤ ∑ w : W, (m : ℝ) * lam * (G.degree (Sum.inr w) : ℝ) :=
          Finset.sum_le_sum fun w _ ↦ hvertex w
      _ = (m : ℝ) * lam * ∑ w : W, (G.degree (Sum.inr w) : ℝ) := (Finset.mul_sum _ _ _).symm
      _ = ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) * (#G.edgeFinset : ℝ) := by
          rw [hcoeff, hf_inr]

private lemma furedi_edge_bound_of_sq_le {m t : ℕ} {f : ℝ} (ht : 3 ≤ t)
    (hsq :
      f ^ 2 ≤
        (((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 3) + (m : ℝ)) * f +
          2 * (m : ℝ) ^ 3) :
    f ≤ ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 3) +
      2 * (m : ℝ) ^ ((4 : ℝ) / 3) + (m : ℝ) := by
  rcases eq_or_ne m 0 with rfl | hm_ne
  · simp only [CharP.cast_eq_zero, Real.zero_rpow (by positivity : ((5 : ℝ) / 3) ≠ 0),
      Real.zero_rpow (by positivity : ((4 : ℝ) / 3) ≠ 0), mul_zero, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hsq ⊢
    nlinarith
  · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
    let c : ℝ := ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)
    have hc_ge_one : 1 ≤ c := by
      have ht1 : (1 : ℝ) ≤ ((t - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ t - 2)
      exact Real.one_le_rpow ht1 (by positivity)
    let A : ℝ := c * (m : ℝ) ^ ((5 : ℝ) / 3) + (m : ℝ)
    by_contra hlt
    push Not at hlt
    have hdiff : 2 * (m : ℝ) ^ ((4 : ℝ) / 3) < f - A := by linarith
    have hm53_pos : 0 < (m : ℝ) ^ ((5 : ℝ) / 3) := Real.rpow_pos_of_pos hm_pos _
    have hm43_nonneg : 0 ≤ (m : ℝ) ^ ((4 : ℝ) / 3) := by positivity
    have hf_gt_m53 : (m : ℝ) ^ ((5 : ℝ) / 3) < f := by
      have h1 : 1 * (m : ℝ) ^ ((5 : ℝ) / 3) ≤ c * (m : ℝ) ^ ((5 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right hc_ge_one hm53_pos.le
      linarith
    have hmul :
        (m : ℝ) ^ ((5 : ℝ) / 3) * (2 * (m : ℝ) ^ ((4 : ℝ) / 3)) < f * (f - A) :=
      mul_lt_mul'' hf_gt_m53 hdiff hm53_pos.le (by positivity)
    have hpow :
        (m : ℝ) ^ ((5 : ℝ) / 3) * (2 * (m : ℝ) ^ ((4 : ℝ) / 3)) = 2 * (m : ℝ) ^ 3 := by
      calc
        (m : ℝ) ^ ((5 : ℝ) / 3) * (2 * (m : ℝ) ^ ((4 : ℝ) / 3))
          = 2 * ((m : ℝ) ^ ((5 : ℝ) / 3) * (m : ℝ) ^ ((4 : ℝ) / 3)) := by ring
        _ = 2 * (m : ℝ) ^ (((5 : ℝ) / 3) + ((4 : ℝ) / 3)) := by rw [← Real.rpow_add hm_pos]
        _ = 2 * (m : ℝ) ^ (3 : ℝ) := by norm_num
        _ = 2 * (m : ℝ) ^ 3 := by norm_cast
    rw [hpow] at hmul
    nlinarith

/-- Füredi's quadratic edge inequality for a balanced $K_{3, t}$-free bipartite graph
`G ≤ completeBipartiteGraph V W` with `Fintype.card V = m`, `Fintype.card W = m`, and `2 ≤ t`:
`(#G.edgeFinset : ℝ) ^ 2 ≤ (((t - 2)^{1/3} * m^{5/3} + m) * #G.edgeFinset + 2 * m^3)`. -/
theorem card_edgeFinset_sq_le_of_free_completeBipartiteGraph_three_bipartite {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {m t : ℕ}
    (hmV : Fintype.card V = m) (hmW : Fintype.card W = m) (ht : 2 ≤ t)
    (hG : G ≤ completeBipartiteGraph V W)
    (hFree : (completeBipartiteGraph (Fin 3) (Fin t)).Free G) :
    (#G.edgeFinset : ℝ) ^ 2 ≤
      (((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 3) + (m : ℝ)) *
          (#G.edgeFinset : ℝ) +
        2 * (m : ℝ) ^ 3 := by
  classical
  have hlow := furedi_lower_bound hmV hmW hG
  have hup := furedi_upper_bound hmW ht hG hFree
  have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hm_mul_pow : (m : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) = (m : ℝ) ^ ((5 : ℝ) / 3) := by
    rcases eq_or_ne m 0 with rfl | hm_ne
    · simp [Real.zero_rpow (by positivity : ((5 : ℝ) / 3) ≠ 0)]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm_ne)
      calc
        (m : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3)
          = (m : ℝ) ^ (1 : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3) := by rw [Real.rpow_one]
        _ = (m : ℝ) ^ ((1 : ℝ) + (2 : ℝ) / 3) := (Real.rpow_add hm_pos _ _).symm
        _ = (m : ℝ) ^ ((5 : ℝ) / 3) := by norm_num
  have hmul :
      (m : ℝ) *
          (∑ w : W, ∑ w' ∈ Finset.univ.erase w,
            ((Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) - 2 : ℕ) : ℝ)) ≤
        ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 3) * (#G.edgeFinset : ℝ) := by
    calc
      (m : ℝ) *
          (∑ w : W, ∑ w' ∈ Finset.univ.erase w,
            ((Fintype.card (G.commonNeighbors (Sum.inr w) (Sum.inr w')) - 2 : ℕ) : ℝ))
        ≤ (m : ℝ) *
            (((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((2 : ℝ) / 3) *
              (#G.edgeFinset : ℝ)) :=
          mul_le_mul_of_nonneg_left hup hm_nonneg
      _ = ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * ((m : ℝ) * (m : ℝ) ^ ((2 : ℝ) / 3)) *
            (#G.edgeFinset : ℝ) := by ring
      _ = ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 3) * (#G.edgeFinset : ℝ) := by
          rw [hm_mul_pow]
  linarith

/-- Füredi's quadratic inequality for the symmetric Zarankiewicz function `zarankiewicz m m 3 t`
(`2 ≤ t`). -/
theorem zarankiewicz_symm_three_sq_le {t : ℕ} (ht : 2 ≤ t) (m : ℕ) :
    (zarankiewicz m m 3 t : ℝ) ^ 2 ≤
      (((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 3) + (m : ℝ)) *
          (zarankiewicz m m 3 t : ℝ) +
        2 * (m : ℝ) ^ 3 := by
  by_cases hz : zarankiewicz m m 3 t = 0
  · rw [hz]
    simp only [CharP.cast_eq_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_add]
    positivity
  · have hlt : zarankiewicz m m 3 t - 1 < zarankiewicz m m 3 t := by omega
    obtain ⟨G, hdec, hG, hFree, hgt⟩ :=
      (lt_zarankiewicz_iff (Fintype.card_fin m) (Fintype.card_fin m)
        (Fintype.card_fin 3) (Fintype.card_fin t) (zarankiewicz m m 3 t - 1)).mp hlt
    let _ : DecidableRel G.Adj := hdec
    have hle :=
      (zarankiewicz_le_iff (Fintype.card_fin m) (Fintype.card_fin m)
        (Fintype.card_fin 3) (Fintype.card_fin t) (zarankiewicz m m 3 t)).mp le_rfl hG hFree
    have heq : #G.edgeFinset = zarankiewicz m m 3 t := by omega
    rw [← heq]
    exact card_edgeFinset_sq_le_of_free_completeBipartiteGraph_three_bipartite
      (Fintype.card_fin m) (Fintype.card_fin m) ht hG hFree

/-- Füredi's upper bound on the number of edges in a balanced $K_{3, t}$-free bipartite graph
`G ≤ completeBipartiteGraph V W` with `Fintype.card V = m`, `Fintype.card W = m`, and `3 ≤ t`:
`(#G.edgeFinset : ℝ) ≤ (t - 2)^{1/3} * m^{5/3} + 2 * m^{4/3} + m`. -/
theorem card_edgeFinset_le_of_free_completeBipartiteGraph_three_bipartite {V W : Type*}
    [Fintype V] [Fintype W] {G : SimpleGraph (V ⊕ W)} [DecidableRel G.Adj] {m t : ℕ}
    (hmV : Fintype.card V = m) (hmW : Fintype.card W = m) (ht : 3 ≤ t)
    (hG : G ≤ completeBipartiteGraph V W)
    (hFree : (completeBipartiteGraph (Fin 3) (Fin t)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 3) +
        2 * (m : ℝ) ^ ((4 : ℝ) / 3) + (m : ℝ) :=
  furedi_edge_bound_of_sq_le ht
    (card_edgeFinset_sq_le_of_free_completeBipartiteGraph_three_bipartite hmV hmW
      (by omega) hG hFree)

/-- Füredi's upper bound for the symmetric Zarankiewicz function `zarankiewicz m m 3 t` (`3 ≤ t`):
`(zarankiewicz m m 3 t : ℝ) ≤ (t - 2)^{1/3} * m^{5/3} + 2 * m^{4/3} + m`. -/
theorem zarankiewicz_symm_three_le {t : ℕ} (ht : 3 ≤ t) (m : ℕ) :
    (zarankiewicz m m 3 t : ℝ) ≤
      ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 3) +
        2 * (m : ℝ) ^ ((4 : ℝ) / 3) + (m : ℝ) := by
  rw [zarankiewicz_le_iff_of_nonneg (Fintype.card_fin m) (Fintype.card_fin m)
    (Fintype.card_fin 3) (Fintype.card_fin t) (by positivity)]
  intro G _ hG hFree
  exact card_edgeFinset_le_of_free_completeBipartiteGraph_three_bipartite
    (Fintype.card_fin m) (Fintype.card_fin m) ht hG hFree

/-- Füredi's symmetric Zarankiewicz bound specialized to $K_{3, 3}$ (`t = 3`):
`(zarankiewicz m m 3 3 : ℝ) ≤ m^{5/3} + 2 * m^{4/3} + m`. -/
theorem zarankiewicz_symm_three_three_le (m : ℕ) :
    (zarankiewicz m m 3 3 : ℝ) ≤
      (m : ℝ) ^ ((5 : ℝ) / 3) + 2 * (m : ℝ) ^ ((4 : ℝ) / 3) + (m : ℝ) := by
  have h := zarankiewicz_symm_three_le (le_rfl : 3 ≤ 3) m
  norm_num at h
  exact h

end BalancedBipartite

/-! ### 3. General Simple-Graph Extremal Bounds and $K_{3, 3}$ Benchmarks -/

section ExtremalNumber

/-- Füredi's upper bound on the Turán extremal number of $K_{3, t}$ (`3 ≤ t`):
`(extremalNumber n (completeBipartiteGraph (Fin 3) (Fin t)) : ℝ) ≤ (1 / 2) * (t - 2)^{1/3} *
n^{5/3} + n^{4/3} + (1 / 2) * n`. -/
theorem extremalNumber_completeBipartiteGraph_three_le {t : ℕ} (ht : 3 ≤ t) (n : ℕ) :
    (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin t)) : ℝ) ≤
      (1 / 2 : ℝ) * ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (n : ℝ) ^ ((5 : ℝ) / 3) +
        (n : ℝ) ^ ((4 : ℝ) / 3) + (1 / 2 : ℝ) * (n : ℝ) := by
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have h2 :
      2 * (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin t)) : ℝ) ≤
        (zarankiewicz n n 3 t : ℝ) := by
    exact_mod_cast
      two_mul_extremalNumber_le_zarankiewicz_symm (n := n) (Fintype.card_fin 3) (Fintype.card_fin t)
  have hz := zarankiewicz_symm_three_le ht n
  linarith

/-- Füredi's upper bound on the number of edges in a $K_{3, t}$-free finite simple graph (`3 ≤ t`):
`(#G.edgeFinset : ℝ) ≤ (1 / 2) * (t - 2)^{1/3} * |V|^{5/3} + |V|^{4/3} + (1 / 2) * |V|`. -/
theorem card_edgeFinset_le_of_free_completeBipartiteGraph_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {t : ℕ} (ht : 3 ≤ t)
    (hFree : (completeBipartiteGraph (Fin 3) (Fin t)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      (1 / 2 : ℝ) * ((t - 2 : ℕ) : ℝ) ^ ((1 : ℝ) / 3) * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 3) +
        (Fintype.card V : ℝ) ^ ((4 : ℝ) / 3) + (1 / 2 : ℝ) * (Fintype.card V : ℝ) := by
  have hle : (#G.edgeFinset : ℝ) ≤
      (extremalNumber (Fintype.card V) (completeBipartiteGraph (Fin 3) (Fin t)) : ℝ) := by
    exact_mod_cast card_edgeFinset_le_extremalNumber hFree
  exact hle.trans (extremalNumber_completeBipartiteGraph_three_le ht (Fintype.card V))

/-- Füredi's sharp-constant upper bound on the Turán extremal number of $K_{3, 3}$:
`(extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) ≤ (1 / 2) * n^{5/3} + n^{4/3} +
(1 / 2) * n`. -/
theorem extremalNumber_completeBipartiteGraph_three_three_le (n : ℕ) :
    (extremalNumber n (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) ≤
      (1 / 2 : ℝ) * (n : ℝ) ^ ((5 : ℝ) / 3) + (n : ℝ) ^ ((4 : ℝ) / 3) +
        (1 / 2 : ℝ) * (n : ℝ) := by
  have h := extremalNumber_completeBipartiteGraph_three_le (le_rfl : 3 ≤ 3) n
  norm_num at h
  exact h

/-- Füredi's sharp-constant upper bound on the number of edges in a $K_{3, 3}$-free finite simple
graph: `(#G.edgeFinset : ℝ) ≤ (1 / 2) * |V|^{5/3} + |V|^{4/3} + (1 / 2) * |V|`. -/
theorem card_edgeFinset_le_of_free_completeBipartiteGraph_three_three {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hFree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free G) :
    (#G.edgeFinset : ℝ) ≤
      (1 / 2 : ℝ) * (Fintype.card V : ℝ) ^ ((5 : ℝ) / 3) +
        (Fintype.card V : ℝ) ^ ((4 : ℝ) / 3) + (1 / 2 : ℝ) * (Fintype.card V : ℝ) := by
  have hle : (#G.edgeFinset : ℝ) ≤
      (extremalNumber (Fintype.card V) (completeBipartiteGraph (Fin 3) (Fin 3)) : ℝ) := by
    exact_mod_cast card_edgeFinset_le_extremalNumber hFree
  exact hle.trans (extremalNumber_completeBipartiteGraph_three_three_le (Fintype.card V))

/-- Every simple graph on fewer than `6` vertices is $K_{3, 3}$-free because `Fin 3 ⊕ Fin 3` has
cardinality `6`. -/
theorem free_completeBipartiteGraph_three_three_of_card_lt_six {V : Type*} [Fintype V]
    (hV : Fintype.card V < 6) (G : SimpleGraph V) :
    (completeBipartiteGraph (Fin 3) (Fin 3)).Free G := by
  rintro ⟨f⟩
  have hcard : Fintype.card (Fin 3 ⊕ Fin 3) ≤ Fintype.card V :=
    Fintype.card_le_of_injective f f.injective
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  omega

/-- Exact extremal number of $K_{3, 3}$ on `5` vertices: `K_5` has `10` edges and is
$K_{3, 3}$-free. -/
theorem extremalNumber_five_completeBipartiteGraph_three_three :
    extremalNumber 5 (completeBipartiteGraph (Fin 3) (Fin 3)) = 10 := by
  have htop5 : #(⊤ : SimpleGraph (Fin 5)).edgeFinset = 10 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  apply le_antisymm
  · rw [← Fintype.card_fin 5, extremalNumber_le_iff]
    intro G _ _
    exact (Finset.card_le_card (edgeFinset_mono le_top)).trans_eq htop5
  · have hfree : (completeBipartiteGraph (Fin 3) (Fin 3)).Free (⊤ : SimpleGraph (Fin 5)) :=
      free_completeBipartiteGraph_three_three_of_card_lt_six (by simp) _
    have hle := card_edgeFinset_le_extremalNumber hfree
    rw [htop5, Fintype.card_fin] at hle
    exact hle

/-- The complete graph `⊤ : SimpleGraph (Fin 6)` on `6` vertices contains a copy of $K_{3, 3}$ and
is therefore not $K_{3, 3}$-free. -/
theorem not_free_completeBipartiteGraph_three_three_top_fin_six :
    ¬ (completeBipartiteGraph (Fin 3) (Fin 3)).Free (⊤ : SimpleGraph (Fin 6)) := by
  rw [not_free]
  exact ⟨{
    toHom := {
      toFun := finSumFinEquiv
      map_rel' := fun hadj ↦ by
        simp only [top_adj]
        exact finSumFinEquiv.injective.ne ((completeBipartiteGraph (Fin 3) (Fin 3)).ne_of_adj hadj)
    }
    injective' := finSumFinEquiv.injective
  }⟩

/-- Because `⊤ : SimpleGraph (Fin 6)` is the unique `6`-vertex simple graph with `15` edges and
contains $K_{3, 3}$, the extremal number `extremalNumber 6 (completeBipartiteGraph (Fin 3) (Fin 3))`
is at most `14`. -/
theorem extremalNumber_six_completeBipartiteGraph_three_three_le :
    extremalNumber 6 (completeBipartiteGraph (Fin 3) (Fin 3)) ≤ 14 := by
  rw [← Fintype.card_fin 6, extremalNumber_le_iff]
  intro G _ hFree
  have htop_card : #(⊤ : SimpleGraph (Fin 6)).edgeFinset = 15 := by
    rw [card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hle_top : #G.edgeFinset ≤ 15 :=
    (Finset.card_le_card (edgeFinset_mono le_top)).trans_eq htop_card
  by_contra hgt
  have heq_card : #(⊤ : SimpleGraph (Fin 6)).edgeFinset ≤ #G.edgeFinset := by omega
  have heq_edges : G.edgeFinset = (⊤ : SimpleGraph (Fin 6)).edgeFinset :=
    Finset.eq_of_subset_of_card_le (edgeFinset_mono le_top) heq_card
  have hG_top : G = ⊤ := edgeFinset_inj.mp heq_edges
  exact not_free_completeBipartiteGraph_three_three_top_fin_six (hG_top ▸ hFree)

/-- Exact symmetric Zarankiewicz value `zarankiewicz 3 3 3 3 = 8`: deleting a single edge from
`completeBipartiteGraph (Fin 3) (Fin 3)` leaves an `8`-edge $K_{3, 3}$-free bipartite graph. -/
theorem zarankiewicz_three_three_three_three :
    zarankiewicz 3 3 3 3 = 8 := by
  classical
  have hcard_K33 : #(completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset = 9 := by
    have h := sum_degree_inl_eq_edges (le_rfl : completeBipartiteGraph (Fin 3) (Fin 3) ≤ _)
    have hdeg : ∀ v : Fin 3,
        (completeBipartiteGraph (Fin 3) (Fin 3)).degree (Sum.inl v) = 3 := fun v ↦ by
      rw [← card_rightNbhd_eq_degree le_rfl v]
      have hnb : rightNbhd (completeBipartiteGraph (Fin 3) (Fin 3)) v = Finset.univ := by
        ext w
        simp [rightNbhd, completeBipartiteGraph_adj]
      simp [hnb]
    simp only [hdeg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    omega
  apply le_antisymm
  · rw [zarankiewicz_le_iff (Fintype.card_fin 3) (Fintype.card_fin 3)
      (Fintype.card_fin 3) (Fintype.card_fin 3)]
    intro G _ hG hFree
    have hle9 : #G.edgeFinset ≤ 9 :=
      (Finset.card_le_card (edgeFinset_mono hG)).trans_eq hcard_K33
    by_contra hgt
    have heq9 : #(completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset ≤ #G.edgeFinset := by omega
    have heq_edges : G.edgeFinset = (completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset :=
      Finset.eq_of_subset_of_card_le (edgeFinset_mono hG) heq9
    have hG_eq : G = completeBipartiteGraph (Fin 3) (Fin 3) := edgeFinset_inj.mp heq_edges
    exact hFree (hG_eq ▸ IsContained.refl _)
  · suffices 7 < zarankiewicz 3 3 3 3 by omega
    rw [lt_zarankiewicz_iff (Fintype.card_fin 3) (Fintype.card_fin 3)
      (Fintype.card_fin 3) (Fintype.card_fin 3)]
    let e0 : Sym2 (Fin 3 ⊕ Fin 3) := s(Sum.inl 0, Sum.inr 0)
    let G : SimpleGraph (Fin 3 ⊕ Fin 3) :=
      (completeBipartiteGraph (Fin 3) (Fin 3)).deleteEdges (({e0} : Finset _) : Set _)
    have he0_mem : e0 ∈ (completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset := by
      simp [e0, completeBipartiteGraph_adj]
    have hG_card : #G.edgeFinset = 8 := by
      dsimp only [G]
      rw [edgeFinset_deleteEdges,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr he0_mem),
        hcard_K33, Finset.card_singleton]
    refine ⟨G, inferInstance, deleteEdges_le _, ?_, by omega⟩
    rintro ⟨f⟩
    have hle_edges : #(completeBipartiteGraph (Fin 3) (Fin 3)).edgeFinset ≤ #G.edgeFinset :=
      Finset.card_le_card_of_injOn (Sym2.map f)
        (fun _ he ↦ mem_edgeFinset.mpr (f.toHom.map_mem_edgeSet (mem_edgeFinset.mp he)))
        (fun _ _ _ _ h ↦ Sym2.map.injective f.injective h)
    omega

end ExtremalNumber

end SimpleGraph
