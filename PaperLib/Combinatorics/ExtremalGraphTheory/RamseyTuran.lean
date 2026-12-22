module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteEditDistance
public import PaperLib.Combinatorics.RamseyTuran.Defs
public import PaperLib.Combinatorics.SimpleGraph.OddGirth
public import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Basic

import TauCeti.Combinatorics.SimpleGraph.Density

/-!
# Subgraph Ramsey–Turán Numbers, Odd-Cycle-Free Edge Bounds, and Lower-Regular Pairs

This module develops foundational tools in Ramsey–Turán theory and one-sided bipartite
quasirandomness on canonical `Mathlib` `SimpleGraph` carriers:

1. **Subgraph Ramsey–Turán numbers** (`SimpleGraph.subgraphRamseyTuranNumber`, Sós 1969):
   isomorphism-invariant evaluation for arbitrary forbidden subgraphs `H`, the contrapositive
   containment criterion, monotonicity, comparisons with `SimpleGraph.extremalNumber`, boundary
   evaluations (`m = 0`, `m ≤ 1` for `n ≥ 1`, `m > n`, and `H = K₂`), and exact specialization to
   `SimpleGraph.ramseyTuranNumber` at `H = completeGraph (Fin ℓ)` and `m = s + 1`.
2. **Edge–independence bound for `{C₃, C₅}`-free graphs**: every finite `{C₃, C₅}`-free simple
   graph `F` satisfies `#F.edgeFinset ≤ F.indepNum ^ 2`
   (`SimpleGraph.IsC3C5Free.card_edgeFinset_le_indepNum_sq`), strengthening the `{C₃, C₅, C₇}`-free
   lemma of Lüders–Reiher (2019), with corollaries for subgraph-free graphs and extended odd girth
   `≥ 7` or `≥ 9`, plus sharpness on `cycleGraph 4` and failure on `cycleGraph 5`.
3. **One-sided `ε⁺`-regular (lower-regular) pairs and density convexity**:
   `SimpleGraph.IsLowerRegularPair` and exact averaging of `SimpleGraph.edgeDensity` over `(k, m)`
   subpairs (`SimpleGraph.edgeDensity_eq_avg_powersetCard_rat`,
   `SimpleGraph.edgeDensity_eq_avg_powersetCard`, `SimpleGraph.exists_powersetCard_edgeDensity_le`,
   Komlós–Simonovits 1993).

## Main declarations

* `SimpleGraph.subgraphRamseyTuranNumber`, `SimpleGraph.subgraphRamseyTuranNumber_def`,
  `SimpleGraph.subgraphRamseyTuranNumber_of_fintypeCard_eq`,
  `SimpleGraph.card_edgeFinset_le_subgraphRamseyTuranNumber`,
  `SimpleGraph.IsContained.of_subgraphRamseyTuranNumber_lt_card_edgeFinset`,
  `SimpleGraph.subgraphRamseyTuranNumber_le_iff`,
  `SimpleGraph.subgraphRamseyTuranNumber_completeGraph_succ`,
  `SimpleGraph.subgraphRamseyTuranNumber_le_extremalNumber`,
  `SimpleGraph.subgraphRamseyTuranNumber_mono_right`,
  `SimpleGraph.subgraphRamseyTuranNumber_zero`,
  `SimpleGraph.subgraphRamseyTuranNumber_eq_zero_of_one_le_of_le_one`,
  `SimpleGraph.subgraphRamseyTuranNumber_eq_extremalNumber_of_gt`,
  `SimpleGraph.subgraphRamseyTuranNumber_completeGraph_two`.
* `SimpleGraph.IsC3C5Free.card_edgeFinset_le_indepNum_sq`,
  `SimpleGraph.isC3C5Free_of_free_c3_c5`,
  `SimpleGraph.card_edgeFinset_le_indepNum_sq_of_free_c3_c5`,
  `SimpleGraph.card_edgeFinset_le_indepNum_sq_of_free_c3_c5_c7`,
  `SimpleGraph.isC3C5Free_of_seven_le_eoddGirth`,
  `SimpleGraph.card_edgeFinset_le_indepNum_sq_of_seven_le_eoddGirth`,
  `SimpleGraph.card_edgeFinset_le_indepNum_sq_of_nine_le_eoddGirth`,
  `SimpleGraph.card_edgeFinset_cycleGraph_four_eq_indepNum_sq`,
  `SimpleGraph.indepNum_sq_lt_card_edgeFinset_cycleGraph_five`.
* `SimpleGraph.IsLowerRegularPair`, `SimpleGraph.isLowerRegularPair_def`,
  `SimpleGraph.isLowerRegularPair_iff`, `SimpleGraph.IsLowerRegularPair.symm`,
  `SimpleGraph.isLowerRegularPair_comm`, `SimpleGraph.IsLowerRegularPair.card_filter_degreeIn_lt`,
  `SimpleGraph.isLowerRegularPair_top_of_disjoint`, `SimpleGraph.not_isLowerRegularPair_bot`.
* `SimpleGraph.edgeDensity_eq_avg_powersetCard_rat`,
  `SimpleGraph.edgeDensity_eq_avg_powersetCard`,
  `SimpleGraph.exists_powersetCard_edgeDensity_le`.

## References

* Béla Csaba, *On the Ramsey-Turán problem for 4-cliques*, arXiv:2503.00644 (2025) (source
  licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Subgraph Ramsey–Turán Numbers -/

section ClassicalRamseyTuran

attribute [local instance] Classical.propDecidable

/-- The *subgraph Ramsey–Turán number* `RT(n, H, m)` is the maximum number of edges in an `H`-free
simple graph on `n` vertices with independence number strictly less than `m` (equal to `0` if no
such graph exists). -/
noncomputable def subgraphRamseyTuranNumber (n : ℕ) {W : Type*} (H : SimpleGraph W) (m : ℕ) : ℕ :=
  Finset.sup { G : SimpleGraph (Fin n) | H.Free G ∧ G.indepNum < m } (#·.edgeFinset)

/-- Definitional unfolding of `SimpleGraph.subgraphRamseyTuranNumber`. -/
theorem subgraphRamseyTuranNumber_def (n : ℕ) {W : Type*} (H : SimpleGraph W) (m : ℕ) :
    subgraphRamseyTuranNumber n H m =
      Finset.sup { G : SimpleGraph (Fin n) | H.Free G ∧ G.indepNum < m } (#·.edgeFinset) := by
  rfl

/-- Isomorphism-invariant evaluation of `SimpleGraph.subgraphRamseyTuranNumber` on any finite
vertex type `V` of cardinality `n`. -/
theorem subgraphRamseyTuranNumber_of_fintypeCard_eq {n m : ℕ} {V W : Type*} [Fintype V]
    {H : SimpleGraph W} (hc : Fintype.card V = n) :
    subgraphRamseyTuranNumber n H m =
      Finset.sup { G : SimpleGraph V | H.Free G ∧ G.indepNum < m } (#·.edgeFinset) := by
  let e := Fintype.equivFinOfCardEq hc
  rw [subgraphRamseyTuranNumber_def, le_antisymm_iff]
  and_intros
  on_goal 1 => replace e := e.symm
  all_goals
    rw [Finset.sup_le_iff]
    intro G hG
    rw [Finset.mem_filter] at hG
    have hG' : G.map e ∈
        Finset.univ.filter (fun G' ↦ H.Free G' ∧ G'.indepNum < m) := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_, ?_⟩
      · exact (free_congr .refl (.map e G)).mp hG.2.1
      · exact (Iso.indepNum_eq (.map e G)).symm.trans_lt hG.2.2
    rw [Iso.card_edgeFinset_eq (.map e G)]
    convert @Finset.le_sup _ _ _ _ {G' | H.Free G' ∧ G'.indepNum < m} (#·.edgeFinset) _ hG'

end ClassicalRamseyTuran

section RamseyTuranAPI

variable {n m : ℕ} {V W : Type*}

/-- Every `H`-free finite simple graph `G` with `G.indepNum < m` has at most
`subgraphRamseyTuranNumber (Fintype.card V) H m` edges. -/
theorem card_edgeFinset_le_subgraphRamseyTuranNumber [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} (hfree : H.Free G) (hind : G.indepNum < m) :
    #G.edgeFinset ≤ subgraphRamseyTuranNumber (Fintype.card V) H m := by
  classical
  have hmem : G ∈ Finset.univ.filter (fun G' : SimpleGraph V ↦ H.Free G' ∧ G'.indepNum < m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ G, hfree, hind⟩
  rw [subgraphRamseyTuranNumber_of_fintypeCard_eq (V := V) rfl]
  convert @Finset.le_sup _ _ _ _ {G' : SimpleGraph V | H.Free G' ∧ G'.indepNum < m}
    (#·.edgeFinset) G hmem

/-- Contrapositive Ramsey–Turán principle: if `G.indepNum < m` and `G` has strictly more than
`subgraphRamseyTuranNumber (Fintype.card V) H m` edges, then `G` contains a copy of `H`. -/
theorem IsContained.of_subgraphRamseyTuranNumber_lt_card_edgeFinset [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {H : SimpleGraph W} (hind : G.indepNum < m)
    (h : subgraphRamseyTuranNumber (Fintype.card V) H m < #G.edgeFinset) :
    H ⊑ G := by
  by_contra hfree
  exact not_le_of_gt h (card_edgeFinset_le_subgraphRamseyTuranNumber hfree hind)

/-- `subgraphRamseyTuranNumber (Fintype.card V) H m ≤ k` if and only if every `H`-free simple graph
`G` on `V` satisfying `G.indepNum < m` has at most `k` edges. -/
theorem subgraphRamseyTuranNumber_le_iff [Fintype V] (H : SimpleGraph W) (m k : ℕ) :
    subgraphRamseyTuranNumber (Fintype.card V) H m ≤ k ↔
      ∀ ⦃G : SimpleGraph V⦄ [DecidableRel G.Adj], H.Free G → G.indepNum < m →
        #G.edgeFinset ≤ k := by
  constructor
  · intro hle G _ hfree hind
    exact (card_edgeFinset_le_subgraphRamseyTuranNumber hfree hind).trans hle
  · intro h
    classical
    rw [subgraphRamseyTuranNumber_of_fintypeCard_eq (V := V) rfl]
    refine Finset.sup_le fun G hG ↦ ?_
    rw [Finset.mem_filter] at hG
    exact h hG.2.1 hG.2.2

/-- Exact specialization to clique Ramsey–Turán numbers: for `H = completeGraph (Fin ℓ)` and strict
independence threshold `s + 1`, `subgraphRamseyTuranNumber n (completeGraph (Fin ℓ)) (s + 1)`
equals `ramseyTuranNumber ℓ n s`. -/
theorem subgraphRamseyTuranNumber_completeGraph_succ (ℓ n s : ℕ) :
    subgraphRamseyTuranNumber n (completeGraph (Fin ℓ)) (s + 1) = ramseyTuranNumber ℓ n s := by
  have hcf_iff : ∀ (G : SimpleGraph (Fin n)),
      (completeGraph (Fin ℓ)).Free G ↔ G.CliqueFree ℓ := by
    intro G
    rw [cliqueFree_iff_isEmpty_copy_top_fin, completeGraph_eq_top, Free, IsContained,
      not_nonempty_iff]
  refine le_antisymm ?_ ?_
  · rw [← Fintype.card_fin n, subgraphRamseyTuranNumber_le_iff]
    intro G _ hfree hind
    simpa only [Fintype.card_fin] using
      card_edgeFinset_le_ramseyTuranNumber ((hcf_iff G).mp hfree) (Nat.lt_succ_iff.mp hind)
  · rw [← Fintype.card_fin n, ramseyTuranNumber_le_iff]
    intro G _ hcf hind
    simpa only [Fintype.card_fin] using
      card_edgeFinset_le_subgraphRamseyTuranNumber ((hcf_iff G).mpr hcf) (Nat.lt_succ_iff.mpr hind)

/-- The subgraph Ramsey–Turán number is at most the classical Turán extremal number. -/
theorem subgraphRamseyTuranNumber_le_extremalNumber (n : ℕ) (H : SimpleGraph W) (m : ℕ) :
    subgraphRamseyTuranNumber n H m ≤ extremalNumber n H := by
  rw [← Fintype.card_fin n, subgraphRamseyTuranNumber_le_iff]
  intro G _ hfree _
  simpa only [Fintype.card_fin] using card_edgeFinset_le_extremalNumber hfree

/-- Monotonicity of `SimpleGraph.subgraphRamseyTuranNumber` in the independence-number threshold.
-/
theorem subgraphRamseyTuranNumber_mono_right {H : SimpleGraph W} {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    subgraphRamseyTuranNumber n H m₁ ≤ subgraphRamseyTuranNumber n H m₂ := by
  rw [← Fintype.card_fin n, subgraphRamseyTuranNumber_le_iff]
  intro G _ hfree hind
  simpa only [Fintype.card_fin] using
    card_edgeFinset_le_subgraphRamseyTuranNumber hfree (hind.trans_le hm)

/-- At threshold `m = 0`, no graph satisfies `G.indepNum < 0`, so
`subgraphRamseyTuranNumber n H 0 = 0`. -/
@[simp]
theorem subgraphRamseyTuranNumber_zero (n : ℕ) (H : SimpleGraph W) :
    subgraphRamseyTuranNumber n H 0 = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rw [← Fintype.card_fin n, subgraphRamseyTuranNumber_le_iff]
  intro _ _ _ hind
  exact (Nat.not_lt_zero _ hind).elim

/-- For `1 ≤ n` and `m ≤ 1`, every `n`-vertex graph has independence number at least `1`, so
`subgraphRamseyTuranNumber n H m = 0`. -/
theorem subgraphRamseyTuranNumber_eq_zero_of_one_le_of_le_one (hn : 1 ≤ n) (hm : m ≤ 1)
    (H : SimpleGraph W) :
    subgraphRamseyTuranNumber n H m = 0 := by
  refine Nat.eq_zero_of_le_zero ?_
  rw [← Fintype.card_fin n, subgraphRamseyTuranNumber_le_iff]
  intro G _ _ hind
  have hne : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hpos : G.indepNum ≠ 0 := by
    rw [← cliqueNum_compl]
    exact cliqueNum_ne_zero_of_finite Gᶜ
  omega

/-- When `n < m`, every `n`-vertex graph automatically satisfies `G.indepNum ≤ n < m`, so
`subgraphRamseyTuranNumber n H m` equals `extremalNumber n H`. -/
theorem subgraphRamseyTuranNumber_eq_extremalNumber_of_gt (hnm : n < m) (H : SimpleGraph W) :
    subgraphRamseyTuranNumber n H m = extremalNumber n H := by
  refine le_antisymm (subgraphRamseyTuranNumber_le_extremalNumber n H m) ?_
  rw [← Fintype.card_fin n, extremalNumber_le_iff]
  intro G _ hfree
  have hind : G.indepNum < m := by
    rw [← cliqueNum_compl]
    exact (Gᶜ.cliqueNum_le_natCard.trans_eq (Nat.card_fin n)).trans_lt hnm
  simpa only [Fintype.card_fin] using card_edgeFinset_le_subgraphRamseyTuranNumber hfree hind

/-- Every `K₂`-free graph is edgeless, so
`subgraphRamseyTuranNumber n (completeGraph (Fin 2)) m = 0`. -/
@[simp]
theorem subgraphRamseyTuranNumber_completeGraph_two (n m : ℕ) :
    subgraphRamseyTuranNumber n (completeGraph (Fin 2)) m = 0 := by
  rcases m with _ | s
  · exact subgraphRamseyTuranNumber_zero n _
  · rw [subgraphRamseyTuranNumber_completeGraph_succ, ramseyTuranNumber_two_left]

end RamseyTuranAPI

/-! ### 2. Edge–Independence Bound for `{C₃, C₅}`-Free Graphs -/

section C3C5FreeEdgeBound

/-- **Edge–independence bound for `{C₃, C₅}`-free graphs.** Every finite `{C₃, C₅}`-free simple
graph `F` satisfies `#F.edgeFinset ≤ F.indepNum ^ 2`. -/
theorem IsC3C5Free.card_edgeFinset_le_indepNum_sq {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (hF : F.IsC3C5Free) :
    #F.edgeFinset ≤ F.indepNum ^ 2 := by
  suffices ∀ n : ℕ, ∀ {W : Type _} [Fintype W] {G : SimpleGraph W} [DecidableRel G.Adj],
      Fintype.card W = n → G.IsC3C5Free → #G.edgeFinset ≤ G.indepNum ^ 2 from
    this (Fintype.card V) rfl hF
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro W _ G _ hc hG
    let _ : DecidableEq W := Classical.decEq W
    rcases (Finset.univ : Finset W).eq_empty_or_nonempty with hemp | hne
    · have h0 : G.edgeFinset = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro e _
        induction e using Sym2.ind with | _ u _ =>
        exact Finset.notMem_empty u (hemp ▸ Finset.mem_univ u)
      simp [h0]
    · obtain ⟨v, _, hvmax⟩ := Finset.exists_max_image Finset.univ (fun u ↦ G.degree u) hne
      let d : ℕ := G.degree v
      let N₁ : Finset W := G.neighborFinset v
      let N₂ : Finset W := (Finset.univ \ insert v N₁).filter fun y ↦ ∃ x ∈ N₁, G.Adj x y
      let U : Finset W := Finset.univ \ (insert v N₁ ∪ N₂)
      have hN₁_card : #N₁ = d := G.card_neighborFinset_eq_degree v
      have hN₁_indep : G.IsIndepSet (N₁ : Set W) := by
        intro x hx y hy _ hadj
        have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp hx
        have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp hy
        exact hG.not_triangle hadj hvy.symm hvx
      have hvN₂_indep : G.IsIndepSet ((insert v N₂ : Finset W) : Set W) := by
        intro a ha b hb _ hab
        rcases Finset.mem_insert.mp (Finset.mem_coe.mp ha) with ha_eq | haN₂
        · subst ha_eq
          rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with hb_eq | hbN₂
          · exact G.irrefl (hb_eq ▸ hab)
          · have hb_not : b ∉ insert a N₁ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hbN₂).1).2
            exact hb_not (Finset.mem_insert_of_mem ((G.mem_neighborFinset a b).mpr hab))
        · rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with hb_eq | hbN₂
          · subst hb_eq
            have ha_not : a ∉ insert b N₁ := (Finset.mem_sdiff.mp (Finset.mem_filter.mp haN₂).1).2
            exact ha_not (Finset.mem_insert_of_mem ((G.mem_neighborFinset b a).mpr hab.symm))
          · obtain ⟨x₁, hx₁N₁, hx₁a⟩ := (Finset.mem_filter.mp haN₂).2
            obtain ⟨x₂, hx₂N₁, hx₂b⟩ := (Finset.mem_filter.mp hbN₂).2
            have hvx₁ : G.Adj v x₁ := (G.mem_neighborFinset v x₁).mp hx₁N₁
            have hvx₂ : G.Adj v x₂ := (G.mem_neighborFinset v x₂).mp hx₂N₁
            exact hG.not_five_cycle hvx₁ hx₁a hab hx₂b.symm hvx₂.symm
      have hvN₂_le : #(insert v N₂) ≤ G.indepNum := hvN₂_indep.card_le_indepNum
      have no_edge_N₁_U : ∀ x ∈ N₁, ∀ u ∈ U, ¬ G.Adj x u := by
        intro x hx u hu hxu
        have hu_sdiff := Finset.mem_sdiff.mp hu
        have hu_not_vN₁ : u ∉ insert v N₁ := fun hm ↦ hu_sdiff.2 (Finset.mem_union_left _ hm)
        have hu_in_N₂ : u ∈ N₂ :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, hu_not_vN₁⟩, x, hx, hxu⟩
        exact hu_sdiff.2 (Finset.mem_union_right _ hu_in_N₂)
      have hv_not_U : v ∉ U := fun hvU ↦
        (Finset.mem_sdiff.mp hvU).2 (Finset.mem_union_left _ (Finset.mem_insert_self v N₁))
      have hU_lt : #U < n := by
        rw [← hc, ← Finset.card_univ]
        exact Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.subset_univ U, fun heq ↦ hv_not_U (heq.symm ▸ Finset.mem_univ v)⟩)
      have hGU_free : (G.induce (U : Set W)).IsC3C5Free := hG.induce (U : Set W)
      have hGU_edges : #(G.induce (U : Set W)).edgeFinset ≤ (G.induce (U : Set W)).indepNum ^ 2 :=
        ih (#U) hU_lt (Fintype.card_coe U) hGU_free
      obtain ⟨I₀, hI₀_indep, hI₀_card⟩ := (G.induce (U : Set W)).exists_isNIndepSet_indepNum
      let I : Finset W := I₀.map ⟨Subtype.val, Subtype.val_injective⟩
      have hI_sub_U : I ⊆ U := by
        intro u hu
        rcases Finset.mem_map.mp hu with ⟨w, _, rfl⟩
        exact w.property
      have hdisj_I_N₁ : Disjoint I N₁ := by
        refine Finset.disjoint_left.mpr fun u huI huN₁ ↦ ?_
        exact (Finset.mem_sdiff.mp (hI_sub_U huI)).2
          (Finset.mem_union_left _ (Finset.mem_insert_of_mem huN₁))
      have hIN₁_indep : G.IsIndepSet ((I ∪ N₁ : Finset W) : Set W) := by
        intro a ha b hb hne hab
        rcases Finset.mem_union.mp (Finset.mem_coe.mp ha) with haI | haN₁ <;>
          rcases Finset.mem_union.mp (Finset.mem_coe.mp hb) with hbI | hbN₁
        · rcases Finset.mem_map.mp haI with ⟨u₁, hu₁, rfl⟩
          rcases Finset.mem_map.mp hbI with ⟨u₂, hu₂, rfl⟩
          exact hI₀_indep hu₁ hu₂ (fun h ↦ hne (congrArg Subtype.val h)) hab
        · exact no_edge_N₁_U b hbN₁ a (hI_sub_U haI) hab.symm
        · exact no_edge_N₁_U a haN₁ b (hI_sub_U hbI) hab
        · exact hN₁_indep haN₁ hbN₁ hne hab
      have hindep_add : (G.induce (U : Set W)).indepNum + d ≤ G.indepNum := by
        have hcard : #(I ∪ N₁) = (G.induce (U : Set W)).indepNum + d := by
          rw [Finset.card_union_of_disjoint hdisj_I_N₁, Finset.card_map, hI₀_card, hN₁_card]
        exact hcard ▸ hIN₁_indep.card_le_indepNum
      let embEdge : Sym2 (U : Set W) ↪ Sym2 W :=
        ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩
      have hedge_sub : G.edgeFinset ⊆
          (G.induce (U : Set W)).edgeFinset.map embEdge ∪
            (insert v N₂).biUnion (fun w ↦ G.incidenceFinset w) := by
        intro e he
        induction e using Sym2.ind with | _ a b =>
        rw [mem_edgeFinset] at he
        by_cases habU : a ∈ U ∧ b ∈ U
        · refine Finset.mem_union_left _ (Finset.mem_map.mpr ?_)
          refine ⟨s(⟨a, habU.1⟩, ⟨b, habU.2⟩), ?_, rfl⟩
          exact mem_edgeFinset.mpr he
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ?_)
          have mem_part : ∀ z : W, z ∉ insert v N₂ → z ∈ U ∨ z ∈ N₁ := by
            intro z hz
            by_cases hzvN₁ : z ∈ insert v N₁
            · rcases Finset.mem_insert.mp hzvN₁ with hz_eq | hzN₁
              · exact (hz (hz_eq ▸ Finset.mem_insert_self v N₂)).elim
              · exact Or.inr hzN₁
            · have hzN₂ : z ∉ N₂ := fun hm ↦ hz (Finset.mem_insert_of_mem hm)
              exact Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z,
                fun hun ↦ (Finset.mem_union.mp hun).elim hzvN₁ hzN₂⟩)
          by_cases ha_in : a ∈ insert v N₂
          · refine ⟨a, ha_in, ?_⟩
            rw [G.incidenceFinset_eq_filter]
            exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, Sym2.mem_mk_left a b⟩
          · by_cases hb_in : b ∈ insert v N₂
            · refine ⟨b, hb_in, ?_⟩
              rw [G.incidenceFinset_eq_filter]
              exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr he, Sym2.mem_mk_right a b⟩
            · rcases mem_part a ha_in with haU | haN₁ <;>
                rcases mem_part b hb_in with hbU | hbN₁
              · exact (habU ⟨haU, hbU⟩).elim
              · exact (no_edge_N₁_U b hbN₁ a haU he.symm).elim
              · exact (no_edge_N₁_U a haN₁ b hbU he).elim
              · exact (hN₁_indep haN₁ hbN₁ he.ne he).elim
      have hedge_le : #G.edgeFinset ≤
          #(G.induce (U : Set W)).edgeFinset + ∑ w ∈ insert v N₂, G.degree w := by
        calc #G.edgeFinset
            ≤ #((G.induce (U : Set W)).edgeFinset.map embEdge ∪
                  (insert v N₂).biUnion (fun w ↦ G.incidenceFinset w)) :=
              Finset.card_le_card hedge_sub
          _ ≤ #((G.induce (U : Set W)).edgeFinset.map embEdge) +
                #((insert v N₂).biUnion (fun w ↦ G.incidenceFinset w)) :=
              Finset.card_union_le _ _
          _ ≤ #(G.induce (U : Set W)).edgeFinset +
                ∑ w ∈ insert v N₂, #(G.incidenceFinset w) := by
              rw [Finset.card_map]
              exact Nat.add_le_add_left (Finset.card_biUnion_le) _
          _ = #(G.induce (U : Set W)).edgeFinset + ∑ w ∈ insert v N₂, G.degree w := by
              simp_rw [G.card_incidenceFinset_eq_degree]
      have hdeg_sum : ∑ w ∈ insert v N₂, G.degree w ≤ G.indepNum * d := by
        calc ∑ w ∈ insert v N₂, G.degree w
            ≤ ∑ _ ∈ insert v N₂, d := Finset.sum_le_sum fun w _ ↦ hvmax w (Finset.mem_univ w)
          _ = #(insert v N₂) * d := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ G.indepNum * d := Nat.mul_le_mul_right d hvN₂_le
      have hU_sq : (G.induce (U : Set W)).indepNum ^ 2 ≤ (G.indepNum - d) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have hquad : (G.indepNum - d) ^ 2 + G.indepNum * d ≤ G.indepNum ^ 2 := by
        set k := G.indepNum - d
        have hk : G.indepNum = k + d := by omega
        rw [hk]
        nlinarith
      omega

/-- Every graph containing no subgraph copy of `cycleGraph 3` or `cycleGraph 5` is `{C₃, C₅}`-free.
-/
theorem isC3C5Free_of_free_c3_c5 {V : Type*} {F : SimpleGraph V}
    (h3 : (cycleGraph 3).Free F) (h5 : (cycleGraph 5).Free F) :
    F.IsC3C5Free :=
  ⟨fun ⟨f⟩ ↦ h3 ⟨f.toCopy⟩, fun ⟨f⟩ ↦ h5 ⟨f.toCopy⟩⟩

/-- Every finite simple graph containing no subgraph copy of `cycleGraph 3` or `cycleGraph 5`
satisfies `#F.edgeFinset ≤ F.indepNum ^ 2`. -/
theorem card_edgeFinset_le_indepNum_sq_of_free_c3_c5 {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (h3 : (cycleGraph 3).Free F) (h5 : (cycleGraph 5).Free F) :
    #F.edgeFinset ≤ F.indepNum ^ 2 :=
  (isC3C5Free_of_free_c3_c5 h3 h5).card_edgeFinset_le_indepNum_sq

/-- Every finite simple graph containing no subgraph copy of `cycleGraph 3`, `cycleGraph 5`, or
`cycleGraph 7` (Lüders–Reiher 2019) satisfies `#F.edgeFinset ≤ F.indepNum ^ 2`. -/
theorem card_edgeFinset_le_indepNum_sq_of_free_c3_c5_c7 {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj]
    (h : ∀ k ∈ ({3, 5, 7} : Finset ℕ), (cycleGraph k).Free F) :
    #F.edgeFinset ≤ F.indepNum ^ 2 :=
  card_edgeFinset_le_indepNum_sq_of_free_c3_c5 (h 3 (by simp)) (h 5 (by simp))

/-- Every graph of extended odd girth at least `7` is `{C₃, C₅}`-free. -/
theorem isC3C5Free_of_seven_le_eoddGirth {V : Type*} {F : SimpleGraph V}
    (h : 7 ≤ F.eoddGirth) :
    F.IsC3C5Free := by
  refine isC3C5Free_of_free_c3_c5 (fun h3 ↦ ?_) (fun h5 ↦ ?_)
  · have hle : F.eoddGirth ≤ 3 := by
      simpa [cycleGraph_three_eq_top, eoddGirth_top_fin_three] using h3.eoddGirth_le
    exact absurd (ENat.natCast_le_natCast.mp (h.trans hle)) (by decide)
  · have hle : F.eoddGirth ≤ 5 := by
      simpa [eoddGirth_cycleGraph_five] using h5.eoddGirth_le
    exact absurd (ENat.natCast_le_natCast.mp (h.trans hle)) (by decide)

/-- Every finite simple graph of extended odd girth at least `7` (containing no `3`-cycle or
`5`-cycle) satisfies `#F.edgeFinset ≤ F.indepNum ^ 2`. -/
theorem card_edgeFinset_le_indepNum_sq_of_seven_le_eoddGirth {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (h : 7 ≤ F.eoddGirth) :
    #F.edgeFinset ≤ F.indepNum ^ 2 :=
  (isC3C5Free_of_seven_le_eoddGirth h).card_edgeFinset_le_indepNum_sq

/-- Every finite simple graph of extended odd girth at least `9` (containing no cycle of length
`3`, `5`, or `7`, Lüders–Reiher 2019) satisfies `#F.edgeFinset ≤ F.indepNum ^ 2`. -/
theorem card_edgeFinset_le_indepNum_sq_of_nine_le_eoddGirth {V : Type*} [Fintype V]
    {F : SimpleGraph V} [DecidableRel F.Adj] (h : 9 ≤ F.eoddGirth) :
    #F.edgeFinset ≤ F.indepNum ^ 2 :=
  card_edgeFinset_le_indepNum_sq_of_seven_le_eoddGirth (le_trans (by norm_num) h)

private lemma indepNum_cycleGraph_four_eq : (cycleGraph 4).indepNum = 2 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hcard⟩ := (cycleGraph 4).exists_isNIndepSet_indepNum
    rw [← hcard]
    have hcheck : ∀ t : Finset (Fin 4),
        (∀ u ∈ t, ∀ v ∈ t, u ≠ v → ¬ (cycleGraph 4).Adj u v) → #t ≤ 2 := by decide
    exact hcheck s fun u hu v hv hne ↦ hs hu hv hne
  · have hind : (cycleGraph 4).IsIndepSet (({0, 2} : Finset (Fin 4)) : Set (Fin 4)) := by
      rw [isIndepSet_iff]
      decide
    simpa using hind.card_le_indepNum

/-- Sharpness benchmark for `IsC3C5Free.card_edgeFinset_le_indepNum_sq`: `cycleGraph 4` is
`{C₃, C₅}`-free and attains equality `#(cycleGraph 4).edgeFinset = (cycleGraph 4).indepNum ^ 2`
(both equal to `4`). -/
theorem card_edgeFinset_cycleGraph_four_eq_indepNum_sq :
    #(cycleGraph 4).edgeFinset = (cycleGraph 4).indepNum ^ 2 := by
  have he : #(cycleGraph 4).edgeFinset = 4 := by decide
  rw [he, indepNum_cycleGraph_four_eq]
  norm_num

/-- Hypothesis-sharpness witness: `cycleGraph 5` is triangle-free (`CliqueFree 3`) yet violates
`#F.edgeFinset ≤ F.indepNum ^ 2` (`2 ^ 2 = 4 < 5`), showing that forbidding `C₅` is necessary. -/
theorem indepNum_sq_lt_card_edgeFinset_cycleGraph_five :
    (cycleGraph 5).indepNum ^ 2 < #(cycleGraph 5).edgeFinset := by
  have he : #(cycleGraph 5).edgeFinset = 5 := by decide
  have hind : (cycleGraph 5).indepNum ≤ 2 := by
    obtain ⟨s, hs, hcard⟩ := (cycleGraph 5).exists_isNIndepSet_indepNum
    rw [← hcard]
    have hcheck : ∀ t : Finset (Fin 5),
        (∀ u ∈ t, ∀ v ∈ t, u ≠ v → ¬ (cycleGraph 5).Adj u v) → #t ≤ 2 := by decide
    exact hcheck s fun u hu v hv hne ↦ hs hu hv hne
  have hsq : (cycleGraph 5).indepNum ^ 2 ≤ 4 := Nat.pow_le_pow_left hind 2
  omega

end C3C5FreeEdgeBound

/-! ### 3. One-Sided Lower-Regular (`ε⁺`-Regular) Pairs -/

section LowerRegularPair

variable {V : Type*}

/-- A pair `(A, B)` of finite vertex subsets in a simple graph `G` is `ε`-*lower-regular* (or
`ε⁺`-*regular*) if every pair of subsets `A' ⊆ A` and `B' ⊆ B` with `ε * #A ≤ #A'` and
`ε * #B ≤ #B'` has edge density at least `ε`. -/
@[expose]
def IsLowerRegularPair (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A B : Finset V) : Prop :=
  ∀ ⦃A'⦄, A' ⊆ A → ∀ ⦃B'⦄, B' ⊆ B → ε * #A ≤ #A' → ε * #B ≤ #B' →
    ε ≤ (G.edgeDensity A' B' : ℝ)

/-- Definitional unfolding of `SimpleGraph.IsLowerRegularPair`. -/
theorem isLowerRegularPair_def (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (A B : Finset V) :
    G.IsLowerRegularPair ε A B =
      (∀ ⦃A'⦄, A' ⊆ A → ∀ ⦃B'⦄, B' ⊆ B → ε * #A ≤ #A' → ε * #B ≤ #B' →
        ε ≤ (G.edgeDensity A' B' : ℝ)) := by
  rfl

@[simp, grind =]
theorem isLowerRegularPair_iff {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    {A B : Finset V} :
    G.IsLowerRegularPair ε A B ↔
      ∀ ⦃A'⦄, A' ⊆ A → ∀ ⦃B'⦄, B' ⊆ B → ε * #A ≤ #A' → ε * #B ≤ #B' →
        ε ≤ (G.edgeDensity A' B' : ℝ) := by
  rfl

/-- Symmetry of `SimpleGraph.IsLowerRegularPair` in its two vertex parts. -/
theorem IsLowerRegularPair.symm {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    {A B : Finset V} (h : G.IsLowerRegularPair ε A B) :
    G.IsLowerRegularPair ε B A := by
  intro B' hB' A' hA' hB'c hA'c
  rw [G.edgeDensity_comm]
  exact h hA' hB' hA'c hB'c

/-- Logical symmetry of `SimpleGraph.IsLowerRegularPair`. -/
theorem isLowerRegularPair_comm {G : SimpleGraph V} [DecidableRel G.Adj] {ε : ℝ}
    {A B : Finset V} :
    G.IsLowerRegularPair ε A B ↔ G.IsLowerRegularPair ε B A :=
  ⟨IsLowerRegularPair.symm, IsLowerRegularPair.symm⟩

/-- In an `ε⁺`-regular pair `(A, B)` with `A.Nonempty` and `0 < ε ≤ 1`, strictly fewer than
`ε * #A` vertices of `A` have fewer than `ε * #B` neighbors in `B`. -/
theorem IsLowerRegularPair.card_filter_degreeIn_lt {G : SimpleGraph V} [DecidableRel G.Adj]
    {ε : ℝ} {A B : Finset V} (h : G.IsLowerRegularPair ε A B)
    (hA : A.Nonempty) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (#(A.filter fun v ↦ (G.degreeIn B v : ℝ) < ε * #B) : ℝ) < ε * #A := by
  let S := A.filter fun v ↦ (G.degreeIn B v : ℝ) < ε * #B
  by_contra! hge
  have hS_pos : 0 < (#S : ℝ) := by
    have hA_pos : 0 < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
    nlinarith
  have hS_ne : S.Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hS_pos)
  have hB_ge : ε * #B ≤ #B := by nlinarith [show (0 : ℝ) ≤ #B from Nat.cast_nonneg #B]
  have hdens : ε ≤ (G.edgeDensity S B : ℝ) := h (Finset.filter_subset _ _) Subset.rfl hge hB_ge
  have hmul := G.card_mul_card_mul_edgeDensity_real S B
  have hsum_lt : (#(G.interedges S B) : ℝ) < (#S : ℝ) * (ε * #B) := by
    have hinter : #(G.interedges S B) = ∑ v ∈ S, G.degreeIn B v := by
      rw [← G.cutEdgeCount_def, G.cutEdgeCount_eq_sum_degreeIn_left]
    rw [hinter, Nat.cast_sum]
    calc ∑ v ∈ S, (G.degreeIn B v : ℝ)
        < ∑ _ ∈ S, (ε * #B) :=
          Finset.sum_lt_sum_of_nonempty hS_ne fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = (#S : ℝ) * (ε * #B) := by rw [Finset.sum_const, nsmul_eq_mul]
  have hprod_ge : (#S : ℝ) * (#B : ℝ) * ε ≤ (#S * #B : ℝ) * (G.edgeDensity S B : ℝ) :=
    mul_le_mul_of_nonneg_left hdens (by positivity)
  linarith

/-- Positive benchmark for `SimpleGraph.IsLowerRegularPair`: in the complete graph `⊤`, any two
nonempty disjoint finite subsets form an `ε⁺`-regular pair for `0 < ε ≤ 1`. -/
theorem isLowerRegularPair_top_of_disjoint [DecidableRel (⊤ : SimpleGraph V).Adj]
    {A B : Finset V} {ε : ℝ} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : Disjoint A B)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    (⊤ : SimpleGraph V).IsLowerRegularPair ε A B := by
  intro A' hA' B' hB' hA'c hB'c
  have hA'_pos : 0 < (#A' : ℝ) := lt_of_lt_of_le (mul_pos hε0 (Nat.cast_pos.mpr hA.card_pos)) hA'c
  have hB'_pos : 0 < (#B' : ℝ) := lt_of_lt_of_le (mul_pos hε0 (Nat.cast_pos.mpr hB.card_pos)) hB'c
  have hinter : (⊤ : SimpleGraph V).interedges A' B' = A' ×ˢ B' := by
    ext ⟨a, b⟩
    simp only [mem_interedges_iff, Finset.mem_product, top_adj]
    exact ⟨fun h ↦ ⟨h.1, h.2.1⟩,
      fun ⟨ha, hb⟩ ↦ ⟨ha, hb, (hAB.mono hA' hB').forall_ne_finset ha hb⟩⟩
  have hdens : ((⊤ : SimpleGraph V).edgeDensity A' B' : ℝ) = 1 := by
    rw [edgeDensity_def, hinter, Finset.card_product]
    push_cast
    exact div_self (mul_ne_zero hA'_pos.ne' hB'_pos.ne')
  exact hdens ▸ hε1

/-- Negative benchmark for `SimpleGraph.IsLowerRegularPair`: in the edgeless graph `⊥`, no pair of
finite subsets is `ε⁺`-regular for `0 < ε ≤ 1`. -/
theorem not_isLowerRegularPair_bot [DecidableRel (⊥ : SimpleGraph V).Adj]
    {A B : Finset V} {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    ¬ (⊥ : SimpleGraph V).IsLowerRegularPair ε A B := by
  intro h
  have hAc : ε * #A ≤ #A := by nlinarith [show (0 : ℝ) ≤ #A from Nat.cast_nonneg #A]
  have hBc : ε * #B ≤ #B := by nlinarith [show (0 : ℝ) ≤ #B from Nat.cast_nonneg #B]
  have hinter : (⊥ : SimpleGraph V).interedges A B = ∅ := by
    ext ⟨a, b⟩
    simp [mem_interedges_iff]
  have hdens : ((⊥ : SimpleGraph V).edgeDensity A B : ℝ) = 0 := by
    simp [edgeDensity_def, hinter]
  have hle := h Subset.rfl Subset.rfl hAc hBc
  linarith

end LowerRegularPair

/-! ### 4. Edge-Density Averaging (Convexity of Density) -/

section DensityConvexity

variable {V : Type*}

private lemma card_powersetCard_filter_mem [DecidableEq V] {A : Finset V} {x : V} (hx : x ∈ A)
    {k : ℕ} (hk1 : 1 ≤ k) :
    #{X ∈ A.powersetCard k | x ∈ X} = (#A - 1).choose (k - 1) := by
  rw [← Finset.card_erase_of_mem hx, ← Finset.card_powersetCard (k - 1) (A.erase x)]
  refine Finset.card_bij' (fun X _ ↦ X.erase x) (fun X₀ _ ↦ insert x X₀) ?_ ?_ ?_ ?_
  · intro X hX
    rcases Finset.mem_filter.mp hX with ⟨hXk, hxX⟩
    rcases Finset.mem_powersetCard.mp hXk with ⟨hXA, hcardX⟩
    exact Finset.mem_powersetCard.mpr
      ⟨Finset.erase_subset_erase x hXA, by rw [Finset.card_erase_of_mem hxX, hcardX]⟩
  · intro X₀ hX₀
    rcases Finset.mem_powersetCard.mp hX₀ with ⟨hX₀A, hcardX₀⟩
    have hx_not : x ∉ X₀ := fun hm ↦ Finset.notMem_erase x A (hX₀A hm)
    refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨?_, ?_⟩, Finset.mem_insert_self x X₀⟩
    · exact Finset.insert_subset hx (hX₀A.trans (Finset.erase_subset x A))
    · rw [Finset.card_insert_of_notMem hx_not, hcardX₀]
      omega
  · intro X hX
    exact Finset.insert_erase (Finset.mem_filter.mp hX).2
  · intro X₀ hX₀
    have hx_not : x ∉ X₀ := fun hm ↦
      Finset.notMem_erase x A ((Finset.mem_powersetCard.mp hX₀).1 hm)
    exact Finset.erase_insert hx_not

private lemma sum_powersetCard_card_interedges (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k m : ℕ} (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) :
    ∑ X ∈ A.powersetCard k, ∑ Y ∈ B.powersetCard m, #(G.interedges X Y) =
      #(G.interedges A B) * ((#A - 1).choose (k - 1) * (#B - 1).choose (m - 1)) := by
  let _ : DecidableEq V := Classical.decEq V
  have hsub : ∀ {X Y : Finset V}, X ⊆ A → Y ⊆ B →
      #(G.interedges X Y) =
        ∑ p ∈ G.interedges A B, (if p.1 ∈ X then 1 else 0) * (if p.2 ∈ Y then 1 else 0) := by
    intro X Y hXA hYB
    have hfilt : G.interedges X Y = {p ∈ G.interedges A B | p.1 ∈ X ∧ p.2 ∈ Y} := by
      ext ⟨a, b⟩
      simp only [mem_interedges_iff, Finset.mem_filter]
      exact ⟨fun ⟨ha, hb, hadj⟩ ↦ ⟨⟨hXA ha, hYB hb, hadj⟩, ha, hb⟩,
        fun ⟨⟨_, _, hadj⟩, ha, hb⟩ ↦ ⟨ha, hb, hadj⟩⟩
    rw [hfilt, Finset.card_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    by_cases h1 : p.1 ∈ X <;> by_cases h2 : p.2 ∈ Y <;> simp [h1, h2]
  calc ∑ X ∈ A.powersetCard k, ∑ Y ∈ B.powersetCard m, #(G.interedges X Y)
      = ∑ X ∈ A.powersetCard k, ∑ Y ∈ B.powersetCard m,
          ∑ p ∈ G.interedges A B, (if p.1 ∈ X then 1 else 0) * (if p.2 ∈ Y then 1 else 0) := by
        refine Finset.sum_congr rfl fun X hX ↦ Finset.sum_congr rfl fun Y hY ↦ ?_
        exact hsub (Finset.mem_powersetCard.mp hX).1 (Finset.mem_powersetCard.mp hY).1
    _ = ∑ p ∈ G.interedges A B,
          (∑ X ∈ A.powersetCard k, if p.1 ∈ X then 1 else 0) *
            (∑ Y ∈ B.powersetCard m, if p.2 ∈ Y then 1 else 0) := by
        simp_rw [Finset.sum_comm (s := B.powersetCard m)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun X _ ↦ ?_
        rw [← Finset.mul_sum]
    _ = ∑ _ ∈ G.interedges A B, (#A - 1).choose (k - 1) * (#B - 1).choose (m - 1) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rcases (G.mem_interedges_iff).mp hp with ⟨hpA, hpB, _⟩
        rw [← Finset.card_filter, ← Finset.card_filter,
          card_powersetCard_filter_mem hpA hk1, card_powersetCard_filter_mem hpB hm1]
    _ = #(G.interedges A B) * ((#A - 1).choose (k - 1) * (#B - 1).choose (m - 1)) := by
        rw [Finset.sum_const, smul_eq_mul]

/-- **Convexity (averaging) of bipartite edge density over `ℚ`.** For `1 ≤ k ≤ #A` and
`1 ≤ m ≤ #B`, `G.edgeDensity A B` equals the uniform average of `G.edgeDensity X Y` over all
`k`-subsets `X ⊆ A` and `m`-subsets `Y ⊆ B`. -/
theorem edgeDensity_eq_avg_powersetCard_rat (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k m : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ #A) (hm1 : 1 ≤ m) (hmB : m ≤ #B) :
    G.edgeDensity A B =
      (1 / ((Nat.choose #A k : ℚ) * Nat.choose #B m)) *
        ∑ X ∈ A.powersetCard k, ∑ Y ∈ B.powersetCard m, G.edgeDensity X Y := by
  have hAbsA : #A * (#A - 1).choose (k - 1) = (#A).choose k * k := by
    have h := Nat.add_one_mul_choose_eq (#A - 1) (k - 1)
    rwa [Nat.sub_add_cancel (hk1.trans hkA), Nat.sub_add_cancel hk1] at h
  have hAbsB : #B * (#B - 1).choose (m - 1) = (#B).choose m * m := by
    have h := Nat.add_one_mul_choose_eq (#B - 1) (m - 1)
    rwa [Nat.sub_add_cancel (hm1.trans hmB), Nat.sub_add_cancel hm1] at h
  have hsum_dens : ∑ X ∈ A.powersetCard k, ∑ Y ∈ B.powersetCard m, G.edgeDensity X Y =
      (((∑ X ∈ A.powersetCard k, ∑ Y ∈ B.powersetCard m, #(G.interedges X Y) : ℕ) : ℚ)) /
        ((k : ℚ) * m) := by
    have hcast : (∑ X ∈ A.powersetCard k, ∑ Y ∈ B.powersetCard m, (#(G.interedges X Y) : ℚ)) =
        ((∑ X ∈ A.powersetCard k, ∑ Y ∈ B.powersetCard m, #(G.interedges X Y) : ℕ) : ℚ) := by
      push_cast
      rfl
    rw [← hcast, div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun X hX ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun Y hY ↦ ?_
    rw [edgeDensity_def, (Finset.mem_powersetCard.mp hX).2, (Finset.mem_powersetCard.mp hY).2,
      div_eq_mul_inv]
  rw [hsum_dens, G.sum_powersetCard_card_interedges hk1 hm1, edgeDensity_def]
  have hA_ne : (#A : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hB_ne : (#B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcA_ne : ((#A).choose k : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hkA).ne'
  have hcB_ne : ((#B).choose m : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.choose_pos hmB).ne'
  have hAbsAq : (#A : ℚ) * ((#A - 1).choose (k - 1) : ℚ) = ((#A).choose k : ℚ) * k := by
    exact_mod_cast hAbsA
  have hAbsBq : (#B : ℚ) * ((#B - 1).choose (m - 1) : ℚ) = ((#B).choose m : ℚ) * m := by
    exact_mod_cast hAbsB
  push_cast
  field_simp
  calc (#(G.interedges A B) : ℚ) * ((#A).choose k : ℚ) * ((#B).choose m : ℚ) * (k : ℚ) * m
      = (#(G.interedges A B) : ℚ) * (((#A).choose k : ℚ) * k) *
          (((#B).choose m : ℚ) * m) := by ring
    _ = (#(G.interedges A B) : ℚ) * ((#A : ℚ) * ((#A - 1).choose (k - 1) : ℚ)) *
          ((#B : ℚ) * ((#B - 1).choose (m - 1) : ℚ)) := by rw [hAbsAq, hAbsBq]
    _ = (#(G.interedges A B) : ℚ) * (#A : ℚ) * (#B : ℚ) *
          ((#A - 1).choose (k - 1) : ℚ) * ((#B - 1).choose (m - 1) : ℚ) := by ring

/-- **Convexity (averaging) of bipartite edge density over `ℝ`.** -/
theorem edgeDensity_eq_avg_powersetCard (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k m : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ #A) (hm1 : 1 ≤ m) (hmB : m ≤ #B) :
    (G.edgeDensity A B : ℝ) =
      (1 / ((Nat.choose #A k : ℝ) * Nat.choose #B m)) *
        ∑ X ∈ A.powersetCard k, ∑ Y ∈ B.powersetCard m, (G.edgeDensity X Y : ℝ) := by
  have hq := congrArg (Rat.cast : ℚ → ℝ) (G.edgeDensity_eq_avg_powersetCard_rat hk1 hkA hm1 hmB)
  push_cast at hq
  exact hq

/-- **Low-density fixed-size subpair extraction.** For `1 ≤ k ≤ #A` and `1 ≤ m ≤ #B`, there exist
subsets `X ⊆ A` of cardinality `k` and `Y ⊆ B` of cardinality `m` such that
`G.edgeDensity X Y ≤ G.edgeDensity A B`. -/
theorem exists_powersetCard_edgeDensity_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Finset V} {k m : ℕ} (hk1 : 1 ≤ k) (hkA : k ≤ #A) (hm1 : 1 ≤ m) (hmB : m ≤ #B) :
    ∃ X ⊆ A, ∃ Y ⊆ B, #X = k ∧ #Y = m ∧ G.edgeDensity X Y ≤ G.edgeDensity A B := by
  let P := A.powersetCard k ×ˢ B.powersetCard m
  have hprod_nat : 0 < (#A).choose k * (#B).choose m :=
    Nat.mul_pos (Nat.choose_pos hkA) (Nat.choose_pos hmB)
  have hP_card : #P = (#A).choose k * (#B).choose m := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard]
  have hP_ne : P.Nonempty := Finset.card_pos.mp (hP_card ▸ hprod_nat)
  by_contra! hgt
  have hlt : ∑ _ ∈ P, G.edgeDensity A B < ∑ p ∈ P, G.edgeDensity p.1 p.2 := by
    refine Finset.sum_lt_sum_of_nonempty hP_ne fun ⟨X, Y⟩ hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨hX, hY⟩
    rcases Finset.mem_powersetCard.mp hX with ⟨hXA, hXk⟩
    rcases Finset.mem_powersetCard.mp hY with ⟨hYB, hYm⟩
    exact hgt X hXA Y hYB hXk hYm
  rw [Finset.sum_const, nsmul_eq_mul, hP_card, Nat.cast_mul, Finset.sum_product] at hlt
  have havg := G.edgeDensity_eq_avg_powersetCard_rat hk1 hkA hm1 hmB
  have hprod_pos : (0 : ℚ) < ((#A).choose k : ℚ) * (#B).choose m := by exact_mod_cast hprod_nat
  have heq : (((#A).choose k : ℚ) * (#B).choose m) * G.edgeDensity A B =
      ∑ X ∈ A.powersetCard k, ∑ Y ∈ B.powersetCard m, G.edgeDensity X Y := by
    rw [havg, ← mul_assoc, mul_one_div_cancel hprod_pos.ne', one_mul]
  exact lt_irrefl _ (heq ▸ hlt)

end DensityConvexity

end SimpleGraph
