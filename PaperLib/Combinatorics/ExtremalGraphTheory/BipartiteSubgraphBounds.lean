/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.BipartiteSubgraph
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Edwards's Theorem and the Erdős–Gyárfás–Kohayakawa Bounds

Extremal lower bounds on the maximum bipartite subgraph size (`SimpleGraph.maxCutSize`) and the
minimum bipartite subgraph function `SimpleGraph.minBipartiteSubgraphSize` on finite simple
graphs:

1. **Edwards's Quadratic Bound (1973)**:
   - `edwards_maxCutSize_nat`: every finite graph with `m > 2 * k ^ 2 + k` edges satisfies
     `m + k + 1 ≤ 2 * G.maxCutSize`.
   - `edwards_maxCutSize_real`: real-valued ceiling form
     `⌈m / 2 + (√(8m + 1) - 1) / 8⌉₊ ≤ G.maxCutSize`.
   - `edwards_minBipartiteSubgraphSize`: `⌈m / 2 + (√(8m + 1) - 1) / 8⌉₊ ≤ b(n, m)` for all
     `m ≤ Nat.choose n 2`.
2. **Erdős–Gyárfás–Kohayakawa Linear Vertex-Order Bounds (1997)**:
   - `egk_connected_maxCutSize` and `egk_connected_maxCutSize_real`: every connected `n`-vertex
     graph with `m` edges satisfies `2 * m + n ≤ 4 * G.maxCutSize + 1`.
   - `egk_no_isolated_maxCutSize` and `egk_no_isolated_maxCutSize_real`: every `n`-vertex graph
     without isolated vertices satisfies `3 * m + n ≤ 6 * G.maxCutSize`.
3. **Concrete Sharpness Witnesses** on `K₅` and `C₃`.

## Main declarations

- `SimpleGraph.edwards_maxCutSize_nat`, `SimpleGraph.edwards_maxCutSize_real`,
  `SimpleGraph.edwards_minBipartiteSubgraphSize`
- `SimpleGraph.egk_connected_maxCutSize`, `SimpleGraph.egk_connected_maxCutSize_real`,
  `SimpleGraph.egk_no_isolated_maxCutSize`, `SimpleGraph.egk_no_isolated_maxCutSize_real`
- `SimpleGraph.edwards_maxCutSize_nat_completeGraph_five`,
  `SimpleGraph.egk_connected_maxCutSize_cycleGraph_three`,
  `SimpleGraph.egk_no_isolated_maxCutSize_cycleGraph_three`

## References

* Ashley Armbruster, Jieqi Di, Nicholas Hanson, Nathan Shank, *On proportional network
  connectivity*, arXiv:2106.16242 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset

/-! ### 0. Instance and Cardinality Congruence Helpers -/

section Helpers

private lemma card_coe_finset_eq {V : Type*} (S : Finset V) [inst : Fintype ↥(S : Set V)] :
    @Fintype.card ↥(S : Set V) inst = S.card := by
  rw [Subsingleton.elim inst (FinsetCoe.fintype S)]
  exact @Fintype.card_coe V S (FinsetCoe.fintype S)

private lemma card_compl_singleton_eq {V : Type*} [Fintype V] (v : V)
    [Fintype ↥({v}ᶜ : Set V)] :
    Fintype.card ↥({v}ᶜ : Set V) = Fintype.card V - 1 := by
  classical
  let T : Finset V := (Finset.univ : Finset V).erase v
  let e : ↥({v}ᶜ : Set V) ≃ ↥(T : Set V) :=
    { toFun := fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨x.property, Finset.mem_univ _⟩⟩
      invFun := fun y ↦ ⟨y.val, (Finset.mem_erase.mp y.property).1⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, card_coe_finset_eq T,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma card_compl_pair_eq {V : Type*} [Fintype V] {u v : V} (huv : u ≠ v)
    [Fintype ↥({u, v} : Set V)ᶜ] :
    Fintype.card ↥({u, v} : Set V)ᶜ = Fintype.card V - 2 := by
  classical
  let T : Finset V := ((Finset.univ : Finset V).erase u).erase v
  let e : ↥({u, v} : Set V)ᶜ ≃ ↥(T : Set V) :=
    { toFun := fun x ↦ ⟨x.val, Finset.mem_erase.mpr ⟨fun h ↦ x.property (Or.inr h),
        Finset.mem_erase.mpr ⟨fun h ↦ x.property (Or.inl h), Finset.mem_univ _⟩⟩⟩
      invFun := fun y ↦ ⟨y.val, fun h ↦ by
        rcases h with h | h
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp y.property).2).1 h
        · exact (Finset.mem_erase.mp y.property).1 h⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Fintype.card_congr e, card_coe_finset_eq T,
    Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ, Nat.sub_sub]

private def induceComplPairIso {V : Type*} (G : SimpleGraph V) {u v : V} (huv : u ≠ v) :
    (G.induce ({v}ᶜ : Set V)).induce ({⟨u, huv⟩}ᶜ : Set ↥({v}ᶜ : Set V)) ≃g
      G.induce ({u, v} : Set V)ᶜ where
  toFun x := ⟨x.val.val, fun hx ↦ by
    rcases hx with h | h
    · exact x.property (Subtype.ext h)
    · exact x.val.property h⟩
  invFun y := ⟨⟨y.val, fun hy ↦ y.property (Or.inr hy)⟩, fun hy ↦
    y.property (Or.inl (congrArg Subtype.val hy))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

private lemma connected_of_iso {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (hG : G.Connected) : H.Connected :=
  { preconnected := fun x y ↦ by
      have hr : G.Reachable (e.symm x) (e.symm y) := hG.preconnected _ _
      simpa using hr.map e.toHom
    nonempty := ⟨e hG.nonempty.some⟩ }

private lemma cutEdgeCount_map_subtype {V : Type*}
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Set V) (X' Y' : Finset ↥S) :
    (G.induce S).cutEdgeCount X' Y' =
      G.cutEdgeCount (X'.map ⟨Subtype.val, Subtype.val_injective⟩)
        (Y'.map ⟨Subtype.val, Subtype.val_injective⟩) := by
  classical
  let emb : ↥S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  rw [cutEdgeCount_eq_sum_degreeIn_left, cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_map]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  refine Finset.card_bij (fun y _ ↦ (y : V)) ?_ ?_ ?_
  · intro y hy; rw [mem_neighborFinsetIn] at hy
    exact mem_neighborFinsetIn.mpr ⟨Finset.mem_map_of_mem emb hy.1, hy.2⟩
  · intro _ _ _ _ h; exact Subtype.ext h
  · intro y hy; rw [mem_neighborFinsetIn, Finset.mem_map] at hy
    obtain ⟨w, hw, rfl⟩ := hy.1
    exact ⟨w, mem_neighborFinsetIn.mpr ⟨hw, hy.2⟩, rfl⟩

private lemma exists_isMaxCut_induce_finset {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    ∃ X Y : Finset V, Disjoint X Y ∧ X ∪ Y = S ∧
      G.cutEdgeCount X Y = (G.induce (S : Set V)).maxCutSize := by
  obtain ⟨X', Y', hXY'⟩ := (G.induce (S : Set V)).exists_isMaxCut
  let emb : ↥(S : Set V) ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  refine ⟨X'.map emb, Y'.map emb, (Finset.disjoint_map emb).mpr hXY'.1.1, ?_, ?_⟩
  · ext w
    simp only [emb, Finset.mem_union, Finset.mem_map, Function.Embedding.coeFn_mk,
      Subtype.exists, Finset.mem_coe, exists_and_right, exists_eq_right]
    constructor
    · rintro (⟨hw, _⟩ | ⟨hw, _⟩) <;> exact hw
    · intro hw
      rcases hXY'.1.mem_or_mem ⟨w, hw⟩ with h | h
      · exact Or.inl ⟨hw, h⟩
      · exact Or.inr ⟨hw, h⟩
  · rw [← ((G.induce (S : Set V)).isMaxCut_iff_cutEdgeCount_eq_maxCutSize.mp hXY').2]
    exact (cutEdgeCount_map_subtype G (S : Set V) X' Y').symm

private lemma maxCutSize_pos_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hadj : G.Adj u v) :
    1 ≤ G.maxCutSize := by
  have hmem : u ∈ G.neighborFinsetIn ({v} : Finset V)ᶜ v :=
    mem_neighborFinsetIn.mpr
      ⟨Finset.mem_compl.mpr (Finset.mem_singleton.not.mpr hadj.ne), hadj.symm⟩
  have hpos : 0 < G.cutEdgeCount {v} ({v} : Finset V)ᶜ := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left, Finset.sum_singleton, degreeIn_def]
    exact Finset.card_pos.mpr ⟨u, hmem⟩
  exact hpos.trans_le (G.cutEdgeCount_compl_le_maxCutSize {v})

end Helpers

/-! ### 1. Edwards's Quadratic Bound -/

section Edwards

private lemma filter_lt_union_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (S L : Finset V) (hS_nbr : ∀ v ∈ S, G.neighborFinset v ⊆ L) :
    (S.filter fun v ↦ G.degree v < L.card) ∪ (S.filter fun v ↦ G.degree v = L.card) = S ∧
      Disjoint (S.filter fun v ↦ G.degree v < L.card)
        (S.filter fun v ↦ G.degree v = L.card) := by
  refine ⟨?_, ?_⟩
  · ext v
    simp only [Finset.mem_union, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hv ↦ ?_⟩
    have hle : G.degree v ≤ L.card := by
      rw [← G.card_neighborFinset_eq_degree]; exact Finset.card_le_card (hS_nbr v hv)
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact Or.inr ⟨hv, heq⟩
    · exact Or.inl ⟨hv, hlt⟩
  · rw [Finset.disjoint_left]
    intro v h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega

private lemma exists_cut_extend_indep {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L S : Finset V}
    (hLS : Disjoint L S) (huniv : L ∪ S = Finset.univ) :
    2 * (G.induce (L : Set V)).maxCutSize + G.cutEdgeCount L S ≤ 2 * G.maxCutSize := by
  obtain ⟨X, Y, hXY_disj, hXY_union, hcut_L⟩ := exists_isMaxCut_induce_finset G L
  have hXL : X ⊆ L := hXY_union ▸ Finset.subset_union_left
  have hYL : Y ⊆ L := hXY_union ▸ Finset.subset_union_right
  have hLS_split : G.cutEdgeCount L S = G.cutEdgeCount X S + G.cutEdgeCount Y S := by
    rw [← hXY_union, G.cutEdgeCount_union_left hXY_disj S]
  rw [← hcut_L, hLS_split]
  by_cases hle : G.cutEdgeCount Y S ≤ G.cutEdgeCount X S
  · have hbip : IsBipartition X (Y ∪ S) := by
      refine ⟨Finset.disjoint_union_right.mpr ⟨hXY_disj, hLS.mono_left hXL⟩, ?_⟩
      rw [← Finset.union_assoc, hXY_union, huniv]
    have hcut_eq : G.cutEdgeCount X (Y ∪ S) = G.cutEdgeCount X Y + G.cutEdgeCount X S :=
      G.cutEdgeCount_union_right X (hLS.mono_left hYL)
    have hmax := G.cutEdgeCount_le_maxCutSize hbip
    omega
  · push Not at hle
    have hbip : IsBipartition (X ∪ S) Y := by
      refine ⟨Finset.disjoint_union_left.mpr ⟨hXY_disj, hLS.symm.mono_right hYL⟩, ?_⟩
      calc (X ∪ S) ∪ Y = (X ∪ Y) ∪ S := by ext w; simp only [Finset.mem_union]; tauto
        _ = Finset.univ := by rw [hXY_union, huniv]
    have hcut_eq : G.cutEdgeCount (X ∪ S) Y = G.cutEdgeCount X Y + G.cutEdgeCount Y S := by
      rw [G.cutEdgeCount_union_left (hLS.mono_left hXL) Y, G.cutEdgeCount_comm S Y]
    have hmax := G.cutEdgeCount_le_maxCutSize hbip
    omega

private lemma edwards_sdiff_empty_large {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L S : Finset V}
    (hLS : Disjoint L S) (huniv : L ∪ S = Finset.univ)
    (hL : 3 ≤ L.card) (k : ℕ) (hk : 1 ≤ k)
    (hm_eq : G.edgeFinset.card = (G.induce (L : Set V)).edgeFinset.card + ∑ v ∈ S, G.degree v)
    (hmL_le : (G.induce (L : Set V)).edgeFinset.card ≤ k * L.card)
    (hdegL : (2 * k + 2) * L.card ≤
      2 * (G.induce (L : Set V)).edgeFinset.card + ∑ v ∈ S, G.degree v)
    (hS_nbr : ∀ v ∈ S, G.neighborFinset v ⊆ L)
    (hS_even : ∀ v ∈ S, Even (G.degree v))
    (hS_ge : ∀ v ∈ S, 2 ≤ G.degree v)
    (hS_le2k : ∀ v ∈ S, G.degree v ≤ 2 * k)
    (hS_lt : ∀ v ∈ S, G.degree v < L.card) :
    G.edgeFinset.card + k + 1 ≤ 2 * G.maxCutSize := by
  obtain ⟨A, B, hdisj, hunion, hineq⟩ :=
    exists_cut_indep_join_of_degree_lt G hLS hL hS_nbr hS_even hS_ge hS_lt
  dsimp at hineq
  set d := if Even L.card then L.card - 1 else L.card
  set m_L := (G.induce (L : Set V)).edgeFinset.card
  set d_S := ∑ v ∈ S, G.degree v
  have hd_pos : 0 < d := by dsimp [d]; split_ifs <;> omega
  have hd_le : d ≤ L.card := by dsimp [d]; split_ifs <;> omega
  have hmax : G.cutEdgeCount A B ≤ G.maxCutSize :=
    G.cutEdgeCount_le_maxCutSize ⟨hdisj, hunion.trans huniv⟩
  have hcut_mul : d * (2 * G.cutEdgeCount A B) ≤ d * (2 * G.maxCutSize) :=
    Nat.mul_le_mul_left d (Nat.mul_le_mul_left 2 hmax)
  change (d + 1) * m_L + d * d_S + (d - 1) * S.card ≤ d * (2 * G.cutEdgeCount A B) at hineq
  change (2 * k + 2) * L.card ≤ 2 * m_L + d_S at hdegL
  have hmain : d * G.edgeFinset.card + (m_L + (d - 1) * S.card) ≤ d * (2 * G.maxCutSize) := by
    have hrew : d * G.edgeFinset.card + (m_L + (d - 1) * S.card) =
        (d + 1) * m_L + d * d_S + (d - 1) * S.card := by rw [hm_eq]; ring
    omega
  have hsurplus : 2 * (d * (k + 1)) ≤ 2 * (m_L + (d - 1) * S.card) := by
    by_cases hkd : 2 * k + 1 ≤ d
    · have hdS_le : d_S ≤ 2 * k * S.card := by
        calc d_S = ∑ v ∈ S, G.degree v := rfl
          _ ≤ ∑ _v ∈ S, 2 * k := Finset.sum_le_sum fun v hv ↦ hS_le2k v hv
          _ = 2 * k * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hLS_card : L.card ≤ k * S.card := by nlinarith
      have hS_ge3 : 3 ≤ S.card := by nlinarith
      obtain ⟨r, hr⟩ : ∃ r, d = k + 1 + r := ⟨d - k - 1, by omega⟩
      have h1 : (2 * k + 2) * d ≤ (2 * k + 2) * L.card := Nat.mul_le_mul_left _ hd_le
      have h2 : 6 * r ≤ 2 * r * S.card := by nlinarith
      rw [hr, show k + 1 + r - 1 = k + r by omega]
      nlinarith
    · push Not at hkd
      have hdeg_le_d : ∀ v ∈ S, G.degree v ≤ d - 1 := by
        intro v hv
        have hlt := hS_lt v hv
        obtain ⟨r, hr⟩ := hS_even v hv
        change G.degree v ≤ (if Even L.card then L.card - 1 else L.card) - 1
        split_ifs with heven
        · obtain ⟨q, hq⟩ := heven; omega
        · omega
      have hdS_le : d_S ≤ (d - 1) * S.card := by
        calc d_S = ∑ v ∈ S, G.degree v := rfl
          _ ≤ ∑ _v ∈ S, (d - 1) := Finset.sum_le_sum fun v hv ↦ hdeg_le_d v hv
          _ = (d - 1) * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      calc 2 * (d * (k + 1))
          = (2 * k + 2) * d := by ring
        _ ≤ (2 * k + 2) * L.card := Nat.mul_le_mul_left _ hd_le
        _ ≤ 2 * m_L + d_S := hdegL
        _ ≤ 2 * m_L + (d - 1) * S.card := by omega
        _ ≤ 2 * (m_L + (d - 1) * S.card) := by omega
  have hsurplus' : d * (k + 1) ≤ m_L + (d - 1) * S.card :=
    Nat.le_of_mul_le_mul_left hsurplus (by omega)
  have hmul : d * (G.edgeFinset.card + k + 1) ≤ d * (2 * G.maxCutSize) := by
    calc d * (G.edgeFinset.card + k + 1)
        = d * G.edgeFinset.card + d * (k + 1) := by ring
      _ ≤ d * G.edgeFinset.card + (m_L + (d - 1) * S.card) := Nat.add_le_add_left hsurplus' _
      _ ≤ d * (2 * G.maxCutSize) := hmain
  exact Nat.le_of_mul_le_mul_left hmul hd_pos

private lemma choose_q_add_one_eq (q : ℕ) (hq : 3 ≤ q) :
    q * (2 * q - 1) * (2 * Nat.choose (2 * q - 2) q) =
      (q ^ 2 - 1) * Nat.choose (2 * q) (q + 1) := by
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 3 := ⟨q - 3, by omega⟩
  rw [show 2 * (t + 3) - 1 = 2 * t + 5 by omega,
    show 2 * (t + 3) - 2 = 2 * t + 4 by omega,
    show 2 * (t + 3) = 2 * t + 6 by omega,
    show (t + 3) + 1 = t + 4 by omega]
  have hsym1 : Nat.choose (2 * t + 4) (t + 3) = Nat.choose (2 * t + 4) (t + 1) := by
    rw [show 2 * t + 4 = (t + 3) + (t + 1) by omega]; exact Nat.choose_symm_add
  have hsym2 : Nat.choose (2 * t + 5) (t + 2) = Nat.choose (2 * t + 5) (t + 3) := by
    rw [show 2 * t + 5 = (t + 2) + (t + 3) by omega]; exact Nat.choose_symm_add
  have habs1 : (2 * t + 6) * Nat.choose (2 * t + 5) (t + 3) =
      Nat.choose (2 * t + 6) (t + 4) * (t + 4) :=
    Nat.add_one_mul_choose_eq (2 * t + 5) (t + 3)
  have habs2 : (2 * t + 5) * Nat.choose (2 * t + 4) (t + 1) =
      Nat.choose (2 * t + 5) (t + 2) * (t + 2) :=
    Nat.add_one_mul_choose_eq (2 * t + 4) (t + 1)
  rw [← hsym1, hsym2] at habs2
  have h1le : 1 ≤ (t + 3) ^ 2 := by nlinarith
  have hsq : (t + 3) ^ 2 - 1 = (t + 2) * (t + 4) := by zify [h1le]; ring
  rw [hsq]
  calc (t + 3) * (2 * t + 5) * (2 * Nat.choose (2 * t + 4) (t + 3))
      = 2 * (t + 3) * ((2 * t + 5) * Nat.choose (2 * t + 4) (t + 3)) := by ring
    _ = 2 * (t + 3) * (Nat.choose (2 * t + 5) (t + 3) * (t + 2)) := by rw [habs2]
    _ = (t + 2) * ((2 * t + 6) * Nat.choose (2 * t + 5) (t + 3)) := by ring
    _ = (t + 2) * (Nat.choose (2 * t + 6) (t + 4) * (t + 4)) := by rw [habs1]
    _ = (t + 2) * (t + 4) * Nat.choose (2 * t + 6) (t + 4) := by ring

private lemma card_filter_powersetCard_mem_notMem' {V : Type*} [DecidableEq V]
    (L : Finset V) {u v : V} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v) (r : ℕ) (hr : 1 ≤ r) :
    ((L.powersetCard r).filter fun X ↦ u ∈ X ∧ v ∉ X).card =
      Nat.choose (L.card - 2) (r - 1) := by
  have hfilt : (L.powersetCard r).filter (fun X ↦ u ∈ X ∧ v ∉ X) =
      ((L.erase v).powersetCard r).filter ({u} ⊆ ·) := by
    ext X
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.singleton_subset_iff,
      Finset.subset_erase]
    tauto
  rw [hfilt, Finset.card_filter_powersetCard_subset {u} (L.erase v) r
    (Finset.singleton_subset_iff.mpr (Finset.mem_erase.mpr ⟨huv, hu⟩))
    (by simpa using hr), Finset.card_erase_of_mem hv, Finset.card_singleton, Nat.sub_sub]

private lemma sum_powersetCard_cutEdgeCount' {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (L : Finset V) (r : ℕ) (hr : 1 ≤ r) :
    ∑ X ∈ L.powersetCard r, G.cutEdgeCount X (L \ X) =
      2 * Nat.choose (L.card - 2) (r - 1) * (G.induce (L : Set V)).edgeFinset.card := by
  let E_ord : Finset (V × V) := (L ×ˢ L).filter fun p ↦ G.Adj p.1 p.2
  have hE_card : E_ord.card = 2 * (G.induce (L : Set V)).edgeFinset.card := by
    change G.cutEdgeCount L L = 2 * (G.induce (L : Set V)).edgeFinset.card
    rw [G.cutEdgeCount_eq_sum_degreeIn_left L L, G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce L]
  have hcut_eq : ∀ X ∈ L.powersetCard r,
      G.cutEdgeCount X (L \ X) = (E_ord.filter fun p ↦ p.1 ∈ X ∧ p.2 ∉ X).card := by
    intro X hX
    have hXL : X ⊆ L := (Finset.mem_powersetCard.mp hX).1
    rw [cutEdgeCount_def]
    congr 1
    ext ⟨u, v⟩
    simp only [E_ord, interedges_def, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff]
    exact ⟨fun ⟨⟨hu, hv, hvX⟩, hadj⟩ ↦ ⟨⟨⟨hXL hu, hv⟩, hadj⟩, hu, hvX⟩,
      fun ⟨⟨⟨_, hv⟩, hadj⟩, hu, hvX⟩ ↦ ⟨⟨hu, hv, hvX⟩, hadj⟩⟩
  calc ∑ X ∈ L.powersetCard r, G.cutEdgeCount X (L \ X)
      = ∑ X ∈ L.powersetCard r, ∑ p ∈ E_ord, if p.1 ∈ X ∧ p.2 ∉ X then 1 else 0 := by
        refine Finset.sum_congr rfl fun X hX ↦ ?_
        rw [hcut_eq X hX, Finset.card_filter]
    _ = ∑ p ∈ E_ord, ((L.powersetCard r).filter fun X ↦ p.1 ∈ X ∧ p.2 ∉ X).card := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun p _ ↦ (Finset.card_filter _ _).symm
    _ = ∑ _p ∈ E_ord, Nat.choose (L.card - 2) (r - 1) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        rw [Finset.mem_filter, Finset.mem_product] at hp
        exact card_filter_powersetCard_mem_notMem' L hp.1.1 hp.1.2 (G.ne_of_adj hp.2) r hr
    _ = E_ord.card * Nat.choose (L.card - 2) (r - 1) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ = 2 * Nat.choose (L.card - 2) (r - 1) * (G.induce (L : Set V)).edgeFinset.card := by
        rw [hE_card]; ring

private lemma exists_cut_indep_join_even_large {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L S : Finset V}
    (hLS : Disjoint L S) (huniv : L ∪ S = Finset.univ)
    (q : ℕ) (hq : 3 ≤ q) (hL : L.card = 2 * q)
    (hS_nbr : ∀ v ∈ S, G.neighborFinset v ⊆ L) :
    let S'' := S.filter fun v ↦ G.degree v = L.card
    2 * (q ^ 2 - 1) * (G.induce (L : Set V)).edgeFinset.card +
      q * (2 * q - 1) * (∑ v ∈ S, G.degree v) +
      2 * q * (2 * q - 1) * S''.card ≤
      q * (2 * q - 1) * (2 * G.maxCutSize) := by
  intro S''
  set S' := S.filter fun v ↦ G.degree v < L.card
  set r := q + 1
  set N₁ := Nat.choose L.card r
  set C₁ := 2 * Nat.choose (L.card - 2) (r - 1)
  have hN₁_pos : 0 < N₁ := Nat.choose_pos (by omega)
  have hS_part := filter_lt_union_eq G S L hS_nbr
  have hpoint : ∀ X ∈ L.powersetCard r,
      2 * G.cutEdgeCount X (L \ X) + (∑ v ∈ S', G.degree v) + 2 * (q + 1) * S''.card ≤
        2 * G.maxCutSize := by
    intro X hX
    obtain ⟨hXL, hX_card⟩ := Finset.mem_powersetCard.mp hX
    let X_S' : Finset V := S'.filter fun v ↦ G.degreeIn X v < G.degreeIn (L \ X) v
    let Y_S' : Finset V := S' \ X_S'
    have hXS'_sub : X_S' ⊆ S' := Finset.filter_subset _ _
    have hYS'_sub : Y_S' ⊆ S' := Finset.sdiff_subset
    have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
    have hS''_sub : S'' ⊆ S := Finset.filter_subset _ _
    have hdisj_XS'YS' : Disjoint X_S' Y_S' := disjoint_sdiff_self_right
    have hdisj_XS'S'' : Disjoint X_S' S'' := hS_part.2.mono hXS'_sub subset_rfl
    have hdisj_YS'S'' : Disjoint Y_S' S'' := hS_part.2.mono hYS'_sub subset_rfl
    have hdisj_X_LX : Disjoint X (L \ X) := disjoint_sdiff_self_right
    have hdisj_L_YS'' : Disjoint L (Y_S' ∪ S'') :=
      hLS.mono_right (Finset.union_subset (hYS'_sub.trans hS'_sub) hS''_sub)
    have hbip : IsBipartition (X ∪ X_S') ((L \ X) ∪ (Y_S' ∪ S'')) := by
      refine ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_right.mpr ⟨hdisj_X_LX, hdisj_L_YS''.mono_left hXL⟩,
         Finset.disjoint_union_right.mpr
           ⟨hLS.symm.mono (hXS'_sub.trans hS'_sub) Finset.sdiff_subset,
            Finset.disjoint_union_right.mpr ⟨hdisj_XS'YS', hdisj_XS'S''⟩⟩⟩, ?_⟩
      calc (X ∪ X_S') ∪ ((L \ X) ∪ (Y_S' ∪ S''))
          = (X ∪ (L \ X)) ∪ ((X_S' ∪ Y_S') ∪ S'') := by
            ext w; simp only [Finset.mem_union]; tauto
        _ = Finset.univ := by
            rw [Finset.union_sdiff_of_subset hXL, Finset.union_sdiff_of_subset hXS'_sub,
              hS_part.1, huniv]
    have hcut_expand :
        G.cutEdgeCount X (L \ X) + (G.cutEdgeCount X Y_S' + G.cutEdgeCount X_S' (L \ X)) +
          G.cutEdgeCount X S'' ≤ G.cutEdgeCount (X ∪ X_S') ((L \ X) ∪ (Y_S' ∪ S'')) := by
      rw [G.cutEdgeCount_union_left (hLS.mono hXL (hXS'_sub.trans hS'_sub)),
        G.cutEdgeCount_union_right X (hdisj_L_YS''.mono_left Finset.sdiff_subset),
        G.cutEdgeCount_union_right X hdisj_YS'S'',
        G.cutEdgeCount_union_right X_S' (hdisj_L_YS''.mono_left Finset.sdiff_subset)]
      omega
    have hdeg_split : ∀ v ∈ S', G.degreeIn X v + G.degreeIn (L \ X) v = G.degree v := by
      intro v hv
      rw [← G.degreeIn_union hdisj_X_LX, Finset.union_sdiff_of_subset hXL,
        degreeIn_def, G.neighborFinsetIn_eq_inter,
        Finset.inter_eq_left.mpr (hS_nbr v (hS'_sub hv)), G.card_neighborFinset_eq_degree]
    have hS'_sum : ∑ v ∈ S', G.degree v ≤
        2 * (G.cutEdgeCount X Y_S' + G.cutEdgeCount X_S' (L \ X)) := by
      rw [← Finset.sum_sdiff hXS'_sub, G.cutEdgeCount_eq_sum_degreeIn_right X Y_S',
        G.cutEdgeCount_eq_sum_degreeIn_left X_S' (L \ X), mul_add, Finset.mul_sum,
        Finset.mul_sum]
      refine add_le_add (Finset.sum_le_sum fun v hv ↦ ?_) (Finset.sum_le_sum fun v hv ↦ ?_)
      · have hdeg_eq := hdeg_split v (hYS'_sub hv)
        simp only [X_S', Finset.mem_sdiff, Finset.mem_filter, not_and, not_lt] at hv
        have hle := hv.2 hv.1
        omega
      · have hdeg_eq := hdeg_split v (hXS'_sub hv)
        simp only [X_S', Finset.mem_filter] at hv
        have hlt := hv.2
        omega
    have hS''_sum : G.cutEdgeCount X S'' = (q + 1) * S''.card := by
      rw [G.cutEdgeCount_eq_sum_degreeIn_right X S'']
      have hterm : ∀ v ∈ S'', G.degreeIn X v = q + 1 := by
        intro v hv
        simp only [S'', Finset.mem_filter] at hv
        have hnbr_eq : G.neighborFinset v = L :=
          Finset.eq_of_subset_of_card_le (hS_nbr v hv.1)
            (by rw [G.card_neighborFinset_eq_degree, hv.2])
        rw [degreeIn_def, G.neighborFinsetIn_eq_inter, hnbr_eq, Finset.inter_eq_right.mpr hXL,
          hX_card]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hmax := G.cutEdgeCount_le_maxCutSize hbip
    linarith
  have hsum_cut := sum_powersetCard_cutEdgeCount' G L r (by omega)
  have hsum_all :
      2 * C₁ * (G.induce (L : Set V)).edgeFinset.card +
        N₁ * (∑ v ∈ S', G.degree v) + N₁ * (2 * q + 2) * S''.card ≤
        N₁ * (2 * G.maxCutSize) := by
    have hle_sum :
        ∑ X ∈ L.powersetCard r,
          (2 * G.cutEdgeCount X (L \ X) + (∑ v ∈ S', G.degree v) + 2 * (q + 1) * S''.card) ≤
          ∑ _X ∈ L.powersetCard r, 2 * G.maxCutSize :=
      Finset.sum_le_sum hpoint
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cut,
      Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard] at hle_sum
    dsimp [N₁, C₁]
    nlinarith
  have hdS_split : ∑ v ∈ S, G.degree v = (∑ v ∈ S', G.degree v) + 2 * q * S''.card := by
    rw [← hS_part.1, Finset.sum_union hS_part.2]
    congr 1
    have hterm : ∀ v ∈ S'', G.degree v = 2 * q := fun v hv ↦ by
      rw [(Finset.mem_filter.mp hv).2, hL]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
  have hbinom : q * (2 * q - 1) * C₁ = (q ^ 2 - 1) * N₁ := by
    dsimp [N₁, C₁, r]
    rw [hL]
    exact choose_q_add_one_eq q hq
  have hmul :
      N₁ * (2 * (q ^ 2 - 1) * (G.induce (L : Set V)).edgeFinset.card +
        q * (2 * q - 1) * (∑ v ∈ S, G.degree v) +
        2 * q * (2 * q - 1) * S''.card) ≤
        N₁ * (q * (2 * q - 1) * (2 * G.maxCutSize)) := by
    calc N₁ * (2 * (q ^ 2 - 1) * (G.induce (L : Set V)).edgeFinset.card +
          q * (2 * q - 1) * (∑ v ∈ S, G.degree v) +
          2 * q * (2 * q - 1) * S''.card)
        = 2 * ((q ^ 2 - 1) * N₁) * (G.induce (L : Set V)).edgeFinset.card +
            q * (2 * q - 1) * (N₁ * ((∑ v ∈ S', G.degree v) + 2 * q * S''.card)) +
            2 * q * (2 * q - 1) * (N₁ * S''.card) := by rw [hdS_split]; ring
      _ = q * (2 * q - 1) * (2 * C₁ * (G.induce (L : Set V)).edgeFinset.card +
            N₁ * (∑ v ∈ S', G.degree v) + N₁ * (2 * q + 2) * S''.card) := by
          rw [← hbinom]; ring
      _ ≤ q * (2 * q - 1) * (N₁ * (2 * G.maxCutSize)) :=
          Nat.mul_le_mul_left _ hsum_all
      _ = N₁ * (q * (2 * q - 1) * (2 * G.maxCutSize)) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hN₁_pos

private lemma edwards_even_large_arith (t k m m_L d_S s1 s2 b : ℕ)
    (hk_lt : 5 * k < 4 * (2 * (t + 3)))
    (hs2_pos : 1 ≤ s2)
    (hm_eq : m = m_L + d_S)
    (hm2b : m ≤ 2 * b)
    (h1 : (2 * t + 6) * m_L + (2 * t + 5) * d_S + (2 * t + 4) * s1 ≤
      (2 * t + 5) * (2 * b))
    (h2 : 2 * ((t + 2) * (t + 4)) * m_L + (t + 3) * (2 * t + 5) * d_S +
      2 * (t + 3) * (2 * t + 5) * s2 ≤ (t + 3) * (2 * t + 5) * (2 * b))
    (hdS_le : d_S ≤ (2 * t + 4) * s1 + 2 * (t + 3) * s2)
    (hdegL : (2 * k + 2) * (2 * (t + 3)) ≤ 2 * m_L + d_S) :
    m + k + 1 ≤ 2 * b := by
  set Δ := 2 * b - m
  have h2b_eq : 2 * b = m_L + d_S + Δ := by omega
  have h1_Δ : m_L + (2 * t + 4) * s1 ≤ (2 * t + 5) * Δ := by
    rw [h2b_eq] at h1; nlinarith
  have h2_Δ : (t + 1) * m_L + 2 * (t + 3) * (2 * t + 5) * s2 ≤
      (t + 3) * (2 * t + 5) * Δ := by
    rw [h2b_eq] at h2; nlinarith
  have hcomb : (t + 2) * m_L + (t + 3) * (t + 2) * s1 + (t + 3) * (2 * t + 5) * s2 ≤
      (t + 3) * (2 * t + 5) * Δ := by
    have h1m : (t + 3) * (m_L + (2 * t + 4) * s1) ≤ (t + 3) * ((2 * t + 5) * Δ) :=
      Nat.mul_le_mul_left _ h1_Δ
    nlinarith
  have hdeg' : 2 * (k + 1) * (t + 3) ≤ m_L + (t + 2) * s1 + (t + 3) * s2 := by nlinarith
  have hdeg_mul : 2 * (t + 2) * (t + 3) * (k + 1) ≤
      (t + 2) * m_L + (t + 2) ^ 2 * s1 + (t + 2) * (t + 3) * s2 := by
    have hmul := Nat.mul_le_mul_left (t + 2) hdeg'
    nlinarith
  have hS'_sq : (t + 2) ^ 2 * s1 ≤ (t + 3) * (t + 2) * s1 :=
    Nat.mul_le_mul_right _ (by nlinarith)
  have hk_bound : k ≤ 3 * t + 4 := by omega
  have hgap : (t + 3) * (2 * t + 5) * k + 3 * (t + 3) ≤
      2 * (t + 2) * (t + 3) * (k + 1) + (t + 3) ^ 2 * s2 := by
    nlinarith
  have hstrict : (t + 3) * (2 * t + 5) * k < (t + 3) * (2 * t + 5) * Δ := by nlinarith
  have hk_lt_Δ : k < Δ := Nat.lt_of_mul_lt_mul_left hstrict
  omega

private lemma edwards_even_large_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L S : Finset V}
    (hLS : Disjoint L S) (huniv : L ∪ S = Finset.univ)
    (q : ℕ) (hq : 3 ≤ q) (hL : L.card = 2 * q)
    (k : ℕ) (hk_lt : 5 * k < 4 * L.card)
    (hm_eq : G.edgeFinset.card = (G.induce (L : Set V)).edgeFinset.card + ∑ v ∈ S, G.degree v)
    (hdegL : (2 * k + 2) * L.card ≤
      2 * (G.induce (L : Set V)).edgeFinset.card + ∑ v ∈ S, G.degree v)
    (hS_nbr : ∀ v ∈ S, G.neighborFinset v ⊆ L)
    (hS_even : ∀ v ∈ S, Even (G.degree v))
    (hS_ge : ∀ v ∈ S, 2 ≤ G.degree v)
    (hS''_ne : (S.filter fun v ↦ G.degree v = L.card).Nonempty) :
    G.edgeFinset.card + k + 1 ≤ 2 * G.maxCutSize := by
  obtain ⟨t, rfl⟩ : ∃ t, q = t + 3 := ⟨q - 3, by omega⟩
  set S' := S.filter fun v ↦ G.degree v < L.card
  set S'' := S.filter fun v ↦ G.degree v = L.card
  set m_L := (G.induce (L : Set V)).edgeFinset.card
  set d_S := ∑ v ∈ S, G.degree v
  have hS''_pos : 1 ≤ S''.card := Finset.Nonempty.card_pos hS''_ne
  have hS_part := filter_lt_union_eq G S L hS_nbr
  obtain ⟨A, B, hdisj, hunion, hineq1⟩ :=
    exists_cut_indep_join G hLS (by omega : 3 ≤ L.card) hS_nbr hS_even hS_ge
  dsimp at hineq1
  have hmax1 : G.cutEdgeCount A B ≤ G.maxCutSize :=
    G.cutEdgeCount_le_maxCutSize ⟨hdisj, hunion.trans huniv⟩
  have hd_eq : (if Even L.card then L.card - 1 else L.card) = 2 * t + 5 := by
    split_ifs with heven
    · omega
    · exact (heven ⟨t + 3, by omega⟩).elim
  have hsum_if :
      ∑ v ∈ S, ((if Even L.card then L.card - 1 else L.card) * G.degree v +
        if G.degree v < L.card then (if Even L.card then L.card - 1 else L.card) - 1 else 0) =
        (2 * t + 5) * d_S + (2 * t + 4) * S'.card := by
    rw [hd_eq]
    simp_rw [show 2 * t + 5 - 1 = 2 * t + 4 by omega]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul, mul_comm S'.card]
  change ((if Even L.card then L.card - 1 else L.card) + 1) * m_L +
    ∑ v ∈ S, ((if Even L.card then L.card - 1 else L.card) * G.degree v +
      if G.degree v < L.card then (if Even L.card then L.card - 1 else L.card) - 1 else 0) ≤
    (if Even L.card then L.card - 1 else L.card) * (2 * G.cutEdgeCount A B) at hineq1
  rw [hsum_if, hd_eq] at hineq1
  have h1 : (2 * t + 6) * m_L + (2 * t + 5) * d_S + (2 * t + 4) * S'.card ≤
      (2 * t + 5) * (2 * G.maxCutSize) := by
    have hcut_mul : (2 * t + 5) * (2 * G.cutEdgeCount A B) ≤ (2 * t + 5) * (2 * G.maxCutSize) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hmax1)
    nlinarith
  have h2 := exists_cut_indep_join_even_large G hLS huniv (t + 3) (by omega) hL hS_nbr
  change 2 * ((t + 3) ^ 2 - 1) * m_L + (t + 3) * (2 * (t + 3) - 1) * d_S +
    2 * (t + 3) * (2 * (t + 3) - 1) * S''.card ≤
    (t + 3) * (2 * (t + 3) - 1) * (2 * G.maxCutSize) at h2
  have h1le : 1 ≤ (t + 3) ^ 2 := by nlinarith
  have hsq : (t + 3) ^ 2 - 1 = (t + 2) * (t + 4) := by zify [h1le]; ring
  rw [hsq, show 2 * (t + 3) - 1 = 2 * t + 5 by omega] at h2
  have hdS_le : d_S ≤ (2 * t + 4) * S'.card + 2 * (t + 3) * S''.card := by
    have hS' : ∑ v ∈ S', G.degree v ≤ (2 * t + 4) * S'.card := by
      calc ∑ v ∈ S', G.degree v
          ≤ ∑ _v ∈ S', (2 * t + 4) := by
            refine Finset.sum_le_sum fun v hv ↦ ?_
            have hlt := (Finset.mem_filter.mp hv).2
            obtain ⟨r, hr⟩ := hS_even v (Finset.mem_filter.mp hv).1
            omega
        _ = (2 * t + 4) * S'.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
    have hS'' : ∑ v ∈ S'', G.degree v = 2 * (t + 3) * S''.card := by
      have hterm : ∀ v ∈ S'', G.degree v = 2 * (t + 3) := fun v hv ↦ by
        rw [(Finset.mem_filter.mp hv).2, hL]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_eq : d_S = ∑ v ∈ S', G.degree v + ∑ v ∈ S'', G.degree v := by
      dsimp [d_S]
      rw [← hS_part.1, Finset.sum_union hS_part.2]
    omega
  exact edwards_even_large_arith t k G.edgeFinset.card m_L d_S S'.card S''.card G.maxCutSize
    (hL ▸ hk_lt) hS''_pos hm_eq G.card_edgeFinset_le_two_mul_maxCutSize h1 h2 hdS_le (hL ▸ hdegL)

private lemma edwards_even_four_step {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {L S : Finset V}
    (hLS : Disjoint L S) (huniv : L ∪ S = Finset.univ)
    (hL : L.card = 4) (k : ℕ) (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hm_eq : G.edgeFinset.card = (G.induce (L : Set V)).edgeFinset.card + ∑ v ∈ S, G.degree v)
    (hmL_two : 2 * (G.induce (L : Set V)).edgeFinset.card ≤ 12)
    (hdegL : (2 * k + 2) * L.card ≤
      2 * (G.induce (L : Set V)).edgeFinset.card + ∑ v ∈ S, G.degree v)
    (hS_nbr : ∀ v ∈ S, G.neighborFinset v ⊆ L)
    (hS_even : ∀ v ∈ S, Even (G.degree v))
    (hS_ge : ∀ v ∈ S, 2 ≤ G.degree v)
    (hS_le2k : ∀ v ∈ S, G.degree v ≤ 2 * k) :
    G.edgeFinset.card + k + 1 ≤ 2 * G.maxCutSize := by
  set S' := S.filter fun v ↦ G.degree v < L.card
  set S'' := S.filter fun v ↦ G.degree v = L.card
  set m_L := (G.induce (L : Set V)).edgeFinset.card
  set d_S := ∑ v ∈ S, G.degree v
  have hS_part := filter_lt_union_eq G S L hS_nbr
  obtain ⟨A, B, hdisj, hunion, hineq⟩ :=
    exists_cut_indep_join G hLS (by omega : 3 ≤ L.card) hS_nbr hS_even hS_ge
  dsimp at hineq
  have hmax1 : G.cutEdgeCount A B ≤ G.maxCutSize :=
    G.cutEdgeCount_le_maxCutSize ⟨hdisj, hunion.trans huniv⟩
  have hd_eq : (if Even L.card then L.card - 1 else L.card) = 3 := by
    split_ifs with heven
    · omega
    · exact (heven ⟨2, by omega⟩).elim
  have hsum_if :
      ∑ v ∈ S, ((if Even L.card then L.card - 1 else L.card) * G.degree v +
        if G.degree v < L.card then (if Even L.card then L.card - 1 else L.card) - 1 else 0) =
        3 * d_S + 2 * S'.card := by
    rw [hd_eq]
    simp_rw [show 3 - 1 = 2 by omega]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul, mul_comm S'.card]
  change ((if Even L.card then L.card - 1 else L.card) + 1) * m_L +
    ∑ v ∈ S, ((if Even L.card then L.card - 1 else L.card) * G.degree v +
      if G.degree v < L.card then (if Even L.card then L.card - 1 else L.card) - 1 else 0) ≤
    (if Even L.card then L.card - 1 else L.card) * (2 * G.cutEdgeCount A B) at hineq
  rw [hsum_if, hd_eq] at hineq
  have h3cut : 4 * m_L + 3 * d_S + 2 * S'.card ≤ 3 * (2 * G.maxCutSize) := by omega
  have hLS_cut : d_S ≤ G.maxCutSize := by
    have hcut_eq : G.cutEdgeCount L S = d_S := by
      rw [G.cutEdgeCount_eq_sum_degreeIn_right L S]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [degreeIn_def, G.neighborFinsetIn_eq_inter, Finset.inter_eq_left.mpr (hS_nbr v hv),
        G.card_neighborFinset_eq_degree]
    exact hcut_eq ▸ G.cutEdgeCount_le_maxCutSize ⟨hLS, huniv⟩
  have hdS_ge : 2 * S'.card + 4 * S''.card ≤ d_S := by
    have h1 : 2 * S'.card ≤ ∑ v ∈ S', G.degree v := by
      calc 2 * S'.card = ∑ _v ∈ S', 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ v ∈ S', G.degree v :=
          Finset.sum_le_sum fun v hv ↦ hS_ge v (Finset.mem_filter.mp hv).1
    have h2 : 4 * S''.card = ∑ v ∈ S'', G.degree v := by
      have hterm : ∀ v ∈ S'', G.degree v = 4 := fun v hv ↦ (Finset.mem_filter.mp hv).2.trans hL
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_comm]
    have hsum_eq : d_S = ∑ v ∈ S', G.degree v + ∑ v ∈ S'', G.degree v := by
      dsimp [d_S]
      rw [← hS_part.1, Finset.sum_union hS_part.2]
    omega
  have hS_card : S.card = S'.card + S''.card := by
    conv_lhs => rw [← hS_part.1]
    exact Finset.card_union_of_disjoint hS_part.2
  have hdS_le : d_S ≤ 2 * k * S.card := by
    calc d_S = ∑ v ∈ S, G.degree v := rfl
      _ ≤ ∑ _v ∈ S, 2 * k := Finset.sum_le_sum fun v hv ↦ hS_le2k v hv
      _ = 2 * k * S.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  change (2 * k + 2) * L.card ≤ 2 * m_L + d_S at hdegL
  rw [hL] at hdegL
  have hk_lt_S : k < S.card := by nlinarith
  omega

private def EdwardsProp (k n : ℕ) : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → 2 * k ^ 2 + k < G.edgeFinset.card →
    G.edgeFinset.card + k + 1 ≤ 2 * G.maxCutSize

private lemma edwardsProp_holds (k : ℕ) : ∀ n : ℕ, EdwardsProp k n := by
  induction k using Nat.strong_induction_on with
  | ind k ih_k =>
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih_n =>
      intro V _ _ G _ hn hm
      rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
          add_zero] at hm
        obtain ⟨e, he⟩ := Finset.card_pos.mp hm
        induction e using Sym2.ind with | _ u v =>
        rw [mem_edgeFinset] at he
        have hn2 : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨u, v, he.ne⟩
        have havg := G.card_edgeFinset_le_mul_sub_maxCutSize hn2
        have hm2b : G.edgeFinset.card ≤ 2 * G.maxCutSize := G.card_edgeFinset_le_two_mul_maxCutSize
        by_cases h0 : 2 * G.maxCutSize - G.edgeFinset.card = 0
        · rw [h0, mul_zero] at havg; omega
        · omega
      · by_cases hiso : ∃ v : V, G.degree v = 0
        · obtain ⟨v, hv⟩ := hiso
          set G' := G.induce ({v}ᶜ : Set V)
          have hdel := G.maxCutSize_deleteVert v
          have hcard_lt : Fintype.card ↥({v}ᶜ : Set V) < n := by
            rw [card_compl_singleton_eq, hn]
            have hv_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
            omega
          have hm' : 2 * k ^ 2 + k < G'.edgeFinset.card := by dsimp [G']; omega
          have hIH := ih_n _ hcard_lt G' rfl hm'
          dsimp [G'] at hIH
          omega
        · push Not at hiso
          by_cases hodd : ∃ v : V, ¬ Even (G.degree v) ∧ G.degree v ≤ 2 * k + 1
          · obtain ⟨v, hv_odd, hv_le⟩ := hodd
            set G' := G.induce ({v}ᶜ : Set V)
            have hdel := G.maxCutSize_deleteVert v
            have hdiv : 2 * ((G.degree v + 1) / 2) = G.degree v + 1 := by
              rw [Nat.not_even_iff_odd] at hv_odd
              obtain ⟨r, hr⟩ := hv_odd
              omega
            obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
            have hm' : 2 * k₀ ^ 2 + k₀ < G'.edgeFinset.card := by dsimp [G']; nlinarith
            have hIH := ih_k k₀ (by omega) (Fintype.card ↥({v}ᶜ : Set V)) G' rfl hm'
            dsimp [G'] at hIH
            omega
          · push Not at hodd
            by_cases hadj_pair : ∃ u v : V, G.Adj u v ∧ G.degree u + G.degree v ≤ 4 * k
            · obtain ⟨u, v, hadj, hdeg_le⟩ := hadj_pair
              set G' := G.induce ({u, v} : Set V)ᶜ
              have hdel := G.maxCutSize_deleteEdge_endpoints hadj
              obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
              have hm' : 2 * k₀ ^ 2 + k₀ < G'.edgeFinset.card := by dsimp [G']; nlinarith
              have hIH := ih_k k₀ (by omega) (Fintype.card ↥({u, v} : Set V)ᶜ) G' rfl hm'
              dsimp [G'] at hIH
              omega
            · push Not at hadj_pair
              set S : Finset V := Finset.univ.filter fun v ↦ G.degree v ≤ 2 * k
              set L : Finset V := Finset.univ \ S
              have hLS : Disjoint L S := disjoint_sdiff_self_left
              have huniv : L ∪ S = Finset.univ := by
                rw [Finset.sdiff_union_self_eq_union,
                  Finset.union_eq_left.mpr (Finset.subset_univ _)]
              have hbip_LS : IsBipartition L S := ⟨hLS, huniv⟩
              have hS_le2k : ∀ v ∈ S, G.degree v ≤ 2 * k := fun v hv ↦
                (Finset.mem_filter.mp hv).2
              have hS_even : ∀ v ∈ S, Even (G.degree v) := by
                intro v hv
                by_contra hne
                have hgt := hodd v (Nat.not_even_iff_odd.mp hne)
                have hle := hS_le2k v hv
                omega
              have hS_ge : ∀ v ∈ S, 2 ≤ G.degree v := fun v hv ↦ by
                have hpos := hiso v
                obtain ⟨r, hr⟩ := hS_even v hv
                omega
              have hS_nbr : ∀ v ∈ S, G.neighborFinset v ⊆ L := by
                intro v hv w hw
                rw [mem_neighborFinset] at hw
                have hsum := hadj_pair v w hw
                have hv_le := hS_le2k v hv
                rw [Finset.mem_sdiff, Finset.mem_filter]
                exact ⟨Finset.mem_univ w, fun hwS ↦ by omega⟩
              have hL_ge : ∀ u ∈ L, 2 * k + 2 ≤ G.degree u := by
                intro u hu
                have hu_notS : u ∉ S := (Finset.mem_sdiff.mp hu).2
                have hgt : 2 * k + 1 ≤ G.degree u := by
                  by_contra hlt
                  exact hu_notS (Finset.mem_filter.mpr ⟨Finset.mem_univ u, by omega⟩)
                by_contra hlt
                have heq : G.degree u = 2 * k + 1 := by omega
                have heven : Even (G.degree u) := by
                  by_contra hne
                  have hgt' := hodd u (Nat.not_even_iff_odd.mp hne)
                  omega
                obtain ⟨r, hr⟩ := heven
                omega
              have hS_ind : (G.induce (S : Set V)).edgeFinset.card = 0 := by
                have hsum0 : ∑ v ∈ S, G.degreeIn S v = 0 := by
                  refine Finset.sum_eq_zero fun v hv ↦ ?_
                  rw [degreeIn_def, G.neighborFinsetIn_eq_inter, Finset.card_eq_zero,
                    Finset.disjoint_iff_inter_eq_empty.symm, Finset.disjoint_left]
                  intro w hw1 hw2
                  exact Finset.disjoint_left.mp hLS (hS_nbr v hv hw1) hw2
                have h2 := G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce S
                omega
              have hcut_LS : G.cutEdgeCount L S = ∑ v ∈ S, G.degree v := by
                rw [G.cutEdgeCount_eq_sum_degreeIn_right L S]
                refine Finset.sum_congr rfl fun v hv ↦ ?_
                rw [degreeIn_def, G.neighborFinsetIn_eq_inter,
                  Finset.inter_eq_left.mpr (hS_nbr v hv), G.card_neighborFinset_eq_degree]
              have hm_eq : G.edgeFinset.card =
                  (G.induce (L : Set V)).edgeFinset.card + ∑ v ∈ S, G.degree v := by
                have htot := G.cutEdgeCount_add_induce_eq_card_edgeFinset hbip_LS
                omega
              have hdegL : (2 * k + 2) * L.card ≤
                  2 * (G.induce (L : Set V)).edgeFinset.card + ∑ v ∈ S, G.degree v := by
                have hsumL : (2 * k + 2) * L.card ≤ ∑ u ∈ L, G.degree u := by
                  calc (2 * k + 2) * L.card
                      = ∑ _u ∈ L, (2 * k + 2) := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
                    _ ≤ ∑ u ∈ L, G.degree u := Finset.sum_le_sum hL_ge
                have hsplitL : ∑ u ∈ L, G.degree u =
                    (∑ u ∈ L, G.degreeIn L u) + ∑ u ∈ L, G.degreeIn S u := by
                  rw [← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun u _ ↦ ?_
                  rw [← G.degreeIn_union hLS, huniv, G.degreeIn_univ]
                rw [G.sum_degreeIn_eq_two_mul_card_edgeFinset_induce L,
                  ← G.cutEdgeCount_eq_sum_degreeIn_left L S, hcut_LS] at hsplitL
                omega
              by_cases hS_empty : S = ∅
              · have hL_card : L.card = Fintype.card V := by
                  have hL_univ : L = Finset.univ := by rw [← huniv, hS_empty, Finset.union_empty]
                  rw [hL_univ, Finset.card_univ]
                have hdS0 : ∑ v ∈ S, G.degree v = 0 := by rw [hS_empty, Finset.sum_empty]
                have hm_ge : (2 * k + 2) * Fintype.card V ≤ 2 * G.edgeFinset.card := by
                  rw [hL_card, hdS0, add_zero] at hdegL
                  omega
                have hn2 : 2 ≤ Fintype.card V := by
                  by_contra hlt
                  have hle1 : Fintype.card V ≤ 1 := by omega
                  have hm_le0 : G.edgeFinset.card ≤ (Fintype.card V).choose 2 :=
                    G.card_edgeFinset_le_card_choose_two
                  have hc0 : (Fintype.card V).choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
                  omega
                have havg := G.card_edgeFinset_le_mul_sub_maxCutSize hn2
                have hm2b : G.edgeFinset.card ≤ 2 * G.maxCutSize :=
                  G.card_edgeFinset_le_two_mul_maxCutSize
                have hn_pos : 0 < Fintype.card V := by omega
                have hmul_le : Fintype.card V * (k + 1) ≤
                    Fintype.card V * (2 * G.maxCutSize - G.edgeFinset.card) := by nlinarith
                have hk1_le : k + 1 ≤ 2 * G.maxCutSize - G.edgeFinset.card :=
                  Nat.le_of_mul_le_mul_left hmul_le hn_pos
                omega
              · obtain ⟨v₀, hv₀⟩ := Finset.ne_empty_iff_nonempty.mp hS_empty
                have hL_ge2 : 2 ≤ L.card := by
                  have h2 := hS_ge v₀ hv₀
                  rw [← G.card_neighborFinset_eq_degree] at h2
                  exact h2.trans (Finset.card_le_card (hS_nbr v₀ hv₀))
                have hmL_upper :
                    2 * (G.induce (L : Set V)).edgeFinset.card ≤ L.card * (L.card - 1) := by
                  have hle := (G.induce (L : Set V)).card_edgeFinset_le_card_choose_two
                  rw [card_coe_finset_eq L, Nat.choose_two_right] at hle
                  omega
                by_cases hL_small : 4 * L.card ≤ 5 * k
                · have hL_sq : L.card * (L.card - 1) ≤ L.card * L.card :=
                    Nat.mul_le_mul_left _ (Nat.sub_le _ _)
                  have hmL_2k2 : 2 * (G.induce (L : Set V)).edgeFinset.card ≤ 2 * k ^ 2 := by
                    nlinarith
                  have hcut_le : G.edgeFinset.card - (G.induce (L : Set V)).edgeFinset.card ≤
                      G.maxCutSize := by
                    have hle := G.cutEdgeCount_le_maxCutSize hbip_LS
                    omega
                  omega
                · push Not at hL_small
                  by_cases hmL_large : k * L.card < (G.induce (L : Set V)).edgeFinset.card
                  · set G_L := G.induce (L : Set V)
                    have hnL2 : 2 ≤ Fintype.card ↥(L : Set V) := by
                      rw [card_coe_finset_eq L]; exact hL_ge2
                    have havgL := G_L.card_edgeFinset_le_mul_sub_maxCutSize hnL2
                    rw [card_coe_finset_eq L] at havgL
                    have hmL2b : G_L.edgeFinset.card ≤ 2 * G_L.maxCutSize :=
                      G_L.card_edgeFinset_le_two_mul_maxCutSize
                    have hk1_L : G_L.edgeFinset.card + k + 1 ≤ 2 * G_L.maxCutSize := by
                      by_contra hlt
                      have hle_k : 2 * G_L.maxCutSize - G_L.edgeFinset.card ≤ k := by omega
                      have hmul : L.card * (2 * G_L.maxCutSize - G_L.edgeFinset.card) ≤
                          L.card * k := Nat.mul_le_mul_left L.card hle_k
                      dsimp [G_L] at havgL hmul
                      nlinarith
                    have hext := exists_cut_extend_indep G hLS huniv
                    dsimp [G_L] at hk1_L
                    omega
                  · push Not at hmL_large
                    by_cases hL_eq2 : L.card = 2
                    · have hk1 : k = 1 := by omega
                      subst hk1
                      have hmL_2 : 2 * (G.induce (L : Set V)).edgeFinset.card ≤ 2 := by
                        rw [hL_eq2] at hmL_upper; exact hmL_upper
                      have hcut_le : G.edgeFinset.card - (G.induce (L : Set V)).edgeFinset.card ≤
                          G.maxCutSize := by
                        have hle := G.cutEdgeCount_le_maxCutSize hbip_LS
                        omega
                      omega
                    · have hL_ge3 : 3 ≤ L.card := by omega
                      set S'' := S.filter fun v ↦ G.degree v = L.card
                      by_cases hS''_empty : S'' = ∅
                      · have hS_lt : ∀ v ∈ S, G.degree v < L.card := by
                          intro v hv
                          have hle : G.degree v ≤ L.card := by
                            rw [← G.card_neighborFinset_eq_degree]
                            exact Finset.card_le_card (hS_nbr v hv)
                          have hne : G.degree v ≠ L.card := by
                            intro heq
                            have hmem : v ∈ S'' := Finset.mem_filter.mpr ⟨hv, heq⟩
                            rw [hS''_empty] at hmem
                            exact Finset.notMem_empty v hmem
                          omega
                        exact edwards_sdiff_empty_large G hLS huniv hL_ge3 k hk_pos hm_eq
                          hmL_large hdegL hS_nbr hS_even hS_ge hS_le2k hS_lt
                      · obtain ⟨w₀, hw₀⟩ := Finset.ne_empty_iff_nonempty.mp hS''_empty
                        have hw₀_mem := Finset.mem_filter.mp hw₀
                        have hL_even : Even L.card := by
                          rw [← hw₀_mem.2]; exact hS_even w₀ hw₀_mem.1
                        obtain ⟨q, hq_eq⟩ := hL_even
                        have hL_2q : L.card = 2 * q := by omega
                        have hq_ge2 : 2 ≤ q := by omega
                        by_cases hq2 : q = 2
                        · have hL4 : L.card = 4 := by omega
                          have hmL_12 : 2 * (G.induce (L : Set V)).edgeFinset.card ≤ 12 := by
                            rw [hL4] at hmL_upper; exact hmL_upper
                          by_cases hk3 : k = 3
                          · subst hk3
                            have hcut_le :
                                G.edgeFinset.card - (G.induce (L : Set V)).edgeFinset.card ≤
                                  G.maxCutSize := by
                              have hle := G.cutEdgeCount_le_maxCutSize hbip_LS
                              omega
                            omega
                          · have hk2 : k ≤ 2 := by omega
                            exact edwards_even_four_step G hLS huniv hL4 k hk_pos hk2 hm_eq
                              hmL_12 hdegL hS_nbr hS_even hS_ge hS_le2k
                        · have hq_ge3 : 3 ≤ q := by omega
                          exact edwards_even_large_step G hLS huniv q hq_ge3 hL_2q k hL_small
                            hm_eq hdegL hS_nbr hS_even hS_ge ⟨w₀, hw₀⟩

/-- **Edwards's Theorem (1973), integer form.** Every finite simple graph `G` with
`2 * k ^ 2 + k < #G.edgeFinset` edges satisfies `#G.edgeFinset + k + 1 ≤ 2 * G.maxCutSize`. -/
theorem edwards_maxCutSize_nat {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (hm : 2 * k ^ 2 + k < G.edgeFinset.card) :
    G.edgeFinset.card + k + 1 ≤ 2 * G.maxCutSize :=
  edwardsProp_holds k (Fintype.card V) G rfl hm

/-- **Edwards's Theorem (1973), real-valued ceiling form.** Every finite simple graph `G`
with `m` edges satisfies `⌈m / 2 + (√(8m + 1) - 1) / 8⌉₊ ≤ G.maxCutSize`. -/
theorem edwards_maxCutSize_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    Nat.ceil ((G.edgeFinset.card : ℝ) / 2 +
      (Real.sqrt (8 * (G.edgeFinset.card : ℝ) + 1) - 1) / 8) ≤ G.maxCutSize := by
  rw [Nat.ceil_le]
  set m := G.edgeFinset.card
  set b := G.maxCutSize
  have hm2b : m ≤ 2 * b := G.card_edgeFinset_le_two_mul_maxCutSize
  set k : ℕ := 2 * b - m
  have hm_le : m ≤ 2 * k ^ 2 + k := by
    by_contra hlt
    push Not at hlt
    have hed := edwards_maxCutSize_nat G k hlt
    change m + k + 1 ≤ 2 * b at hed
    omega
  have hm_real : (m : ℝ) ≤ 2 * (k : ℝ) ^ 2 + (k : ℝ) := by exact_mod_cast hm_le
  have hsq : 8 * (m : ℝ) + 1 ≤ (4 * (k : ℝ) + 1) ^ 2 := by nlinarith
  have hsqrt : Real.sqrt (8 * (m : ℝ) + 1) ≤ 4 * (k : ℝ) + 1 :=
    Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
  have hk_real : (k : ℝ) = 2 * (b : ℝ) - (m : ℝ) := by
    dsimp [k]; rw [Nat.cast_sub hm2b]; push_cast; ring
  linarith

/-- **Edwards's Theorem (1973) for `minBipartiteSubgraphSize`.** For all `n, m` with
`m ≤ Nat.choose n 2`, `⌈m / 2 + (√(8m + 1) - 1) / 8⌉₊ ≤ minBipartiteSubgraphSize n m`. -/
theorem edwards_minBipartiteSubgraphSize {n m : ℕ} (hm : m ≤ Nat.choose n 2) :
    Nat.ceil ((m : ℝ) / 2 + (Real.sqrt (8 * (m : ℝ) + 1) - 1) / 8) ≤
      minBipartiteSubgraphSize n m := by
  obtain ⟨G, _, hcard, hmax⟩ := exists_eq_minBipartiteSubgraphSize (n := n) (m := m) hm
  rw [← hmax, ← hcard]
  exact edwards_maxCutSize_real G

end Edwards

/-! ### 2. Erdős–Gyárfás–Kohayakawa Linear Vertex-Order Bounds -/

section EGK

private lemma walk_insert_of_closed {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) (U : Finset V)
    (hvU : v ∉ U) (hclosed : ∀ a ∈ U, ∀ b, b ≠ v → G.Adj a b → b ∈ U) :
    ∀ {z : V} (hz : z ∈ U), G.Walk z v →
      (G.induce ((insert v U : Finset V) : Set V)).Reachable
        ⟨z, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz)⟩
        ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v U)⟩
  | _, hz, .nil => (hvU hz).elim
  | z, hz, .cons (v := w) hadj q_tail => by
    by_cases hw : w = v
    · exact @Adj.reachable _ (G.induce ((insert v U : Finset V) : Set V)) _ _ (hw ▸ hadj)
    · have hwU : w ∈ U := hclosed z hz w hw hadj
      exact (@Adj.reachable _ (G.induce ((insert v U : Finset V) : Set V))
        ⟨z, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hz)⟩
        ⟨w, Finset.mem_coe.mpr (Finset.mem_insert_of_mem hwU)⟩ hadj).trans
        (walk_insert_of_closed G v U hvU hclosed hwU q_tail)

private lemma connected_insert_finset_of_closed {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (v : V) (U : Finset V)
    (hvU : v ∉ U) (hclosed : ∀ a ∈ U, ∀ b, b ≠ v → G.Adj a b → b ∈ U)
    (hconn : G.Connected) :
    (G.induce ((insert v U : Finset V) : Set V)).Connected := by
  have hto_v : ∀ z (hz : z ∈ ((insert v U : Finset V) : Set V)),
      (G.induce ((insert v U : Finset V) : Set V)).Reachable ⟨z, hz⟩
        ⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v U)⟩ := by
    intro z hz
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hz) with rfl | hzU
    · exact Reachable.refl _
    · obtain ⟨q⟩ := hconn.preconnected z v
      exact walk_insert_of_closed G v U hvU hclosed hzU q
  exact {
    preconnected := fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ (hto_v x hx).trans (hto_v y hy).symm
    nonempty := ⟨⟨v, Finset.mem_coe.mpr (Finset.mem_insert_self v U)⟩⟩ }

private lemma exists_component_split_of_not_connected_compl {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hn : 2 ≤ Fintype.card V)
    {v : V} (hnot : ¬ (G.induce ({v}ᶜ : Set V)).Connected) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = Finset.univ.erase v ∧
      v ∉ A ∧ v ∉ B ∧ A.Nonempty ∧ B.Nonempty ∧
      (∀ a ∈ A, ∀ b, b ≠ v → G.Adj a b → b ∈ A) ∧
      (∀ a ∈ B, ∀ b, b ≠ v → G.Adj a b → b ∈ B) := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  have hne_V' : Nonempty ↥({v}ᶜ : Set V) := by
    rw [← Fintype.card_pos_iff, card_compl_singleton_eq]
    omega
  have hnot_pre : ¬ H.Preconnected := fun hpre ↦ hnot { preconnected := hpre, nonempty := hne_V' }
  rw [Preconnected] at hnot_pre
  push Not at hnot_pre
  obtain ⟨x, y, hxy⟩ := hnot_pre
  let A : Finset V := Finset.univ.filter fun w ↦ ∃ hw : w ≠ v, H.Reachable x ⟨w, hw⟩
  let B : Finset V := (Finset.univ \ A).erase v
  have hvA : v ∉ A := by
    rw [Finset.mem_filter]
    rintro ⟨_, hv, _⟩
    exact hv rfl
  have hvB : v ∉ B := Finset.notMem_erase v _
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro w hwA hwB
    exact (Finset.mem_sdiff.mp (Finset.mem_erase.mp hwB).2).2 hwA
  have hunion : A ∪ B = Finset.univ.erase v := by
    ext w
    simp only [B, Finset.mem_union, Finset.mem_erase, Finset.mem_sdiff]
    by_cases hwv : w = v
    · subst hwv
      exact ⟨fun h ↦ h.elim (fun h ↦ (hvA h).elim) (fun h ↦ (h.1 rfl).elim),
        fun h ↦ (h.1 rfl).elim⟩
    · exact ⟨fun h ↦ h.elim (fun _ ↦ ⟨hwv, Finset.mem_univ w⟩)
          (fun _ ↦ ⟨hwv, Finset.mem_univ w⟩),
        fun ⟨_, _⟩ ↦ (em (w ∈ A)).imp id fun hnA ↦ ⟨hwv, Finset.mem_univ w, hnA⟩⟩
  have hxA : x.val ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property, Reachable.refl x⟩
  have hyB : y.val ∈ B := by
    rw [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_filter]
    refine ⟨y.property, Finset.mem_univ _, ?_⟩
    rintro ⟨_, _, hy'⟩
    exact hxy hy'
  have hA_closed : ∀ a ∈ A, ∀ b, b ≠ v → G.Adj a b → b ∈ A := by
    intro a ha b hbv hab
    obtain ⟨ha_ne, hxa⟩ := (Finset.mem_filter.mp ha).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hbv, hxa.trans (Adj.reachable ?_)⟩
    exact hab
  have hB_closed : ∀ a ∈ B, ∀ b, b ≠ v → G.Adj a b → b ∈ B := by
    intro a ha b hbv hab
    rw [Finset.mem_erase, Finset.mem_sdiff] at ha
    refine Finset.mem_erase.mpr ⟨hbv, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hbA ↦ ?_⟩⟩
    exact ha.2.2 (hA_closed b hbA a ha.1 hab.symm)
  exact ⟨A, B, hdisj, hunion, hvA, hvB, ⟨x.val, hxA⟩, ⟨y.val, hyB⟩, hA_closed, hB_closed⟩

private lemma walk_subset_of_closed {V : Type*} (H : SimpleGraph V) (u' c₀ : V)
    (K₁ K₀ : Finset V) (hu'K₁ : u' ∉ K₁) (hu'K₀ : u' ∈ K₀) (hc₀K₁ : c₀ ∉ K₁)
    (hK₁ : ∀ a ∈ K₁, ∀ b, b ≠ u' → H.Adj a b → b ∈ K₁)
    (hK₀ : ∀ a ∈ K₀, ∀ b, b ≠ c₀ → H.Adj a b → b ∈ K₀) :
    ∀ {a : V}, a ∈ K₁ → H.Walk a u' → a ∈ K₀
  | _, haK₁, .nil => (hu'K₁ haK₁).elim
  | a, haK₁, .cons (v := w) hadj q_tail => by
    have hac₀ : a ≠ c₀ := fun h ↦ hc₀K₁ (h ▸ haK₁)
    by_cases hw : w = u'
    · rw [hw] at hadj
      exact hK₀ u' hu'K₀ a hac₀ hadj.symm
    · have hwK₁ : w ∈ K₁ := hK₁ a haK₁ w hw hadj
      have hwK₀ : w ∈ K₀ :=
        walk_subset_of_closed H u' c₀ K₁ K₀ hu'K₁ hu'K₀ hc₀K₁ hK₁ hK₀ hwK₁ q_tail
      exact hK₀ w hwK₀ a hac₀ hadj.symm

private lemma exists_adj_compl_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hconn : G.Connected) (hn : 3 ≤ Fintype.card V)
    (h2conn : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) (v : V) :
    ∃ u : V, G.Adj v u ∧ (G.induce ({u, v} : Set V)ᶜ).Connected := by
  classical
  let H := G.induce ({v}ᶜ : Set V)
  have hH_conn : H.Connected := h2conn v
  have hnH : 2 ≤ Fintype.card ↥({v}ᶜ : Set V) := by
    rw [card_compl_singleton_eq]; omega
  by_cases hH2 : ∀ w : ↥({v}ᶜ : Set V), (H.induce ({w}ᶜ : Set ↥({v}ᶜ : Set V))).Connected
  · have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨u, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial v
    have huv : u ≠ v := hadj.ne'
    exact ⟨u, hadj, connected_of_iso (induceComplPairIso G huv) (hH2 ⟨u, huv⟩)⟩
  · push Not at hH2
    obtain ⟨c_init, hc_init⟩ := hH2
    let IsComp : ↥({v}ᶜ : Set V) → Finset ↥({v}ᶜ : Set V) → Prop := fun c K ↦
      c ∉ K ∧ K.Nonempty ∧ insert c K ≠ Finset.univ ∧
        ∀ a ∈ K, ∀ b : ↥({v}ᶜ : Set V), b ≠ c → H.Adj a b → b ∈ K
    have mk_isComp : ∀ (c : ↥({v}ᶜ : Set V))
        (hnot : ¬ (H.induce ({c}ᶜ : Set ↥({v}ᶜ : Set V))).Connected),
        ∃ A B : Finset ↥({v}ᶜ : Set V), Disjoint A B ∧ A ∪ B = Finset.univ.erase c ∧
          IsComp c A ∧ IsComp c B := by
      intro c hnot
      obtain ⟨A, B, hdisj, hunion, hcA, hcB, hAne, hBne, hAcl, hBcl⟩ :=
        exists_component_split_of_not_connected_compl H hnH hnot
      have hA_ne_univ : insert c A ≠ Finset.univ := by
        intro heq
        obtain ⟨y₀, hy₀⟩ := hBne
        have hy₀_mem : y₀ ∈ insert c A := heq ▸ Finset.mem_univ y₀
        rcases Finset.mem_insert.mp hy₀_mem with rfl | hy₀A
        · exact hcB hy₀
        · exact Finset.disjoint_left.mp hdisj hy₀A hy₀
      have hB_ne_univ : insert c B ≠ Finset.univ := by
        intro heq
        obtain ⟨x₀, hx₀⟩ := hAne
        have hx₀_mem : x₀ ∈ insert c B := heq ▸ Finset.mem_univ x₀
        rcases Finset.mem_insert.mp hx₀_mem with rfl | hx₀B
        · exact hcA hx₀
        · exact Finset.disjoint_left.mp hdisj hx₀ hx₀B
      exact ⟨A, B, hdisj, hunion, ⟨hcA, hAne, hA_ne_univ, hAcl⟩, ⟨hcB, hBne, hB_ne_univ, hBcl⟩⟩
    obtain ⟨A₀, _, _, _, hIsComp₀, _⟩ := mk_isComp c_init hc_init
    let P : Finset (↥({v}ᶜ : Set V) × Finset ↥({v}ᶜ : Set V)) :=
      Finset.univ.filter fun p ↦ IsComp p.1 p.2
    have hP_ne : P.Nonempty := ⟨(c_init, A₀), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hIsComp₀⟩⟩
    obtain ⟨⟨c₀, K₀⟩, hP_mem, hP_min⟩ := P.exists_min_image (fun p ↦ p.2.card) hP_ne
    have hcomp : IsComp c₀ K₀ := (Finset.mem_filter.mp hP_mem).2
    have hex_adj : ∃ u' ∈ K₀, G.Adj v u'.val := by
      by_contra hno_adj
      push Not at hno_adj
      let U : Finset V := K₀.map ⟨Subtype.val, Subtype.val_injective⟩
      have hc₀_notMem : c₀.val ∉ U := by
        intro hmem
        obtain ⟨u', hu'K₀, hu'eq⟩ := Finset.mem_map.mp hmem
        exact hcomp.1 (Subtype.ext hu'eq ▸ hu'K₀)
      have hU_ne : U.Nonempty := hcomp.2.1.map
      have hex_out : ∃ y₀ : V, y₀ ∉ insert c₀.val U := by
        by_contra hall
        push Not at hall
        have huniv_K₀ : insert c₀ K₀ = Finset.univ := by
          ext w
          simp only [Finset.mem_insert, Finset.mem_univ, iff_true]
          have hw_mem := hall w.val
          rcases Finset.mem_insert.mp hw_mem with heq | hmemU
          · exact Or.inl (Subtype.ext heq)
          · obtain ⟨u', hu'K₀, hu'eq⟩ := Finset.mem_map.mp hmemU
            exact Or.inr (Subtype.ext hu'eq ▸ hu'K₀)
        exact hcomp.2.2.1 huniv_K₀
      have hU_closed : ∀ a ∈ U, ∀ b : V, b ≠ c₀.val → G.Adj a b → b ∈ U := by
        intro a haU b hbc₀ hab
        obtain ⟨u', hu'K₀, rfl⟩ := Finset.mem_map.mp haU
        by_cases hbv : b = v
        · subst hbv
          exact (hno_adj u' hu'K₀ hab.symm).elim
        · let b' : ↥({v}ᶜ : Set V) := ⟨b, hbv⟩
          have hb'c₀ : b' ≠ c₀ := fun h ↦ hbc₀ (congrArg Subtype.val h)
          have hb'K₀ : b' ∈ K₀ := hcomp.2.2.2 u' hu'K₀ b' hb'c₀ hab
          exact Finset.mem_map.mpr ⟨b', hb'K₀, rfl⟩
      obtain ⟨x₀, hx₀U⟩ := hU_ne
      obtain ⟨y₀, hy₀_notMem⟩ := hex_out
      have hx₀_ne : x₀ ≠ c₀.val := fun h ↦ hc₀_notMem (h ▸ hx₀U)
      have hy₀_ne : y₀ ≠ c₀.val := fun h ↦ hy₀_notMem (Finset.mem_insert.mpr (Or.inl h))
      have hy₀U : y₀ ∉ U := fun h ↦ hy₀_notMem (Finset.mem_insert.mpr (Or.inr h))
      obtain ⟨p⟩ := (h2conn c₀.val).preconnected ⟨x₀, hx₀_ne⟩ ⟨y₀, hy₀_ne⟩
      have hwalk_U : ∀ {a b : ↥({c₀.val}ᶜ : Set V)},
          a.val ∈ U → (G.induce ({c₀.val}ᶜ : Set V)).Walk a b → b.val ∈ U := by
        intro a b haU q
        induction q with
        | nil => exact haU
        | @cons a m b' hadj _ ih => exact ih (hU_closed a.val haU m.val m.property hadj)
      exact hy₀U (hwalk_U hx₀U p)
    obtain ⟨u', hu'K₀, hadj_v⟩ := hex_adj
    have hu'_conn : (H.induce ({u'}ᶜ : Set ↥({v}ᶜ : Set V))).Connected := by
      by_contra hu'_not
      obtain ⟨A₁, B₁, hdisj1, hunion1, hIsCompA₁, hIsCompB₁⟩ := mk_isComp u' hu'_not
      have hc₀u' : c₀ ≠ u' := fun h ↦ hcomp.1 (h ▸ hu'K₀)
      have hc₀_union : c₀ ∈ A₁ ∪ B₁ := hunion1 ▸ Finset.mem_erase.mpr ⟨hc₀u', Finset.mem_univ _⟩
      have hex_K₁ : ∃ K₁ : Finset ↥({v}ᶜ : Set V), IsComp u' K₁ ∧ c₀ ∉ K₁ := by
        rcases Finset.mem_union.mp hc₀_union with hc₀A₁ | hc₀B₁
        · exact ⟨B₁, hIsCompB₁, Finset.disjoint_left.mp hdisj1 hc₀A₁⟩
        · exact ⟨A₁, hIsCompA₁, fun h ↦ Finset.disjoint_left.mp hdisj1 h hc₀B₁⟩
      obtain ⟨K₁, hK₁, hc₀K₁⟩ := hex_K₁
      have hK₁_sub : K₁ ⊆ K₀ := by
        intro z hzK₁
        obtain ⟨q⟩ := hH_conn.preconnected z u'
        exact walk_subset_of_closed H u' c₀ K₁ K₀ hK₁.1 hu'K₀ hc₀K₁ hK₁.2.2.2 hcomp.2.2.2
          hzK₁ q
      have hssub : K₁ ⊂ K₀ :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hK₁_sub, fun heq ↦ hK₁.1 (heq ▸ hu'K₀)⟩
      have hlt_card : K₁.card < K₀.card := Finset.card_lt_card hssub
      have hle_card : K₀.card ≤ K₁.card :=
        hP_min ⟨u', K₁⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK₁⟩)
      omega
    exact ⟨u'.val, hadj_v, connected_of_iso (induceComplPairIso G u'.property) hu'_conn⟩

private def EGKConnectedProp (n : ℕ) : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → G.Connected →
    2 * G.edgeFinset.card + Fintype.card V ≤ 4 * G.maxCutSize + 1

private lemma egkConnectedProp_holds : ∀ n : ℕ, EGKConnectedProp n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hn hconn
    rcases le_or_gt (Fintype.card V) 2 with hn2 | hn3
    · rcases Nat.lt_trichotomy (Fintype.card V) 1 with hn0 | hn1 | hn_gt1
      · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
        exact (hemp.false hconn.nonempty.some).elim
      · have hm0 : G.edgeFinset.card = 0 := by
          have hle := G.card_edgeFinset_le_card_choose_two
          rw [hn1] at hle
          simpa using hle
        rw [hm0, hn1]
        omega
      · have hn_eq2 : Fintype.card V = 2 := by omega
        have hm_le1 : G.edgeFinset.card ≤ 1 := by
          have hle := G.card_edgeFinset_le_card_choose_two
          rw [hn_eq2] at hle
          simpa using hle
        have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
        obtain ⟨v⟩ := hconn.nonempty
        obtain ⟨u, hadj⟩ := hconn.preconnected.exists_adj_of_nontrivial v
        have hmax_ge1 : 1 ≤ G.maxCutSize := maxCutSize_pos_of_adj G hadj
        omega
    · by_cases hcut : ∃ v : V, ¬ (G.induce ({v}ᶜ : Set V)).Connected
      · obtain ⟨v, hv⟩ := hcut
        obtain ⟨A, B, hAB, hunion, hvA, hvB, hAne, hBne, hAcl, hBcl⟩ :=
          exists_component_split_of_not_connected_compl G (by omega) hv
        have huniv : A ∪ B ∪ {v} = Finset.univ := by
          rw [hunion, Finset.union_comm, ← Finset.insert_eq,
            Finset.insert_erase (Finset.mem_univ v)]
        have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
          intro a ha b hb hadj
          have hbv : b ≠ v := fun h ↦ hvB (h ▸ hb)
          exact Finset.disjoint_left.mp hAB (hAcl a ha b hbv hadj) hb
        set S₁ : Finset V := insert v A
        set S₂ : Finset V := insert v B
        have hS1_conn : (G.induce (S₁ : Set V)).Connected :=
          connected_insert_finset_of_closed G v A hvA hAcl hconn
        have hS2_conn : (G.induce (S₂ : Set V)).Connected :=
          connected_insert_finset_of_closed G v B hvB hBcl hconn
        have hcard1 : Fintype.card ↥(S₁ : Set V) = A.card + 1 := by
          rw [card_coe_finset_eq S₁, Finset.card_insert_of_notMem hvA]
        have hcard2 : Fintype.card ↥(S₂ : Set V) = B.card + 1 := by
          rw [card_coe_finset_eq S₂, Finset.card_insert_of_notMem hvB]
        have hcard_sum : A.card + B.card + 1 = Fintype.card V := by
          have h1 : (A ∪ B).card = A.card + B.card := Finset.card_union_of_disjoint hAB
          rw [hunion, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h1
          have hv_pos : 0 < Fintype.card V := by omega
          omega
        have hA_pos : 1 ≤ A.card := Finset.Nonempty.card_pos hAne
        have hB_pos : 1 ≤ B.card := Finset.Nonempty.card_pos hBne
        have hlt1 : Fintype.card ↥(S₁ : Set V) < n := by omega
        have hlt2 : Fintype.card ↥(S₂ : Set V) < n := by omega
        have hIH1 := ih _ hlt1 (G.induce (S₁ : Set V)) rfl hS1_conn
        have hIH2 := ih _ hlt2 (G.induce (S₂ : Set V)) rfl hS2_conn
        have hglue := G.maxCutSize_cutVertex_gluing hAB hvA hvB huniv hno
        dsimp [S₁, S₂] at hIH1 hIH2 hcard1 hcard2 hglue
        omega
      · push Not at hcut
        obtain ⟨v⟩ := hconn.nonempty
        obtain ⟨u, hadj, hcomp_conn⟩ := exists_adj_compl_connected G hconn hn3 hcut v
        set G' := G.induce ({u, v} : Set V)ᶜ
        have hcard' : Fintype.card ↥({u, v} : Set V)ᶜ = Fintype.card V - 2 :=
          card_compl_pair_eq hadj.ne'
        have hlt' : Fintype.card ↥({u, v} : Set V)ᶜ < n := by omega
        have hIH := ih _ hlt' G' rfl hcomp_conn
        have hdel := G.maxCutSize_deleteEdge_endpoints hadj.symm
        dsimp [G'] at hIH
        omega

/-- **Erdős–Gyárfás–Kohayakawa Theorem (1997) for connected graphs, integer form.**
Every finite connected graph `G` satisfies `2 * #G.edgeFinset + |V| ≤ 4 * G.maxCutSize + 1`. -/
theorem egk_connected_maxCutSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    2 * G.edgeFinset.card + Fintype.card V ≤ 4 * G.maxCutSize + 1 :=
  egkConnectedProp_holds (Fintype.card V) G rfl hconn

/-- **Erdős–Gyárfás–Kohayakawa Theorem (1997) for connected graphs, real form.**
Every finite connected graph `G` satisfies `(|E| + (|V| - 1) / 2) / 2 ≤ G.maxCutSize`. -/
theorem egk_connected_maxCutSize_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hconn : G.Connected) :
    ((G.edgeFinset.card : ℝ) + ((Fintype.card V : ℝ) - 1) / 2) / 2 ≤ G.maxCutSize := by
  have hnat : (2 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ)) ≤
      4 * (G.maxCutSize : ℝ) + 1 := by
    exact_mod_cast egk_connected_maxCutSize G hconn
  linarith

private lemma maxCutSize_disjoint_union {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B : Finset V}
    (hAB : Disjoint A B) (huniv : A ∪ B = Finset.univ)
    (hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) :
    (G.induce (A : Set V)).maxCutSize + (G.induce (B : Set V)).maxCutSize ≤ G.maxCutSize ∧
      (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card =
        G.edgeFinset.card := by
  have hcut0 : ∀ S T : Finset V, S ⊆ A → T ⊆ B → G.cutEdgeCount S T = 0 := by
    intro S T hSA hTB
    rw [G.cutEdgeCount_eq_sum_degreeIn_left]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    rw [degreeIn_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro t ht
    rw [mem_neighborFinsetIn] at ht
    exact hno s (hSA hs) t (hTB ht.1) ht.2
  have hedge : (G.induce (A : Set V)).edgeFinset.card + (G.induce (B : Set V)).edgeFinset.card =
      G.edgeFinset.card := by
    have htot := G.cutEdgeCount_add_induce_eq_card_edgeFinset ⟨hAB, huniv⟩
    have hAB0 := hcut0 A B subset_rfl subset_rfl
    omega
  refine ⟨?_, hedge⟩
  obtain ⟨X₁, Y₁, hdisj1, hunion1, hcut1⟩ := exists_isMaxCut_induce_finset G A
  obtain ⟨X₂, Y₂, hdisj2, hunion2, hcut2⟩ := exists_isMaxCut_induce_finset G B
  have hX₁A : X₁ ⊆ A := hunion1 ▸ Finset.subset_union_left
  have hY₁A : Y₁ ⊆ A := hunion1 ▸ Finset.subset_union_right
  have hX₂B : X₂ ⊆ B := hunion2 ▸ Finset.subset_union_left
  have hY₂B : Y₂ ⊆ B := hunion2 ▸ Finset.subset_union_right
  have hbip : IsBipartition (X₁ ∪ X₂) (Y₁ ∪ Y₂) := by
    refine ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_right.mpr ⟨hdisj1, hAB.mono hX₁A hY₂B⟩,
       Finset.disjoint_union_right.mpr ⟨hAB.symm.mono hX₂B hY₁A, hdisj2⟩⟩, ?_⟩
    calc (X₁ ∪ X₂) ∪ (Y₁ ∪ Y₂)
        = (X₁ ∪ Y₁) ∪ (X₂ ∪ Y₂) := by ext w; simp only [Finset.mem_union]; tauto
      _ = Finset.univ := by rw [hunion1, hunion2, huniv]
  have hcut_eq : G.cutEdgeCount (X₁ ∪ X₂) (Y₁ ∪ Y₂) =
      G.cutEdgeCount X₁ Y₁ + G.cutEdgeCount X₂ Y₂ := by
    rw [G.cutEdgeCount_union_left (hAB.mono hX₁A hX₂B),
      G.cutEdgeCount_union_right X₁ (hAB.mono hY₁A hY₂B),
      G.cutEdgeCount_union_right X₂ (hAB.mono hY₁A hY₂B),
      G.cutEdgeCount_comm X₂ Y₁, hcut0 X₁ Y₂ hX₁A hY₂B, hcut0 Y₁ X₂ hY₁A hX₂B]
    omega
  have hmax := G.cutEdgeCount_le_maxCutSize hbip
  omega

private lemma deg_pos_induce_of_closed {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (hdeg : ∀ v : V, 0 < G.degree v)
    (hclosed : ∀ a ∈ S, ∀ w, G.Adj a w → w ∈ S) :
    ∀ a : ↥(S : Set V), 0 < (G.induce (S : Set V)).degree a := by
  classical
  intro a
  obtain ⟨w, hadj⟩ :=
    Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; exact hdeg a.val)
  rw [mem_neighborFinset] at hadj
  have hwS : w ∈ S := hclosed a.val a.property w hadj
  have hmem : (⟨w, hwS⟩ : ↥(S : Set V)) ∈ (G.induce (S : Set V)).neighborFinset a :=
    ((G.induce (S : Set V)).mem_neighborFinset a ⟨w, hwS⟩).mpr hadj
  rw [← (G.induce (S : Set V)).card_neighborFinset_eq_degree]
  exact Finset.card_pos.mpr ⟨⟨w, hwS⟩, hmem⟩

private def EGKNoIsoProp (n : ℕ) : Prop :=
  ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → (∀ v : V, 0 < G.degree v) →
    3 * G.edgeFinset.card + Fintype.card V ≤ 6 * G.maxCutSize

private lemma egkNoIsoProp_holds : ∀ n : ℕ, EGKNoIsoProp n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ _ G _ hn hdeg
    rcases Nat.eq_zero_or_pos (Fintype.card V) with hn0 | hn_pos
    · have hm0 : G.edgeFinset.card = 0 := by
        have hle := G.card_edgeFinset_le_card_choose_two
        rw [hn0] at hle
        simpa using hle
      rw [hn0, hm0]
      exact Nat.zero_le _
    · by_cases hconn : G.Connected
      · rcases le_or_gt (Fintype.card V) 2 with hn2 | hn3
        · have hn_ne1 : Fintype.card V ≠ 1 := by
            intro hn1
            obtain ⟨v⟩ := hconn.nonempty
            have hsub : G.neighborFinset v ⊆ Finset.univ.erase v := fun w hw ↦
              Finset.mem_erase.mpr ⟨((G.mem_neighborFinset v w).mp hw).ne', Finset.mem_univ w⟩
            have hle := (Finset.card_le_card hsub).trans_eq
              (by rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ])
            rw [G.card_neighborFinset_eq_degree] at hle
            have hpos := hdeg v
            omega
          have hn2_eq : Fintype.card V = 2 := by omega
          have hm_le1 : G.edgeFinset.card ≤ 1 := by
            have hle := G.card_edgeFinset_le_card_choose_two
            rw [hn2_eq] at hle; simpa using hle
          obtain ⟨v⟩ := hconn.nonempty
          obtain ⟨u, hadj⟩ :=
            Finset.card_pos.mp (by rw [G.card_neighborFinset_eq_degree]; exact hdeg v)
          have hmax_ge1 : 1 ≤ G.maxCutSize :=
            maxCutSize_pos_of_adj G ((mem_neighborFinset _ _ _).mp hadj)
          omega
        · have hconn_bnd := egk_connected_maxCutSize G hconn
          omega
      · have hne : Nonempty V := Fintype.card_pos_iff.mp hn_pos
        have hnot_pre : ¬ G.Preconnected :=
          fun hpre ↦ hconn { preconnected := hpre, nonempty := hne }
        rw [Preconnected] at hnot_pre
        push Not at hnot_pre
        obtain ⟨x, y, hxy⟩ := hnot_pre
        let A : Finset V := Finset.univ.filter fun w ↦ G.Reachable x w
        let B : Finset V := Finset.univ \ A
        have hAB : Disjoint A B := disjoint_sdiff_self_right
        have huniv : A ∪ B = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
        have hno : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := fun a ha b hb hadj ↦
          (Finset.mem_sdiff.mp hb).2 (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩)
        have hdegA := deg_pos_induce_of_closed G A hdeg fun a ha w hadj ↦
          Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2.trans hadj.reachable⟩
        have hdegB := deg_pos_induce_of_closed G B hdeg fun b hb w hadj ↦
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hwA ↦ hno w hwA b hb hadj.symm⟩
        have hxA : x ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Reachable.refl x⟩
        have hyB : y ∈ B := Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _, fun hyA ↦ hxy (Finset.mem_filter.mp hyA).2⟩
        have hcardA : Fintype.card ↥(A : Set V) = A.card := card_coe_finset_eq A
        have hcardB : Fintype.card ↥(B : Set V) = B.card := card_coe_finset_eq B
        have hsum_card : A.card + B.card = Fintype.card V := by
          rw [← Finset.card_union_of_disjoint hAB, huniv, Finset.card_univ]
        have hA_pos : 1 ≤ A.card := Finset.card_pos.mpr ⟨x, hxA⟩
        have hB_pos : 1 ≤ B.card := Finset.card_pos.mpr ⟨y, hyB⟩
        have hltA : Fintype.card ↥(A : Set V) < n := by omega
        have hltB : Fintype.card ↥(B : Set V) < n := by omega
        have hIHA := ih _ hltA (G.induce (A : Set V)) rfl hdegA
        have hIHB := ih _ hltB (G.induce (B : Set V)) rfl hdegB
        have hglue := maxCutSize_disjoint_union G hAB huniv hno
        omega

/-- **Erdős–Gyárfás–Kohayakawa Theorem (1997) for graphs without isolated vertices, integer
form.** Every finite graph `G` with `0 < G.degree v` for all `v` satisfies
`3 * #G.edgeFinset + |V| ≤ 6 * G.maxCutSize`. -/
theorem egk_no_isolated_maxCutSize {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    3 * G.edgeFinset.card + Fintype.card V ≤ 6 * G.maxCutSize :=
  egkNoIsoProp_holds (Fintype.card V) G rfl hdeg

/-- **Erdős–Gyárfás–Kohayakawa Theorem (1997) for graphs without isolated vertices, real
form.** Every finite graph `G` with `0 < G.degree v` for all `v` satisfies
`(|E| + |V| / 3) / 2 ≤ G.maxCutSize`. -/
theorem egk_no_isolated_maxCutSize_real {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v : V, 0 < G.degree v) :
    ((G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) / 3) / 2 ≤ G.maxCutSize := by
  have hnat : 3 * (G.edgeFinset.card : ℝ) + (Fintype.card V : ℝ) ≤ 6 * (G.maxCutSize : ℝ) := by
    exact_mod_cast egk_no_isolated_maxCutSize G hdeg
  linarith

end EGK

/-! ### 3. Concrete Sharpness Witnesses -/

section Witnesses

/-- Concrete witness for `SimpleGraph.edwards_maxCutSize_nat` on `K₅` (`k = 1`, `m = 10`,
`b(K₅) = 6`, achieving `10 + 1 + 1 = 12 = 2 * 6`). -/
theorem edwards_maxCutSize_nat_completeGraph_five :
    (⊤ : SimpleGraph (Fin 5)).edgeFinset.card + 1 + 1 ≤
      2 * (⊤ : SimpleGraph (Fin 5)).maxCutSize :=
  edwards_maxCutSize_nat (⊤ : SimpleGraph (Fin 5)) 1 (by decide)

/-- Concrete witness for `SimpleGraph.egk_connected_maxCutSize` on `C₃` (`n = 3`, `m = 3`,
`b(C₃) = 2`, achieving `2 * 3 + 3 = 9 = 4 * 2 + 1`). -/
theorem egk_connected_maxCutSize_cycleGraph_three :
    2 * (cycleGraph 3).edgeFinset.card + Fintype.card (Fin 3) ≤
      4 * (cycleGraph 3).maxCutSize + 1 :=
  egk_connected_maxCutSize (cycleGraph 3) connected_cycleGraph_add_one

/-- Concrete witness for `SimpleGraph.egk_no_isolated_maxCutSize` on `C₃` (`n = 3`, `m = 3`,
`b(C₃) = 2`, achieving `3 * 3 + 3 = 12 = 6 * 2`). -/
theorem egk_no_isolated_maxCutSize_cycleGraph_three :
    3 * (cycleGraph 3).edgeFinset.card + Fintype.card (Fin 3) ≤
      6 * (cycleGraph 3).maxCutSize :=
  egk_no_isolated_maxCutSize (cycleGraph 3) fun v ↦ by
    rw [cycleGraph_degree_three_le]
    omega

end Witnesses

end SimpleGraph
