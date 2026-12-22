module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import PaperLib.Combinatorics.SimpleGraph.CoverGraph

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Finset.Card
import Mathlib.Data.Set.Finite.Basic

/-!
# Haxell's Theorem and Bipartite-Cover Independent Transversals

This module develops foundational results on independent transversals in vertex-partitioned
simple graphs under standard Lean axioms:

1. **Haxell's Obstruction Theorem**:
   `SimpleGraph.exists_induce_totalDominating_of_isPartitionMap_of_not_hasIndepTransversal` and
   `SimpleGraph.exists_induce_totalDominating_of_not_hasIndepTransversal` show that every finite
   vertex-partitioned graph with no independent transversal contains a nonempty union of parts
   totally dominated by the endpoints of a smaller edge set.
2. **Haxell's `2Δ` Theorem**:
   `SimpleGraph.hasIndepTransversal_of_two_mul_degree_le` and
   `SimpleGraph.hasIndepTransversal_of_isCoverGraph_two_mul_maxDegree_le` deduce the existence of
   an independent transversal whenever every part has size at least `2 * Δ(H)`.
3. **Disjoint vertex-partitioned graph joining**:
   `SimpleGraph.distributePartMap`, `SimpleGraph.isPartitionMap_distributePartMap`,
   `SimpleGraph.sum_not_hasIndepTransversal_of_distributePartMap`, and
   `SimpleGraph.sum_isBipartiteWith` redistribute one part of a second graph into the parts of a
   first graph across a disjoint union `H ⊕g J`.
4. **Cambie–Kang Proposition 1.7**:
   `SimpleGraph.IsBipartiteCoverGraph.hasIndepTransversal_of_pair_right` proves existence of an
   independent transversal in a bipartite-cover graph when `B`-parts have size `2`, no `A`-vertex
   is adjacent to both vertices of a `B`-part, and `A`-parts have size at least `2 * D ^ 2`.

## Main declarations

- `SimpleGraph.exists_induce_totalDominating_of_isPartitionMap_of_not_hasIndepTransversal`,
  `SimpleGraph.exists_induce_totalDominating_of_not_hasIndepTransversal`
- `SimpleGraph.hasIndepTransversal_of_two_mul_degree_le`,
  `SimpleGraph.hasIndepTransversal_of_isCoverGraph_two_mul_maxDegree_le`
- `SimpleGraph.distributePartMap`, `SimpleGraph.distributePartMap_def`,
  `SimpleGraph.mem_distributePartMap_inl`, `SimpleGraph.mem_distributePartMap_inr`,
  `SimpleGraph.isPartitionMap_distributePartMap`, `SimpleGraph.ncard_distributePartMap_inl`,
  `SimpleGraph.ncard_distributePartMap_inr`,
  `SimpleGraph.sum_not_hasIndepTransversal_of_distributePartMap`,
  `SimpleGraph.sum_isBipartiteWith`
- `SimpleGraph.IsBipartiteCoverGraph.hasIndepTransversal_of_pair_right`

## References

* Stijn Cambie, Penny Haxell, Ross J. Kang, Ronen Wdowinski, *A precise condition for
  independent transversals in bipartite covers*, arXiv:2308.14778 (2023) (source licensed under
  CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

section HaxellObstruction

variable {V W : Type*}

private noncomputable def partOf {L : V → Set W} (hL : IsPartitionMap L) (x : W) : V :=
  (hL.existsUnique_mem x).choose

private lemma mem_partOf {L : V → Set W} (hL : IsPartitionMap L) (x : W) :
    x ∈ L (partOf hL x) :=
  (hL.existsUnique_mem x).choose_spec.1

private lemma partOf_eq_of_mem {L : V → Set W} (hL : IsPartitionMap L) {x : W} {v : V}
    (hx : x ∈ L v) : partOf hL x = v :=
  hL.eq_of_mem (mem_partOf hL x) hx

private def IsPartialIT (H : SimpleGraph W) {L : V → Set W} (hL : IsPartitionMap L)
    (T : Finset W) : Prop :=
  H.IsIndepSet (T : Set W) ∧ Set.InjOn (partOf hL) (T : Set W)

private lemma isPartialIT_empty (H : SimpleGraph W) {L : V → Set W} (hL : IsPartitionMap L) :
    IsPartialIT H hL ∅ :=
  ⟨by simp, by simp⟩

private lemma IsPartialIT.not_adj {H : SimpleGraph W} {L : V → Set W} {hL : IsPartitionMap L}
    {T : Finset W} (hT : IsPartialIT H hL T) {x y : W} (hx : x ∈ T) (hy : y ∈ T) :
    ¬ H.Adj x y :=
  fun hadj ↦ hT.1 hx hy hadj.ne hadj

private lemma IsPartialIT.eq_of_partOf_eq {H : SimpleGraph W} {L : V → Set W}
    {hL : IsPartitionMap L} {T : Finset W} (hT : IsPartialIT H hL T) {x y : W}
    (hx : x ∈ T) (hy : y ∈ T) (hxy : partOf hL x = partOf hL y) : x = y :=
  hT.2 hx hy hxy

private lemma IsPartialIT.insert_mem [DecidableEq V] [DecidableEq W] {H : SimpleGraph W}
    {L : V → Set W} {hL : IsPartitionMap L} {T : Finset W} (hT : IsPartialIT H hL T)
    {u : W} (hu_part : partOf hL u ∉ T.image (partOf hL)) (hu_adj : ∀ z ∈ T, ¬ H.Adj u z) :
    IsPartialIT H hL (insert u T) := by
  refine ⟨?_, ?_⟩
  · intro x hx y hy hne hadj
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact hne rfl
    · exact hu_adj y hy hadj
    · exact hu_adj x hx hadj.symm
    · exact hT.1 hx hy hne hadj
  · intro x hx y hy hxy
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · rfl
    · exact False.elim (hu_part (Finset.mem_image.mpr ⟨y, hy, hxy.symm⟩))
    · exact False.elim (hu_part (Finset.mem_image.mpr ⟨x, hx, hxy⟩))
    · exact hT.2 hx hy hxy

private lemma IsPartialIT.replace [DecidableEq W] {H : SimpleGraph W}
    {L : V → Set W} {hL : IsPartitionMap L} {T : Finset W} (hT : IsPartialIT H hL T)
    {x u : W} (hx : x ∈ T) (hpart : partOf hL u = partOf hL x)
    (hu_adj : ∀ z ∈ T, ¬ H.Adj u z) :
    IsPartialIT H hL (insert u (T.erase x)) := by
  classical
  have hTe : IsPartialIT H hL (T.erase x) :=
    ⟨hT.1.mono (Finset.coe_subset.mpr (Finset.erase_subset x T)),
      hT.2.mono (Finset.coe_subset.mpr (Finset.erase_subset x T))⟩
  refine hTe.insert_mem (fun hmem ↦ ?_) (fun z hz ↦ hu_adj z (Finset.mem_of_mem_erase hz))
  obtain ⟨y, hy, hyu⟩ := Finset.mem_image.mp hmem
  exact Finset.ne_of_mem_erase hy
    (hT.eq_of_partOf_eq (Finset.mem_of_mem_erase hy) hx (hyu.trans hpart))

private lemma IsPartialIT.image_partOf_erase_insert [DecidableEq V] [DecidableEq W]
    {L : V → Set W} {hL : IsPartitionMap L} {T : Finset W}
    {x u : W} (hx : x ∈ T) (hpart : partOf hL u = partOf hL x) :
    (insert u (T.erase x)).image (partOf hL) = T.image (partOf hL) := by
  ext v
  simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨y, rfl | ⟨_, hy⟩, rfl⟩
    · exact ⟨x, hx, hpart.symm⟩
    · exact ⟨y, hy, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    by_cases hyx : y = x
    · exact ⟨u, Or.inl rfl, hpart.trans (congrArg (partOf hL) hyx.symm)⟩
    · exact ⟨y, Or.inr ⟨hyx, hy⟩, rfl⟩

private lemma IsPartialIT.image_partOf_ne_univ [Fintype V] [DecidableEq V]
    {H : SimpleGraph W} {L : V → Set W} (hL : IsPartitionMap L)
    (hno : ¬ H.HasIndepTransversal L) {T : Finset W} (hT : IsPartialIT H hL T) :
    T.image (partOf hL) ≠ Finset.univ := by
  classical
  intro huniv
  have hchoice : ∀ v : V, ∃ x ∈ T, partOf hL x = v := fun v ↦
    Finset.mem_image.mp (huniv ▸ Finset.mem_univ v)
  choose f hfT hfpart using hchoice
  apply hno
  refine (hasIndepTransversal_iff_exists_choice hL.pairwiseDisjoint).mpr ⟨f, ?_, ?_⟩
  · intro v
    have h := mem_partOf hL (f v)
    rwa [hfpart v] at h
  · exact fun u v hadj ↦ hT.not_adj (hfT u) (hfT v) hadj

private def haxellParts [DecidableEq V] (i₀ : V) (steps : List (V × W × W)) (k : ℕ) : Finset V :=
  insert i₀ ((steps.take k).map (·.1)).toFinset

private def haxellEdges [DecidableEq W] (steps : List (V × W × W)) (k : ℕ) :
    Finset (Sym2 W) :=
  ((steps.take k).map fun s ↦ s(s.2.1, s.2.2)).toFinset

private def edgeVerts (Z : Finset (Sym2 W)) : Set W :=
  {x : W | ∃ e ∈ Z, x ∈ e}

private lemma mem_haxellParts_iff [DecidableEq V] {i₀ : V} {steps : List (V × W × W)}
    {k : ℕ} {v : V} :
    v ∈ haxellParts i₀ steps k ↔ v = i₀ ∨ ∃ s ∈ steps.take k, s.1 = v := by
  unfold haxellParts
  simp only [Finset.mem_insert, List.mem_toFinset, List.mem_map]

private lemma haxellParts_zero [DecidableEq V] (i₀ : V) (steps : List (V × W × W)) :
    haxellParts i₀ steps 0 = {i₀} := by
  simp [haxellParts]

private lemma haxellParts_succ [DecidableEq V] (i₀ : V) (steps : List (V × W × W))
    {k : ℕ} (hk : k < steps.length) :
    haxellParts i₀ steps (k + 1) = insert (steps[k].1) (haxellParts i₀ steps k) := by
  unfold haxellParts
  simp only [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some,
    List.map_append, List.map_cons, List.map_nil, List.toFinset_append, List.toFinset_cons,
    List.toFinset_nil, insert_empty_eq]
  rw [Finset.union_comm, Finset.singleton_union, Finset.insert_comm]

private lemma haxellParts_mono [DecidableEq V] (i₀ : V) (steps : List (V × W × W))
    {j k : ℕ} (hjk : j ≤ k) : haxellParts i₀ steps j ⊆ haxellParts i₀ steps k := by
  intro v hv
  rw [mem_haxellParts_iff] at hv ⊢
  rcases hv with rfl | ⟨s, hs, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨s, List.take_subset_take_left steps hjk hs, rfl⟩

private lemma haxellParts_mem_of_lt [DecidableEq V] (i₀ : V) (steps : List (V × W × W))
    {j k : ℕ} (hj : j < k) (hk : k ≤ steps.length) :
    steps[j].1 ∈ haxellParts i₀ steps k := by
  rw [mem_haxellParts_iff]
  refine Or.inr ⟨steps[j], ?_, rfl⟩
  rw [List.mem_take_iff_getElem]
  exact ⟨j, by omega, rfl⟩

private lemma fst_mem_edgeVerts_of_lt [DecidableEq W] (steps : List (V × W × W))
    {j k : ℕ} (hj : j < k) (hk : k ≤ steps.length) :
    steps[j].2.1 ∈ edgeVerts (haxellEdges steps k) := by
  refine ⟨s(steps[j].2.1, steps[j].2.2), ?_, Sym2.mem_mk_left _ _⟩
  unfold haxellEdges
  rw [List.mem_toFinset, List.mem_map]
  refine ⟨steps[j], ?_, rfl⟩
  rw [List.mem_take_iff_getElem]
  exact ⟨j, by omega, rfl⟩

private lemma snd_mem_edgeVerts_of_lt [DecidableEq W] (steps : List (V × W × W))
    {j k : ℕ} (hj : j < k) (hk : k ≤ steps.length) :
    steps[j].2.2 ∈ edgeVerts (haxellEdges steps k) := by
  refine ⟨s(steps[j].2.1, steps[j].2.2), ?_, Sym2.mem_mk_right _ _⟩
  unfold haxellEdges
  rw [List.mem_toFinset, List.mem_map]
  refine ⟨steps[j], ?_, rfl⟩
  rw [List.mem_take_iff_getElem]
  exact ⟨j, by omega, rfl⟩

private lemma haxellParts_append_of_le [DecidableEq V] (i₀ : V) (steps : List (V × W × W))
    (s : V × W × W) {j : ℕ} (hj : j ≤ steps.length) :
    haxellParts i₀ (steps ++ [s]) j = haxellParts i₀ steps j := by
  unfold haxellParts
  rw [List.take_append_of_le_length hj]

private lemma haxellEdges_append_of_le [DecidableEq W] (steps : List (V × W × W))
    (s : V × W × W) {j : ℕ} (hj : j ≤ steps.length) :
    haxellEdges (steps ++ [s]) j = haxellEdges steps j := by
  unfold haxellEdges
  rw [List.take_append_of_le_length hj]

private lemma haxellParts_take_of_le [DecidableEq V] (i₀ : V) (steps : List (V × W × W))
    {j k : ℕ} (hj : j ≤ k) :
    haxellParts i₀ (steps.take k) j = haxellParts i₀ steps j := by
  unfold haxellParts
  rw [List.take_take, Nat.min_eq_left hj]

private lemma haxellEdges_take_of_le [DecidableEq W] (steps : List (V × W × W))
    {j k : ℕ} (hj : j ≤ k) :
    haxellEdges (steps.take k) j = haxellEdges steps j := by
  unfold haxellEdges
  rw [List.take_take, Nat.min_eq_left hj]

private def ValidChain [DecidableEq V] [DecidableEq W] (H : SimpleGraph W) {L : V → Set W}
    (hL : IsPartitionMap L) (m : ℕ) (i₀ : V) (T : Finset W)
    (steps : List (V × W × W)) : Prop :=
  IsPartialIT H hL T ∧ T.card = m ∧ i₀ ∉ T.image (partOf hL) ∧
    ∀ (j : ℕ) (hj : j < steps.length),
      steps[j].2.2 ∈ T ∧
      partOf hL steps[j].2.2 = steps[j].1 ∧
      H.Adj steps[j].2.1 steps[j].2.2 ∧
      partOf hL steps[j].2.1 ∈ haxellParts i₀ steps j ∧
      steps[j].1 ∉ haxellParts i₀ steps j ∧
      ∀ z ∈ edgeVerts (haxellEdges steps j), ¬ H.Adj z steps[j].2.1

private lemma ValidChain.card_haxellParts [DecidableEq V] [DecidableEq W] {H : SimpleGraph W}
    {L : V → Set W} {hL : IsPartitionMap L} {m : ℕ} {i₀ : V} {T : Finset W}
    {steps : List (V × W × W)} (hv : ValidChain H hL m i₀ T steps) :
    ∀ k ≤ steps.length, (haxellParts i₀ steps k).card = k + 1 := by
  intro k hk
  induction k with
  | zero => simp [haxellParts_zero]
  | succ k ih =>
    have hlt : k < steps.length := Nat.lt_of_succ_le hk
    rw [haxellParts_succ i₀ steps hlt,
      Finset.card_insert_of_notMem (hv.2.2.2 k hlt).2.2.2.2.1, ih (Nat.le_of_lt hlt)]

private lemma ValidChain.length_lt_card [Fintype V] [DecidableEq V] [DecidableEq W]
    {H : SimpleGraph W} {L : V → Set W} {hL : IsPartitionMap L} {m : ℕ} {i₀ : V} {T : Finset W}
    {steps : List (V × W × W)} (hv : ValidChain H hL m i₀ T steps) :
    steps.length < Fintype.card V := by
  have hle := Finset.card_le_univ (haxellParts i₀ steps steps.length)
  rw [hv.card_haxellParts steps.length le_rfl] at hle
  omega

private lemma haxellEdges_card_le [DecidableEq W] (steps : List (V × W × W)) (k : ℕ) :
    (haxellEdges steps k).card ≤ k := by
  unfold haxellEdges
  calc
    ((steps.take k).map fun s ↦ s(s.2.1, s.2.2)).toFinset.card
        ≤ ((steps.take k).map fun s ↦ s(s.2.1, s.2.2)).length := List.toFinset_card_le _
    _ = (steps.take k).length := List.length_map _
    _ ≤ k := List.length_take_le k steps

private lemma ValidChain.edges_ok [DecidableEq V] [DecidableEq W] {H : SimpleGraph W}
    {L : V → Set W} {hL : IsPartitionMap L} {m : ℕ} {i₀ : V} {T : Finset W}
    {steps : List (V × W × W)} (hv : ValidChain H hL m i₀ T steps) :
    ∀ e ∈ haxellEdges steps steps.length,
      e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ ⋃ v ∈ haxellParts i₀ steps steps.length, L v := by
  intro e he
  unfold haxellEdges at he
  rw [List.mem_toFinset, List.mem_map] at he
  obtain ⟨s, hs, rfl⟩ := he
  obtain ⟨j, hj, hjs⟩ := List.mem_take_iff_getElem.mp hs
  have hjlen : j < steps.length := lt_of_lt_of_le hj (by simp)
  have hstep := hv.2.2.2 j hjlen
  rw [hjs] at hstep
  refine ⟨H.mem_edgeSet.mpr hstep.2.2.1, fun z hz ↦ ?_⟩
  rcases Sym2.mem_iff.mp hz with rfl | rfl
  · exact Set.mem_iUnion₂.mpr ⟨partOf hL s.2.1,
      haxellParts_mono i₀ steps hjlen.le hstep.2.2.2.1, mem_partOf hL s.2.1⟩
  · refine Set.mem_iUnion₂.mpr ⟨s.1, ?_, hstep.2.1 ▸ mem_partOf hL s.2.2⟩
    have hmem : s.1 ∈ haxellParts i₀ steps (j + 1) := by
      rw [haxellParts_succ i₀ steps hjlen, ← hjs]
      exact Finset.mem_insert_self _ _
    exact haxellParts_mono i₀ steps hjlen hmem

private noncomputable def stepDigit [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    [DecidableEq W] (T : Finset W) (steps : List (V × W × W)) (j : ℕ) : ℕ :=
  if h : j < steps.length then (T ∩ H.neighborFinset steps[j].2.1).card
  else Fintype.card W + 1

private lemma stepDigit_le_card_add_one [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj]
    [DecidableEq W] (T : Finset W) (steps : List (V × W × W)) (j : ℕ) :
    stepDigit H T steps j ≤ Fintype.card W + 1 := by
  unfold stepDigit
  split_ifs with h
  · exact Nat.le_succ_of_le (Finset.card_le_univ (T ∩ H.neighborFinset steps[j].2.1))
  · exact le_rfl

private noncomputable def haxellPotential (H : SimpleGraph W) [Fintype V] [Fintype W]
    [DecidableRel H.Adj] [DecidableEq W] (T : Finset W) (steps : List (V × W × W)) : ℕ :=
  ∑ j ∈ Finset.range (Fintype.card V),
    (Fintype.card W + 3) ^ (Fintype.card V - 1 - j) * stepDigit H T steps j

private lemma sum_pow_mul_lt (B c K : ℕ) (hc : c + 2 ≤ B) :
    ∑ i ∈ Finset.range K, B ^ i * c < B ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have hpos : 0 < B ^ K := pow_pos (by omega) K
    have hstep := Nat.add_lt_add_right ih (B ^ K * c)
    have heq : B ^ K + B ^ K * c = B ^ K * (c + 1) := by rw [Nat.add_comm, ← Nat.mul_succ]
    exact lt_trans (heq ▸ hstep) (Nat.mul_lt_mul_of_pos_left (by omega) hpos)

private lemma haxellPotential_lt_of_prefix_le [Fintype V] [Fintype W] (H : SimpleGraph W)
    [DecidableRel H.Adj] [DecidableEq W] {T T' : Finset W} {steps steps' : List (V × W × W)}
    {k : ℕ} (hk : k < Fintype.card V)
    (hle : ∀ j < k, stepDigit H T' steps' j ≤ stepDigit H T steps j)
    (hlt : stepDigit H T' steps' k < stepDigit H T steps k) :
    haxellPotential H T' steps' < haxellPotential H T steps := by
  set B := Fintype.card W + 3
  set R := Fintype.card V - 1 - k
  have hsplit : Fintype.card V = (k + 1) + R := by omega
  have hsum_le :
      ∑ j ∈ Finset.range (k + 1), B ^ (Fintype.card V - 1 - j) * stepDigit H T' steps' j +
          B ^ R ≤
        ∑ j ∈ Finset.range (k + 1), B ^ (Fintype.card V - 1 - j) * stepDigit H T steps j := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hpref := Finset.sum_le_sum fun j hj ↦
      Nat.mul_le_mul_left (B ^ (Fintype.card V - 1 - j)) (hle j (Finset.mem_range.mp hj))
    have hk_term : B ^ R * stepDigit H T' steps' k + B ^ R ≤ B ^ R * stepDigit H T steps k := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left _ hlt
    have hR : Fintype.card V - 1 - k = R := rfl
    rw [hR]
    omega
  have htail_lt :
      ∑ i ∈ Finset.range R,
          B ^ (Fintype.card V - 1 - (k + 1 + i)) * stepDigit H T' steps' (k + 1 + i) <
        B ^ R := by
    have hbound :
        ∑ i ∈ Finset.range R,
            B ^ (Fintype.card V - 1 - (k + 1 + i)) * stepDigit H T' steps' (k + 1 + i) ≤
          ∑ i ∈ Finset.range R, B ^ (R - 1 - i) * (Fintype.card W + 1) := by
      refine Finset.sum_le_sum fun i hi ↦ ?_
      have hiR : i < R := Finset.mem_range.mp hi
      have hexp : Fintype.card V - 1 - (k + 1 + i) = R - 1 - i := by omega
      rw [hexp]
      exact Nat.mul_le_mul_left _ (stepDigit_le_card_add_one H T' steps' (k + 1 + i))
    have hreflect :
        ∑ i ∈ Finset.range R, B ^ (R - 1 - i) * (Fintype.card W + 1) =
          ∑ i ∈ Finset.range R, B ^ i * (Fintype.card W + 1) := by
      simpa using Finset.sum_range_reflect (fun i ↦ B ^ i * (Fintype.card W + 1)) R
    have hlt_pow := sum_pow_mul_lt B (Fintype.card W + 1) R (by omega)
    omega
  have hRHS_ge :
      ∑ j ∈ Finset.range (k + 1), B ^ (Fintype.card V - 1 - j) * stepDigit H T steps j ≤
        haxellPotential H T steps := by
    conv_rhs =>
      unfold haxellPotential
      rw [show Finset.range (Fintype.card V) = Finset.range ((k + 1) + R) from
        congrArg Finset.range hsplit, Finset.sum_range_add]
    exact Nat.le_add_right _ _
  have hLHS_eq :
      haxellPotential H T' steps' =
        ∑ j ∈ Finset.range (k + 1), B ^ (Fintype.card V - 1 - j) * stepDigit H T' steps' j +
          ∑ i ∈ Finset.range R,
            B ^ (Fintype.card V - 1 - (k + 1 + i)) * stepDigit H T' steps' (k + 1 + i) := by
    conv_lhs =>
      unfold haxellPotential
      rw [show Finset.range (Fintype.card V) = Finset.range ((k + 1) + R) from
        congrArg Finset.range hsplit, Finset.sum_range_add]
  omega

private lemma haxell_extend_lt [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {L : V → Set W} (hL : IsPartitionMap L)
    {m : ℕ} {i₀ : V} {T T' : Finset W} {steps : List (V × W × W)}
    (hvalid : ValidChain H hL m i₀ T steps)
    (hmin : ∀ T'' steps'', ValidChain H hL m i₀ T'' steps'' →
      haxellPotential H T steps ≤ haxellPotential H T'' steps'')
    {k : ℕ} (hk : k ≤ steps.length) (hT' : IsPartialIT H hL T') (hcard' : T'.card = m)
    (hi₀' : i₀ ∉ T'.image (partOf hL))
    (hkeep : ∀ (j : ℕ) (hj : j < k), (steps[j]'(lt_of_lt_of_le hj hk)).2.2 ∈ T')
    (hsub : ∀ (j : ℕ) (hj : j < k), ∀ z ∈ T',
      H.Adj (steps[j]'(lt_of_lt_of_le hj hk)).2.1 z → z ∈ T)
    {y w : W} (hw_mem : w ∈ T') (hw_adj : H.Adj y w)
    (hy_part : partOf hL y ∈ haxellParts i₀ steps k)
    (hy_noadj : ∀ z ∈ edgeVerts (haxellEdges steps k), ¬ H.Adj z y)
    (hlt_digit : (T' ∩ H.neighborFinset y).card < stepDigit H T steps k) : False := by
  have hw_notPart : partOf hL w ∉ haxellParts i₀ steps k := by
    intro hmem
    rw [mem_haxellParts_iff] at hmem
    rcases hmem with heq | ⟨s, hs, hseq⟩
    · exact hi₀' (Finset.mem_image.mpr ⟨w, hw_mem, heq⟩)
    · obtain ⟨j, hj, hjs⟩ := List.mem_take_iff_getElem.mp hs
      have hjk : j < k := lt_of_lt_of_le hj (by simp)
      have hjlen : j < steps.length := lt_of_lt_of_le hjk hk
      have hstep_j := hvalid.2.2.2 j hjlen
      have hpart_w : partOf hL w = partOf hL steps[j].2.2 := by
        rw [hstep_j.2.1, ← hseq, hjs]
      have hw_eq : w = steps[j].2.2 := hT'.eq_of_partOf_eq hw_mem (hkeep j hjk) hpart_w
      exact hy_noadj steps[j].2.2 (snd_mem_edgeVerts_of_lt steps hjk hk) (hw_eq ▸ hw_adj.symm)
  let steps' := steps.take k ++ [(partOf hL w, y, w)]
  have htake_len : (steps.take k).length = k := List.length_take_of_le hk
  have hlen' : steps'.length = k + 1 := by simp [steps', htake_len]
  have hvalid' : ValidChain H hL m i₀ T' steps' := by
    refine ⟨hT', hcard', hi₀', fun j hj ↦ ?_⟩
    rw [hlen'] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjk | hjk_eq
    · have hj_get : steps'[j]'(hlen'.symm ▸ hj) = steps[j]'(lt_of_lt_of_le hjk hk) := by
        have h1 : j < (steps.take k).length := by rw [htake_len]; exact hjk
        dsimp [steps']
        rw [List.getElem_append_left h1, List.getElem_take]
      have h1le : j ≤ (steps.take k).length := by rw [htake_len]; exact hjk.le
      have hparts_eq : haxellParts i₀ steps' j = haxellParts i₀ steps j := by
        dsimp [steps']
        rw [haxellParts_append_of_le i₀ (steps.take k) _ h1le,
          haxellParts_take_of_le i₀ steps hjk.le]
      have hedges_eq : haxellEdges steps' j = haxellEdges steps j := by
        dsimp [steps']
        rw [haxellEdges_append_of_le (steps.take k) _ h1le,
          haxellEdges_take_of_le steps hjk.le]
      have hstep_j := hvalid.2.2.2 j (lt_of_lt_of_le hjk hk)
      rw [hj_get, hparts_eq, hedges_eq]
      exact ⟨hkeep j hjk, hstep_j.2.1, hstep_j.2.2.1, hstep_j.2.2.2.1,
        hstep_j.2.2.2.2.1, hstep_j.2.2.2.2.2⟩
    · have hj_get : steps'[j]'(hlen'.symm ▸ hj) = (partOf hL w, y, w) := by
        dsimp [steps']
        simp only [hjk_eq]
        rw [List.getElem_append_right htake_len.le]
        simp [htake_len]
      have hparts_eq : haxellParts i₀ steps' j = haxellParts i₀ steps k := by
        dsimp [steps']
        simp only [hjk_eq]
        rw [haxellParts_append_of_le i₀ (steps.take k) _ htake_len.symm.le,
          haxellParts_take_of_le i₀ steps le_rfl]
      have hedges_eq : haxellEdges steps' j = haxellEdges steps k := by
        dsimp [steps']
        simp only [hjk_eq]
        rw [haxellEdges_append_of_le (steps.take k) _ htake_len.symm.le,
          haxellEdges_take_of_le steps le_rfl]
      rw [hj_get, hparts_eq, hedges_eq]
      exact ⟨hw_mem, rfl, hw_adj, hy_part, hw_notPart, hy_noadj⟩
  have hpot_lt : haxellPotential H T' steps' < haxellPotential H T steps := by
    have hk_lt_V : k < Fintype.card V := by
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact hlt.trans hvalid.length_lt_card
      · exact hvalid.length_lt_card
    apply haxellPotential_lt_of_prefix_le H hk_lt_V
    · intro j hj
      have h1 : j < steps'.length := by omega
      have h2 : j < steps.length := lt_of_lt_of_le hj hk
      have hj_get : steps'[j]'h1 = steps[j]'h2 := by
        have h1' : j < (steps.take k).length := by rw [htake_len]; exact hj
        dsimp [steps']
        rw [List.getElem_append_left h1', List.getElem_take]
      unfold stepDigit
      split_ifs
      rw [hj_get]
      refine Finset.card_le_card fun z hz ↦ ?_
      rw [Finset.mem_inter, H.mem_neighborFinset] at hz ⊢
      exact ⟨hsub j hj z hz.1 hz.2, hz.2⟩
    · have h1 : k < steps'.length := by omega
      have hk_get : steps'[k]'h1 = (partOf hL w, y, w) := by
        dsimp [steps']
        rw [List.getElem_append_right htake_len.le]
        simp [htake_len]
      have hstepk : stepDigit H T' steps' k = (T' ∩ H.neighborFinset y).card := by
        unfold stepDigit
        split_ifs
        rw [hk_get]
      exact hstepk ▸ hlt_digit
  have hge := hmin T' steps' hvalid'
  omega

private lemma haxell_cascade [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {L : V → Set W} (hL : IsPartitionMap L)
    {m : ℕ} {i₀ : V} {T : Finset W} {steps : List (V × W × W)}
    (hm : ∀ T' : Finset W, IsPartialIT H hL T' → T'.card ≤ m)
    (hmin : ∀ T' steps', ValidChain H hL m i₀ T' steps' →
      haxellPotential H T steps ≤ haxellPotential H T' steps')
    (hvalid : ValidChain H hL m i₀ T steps) :
    ∀ (k : ℕ) (hk : k < steps.length) (T_cur : Finset W) (w_cur : W),
      IsPartialIT H hL T_cur → T_cur.card = m → i₀ ∉ T_cur.image (partOf hL) →
      partOf hL w_cur = steps[k].1 →
      (∀ z ∈ T_cur, ¬ H.Adj w_cur z) →
      (∀ (j : ℕ) (hj : j ≤ k), (steps[j]'(lt_of_le_of_lt hj hk)).2.2 ∈ T_cur) →
      (∀ (j : ℕ) (hj : j ≤ k), ∀ z ∈ T_cur,
        H.Adj (steps[j]'(lt_of_le_of_lt hj hk)).2.1 z → z ∈ T) →
      (∀ (j : ℕ) (hj : j ≤ k), ¬ H.Adj (steps[j]'(lt_of_le_of_lt hj hk)).2.1 w_cur) →
      False := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk T_cur w_cur hT_cur hcard_cur hi₀_cur hpart_cur hno_adj_cur hkeep_cur hsub_cur
      hno_y_w
    let y_k := steps[k].2.1
    let x_k := steps[k].2.2
    have hstep_k := hvalid.2.2.2 k hk
    have hx_cur : x_k ∈ T_cur := hkeep_cur k le_rfl
    have hw_ne_x : w_cur ≠ x_k := fun heq ↦ hno_y_w k le_rfl (heq ▸ hstep_k.2.2.1)
    have hw_notMem : w_cur ∉ T_cur := fun hmem ↦
      hw_ne_x (hT_cur.eq_of_partOf_eq hmem hx_cur (hpart_cur.trans hstep_k.2.1.symm))
    let T_next := insert w_cur (T_cur.erase x_k)
    have hT_next_pit : IsPartialIT H hL T_next :=
      hT_cur.replace hx_cur (hpart_cur.trans hstep_k.2.1.symm) hno_adj_cur
    have hT_next_card : T_next.card = m := by
      have hnot : w_cur ∉ T_cur.erase x_k := fun h ↦ hw_notMem (Finset.mem_of_mem_erase h)
      rw [Finset.card_insert_of_notMem hnot, Finset.card_erase_of_mem hx_cur, hcard_cur]
      have hpos : 0 < m := hcard_cur ▸ Finset.card_pos.mpr ⟨x_k, hx_cur⟩
      omega
    have hi₀_next : i₀ ∉ T_next.image (partOf hL) := by
      rw [IsPartialIT.image_partOf_erase_insert hx_cur (hpart_cur.trans hstep_k.2.1.symm)]
      exact hi₀_cur
    have hkeep_next : ∀ (j : ℕ) (hj : j < k), (steps[j]'(hj.trans hk)).2.2 ∈ T_next := by
      intro j hj
      refine Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨?_, hkeep_cur j hj.le⟩)
      intro heq
      have hpart_j : steps[j].1 = steps[k].1 := by
        rw [← (hvalid.2.2.2 j (hj.trans hk)).2.1, heq, hstep_k.2.1]
      have hmem_j := haxellParts_mem_of_lt i₀ steps hj hk.le
      rw [hpart_j] at hmem_j
      exact hstep_k.2.2.2.2.1 hmem_j
    have hsub_next : ∀ (j : ℕ) (hj : j ≤ k), ∀ z ∈ T_next,
        H.Adj (steps[j]'(lt_of_le_of_lt hj hk)).2.1 z → z ∈ T := by
      intro j hj z hz hadj
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact False.elim (hno_y_w j hj hadj)
      · exact hsub_cur j hj z (Finset.mem_of_mem_erase hz') hadj
    by_cases hex : ∃ w ∈ T_next, H.Adj y_k w
    · obtain ⟨w, hw_mem, hw_adj⟩ := hex
      have hlt_digit : (T_next ∩ H.neighborFinset y_k).card < stepDigit H T steps k := by
        have hstepk : stepDigit H T steps k = (T ∩ H.neighborFinset y_k).card := by
          unfold stepDigit; split_ifs; rfl
        rw [hstepk]
        have hsub_erase :
            T_next ∩ H.neighborFinset y_k ⊆ (T ∩ H.neighborFinset y_k).erase x_k := by
          intro z hz
          rw [Finset.mem_inter, H.mem_neighborFinset] at hz
          refine Finset.mem_erase.mpr ⟨?_, Finset.mem_inter.mpr
            ⟨hsub_next k le_rfl z hz.1 hz.2, (H.mem_neighborFinset y_k z).mpr hz.2⟩⟩
          rcases Finset.mem_insert.mp hz.1 with rfl | hz'
          · exact False.elim (hno_y_w k le_rfl hz.2)
          · exact Finset.ne_of_mem_erase hz'
        have hx_in : x_k ∈ T ∩ H.neighborFinset y_k :=
          Finset.mem_inter.mpr ⟨hstep_k.1, (H.mem_neighborFinset y_k x_k).mpr hstep_k.2.2.1⟩
        exact (Finset.card_le_card hsub_erase).trans_lt (Finset.card_erase_lt_of_mem hx_in)
      exact haxell_extend_lt hL hvalid hmin hk.le hT_next_pit hT_next_card hi₀_next hkeep_next
        (fun j hj ↦ hsub_next j hj.le) hw_mem hw_adj hstep_k.2.2.2.1 hstep_k.2.2.2.2.2 hlt_digit
    · push Not at hex
      have hy_part := hstep_k.2.2.2.1
      rw [mem_haxellParts_iff] at hy_part
      rcases hy_part with heq | ⟨s, hs, hseq⟩
      · have hy_not_part : partOf hL y_k ∉ T_next.image (partOf hL) := heq ▸ hi₀_next
        have hle := hm (insert y_k T_next) (hT_next_pit.insert_mem hy_not_part hex)
        have hy_notMem : y_k ∉ T_next := fun h ↦
          hy_not_part (Finset.mem_image.mpr ⟨y_k, h, rfl⟩)
        rw [Finset.card_insert_of_notMem hy_notMem, hT_next_card] at hle
        omega
      · obtain ⟨k', hk', hks'⟩ := List.mem_take_iff_getElem.mp hs
        have hk'_lt : k' < k := lt_of_lt_of_le hk' (by simp)
        refine ih k' hk'_lt (hk'_lt.trans hk) T_next y_k hT_next_pit hT_next_card hi₀_next
          (by rw [← hseq, hks']) hex
          (fun j hj ↦ hkeep_next j (lt_of_le_of_lt hj hk'_lt))
          (fun j hj ↦ hsub_next j (hj.trans hk'_lt.le))
          (fun j hj hadj ↦ ?_)
        exact hstep_k.2.2.2.2.2 (steps[j]'((lt_of_le_of_lt hj hk'_lt).trans hk)).2.1
          (fst_mem_edgeVerts_of_lt steps (lt_of_le_of_lt hj hk'_lt) hk.le) hadj

/-- **Haxell's Obstruction Theorem**: if a finite vertex-partitioned graph `(H, L)` admits no
independent transversal, then there exist a nonempty subset `S` of part indices and a set `Z` of
edges of `H` inside `⋃ v ∈ S, L v` with `|Z| + 1 ≤ |S|` such that the endpoints of `Z` totally
dominate `⋃ v ∈ S, L v`. -/
theorem exists_induce_totalDominating_of_isPartitionMap_of_not_hasIndepTransversal
    [Finite V] [Finite W] {H : SimpleGraph W} {L : V → Set W} (hL : IsPartitionMap L)
    (hno : ¬ H.HasIndepTransversal L) :
    ∃ (S : Finset V) (Z : Finset (Sym2 W)),
      S.Nonempty ∧ Z.card + 1 ≤ S.card ∧
      (∀ e ∈ Z, e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ ⋃ v ∈ S, L v) ∧
      H.IsTotalDominating {x : W | ∃ e ∈ Z, x ∈ e} (⋃ v ∈ S, L v) := by
  cases nonempty_fintype V
  cases nonempty_fintype W
  classical
  let allPIT : Finset (Finset W) := Finset.univ.filter (fun T ↦ IsPartialIT H hL T)
  have hempty : ∅ ∈ allPIT := Finset.mem_filter.mpr ⟨Finset.mem_univ _, isPartialIT_empty H hL⟩
  obtain ⟨T₀, hT₀_mem, hT₀_max⟩ := Finset.exists_max_image allPIT Finset.card ⟨∅, hempty⟩
  have hT₀_pit : IsPartialIT H hL T₀ := (Finset.mem_filter.mp hT₀_mem).2
  have hm : ∀ T' : Finset W, IsPartialIT H hL T' → T'.card ≤ T₀.card := fun T' hT' ↦
    hT₀_max T' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT'⟩)
  have hne_univ : T₀.image (partOf hL) ≠ Finset.univ := hT₀_pit.image_partOf_ne_univ hL hno
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : V, i₀ ∉ T₀.image (partOf hL) := by
    by_contra h
    push Not at h
    exact hne_univ (Finset.eq_univ_iff_forall.mpr h)
  let P : ℕ → Prop := fun n ↦
    ∃ (T : Finset W) (steps : List (V × W × W)),
      ValidChain H hL T₀.card i₀ T steps ∧ haxellPotential H T steps = n
  have hex_P : ∃ n : ℕ, P n :=
    ⟨haxellPotential H T₀ [], T₀, [], ⟨hT₀_pit, rfl, hi₀, fun j hj ↦ by simp at hj⟩, rfl⟩
  obtain ⟨T, steps, hvalid, hpot_eq⟩ := Nat.find_spec hex_P
  have hmin : ∀ T' steps', ValidChain H hL T₀.card i₀ T' steps' →
      haxellPotential H T steps ≤ haxellPotential H T' steps' :=
    fun T' steps' hv' ↦ hpot_eq ▸ Nat.find_min' hex_P ⟨T', steps', hv', rfl⟩
  refine ⟨haxellParts i₀ steps steps.length, haxellEdges steps steps.length,
    ⟨i₀, (mem_haxellParts_iff).mpr (Or.inl rfl)⟩, ?_, hvalid.edges_ok, ?_⟩
  · have hle := haxellEdges_card_le steps steps.length
    have hEq := hvalid.card_haxellParts steps.length le_rfl
    omega
  · by_contra hnot_dom
    rw [isTotalDominating_iff] at hnot_dom
    push Not at hnot_dom
    obtain ⟨u, hu_mem, hu_noadj⟩ := hnot_dom
    have hu_noadj' : ∀ z ∈ edgeVerts (haxellEdges steps steps.length), ¬ H.Adj z u :=
      fun z hz hadj ↦ hu_noadj z hz hadj
    obtain ⟨v, hv_parts, hu_Lv⟩ := Set.mem_iUnion₂.mp hu_mem
    have hpart_u : partOf hL u ∈ haxellParts i₀ steps steps.length :=
      (partOf_eq_of_mem hL hu_Lv).symm ▸ hv_parts
    by_cases hex : ∃ w ∈ T, H.Adj u w
    · obtain ⟨w, hw_mem, hw_adj⟩ := hex
      have hlt_digit :
          (T ∩ H.neighborFinset u).card < stepDigit H T steps steps.length := by
        unfold stepDigit
        split_ifs with h
        · exact absurd h (lt_irrefl _)
        · exact Nat.lt_succ_of_le (Finset.card_le_univ _)
      exact haxell_extend_lt hL hvalid hmin le_rfl hvalid.1 hvalid.2.1 hvalid.2.2.1
        (fun j hj ↦ (hvalid.2.2.2 j hj).1) (fun _ _ z hz _ ↦ hz) hw_mem hw_adj hpart_u
        hu_noadj' hlt_digit
    · push Not at hex
      rw [mem_haxellParts_iff] at hpart_u
      rcases hpart_u with heq | ⟨s, hs, hseq⟩
      · have hu_not_part : partOf hL u ∉ T.image (partOf hL) := heq ▸ hvalid.2.2.1
        have hu_notMem : u ∉ T := fun h ↦ hu_not_part (Finset.mem_image.mpr ⟨u, h, rfl⟩)
        have hle := hm (insert u T) (hvalid.1.insert_mem hu_not_part hex)
        rw [Finset.card_insert_of_notMem hu_notMem, hvalid.2.1] at hle
        omega
      · obtain ⟨k, hk, hks⟩ := List.mem_take_iff_getElem.mp hs
        have hklen : k < steps.length := lt_of_lt_of_le hk (by simp)
        refine haxell_cascade hL hm hmin hvalid k hklen T u hvalid.1 hvalid.2.1 hvalid.2.2.1
          (by rw [← hseq, hks]) hex
          (fun j hj ↦ (hvalid.2.2.2 j (lt_of_le_of_lt hj hklen)).1)
          (fun j _ z hz _ ↦ hz) (fun j hj hadj ↦ ?_)
        exact hu_noadj' (steps[j]'(lt_of_le_of_lt hj hklen)).2.1
          (fst_mem_edgeVerts_of_lt steps (lt_of_le_of_lt hj hklen) le_rfl) hadj

/-- Cover-graph form of Haxell's Obstruction Theorem. -/
theorem exists_induce_totalDominating_of_not_hasIndepTransversal
    [Finite V] [Finite W] {H : SimpleGraph W} {G : SimpleGraph V} {L : V → Set W}
    (hcov : H.IsCoverGraph G L) (hno : ¬ H.HasIndepTransversal L) :
    ∃ (S : Finset V) (Z : Finset (Sym2 W)),
      S.Nonempty ∧ Z.card + 1 ≤ S.card ∧
      (∀ e ∈ Z, e ∈ H.edgeSet ∧ ∀ x ∈ e, x ∈ ⋃ v ∈ S, L v) ∧
      H.IsTotalDominating {x : W | ∃ e ∈ Z, x ∈ e} (⋃ v ∈ S, L v) :=
  exists_induce_totalDominating_of_isPartitionMap_of_not_hasIndepTransversal
    hcov.isPartitionMap hno

end HaxellObstruction

section HaxellTwoDelta

variable {V W : Type*}

/-- **Haxell's `2Δ` Theorem**: if `(H, L)` is a finite vertex-partitioned graph where every vertex
has degree at most `D` and every part has size at least `2 * D`, then `H` admits an independent
transversal with respect to `L`. -/
theorem hasIndepTransversal_of_two_mul_degree_le [Finite V] [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {L : V → Set W} (hL : IsPartitionMap L) (D : ℕ)
    (hsize : ∀ v : V, 2 * D ≤ (L v).ncard) (hdeg : ∀ x : W, H.degree x ≤ D) :
    H.HasIndepTransversal L := by
  classical
  by_contra hno
  obtain ⟨S, Z, hSne, hcard, _, hdom⟩ :=
    exists_induce_totalDominating_of_isPartitionMap_of_not_hasIndepTransversal hL hno
  let U : Set W := {x : W | ∃ e ∈ Z, x ∈ e}
  let T : Set W := ⋃ v ∈ S, L v
  have hD_pos : 0 < D := by
    obtain ⟨v₀, hv₀⟩ := hSne
    obtain ⟨w₀, hw₀⟩ := hL.nonempty v₀
    obtain ⟨u₀, _, hadj⟩ :=
      (isTotalDominating_iff.mp hdom) w₀ (Set.mem_iUnion₂.mpr ⟨v₀, hv₀, hw₀⟩)
    exact lt_of_lt_of_le hadj.degree_pos_left (hdeg u₀)
  have hU_card : U.ncard ≤ 2 * Z.card := by
    let Ufin : Finset W := Z.biUnion Sym2.toFinset
    have hsub : U ⊆ (Ufin : Set W) := fun x ⟨e, heZ, hxe⟩ ↦
      Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨e, heZ, Sym2.mem_toFinset.mpr hxe⟩)
    have hcard_two : ∀ e : Sym2 W, e.toFinset.card ≤ 2 := fun e ↦
      Sym2.ind (fun a b ↦ by
        simp only [Sym2.toFinset_mk_eq]
        exact (Finset.card_insert_le a {b}).trans (by simp)) e
    calc
      U.ncard ≤ (Ufin : Set W).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = Ufin.card := Set.ncard_coe_finset Ufin
      _ ≤ ∑ e ∈ Z, e.toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _e ∈ Z, 2 := Finset.sum_le_sum fun e _ ↦ hcard_two e
      _ = 2 * Z.card := by simp [Nat.mul_comm]
  have hT_lower : S.card * (2 * D) ≤ T.ncard := by
    calc
      S.card * (2 * D) = ∑ _v ∈ S, (2 * D) := by simp
      _ ≤ ∑ v ∈ S, (L v).ncard := Finset.sum_le_sum fun v _ ↦ hsize v
      _ = T.ncard := (hL.ncard_biUnion S).symm
  have hmul : 2 * D * S.card ≤ 2 * D * Z.card := by
    calc
      2 * D * S.card = S.card * (2 * D) := Nat.mul_comm _ _
      _ ≤ T.ncard := hT_lower
      _ ≤ U.ncard * D := hdom.ncard_le_ncard_mul fun u _ ↦ hdeg u
      _ ≤ (2 * Z.card) * D := Nat.mul_le_mul_right D hU_card
      _ = 2 * D * Z.card := by rw [Nat.mul_assoc, Nat.mul_comm Z.card D, ← Nat.mul_assoc]
  have hSZ : S.card ≤ Z.card := Nat.le_of_mul_le_mul_left hmul (by omega)
  omega

/-- Cover-graph form of Haxell's `2Δ` Theorem using `H.maxDegree`. -/
theorem hasIndepTransversal_of_isCoverGraph_two_mul_maxDegree_le [Finite V] [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} {L : V → Set W}
    (hcov : H.IsCoverGraph G L) (hsize : ∀ v : V, 2 * H.maxDegree ≤ (L v).ncard) :
    H.HasIndepTransversal L :=
  hasIndepTransversal_of_two_mul_degree_le hcov.isPartitionMap H.maxDegree hsize
    H.degree_le_maxDegree

end HaxellTwoDelta

section DisjointSumPartition

variable {ι₁ ι₂ W₁ W₂ : Type*}

/-- Redistribute the `j₀`-th part `L₂ j₀` of `L₂` into the parts of `L₁` according to `φ`,
forming a partition map on `W₁ ⊕ W₂` indexed by `ι₁ ⊕ {j : ι₂ // j ≠ j₀}`. -/
def distributePartMap (L₁ : ι₁ → Set W₁) (L₂ : ι₂ → Set W₂) (j₀ : ι₂) (φ : W₂ → ι₁) :
    ι₁ ⊕ {j : ι₂ // j ≠ j₀} → Set (W₁ ⊕ W₂) :=
  Sum.elim
    (fun i ↦ Sum.inl '' L₁ i ∪ Sum.inr '' (L₂ j₀ ∩ φ ⁻¹' {i}))
    (fun j ↦ Sum.inr '' L₂ j.val)

/-- Definitional expansion of `SimpleGraph.distributePartMap`. -/
lemma distributePartMap_def (L₁ : ι₁ → Set W₁) (L₂ : ι₂ → Set W₂) (j₀ : ι₂) (φ : W₂ → ι₁) :
    distributePartMap L₁ L₂ j₀ φ =
      Sum.elim
        (fun i ↦ Sum.inl '' L₁ i ∪ Sum.inr '' (L₂ j₀ ∩ φ ⁻¹' {i}))
        (fun j ↦ Sum.inr '' L₂ j.val) := by
  unfold distributePartMap
  rfl

/-- Membership in a left-indexed part of `SimpleGraph.distributePartMap`. -/
@[simp, grind =]
theorem mem_distributePartMap_inl {L₁ : ι₁ → Set W₁} {L₂ : ι₂ → Set W₂} {j₀ : ι₂} {φ : W₂ → ι₁}
    {i : ι₁} {x : W₁ ⊕ W₂} :
    x ∈ distributePartMap L₁ L₂ j₀ φ (Sum.inl i) ↔
      x ∈ Sum.inl '' L₁ i ∪ Sum.inr '' (L₂ j₀ ∩ φ ⁻¹' {i}) := by
  unfold distributePartMap
  rfl

/-- Membership in a right-indexed part of `SimpleGraph.distributePartMap`. -/
@[simp, grind =]
theorem mem_distributePartMap_inr {L₁ : ι₁ → Set W₁} {L₂ : ι₂ → Set W₂} {j₀ : ι₂} {φ : W₂ → ι₁}
    {j : {j : ι₂ // j ≠ j₀}} {x : W₁ ⊕ W₂} :
    x ∈ distributePartMap L₁ L₂ j₀ φ (Sum.inr j) ↔ x ∈ Sum.inr '' L₂ j.val := by
  unfold distributePartMap
  rfl

/-- `SimpleGraph.distributePartMap` preserves the partition-map property. -/
theorem isPartitionMap_distributePartMap {L₁ : ι₁ → Set W₁} {L₂ : ι₂ → Set W₂}
    (hL₁ : IsPartitionMap L₁) (hL₂ : IsPartitionMap L₂) (j₀ : ι₂) (φ : W₂ → ι₁) :
    IsPartitionMap (distributePartMap L₁ L₂ j₀ φ) := by
  refine (isPartitionMap_iff _).mpr ⟨?_, ?_, ?_⟩
  · rintro (i₁ | j₁) (i₂ | j₂) hne
    · have hi : i₁ ≠ i₂ := fun h ↦ hne (congrArg Sum.inl h)
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rw [mem_distributePartMap_inl] at hx₁ hx₂
      rcases hx₁ with ⟨a₁, ha₁, rfl⟩ | ⟨b₁, ⟨hb₁, hφ₁⟩, rfl⟩ <;>
        rcases hx₂ with ⟨a₂, ha₂, h⟩ | ⟨b₂, ⟨hb₂, hφ₂⟩, h⟩
      · exact Set.disjoint_left.mp (hL₁.pairwiseDisjoint hi) ha₁ ((Sum.inl.inj h) ▸ ha₂)
      · cases h
      · cases h
      · exact hi ((hφ₁.symm.trans (congrArg φ (Sum.inr.inj h).symm)).trans hφ₂)
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rw [mem_distributePartMap_inl] at hx₁
      rw [mem_distributePartMap_inr] at hx₂
      obtain ⟨b₂, hb₂, rfl⟩ := hx₂
      rcases hx₁ with ⟨_, _, h⟩ | ⟨b₁, ⟨hb₁, _⟩, h⟩
      · cases h
      · exact Set.disjoint_left.mp (hL₂.pairwiseDisjoint j₂.property.symm) hb₁
          ((Sum.inr.inj h) ▸ hb₂)
    · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rw [mem_distributePartMap_inr] at hx₁
      rw [mem_distributePartMap_inl] at hx₂
      obtain ⟨b₁, hb₁, rfl⟩ := hx₁
      rcases hx₂ with ⟨_, _, h⟩ | ⟨b₂, ⟨hb₂, _⟩, h⟩
      · cases h
      · exact Set.disjoint_left.mp (hL₂.pairwiseDisjoint j₁.property) hb₁
          ((Sum.inr.inj h).symm ▸ hb₂)
    · have hj : j₁.val ≠ j₂.val := fun h ↦ hne (congrArg Sum.inr (Subtype.ext h))
      refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      rw [mem_distributePartMap_inr] at hx₁ hx₂
      obtain ⟨b₁, hb₁, rfl⟩ := hx₁
      obtain ⟨b₂, hb₂, h⟩ := hx₂
      exact Set.disjoint_left.mp (hL₂.pairwiseDisjoint hj) hb₁ ((Sum.inr.inj h).symm ▸ hb₂)
  · rintro (i | j)
    · obtain ⟨a, ha⟩ := hL₁.nonempty i
      exact ⟨Sum.inl a, mem_distributePartMap_inl.mpr (Or.inl ⟨a, ha, rfl⟩)⟩
    · obtain ⟨b, hb⟩ := hL₂.nonempty j.val
      exact ⟨Sum.inr b, mem_distributePartMap_inr.mpr ⟨b, hb, rfl⟩⟩
  · ext (a | b)
    · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨i, hi, _⟩ := hL₁.existsUnique_mem a
      exact ⟨Sum.inl i, mem_distributePartMap_inl.mpr (Or.inl ⟨a, hi, rfl⟩)⟩
    · simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
      obtain ⟨j, hj, _⟩ := hL₂.existsUnique_mem b
      by_cases hjj₀ : j = j₀
      · subst hjj₀
        exact ⟨Sum.inl (φ b), mem_distributePartMap_inl.mpr (Or.inr ⟨b, ⟨hj, rfl⟩, rfl⟩)⟩
      · exact ⟨Sum.inr ⟨j, hjj₀⟩, mem_distributePartMap_inr.mpr ⟨b, hj, rfl⟩⟩

/-- Cardinality of a left-indexed part of `SimpleGraph.distributePartMap`. -/
theorem ncard_distributePartMap_inl [Finite W₁] [Finite W₂] {L₁ : ι₁ → Set W₁}
    {L₂ : ι₂ → Set W₂} (j₀ : ι₂) (φ : W₂ → ι₁) (i : ι₁) :
    (distributePartMap L₁ L₂ j₀ φ (Sum.inl i)).ncard =
      (L₁ i).ncard + (L₂ j₀ ∩ φ ⁻¹' {i}).ncard := by
  have hdisj : Disjoint (Sum.inl '' L₁ i) (Sum.inr '' (L₂ j₀ ∩ φ ⁻¹' {i})) := by
    rw [Set.disjoint_left]
    rintro _ ⟨a, _, rfl⟩ ⟨b, _, h⟩
    cases h
  have heq : distributePartMap L₁ L₂ j₀ φ (Sum.inl i) =
      Sum.inl '' L₁ i ∪ Sum.inr '' (L₂ j₀ ∩ φ ⁻¹' {i}) :=
    Set.ext fun _ ↦ mem_distributePartMap_inl
  rw [heq, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Sum.inl_injective,
    Set.ncard_image_of_injective _ Sum.inr_injective]

/-- Cardinality of a right-indexed part of `SimpleGraph.distributePartMap`. -/
theorem ncard_distributePartMap_inr {L₁ : ι₁ → Set W₁} {L₂ : ι₂ → Set W₂}
    (j₀ : ι₂) (φ : W₂ → ι₁) (j : {j : ι₂ // j ≠ j₀}) :
    (distributePartMap L₁ L₂ j₀ φ (Sum.inr j)).ncard = (L₂ j.val).ncard := by
  have heq : distributePartMap L₁ L₂ j₀ φ (Sum.inr j) = Sum.inr '' L₂ j.val :=
    Set.ext fun _ ↦ mem_distributePartMap_inr
  rw [heq, Set.ncard_image_of_injective _ Sum.inr_injective]

/-- If neither `(H, L₁)` nor `(J, L₂)` has an independent transversal, then neither does their
disjoint union under `SimpleGraph.distributePartMap`. -/
theorem sum_not_hasIndepTransversal_of_distributePartMap {H : SimpleGraph W₁}
    {J : SimpleGraph W₂} {L₁ : ι₁ → Set W₁} {L₂ : ι₂ → Set W₂} (hL₁ : IsPartitionMap L₁)
    (hL₂ : IsPartitionMap L₂) (hH : ¬ H.HasIndepTransversal L₁)
    (hJ : ¬ J.HasIndepTransversal L₂) (j₀ : ι₂) (φ : W₂ → ι₁) :
    ¬ (H ⊕g J).HasIndepTransversal (distributePartMap L₁ L₂ j₀ φ) := by
  classical
  have hpart := isPartitionMap_distributePartMap hL₁ hL₂ j₀ φ
  rw [hasIndepTransversal_iff_exists_choice hpart.pairwiseDisjoint]
  rintro ⟨f, hfmem, hfindep⟩
  by_cases hall : ∀ i : ι₁, ∃ a ∈ L₁ i, f (Sum.inl i) = Sum.inl a
  · choose g hgL hgeq using hall
    apply hH
    refine (hasIndepTransversal_iff_exists_choice hL₁.pairwiseDisjoint).mpr ⟨g, hgL, ?_⟩
    intro i₁ i₂ hadj
    exact hfindep (i := Sum.inl i₁) (j := Sum.inl i₂) (by
      have h1 := hgeq i₁
      have h2 := hgeq i₂
      rw [h1, h2, sum_adj_inl]
      exact hadj)
  · push Not at hall
    obtain ⟨istar, histar⟩ := hall
    have h_inr_b₀ : ∃ b₀ ∈ L₂ j₀, f (Sum.inl istar) = Sum.inr b₀ := by
      rcases mem_distributePartMap_inl.mp (hfmem (Sum.inl istar)) with
        ⟨a, ha, haeq⟩ | ⟨b, ⟨hb, _⟩, hbeq⟩
      · exact False.elim (histar a ha haeq.symm)
      · exact ⟨b, hb, hbeq.symm⟩
    obtain ⟨b₀, hb₀, hfb₀⟩ := h_inr_b₀
    have h_inr_j : ∀ j : {j : ι₂ // j ≠ j₀}, ∃ b ∈ L₂ j.val, f (Sum.inr j) = Sum.inr b :=
      fun j ↦
        let ⟨b, hb, hbeq⟩ := mem_distributePartMap_inr.mp (hfmem (Sum.inr j))
        ⟨b, hb, hbeq.symm⟩
    choose g_rest hg_restL hg_rest_eq using h_inr_j
    let g : ι₂ → W₂ := fun j ↦ if h : j = j₀ then b₀ else g_rest ⟨j, h⟩
    have hg_idx : ∀ j : ι₂, ∃ k : ι₁ ⊕ {j : ι₂ // j ≠ j₀}, f k = Sum.inr (g j) := fun j ↦ by
      by_cases hj : j = j₀
      · exact ⟨Sum.inl istar, by simp [g, hj, hfb₀]⟩
      · exact ⟨Sum.inr ⟨j, hj⟩, by simp [g, hj, hg_rest_eq ⟨j, hj⟩]⟩
    apply hJ
    refine (hasIndepTransversal_iff_exists_choice hL₂.pairwiseDisjoint).mpr ⟨g, ?_, ?_⟩
    · intro j
      by_cases hj : j = j₀
      · subst hj; simpa [g] using hb₀
      · simpa [g, hj] using hg_restL ⟨j, hj⟩
    · intro j₁ j₂ hadj
      obtain ⟨k₁, hk₁⟩ := hg_idx j₁
      obtain ⟨k₂, hk₂⟩ := hg_idx j₂
      exact hfindep (i := k₁) (j := k₂) (by
        rw [hk₁, hk₂, sum_adj_inr]
        exact hadj)

/-- Disjoint union preserves `IsBipartiteWith` on the unions of the left and right parts. -/
theorem sum_isBipartiteWith {H : SimpleGraph W₁} {J : SimpleGraph W₂}
    {A₁ B₁ : Set W₁} {A₂ B₂ : Set W₂}
    (hH : H.IsBipartiteWith A₁ B₁) (hJ : J.IsBipartiteWith A₂ B₂) :
    (H ⊕g J).IsBipartiteWith
      (Sum.inl '' A₁ ∪ Sum.inr '' A₂) (Sum.inl '' B₁ ∪ Sum.inr '' B₂) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro x (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩) (⟨b, hb, h⟩ | ⟨b, hb, h⟩)
    · exact Set.disjoint_left.mp hH.disjoint ha ((Sum.inl.inj h) ▸ hb)
    · cases h
    · cases h
    · exact Set.disjoint_left.mp hJ.disjoint ha ((Sum.inr.inj h) ▸ hb)
  · rintro (a₁ | b₁) (a₂ | b₂) hadj
    · rw [sum_adj_inl] at hadj
      rcases hH.mem_of_adj hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inl ⟨a₁, h1, rfl⟩, Or.inl ⟨a₂, h2, rfl⟩⟩
      · exact Or.inr ⟨Or.inl ⟨a₁, h1, rfl⟩, Or.inl ⟨a₂, h2, rfl⟩⟩
    · simp at hadj
    · simp at hadj
    · rw [sum_adj_inr] at hadj
      rcases hJ.mem_of_adj hadj with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Or.inr ⟨b₁, h1, rfl⟩, Or.inr ⟨b₂, h2, rfl⟩⟩
      · exact Or.inr ⟨Or.inr ⟨b₁, h1, rfl⟩, Or.inr ⟨b₂, h2, rfl⟩⟩

end DisjointSumPartition

section CambieKang

variable {V W : Type*}

/-- **Cambie–Kang Proposition 1.7**: let `H = H(A, B, G, L)` be a finite bipartite-cover graph of
maximum degree at most `D`. If every part `L v` on `A` has size at least `2 * D ^ 2`, every
part `L w` on `B` has size `2`, and no vertex of `A_H` is adjacent to both vertices of any
`B`-part `L w`, then `H` admits an independent transversal with respect to `L`. -/
theorem IsBipartiteCoverGraph.hasIndepTransversal_of_pair_right [Finite V] [Fintype W]
    {H : SimpleGraph W} [DecidableRel H.Adj] {G : SimpleGraph V} {A_G B_G : Set V}
    {A_H B_H : Set W} {L : V → Set W}
    (hcov : H.IsBipartiteCoverGraph G A_G B_G A_H B_H L) {D : ℕ}
    (hmax : ∀ x : W, H.degree x ≤ D) (hA : ∀ v ∈ A_G, 2 * D ^ 2 ≤ (L v).ncard)
    (hB : ∀ w ∈ B_G, (L w).ncard = 2)
    (hnocommon : ∀ w ∈ B_G, ∀ a ∈ A_H, ¬ ∀ y ∈ L w, H.Adj a y) :
    H.HasIndepTransversal L := by
  cases nonempty_fintype V
  classical
  have hcov_un := (isBipartiteCoverGraph_iff.mp hcov)
  have hpart := hcov.isCoverGraph.isPartitionMap
  have huniv_G := hcov_un.2.2.1
  have hbip_H := hcov_un.2.2.2.1
  let V_A := {v : V // v ∈ A_G}
  let W_A := {a : W // a ∈ A_H}
  let L_A : V_A → Set W_A := fun v ↦ {a : W_A | a.val ∈ L v.val}
  have hL_A : IsPartitionMap L_A := by
    refine (isPartitionMap_iff _).mpr ⟨fun v₁ v₂ hv ↦ Set.disjoint_left.mpr fun a ha₁ ha₂ ↦
      Set.disjoint_left.mp (hpart.pairwiseDisjoint (fun h ↦ hv (Subtype.ext h))) ha₁ ha₂,
      fun v ↦ let ⟨x, hx⟩ :=
          hpart.nonempty v.val; ⟨⟨x, (hcov.mem_left_iff hx).mpr v.property⟩, hx⟩, ?_⟩
    ext a
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    have ha_union : a.val ∈ ⋃ v ∈ A_G, L v := by rw [hcov.iUnion_left_eq]; exact a.property
    obtain ⟨v, hv, hav⟩ := Set.mem_iUnion₂.mp ha_union
    exact ⟨⟨v, hv⟩, hav⟩
  have hsize_A : ∀ v : V_A, 2 * D ^ 2 ≤ (L_A v).ncard := fun v ↦ by
    have himg : Subtype.val '' L_A v = L v.val := by
      ext x
      simp only [Set.mem_image, L_A]
      exact ⟨fun ⟨a, ha, hax⟩ ↦ hax ▸ ha,
        fun hx ↦ ⟨⟨x, (hcov.mem_left_iff hx).mpr v.property⟩, hx, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    exact hA v.val v.property
  let H' : SimpleGraph W_A :=
    { Adj := fun z₁ z₂ ↦ z₁ ≠ z₂ ∧
        ∃ w ∈ B_G, ∃ y₁ ∈ L w, ∃ y₂ ∈ L w, y₁ ≠ y₂ ∧ H.Adj z₁.val y₁ ∧ H.Adj z₂.val y₂
      symm := ⟨fun _ _ ⟨hne, w, hw, y₁, hy₁, y₂, hy₂, hyne, h1, h2⟩ ↦
        ⟨hne.symm, w, hw, y₂, hy₂, y₁, hy₁, hyne.symm, h2, h1⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have hdeg_H' : ∀ z : W_A, H'.degree z ≤ D ^ 2 := fun z ↦ by
    let part : W → V := fun y ↦ (hpart.existsUnique_mem y).choose
    have hmem_part : ∀ y : W, y ∈ L (part y) := fun y ↦ (hpart.existsUnique_mem y).choose_spec.1
    let other : W → Finset W := fun y₁ ↦ (Set.toFinite (L (part y₁))).toFinset.erase y₁
    have hother_card : ∀ y₁ ∈ H.neighborFinset z.val, (other y₁).card = 1 := fun y₁ hy₁ ↦ by
      have hadj := (H.mem_neighborFinset z.val y₁).mp hy₁
      have hpartB : part y₁ ∈ B_G :=
        (hcov.mem_right_iff (hmem_part y₁)).mp (hbip_H.mem_of_mem_adj z.property hadj)
      have hcard2 : (Set.toFinite (L (part y₁))).toFinset.card = 2 := by
        rw [← Set.ncard_eq_toFinset_card (L (part y₁)) (Set.toFinite _)]
        exact hB (part y₁) hpartB
      have hy₁_mem : y₁ ∈ (Set.toFinite (L (part y₁))).toFinset :=
        (Set.Finite.mem_toFinset _).mpr (hmem_part y₁)
      rw [show other y₁ = (Set.toFinite (L (part y₁))).toFinset.erase y₁ from rfl,
        Finset.card_erase_of_mem hy₁_mem, hcard2]
    let target : Finset W :=
      (H.neighborFinset z.val).biUnion fun y₁ ↦ (other y₁).biUnion fun y₂ ↦ H.neighborFinset y₂
    have hsub : (H'.neighborFinset z).map ⟨Subtype.val, Subtype.val_injective⟩ ⊆ target := by
      intro a ha
      obtain ⟨z', hz', rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨_, w, _, y₁, hy₁, y₂, hy₂, hyne, hzy₁, hz'y₂⟩ := (H'.mem_neighborFinset z z').mp hz'
      have hy₂_other : y₂ ∈ other y₁ := Finset.mem_erase.mpr ⟨hyne.symm,
        (Set.Finite.mem_toFinset _).mpr ((hpart.eq_of_mem (hmem_part y₁) hy₁) ▸ hy₂)⟩
      exact Finset.mem_biUnion.mpr ⟨y₁, (H.mem_neighborFinset z.val y₁).mpr hzy₁,
        Finset.mem_biUnion.mpr ⟨y₂, hy₂_other, (H.mem_neighborFinset y₂ z'.val).mpr hz'y₂.symm⟩⟩
    calc
      H'.degree z = (H'.neighborFinset z).card := (H'.card_neighborFinset_eq_degree z).symm
      _ = ((H'.neighborFinset z).map ⟨Subtype.val, Subtype.val_injective⟩).card :=
        (Finset.card_map _).symm
      _ ≤ target.card := Finset.card_le_card hsub
      _ ≤ ∑ y₁ ∈ H.neighborFinset z.val, ((other y₁).biUnion fun y₂ ↦ H.neighborFinset y₂).card :=
        Finset.card_biUnion_le
      _ ≤ ∑ y₁ ∈ H.neighborFinset z.val, ∑ y₂ ∈ other y₁, (H.neighborFinset y₂).card :=
        Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ ≤ ∑ y₁ ∈ H.neighborFinset z.val, ∑ _y₂ ∈ other y₁, D :=
        Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun y₂ _ ↦
          (H.card_neighborFinset_eq_degree y₂).symm ▸ hmax y₂
      _ = ∑ y₁ ∈ H.neighborFinset z.val, D :=
        Finset.sum_congr rfl fun y₁ hy₁ ↦ by simp [hother_card y₁ hy₁]
      _ = H.degree z.val * D := by simp [H.card_neighborFinset_eq_degree]
      _ ≤ D * D := Nat.mul_le_mul_right D (hmax z.val)
      _ = D ^ 2 := (Nat.pow_two D).symm
  obtain ⟨I_A, hI_A⟩ := hasIndepTransversal_iff.mp
    (hasIndepTransversal_of_two_mul_degree_le hL_A (D ^ 2) hsize_A hdeg_H')
  have hA_choice : ∀ v ∈ A_G, ∃ a ∈ I_A, a.val ∈ L v := fun v hv ↦
    let ⟨a, ⟨haI, haL⟩, _⟩ := hI_A.existsUnique ⟨v, hv⟩; ⟨a, haI, haL⟩
  have hB_choice : ∀ w ∈ B_G, ∃ y ∈ L w, ∀ a ∈ I_A, ¬ H.Adj a.val y := fun w hw ↦ by
    by_contra hnone
    push Not at hnone
    have hcard2 : (Set.toFinite (L w)).toFinset.card = 2 := by
      rw [← Set.ncard_eq_toFinset_card (L w) (Set.toFinite _)]; exact hB w hw
    obtain ⟨y₁, hy₁_fin, y₂, hy₂_fin, hyne⟩ :=
      Finset.one_lt_card.mp (by omega : 1 < (Set.toFinite (L w)).toFinset.card)
    have hy₁ := (Set.Finite.mem_toFinset _).mp hy₁_fin
    have hy₂ := (Set.Finite.mem_toFinset _).mp hy₂_fin
    obtain ⟨a₁, ha₁I, ha₁y₁⟩ := hnone y₁ hy₁
    obtain ⟨a₂, ha₂I, ha₂y₂⟩ := hnone y₂ hy₂
    by_cases haeq : a₁ = a₂
    · subst haeq
      apply hnocommon w hw a₁.val a₁.property
      have hpair : {y₁, y₂} = (Set.toFinite (L w)).toFinset := by
        refine Finset.eq_of_subset_of_card_le (fun y hy ↦ ?_)
          (by rw [hcard2, Finset.card_pair hyne])
        rcases Finset.mem_insert.mp hy with rfl | hy'
        · exact hy₁_fin
        · rw [Finset.mem_singleton.mp hy']; exact hy₂_fin
      intro y hy
      have hy_fin : y ∈ (Set.toFinite (L w)).toFinset :=
        (Set.Finite.mem_toFinset (Set.toFinite (L w))).mpr hy
      rw [← hpair, Finset.mem_insert, Finset.mem_singleton] at hy_fin
      rcases hy_fin with rfl | rfl <;> assumption
    · exact hI_A.isIndepSet ha₁I ha₂I haeq ⟨haeq, w, hw, y₁, hy₁, y₂, hy₂, hyne, ha₁y₁, ha₂y₂⟩
  choose fA hfA_mem hfA_L using hA_choice
  choose fB hfB_L hfB_noadj using hB_choice
  have hv_B : ∀ {v : V}, v ∉ A_G → v ∈ B_G := fun {v} hv ↦ by
    have hv_un : v ∈ A_G ∪ B_G := by rw [huniv_G]; trivial
    exact hv_un.elim (fun h ↦ False.elim (hv h)) id
  let f : V → W := fun v ↦ if hv : v ∈ A_G then (fA v hv).val else fB v (hv_B hv)
  refine (hasIndepTransversal_iff_exists_choice hpart.pairwiseDisjoint).mpr ⟨f, ?_, ?_⟩
  · intro v; dsimp only [f]; split_ifs with hv
    · exact hfA_L v hv
    · exact hfB_L v (hv_B hv)
  · intro u v hadj
    dsimp only [f] at hadj
    by_cases hu : u ∈ A_G <;> by_cases hv : v ∈ A_G <;>
      simp only [hu, hv, ↓reduceDIte] at hadj
    · exact Set.disjoint_left.mp hbip_H.disjoint (fA v hv).property
        (hbip_H.mem_of_mem_adj (fA u hu).property hadj)
    · exact hfB_noadj v (hv_B hv) (fA u hu) (hfA_mem u hu) hadj
    · exact hfB_noadj u (hv_B hu) (fA v hv) (hfA_mem v hv) hadj.symm
    · exact Set.disjoint_right.mp hbip_H.disjoint
        ((hcov.mem_right_iff (hfB_L v (hv_B hv))).mpr (hv_B hv))
        (hbip_H.mem_of_mem_adj'
          ((hcov.mem_right_iff (hfB_L u (hv_B hu))).mpr (hv_B hu)) hadj.symm)

end CambieKang

end SimpleGraph
