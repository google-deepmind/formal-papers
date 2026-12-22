module

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.SimpleGraph.MaxAverageDegree

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import TauCeti.Combinatorics.Graph.Orientation.Hakimi

/-!
# Orientation Density, Hakimi's Bounded-Outdegree Theorem, and Backward Peeling

This module develops density characterizations for bounded-outdegree orientations of finite simple
graphs and backward-peeling vertex orderings for bounded-outdegree digraphs:

1. **Hakimi's bounded-outdegree theorem and maximum average degree equivalence**:
   - `SimpleGraph.exists_isOrientationOf_outDegree_le_iff`: a finite simple graph `G` admits an
     orientation `D` with `D.outDegree v ≤ b v` for all `v` if and only if every `S : Finset V`
     satisfies `#(G.induce (S : Set V)).edgeFinset ≤ ∑ v ∈ S, b v`.
   - `SimpleGraph.exists_isOrientationOf_outDegree_le_iff_maxAverageDegree_le`: specializing to
     constant bounds `d : ℕ`, `G` admits an orientation `D` with `∀ v, D.outDegree v ≤ d` if and
     only if `G.maxAverageDegree ≤ 2 * (d : ℝ)`.
   - Also provides the dual bounded-indegree characterization
     (`SimpleGraph.exists_isOrientationOf_inDegree_le_iff_maxAverageDegree_le`) and edge-density
     sufficiency (`SimpleGraph.exists_isOrientationOf_outDegree_le_of_forall_edgeFinset_lt`).
2. **Yang's backward-peeling ordering lemma**:
   - `Digraph.exists_equiv_fin_ncard_inNeighbors_lt_le`: every finite digraph `D` with
     `∀ v, D.outDegree v ≤ d` admits a linear ordering `σ : Fin (Fintype.card V) ≃ V` such that
     every vertex `σ i` has at most `d` in-neighbors `σ j` preceding it (`j < i`), proved by
     inductively placing a minimum-indegree vertex last and invoking directed handshaking
     (`Digraph.sum_outDegree_eq_sum_inDegree`).
   - `Digraph.exists_equiv_fin_card_inNeighbors_lt_le`: `Finset.card` version under
     `[DecidableRel D.Adj]`.
   - Bridges to `SimpleGraph.IsDegeneracyOrdering` and `SimpleGraph.IsDegenerate`:
     `Digraph.IsOrientationOf.isDegeneracyOrdering_two_mul_of_outDegree_le` and
     `SimpleGraph.isDegenerate_two_mul_of_maxAverageDegree_le`.
3. **Concrete `[Nontrivial]` and sharpness witnesses**:
   - `⊤ : SimpleGraph (Fin 3)` (`mad = 2`) admits an orientation with outdegree at most `1` and a
     cyclic orientation witnessing Yang's backward-peeling bound `≤ 1`.
   - `⊤ : SimpleGraph (Fin 4)` (`mad = 3`) admits no orientation with outdegree at most `1`, while
     it admits an orientation with outdegree at most `2` (sharpness of `mad ≤ 2d`).

## Main declarations

- `SimpleGraph.exists_isOrientationOf_outDegree_le_iff`
- `SimpleGraph.exists_isOrientationOf_outDegree_le_iff_maxAverageDegree_le`
- `SimpleGraph.exists_isOrientationOf_inDegree_le_iff_maxAverageDegree_le`
- `SimpleGraph.exists_isOrientationOf_outDegree_le_of_forall_edgeFinset_lt`
- `Digraph.exists_equiv_fin_ncard_inNeighbors_lt_le`
- `Digraph.exists_equiv_fin_card_inNeighbors_lt_le`
- `Digraph.IsOrientationOf.isDegeneracyOrdering_two_mul_of_outDegree_le`
- `SimpleGraph.isDegenerate_two_mul_of_maxAverageDegree_le`
- `SimpleGraph.exists_isOrientationOf_outDegree_le_one_top_fin_three`
- `SimpleGraph.not_exists_isOrientationOf_outDegree_le_one_top_fin_four`
- `SimpleGraph.exists_isOrientationOf_outDegree_le_two_top_fin_four`

## References

* Oothan Nweit, Daqing Yang, *On the mod $k$ chromatic index of graphs*, arXiv:2403.03614 (2024)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

section HakimiOutdegree

variable {V : Type*}

private lemma card_edgeFinset_induce_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    #(G.induce ((∅ : Finset V) : Set V)).edgeFinset = 0 := by
  rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro e _
  induction e using Sym2.inductionOn with
  | _ x _ => exact absurd x.property (by simp)

private lemma card_edgeFinset_induce_eq_card_internalEdges (G : SimpleGraph V)
    [DecidableRel G.Adj] (hE : Fintype (Graph.ofSimpleGraph G).edgeSet)
    (S' : Finset (Graph.ofSimpleGraph G).vertexSet) :
    #(G.induce ((S'.map ⟨Subtype.val, Subtype.val_injective⟩ : Finset V) : Set V)).edgeFinset =
      #(@Graph.internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE S') := by
  classical
  let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
  rw [SimpleGraph.edgeFinset_card, ← @Finset.card_univ (G.induce (S : Set V)).edgeSet]
  refine Finset.card_bij
    (fun (e : (G.induce (S : Set V)).edgeSet) _ ↦
      (⟨Sym2.map Subtype.val e.val, by
        rcases e with ⟨e, he⟩
        induction e with
        | mk u v => exact (G.mem_edgeSet).mpr ((G.induce (S : Set V)).mem_edgeSet.mp he)⟩ :
        (Graph.ofSimpleGraph G).edgeSet))
    (fun ⟨e, he⟩ _ ↦ by
      rw [@Graph.mem_internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE]
      induction e with
      | mk u v =>
        have huv : G.Adj u.val v.val := (G.induce (S : Set V)).mem_edgeSet.mp he
        obtain ⟨u', hu', hu_eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp u.property)
        obtain ⟨v', hv', hv_eq⟩ := Finset.mem_map.mp (Finset.mem_coe.mp v.property)
        have hu_val : u'.val = u.val := hu_eq
        have hv_val : v'.val = v.val := hv_eq
        exact ⟨u', hu', v', hv', by
          change s(u.val, v.val) = s(u'.val, v'.val) ∧ _
          rw [hu_val, hv_val]
          exact ⟨rfl, (G.mem_edgeSet).mpr huv⟩⟩)
    (fun ⟨e₁, _⟩ _ ⟨e₂, _⟩ _ h ↦
      Subtype.ext (Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp h)))
    (fun e he ↦ by
      obtain ⟨x, hx, y, hy, hlink⟩ :=
        (@Graph.mem_internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE S' e).mp he
      rw [Graph.ofSimpleGraph_isLink] at hlink
      have hxS : x.val ∈ (S : Set V) := Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hx)
      have hyS : y.val ∈ (S : Set V) := Finset.mem_coe.mpr (Finset.mem_map_of_mem _ hy)
      have huv : G.Adj x.val y.val := (G.mem_edgeSet).mp (hlink.1 ▸ hlink.2)
      exact ⟨⟨s(⟨x.val, hxS⟩, ⟨y.val, hyS⟩), (G.induce (S : Set V)).mem_edgeSet.mpr huv⟩,
        Finset.mem_univ _, Subtype.ext hlink.1.symm⟩)

/-- **Hakimi's bounded-outdegree orientation theorem**: a finite simple graph `G` admits a digraph
orientation `D` with `D.outDegree v ≤ b v` at every vertex if and only if every vertex subset
`S : Finset V` induces at most `∑ v ∈ S, b v` edges. -/
theorem exists_isOrientationOf_outDegree_le_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (b : V → ℕ) :
    (∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ v, D.outDegree v ≤ b v) ↔
      ∀ S : Finset V, #(G.induce (S : Set V)).edgeFinset ≤ ∑ v ∈ S, b v := by
  classical
  constructor
  · rintro ⟨D, hD, hb⟩ S
    have hDS := hD.induce (S : Set V)
    calc #(G.induce (S : Set V)).edgeFinset
        = (D.induce (S : Set V)).arcCount := hDS.arcCount_eq_card_edgeFinset.symm
      _ = ∑ v : (S : Set V), (D.induce (S : Set V)).outDegree v :=
          (D.induce (S : Set V)).sum_outDegree_eq_arcCount.symm
      _ ≤ ∑ v : (S : Set V), D.outDegree v.val := Finset.sum_le_sum fun v _ ↦ by
          rw [Digraph.outDegree_def, Digraph.outDegree_def]
          refine (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le ?_
          exact Set.ncard_le_ncard (by rintro _ ⟨w, hw, rfl⟩; exact Digraph.induce_adj.mp hw)
            (Set.toFinite _)
      _ = ∑ v ∈ S, D.outDegree v := Finset.sum_coe_sort S (fun v ↦ D.outDegree v)
      _ ≤ ∑ v ∈ S, b v := Finset.sum_le_sum fun v _ ↦ hb v
  · intro hsub
    let hE : Fintype (Graph.ofSimpleGraph G).edgeSet := inferInstanceAs (Fintype G.edgeSet)
    let hV : Finite (Graph.ofSimpleGraph G).vertexSet := inferInstanceAs (Finite (Set.univ : Set V))
    have hiff := @Graph.exists_orientation_outdegree_le_iff V (Sym2 V) (Graph.ofSimpleGraph G)
      hE hV (fun x ↦ b x.val)
    have hcond : ∀ S' : Finset (Graph.ofSimpleGraph G).vertexSet,
        #(@Graph.internalEdges V (Sym2 V) (Graph.ofSimpleGraph G) hE S') ≤ ∑ x ∈ S', b x.val := by
      intro S'
      let S : Finset V := S'.map ⟨Subtype.val, Subtype.val_injective⟩
      have hsumS : ∑ v ∈ S, b v = ∑ x ∈ S', b x.val := by simp [S]
      rw [← hsumS, ← card_edgeFinset_induce_eq_card_internalEdges G hE S']
      exact hsub S
    obtain ⟨o, ho⟩ := hiff.mpr hcond
    refine ⟨Digraph.ofGraphOrientation o, Digraph.isOrientationOf_ofGraphOrientation o, fun v ↦ ?_⟩
    rw [Digraph.outDegree_ofGraphOrientation]
    exact ho ⟨v, Set.mem_univ v⟩

/-- **Hakimi–maximum-average-degree equivalence (outdegree form)**: a finite simple graph `G`
admits a digraph orientation `D` with `∀ v, D.outDegree v ≤ d` if and only if
`G.maxAverageDegree ≤ 2 * (d : ℝ)`. -/
theorem exists_isOrientationOf_outDegree_le_iff_maxAverageDegree_le [Fintype V]
    (G : SimpleGraph V) (d : ℕ) :
    (∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ v, D.outDegree v ≤ d) ↔
      G.maxAverageDegree ≤ 2 * (d : ℝ) := by
  classical
  rw [exists_isOrientationOf_outDegree_le_iff G (fun _ ↦ d),
    maxAverageDegree_le_iff (by positivity)]
  constructor
  · intro h S hS
    rw [inducedAverageDegree_eq_two_mul_card_edgeFinset_div,
      div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)]
    have hnat : #(G.induce (S : Set V)).edgeFinset ≤ d * S.card := by
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using h S
    have hreal : (#(G.induce (S : Set V)).edgeFinset : ℝ) ≤ (d : ℝ) * (S.card : ℝ) := by
      exact_mod_cast hnat
    linarith
  · intro h S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp [card_edgeFinset_induce_empty G]
    · have hreal := h S hS
      rw [inducedAverageDegree_eq_two_mul_card_edgeFinset_div,
        div_le_iff₀ (Nat.cast_pos.mpr hS.card_pos)] at hreal
      have hnat : #(G.induce (S : Set V)).edgeFinset ≤ d * S.card := by
        exact_mod_cast (by linarith : (#(G.induce (S : Set V)).edgeFinset : ℝ) ≤
          (d : ℝ) * (S.card : ℝ))
      simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hnat

/-- **Hakimi–maximum-average-degree equivalence (indegree form)**: a finite simple graph `G`
admits a digraph orientation `D` with `∀ v, D.inDegree v ≤ d` if and only if
`G.maxAverageDegree ≤ 2 * (d : ℝ)`. -/
theorem exists_isOrientationOf_inDegree_le_iff_maxAverageDegree_le [Fintype V]
    (G : SimpleGraph V) (d : ℕ) :
    (∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ v, D.inDegree v ≤ d) ↔
      G.maxAverageDegree ≤ 2 * (d : ℝ) := by
  rw [← exists_isOrientationOf_outDegree_le_iff_maxAverageDegree_le G d]
  exact ⟨fun ⟨D, hD, hd⟩ ↦ ⟨D.reverse, Digraph.isOrientationOf_reverse_iff.mpr hD, hd⟩,
    fun ⟨D, hD, hd⟩ ↦ ⟨D.reverse, Digraph.isOrientationOf_reverse_iff.mpr hD, hd⟩⟩

/-- **Subgraph edge-density sufficiency for bounded outdegree**: if every nonempty induced subgraph
`G[S]` satisfies `#(G.induce (S : Set V)).edgeFinset < d * S.card`, then `G` admits an orientation
with outdegree at most `d` everywhere. -/
theorem exists_isOrientationOf_outDegree_le_of_forall_edgeFinset_lt [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (h : ∀ S : Finset V, S.Nonempty → #(G.induce (S : Set V)).edgeFinset < d * S.card) :
    ∃ D : Digraph V, D.IsOrientationOf G ∧ ∀ v, D.outDegree v ≤ d := by
  refine (exists_isOrientationOf_outDegree_le_iff G (fun _ ↦ d)).mpr fun S ↦ ?_
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp [card_edgeFinset_induce_empty G]
  · have hlt := (h S hS).le
    simpa [Finset.sum_const, smul_eq_mul, mul_comm] using hlt

end HakimiOutdegree

end SimpleGraph

namespace Digraph

section BackwardPeeling

variable {V : Type*}

private lemma exists_peeling_list [Fintype V] (D : Digraph V) {d : ℕ}
    (hout : ∀ v : V, D.outDegree v ≤ d) :
    ∀ n : ℕ, ∀ U : Finset V, U.card = n →
      ∃ L : List V, L.Nodup ∧ (∀ v : V, v ∈ L ↔ v ∈ U) ∧
        ∀ (i : ℕ) (hi : i < L.length),
          ({j : ℕ | ∃ hj : j < i, D.Adj (L[j]'(hj.trans hi)) (L[i]'hi)} : Set ℕ).ncard ≤ d := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro U hUcard
    rcases U.eq_empty_or_nonempty with rfl | hUne
    · refine ⟨[], List.nodup_nil, fun v ↦ by simp, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
    · let DU := D.induce (U : Set V)
      have hDU_out : ∀ u : (U : Set V), DU.outDegree u ≤ d := fun u ↦ by
        refine le_trans ?_ (hout u.val)
        rw [outDegree_def, outDegree_def]
        refine (Set.ncard_image_of_injective _ Subtype.val_injective).symm.trans_le ?_
        exact Set.ncard_le_ncard (by rintro _ ⟨w, hw, rfl⟩; exact induce_adj.mp hw)
          (Set.toFinite _)
      have hsum_in : ∑ u : (U : Set V), DU.inDegree u ≤ U.card * d := by
        calc ∑ u : (U : Set V), DU.inDegree u
            = ∑ u : (U : Set V), DU.outDegree u := DU.sum_outDegree_eq_sum_inDegree.symm
          _ ≤ ∑ _u : (U : Set V), d := Finset.sum_le_sum fun u _ ↦ hDU_out u
          _ = U.card * d := by simp [SetLike.coe_sort_coe]
      have hex_min : ∃ u₀ : (U : Set V), DU.inDegree u₀ ≤ d := by
        by_contra! hgt
        have hsum_ge : U.card * (d + 1) ≤ ∑ u : (U : Set V), DU.inDegree u := by
          calc U.card * (d + 1)
              = ∑ _u : (U : Set V), (d + 1) := by simp [SetLike.coe_sort_coe]
            _ ≤ ∑ u : (U : Set V), DU.inDegree u :=
                Finset.sum_le_sum fun u _ ↦ Nat.succ_le_of_lt (hgt u)
        have hpos : 0 < U.card := hUne.card_pos
        nlinarith
      obtain ⟨u₀, hu₀_in⟩ := hex_min
      let U' : Finset V := U.erase u₀.val
      have hU'_lt : U'.card < n := by
        rw [← hUcard, Finset.card_erase_of_mem u₀.property]
        exact Nat.pred_lt hUne.card_pos.ne'
      obtain ⟨L', hL'nd, hL'mem, hL'bound⟩ := ih U'.card hU'_lt U' rfl
      have hu₀_not : u₀.val ∉ L' := fun h ↦ by
        have := (hL'mem u₀.val).mp h
        exact (Finset.mem_erase.mp this).1 rfl
      refine ⟨L' ++ [u₀.val], hL'nd.append (List.nodup_singleton u₀.val) (by simpa), ?_, ?_⟩
      · intro v
        simp only [List.mem_append, List.mem_singleton, hL'mem, U', Finset.mem_erase]
        exact ⟨fun h ↦ h.elim (fun ⟨_, hv⟩ ↦ hv) (· ▸ u₀.property),
          fun hv ↦ if hEq : v = u₀.val then Or.inr hEq else Or.inl ⟨hEq, hv⟩⟩
      · intro i hi
        have hi_succ : i < L'.length + 1 := by simpa using hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi_succ) with hi' | rfl
        · have hget_i : (L' ++ [u₀.val])[i]'hi = L'[i]'hi' :=
            List.getElem_append_left hi'
          have hsub :
              ({j : ℕ | ∃ hj : j < i,
                  D.Adj ((L' ++ [u₀.val])[j]'(hj.trans hi)) ((L' ++ [u₀.val])[i]'hi)} : Set ℕ) =
                {j : ℕ | ∃ hj : j < i, D.Adj (L'[j]'(hj.trans hi')) (L'[i]'hi')} := by
            ext j
            refine ⟨fun ⟨hj, hadj⟩ ↦ ⟨hj, ?_⟩, fun ⟨hj, hadj⟩ ↦ ⟨hj, ?_⟩⟩
            · have hgj : (L' ++ [u₀.val])[j]'(hj.trans hi) = L'[j]'(hj.trans hi') :=
                List.getElem_append_left (hj.trans hi')
              rwa [← hgj, ← hget_i]
            · have hgj : (L' ++ [u₀.val])[j]'(hj.trans hi) = L'[j]'(hj.trans hi') :=
                List.getElem_append_left (hj.trans hi')
              rwa [hgj, hget_i]
          rw [hsub]
          exact hL'bound i hi'
        · have hget_end : (L' ++ [u₀.val])[L'.length]'hi = u₀.val := by simp
          let S_idx : Finset ℕ :=
            (Finset.range L'.length).filter fun j ↦
              ∃ hj : j < L'.length, D.Adj (L'[j]'hj) u₀.val
          have hset_eq :
              ({j : ℕ | ∃ hj : j < L'.length,
                  D.Adj ((L' ++ [u₀.val])[j]'(hj.trans hi)) ((L' ++ [u₀.val])[L'.length]'hi)} :
                  Set ℕ) = (S_idx : Set ℕ) := by
            ext j
            simp only [Set.mem_ofPred_eq, Finset.mem_coe, S_idx, Finset.mem_filter,
              Finset.mem_range]
            refine ⟨fun ⟨hj, hadj⟩ ↦ ⟨hj, hj, ?_⟩, fun ⟨_, hj, hadj⟩ ↦ ⟨hj, ?_⟩⟩
            · have hgj : (L' ++ [u₀.val])[j]'(hj.trans hi) = L'[j]'hj :=
                List.getElem_append_left hj
              rwa [hgj, hget_end] at hadj
            · have hgj : (L' ++ [u₀.val])[j]'(hj.trans hi) = L'[j]'hj :=
                List.getElem_append_left hj
              rwa [hgj, hget_end]
          rw [hset_eq, Set.ncard_coe_finset]
          have hcard_le : S_idx.card ≤ DU.inDegree u₀ := by
            rw [inDegree_eq_card_filter]
            refine Finset.card_le_card_of_injOn
              (fun j ↦ if hj : j < L'.length then
                ⟨L'[j]'hj, Finset.mem_erase.mp ((hL'mem _).mp (List.getElem_mem hj)) |>.2⟩
                else u₀) ?_ ?_
            · intro j hj
              obtain ⟨hjlt, _, hadj⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj)
              rw [Finset.mem_range] at hjlt
              simp only [hjlt, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
                true_and, DU, induce_adj]
              exact hadj
            · intro j₁ hj₁ j₂ hj₂ heq
              obtain ⟨hj₁lt, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj₁)
              obtain ⟨hj₂lt, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hj₂)
              rw [Finset.mem_range] at hj₁lt hj₂lt
              simp only [hj₁lt, hj₂lt, ↓reduceDIte, Subtype.mk.injEq] at heq
              exact (List.Nodup.getElem_inj_iff hL'nd).mp heq
          exact hcard_le.trans hu₀_in

/-- **Yang's backward-peeling vertex ordering lemma** (`ncard` form): if a finite digraph `D`
satisfies `∀ v, D.outDegree v ≤ d`, then there exists a linear ordering
`σ : Fin (Fintype.card V) ≃ V` such that every vertex `σ i` has at most `d` in-neighbors `σ j`
with `j < i`. -/
theorem exists_equiv_fin_ncard_inNeighbors_lt_le [Fintype V] (D : Digraph V) {d : ℕ}
    (hout : ∀ v : V, D.outDegree v ≤ d) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V),
        ({j : Fin (Fintype.card V) | j < i ∧ D.Adj (σ j) (σ i)} :
          Set (Fin (Fintype.card V))).ncard ≤ d := by
  classical
  obtain ⟨L, hnd, hmem, hbound⟩ := exists_peeling_list D hout (Fintype.card V) Finset.univ
    Finset.card_univ
  have hlen : L.length = Fintype.card V := by
    rw [← List.toFinset_card_of_nodup hnd]
    congr 1
    ext v
    simpa using hmem v
  let f : Fin (Fintype.card V) → V := fun i ↦ L[i.val]'(hlen.symm ▸ i.isLt)
  have hf_bij : Function.Bijective f := by
    refine ⟨fun a b h ↦ Fin.ext ?_, fun v ↦ ?_⟩
    · exact (List.Nodup.getElem_inj_iff hnd).mp h
    · obtain ⟨k, hk, hkv⟩ := List.mem_iff_getElem.mp ((hmem v).mpr (Finset.mem_univ v))
      exact ⟨⟨k, hlen ▸ hk⟩, hkv⟩
  let σ : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f hf_bij
  refine ⟨σ, fun i ↦ ?_⟩
  have hi_len : i.val < L.length := hlen.symm ▸ i.isLt
  have himg : Fin.val '' {j : Fin (Fintype.card V) | j < i ∧ D.Adj (σ j) (σ i)} ⊆
      {k : ℕ | ∃ hk : k < i.val, D.Adj (L[k]'(hk.trans hi_len)) (L[i.val]'hi_len)} := by
    rintro _ ⟨j, ⟨hjlt, hadj⟩, rfl⟩
    exact ⟨hjlt, hadj⟩
  have hfin_set : ({k : ℕ | ∃ hk : k < i.val,
      D.Adj (L[k]'(hk.trans hi_len)) (L[i.val]'hi_len)} : Set ℕ).Finite :=
    (Finset.range i.val).finite_toSet.subset fun k ⟨hk, _⟩ ↦
      Finset.mem_coe.mpr (Finset.mem_range.mpr hk)
  calc ({j : Fin (Fintype.card V) | j < i ∧ D.Adj (σ j) (σ i)} :
        Set (Fin (Fintype.card V))).ncard
      = (Fin.val '' {j : Fin (Fintype.card V) | j < i ∧ D.Adj (σ j) (σ i)}).ncard :=
          (Set.ncard_image_of_injective _ Fin.val_injective).symm
    _ ≤ ({k : ℕ | ∃ hk : k < i.val,
          D.Adj (L[k]'(hk.trans hi_len)) (L[i.val]'hi_len)} : Set ℕ).ncard :=
          Set.ncard_le_ncard himg hfin_set
    _ ≤ d := hbound i.val hi_len

/-- **Yang's backward-peeling vertex ordering lemma** (`Finset.card` form): if a finite digraph
`D` with decidable adjacency satisfies `∀ v, D.outDegree v ≤ d`, then there exists
`σ : Fin (Fintype.card V) ≃ V` such that
`#{j : Fin (Fintype.card V) | j < i ∧ D.Adj (σ j) (σ i)} ≤ d` for all `i`. -/
theorem exists_equiv_fin_card_inNeighbors_lt_le [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] {d : ℕ} (hout : ∀ v : V, D.outDegree v ≤ d) :
    ∃ σ : Fin (Fintype.card V) ≃ V,
      ∀ i : Fin (Fintype.card V),
        #(Finset.univ.filter fun j : Fin (Fintype.card V) ↦ j < i ∧ D.Adj (σ j) (σ i)) ≤ d := by
  obtain ⟨σ, hσ⟩ := D.exists_equiv_fin_ncard_inNeighbors_lt_le hout
  refine ⟨σ, fun i ↦ ?_⟩
  rw [← Set.ncard_coe_finset]
  convert hσ i using 2
  ext j
  simp

/-- Any orientation of a finite simple graph `G` with maximum outdegree at most `d` and a
backward-peeling ordering with at most `d` earlier in-neighbors induces a `(2 * d)`-degeneracy
ordering of `G`. -/
theorem IsOrientationOf.isDegeneracyOrdering_two_mul_of_outDegree_le [Fintype V]
    {D : Digraph V} {G : SimpleGraph V} (hD : D.IsOrientationOf G) {d : ℕ}
    (hout : ∀ v : V, D.outDegree v ≤ d) {σ : Fin (Fintype.card V) ≃ V}
    (hin : ∀ i : Fin (Fintype.card V),
      ({j : Fin (Fintype.card V) | j < i ∧ D.Adj (σ j) (σ i)} :
        Set (Fin (Fintype.card V))).ncard ≤ d) :
    G.IsDegeneracyOrdering (2 * d) σ := by
  intro i
  let A : Set (Fin (Fintype.card V)) := {j | j < i ∧ D.Adj (σ j) (σ i)}
  let B : Set (Fin (Fintype.card V)) := {j | j < i ∧ D.Adj (σ i) (σ j)}
  have hsub : {j : Fin (Fintype.card V) | j < i ∧ G.Adj (σ j) (σ i)} ⊆ A ∪ B := by
    intro j ⟨hjlt, hadj⟩
    rcases hD.adj_or_adj_of_adj hadj with hji | hij
    · exact Or.inl ⟨hjlt, hji⟩
    · exact Or.inr ⟨hjlt, hij⟩
  have hB_le : B.ncard ≤ d := by
    have hB_eq : B.ncard = (σ '' B).ncard :=
      (Set.ncard_image_of_injective B σ.injective).symm
    have hB_sub : σ '' B ⊆ D.outNeighborSet (σ i) := by
      rintro _ ⟨j, ⟨_, hij⟩, rfl⟩
      exact hij
    rw [hB_eq]
    exact (Set.ncard_le_ncard hB_sub (Set.toFinite _)).trans
      (by rw [← outDegree_def]; exact hout (σ i))
  calc ({j : Fin (Fintype.card V) | j < i ∧ G.Adj (σ j) (σ i)} :
        Set (Fin (Fintype.card V))).ncard
      ≤ (A ∪ B).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ A.ncard + B.ncard := Set.ncard_union_le A B
    _ ≤ d + d := Nat.add_le_add (hin i) hB_le
    _ = 2 * d := (two_mul d).symm

end BackwardPeeling

end Digraph

namespace SimpleGraph

section DegeneracyBridge

variable {V : Type*}

/-- Every finite simple graph `G` with `G.maxAverageDegree ≤ 2 * (d : ℝ)` is `(2 * d)`-degenerate.
-/
theorem isDegenerate_two_mul_of_maxAverageDegree_le [Fintype V] {G : SimpleGraph V} {d : ℕ}
    (hmad : G.maxAverageDegree ≤ 2 * (d : ℝ)) : G.IsDegenerate (2 * d) := by
  obtain ⟨D, hD, hout⟩ :=
    (exists_isOrientationOf_outDegree_le_iff_maxAverageDegree_le G d).mpr hmad
  obtain ⟨σ, hin⟩ := D.exists_equiv_fin_ncard_inNeighbors_lt_le hout
  exact isDegenerate_iff_exists_equiv_fin.mpr
    ⟨Fintype.card V, σ, hD.isDegeneracyOrdering_two_mul_of_outDegree_le hout hin⟩

end DegeneracyBridge

section Witnesses

/-- Positive Hakimi and backward-peeling witness: `⊤ : SimpleGraph (Fin 3)` (`mad = 2`) admits
a cyclic orientation with all outdegrees `≤ 1` and a `2`-degeneracy ordering with `≤ 1` earlier
in-neighbor. -/
theorem exists_isOrientationOf_outDegree_le_one_top_fin_three :
    ∃ D : Digraph (Fin 3), D.IsOrientationOf (⊤ : SimpleGraph (Fin 3)) ∧
      (∀ v : Fin 3, D.outDegree v ≤ 1) ∧
      ∃ σ : Fin 3 ≃ Fin 3,
        ∀ i : Fin 3,
          ({j : Fin 3 | j < i ∧ D.Adj (σ j) (σ i)} : Set (Fin 3)).ncard ≤ 1 := by
  have hmad : (⊤ : SimpleGraph (Fin 3)).maxAverageDegree ≤ 2 * (1 : ℕ) := by
    rw [maxAverageDegree_top, Fintype.card_fin]
    norm_num
  obtain ⟨D, hD, hout⟩ :=
    (exists_isOrientationOf_outDegree_le_iff_maxAverageDegree_le
      (⊤ : SimpleGraph (Fin 3)) 1).mpr hmad
  obtain ⟨σ, hin⟩ := D.exists_equiv_fin_ncard_inNeighbors_lt_le hout
  exact ⟨D, hD, hout, σ, hin⟩

/-- Negative sharpness witness: `⊤ : SimpleGraph (Fin 4)` (`mad = 3 > 2`) admits no orientation
with all outdegrees `≤ 1`. -/
theorem not_exists_isOrientationOf_outDegree_le_one_top_fin_four :
    ¬ ∃ D : Digraph (Fin 4), D.IsOrientationOf (⊤ : SimpleGraph (Fin 4)) ∧
      ∀ v : Fin 4, D.outDegree v ≤ 1 := by
  rw [exists_isOrientationOf_outDegree_le_iff_maxAverageDegree_le, maxAverageDegree_top,
    Fintype.card_fin]
  norm_num

/-- Positive threshold witness on `K_4`: raising the bound to `d = 2` (`mad = 3 ≤ 4`) yields an
orientation of `⊤ : SimpleGraph (Fin 4)` with all outdegrees `≤ 2`. -/
theorem exists_isOrientationOf_outDegree_le_two_top_fin_four :
    ∃ D : Digraph (Fin 4), D.IsOrientationOf (⊤ : SimpleGraph (Fin 4)) ∧
      ∀ v : Fin 4, D.outDegree v ≤ 2 := by
  rw [exists_isOrientationOf_outDegree_le_iff_maxAverageDegree_le, maxAverageDegree_top,
    Fintype.card_fin]
  norm_num

end Witnesses

end SimpleGraph
