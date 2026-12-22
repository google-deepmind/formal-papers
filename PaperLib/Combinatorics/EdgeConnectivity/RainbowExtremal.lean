module

public import PaperLib.Combinatorics.EdgeColoring.Factorization
public import PaperLib.Combinatorics.EdgeConnectivity.RainbowCut

import Mathlib.Tactic.Linarith

/-!
# Extremal Size Bounds for the Rainbow Disconnection Number

This module establishes the extremal edge-count bounds for the rainbow disconnection number
$\mathrm{rd}(G)$ of finite simple graphs (`SimpleGraph V`), building on
`PaperLib.Combinatorics.EdgeConnectivity.RainbowCut`,
`PaperLib.Combinatorics.EdgeConnectivity.Mader`, and the round-robin $1$-factorization in
`PaperLib.Combinatorics.EdgeColoring.Factorization`:

1. **Spanning-tree upper bound**: for any finite connected simple graph `G` on `V`,
   $\mathrm{rd}(G) + |V| \le |E(G)| + 2$, equivalently
   $\mathrm{rd}(G) \le |E(G)| - |V| + 2$.
2. **Minimum size of connected graphs with prescribed $\mathrm{rd}(G)$**: constructs the explicit
   extremal graph `SimpleGraph.minSizeRainbowDisconnectionGraph n k` on `Fin n` (for
   `1 ≤ k ≤ n - 1`), verifies connectedness, size `n + k - 2`, and `rd = k`, and establishes the
   polymorphic `IsLeast` and `sInf` characterizations over any `[Fintype V]` for both
   `rd(G) = k` and `k ≤ rd(G)`.
3. **Universal Mader upper bound**: removes the cardinality guard `k + 1 ≤ |V|` from the Mader
   size bound, proving `G.edgeSet.ncard ≤ (k + 1) * (Fintype.card V - 1) / 2` (and its
   `edgeFinset` counterpart) for every finite simple graph `G` and every `k : ℕ` with
   `G.rainbowDisconnectionNumber ≤ k`.
4. **Cone graphs and maximum size of odd-order connected graphs with prescribed $\mathrm{rd}(G)$**:
   defines `SimpleGraph.coneGraph H : SimpleGraph (Option V)` (adjoining apex `none` adjacent to
   every `some x`), proves connectedness, exact edge count `H.edgeSet.ncard + Fintype.card V`,
   and the upper bound `rd(coneGraph H) ≤ k` whenever `H.lineGraph.Colorable (k - 1)` (`1 ≤ k`).
   Specializing to the union `SimpleGraph.roundRobinPartialGraph m r` of `r` round-robin
   $1$-factors on `Option (ZMod (2 * m + 1))` establishes the exact maximum size
   `(k + 1) * (Fintype.card V - 1) / 2` (in `IsGreatest` and `sSup` form for both `rd(G) = k` and
   `rd(G) ≤ k`) over every finite vertex type `V` of odd cardinality with `1 ≤ k ≤ |V| - 1`.
5. **Non-vacuity and sharpness witnesses**: concrete evaluations on `Fin 4`
   (`minSizeRainbowDisconnectionGraph 4 2` with `rd = 2`, size `4`) and `Fin 5` (odd-order
   maximum-size witness at `n = 5`, `k = 2` with `rd = 2`, size `6`).

## Main declarations

- `SimpleGraph.Connected.rainbowDisconnectionNumber_add_card_le`,
  `SimpleGraph.Connected.rainbowDisconnectionNumber_le_ncard_edgeSet_sub_card_add_two`,
  `SimpleGraph.Connected.rainbowDisconnectionNumber_le_ncard_edgeSet_add_two_sub_card`
- `SimpleGraph.minSizeRainbowDisconnectionGraph`,
  `SimpleGraph.minSizeRainbowDisconnectionGraph_def`,
  `SimpleGraph.minSizeRainbowDisconnectionGraph_adj`,
  `SimpleGraph.connected_minSizeRainbowDisconnectionGraph`,
  `SimpleGraph.ncard_edgeSet_minSizeRainbowDisconnectionGraph`,
  `SimpleGraph.rainbowDisconnectionNumber_minSizeRainbowDisconnectionGraph`,
  `SimpleGraph.exists_connected_rainbowDisconnectionNumber_and_ncard_edgeSet_eq_min`,
  `SimpleGraph.isLeast_ncard_edgeSet_rainbowDisconnectionNumber_eq`,
  `SimpleGraph.sInf_ncard_edgeSet_rainbowDisconnectionNumber_eq`,
  `SimpleGraph.isLeast_ncard_edgeSet_le_rainbowDisconnectionNumber`,
  `SimpleGraph.sInf_ncard_edgeSet_le_rainbowDisconnectionNumber_eq`
- `SimpleGraph.two_mul_card_edgeFinset_le_of_rainbowDisconnectionNumber_le_universal`,
  `SimpleGraph.card_edgeFinset_le_div_two_of_rainbowDisconnectionNumber_le`,
  `SimpleGraph.ncard_edgeSet_le_div_two_of_rainbowDisconnectionNumber_le`
- `SimpleGraph.coneGraph`, `SimpleGraph.coneGraph_def`, `SimpleGraph.coneGraph_adj`,
  `SimpleGraph.coneGraph_adj_none_none`, `SimpleGraph.coneGraph_adj_none_some`,
  `SimpleGraph.coneGraph_adj_some_none`, `SimpleGraph.coneGraph_adj_some_some`,
  `SimpleGraph.connected_coneGraph`, `SimpleGraph.ncard_edgeSet_coneGraph`,
  `SimpleGraph.isKRainbowDisconnectionColorable_coneGraph_of_colorable_lineGraph`,
  `SimpleGraph.rainbowDisconnectionNumber_coneGraph_le_of_colorable_lineGraph`
- `SimpleGraph.roundRobinPartialGraph`, `SimpleGraph.roundRobinPartialGraph_def`,
  `SimpleGraph.roundRobinPartialGraph_adj`,
  `SimpleGraph.isKFactorable_roundRobinPartialGraph`,
  `SimpleGraph.ncard_edgeSet_roundRobinPartialGraph`,
  `SimpleGraph.ncard_edgeSet_coneGraph_roundRobinPartialGraph`,
  `SimpleGraph.rainbowDisconnectionNumber_coneGraph_roundRobinPartialGraph`,
  `SimpleGraph.exists_connected_rainbowDisconnectionNumber_and_ncard_edgeSet_eq_max_of_odd`,
  `SimpleGraph.isGreatest_ncard_edgeSet_rainbowDisconnectionNumber_eq_of_odd`,
  `SimpleGraph.sSup_ncard_edgeSet_rainbowDisconnectionNumber_eq_of_odd`,
  `SimpleGraph.isGreatest_ncard_edgeSet_rainbowDisconnectionNumber_le_of_odd`,
  `SimpleGraph.sSup_ncard_edgeSet_rainbowDisconnectionNumber_le_eq_of_odd`
- `SimpleGraph.witness_minSizeRainbowDisconnectionGraph_four_two`,
  `SimpleGraph.witness_maxSizeRainbowDisconnection_fin_five_two`

## References

* Zhiwei Guo, Haixing Zhao, Hong-Jian Lai, Yaping Mao, *On the regular k-independence number of
  graphs*, arXiv:1505.04867 (2015) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### Spanning-Tree Upper Bound -/

section SpanningTreeBound

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

/-- **Spanning-tree upper bound** (subtraction-free form): for any finite connected simple graph
`G`, `G.rainbowDisconnectionNumber + Fintype.card V ≤ G.edgeSet.ncard + 2`. -/
theorem Connected.rainbowDisconnectionNumber_add_card_le (hG : G.Connected) :
    rainbowDisconnectionNumber G + (Fintype.card V : ℕ∞) ≤ ((G.edgeSet.ncard + 2 : ℕ) : ℕ∞) := by
  obtain ⟨T, hTG, hT⟩ := hG.exists_isTree_le
  have hT_edges : T.edgeSet.ncard + 1 = Fintype.card V := by
    simpa [Nat.card_eq_fintype_card] using hT.ncard_edgeSet_add_one
  have hT_le_G : T.edgeSet ⊆ G.edgeSet := edgeSet_mono hTG
  have hbound : rainbowDisconnectionNumber G ≤
      ((1 + (G.edgeSet \ T.edgeSet).ncard : ℕ) : ℕ∞) := by
    rw [Nat.cast_add, Nat.cast_one]
    exact (rainbowDisconnectionNumber_le_add_ncard_sdiff hTG (Set.toFinite _)).trans
      (add_le_add_left (rainbowDisconnectionNumber_le_one_iff.mpr hT.isAcyclic) _)
  have hsdiff : (G.edgeSet \ T.edgeSet).ncard = G.edgeSet.ncard - T.edgeSet.ncard :=
    Set.ncard_sdiff hT_le_G (Set.toFinite _)
  have hT_card_le : T.edgeSet.ncard ≤ G.edgeSet.ncard :=
    Set.ncard_le_ncard hT_le_G (Set.toFinite _)
  calc
    rainbowDisconnectionNumber G + (Fintype.card V : ℕ∞)
      ≤ ((1 + (G.edgeSet \ T.edgeSet).ncard : ℕ) : ℕ∞) + (Fintype.card V : ℕ∞) :=
        add_le_add_left hbound _
    _ = ((1 + (G.edgeSet \ T.edgeSet).ncard + Fintype.card V : ℕ) : ℕ∞) := by
        rw [← Nat.cast_add]
    _ = ((G.edgeSet.ncard + 2 : ℕ) : ℕ∞) := by
        congr 1; omega

/-- **Spanning-tree upper bound** (`m + 2 - n` form): for any finite connected simple graph `G`,
`G.rainbowDisconnectionNumber ≤ (G.edgeSet.ncard + 2 - Fintype.card V : ℕ)`. -/
theorem Connected.rainbowDisconnectionNumber_le_ncard_edgeSet_add_two_sub_card (hG : G.Connected) :
    rainbowDisconnectionNumber G ≤ ((G.edgeSet.ncard + 2 - Fintype.card V : ℕ) : ℕ∞) := by
  have hne : rainbowDisconnectionNumber G ≠ ⊤ := rainbowDisconnectionNumber_ne_top
  have hle := hG.rainbowDisconnectionNumber_add_card_le
  rw [← ENat.natCast_toNat hne, ← Nat.cast_add, Nat.cast_le] at hle
  rw [← ENat.natCast_toNat hne, Nat.cast_le]
  omega

/-- **Spanning-tree upper bound** (`m - n + 2` form): for any finite connected simple graph `G`,
`G.rainbowDisconnectionNumber ≤ (G.edgeSet.ncard - Fintype.card V + 2 : ℕ)`. -/
theorem Connected.rainbowDisconnectionNumber_le_ncard_edgeSet_sub_card_add_two (hG : G.Connected) :
    rainbowDisconnectionNumber G ≤ ((G.edgeSet.ncard - Fintype.card V + 2 : ℕ) : ℕ∞) := by
  have hle := hG.rainbowDisconnectionNumber_le_ncard_edgeSet_add_two_sub_card
  exact hle.trans (Nat.cast_le.mpr (by omega))

end SpanningTreeBound

/-! ### Minimum Size of Connected Graphs with Prescribed `rd(G)` -/

section MinSize

/-- Explicit connected simple graph on `Fin n` realizing the minimum size `n + k - 2` among
connected graphs of order `n` with rainbow disconnection number `k` (for `1 ≤ k ≤ n - 1`):
- vertices `0` and `1` are adjacent;
- each vertex `i` with `2 ≤ i ≤ k` is adjacent to both `0` and `1`;
- remaining vertices `k + 1, ..., n - 1` form a path attached to `0` (`0 - (k + 1) - ...`).
-/
def minSizeRainbowDisconnectionGraph (n k : ℕ) : SimpleGraph (Fin n) where
  Adj a b :=
    (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨
    (a.val = 0 ∧ 2 ≤ b.val ∧ b.val ≤ k) ∨ (b.val = 0 ∧ 2 ≤ a.val ∧ a.val ≤ k) ∨
    (a.val = 1 ∧ 2 ≤ b.val ∧ b.val ≤ k) ∨ (b.val = 1 ∧ 2 ≤ a.val ∧ a.val ≤ k) ∨
    (a.val = 0 ∧ b.val = k + 1) ∨ (b.val = 0 ∧ a.val = k + 1) ∨
    (k + 1 ≤ a.val ∧ b.val = a.val + 1) ∨ (k + 1 ≤ b.val ∧ a.val = b.val + 1)
  symm := ⟨fun _ _ h ↦ by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ |
      ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h3⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩)))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h1, h2⟩))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2⟩))))))))⟩
  loopless := ⟨fun a h ↦ by omega⟩

/-- Decidable adjacency instance for `SimpleGraph.minSizeRainbowDisconnectionGraph`. -/
instance instDecidableRelMinSizeRainbowDisconnectionGraphAdj (n k : ℕ) :
    DecidableRel (minSizeRainbowDisconnectionGraph n k).Adj := by
  intro a b
  unfold minSizeRainbowDisconnectionGraph
  infer_instance

/-- Definitional expansion of adjacency in `SimpleGraph.minSizeRainbowDisconnectionGraph`. -/
lemma minSizeRainbowDisconnectionGraph_def (n k : ℕ) (a b : Fin n) :
    (minSizeRainbowDisconnectionGraph n k).Adj a b =
      ((a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨
      (a.val = 0 ∧ 2 ≤ b.val ∧ b.val ≤ k) ∨ (b.val = 0 ∧ 2 ≤ a.val ∧ a.val ≤ k) ∨
      (a.val = 1 ∧ 2 ≤ b.val ∧ b.val ≤ k) ∨ (b.val = 1 ∧ 2 ≤ a.val ∧ a.val ≤ k) ∨
      (a.val = 0 ∧ b.val = k + 1) ∨ (b.val = 0 ∧ a.val = k + 1) ∨
      (k + 1 ≤ a.val ∧ b.val = a.val + 1) ∨ (k + 1 ≤ b.val ∧ a.val = b.val + 1)) :=
  rfl

/-- Logical characterization of adjacency in `SimpleGraph.minSizeRainbowDisconnectionGraph`. -/
@[simp, grind =]
theorem minSizeRainbowDisconnectionGraph_adj (n k : ℕ) (a b : Fin n) :
    (minSizeRainbowDisconnectionGraph n k).Adj a b ↔
      (a.val = 0 ∧ b.val = 1) ∨ (a.val = 1 ∧ b.val = 0) ∨
      (a.val = 0 ∧ 2 ≤ b.val ∧ b.val ≤ k) ∨ (b.val = 0 ∧ 2 ≤ a.val ∧ a.val ≤ k) ∨
      (a.val = 1 ∧ 2 ≤ b.val ∧ b.val ≤ k) ∨ (b.val = 1 ∧ 2 ≤ a.val ∧ a.val ≤ k) ∨
      (a.val = 0 ∧ b.val = k + 1) ∨ (b.val = 0 ∧ a.val = k + 1) ∨
      (k + 1 ≤ a.val ∧ b.val = a.val + 1) ∨ (k + 1 ≤ b.val ∧ a.val = b.val + 1) :=
  Iff.rfl

private theorem minSizeRainbowDisconnectionGraph_reachable_zero {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) (v : Fin n) :
    (minSizeRainbowDisconnectionGraph n k).Reachable ⟨0, by omega⟩ v := by
  rcases v with ⟨m, hm⟩
  induction m with
  | zero => exact Reachable.rfl
  | succ m ih =>
    by_cases hm0 : m = 0
    · subst hm0
      exact Adj.reachable (by simp)
    · by_cases hmk : m + 1 ≤ k
      · exact Adj.reachable (by simp; omega)
      · by_cases hmk1 : m + 1 = k + 1
        · exact Adj.reachable (by simp [hmk1])
        · have hprev : (minSizeRainbowDisconnectionGraph n k).Reachable ⟨0, by omega⟩
              ⟨m, by omega⟩ := ih (by omega)
          have hstep : (minSizeRainbowDisconnectionGraph n k).Adj ⟨m, by omega⟩ ⟨m + 1, hm⟩ := by
            simp; omega
          exact hprev.trans hstep.reachable

/-- For `1 ≤ k ≤ n - 1`, `minSizeRainbowDisconnectionGraph n k` is connected. -/
theorem connected_minSizeRainbowDisconnectionGraph {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (minSizeRainbowDisconnectionGraph n k).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun u v ↦ ?_⟩
  exact (minSizeRainbowDisconnectionGraph_reachable_zero hk1 hkn u).symm.trans
    (minSizeRainbowDisconnectionGraph_reachable_zero hk1 hkn v)

private theorem card_edgeFinset_minSizeRainbowDisconnectionGraph {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    #(minSizeRainbowDisconnectionGraph n k).edgeFinset = n + k - 2 := by
  let G := minSizeRainbowDisconnectionGraph n k
  change #G.edgeFinset = n + k - 2
  let d : ℕ → ℕ := fun i ↦
    if i = 0 then k + if k + 1 < n then 1 else 0
    else if i = 1 then k
    else if i ≤ k then 2
    else if i + 1 < n then 2 else 1
  have hdeg : ∀ a : Fin n, G.degree a = d a.val := by
    intro a
    rw [← G.card_neighborFinset_eq_degree]
    by_cases h0 : a.val = 0
    · simp only [d, h0, ↓reduceIte]
      have hset : G.neighborFinset a =
          Finset.univ.filter fun b : Fin n ↦ 1 ≤ b.val ∧ b.val ≤ k + 1 := by
        ext b
        simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, G,
          minSizeRainbowDisconnectionGraph_adj, h0]
        omega
      rw [hset]
      let m0 : ℕ := k + if k + 1 < n then 1 else 0
      have hm0 : ∀ i : Fin m0, i.val + 1 < n := fun i ↦ by
        have hi := i.isLt
        dsimp only [m0] at hi
        split_ifs at hi <;> omega
      have hbij : #(Finset.univ.filter fun b : Fin n ↦ 1 ≤ b.val ∧ b.val ≤ k + 1) =
          #(Finset.univ : Finset (Fin m0)) := by
        symm
        refine Finset.card_bij (fun i _ ↦ (⟨i.val + 1, hm0 i⟩ : Fin n)) ?_ ?_ ?_
        · intro i _
          have hi := i.isLt
          dsimp only [m0] at hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs at hi <;> omega
        · intro i₁ _ i₂ _ heq
          exact Fin.ext (by have := congrArg Fin.val heq; simp only at this; omega)
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hlt : b.val - 1 < m0 := by
            dsimp only [m0]
            split_ifs <;> omega
          exact ⟨⟨b.val - 1, hlt⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩
      rw [hbij, Finset.card_univ, Fintype.card_fin]
    · by_cases h1 : a.val = 1
      · simp only [d, h0, ↓reduceIte]
        simp only [h1, ↓reduceIte]
        have hset : G.neighborFinset a =
            Finset.univ.filter fun b : Fin n ↦ b.val = 0 ∨ (2 ≤ b.val ∧ b.val ≤ k) := by
          ext b
          simp only [mem_neighborFinset, Finset.mem_filter, Finset.mem_univ, true_and, G,
            minSizeRainbowDisconnectionGraph_adj, h1]
          omega
        rw [hset]
        have hbij : #(Finset.univ.filter fun b : Fin n ↦ b.val = 0 ∨ (2 ≤ b.val ∧ b.val ≤ k)) =
            #(Finset.univ : Finset (Fin k)) := by
          symm
          refine Finset.card_bij
            (fun (i : Fin k) _ ↦ ⟨if i.val = 0 then 0 else i.val + 1, by split_ifs <;> omega⟩)
            ?_ ?_ ?_
          · intro i _
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            split_ifs <;> omega
          · intro i₁ _ i₂ _ heq
            have hval := congrArg Fin.val heq
            dsimp only at hval
            split_ifs at hval <;> exact Fin.ext (by omega)
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            rcases hb with hb0 | ⟨hb2, hbk⟩
            · exact ⟨⟨0, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [hb0])⟩
            · exact ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _,
                Fin.ext (by simp [show b.val - 1 ≠ 0 by omega]; omega)⟩
        rw [hbij, Finset.card_univ, Fintype.card_fin]
      · by_cases hak : a.val ≤ k
        · simp only [d, h0, h1, hak, ↓reduceIte]
          have hset : G.neighborFinset a = {⟨0, by omega⟩, ⟨1, by omega⟩} := by
            ext b
            simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, G,
              minSizeRainbowDisconnectionGraph_adj]
            omega
          have hne01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
            intro heq; have hval : (0 : ℕ) = 1 := congrArg Fin.val heq; omega
          rw [hset, Finset.card_pair hne01]
        · simp only [d, h0, h1, hak, ↓reduceIte]
          let prevVal : ℕ := if a.val = k + 1 then 0 else a.val - 1
          have hprev_lt : prevVal < n := by dsimp only [prevVal]; split_ifs <;> omega
          let prev : Fin n := ⟨prevVal, hprev_lt⟩
          by_cases hlt : a.val + 1 < n
          · simp only [hlt, ↓reduceIte]
            let next : Fin n := ⟨a.val + 1, hlt⟩
            have hne : prev ≠ next := by
              intro heq
              have hval : prevVal = a.val + 1 := congrArg Fin.val heq
              dsimp only [prevVal] at hval
              split_ifs at hval; omega
            have hset : G.neighborFinset a = {prev, next} := by
              ext b
              simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
                G, minSizeRainbowDisconnectionGraph_adj, prev, next, prevVal]
              split_ifs <;> omega
            rw [hset, Finset.card_pair hne]
          · simp only [hlt, ↓reduceIte]
            have hset : G.neighborFinset a = {prev} := by
              ext b
              simp only [mem_neighborFinset, Finset.mem_singleton, Fin.ext_iff, G,
                minSizeRainbowDisconnectionGraph_adj, prev, prevVal]
              split_ifs <;> omega
            rw [hset, Finset.card_singleton]
  have hsum : ∑ a : Fin n, G.degree a = 2 * (n + k - 2) := by
    rw [Finset.sum_congr rfl fun a _ ↦ hdeg a, Fin.sum_univ_eq_sum_range d]
    have hsplit :
        ∀ m : ℕ, m ≤ n →
          ∑ i ∈ Finset.range m, d i =
            if m = 0 then 0
            else if m = 1 then k + if k + 1 < n then 1 else 0
            else if m < n then 2 * k + (if k + 1 < n then 1 else 0) + 2 * (m - 2)
            else 2 * (n + k - 2) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        rw [Finset.sum_range_succ, ih (by omega)]
        dsimp only [d]
        by_cases hm0 : m = 0
        · subst hm0; simp
        · by_cases hm1 : m = 1
          · subst hm1
            simp only [one_ne_zero, ↓reduceIte, Nat.add_eq_zero_iff, false_and,
              Nat.reduceEqDiff, Nat.sub_self, mul_zero, add_zero]
            split_ifs <;> omega
          · by_cases hmn : m + 1 < n
            · simp only [hm0, hm1, show m < n by omega, hmn, Nat.succ_ne_zero,
                show m + 1 ≠ 1 by omega, ↓reduceIte]
              split_ifs <;> omega
            · simp only [hm0, hm1, show m < n by omega, hmn, Nat.succ_ne_zero,
                show m + 1 ≠ 1 by omega, ↓reduceIte]
              split_ifs <;> omega
    rw [hsplit n le_rfl]
    split_ifs <;> omega
  have hhand := G.sum_degrees_eq_twice_card_edges
  omega

/-- For `1 ≤ k ≤ n - 1`, `minSizeRainbowDisconnectionGraph n k` has exact edge count `n + k - 2`. -/
theorem ncard_edgeSet_minSizeRainbowDisconnectionGraph {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (minSizeRainbowDisconnectionGraph n k).edgeSet.ncard = n + k - 2 := by
  rw [← (minSizeRainbowDisconnectionGraph n k).coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_minSizeRainbowDisconnectionGraph hk1 hkn

private theorem isEdgeReachable_zero_one_minSizeRainbowDisconnectionGraph {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    (minSizeRainbowDisconnectionGraph n k).IsEdgeReachable k ⟨0, by omega⟩ ⟨1, by omega⟩ := by
  let G := minSizeRainbowDisconnectionGraph n k
  let u : Fin n := ⟨0, by omega⟩
  let v : Fin n := ⟨1, by omega⟩
  intro F hF
  let bad : Fin k → Set (Sym2 (Fin n)) := fun i ↦
    if i.val = 0 then {s(u, v)}
    else {s(u, ⟨i.val + 1, by omega⟩), s(⟨i.val + 1, by omega⟩, v)}
  by_cases hex : ∃ i : Fin k, Disjoint F (bad i)
  · obtain ⟨i, hi⟩ := hex
    by_cases hi0 : i.val = 0
    · have hadj : (G.deleteEdges F).Adj u v := by
        rw [deleteEdges_adj]
        refine ⟨by simp [G, u, v], fun hmem ↦ ?_⟩
        exact Set.disjoint_left.mp hi hmem (by simp [bad, hi0])
      exact hadj.reachable
    · let w : Fin n := ⟨i.val + 1, by omega⟩
      have huw : (G.deleteEdges F).Adj u w := by
        rw [deleteEdges_adj]
        refine ⟨by simp [G, u, w]; omega, fun hmem ↦ ?_⟩
        exact Set.disjoint_left.mp hi hmem (by simp [bad, hi0, w])
      have hwv : (G.deleteEdges F).Adj w v := by
        rw [deleteEdges_adj]
        refine ⟨by simp [G, w, v]; omega, fun hmem ↦ ?_⟩
        exact Set.disjoint_left.mp hi hmem (by simp [bad, hi0, w])
      exact huw.reachable.trans hwv.reachable
  · exfalso
    push Not at hex
    have hmem : ∀ i : Fin k, ∃ e : Sym2 (Fin n), e ∈ F ∧ e ∈ bad i := fun i ↦
      Set.not_disjoint_iff.mp (hex i)
    let pick : Fin k → Sym2 (Fin n) := fun i ↦ (hmem i).choose
    have hpick_F : ∀ i : Fin k, pick i ∈ F := fun i ↦ (hmem i).choose_spec.1
    have hpick_bad : ∀ i : Fin k, pick i ∈ bad i := fun i ↦ (hmem i).choose_spec.2
    have hinj : Function.Injective pick := by
      intro i j hij
      have hi := hpick_bad i
      have hj := hij ▸ hpick_bad j
      by_cases hi0 : i.val = 0 <;> by_cases hj0 : j.val = 0
      · exact Fin.ext (by omega)
      · simp only [bad, hi0, hj0, ↓reduceIte, Set.mem_singleton_iff, Set.mem_insert_iff] at hi hj
        rw [hi] at hj
        rcases hj with h | h <;>
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          · have hv1 := congrArg Fin.val h1
            have hv2 := congrArg Fin.val h2
            simp only [u, v] at hv1 hv2
            omega
      · simp only [bad, hi0, hj0, ↓reduceIte, Set.mem_singleton_iff, Set.mem_insert_iff] at hi hj
        rw [hj] at hi
        rcases hi with h | h <;>
        · rw [Sym2.eq_iff] at h
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          · have hv1 := congrArg Fin.val h1
            have hv2 := congrArg Fin.val h2
            simp only [u, v] at hv1 hv2
            omega
      · simp only [bad, hi0, hj0, ↓reduceIte, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
        have heq_set : (pick i = s(u, ⟨i.val + 1, by omega⟩) ∨
            pick i = s(⟨i.val + 1, by omega⟩, v)) ∧
            (pick i = s(u, ⟨j.val + 1, by omega⟩) ∨
            pick i = s(⟨j.val + 1, by omega⟩, v)) := ⟨hi, hj⟩
        rcases heq_set with ⟨h1 | h1, h2 | h2⟩ <;>
        · have heq := h1.symm.trans h2
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
          · have hva := congrArg Fin.val ha
            have hvb := congrArg Fin.val hb
            simp only [u, v] at hva hvb
            exact Fin.ext (by omega)
    have hcard : (k : ℕ∞) ≤ F.encard := by
      have hsub : Set.range pick ⊆ F := Set.range_subset_iff.mpr hpick_F
      calc
        (k : ℕ∞) = (Set.univ : Set (Fin k)).encard := by simp
        _ = (pick '' Set.univ).encard := (hinj.encard_image Set.univ).symm
        _ = (Set.range pick).encard := by rw [Set.image_univ]
        _ ≤ F.encard := Set.encard_mono hsub
    exact not_le_of_gt hF hcard

/-- For `1 ≤ k ≤ n - 1`, `minSizeRainbowDisconnectionGraph n k` has rainbow disconnection number
equal to `k`. -/
theorem rainbowDisconnectionNumber_minSizeRainbowDisconnectionGraph {n k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    rainbowDisconnectionNumber (minSizeRainbowDisconnectionGraph n k) = k := by
  refine le_antisymm ?_ ?_
  · have hconn := connected_minSizeRainbowDisconnectionGraph hk1 hkn
    have hup := hconn.rainbowDisconnectionNumber_le_ncard_edgeSet_add_two_sub_card
    rw [ncard_edgeSet_minSizeRainbowDisconnectionGraph hk1 hkn, Fintype.card_fin] at hup
    have heq : n + k - 2 + 2 - n = k := by omega
    rwa [heq] at hup
  · have hreach := isEdgeReachable_zero_one_minSizeRainbowDisconnectionGraph hk1 hkn
    have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have hval : (0 : ℕ) = 1 := congrArg Fin.val h; omega
    calc
      (k : ℕ∞) ≤ (minSizeRainbowDisconnectionGraph n k).edgeReachability
          ⟨0, by omega⟩ ⟨1, by omega⟩ := isEdgeReachable_iff_le_edgeReachability.mp hreach
      _ ≤ (minSizeRainbowDisconnectionGraph n k).upperEdgeConnectivity :=
        edgeReachability_le_upperEdgeConnectivity hne
      _ ≤ rainbowDisconnectionNumber (minSizeRainbowDisconnectionGraph n k) :=
        upperEdgeConnectivity_le_rainbowDisconnectionNumber _

/-- On any finite vertex type `V` and integer `1 ≤ k ≤ Fintype.card V - 1`, there exists a
connected simple graph `G` on `V` with `rd(G) = k` and `G.edgeSet.ncard = Fintype.card V + k - 2`.
-/
theorem exists_connected_rainbowDisconnectionNumber_and_ncard_edgeSet_eq_min
    {V : Type*} [Fintype V] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    ∃ G : SimpleGraph V,
      G.Connected ∧ rainbowDisconnectionNumber G = (k : ℕ∞) ∧
        G.edgeSet.ncard = Fintype.card V + k - 2 := by
  classical
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let G₀ := minSizeRainbowDisconnectionGraph (Fintype.card V) k
  let G : SimpleGraph V := G₀.comap e
  let iso : G ≃g G₀ := Iso.comap e G₀
  refine ⟨G, iso.connected_iff.mpr (connected_minSizeRainbowDisconnectionGraph hk1 hkn), ?_, ?_⟩
  · rw [Iso.rainbowDisconnectionNumber_eq iso]
    exact rainbowDisconnectionNumber_minSizeRainbowDisconnectionGraph hk1 hkn
  · rw [← G.coe_edgeFinset, Set.ncard_coe_finset, iso.card_edgeFinset_eq,
      card_edgeFinset_minSizeRainbowDisconnectionGraph hk1 hkn]

/-- Minimum size of a connected graph on `V` with `rd(G) = k` (`1 ≤ k ≤ |V| - 1`) is
`Fintype.card V + k - 2` (`IsLeast` formulation). -/
theorem isLeast_ncard_edgeSet_rainbowDisconnectionNumber_eq
    {V : Type*} [Fintype V] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    IsLeast
      {m : ℕ | ∃ G : SimpleGraph V, G.Connected ∧ rainbowDisconnectionNumber G = (k : ℕ∞) ∧
        G.edgeSet.ncard = m}
      (Fintype.card V + k - 2) := by
  refine ⟨exists_connected_rainbowDisconnectionNumber_and_ncard_edgeSet_eq_min hk1 hkn, ?_⟩
  rintro m ⟨G, hGconn, hGrd, rfl⟩
  exact Connected.card_add_sub_two_le_ncard_edgeSet_of_le_rainbowDisconnectionNumber hGconn
    hGrd.symm.le

/-- Minimum size of a connected graph on `V` with `rd(G) = k` (`1 ≤ k ≤ |V| - 1`) equals
`Fintype.card V + k - 2` (`sInf` formulation). -/
theorem sInf_ncard_edgeSet_rainbowDisconnectionNumber_eq
    {V : Type*} [Fintype V] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    sInf
      {m : ℕ | ∃ G : SimpleGraph V, G.Connected ∧ rainbowDisconnectionNumber G = (k : ℕ∞) ∧
        G.edgeSet.ncard = m} =
      Fintype.card V + k - 2 :=
  (isLeast_ncard_edgeSet_rainbowDisconnectionNumber_eq hk1 hkn).csInf_eq

/-- Minimum size of a connected graph on `V` with `k ≤ rd(G)` (`1 ≤ k ≤ |V| - 1`) is
`Fintype.card V + k - 2` (`IsLeast` formulation). -/
theorem isLeast_ncard_edgeSet_le_rainbowDisconnectionNumber
    {V : Type*} [Fintype V] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    IsLeast
      {m : ℕ | ∃ G : SimpleGraph V, G.Connected ∧ (k : ℕ∞) ≤ rainbowDisconnectionNumber G ∧
        G.edgeSet.ncard = m}
      (Fintype.card V + k - 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hGconn, hGrd, hGm⟩ :=
      exists_connected_rainbowDisconnectionNumber_and_ncard_edgeSet_eq_min (V := V) hk1 hkn
    exact ⟨G, hGconn, hGrd.symm.le, hGm⟩
  · rintro m ⟨G, hGconn, hGrd, rfl⟩
    exact Connected.card_add_sub_two_le_ncard_edgeSet_of_le_rainbowDisconnectionNumber hGconn hGrd

/-- Minimum size of a connected graph on `V` with `k ≤ rd(G)` (`1 ≤ k ≤ |V| - 1`) equals
`Fintype.card V + k - 2` (`sInf` formulation). -/
theorem sInf_ncard_edgeSet_le_rainbowDisconnectionNumber_eq
    {V : Type*} [Fintype V] {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    sInf
      {m : ℕ | ∃ G : SimpleGraph V, G.Connected ∧ (k : ℕ∞) ≤ rainbowDisconnectionNumber G ∧
        G.edgeSet.ncard = m} =
      Fintype.card V + k - 2 :=
  (isLeast_ncard_edgeSet_le_rainbowDisconnectionNumber hk1 hkn).csInf_eq

end MinSize

/-! ### Universal Mader Upper Bound -/

section UniversalMaderBound

variable {V : Type*} [Fintype V]

/-- **Universal Mader edge-count bound** (doubled `edgeFinset` form, without cardinality guard):
for every finite simple graph `G` and every `k : ℕ` with `G.rainbowDisconnectionNumber ≤ k`,
`2 * #G.edgeFinset ≤ (k + 1) * (Fintype.card V - 1)`. -/
theorem two_mul_card_edgeFinset_le_of_rainbowDisconnectionNumber_le_universal
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : rainbowDisconnectionNumber G ≤ k) :
    2 * #G.edgeFinset ≤ (k + 1) * (Fintype.card V - 1) := by
  by_cases hn : k + 1 ≤ Fintype.card V
  · exact two_mul_card_edgeFinset_le_of_rainbowDisconnectionNumber_le G hn hk
  · rw [← G.sum_degrees_eq_twice_card_edges]
    calc
      ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
        Finset.sum_le_sum fun v _ ↦ Nat.le_sub_one_of_lt (G.degree_lt_card_verts v)
      _ = Fintype.card V * (Fintype.card V - 1) := by simp
      _ ≤ (k + 1) * (Fintype.card V - 1) := Nat.mul_le_mul_right _ (by omega)

/-- **Universal Mader upper bound** (`edgeFinset` form): for every finite simple graph `G` and
every `k : ℕ` with `G.rainbowDisconnectionNumber ≤ k`,
`#G.edgeFinset ≤ (k + 1) * (Fintype.card V - 1) / 2`. -/
theorem card_edgeFinset_le_div_two_of_rainbowDisconnectionNumber_le
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : rainbowDisconnectionNumber G ≤ k) :
    #G.edgeFinset ≤ (k + 1) * (Fintype.card V - 1) / 2 := by
  have h2 := two_mul_card_edgeFinset_le_of_rainbowDisconnectionNumber_le_universal G hk
  omega

/-- **Universal Mader upper bound** (`Set.ncard` form): for every finite simple graph `G` and every
`k : ℕ` with `G.rainbowDisconnectionNumber ≤ k`,
`G.edgeSet.ncard ≤ (k + 1) * (Fintype.card V - 1) / 2`. -/
theorem ncard_edgeSet_le_div_two_of_rainbowDisconnectionNumber_le
    (G : SimpleGraph V) {k : ℕ} (hk : rainbowDisconnectionNumber G ≤ k) :
    G.edgeSet.ncard ≤ (k + 1) * (Fintype.card V - 1) / 2 := by
  classical
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact card_edgeFinset_le_div_two_of_rainbowDisconnectionNumber_le G hk

end UniversalMaderBound

/-! ### Cone Graphs and Odd-Order Maximum-Size Extremal Graphs -/

section ConeGraph

variable {V : Type*}

/-- The **cone graph** (join with a single apex vertex `none`) of a simple graph `H : SimpleGraph V`
on `Option V`: `none` is adjacent to every `some x`, and `some x` is adjacent to `some y` iff
`H.Adj x y`. -/
def coneGraph (H : SimpleGraph V) : SimpleGraph (Option V) where
  Adj u v :=
    match u, v with
    | none, none => False
    | none, some _ => True
    | some _, none => True
    | some x, some y => H.Adj x y
  symm := ⟨fun u v h ↦ by
    cases u <;> cases v
    · exact h
    · trivial
    · trivial
    · exact h.symm⟩
  loopless := ⟨fun u ↦ by
    cases u with
    | none => exact id
    | some x => exact H.loopless.irrefl x⟩

/-- Decidable adjacency instance for `SimpleGraph.coneGraph`. -/
instance instDecidableRelConeGraphAdj (H : SimpleGraph V) [DecidableRel H.Adj] :
    DecidableRel (coneGraph H).Adj := by
  intro u v
  cases u <;> cases v <;> unfold coneGraph <;> dsimp <;> infer_instance

/-- Definitional expansion of adjacency in `SimpleGraph.coneGraph`. -/
lemma coneGraph_def (H : SimpleGraph V) (u v : Option V) :
    (coneGraph H).Adj u v =
      match u, v with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some x, some y => H.Adj x y :=
  rfl

/-- Logical characterization of adjacency in `SimpleGraph.coneGraph`. -/
theorem coneGraph_adj (H : SimpleGraph V) (u v : Option V) :
    (coneGraph H).Adj u v ↔
      match u, v with
      | none, none => False
      | none, some _ => True
      | some _, none => True
      | some x, some y => H.Adj x y :=
  Iff.rfl

theorem coneGraph_adj_none_none (H : SimpleGraph V) : ¬ (coneGraph H).Adj none none :=
  id

@[simp]
theorem coneGraph_adj_none_some (H : SimpleGraph V) (x : V) : (coneGraph H).Adj none (some x) :=
  trivial

@[simp]
theorem coneGraph_adj_some_none (H : SimpleGraph V) (x : V) : (coneGraph H).Adj (some x) none :=
  trivial

@[simp, grind =]
theorem coneGraph_adj_some_some (H : SimpleGraph V) (x y : V) :
    (coneGraph H).Adj (some x) (some y) ↔ H.Adj x y :=
  Iff.rfl

/-- Every cone graph `coneGraph H` is connected (every vertex is equal or adjacent to `none`). -/
theorem connected_coneGraph (H : SimpleGraph V) : (coneGraph H).Connected := by
  have : Nonempty (Option V) := ⟨none⟩
  refine ⟨fun u v ↦ ?_⟩
  have hto : ∀ w : Option V, (coneGraph H).Reachable none w := fun w ↦ by
    cases w with
    | none => exact Reachable.rfl
    | some x => exact (coneGraph_adj_none_some H x).reachable
  exact (hto u).symm.trans (hto v)

/-- The cone over `H` has `H.edgeSet.ncard + Fintype.card V` edges. -/
theorem ncard_edgeSet_coneGraph [Fintype V] (H : SimpleGraph V) :
    (coneGraph H).edgeSet.ncard = H.edgeSet.ncard + Fintype.card V := by
  classical
  let apexEdges : Set (Sym2 (Option V)) := (fun x : V ↦ s((none : Option V), some x)) '' Set.univ
  let baseEdges : Set (Sym2 (Option V)) := Sym2.map (Option.some : V → Option V) '' H.edgeSet
  have hunion : (coneGraph H).edgeSet = baseEdges ∪ apexEdges := by
    ext e
    induction e using Sym2.ind with | _ u v =>
      simp only [mem_edgeSet, Set.mem_union, Set.mem_image, Set.mem_univ, true_and,
        baseEdges, apexEdges]
      cases u <;> cases v
      · simp only [coneGraph_adj_none_none, false_iff, not_or, not_exists, not_and]
        refine ⟨fun e' _ heq ↦ ?_, fun z heq ↦ ?_⟩
        · induction e' using Sym2.ind with | _ a b =>
            simp only [Sym2.map_mk, Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
        · simp only [Sym2.eq_iff] at heq
          rcases heq with ⟨_, h⟩ | ⟨_, h⟩ <;> cases h
      · rename_i y
        constructor
        · intro _; exact Or.inr ⟨y, rfl⟩
        · intro _; trivial
      · rename_i x
        constructor
        · intro _; exact Or.inr ⟨x, Sym2.eq_swap⟩
        · intro _; trivial
      · rename_i x y
        simp only [coneGraph_adj_some_some]
        constructor
        · intro hxy
          exact Or.inl ⟨s(x, y), hxy, rfl⟩
        · rintro (⟨e', he', heq⟩ | ⟨z, heq⟩)
          · induction e' using Sym2.ind with | _ a b =>
              simp only [Sym2.map_mk, Sym2.eq_iff, Option.some.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact he'
              · exact he'.symm
          · simp only [Sym2.eq_iff] at heq
            rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hdisj : Disjoint baseEdges apexEdges := by
    rw [Set.disjoint_left]
    rintro _ ⟨e', _, rfl⟩ ⟨z, _, heq⟩
    induction e' using Sym2.ind with | _ a b =>
      simp only [Sym2.map_mk, Sym2.eq_iff] at heq
      rcases heq with ⟨h, _⟩ | ⟨h, _⟩ <;> cases h
  have hbase : baseEdges.ncard = H.edgeSet.ncard :=
    Set.ncard_image_of_injective H.edgeSet (Sym2.map.injective (Option.some_injective V))
  have hapex : apexEdges.ncard = Fintype.card V := by
    have hinj : Function.Injective (fun x : V ↦ s((none : Option V), some x)) := by
      intro x y h
      simp only [Sym2.eq_iff, Option.some.injEq] at h
      rcases h with ⟨_, hxy⟩ | ⟨h1, _⟩
      · exact hxy
      · cases h1
    rw [Set.ncard_image_of_injective Set.univ hinj, Set.ncard_univ, Nat.card_eq_fintype_card]
  rw [hunion, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hbase, hapex]

/-- If `H.lineGraph` is `r`-colorable, then `coneGraph H` is `(r + 1)`-rainbow-disconnection-
colorable (using the `r` proper colors on `H` and one fresh color on all cone edges). -/
theorem isKRainbowDisconnectionColorable_coneGraph_of_colorable_lineGraph
    (H : SimpleGraph V) {r : ℕ} (hcol : H.lineGraph.Colorable r) :
    IsKRainbowDisconnectionColorable (coneGraph H) (r + 1) := by
  obtain ⟨c₀, hc₀⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp hcol
  let f : ∀ u v : Option V, (coneGraph H).Adj u v → Fin (r + 1) := fun u v huv ↦
    match u, v, huv with
    | none, none, huv => False.elim huv
    | none, some _, _ => Fin.last r
    | some _, none, _ => Fin.last r
    | some x, some y, huv => Fin.castSucc (c₀ ⟨s(x, y), huv⟩)
  have hf_symm : ∀ (u v : Option V) (huv : (coneGraph H).Adj u v), f v u huv.symm = f u v huv := by
    intro u v huv
    cases u <;> cases v
    · exact False.elim huv
    · rfl
    · rfl
    · exact congrArg Fin.castSucc (congrArg c₀ (Subtype.ext Sym2.eq_swap))
  refine ⟨EdgeLabeling.mk f hf_symm,
    isRainbowDisconnectionColoring_of_forall_ne_isRainbowSet_incidenceSet (none : Option V)
      fun u hu ↦ ?_⟩
  cases u with
  | none => exact absurd rfl hu
  | some x =>
    rw [isProperEdgeColoring_iff_forall_adj] at hc₀
    rintro ⟨e₁, he₁⟩ h₁ ⟨e₂, he₂⟩ h₂ hcol'
    obtain ⟨v₁, rfl⟩ := Sym2.mem_iff_exists.mp h₁.2
    obtain ⟨v₂, rfl⟩ := Sym2.mem_iff_exists.mp h₂.2
    have hcol'' : f (some x) v₁ he₁ = f (some x) v₂ he₂ := hcol'
    cases v₁ <;> cases v₂
    · rfl
    · exact False.elim (Fin.castSucc_ne_last _ hcol''.symm)
    · exact False.elim (Fin.castSucc_ne_last _ hcol'')
    · rename_i y₁ y₂
      have hy : y₁ = y₂ := hc₀ x y₁ y₂ he₁ he₂ (Fin.castSucc_injective r hcol'')
      subst hy
      rfl

/-- If `1 ≤ k` and `H.lineGraph.Colorable (k - 1)`, then
`(coneGraph H).rainbowDisconnectionNumber ≤ k`. -/
theorem rainbowDisconnectionNumber_coneGraph_le_of_colorable_lineGraph
    (H : SimpleGraph V) {k : ℕ} (hk : 1 ≤ k) (hcol : H.lineGraph.Colorable (k - 1)) :
    rainbowDisconnectionNumber (coneGraph H) ≤ k := by
  have hcol' := isKRainbowDisconnectionColorable_coneGraph_of_colorable_lineGraph H hcol
  have hk_eq : k - 1 + 1 = k := by omega
  rw [hk_eq] at hcol'
  exact hcol'.rainbowDisconnectionNumber_le

end ConeGraph

section OddOrderMaxSize

/-- The union of the first `r` round-robin `1`-factors on `Option (ZMod (2 * m + 1))` (for
`r ≤ 2 * m + 1`), producing an `r`-regular `1`-factorable graph on `2 * m + 2` vertices. -/
def roundRobinPartialGraph (m r : ℕ) (hr : r ≤ 2 * m + 1) :
    SimpleGraph (Option (ZMod (2 * m + 1))) :=
  ⨆ i : Fin r, roundRobinFactor m (ZMod.finEquiv (2 * m + 1) (Fin.castLE hr i))

/-- Definitional expansion of `SimpleGraph.roundRobinPartialGraph`. -/
lemma roundRobinPartialGraph_def (m r : ℕ) (hr : r ≤ 2 * m + 1) :
    roundRobinPartialGraph m r hr =
      ⨆ i : Fin r, roundRobinFactor m (ZMod.finEquiv (2 * m + 1) (Fin.castLE hr i)) :=
  rfl

/-- Adjacency characterization of `SimpleGraph.roundRobinPartialGraph`. -/
@[simp, grind =]
theorem roundRobinPartialGraph_adj (m r : ℕ) (hr : r ≤ 2 * m + 1)
    (u v : Option (ZMod (2 * m + 1))) :
    (roundRobinPartialGraph m r hr).Adj u v ↔
      ∃ i : Fin r, roundRobinPartner m (ZMod.finEquiv (2 * m + 1) (Fin.castLE hr i)) u = v := by
  rw [roundRobinPartialGraph_def, iSup_adj]
  simp only [roundRobinFactor_adj]

/-- `roundRobinPartialGraph m r hr` admits a `(1, r)`-factorization into the first `r`
round-robin `1`-factors. -/
theorem isKFactorable_roundRobinPartialGraph (m r : ℕ) (hr : r ≤ 2 * m + 1) :
    (roundRobinPartialGraph m r hr).IsKFactorable 1 r := by
  have htop := isKFactorization_top_option_zmod_fin m
  refine ⟨fun i : Fin r ↦ roundRobinFactor m (ZMod.finEquiv (2 * m + 1) (Fin.castLE hr i)),
    ?_, ?_, rfl⟩
  · intro i
    refine ⟨le_iSup (fun j : Fin r ↦
      roundRobinFactor m (ZMod.finEquiv (2 * m + 1) (Fin.castLE hr j))) i, ?_⟩
    exact (htop.isKFactor (Fin.castLE hr i)).encard_neighborSet
  · intro i j hij
    exact htop.pairwise_disjoint (Fin.castLE_injective hr |>.ne hij)

/-- `roundRobinPartialGraph m r hr` has exact edge count `r * (m + 1)`. -/
theorem ncard_edgeSet_roundRobinPartialGraph (m r : ℕ) (hr : r ≤ 2 * m + 1) :
    (roundRobinPartialGraph m r hr).edgeSet.ncard = r * (m + 1) := by
  classical
  let H := roundRobinPartialGraph m r hr
  have hreg : H.IsRegularOfDegree r := by
    simpa using (isKFactorable_roundRobinPartialGraph m r hr).isRegularOfDegree
  have hhand := H.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Option (ZMod (2 * m + 1)), H.degree v = (2 * m + 2) * r := by
    rw [Finset.sum_congr rfl fun v _ ↦ hreg v, Finset.sum_const, Finset.card_univ,
      Fintype.card_option, ZMod.card, smul_eq_mul]
  rw [← H.coe_edgeFinset, Set.ncard_coe_finset]
  have htwice : 2 * #H.edgeFinset = 2 * (r * (m + 1)) := by
    calc
      2 * #H.edgeFinset = ∑ v : Option (ZMod (2 * m + 1)), H.degree v := hhand.symm
      _ = (2 * m + 2) * r := hsum
      _ = 2 * (r * (m + 1)) := by ring
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) htwice

/-- The cone over `roundRobinPartialGraph m (k - 1)` on `Option (Option (ZMod (2 * m + 1)))`
(order `2 * m + 3`) has exact edge count `(k + 1) * (2 * m + 2) / 2 = (k + 1) * (m + 1)`. -/
theorem ncard_edgeSet_coneGraph_roundRobinPartialGraph (m k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k ≤ 2 * m + 2) :
    (coneGraph (roundRobinPartialGraph m (k - 1) (by omega))).edgeSet.ncard =
      (k + 1) * (2 * m + 2) / 2 := by
  rw [ncard_edgeSet_coneGraph, ncard_edgeSet_roundRobinPartialGraph,
    Fintype.card_option, ZMod.card]
  have hdiv : (k + 1) * (2 * m + 2) / 2 = (k + 1) * (m + 1) := by
    have hmul : (k + 1) * (2 * m + 2) = 2 * ((k + 1) * (m + 1)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
  rw [hdiv]
  zify [hk1]
  ring

/-- The cone over `roundRobinPartialGraph m (k - 1)` on `Option (Option (ZMod (2 * m + 1)))`
has rainbow disconnection number exactly `k` for `1 ≤ k ≤ 2 * m + 2`. -/
theorem rainbowDisconnectionNumber_coneGraph_roundRobinPartialGraph (m k : ℕ)
    (hk1 : 1 ≤ k) (hkm : k ≤ 2 * m + 2) :
    rainbowDisconnectionNumber (coneGraph (roundRobinPartialGraph m (k - 1) (by omega))) = k := by
  classical
  let H := roundRobinPartialGraph m (k - 1) (by omega)
  let G := coneGraph H
  change rainbowDisconnectionNumber G = k
  refine le_antisymm ?_ ?_
  · exact rainbowDisconnectionNumber_coneGraph_le_of_colorable_lineGraph H hk1
      (isKFactorable_roundRobinPartialGraph m (k - 1) (by omega)).colorable_lineGraph
  · have hcard : Fintype.card (Option (Option (ZMod (2 * m + 1)))) = 2 * m + 3 := by
      simp [Fintype.card_option, ZMod.card]
    by_cases htop : k = 2 * m + 2
    · have hH_top : H = ⊤ := by
        have hfac : H.IsKFactorable 1 (k - 1) :=
          isKFactorable_roundRobinPartialGraph m (k - 1) (by omega)
        have hreg : H.IsRegularOfDegree (k - 1) := by simpa using hfac.isRegularOfDegree
        ext u v
        simp only [top_adj]
        refine ⟨H.ne_of_adj, fun huv ↦ ?_⟩
        have hsub : H.neighborFinset u ⊆ Finset.univ.erase u := fun w hw ↦
          Finset.mem_erase.mpr ⟨(H.mem_neighborFinset u w |>.mp hw).ne', Finset.mem_univ w⟩
        have hcard_eq : #(H.neighborFinset u) = #(Finset.univ.erase u) := by
          rw [H.card_neighborFinset_eq_degree, hreg u, Finset.card_erase_of_mem (Finset.mem_univ u),
            Finset.card_univ, Fintype.card_option, ZMod.card]
          omega
        have heq := Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
        have hv_mem : v ∈ H.neighborFinset u := by
          rw [heq]
          exact Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩
        exact (H.mem_neighborFinset u v).mp hv_mem
      have hG_top : G = ⊤ := by
        ext u v
        cases u <;> cases v <;> simp [G, hH_top]
      rw [hG_top, rainbowDisconnectionNumber_top, hcard]
      exact Nat.cast_le.mpr (by omega)
    · have hklt : k ≤ 2 * m + 1 := by omega
      have hcard_ge : (k - 1) + 2 ≤ Fintype.card (Option (Option (ZMod (2 * m + 1)))) := by
        rw [hcard]; omega
      have hedges : #G.edgeFinset = (k + 1) * (m + 1) := by
        have hnc := ncard_edgeSet_coneGraph_roundRobinPartialGraph m k hk1 hkm
        change G.edgeSet.ncard = _ at hnc
        rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hnc
        have hdiv : (k + 1) * (2 * m + 2) / 2 = (k + 1) * (m + 1) := by
          have hmul : (k + 1) * (2 * m + 2) = 2 * ((k + 1) * (m + 1)) := by ring
          rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
        exact hnc.trans hdiv
      have hstrict :
          ((k - 1) + 1) * (Fintype.card (Option (Option (ZMod (2 * m + 1)))) - 1) <
            2 * #G.edgeFinset := by
        rw [hcard, hedges]
        have hksub : k - 1 + 1 = k := by omega
        have hsub : 2 * m + 3 - 1 = 2 * m + 2 := by omega
        rw [hksub, hsub]
        nlinarith
      have hge := le_upperEdgeConnectivity_of_mul_lt_two_mul_card_edgeFinset G hcard_ge hstrict
      have hksub : ((k - 1) + 1 : ℕ) = k := by omega
      rw [hksub] at hge
      exact hge.trans (upperEdgeConnectivity_le_rainbowDisconnectionNumber G)

/-- On any finite vertex type `V` of odd cardinality and any `1 ≤ k ≤ Fintype.card V - 1`, there
exists a connected simple graph `G` on `V` with `rd(G) = k` and
`G.edgeSet.ncard = (k + 1) * (Fintype.card V - 1) / 2`. -/
theorem exists_connected_rainbowDisconnectionNumber_and_ncard_edgeSet_eq_max_of_odd
    {V : Type*} [Fintype V] (hodd : Odd (Fintype.card V)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    ∃ G : SimpleGraph V,
      G.Connected ∧ rainbowDisconnectionNumber G = (k : ℕ∞) ∧
        G.edgeSet.ncard = (k + 1) * (Fintype.card V - 1) / 2 := by
  classical
  obtain ⟨r, hr⟩ := hodd
  rcases r with _ | m
  · omega
  · have hcardV : Fintype.card V = 2 * m + 3 := by omega
    have hcardOpt : Fintype.card V = Fintype.card (Option (Option (ZMod (2 * m + 1)))) := by
      simp [hcardV, Fintype.card_option, ZMod.card]
    let e : V ≃ Option (Option (ZMod (2 * m + 1))) := Fintype.equivOfCardEq hcardOpt
    have hkm : k ≤ 2 * m + 2 := by omega
    let G₀ := coneGraph (roundRobinPartialGraph m (k - 1) (by omega))
    let G : SimpleGraph V := G₀.comap e
    let iso : G ≃g G₀ := Iso.comap e G₀
    refine ⟨G, iso.connected_iff.mpr (connected_coneGraph _), ?_, ?_⟩
    · rw [Iso.rainbowDisconnectionNumber_eq iso]
      exact rainbowDisconnectionNumber_coneGraph_roundRobinPartialGraph m k hk1 hkm
    · rw [← G.coe_edgeFinset, Set.ncard_coe_finset, iso.card_edgeFinset_eq,
        ← Set.ncard_coe_finset, G₀.coe_edgeFinset,
        ncard_edgeSet_coneGraph_roundRobinPartialGraph m k hk1 hkm, hcardV]
      have hsub : 2 * m + 3 - 1 = 2 * m + 2 := by omega
      rw [hsub]

/-- Maximum size of a connected graph on `V` (of odd order) with `rd(G) = k`
(`1 ≤ k ≤ |V| - 1`) is `(k + 1) * (Fintype.card V - 1) / 2` (`IsGreatest` formulation). -/
theorem isGreatest_ncard_edgeSet_rainbowDisconnectionNumber_eq_of_odd
    {V : Type*} [Fintype V] (hodd : Odd (Fintype.card V)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    IsGreatest
      {m : ℕ | ∃ G : SimpleGraph V, G.Connected ∧ rainbowDisconnectionNumber G = (k : ℕ∞) ∧
        G.edgeSet.ncard = m}
      ((k + 1) * (Fintype.card V - 1) / 2) := by
  refine ⟨exists_connected_rainbowDisconnectionNumber_and_ncard_edgeSet_eq_max_of_odd
      hodd hk1 hkn, ?_⟩
  rintro m ⟨G, _, hGrd, rfl⟩
  exact ncard_edgeSet_le_div_two_of_rainbowDisconnectionNumber_le G hGrd.le

/-- Maximum size of a connected graph on `V` (of odd order) with `rd(G) = k`
(`1 ≤ k ≤ |V| - 1`) equals `(k + 1) * (Fintype.card V - 1) / 2` (`sSup` formulation). -/
theorem sSup_ncard_edgeSet_rainbowDisconnectionNumber_eq_of_odd
    {V : Type*} [Fintype V] (hodd : Odd (Fintype.card V)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    sSup
      {m : ℕ | ∃ G : SimpleGraph V, G.Connected ∧ rainbowDisconnectionNumber G = (k : ℕ∞) ∧
        G.edgeSet.ncard = m} =
      (k + 1) * (Fintype.card V - 1) / 2 :=
  (isGreatest_ncard_edgeSet_rainbowDisconnectionNumber_eq_of_odd hodd hk1 hkn).csSup_eq

/-- Maximum size of a connected graph on `V` (of odd order) with `rd(G) ≤ k`
(`1 ≤ k ≤ |V| - 1`) is `(k + 1) * (Fintype.card V - 1) / 2` (`IsGreatest` formulation). -/
theorem isGreatest_ncard_edgeSet_rainbowDisconnectionNumber_le_of_odd
    {V : Type*} [Fintype V] (hodd : Odd (Fintype.card V)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    IsGreatest
      {m : ℕ | ∃ G : SimpleGraph V, G.Connected ∧ rainbowDisconnectionNumber G ≤ (k : ℕ∞) ∧
        G.edgeSet.ncard = m}
      ((k + 1) * (Fintype.card V - 1) / 2) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨G, hGconn, hGrd, hGm⟩ :=
      exists_connected_rainbowDisconnectionNumber_and_ncard_edgeSet_eq_max_of_odd
        (V := V) hodd hk1 hkn
    exact ⟨G, hGconn, hGrd.le, hGm⟩
  · rintro m ⟨G, _, hGrd, rfl⟩
    exact ncard_edgeSet_le_div_two_of_rainbowDisconnectionNumber_le G hGrd

/-- Maximum size of a connected graph on `V` (of odd order) with `rd(G) ≤ k`
(`1 ≤ k ≤ |V| - 1`) equals `(k + 1) * (Fintype.card V - 1) / 2` (`sSup` formulation). -/
theorem sSup_ncard_edgeSet_rainbowDisconnectionNumber_le_eq_of_odd
    {V : Type*} [Fintype V] (hodd : Odd (Fintype.card V)) {k : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V - 1) :
    sSup
      {m : ℕ | ∃ G : SimpleGraph V, G.Connected ∧ rainbowDisconnectionNumber G ≤ (k : ℕ∞) ∧
        G.edgeSet.ncard = m} =
      (k + 1) * (Fintype.card V - 1) / 2 :=
  (isGreatest_ncard_edgeSet_rainbowDisconnectionNumber_le_of_odd hodd hk1 hkn).csSup_eq

end OddOrderMaxSize

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Concrete minimum-size witness on `Fin 4` at `k = 2`: `minSizeRainbowDisconnectionGraph 4 2` is
connected, has `4` edges (`4 + 2 - 2`), and has `rd = 2`. -/
theorem witness_minSizeRainbowDisconnectionGraph_four_two :
    Nontrivial (Fin 4) ∧
      (minSizeRainbowDisconnectionGraph 4 2).Connected ∧
      (minSizeRainbowDisconnectionGraph 4 2).edgeSet.ncard = 4 ∧
      rainbowDisconnectionNumber (minSizeRainbowDisconnectionGraph 4 2) = 2 :=
  ⟨inferInstance,
    connected_minSizeRainbowDisconnectionGraph (n := 4) (k := 2) (by decide) (by decide),
    ncard_edgeSet_minSizeRainbowDisconnectionGraph (n := 4) (k := 2) (by decide) (by decide),
    rainbowDisconnectionNumber_minSizeRainbowDisconnectionGraph (n := 4) (k := 2)
      (by decide) (by decide)⟩

/-- Concrete odd-order maximum-size witness on `Fin 5` at `k = 2`: there exists a connected graph
on `Fin 5` with `6` edges (`(2 + 1) * (5 - 1) / 2`) and `rd = 2`, realizing the exact `sSup`. -/
theorem witness_maxSizeRainbowDisconnection_fin_five_two :
    Nontrivial (Fin 5) ∧
      (∃ G : SimpleGraph (Fin 5),
        G.Connected ∧ rainbowDisconnectionNumber G = 2 ∧ G.edgeSet.ncard = 6) ∧
      sSup {m : ℕ | ∃ G : SimpleGraph (Fin 5),
        G.Connected ∧ rainbowDisconnectionNumber G = 2 ∧ G.edgeSet.ncard = m} = 6 := by
  have hodd : Odd (Fintype.card (Fin 5)) := ⟨2, by simp⟩
  have hex := exists_connected_rainbowDisconnectionNumber_and_ncard_edgeSet_eq_max_of_odd
    (V := Fin 5) hodd (k := 2) (by decide) (by decide)
  have hsup := sSup_ncard_edgeSet_rainbowDisconnectionNumber_eq_of_odd
    (V := Fin 5) hodd (k := 2) (by decide) (by decide)
  simpa using ⟨inferInstance, hex, hsup⟩

end Witnesses

end SimpleGraph
