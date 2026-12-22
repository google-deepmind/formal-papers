module

public import PaperLib.Combinatorics.SimpleGraph.LexProductMetric

/-!
# Lexicographic Products of Simple Graphs: Connectivity, Metrics, and Invariants

This module extends `PaperLib.Combinatorics.SimpleGraph.LexProductMetric` (which develops
core neighborhoods, degrees, cross-fiber distances, and diameter formulas for
`SimpleGraph.lexProd`) with:

1. **Additional basic API**: adjacency simplification for an edgeless right factor
   `SimpleGraph.lexProd_bot_adj` and the inverse evaluation lemma
   `SimpleGraph.Iso.lexProdCongr_symm_apply`.
2. **Sharp connectivity**: `SimpleGraph.Preconnected.lexProd_of_nontrivial` (showing `G.lexProd H`
   is preconnected whenever `G` is preconnected on a nontrivial vertex type, with no connectivity
   assumption on `H`).
3. **Truncated and subsingleton-base distance formulas**: the truncated metric evaluation
   `SimpleGraph.min_two_edist_eq_ite`, same-fiber extended and finite formulas
   `SimpleGraph.edist_lexProd_same_of_not_isIsolated`,
   `SimpleGraph.edist_lexProd_same_of_nontrivial`, `SimpleGraph.dist_lexProd_of_nontrivial`, and the
   subsingleton-base isometric fiber formulas `SimpleGraph.edist_lexProd_same_of_subsingleton` and
   `SimpleGraph.dist_lexProd_same_of_subsingleton` (using extended `ℕ∞` distances to avoid
   `SimpleGraph.dist`'s disconnected `0` default).
4. **Finite invariants for an edgeless right factor `H = ⊥`**: the dart equivalence
   `SimpleGraph.dartEquivLexProdBot` and exact `Nat.card` edge count
   `SimpleGraph.natCard_edgeSet_lexProd_bot`.
5. **Concrete positive and sharpness witnesses**: the $4$-cycle isomorphism
   `SimpleGraph.completeGraphFinTwoLexProdBotIsoCycleGraphFour` ($K_2[E_2] \cong C_4$) and
   the distance sharpness separation `SimpleGraph.dist_lexProd_subsingleton_vs_nontrivial_witness`
   comparing $K_1[P_4]$ against $K_2[P_4]$.

## Main declarations

- `SimpleGraph.lexProd_bot_adj`, `SimpleGraph.Iso.lexProdCongr_symm_apply`
- `SimpleGraph.Preconnected.lexProd_of_nontrivial`
- `SimpleGraph.min_two_edist_eq_ite`, `SimpleGraph.edist_lexProd_same_of_not_isIsolated`,
  `SimpleGraph.edist_lexProd_same_of_nontrivial`, `SimpleGraph.dist_lexProd_of_nontrivial`,
  `SimpleGraph.edist_lexProd_same_of_subsingleton`,
  `SimpleGraph.dist_lexProd_same_of_subsingleton`
- `SimpleGraph.dartEquivLexProdBot`, `SimpleGraph.dartEquivLexProdBot_apply`,
  `SimpleGraph.dartEquivLexProdBot_symm_apply`, `SimpleGraph.natCard_edgeSet_lexProd_bot`
- `SimpleGraph.completeGraphFinTwoLexProdBotIsoCycleGraphFour`,
  `SimpleGraph.natCard_edgeSet_top_fin_two_lexProd_bot`,
  `SimpleGraph.degree_top_fin_three_lexProd_bot`,
  `SimpleGraph.dist_lexProd_subsingleton_vs_nontrivial_witness`

## References

* Zohreh Aliannejadi, Mehdi Alaeiyan, Alireza Gilani, *Generalized T-Edge Distance-Balanced
  Graphs*, arXiv:2312.14863 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Additional Basic API for `lexProd` -/

section BasicAPI

variable {V V₁ V₂ W W₁ W₂ : Type*}

/-- Adjacency in `G.lexProd (⊥ : SimpleGraph W)` depends only on adjacency of the first
coordinates in `G`. -/
@[grind =]
theorem lexProd_bot_adj {G : SimpleGraph V} {x y : V × W} :
    (G.lexProd (⊥ : SimpleGraph W)).Adj x y ↔ G.Adj x.1 y.1 := by
  simp

/-- Pointwise evaluation of the inverse of `SimpleGraph.Iso.lexProdCongr`. -/
theorem Iso.lexProdCongr_symm_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (e₁ : G₁ ≃g G₂) (e₂ : H₁ ≃g H₂)
    (p : V₂ × W₂) :
    (Iso.lexProdCongr e₁ e₂).symm p = (e₁.symm p.1, e₂.symm p.2) := rfl

end BasicAPI

/-! ### 2. Connectivity Under Nontriviality -/

section Connectivity

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- If `G` is preconnected on a nontrivial vertex type `V`, then `G.lexProd H` is preconnected
for every graph `H` on `W`, without any connectivity assumption on `H`. -/
protected theorem Preconnected.lexProd_of_nontrivial [Nontrivial V]
    (hG : G.Preconnected) (H : SimpleGraph W) : (G.lexProd H).Preconnected := by
  intro x y
  have hbase : (G.lexProd H).Reachable (x.1, x.2) (y.1, x.2) :=
    (hG x.1 y.1).map (Embedding.lexProdBase G H x.2).toHom
  obtain ⟨v, hadj⟩ := exists_adj_iff_not_isIsolated.mpr (hG.not_isIsolated y.1)
  have h1 : (G.lexProd H).Adj (y.1, x.2) (v, x.2) := Or.inl hadj
  have h2 : (G.lexProd H).Adj (v, x.2) (y.1, y.2) := Or.inl hadj.symm
  exact hbase.trans (h1.reachable.trans h2.reachable)

end Connectivity

/-! ### 3. Truncated and Subsingleton-Base Distances -/

section Metric

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Truncating `H.edist w₁ w₂` in `ℕ∞` at `2` separates equality (`0`), adjacency (`1`), and all
other pairs (`2`), avoiding `SimpleGraph.dist`'s disconnected `0` default. -/
theorem min_two_edist_eq_ite (H : SimpleGraph W) [DecidableEq W] [DecidableRel H.Adj]
    (w₁ w₂ : W) :
    min (2 : ℕ∞) (H.edist w₁ w₂) = if w₁ = w₂ then 0 else if H.Adj w₁ w₂ then 1 else 2 := by
  split_ifs with hw hadj
  · subst hw; simp
  · simp [edist_eq_one_iff_adj.mpr hadj]
  · have hnot : ¬ H.edist w₁ w₂ ≤ 1 := by
      rw [edist_le_one_iff_adj_or_eq]
      exact not_or.mpr ⟨hadj, hw⟩
    have hlt : (1 : ℕ∞) < H.edist w₁ w₂ := lt_of_not_ge hnot
    have hle : (2 : ℕ∞) ≤ H.edist w₁ w₂ := by
      rw [← one_add_one_eq_two]
      exact Order.add_one_le_of_lt hlt
    exact min_eq_left hle

/-- Same-fiber extended distance in `G.lexProd H` around any non-isolated vertex `u` of `G`
equals `min 2 (H.edist w₁ w₂)`. -/
theorem edist_lexProd_same_of_not_isIsolated {u : V} (hu : ¬ G.IsIsolated u) (w₁ w₂ : W) :
    (G.lexProd H).edist (u, w₁) (u, w₂) = min 2 (H.edist w₁ w₂) := by
  classical
  obtain ⟨v, huv⟩ := exists_adj_iff_not_isIsolated.mpr hu
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · have h1 : (G.lexProd H).Adj (u, w₁) (v, w₁) := Or.inl huv
      have h2 : (G.lexProd H).Adj (v, w₁) (u, w₂) := Or.inl huv.symm
      exact_mod_cast (Walk.cons h1 (Walk.cons h2 Walk.nil)).edist_le
    · simpa using (Embedding.lexProdFiber G H u).toHom.edist_le w₁ w₂
  · by_cases hw : w₁ = w₂
    · subst hw; simp
    · by_cases hadj : H.Adj w₁ w₂
      · have h1 : (G.lexProd H).edist (u, w₁) (u, w₂) = 1 :=
          edist_eq_one_iff_adj.mpr (lexProd_adj_same_fst.mpr hadj)
        rw [h1, edist_eq_one_iff_adj.mpr hadj]
        exact min_le_right 2 1
      · have hnot : ¬ (G.lexProd H).edist (u, w₁) (u, w₂) ≤ 1 := by
          rw [edist_le_one_iff_adj_or_eq, lexProd_adj_same_fst, Prod.mk.injEq]
          exact not_or.mpr ⟨hadj, fun h ↦ hw h.2⟩
        have hle : (2 : ℕ∞) ≤ (G.lexProd H).edist (u, w₁) (u, w₂) := by
          rw [← one_add_one_eq_two]
          exact Order.add_one_le_of_lt (lt_of_not_ge hnot)
        exact (min_le_left 2 _).trans hle

/-- Same-fiber extended distance in `G.lexProd H` when `G` is connected on a nontrivial vertex
type `V`. -/
theorem edist_lexProd_same_of_nontrivial [Nontrivial V] (hG : G.Connected)
    (u : V) (w₁ w₂ : W) :
    (G.lexProd H).edist (u, w₁) (u, w₂) = min 2 (H.edist w₁ w₂) :=
  edist_lexProd_same_of_not_isIsolated (hG.preconnected.not_isIsolated u) w₁ w₂

/-- Exact natural-number distance formula in `G.lexProd H` when `G` is connected on a nontrivial
vertex type `V`, requiring no connectivity or decidability hypotheses beyond those in the case
split. -/
theorem dist_lexProd_of_nontrivial [Nontrivial V] (hG : G.Connected)
    [DecidableEq V] [DecidableEq W] [DecidableRel H.Adj] (x y : V × W) :
    (G.lexProd H).dist x y =
      if x.1 = y.1 then (if x.2 = y.2 then 0 else if H.Adj x.2 y.2 then 1 else 2)
      else G.dist x.1 y.1 := by
  by_cases hfst : x.1 = y.1
  · simp only [hfst, ↓reduceIte, dist]
    have hx : x = (y.1, x.2) := Prod.ext hfst rfl
    have hy : y = (y.1, y.2) := rfl
    rw [hx, hy, edist_lexProd_same_of_nontrivial hG y.1 x.2 y.2, min_two_edist_eq_ite]
    split_ifs <;> rfl
  · simp only [hfst, ↓reduceIte]
    exact dist_lexProd_of_ne_fst hfst

/-- When `V` is a subsingleton, every fiber of `G.lexProd H` is isometric to `H` in extended
distance. -/
theorem edist_lexProd_same_of_subsingleton [Subsingleton V] (u : V) (w₁ w₂ : W) :
    (G.lexProd H).edist (u, w₁) (u, w₂) = H.edist w₁ w₂ := by
  let e : G.lexProd H ≃g H :=
    @lexProdUniqueLeftIso V W ⟨⟨u⟩, fun v ↦ Subsingleton.elim v u⟩ G H
  simpa [e] using (e.edist_eq (u, w₁) (u, w₂)).symm

/-- When `V` is a subsingleton, every fiber of `G.lexProd H` is isometric to `H` in natural-number
distance. -/
theorem dist_lexProd_same_of_subsingleton [Subsingleton V] (u : V) (w₁ w₂ : W) :
    (G.lexProd H).dist (u, w₁) (u, w₂) = H.dist w₁ w₂ := by
  simp [dist, edist_lexProd_same_of_subsingleton]

end Metric

/-! ### 4. Finite Invariants for Edgeless Right Factor `H = ⊥` -/

section FiniteBotInvariants

variable {V W : Type*}

/-- Canonical equivalence between darts of `G.lexProd (⊥ : SimpleGraph W)` and triples
`(d, w₁, w₂) : G.Dart × W × W`. -/
def dartEquivLexProdBot (G : SimpleGraph V) (W : Type*) :
    (G.lexProd (⊥ : SimpleGraph W)).Dart ≃ G.Dart × W × W where
  toFun d := (⟨(d.fst.1, d.snd.1), lexProd_bot_adj.mp d.adj⟩, d.fst.2, d.snd.2)
  invFun p := ⟨((p.1.fst, p.2.1), (p.1.snd, p.2.2)), lexProd_bot_adj.mpr p.1.adj⟩
  left_inv d := by ext <;> rfl
  right_inv p := by rcases p with ⟨⟨⟨_, _⟩, _⟩, _, _⟩; rfl

/-- Forward evaluation of `SimpleGraph.dartEquivLexProdBot`. -/
@[simp, grind =]
theorem dartEquivLexProdBot_apply (G : SimpleGraph V) (W : Type*)
    (d : (G.lexProd (⊥ : SimpleGraph W)).Dart) :
    dartEquivLexProdBot G W d =
      (⟨(d.fst.1, d.snd.1), lexProd_bot_adj.mp d.adj⟩, d.fst.2, d.snd.2) := by rfl

/-- Inverse evaluation of `SimpleGraph.dartEquivLexProdBot`. -/
@[simp, grind =]
theorem dartEquivLexProdBot_symm_apply (G : SimpleGraph V) (W : Type*)
    (p : G.Dart × W × W) :
    (dartEquivLexProdBot G W).symm p =
      ⟨((p.1.fst, p.2.1), (p.1.snd, p.2.2)), lexProd_bot_adj.mpr p.1.adj⟩ := by rfl

/-- Exact edge cardinality of `G.lexProd (⊥ : SimpleGraph W)` for finite vertex types `V` and `W`:
`|E(G[E_m])| = m^2 |E(G)|`. -/
theorem natCard_edgeSet_lexProd_bot [Finite V] [Finite W] (G : SimpleGraph V) :
    Nat.card (G.lexProd (⊥ : SimpleGraph W)).edgeSet =
      Nat.card W ^ 2 * Nat.card G.edgeSet := by
  classical
  cases nonempty_fintype V
  cases nonempty_fintype W
  have hdouble :
      2 * Nat.card (G.lexProd (⊥ : SimpleGraph W)).edgeSet =
        2 * (Nat.card W ^ 2 * Nat.card G.edgeSet) := by
    calc 2 * Nat.card (G.lexProd (⊥ : SimpleGraph W)).edgeSet
        = 2 * Fintype.card (G.lexProd (⊥ : SimpleGraph W)).edgeSet := by
          rw [Nat.card_eq_fintype_card]
      _ = Fintype.card (G.lexProd (⊥ : SimpleGraph W)).Dart := by
          rw [card_edgeSet, dart_card_eq_twice_card_edges]
      _ = Nat.card (G.lexProd (⊥ : SimpleGraph W)).Dart :=
          (Nat.card_eq_fintype_card).symm
      _ = Nat.card (G.Dart × W × W) := Nat.card_congr (dartEquivLexProdBot G W)
      _ = Nat.card G.Dart * (Nat.card W * Nat.card W) := by
          rw [Nat.card_prod, Nat.card_prod]
      _ = Fintype.card G.Dart * (Nat.card W * Nat.card W) := by
          rw [Nat.card_eq_fintype_card]
      _ = (2 * Fintype.card G.edgeSet) * (Nat.card W * Nat.card W) := by
          rw [dart_card_eq_twice_card_edges, card_edgeSet]
      _ = (2 * Nat.card G.edgeSet) * (Nat.card W ^ 2) := by
          rw [← Nat.card_eq_fintype_card, sq]
      _ = 2 * (Nat.card W ^ 2 * Nat.card G.edgeSet) := by ring
  exact Nat.mul_left_cancel (by decide : 0 < 2) hdouble

end FiniteBotInvariants

/-! ### 5. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive isomorphism witness: $K_2[E_2] \cong C_4$, realized as an explicit graph
isomorphism between `(⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))` and
`cycleGraph 4`. -/
def completeGraphFinTwoLexProdBotIsoCycleGraphFour :
    ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))) ≃g cycleGraph 4 where
  toFun p := ⟨p.1.val + 2 * p.2.val, by omega⟩
  invFun k := (⟨k.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 2, by omega⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j <;> rfl
  right_inv k := by
    fin_cases k <;> rfl
  map_rel_iff' {x y} := by
    rcases x with ⟨i₁, j₁⟩
    rcases y with ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;> decide

/-- Forward evaluation of `SimpleGraph.completeGraphFinTwoLexProdBotIsoCycleGraphFour`. -/
@[simp, grind =]
theorem completeGraphFinTwoLexProdBotIsoCycleGraphFour_apply (p : Fin 2 × Fin 2) :
    completeGraphFinTwoLexProdBotIsoCycleGraphFour p =
      ⟨p.1.val + 2 * p.2.val, by omega⟩ := by rfl

/-- Inverse evaluation of `SimpleGraph.completeGraphFinTwoLexProdBotIsoCycleGraphFour`. -/
@[simp, grind =]
theorem completeGraphFinTwoLexProdBotIsoCycleGraphFour_symm_apply (k : Fin 4) :
    completeGraphFinTwoLexProdBotIsoCycleGraphFour.symm k =
      (⟨k.val % 2, Nat.mod_lt _ (by decide)⟩, ⟨k.val / 2, by omega⟩) := by rfl

/-- Concrete edge-cardinality witness: $K_2[E_2]$ has `2^2 * 1 = 4` edges. -/
theorem natCard_edgeSet_top_fin_two_lexProd_bot :
    Nat.card ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).edgeSet = 4 := by
  rw [natCard_edgeSet_lexProd_bot, Nat.card_eq_fintype_card, Fintype.card_fin,
    Nat.card_eq_fintype_card, card_edgeSet, card_edgeFinset_top_eq_card_choose_two,
    Fintype.card_fin]
  decide

/-- Concrete vertex-degree witness: every vertex of $K_3[E_2]$ has degree `2 * 2 = 4`. -/
theorem degree_top_fin_three_lexProd_bot (v : Fin 3) (w : Fin 2) :
    ((⊤ : SimpleGraph (Fin 3)).lexProd (⊥ : SimpleGraph (Fin 2))).degree (v, w) = 4 := by
  rw [degree_lexProd_bot, Fintype.card_fin, complete_graph_degree, Fintype.card_fin]

/-- Sharpness witness for `[Nontrivial V]` in `SimpleGraph.dist_lexProd_of_nontrivial`: on the
single-vertex base `⊤ : SimpleGraph Unit`, the fiber distance along `pathGraph 4` between `0` and
`3` remains `3`, whereas on the two-vertex base `⊤ : SimpleGraph (Fin 2)` the distance collapses
to `2`. -/
theorem dist_lexProd_subsingleton_vs_nontrivial_witness :
    ((⊤ : SimpleGraph Unit).lexProd (pathGraph 4)).dist ((), 0) ((), 3) = 3 ∧
      ((⊤ : SimpleGraph (Fin 2)).lexProd (pathGraph 4)).dist (0, 0) (0, 3) = 2 := by
  have hpath_le : (pathGraph 4).edist 0 3 ≤ 3 := by
    have h01 : (pathGraph 4).Adj 0 1 := by simp [pathGraph_adj]
    have h12 : (pathGraph 4).Adj 1 2 := by simp [pathGraph_adj]
    have h23 : (pathGraph 4).Adj 2 3 := by simp [pathGraph_adj]
    exact_mod_cast (Walk.cons h01 (Walk.cons h12 (Walk.cons h23 Walk.nil))).edist_le
  have hpath_gt : (2 : ℕ∞) < (pathGraph 4).edist 0 3 := by
    rw [two_lt_edist_iff]
    refine ⟨by decide, by decide, ?_⟩
    ext x
    fin_cases x <;> decide
  have hpath_dist : (pathGraph 4).dist 0 3 = 3 := by
    have hed : (pathGraph 4).edist 0 3 = 3 := by
      have hge : (3 : ℕ∞) ≤ (pathGraph 4).edist 0 3 := by
        rw [show (3 : ℕ∞) = 2 + 1 from rfl]
        exact Order.add_one_le_of_lt hpath_gt
      exact le_antisymm hpath_le hge
    simp [dist, hed]
  refine ⟨?_, ?_⟩
  · rw [dist_lexProd_same_of_subsingleton, hpath_dist]
  · rw [dist_lexProd_of_nontrivial connected_top]
    decide

end Witnesses

end SimpleGraph
