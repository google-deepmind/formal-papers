/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.FailedZeroForcing.Products
public import Mathlib.Combinatorics.SimpleGraph.Diam

/-!
# Degree Formulas and Metric Geometry of Lexicographic Graph Products

This module develops neighborhood decompositions, degree and edge-count identities, exact
shortest-walk distances, extended and finite diameter formulas, and `[Nontrivial]` concrete and
sharpness witnesses for the lexicographic product `SimpleGraph.lexProd` on canonical `SimpleGraph`
carriers:

1. **Neighborhood equivalences, degrees, and edge counts**:
   - `SimpleGraph.neighborSetLexProdEquiv` identifying `(G.lexProd H).neighborSet p` with
     `(G.neighborSet p.1 × W) ⊕ H.neighborSet p.2`, with `@[simp]` evaluation lemmas.
   - Exact vertex degrees `SimpleGraph.degree_lexProd` and `SimpleGraph.degree_lexProd_bot`,
     extremal degrees `SimpleGraph.maxDegree_lexProd`, `SimpleGraph.minDegree_lexProd`,
     `SimpleGraph.maxDegree_lexProd_bot`, and `SimpleGraph.minDegree_lexProd_bot`, and exact edge
     counts `SimpleGraph.two_mul_card_edgeFinset_lexProd`, `SimpleGraph.card_edgeFinset_lexProd`,
     and `SimpleGraph.card_edgeFinset_lexProd_bot`.
2. **Walk projection, lifting, reachability, and exact distances**:
   - Cross-fiber reachability `SimpleGraph.reachable_lexProd_of_ne_fst` and exact distances
     `SimpleGraph.edist_lexProd_of_ne_fst` and `SimpleGraph.dist_lexProd_of_ne_fst`.
   - Same-fiber distances when `u` is not isolated (`SimpleGraph.edist_lexProd_same_fst_of_adj`,
     `SimpleGraph.edist_lexProd_same_fst_of_not_adj`, `SimpleGraph.edist_lexProd_same_fst_le_two`,
     and their `dist` counterparts) and when `u` is isolated
     (`SimpleGraph.edist_lexProd_same_fst_of_isIsolated`,
     `SimpleGraph.dist_lexProd_same_fst_of_isIsolated`).
3. **Extended and finite diameter formulas**:
   - Invariance of extended and finite diameter whenever `2 ≤ G.ediam` or `2 ≤ G.diam`
     (`SimpleGraph.ediam_lexProd_of_two_le_ediam`, `SimpleGraph.diam_lexProd_of_two_le_diam`,
     `SimpleGraph.ediam_lexProd_of_ne_top`, `SimpleGraph.diam_lexProd_of_ne_top`).
   - Unique-factor diameters (`SimpleGraph.ediam_lexProd_unique_right`,
     `SimpleGraph.diam_lexProd_unique_right`, `SimpleGraph.ediam_lexProd_unique_left`,
     `SimpleGraph.diam_lexProd_unique_left`) and complete-base evaluation
     (`SimpleGraph.ediam_top_lexProd_of_ne_top`, `SimpleGraph.diam_top_lexProd_of_ne_top`).
4. **Concrete `[Nontrivial]` witnesses and sharpness**:
   - Positive witnesses on `(pathGraph 4).lexProd (⊥ : SimpleGraph (Fin 2))` (diameter `3`,
     vertex degrees `2 * (pathGraph 4).degree i`, and `12` edges).
   - Sharpness witness on `(⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))` showing
     that `2 ≤ G.diam` (`G ≠ ⊤`) cannot be omitted (`diam = 2 ≠ 1`).

## Main declarations

- `SimpleGraph.neighborSetLexProdEquiv`, `SimpleGraph.degree_lexProd`,
  `SimpleGraph.degree_lexProd_bot`, `SimpleGraph.maxDegree_lexProd`,
  `SimpleGraph.minDegree_lexProd`, `SimpleGraph.maxDegree_lexProd_bot`,
  `SimpleGraph.minDegree_lexProd_bot`, `SimpleGraph.two_mul_card_edgeFinset_lexProd`,
  `SimpleGraph.card_edgeFinset_lexProd`, `SimpleGraph.card_edgeFinset_lexProd_bot`
- `SimpleGraph.reachable_lexProd_of_ne_fst`,
  `SimpleGraph.reachable_lexProd_same_fst_of_not_isIsolated`,
  `SimpleGraph.edist_fst_le_edist_lexProd`, `SimpleGraph.edist_lexProd_of_ne_fst`,
  `SimpleGraph.dist_lexProd_of_ne_fst`, `SimpleGraph.edist_lexProd_same_fst_of_adj`,
  `SimpleGraph.dist_lexProd_same_fst_of_adj`, `SimpleGraph.edist_lexProd_same_fst_of_not_adj`,
  `SimpleGraph.dist_lexProd_same_fst_of_not_adj`, `SimpleGraph.edist_lexProd_same_fst_le_two`,
  `SimpleGraph.dist_lexProd_same_fst_le_two`, `SimpleGraph.edist_lexProd_same_fst_of_isIsolated`,
  `SimpleGraph.dist_lexProd_same_fst_of_isIsolated`
- `SimpleGraph.ediam_le_ediam_lexProd`, `SimpleGraph.ediam_lexProd_of_two_le_ediam`,
  `SimpleGraph.diam_lexProd_of_two_le_diam`, `SimpleGraph.ediam_lexProd_of_ne_top`,
  `SimpleGraph.diam_lexProd_of_ne_top`, `SimpleGraph.ediam_lexProd_unique_right`,
  `SimpleGraph.diam_lexProd_unique_right`, `SimpleGraph.ediam_lexProd_unique_left`,
  `SimpleGraph.diam_lexProd_unique_left`, `SimpleGraph.ediam_top_lexProd_of_ne_top`,
  `SimpleGraph.diam_top_lexProd_of_ne_top`
- `SimpleGraph.diam_pathGraph_four_lexProd_bot_fin_two`,
  `SimpleGraph.degree_pathGraph_four_lexProd_bot_fin_two`,
  `SimpleGraph.card_edgeFinset_pathGraph_four_lexProd_bot_fin_two`,
  `SimpleGraph.diam_top_fin_two_lexProd_bot_fin_two`,
  `SimpleGraph.diam_top_fin_two_ne_lexProd_bot_fin_two`

## References

* Yaser Alizadeh, Sandi Klavžar, Javaher Langari, *Extremal results on $k$-stepwise irregular
  graphs*, arXiv:2411.15765 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph

/-! ### 1. Neighborhood Equivalences, Degrees, and Edge Counts -/

section DegreesAndEdges

variable {V W : Type*}

/-- Canonical equivalence decomposing the open neighborhood `(G.lexProd H).neighborSet p` into
cross-fiber neighbors `G.neighborSet p.1 × W` and same-fiber neighbors `H.neighborSet p.2`. -/
noncomputable def neighborSetLexProdEquiv (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) :
    (G.lexProd H).neighborSet p ≃ (G.neighborSet p.1 × W) ⊕ H.neighborSet p.2 where
  toFun q :=
    let _ := Classical.dec (p.1 = q.val.1)
    if h : p.1 = q.val.1 then
      Sum.inr ⟨q.val.2, ((lexProd_adj.mp q.property).resolve_left fun hG ↦ hG.ne h).2⟩
    else
      Sum.inl (⟨q.val.1, (lexProd_adj.mp q.property).resolve_right fun ⟨heq, _⟩ ↦ h heq⟩, q.val.2)
  invFun
    | Sum.inl (u, w) => ⟨(u.val, w), lexProd_adj.mpr (Or.inl u.property)⟩
    | Sum.inr w => ⟨(p.1, w.val), lexProd_adj.mpr (Or.inr ⟨rfl, w.property⟩)⟩
  left_inv q := by
    classical
    rcases q with ⟨⟨u, w⟩, hq⟩
    dsimp only
    split_ifs with h
    · subst h; rfl
    · rfl
  right_inv x := by
    classical
    rcases x with ⟨u, w⟩ | w
    · dsimp only
      split_ifs with h
      · exact absurd h u.property.ne
      · rfl
    · dsimp only
      split_ifs with h
      · rfl
      · exact absurd rfl h

@[simp, grind =]
lemma neighborSetLexProdEquiv_symm_apply_inl (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W)
    (u : G.neighborSet p.1) (w : W) :
    (neighborSetLexProdEquiv G H p).symm (Sum.inl (u, w)) =
      ⟨(u.val, w), lexProd_adj.mpr (Or.inl u.property)⟩ := rfl

@[simp, grind =]
lemma neighborSetLexProdEquiv_symm_apply_inr (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W)
    (w : H.neighborSet p.2) :
    (neighborSetLexProdEquiv G H p).symm (Sum.inr w) =
      ⟨(p.1, w.val), lexProd_adj.mpr (Or.inr ⟨rfl, w.property⟩)⟩ := rfl

@[simp]
lemma neighborSetLexProdEquiv_apply_of_adj (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W)
    {q : (G.lexProd H).neighborSet p} (h : G.Adj p.1 q.val.1) :
    neighborSetLexProdEquiv G H p q = Sum.inl (⟨q.val.1, h⟩, q.val.2) := by
  dsimp [neighborSetLexProdEquiv]
  split_ifs with heq
  · exact absurd heq h.ne
  · rfl

@[simp]
lemma neighborSetLexProdEquiv_apply_of_fst_eq (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W)
    {q : (G.lexProd H).neighborSet p} (h : p.1 = q.val.1) :
    neighborSetLexProdEquiv G H p q =
      Sum.inr ⟨q.val.2, ((lexProd_adj.mp q.property).resolve_left fun hG ↦ hG.ne h).2⟩ := by
  dsimp [neighborSetLexProdEquiv]
  split_ifs
  rfl

/-- Exact vertex degree in the lexicographic product `G.lexProd H`:
`(G.lexProd H).degree p = Fintype.card W * G.degree p.1 + H.degree p.2`. -/
theorem degree_lexProd (G : SimpleGraph V) (H : SimpleGraph W) (p : V × W) [Fintype W]
    [Fintype (G.neighborSet p.1)] [Fintype (H.neighborSet p.2)]
    [Fintype ((G.lexProd H).neighborSet p)] :
    (G.lexProd H).degree p = Fintype.card W * G.degree p.1 + H.degree p.2 := by
  rw [← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree, ← card_neighborSet_eq_degree,
    Fintype.card_congr (neighborSetLexProdEquiv G H p), Fintype.card_sum, Fintype.card_prod,
    mul_comm]

/-- Exact vertex degree in `G.lexProd ⊥`:
`(G.lexProd (⊥ : SimpleGraph W)).degree p = Fintype.card W * G.degree p.1`. -/
theorem degree_lexProd_bot (G : SimpleGraph V) (p : V × W) [Fintype W]
    [Fintype (G.neighborSet p.1)] [Fintype ((G.lexProd (⊥ : SimpleGraph W)).neighborSet p)] :
    (G.lexProd (⊥ : SimpleGraph W)).degree p = Fintype.card W * G.degree p.1 := by
  have : IsEmpty ((⊥ : SimpleGraph W).neighborSet p.2) := ⟨fun ⟨_, h⟩ ↦ h⟩
  let _ : Fintype ((⊥ : SimpleGraph W).neighborSet p.2) := Fintype.ofIsEmpty
  rw [degree_lexProd, (degree_eq_zero _ _).mpr IsIsolated.bot, add_zero]

/-- Maximum degree of `G.lexProd H` on nonempty finite vertex types:
`(G.lexProd H).maxDegree = Fintype.card W * G.maxDegree + H.maxDegree`. -/
theorem maxDegree_lexProd (G : SimpleGraph V) (H : SimpleGraph W) [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.lexProd H).Adj] :
    (G.lexProd H).maxDegree = Fintype.card W * G.maxDegree + H.maxDegree := by
  refine le_antisymm ?_ ?_
  · refine maxDegree_le_of_forall_degree_le _ _ fun p ↦ ?_
    rw [degree_lexProd]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (G.degree_le_maxDegree p.1))
      (H.degree_le_maxDegree p.2)
  · obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_maximal_degree_vertex
    calc Fintype.card W * G.maxDegree + H.maxDegree
        = Fintype.card W * G.degree v + H.degree w := by rw [hv, hw]
      _ = (G.lexProd H).degree (v, w) := (degree_lexProd G H (v, w)).symm
      _ ≤ (G.lexProd H).maxDegree := (G.lexProd H).degree_le_maxDegree (v, w)

/-- Minimum degree of `G.lexProd H` on nonempty finite vertex types:
`(G.lexProd H).minDegree = Fintype.card W * G.minDegree + H.minDegree`. -/
theorem minDegree_lexProd (G : SimpleGraph V) (H : SimpleGraph W) [Fintype V] [Fintype W]
    [Nonempty V] [Nonempty W] [DecidableRel G.Adj] [DecidableRel H.Adj]
    [DecidableRel (G.lexProd H).Adj] :
    (G.lexProd H).minDegree = Fintype.card W * G.minDegree + H.minDegree := by
  refine le_antisymm ?_ ?_
  · obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
    obtain ⟨w, hw⟩ := H.exists_minimal_degree_vertex
    calc (G.lexProd H).minDegree
        ≤ (G.lexProd H).degree (v, w) := (G.lexProd H).minDegree_le_degree (v, w)
      _ = Fintype.card W * G.degree v + H.degree w := degree_lexProd G H (v, w)
      _ = Fintype.card W * G.minDegree + H.minDegree := by rw [hv, hw]
  · refine le_minDegree_of_forall_le_degree _ _ fun p ↦ ?_
    rw [degree_lexProd]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (G.minDegree_le_degree p.1))
      (H.minDegree_le_degree p.2)

/-- Maximum degree of `G.lexProd ⊥` on finite vertex types:
`(G.lexProd (⊥ : SimpleGraph W)).maxDegree = Fintype.card W * G.maxDegree`. -/
theorem maxDegree_lexProd_bot (G : SimpleGraph V) [Fintype V] [Fintype W] [Nonempty W]
    [DecidableRel G.Adj] [DecidableRel (G.lexProd (⊥ : SimpleGraph W)).Adj] :
    (G.lexProd (⊥ : SimpleGraph W)).maxDegree = Fintype.card W * G.maxDegree := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [maxDegree_of_subsingleton]
  · classical
    let _ : DecidableRel (⊥ : SimpleGraph W).Adj := fun _ _ ↦ isFalse id
    rw [maxDegree_lexProd, maxDegree_bot_eq_zero, add_zero]

/-- Minimum degree of `G.lexProd ⊥` on finite vertex types:
`(G.lexProd (⊥ : SimpleGraph W)).minDegree = Fintype.card W * G.minDegree`. -/
theorem minDegree_lexProd_bot (G : SimpleGraph V) [Fintype V] [Fintype W] [Nonempty W]
    [DecidableRel G.Adj] [DecidableRel (G.lexProd (⊥ : SimpleGraph W)).Adj] :
    (G.lexProd (⊥ : SimpleGraph W)).minDegree = Fintype.card W * G.minDegree := by
  rcases isEmpty_or_nonempty V with hV | hV
  · simp [minDegree_of_subsingleton]
  · classical
    let _ : DecidableRel (⊥ : SimpleGraph W).Adj := fun _ _ ↦ isFalse id
    rw [minDegree_lexProd, minDegree_bot_eq_zero, add_zero]

private lemma two_mul_card_edgeFinset_eq_sum_degrees {U : Type*} (G : SimpleGraph U)
    [Fintype U] [inst : Fintype G.edgeSet] [DecidableRel G.Adj] :
    2 * G.edgeFinset.card = ∑ u : U, G.degree u := by
  have h := G.sum_degrees_eq_twice_card_edges
  have hcard : @Fintype.card G.edgeSet inst = @Fintype.card G.edgeSet G.fintypeEdgeSet :=
    @Fintype.card_congr G.edgeSet G.edgeSet inst G.fintypeEdgeSet (Equiv.refl _)
  rw [edgeFinset_card, hcard, ← @edgeFinset_card U G G.fintypeEdgeSet]
  exact h.symm

/-- Handshaking formula for the edge count of `G.lexProd H`:
`2 * (G.lexProd H).edgeFinset.card =
  Fintype.card W ^ 2 * (2 * G.edgeFinset.card) + Fintype.card V * (2 * H.edgeFinset.card)`. -/
theorem two_mul_card_edgeFinset_lexProd (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] [Fintype G.edgeSet] [Fintype H.edgeSet]
    [Fintype (G.lexProd H).edgeSet] :
    2 * (G.lexProd H).edgeFinset.card =
      Fintype.card W ^ 2 * (2 * G.edgeFinset.card) + Fintype.card V * (2 * H.edgeFinset.card) := by
  classical
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  let _ : DecidableRel H.Adj := Classical.decRel H.Adj
  let _ : DecidableRel (G.lexProd H).Adj := Classical.decRel (G.lexProd H).Adj
  rw [two_mul_card_edgeFinset_eq_sum_degrees (G.lexProd H),
    two_mul_card_edgeFinset_eq_sum_degrees G, two_mul_card_edgeFinset_eq_sum_degrees H,
    Fintype.sum_prod_type]
  have hinner : ∀ v : V, ∑ w : W, (G.lexProd H).degree (v, w) =
      Fintype.card W * (Fintype.card W * G.degree v) + ∑ w : W, H.degree w := by
    intro v
    calc ∑ w : W, (G.lexProd H).degree (v, w)
        = ∑ w : W, (Fintype.card W * G.degree v + H.degree w) :=
          Finset.sum_congr rfl fun w _ ↦ degree_lexProd G H (v, w)
      _ = Fintype.card W * (Fintype.card W * G.degree v) + ∑ w : W, H.degree w := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  calc ∑ v : V, ∑ w : W, (G.lexProd H).degree (v, w)
      = ∑ v : V, (Fintype.card W * (Fintype.card W * G.degree v) + ∑ w : W, H.degree w) :=
        Finset.sum_congr rfl fun v _ ↦ hinner v
    _ = ∑ v : V, Fintype.card W * (Fintype.card W * G.degree v) +
          ∑ _v : V, ∑ w : W, H.degree w := Finset.sum_add_distrib
    _ = Fintype.card W * (Fintype.card W * ∑ v : V, G.degree v) +
          Fintype.card V * ∑ w : W, H.degree w := by
        rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = Fintype.card W ^ 2 * ∑ v : V, G.degree v + Fintype.card V * ∑ w : W, H.degree w := by
        ring

/-- Exact edge count of `G.lexProd H`:
`(G.lexProd H).edgeFinset.card =
  Fintype.card W ^ 2 * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card`. -/
theorem card_edgeFinset_lexProd (G : SimpleGraph V) (H : SimpleGraph W)
    [Fintype V] [Fintype W] [Fintype G.edgeSet] [Fintype H.edgeSet]
    [Fintype (G.lexProd H).edgeSet] :
    (G.lexProd H).edgeFinset.card =
      Fintype.card W ^ 2 * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card := by
  have h := two_mul_card_edgeFinset_lexProd G H
  have hmul : 2 * (G.lexProd H).edgeFinset.card =
      2 * (Fintype.card W ^ 2 * G.edgeFinset.card + Fintype.card V * H.edgeFinset.card) := by
    linarith
  exact Nat.eq_of_mul_eq_mul_left zero_lt_two hmul

/-- Exact edge count of `G.lexProd ⊥`:
`(G.lexProd (⊥ : SimpleGraph W)).edgeFinset.card = Fintype.card W ^ 2 * G.edgeFinset.card`. -/
theorem card_edgeFinset_lexProd_bot (G : SimpleGraph V) [Finite V] [Fintype W]
    [Fintype G.edgeSet] [Fintype (G.lexProd (⊥ : SimpleGraph W)).edgeSet] :
    (G.lexProd (⊥ : SimpleGraph W)).edgeFinset.card = Fintype.card W ^ 2 * G.edgeFinset.card := by
  have _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype (⊥ : SimpleGraph W).edgeSet := fintypeEdgeSetBot
  rw [card_edgeFinset_lexProd, edgeFinset_bot, Finset.card_empty, mul_zero, add_zero]

end DegreesAndEdges

/-! ### 2. Walk Projection, Lifting, Reachability, and Exact Distances -/

section ReachabilityAndDist

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private noncomputable def Walk.projLexProd {x y : V × W} :
    (G.lexProd H).Walk x y → G.Walk x.1 y.1
  | .nil => .nil
  | .cons (v := z) h q => by
    classical
    by_cases hxz : x.1 = z.1
    · exact q.projLexProd.copy hxz.symm rfl
    · have hadj : G.Adj x.1 z.1 := (lexProd_adj.mp h).resolve_right fun ⟨heq, _⟩ ↦ hxz heq
      exact .cons hadj q.projLexProd

private lemma Walk.length_projLexProd_le {x y : V × W} (p : (G.lexProd H).Walk x y) :
    p.projLexProd.length ≤ p.length := by
  induction p with
  | nil => simp [Walk.projLexProd]
  | @cons a b c h q ih =>
    classical
    dsimp [Walk.projLexProd]
    split_ifs with hab
    · simp only [Walk.length_copy]
      omega
    · simp only [Walk.length_cons]
      omega

private lemma exists_walk_lexProd_of_ne_fst {u v : V} (huv : u ≠ v) (w₁ w₂ : W)
    (p : G.Walk u v) : ∃ q : (G.lexProd H).Walk (u, w₁) (v, w₂), q.length = p.length := by
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ u' _ hadj r =>
    have hstep : (G.lexProd H).Adj (u, w₁) (u', w₂) := lexProd_adj.mpr (Or.inl hadj)
    let r' : (G.lexProd H).Walk (u', w₂) (v, w₂) :=
      (r.map (Embedding.lexProdBase G H w₂).toHom).copy
        (Embedding.lexProdBase_apply G H w₂ u') (Embedding.lexProdBase_apply G H w₂ v)
    refine ⟨Walk.cons hstep r', ?_⟩
    rw [Walk.length_cons, Walk.length_copy, Walk.length_map, Walk.length_cons]

private lemma exists_walk_snd_of_isIsolated {u : V} (hu : G.IsIsolated u) {x y : V × W}
    (hx : x.1 = u) (p : (G.lexProd H).Walk x y) :
    y.1 = u ∧ ∃ q : H.Walk x.2 y.2, q.length = p.length := by
  induction p with
  | nil => exact ⟨hx, .nil, rfl⟩
  | @cons a b c hab q ih =>
    rcases lexProd_adj.mp hab with hG | ⟨hab1, hH⟩
    · exact absurd (hx ▸ hG) (hu b.1)
    · obtain ⟨hc, q', hq'⟩ := ih (hx ▸ hab1.symm)
      exact ⟨hc, .cons hH q', by simp [hq']⟩

/-- Two vertices `x, y : V × W` in distinct fibers (`x.1 ≠ y.1`) are reachable in `G.lexProd H`
if and only if their base projections `x.1` and `y.1` are reachable in `G`. -/
theorem reachable_lexProd_of_ne_fst {x y : V × W} (h : x.1 ≠ y.1) :
    (G.lexProd H).Reachable x y ↔ G.Reachable x.1 y.1 :=
  ⟨fun ⟨p⟩ ↦ ⟨p.projLexProd⟩, fun ⟨p⟩ ↦
    let ⟨q, _⟩ := exists_walk_lexProd_of_ne_fst (H := H) h x.2 y.2 p
    ⟨q⟩⟩

/-- If `u : V` is not isolated in `G`, then every pair `(u, w₁), (u, w₂)` in the fiber over `u`
is reachable in `G.lexProd H`. -/
theorem reachable_lexProd_same_fst_of_not_isIsolated {u : V} (hu : ¬ G.IsIsolated u)
    (w₁ w₂ : W) : (G.lexProd H).Reachable (u, w₁) (u, w₂) := by
  obtain ⟨v, huv⟩ := exists_adj_iff_not_isIsolated.mpr hu
  have h1 : (G.lexProd H).Adj (u, w₁) (v, w₁) := lexProd_adj.mpr (Or.inl huv)
  have h2 : (G.lexProd H).Adj (v, w₁) (u, w₂) := lexProd_adj.mpr (Or.inl huv.symm)
  exact h1.reachable.trans h2.reachable

/-- Extended distance in the base graph `G` never exceeds extended distance in `G.lexProd H`. -/
theorem edist_fst_le_edist_lexProd (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) :
    G.edist x.1 y.1 ≤ (G.lexProd H).edist x y := by
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨p, rfl⟩
  exact (edist_le p.projLexProd).trans (Nat.cast_le.mpr p.length_projLexProd_le)

/-- Extended distance between vertices in distinct fibers of `G.lexProd H` coincides with the base
extended distance in `G`. -/
theorem edist_lexProd_of_ne_fst {x y : V × W} (h : x.1 ≠ y.1) :
    (G.lexProd H).edist x y = G.edist x.1 y.1 := by
  refine le_antisymm ?_ (edist_fst_le_edist_lexProd G H x y)
  by_cases hreach : G.Reachable x.1 y.1
  · obtain ⟨p, hp⟩ := hreach.exists_walk_length_eq_edist
    obtain ⟨q, hq⟩ := exists_walk_lexProd_of_ne_fst (H := H) h x.2 y.2 p
    exact (edist_le q).trans_eq (by rw [hq, hp])
  · rw [edist_eq_top_of_not_reachable hreach]
    exact le_top

/-- Natural-number distance between vertices in distinct fibers of `G.lexProd H` coincides with
the base distance in `G`. -/
theorem dist_lexProd_of_ne_fst {x y : V × W} (h : x.1 ≠ y.1) :
    (G.lexProd H).dist x y = G.dist x.1 y.1 := by
  rw [dist, dist, edist_lexProd_of_ne_fst h]

/-- Adjacent vertices `w₁, w₂` in `H` lie at extended distance `1` in the same fiber of
`G.lexProd H`. -/
theorem edist_lexProd_same_fst_of_adj {u : V} {w₁ w₂ : W} (hw : H.Adj w₁ w₂) :
    (G.lexProd H).edist (u, w₁) (u, w₂) = 1 :=
  edist_eq_one_iff_adj.mpr (lexProd_adj_same_fst.mpr hw)

/-- Adjacent vertices `w₁, w₂` in `H` lie at distance `1` in the same fiber of `G.lexProd H`. -/
theorem dist_lexProd_same_fst_of_adj {u : V} {w₁ w₂ : W} (hw : H.Adj w₁ w₂) :
    (G.lexProd H).dist (u, w₁) (u, w₂) = 1 :=
  dist_eq_one_iff_adj.mpr (lexProd_adj_same_fst.mpr hw)

/-- Distinct non-adjacent vertices `w₁, w₂` in the fiber of a non-isolated base vertex `u` lie at
extended distance `2` in `G.lexProd H`. -/
theorem edist_lexProd_same_fst_of_not_adj {u : V} (hu : ¬ G.IsIsolated u) {w₁ w₂ : W}
    (hne : w₁ ≠ w₂) (hnadj : ¬ H.Adj w₁ w₂) :
    (G.lexProd H).edist (u, w₁) (u, w₂) = 2 := by
  rw [edist_eq_two_iff]
  refine ⟨fun heq ↦ hne (congrArg Prod.snd heq), fun hadj ↦ hnadj (lexProd_adj_same_fst.mp hadj),
    ?_⟩
  obtain ⟨v, huv⟩ := exists_adj_iff_not_isIsolated.mpr hu
  refine ⟨(v, w₁), ((G.lexProd H).mem_commonNeighbors).mpr ⟨lexProd_adj.mpr (Or.inl huv),
    lexProd_adj.mpr (Or.inl huv)⟩⟩

/-- Distinct non-adjacent vertices `w₁, w₂` in the fiber of a non-isolated base vertex `u` lie at
distance `2` in `G.lexProd H`. -/
theorem dist_lexProd_same_fst_of_not_adj {u : V} (hu : ¬ G.IsIsolated u) {w₁ w₂ : W}
    (hne : w₁ ≠ w₂) (hnadj : ¬ H.Adj w₁ w₂) :
    (G.lexProd H).dist (u, w₁) (u, w₂) = 2 := by
  rw [dist, edist_lexProd_same_fst_of_not_adj hu hne hnadj]; rfl

/-- Any two vertices in the fiber of a non-isolated base vertex `u` lie at extended distance at most
`2` in `G.lexProd H`. -/
theorem edist_lexProd_same_fst_le_two {u : V} (hu : ¬ G.IsIsolated u) (w₁ w₂ : W) :
    (G.lexProd H).edist (u, w₁) (u, w₂) ≤ 2 := by
  by_cases hweq : w₁ = w₂
  · subst hweq; simp
  · by_cases hadj : H.Adj w₁ w₂
    · rw [edist_lexProd_same_fst_of_adj hadj]; decide
    · rw [edist_lexProd_same_fst_of_not_adj hu hweq hadj]

/-- Any two vertices in the fiber of a non-isolated base vertex `u` lie at distance at most `2` in
`G.lexProd H`. -/
theorem dist_lexProd_same_fst_le_two {u : V} (hu : ¬ G.IsIsolated u) (w₁ w₂ : W) :
    (G.lexProd H).dist (u, w₁) (u, w₂) ≤ 2 := by
  have h := ENat.toNat_le_toNat (edist_lexProd_same_fst_le_two (H := H) hu w₁ w₂) (by decide)
  exact h

/-- Within the fiber of an isolated base vertex `u`, extended distance in `G.lexProd H` coincides
with extended distance in `H`. -/
theorem edist_lexProd_same_fst_of_isIsolated {u : V} (hu : G.IsIsolated u) (w₁ w₂ : W) :
    (G.lexProd H).edist (u, w₁) (u, w₂) = H.edist w₁ w₂ := by
  refine le_antisymm ((Embedding.lexProdFiber G H u).toHom.edist_le w₁ w₂) ?_
  rw [edist_eq_sInf]
  refine le_sInf ?_
  rintro _ ⟨p, rfl⟩
  obtain ⟨_, q, hq⟩ := exists_walk_snd_of_isIsolated hu rfl p
  exact (edist_le q).trans_eq (congrArg Nat.cast hq)

/-- Within the fiber of an isolated base vertex `u`, natural-number distance in `G.lexProd H`
coincides with distance in `H`. -/
theorem dist_lexProd_same_fst_of_isIsolated {u : V} (hu : G.IsIsolated u) (w₁ w₂ : W) :
    (G.lexProd H).dist (u, w₁) (u, w₂) = H.dist w₁ w₂ := by
  rw [dist, dist, edist_lexProd_same_fst_of_isIsolated hu]

end ReachabilityAndDist

/-! ### 3. Extended and Finite Diameter Formulas -/

section Diameters

variable {V W : Type*}

/-- When `W` is nonempty, the extended diameter of `G` never exceeds that of `G.lexProd H`. -/
theorem ediam_le_ediam_lexProd [Nonempty W] (G : SimpleGraph V) (H : SimpleGraph W) :
    G.ediam ≤ (G.lexProd H).ediam := by
  obtain ⟨w⟩ := ‹Nonempty W›
  refine ediam_le_of_edist_le fun u v ↦ ?_
  exact (edist_fst_le_edist_lexProd G H (u, w) (v, w)).trans edist_le_ediam

/-- If `G` is connected with `2 ≤ G.ediam` and `W` is nonempty, then `(G.lexProd H).ediam = G.ediam`
for every graph `H` on `W`. -/
theorem ediam_lexProd_of_two_le_ediam {G : SimpleGraph V} (hG : G.Connected)
    (hed : 2 ≤ G.ediam) [Nonempty W] (H : SimpleGraph W) :
    (G.lexProd H).ediam = G.ediam := by
  have hne0 : G.ediam ≠ 0 := by
    intro h0
    simp [h0] at hed
  have _ : Nontrivial V := nontrivial_of_ediam_ne_zero hne0
  refine le_antisymm ?_ (ediam_le_ediam_lexProd G H)
  refine ediam_le_of_edist_le fun x y ↦ ?_
  by_cases hfst : x.1 = y.1
  · have hy : y = (x.1, y.2) := Prod.ext hfst.symm rfl
    rw [hy]
    exact (edist_lexProd_same_fst_le_two (hG.preconnected.not_isIsolated x.1) x.2 y.2).trans hed
  · rw [edist_lexProd_of_ne_fst hfst]
    exact edist_le_ediam

/-- If `G` is connected with `2 ≤ G.diam` and `W` is nonempty, then `(G.lexProd H).diam = G.diam`
for every graph `H` on `W`. -/
theorem diam_lexProd_of_two_le_diam {G : SimpleGraph V} (hG : G.Connected)
    (hd : 2 ≤ G.diam) [Nonempty W] (H : SimpleGraph W) :
    (G.lexProd H).diam = G.diam := by
  have hfin : G.ediam ≠ ⊤ := ediam_ne_top_of_diam_ne_zero (by omega)
  have hed : 2 ≤ G.ediam := by
    rw [← natCast_diam_eq_ediam_iff.mpr hfin]
    exact Nat.cast_le.mpr hd
  rw [diam, diam, ediam_lexProd_of_two_le_ediam hG hed H]

/-- If `G` is a connected non-complete graph on a nontrivial vertex type `V` and `W` is nonempty,
then `(G.lexProd H).ediam = G.ediam` for every graph `H` on `W`. -/
theorem ediam_lexProd_of_ne_top [Nontrivial V] [Nonempty W] {G : SimpleGraph V}
    (hG : G.Connected) (htop : G ≠ ⊤) (H : SimpleGraph W) :
    (G.lexProd H).ediam = G.ediam := by
  have h0 : G.ediam ≠ 0 := ediam_ne_zero
  have h1 : G.ediam ≠ 1 := ediam_eq_one.not.mpr htop
  have h2 : 2 ≤ G.ediam := by
    rcases eq_or_lt_of_le (Order.one_le_iff_ne_zero.mpr h0) with h | h
    · exact (h1 h.symm).elim
    · exact Order.add_one_le_of_lt h
  exact ediam_lexProd_of_two_le_ediam hG h2 H

/-- If `G` is a connected non-complete finite graph on a nontrivial vertex type `V` and `W` is
nonempty, then `(G.lexProd H).diam = G.diam` for every graph `H` on `W`. -/
theorem diam_lexProd_of_ne_top [Finite V] [Nontrivial V] [Nonempty W] {G : SimpleGraph V}
    (hG : G.Connected) (htop : G ≠ ⊤) (H : SimpleGraph W) :
    (G.lexProd H).diam = G.diam := by
  have hfin : G.ediam ≠ ⊤ := connected_iff_ediam_ne_top.mp hG
  have h0 : G.diam ≠ 0 := diam_ne_zero_of_ediam_ne_top hfin
  have h1 : G.diam ≠ 1 := diam_eq_one.not.mpr htop
  exact diam_lexProd_of_two_le_diam hG (by omega) H

private lemma iso_ediam_eq {α β : Type*} {G₁ : SimpleGraph α} {G₂ : SimpleGraph β}
    (e : G₁ ≃g G₂) : G₁.ediam = G₂.ediam := by
  refine le_antisymm (ediam_le_of_edist_le fun x y ↦ ?_) (ediam_le_of_edist_le fun u v ↦ ?_)
  · rw [← e.edist_eq]
    exact edist_le_ediam
  · calc G₂.edist u v
        = G₂.edist (e (e.symm u)) (e (e.symm v)) := by simp
      _ = G₁.edist (e.symm u) (e.symm v) := e.edist_eq _ _
      _ ≤ G₁.ediam := edist_le_ediam

/-- When the right vertex type `W` is `Unique`, `(G.lexProd H).ediam = G.ediam`. -/
theorem ediam_lexProd_unique_right [Unique W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.lexProd H).ediam = G.ediam :=
  iso_ediam_eq (lexProdUniqueRightIso G H)

/-- When the right vertex type `W` is `Unique`, `(G.lexProd H).diam = G.diam`. -/
theorem diam_lexProd_unique_right [Unique W] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.lexProd H).diam = G.diam := by
  rw [diam, diam, ediam_lexProd_unique_right]

/-- When the left vertex type `V` is `Unique`, `(G.lexProd H).ediam = H.ediam`. -/
theorem ediam_lexProd_unique_left [Unique V] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.lexProd H).ediam = H.ediam :=
  iso_ediam_eq (lexProdUniqueLeftIso G H)

/-- When the left vertex type `V` is `Unique`, `(G.lexProd H).diam = H.diam`. -/
theorem diam_lexProd_unique_left [Unique V] (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.lexProd H).diam = H.diam := by
  rw [diam, diam, ediam_lexProd_unique_left]

/-- For any nontrivial vertex type `V` and any non-complete graph `H : SimpleGraph W`, the
lexicographic product `(⊤ : SimpleGraph V).lexProd H` has extended diameter `2`. -/
theorem ediam_top_lexProd_of_ne_top [Nontrivial V] (H : SimpleGraph W) (hH : H ≠ ⊤) :
    ((⊤ : SimpleGraph V).lexProd H).ediam = 2 := by
  have hpair : ∃ w₁ w₂ : W, w₁ ≠ w₂ ∧ ¬ H.Adj w₁ w₂ := ne_top_iff_exists_not_adj.mp hH
  obtain ⟨w₁, w₂, hne, hnadj⟩ := hpair
  obtain ⟨u, _⟩ := exists_pair_ne V
  have hnot : ¬ (⊤ : SimpleGraph V).IsIsolated u :=
    (connected_top : (⊤ : SimpleGraph V).Connected).preconnected.not_isIsolated u
  refine le_antisymm ?_ ?_
  · refine ediam_le_of_edist_le fun x y ↦ ?_
    rcases x with ⟨x₁, x₂⟩
    rcases y with ⟨y₁, y₂⟩
    by_cases hfst : x₁ = y₁
    · subst hfst
      exact edist_lexProd_same_fst_le_two
        ((connected_top : (⊤ : SimpleGraph V).Connected).preconnected.not_isIsolated x₁) x₂ y₂
    · rw [edist_lexProd_of_ne_fst hfst, edist_top_of_ne hfst]
      decide
  · calc (2 : ℕ∞)
        = ((⊤ : SimpleGraph V).lexProd H).edist (u, w₁) (u, w₂) :=
          (edist_lexProd_same_fst_of_not_adj hnot hne hnadj).symm
      _ ≤ ((⊤ : SimpleGraph V).lexProd H).ediam := edist_le_ediam

/-- For any nontrivial vertex type `V` and any non-complete graph `H : SimpleGraph W`, the
lexicographic product `(⊤ : SimpleGraph V).lexProd H` has finite diameter `2`. -/
theorem diam_top_lexProd_of_ne_top [Nontrivial V] (H : SimpleGraph W) (hH : H ≠ ⊤) :
    ((⊤ : SimpleGraph V).lexProd H).diam = 2 := by
  rw [diam, ediam_top_lexProd_of_ne_top H hH]; rfl

end Diameters

/-! ### 4. Concrete `[Nontrivial]` Witnesses and Sharpness -/

section Witnesses

private lemma natAbs_le_walk_length_pathGraph {n : ℕ} {u v : Fin n}
    (w : (pathGraph n).Walk u v) : Int.natAbs ((u.val : ℤ) - (v.val : ℤ)) ≤ w.length := by
  induction w with
  | nil => simp
  | @cons a b c hadj w' ih =>
    have hstep := pathGraph_adj.mp hadj
    rw [Walk.length_cons]
    omega

private lemma exists_walk_length_eq_sub_pathGraph {n : ℕ} :
    ∀ (d : ℕ) (u v : Fin n), u.val + d = v.val → ∃ w : (pathGraph n).Walk u v, w.length = d
  | 0, u, v, huv => by
    obtain rfl : u = v := Fin.ext (by omega)
    exact ⟨.nil, rfl⟩
  | d + 1, u, v, huv => by
    let u' : Fin n := ⟨u.val + 1, by omega⟩
    have hadj : (pathGraph n).Adj u u' := pathGraph_adj.mpr (Or.inl rfl)
    obtain ⟨w', hw'⟩ := exists_walk_length_eq_sub_pathGraph d u' v (by dsimp [u']; omega)
    exact ⟨.cons hadj w', by simp [hw']⟩

private lemma diam_pathGraph_four : (pathGraph 4).diam = 3 := by
  have hed : (pathGraph 4).ediam = 3 := by
    refine le_antisymm ?_ ?_
    · refine ediam_le_of_edist_le fun u v ↦ ?_
      rcases le_total u.val v.val with huv | hvu
      · obtain ⟨w, hw⟩ := exists_walk_length_eq_sub_pathGraph (v.val - u.val) u v (by omega)
        exact (edist_le w).trans (by rw [hw]; exact_mod_cast (show v.val - u.val ≤ 3 by omega))
      · obtain ⟨w, hw⟩ := exists_walk_length_eq_sub_pathGraph (u.val - v.val) v u (by omega)
        exact (edist_le w.reverse).trans
          (by rw [Walk.length_reverse, hw]; exact_mod_cast (show u.val - v.val ≤ 3 by omega))
    · have h3 : (3 : ℕ∞) ≤ (pathGraph 4).edist 0 3 := by
        rw [edist_eq_sInf]
        refine le_sInf ?_
        rintro _ ⟨w, rfl⟩
        exact Nat.cast_le.mpr (by simpa using natAbs_le_walk_length_pathGraph w)
      exact h3.trans edist_le_ediam
  rw [diam, hed]; rfl

/-- Positive `[Nontrivial]` witness: `(pathGraph 4).lexProd (⊥ : SimpleGraph (Fin 2))` has
diameter `3`. -/
theorem diam_pathGraph_four_lexProd_bot_fin_two :
    ((pathGraph 4).lexProd (⊥ : SimpleGraph (Fin 2))).diam = 3 := by
  rw [diam_lexProd_of_two_le_diam (connected_pathGraph_add_one 3)
    (by rw [diam_pathGraph_four]; decide) _, diam_pathGraph_four]

/-- Positive `[Nontrivial]` degree witness: every vertex `(i, j)` of
`(pathGraph 4).lexProd (⊥ : SimpleGraph (Fin 2))` has degree `2 * (pathGraph 4).degree i`. -/
theorem degree_pathGraph_four_lexProd_bot_fin_two (i : Fin 4) (j : Fin 2) :
    ((pathGraph 4).lexProd (⊥ : SimpleGraph (Fin 2))).degree (i, j) =
      2 * (pathGraph 4).degree i := by
  rw [degree_lexProd_bot, Fintype.card_fin]

/-- Positive `[Nontrivial]` edge-count witness: `(pathGraph 4).lexProd (⊥ : SimpleGraph (Fin 2))`
has `12` edges (`2 ^ 2 * 3`). -/
theorem card_edgeFinset_pathGraph_four_lexProd_bot_fin_two :
    ((pathGraph 4).lexProd (⊥ : SimpleGraph (Fin 2))).edgeFinset.card = 12 := by
  have htree : (pathGraph 4).IsTree := isTree_pathGraph_add_one 3
  have hcard : (pathGraph 4).edgeFinset.card = 3 := by
    have := htree.card_edgeFinset
    simpa using this
  rw [card_edgeFinset_lexProd_bot, Fintype.card_fin, hcard]
  decide

/-- Sharpness witness: `(⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))` has diameter
`2` while `(⊤ : SimpleGraph (Fin 2)).diam = 1`, showing `2 ≤ G.diam` (`G ≠ ⊤`) cannot be
omitted. -/
theorem diam_top_fin_two_lexProd_bot_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).diam = 2 := by
  refine diam_top_lexProd_of_ne_top (⊥ : SimpleGraph (Fin 2)) ?_
  intro h
  have hadj : (⊥ : SimpleGraph (Fin 2)).Adj 0 1 := h ▸ by decide
  exact hadj

/-- Sharpness separation:
`((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).diam ≠`
`(⊤ : SimpleGraph (Fin 2)).diam`. -/
theorem diam_top_fin_two_ne_lexProd_bot_fin_two :
    ((⊤ : SimpleGraph (Fin 2)).lexProd (⊥ : SimpleGraph (Fin 2))).diam ≠
      (⊤ : SimpleGraph (Fin 2)).diam := by
  rw [diam_top_fin_two_lexProd_bot_fin_two, diam_top]
  decide

end Witnesses

end SimpleGraph
