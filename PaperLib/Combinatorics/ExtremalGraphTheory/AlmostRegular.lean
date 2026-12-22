module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

import PaperLib.Combinatorics.ExtremalGraphTheory.BondySimonovits

/-!
# Almost-Regular Subgraphs and Bipartite Tree Embeddings

This module develops three reusable tools in extremal graph theory:

1. **Almost-regularity (`SimpleGraph.IsAlmostRegular`)**: a finite simple graph `G` is
   `(K, d)`-almost-regular if every vertex satisfies `d ≤ G.degree v ≤ K * d`, generalizing
   `SimpleGraph.IsRegularOfDegree` (`K = 1`) with monotonicity in `K`, isomorphism invariance,
   and nontrivial positive and negative witnesses.
2. **Erdős–Simonovits / Jiang–Seiver Almost-Regularization Lemma**
   (`SimpleGraph.exists_almostRegular_inducedSubgraph`): every sufficiently large graph with at
   least `c * n ^ (1 + ε)` edges (`0 < ε < 1`) contains a nonempty `(K, d)`-almost-regular
   induced subgraph `G[S]` on `|S| ≥ n ^ δ` vertices preserving polynomial density
   `|E(G[S])| ≥ δ * c * |S| ^ (1 + ε)` and minimum degree `d ≥ δ * c * |S| ^ ε`, where `K` and
   `δ` depend only on `ε`. The proof is purely deterministic via maximizing
   `|E(G[A])| / |A| ^ (1 + ε / 2)`, bounding crossing edges by averaging over fixed-size subsets
   of low-degree vertices, and peeling low-degree vertices while tracking removed edges.
3. **Bipartite Tree Embedding from Average Degree**
   (`SimpleGraph.exists_copy_isTree_of_isBipartiteWith_of_le_degree`,
   `SimpleGraph.exists_copy_isTree_respecting_bipartition_of_gt`,
   `SimpleGraph.exists_copy_isTree_respecting_bipartition`): every finite tree `T` with a
   2-coloring embeds into a bipartite subgraph between disjoint vertex sets `U` and `W`
   respecting the bipartition whenever the crossing edge count exceeds
   `(|U| + |W|) * (|V(T)| - 1)` (or is at least `(|U| + |W|) * |V(T)|` with `U` or `W`
   nonempty).

## Main declarations

* `SimpleGraph.IsAlmostRegular`, `SimpleGraph.isAlmostRegular_def`,
  `SimpleGraph.isAlmostRegular_iff`, `SimpleGraph.isAlmostRegular_one_iff_isRegularOfDegree`,
  `SimpleGraph.IsRegularOfDegree.isAlmostRegular`, `SimpleGraph.IsAlmostRegular.mono_K`,
  `SimpleGraph.Iso.isAlmostRegular_iff`: almost-regularity predicate and core API.
* `SimpleGraph.isAlmostRegular_completeGraph_fin_three`,
  `SimpleGraph.not_isAlmostRegular_completeBipartiteGraph_fin_one_three`: nontrivial positive and
  negative witnesses for `IsAlmostRegular`.
* `SimpleGraph.exists_almostRegular_inducedSubgraph`: Erdős–Simonovits / Jiang–Seiver
  almost-regularization lemma.
* `SimpleGraph.exists_copy_isTree_of_isBipartiteWith_of_le_degree`: greedy leaf-peeling embedding
  of a 2-colored finite tree into a bipartite graph of minimum degree at least `max 1 (|V(T)| - 1)`.
* `SimpleGraph.exists_copy_isTree_respecting_bipartition_of_gt`,
  `SimpleGraph.exists_copy_isTree_respecting_bipartition`: bipartition-respecting tree embedding
  from crossing edge count.
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Almost-regular graphs -/

section AlmostRegular

variable {V W : Type*}

/-- A finite simple graph `G` is `(K, d)`-almost-regular if every vertex has degree at least `d`
and at most `K * d`. -/
def IsAlmostRegular [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K d : ℕ) : Prop :=
  ∀ v : V, d ≤ G.degree v ∧ G.degree v ≤ K * d

theorem isAlmostRegular_def [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K d : ℕ) :
    G.IsAlmostRegular K d = ∀ v : V, d ≤ G.degree v ∧ G.degree v ≤ K * d :=
  rfl

@[simp, grind =]
theorem isAlmostRegular_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (K d : ℕ) :
    G.IsAlmostRegular K d ↔ ∀ v : V, d ≤ G.degree v ∧ G.degree v ≤ K * d :=
  Iff.rfl

theorem IsAlmostRegular.le_degree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {K d : ℕ}
    (h : G.IsAlmostRegular K d) (v : V) : d ≤ G.degree v :=
  (h v).1

theorem IsAlmostRegular.degree_le [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {K d : ℕ}
    (h : G.IsAlmostRegular K d) (v : V) : G.degree v ≤ K * d :=
  (h v).2

/-- A finite simple graph is `(1, d)`-almost-regular if and only if it is `d`-regular. -/
theorem isAlmostRegular_one_iff_isRegularOfDegree [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} :
    G.IsAlmostRegular 1 d ↔ G.IsRegularOfDegree d := by
  simp only [isAlmostRegular_iff, IsRegularOfDegree, one_mul]
  exact forall_congr' fun _ ↦ ⟨fun h ↦ le_antisymm h.2 h.1, fun h ↦ ⟨h.ge, h.le⟩⟩

/-- Every `d`-regular finite simple graph is `(K, d)`-almost-regular for all `1 ≤ K`. -/
theorem IsRegularOfDegree.isAlmostRegular [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K d : ℕ} (h : G.IsRegularOfDegree d) (hK : 1 ≤ K) : G.IsAlmostRegular K d :=
  fun v ↦ by rw [h.degree_eq v]; exact ⟨le_rfl, Nat.le_mul_of_pos_left d hK⟩

/-- Almost-regularity is monotone in the ratio bound `K`. -/
theorem IsAlmostRegular.mono_K [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {K₁ K₂ d : ℕ} (h : G.IsAlmostRegular K₁ d) (hK : K₁ ≤ K₂) : G.IsAlmostRegular K₂ d :=
  fun v ↦ ⟨(h v).1, (h v).2.trans (Nat.mul_le_mul_right d hK)⟩

/-- Almost-regularity is invariant under graph isomorphism. -/
theorem Iso.isAlmostRegular_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {G' : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel G'.Adj] (e : G ≃g G') {K d : ℕ} :
    G.IsAlmostRegular K d ↔ G'.IsAlmostRegular K d := by
  simp only [SimpleGraph.isAlmostRegular_iff]
  refine ⟨fun h w ↦ ?_, fun h v ↦ by rw [← e.degree_eq v]; exact h (e v)⟩
  have hdeg := e.degree_eq (e.symm w)
  rw [e.apply_symm_apply] at hdeg
  rw [hdeg]
  exact h (e.symm w)

/-- Positive nontrivial witness: the complete graph `K₃` is `(1, 2)`-almost-regular. -/
theorem isAlmostRegular_completeGraph_fin_three :
    (completeGraph (Fin 3)).IsAlmostRegular 1 2 := by
  rw [isAlmostRegular_one_iff_isRegularOfDegree]
  intro v
  rw [← card_neighborFinset_eq_degree]
  have hset : (completeGraph (Fin 3)).neighborFinset v = Finset.univ.erase v := by
    ext w; simp [ne_comm]
  rw [hset, card_erase_of_mem (mem_univ v), card_univ, Fintype.card_fin]

/-- Negative nontrivial witness: the star `K_{1, 3}` is not `(2, 1)`-almost-regular since its
center has degree `3 > 2 * 1`. -/
theorem not_isAlmostRegular_completeBipartiteGraph_fin_one_three
    [DecidableRel (completeBipartiteGraph (Fin 1) (Fin 3)).Adj] :
    ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsAlmostRegular 2 1 := by
  intro h
  have hle := h.degree_le (Sum.inl (0 : Fin 1))
  have hdeg : (completeBipartiteGraph (Fin 1) (Fin 3)).degree (Sum.inl (0 : Fin 1)) = 3 := by
    rw [← card_neighborFinset_eq_degree]
    have hset : (completeBipartiteGraph (Fin 1) (Fin 3)).neighborFinset (Sum.inl (0 : Fin 1)) =
        Finset.univ.image (Sum.inr : Fin 3 → Fin 1 ⊕ Fin 3) := by
      ext x; cases x <;> simp [mem_neighborFinset, completeBipartiteGraph_adj]
    rw [hset, card_image_of_injective _ Sum.inr_injective, card_fin]
  omega

end AlmostRegular

/-! ### Erdős–Simonovits / Jiang–Seiver almost-regularization lemma -/

section AlmostRegularization

variable {V : Type*}

private lemma mem_image_sym2_induce_iff [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) (u v : V) :
    s(u, v) ∈ (G.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val) ↔
      G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  simp only [mem_image, mem_edgeFinset]
  constructor
  · rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hadj, heq⟩
    change s(a, b) = s(u, v) at heq
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨hadj, ha, hb⟩
    · exact ⟨hadj.symm, hb, ha⟩
  · rintro ⟨hadj, hu, hv⟩
    exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), hadj, rfl⟩

private lemma card_edgeFinset_induce_union_disjoint [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {B S : Finset V} (hdisj : Disjoint B S) :
    (G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset.card =
      (G.induce (B : Set V)).edgeFinset.card +
      (G.induce (S : Set V)).edgeFinset.card +
      ((B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).card := by
  let imgU := (G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let imgB := (G.induce (B : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let imgS := (G.induce (S : Set V)).edgeFinset.image (Sym2.map Subtype.val)
  let imgC := ((B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).image fun p ↦ s(p.1, p.2)
  have hcU : imgU.card = (G.induce ((B ∪ S : Finset V) : Set V)).edgeFinset.card :=
    card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcB : imgB.card = (G.induce (B : Set V)).edgeFinset.card :=
    card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcS : imgS.card = (G.induce (S : Set V)).edgeFinset.card :=
    card_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
  have hcC : imgC.card = ((B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).card := by
    refine card_image_of_injOn fun p₁ hp₁ p₂ hp₂ heq ↦ ?_
    simp only [mem_coe, mem_filter, mem_product] at hp₁ hp₂
    rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Prod.ext h1 h2
    · exact False.elim (Finset.disjoint_left.mp hdisj hp₁.1.1 (h1 ▸ hp₂.1.2))
  have hd_BS : Disjoint imgB imgS := Finset.disjoint_left.mpr fun e heB heS ↦ by
    rcases e with ⟨u, v⟩; rw [mem_image_sym2_induce_iff] at heB heS
    exact Finset.disjoint_left.mp hdisj heB.2.1 heS.2.1
  have hd_BC : Disjoint imgB imgC := Finset.disjoint_left.mpr fun e heB heC ↦ by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp heC
    rw [mem_image_sym2_induce_iff] at heB
    exact Finset.disjoint_left.mp hdisj heB.2.2 (mem_product.mp (mem_filter.mp huv).1).2
  have hd_SC : Disjoint imgS imgC := Finset.disjoint_left.mpr fun e heS heC ↦ by
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp heC
    rw [mem_image_sym2_induce_iff] at heS
    exact Finset.disjoint_left.mp hdisj (mem_product.mp (mem_filter.mp huv).1).1 heS.2.1
  have hunion : imgU = imgB ∪ imgS ∪ imgC := by
    ext e; rcases e with ⟨u, v⟩
    dsimp only [imgU, imgB, imgS, imgC]
    rw [mem_union, mem_union, mem_image_sym2_induce_iff, mem_image_sym2_induce_iff,
      mem_image_sym2_induce_iff]
    simp only [mem_union, mem_image, mem_filter, mem_product]
    constructor
    · rintro ⟨hadj, hu, hv⟩
      rcases hu with huB | huS <;> rcases hv with hvB | hvS
      · exact Or.inl (Or.inl ⟨hadj, huB, hvB⟩)
      · exact Or.inr ⟨(u, v), ⟨⟨huB, hvS⟩, hadj⟩, rfl⟩
      · exact Or.inr ⟨(v, u), ⟨⟨hvB, huS⟩, hadj.symm⟩, Sym2.eq_swap⟩
      · exact Or.inl (Or.inr ⟨hadj, huS, hvS⟩)
    · rintro ((⟨hadj, hu, hv⟩ | ⟨hadj, hu, hv⟩) | ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hadj⟩, heq⟩)
      · exact ⟨hadj, Or.inl hu, Or.inl hv⟩
      · exact ⟨hadj, Or.inr hu, Or.inr hv⟩
      · rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact ⟨hadj, Or.inl ha, Or.inr hb⟩
        · exact ⟨hadj.symm, Or.inr hb, Or.inl ha⟩
  rw [← hcU, ← hcB, ← hcS, ← hcC, hunion,
    card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd_BC, hd_SC⟩),
    card_union_of_disjoint hd_BS]

private lemma degree_induce_le_of_subset
    (G : SimpleGraph V) [DecidableRel G.Adj] {S A : Finset V} (hSA : S ⊆ A)
    {v : V} (hv : v ∈ S) :
    (G.induce (S : Set V)).degree ⟨v, hv⟩ ≤ (G.induce (A : Set V)).degree ⟨v, hSA hv⟩ := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine card_le_card_of_injOn (fun w ↦ ⟨w.val, hSA w.property⟩)
    (fun w hw ↦ by simpa [mem_neighborFinset] using hw)
    (fun _ _ _ _ h ↦ Subtype.ext (Subtype.mk.inj h))

private lemma exists_subset_powersetCard_crossing_ge
    (G : SimpleGraph V) [DecidableRel G.Adj] {B S : Finset V}
    (hBpos : 1 ≤ B.card) (hBS : B.card ≤ S.card) :
    ∃ T' ∈ S.powersetCard B.card,
      B.card * ((B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2).card ≤
        S.card * ((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card := by
  classical
  let P := S.powersetCard B.card
  let E := (B ×ˢ S).filter fun p ↦ G.Adj p.1 p.2
  have hPpos : 0 < P.card := by rw [card_powersetCard]; exact Nat.choose_pos hBS
  have hsum : ∑ T' ∈ P, ((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card =
      E.card * (S.card - 1).choose (B.card - 1) := by
    have hstep : ∀ T' ∈ P, ((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card =
        ∑ p ∈ E, if p.2 ∈ T' then 1 else 0 := fun T' hT' ↦ by
      have hT'S : T' ⊆ S := (mem_powersetCard.mp hT').1
      rw [← card_filter]; congr 1; ext ⟨u, w⟩; simp only [E, mem_filter, mem_product]
      exact ⟨fun ⟨⟨hu, hw⟩, hadj⟩ ↦ ⟨⟨⟨hu, hT'S hw⟩, hadj⟩, hw⟩,
        fun ⟨⟨⟨hu, _⟩, hadj⟩, hw⟩ ↦ ⟨⟨hu, hw⟩, hadj⟩⟩
    rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
    have hcnt : ∀ p ∈ E, (∑ T' ∈ P, if p.2 ∈ T' then 1 else 0) =
        (S.card - 1).choose (B.card - 1) := fun p hp ↦ by
      have hpS : p.2 ∈ S := (mem_product.mp (mem_filter.mp hp).1).2
      rw [← card_filter]
      have hbij : (P.filter fun T' ↦ p.2 ∈ T').card =
          ((S.erase p.2).powersetCard (B.card - 1)).card :=
        card_bij (fun T' _ ↦ T'.erase p.2)
          (fun T' hT' ↦ by
            rw [mem_filter, mem_powersetCard] at hT'
            exact mem_powersetCard.mpr ⟨erase_subset_erase p.2 hT'.1.1,
              by rw [card_erase_of_mem hT'.2, hT'.1.2]⟩)
          (fun T₁ hT₁ T₂ hT₂ heq ↦ by
            rw [mem_filter] at hT₁ hT₂; rw [← insert_erase hT₁.2, ← insert_erase hT₂.2, heq])
          (fun U hU ↦ by
            rw [mem_powersetCard] at hU
            have hpU : p.2 ∉ U := fun h ↦ (mem_erase.mp (hU.1 h)).1 rfl
            refine ⟨insert p.2 U, mem_filter.mpr ⟨mem_powersetCard.mpr
              ⟨insert_subset hpS (hU.1.trans (erase_subset _ _)),
                by rw [card_insert_of_notMem hpU, hU.2, Nat.sub_add_cancel hBpos]⟩,
              mem_insert_self _ _⟩, erase_insert hpU⟩)
      rw [hbij, card_powersetCard, card_erase_of_mem hpS]
    rw [Finset.sum_congr rfl hcnt, sum_const, smul_eq_mul]
  obtain ⟨T', hT'P, hT'max⟩ :=
    exists_max_image P (fun T' ↦ ((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card) (card_pos.mp hPpos)
  have havg : E.card * (S.card - 1).choose (B.card - 1) ≤
      P.card * ((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card := by
    rw [← hsum]
    calc ∑ U ∈ P, ((B ×ˢ U).filter fun p ↦ G.Adj p.1 p.2).card
        ≤ ∑ _U ∈ P, ((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card :=
          Finset.sum_le_sum fun U hU ↦ hT'max U hU
      _ = P.card * ((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card := by simp
  have hbinom : S.card * (S.card - 1).choose (B.card - 1) = S.card.choose B.card * B.card := by
    have h := Nat.add_one_mul_choose_eq (S.card - 1) (B.card - 1)
    rwa [Nat.sub_add_cancel (hBpos.trans hBS), Nat.sub_add_cancel hBpos] at h
  have hmul : S.card.choose B.card * (B.card * E.card) ≤
      S.card.choose B.card * (S.card * ((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card) := by
    calc S.card.choose B.card * (B.card * E.card)
        = E.card * (S.card.choose B.card * B.card) := by ring
      _ = S.card * (E.card * (S.card - 1).choose (B.card - 1)) := by rw [← hbinom]; ring
      _ ≤ S.card * (P.card * ((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card) :=
          Nat.mul_le_mul_left S.card havg
      _ = S.card.choose B.card * (S.card * ((B ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card) := by
          rw [card_powersetCard]; ring
  exact ⟨T', hT'P, Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos hBS)⟩

private lemma card_edgeFinset_induce_erase_add_degree [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) {x : V} (hx : x ∈ S) :
    (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card +
      (G.induce (S : Set V)).degree ⟨x, hx⟩ = (G.induce (S : Set V)).edgeFinset.card := by
  let e : (G.induce ((S.erase x : Finset V) : Set V)) ≃g
      (G.induce (S : Set V)).induce ({⟨x, hx⟩}ᶜ : Set S) :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨⟨y, mem_of_mem_erase hy⟩, by
        simpa [Subtype.ext_iff] using ne_of_mem_erase hy⟩
      invFun := fun ⟨⟨y, hyS⟩, hne⟩ ↦ ⟨y, mem_erase.mpr ⟨by simpa [Subtype.ext_iff] using hne, hyS⟩⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h1' : (G.induce ((S.erase x : Finset V) : Set V)).edgeFinset.card =
      ((G.induce (S : Set V)).deleteIncidenceSet ⟨x, hx⟩).edgeFinset.card := by
    rw [e.card_edgeFinset_eq,
      ← card_edgeFinset_induce_compl_singleton (G.induce (S : Set V)) ⟨x, hx⟩]
    exact congrArg Finset.card (by ext a; simp only [mem_edgeFinset]; rfl)
  rw [h1', card_edgeFinset_deleteIncidenceSet]
  refine Nat.sub_add_cancel ?_
  rw [← card_incidenceFinset_eq_degree]
  exact card_le_card ((G.induce (S : Set V)).incidenceFinset_subset ⟨x, hx⟩)

private lemma exists_subset_induce_degree_ge_and_edges_ge
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (U : Finset V)
    (h : d * U.card < (G.induce (U : Set V)).edgeFinset.card) :
    ∃ S ⊆ U, S.Nonempty ∧
      (∀ v : S, d ≤ (G.induce (S : Set V)).degree v) ∧
      (G.induce (U : Set V)).edgeFinset.card ≤
        (G.induce (S : Set V)).edgeFinset.card + d * (U.card - S.card) := by
  classical
  induction hn : U.card using Nat.strongRecOn generalizing U with
  | ind n ih =>
    by_cases hU : U.Nonempty
    · by_cases hall : ∀ v : U, d ≤ (G.induce (U : Set V)).degree v
      · exact ⟨U, Subset.rfl, hU, hall, by simp [← hn]⟩
      · push Not at hall
        obtain ⟨⟨v, hv⟩, hdeg⟩ := hall
        have hcard : (U.erase v).card = U.card - 1 := card_erase_of_mem hv
        have hpos : 1 ≤ U.card := card_pos.mpr hU
        have hsplit := card_edgeFinset_induce_erase_add_degree G U hv
        have hmul : d * U.card = d * (U.erase v).card + d := by
          rw [hcard, ← Nat.mul_add_one, Nat.sub_add_cancel hpos]
        have hstrict : d * (U.erase v).card <
            (G.induce ((U.erase v : Finset V) : Set V)).edgeFinset.card := by omega
        obtain ⟨S, hSU', hSne, hSdeg, hSedge⟩ :=
          ih (U.erase v).card (by omega) (U.erase v) hstrict rfl
        have hScard : S.card ≤ (U.erase v).card := card_le_card hSU'
        have hsub : U.card - S.card = ((U.erase v).card - S.card) + 1 := by omega
        refine ⟨S, hSU'.trans (erase_subset v U), hSne, hSdeg, ?_⟩
        rw [← hn, hsub, Nat.mul_add_one, ← hsplit]; omega
    · rw [not_nonempty_iff_eq_empty] at hU; subst hU
      have hempty : (G.induce ((∅ : Finset V) : Set V)).edgeFinset = ∅ := by
        ext e; rcases e with ⟨⟨_, ha⟩, _⟩; simp at ha
      simp [hempty] at h

/-- Bound on crossing edges between `Big` and `Small` under `Ψ`-maximality of `A`. -/
private lemma almostRegular_crossing_bound
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {K₀ : ℕ} (hK₀_pos : (0 : ℝ) < (K₀ : ℝ)) (hK₀_pow : (16 : ℝ) ≤ (K₀ : ℝ) ^ (ε / 2))
    {A Big Small : Finset V} (hA_pos : (0 : ℝ) < (A.card : ℝ)) (hSmall_sub : Small ⊆ A)
    (hdisj : Disjoint Big Small) (hBig_le_Small : Big.card ≤ Small.card)
    (hBig_ratio : (Big.card : ℝ) / (A.card : ℝ) ≤ 1 / (K₀ : ℝ))
    (hA_max : ∀ B : Finset V, 2 ≤ B.card →
      ((G.induce (B : Set V)).edgeFinset.card : ℝ) / (B.card : ℝ) ^ (1 + ε / 2) ≤
      ((G.induce (A : Set V)).edgeFinset.card : ℝ) / (A.card : ℝ) ^ (1 + ε / 2)) :
    (((Big ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2).card : ℝ) ≤
      ((G.induce (A : Set V)).edgeFinset.card : ℝ) / 4 := by
  classical
  let m : ℕ := (G.induce (A : Set V)).edgeFinset.card
  let a : ℕ := A.card
  let eCross : ℕ := ((Big ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2).card
  change (eCross : ℝ) ≤ (m : ℝ) / 4
  by_cases hB0 : Big.card = 0
  · have hc0 : eCross = 0 := by simp [eCross, card_eq_zero.mp hB0]
    rw [hc0, Nat.cast_zero]; positivity
  · have hB1 : 1 ≤ Big.card := by omega
    have hBpos : (0 : ℝ) < (Big.card : ℝ) := by exact_mod_cast hB1
    obtain ⟨T', hT'P, hT'avg⟩ := exists_subset_powersetCard_crossing_ge G hB1 hBig_le_Small
    obtain ⟨hT'S, hT'card⟩ := mem_powersetCard.mp hT'P
    have hdisj_BT : Disjoint Big T' := hdisj.mono_right hT'S
    have hBT_card : (Big ∪ T').card = 2 * Big.card := by
      rw [card_union_of_disjoint hdisj_BT, hT'card, two_mul]
    have hBT_edges : ((Big ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card ≤
        (G.induce ((Big ∪ T' : Finset V) : Set V)).edgeFinset.card := by
      rw [card_edgeFinset_induce_union_disjoint G hdisj_BT]; omega
    have hBT_max := hA_max (Big ∪ T') (by omega)
    rw [hBT_card] at hBT_max
    have hBT_ub : (((Big ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card : ℝ) ≤
        (2 : ℝ) ^ (1 + ε / 2) * ((Big.card : ℝ) / (a : ℝ)) ^ (1 + ε / 2) * (m : ℝ) := by
      have h1 : (((Big ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card : ℝ) ≤
          (m : ℝ) / (a : ℝ) ^ (1 + ε / 2) * ((2 * Big.card : ℕ) : ℝ) ^ (1 + ε / 2) :=
        (by exact_mod_cast hBT_edges : _ ≤ _).trans
          ((div_le_iff₀ (by positivity : (0 : ℝ) < ((2 * Big.card : ℕ) : ℝ) ^ (1 + ε / 2))).mp
            hBT_max)
      have hcast : ((2 * Big.card : ℕ) : ℝ) ^ (1 + ε / 2) =
          (2 : ℝ) ^ (1 + ε / 2) * (Big.card : ℝ) ^ (1 + ε / 2) := by
        push_cast; exact Real.mul_rpow (by norm_num) hBpos.le
      rw [hcast] at h1
      rw [Real.div_rpow hBpos.le hA_pos.le]
      linarith [show (m : ℝ) / (a : ℝ) ^ (1 + ε / 2) *
          ((2 : ℝ) ^ (1 + ε / 2) * (Big.card : ℝ) ^ (1 + ε / 2)) =
          (2 : ℝ) ^ (1 + ε / 2) * ((Big.card : ℝ) ^ (1 + ε / 2) / (a : ℝ) ^ (1 + ε / 2)) *
            (m : ℝ) by ring]
    have havgR : (Big.card : ℝ) * (eCross : ℝ) ≤
        (a : ℝ) * (((Big ×ˢ T').filter fun p ↦ G.Adj p.1 p.2).card : ℝ) :=
      (by exact_mod_cast hT'avg : _ ≤ (Small.card : ℝ) * _).trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hSmall_sub) (Nat.cast_nonneg _))
    have hsplit_pow : (a : ℝ) * ((Big.card : ℝ) / (a : ℝ)) ^ (1 + ε / 2) =
        (Big.card : ℝ) * ((Big.card : ℝ) / (a : ℝ)) ^ (ε / 2) := by
      have ha_ne : (a : ℝ) ≠ 0 := hA_pos.ne'
      rw [Real.rpow_add (by positivity : (0 : ℝ) < (Big.card : ℝ) / (a : ℝ)), Real.rpow_one]
      field_simp [ha_ne]
    have heC1 : (eCross : ℝ) ≤
        (2 : ℝ) ^ (1 + ε / 2) * ((Big.card : ℝ) / (a : ℝ)) ^ (ε / 2) * (m : ℝ) := by
      refine le_of_mul_le_mul_left ?_ hBpos
      calc (Big.card : ℝ) * (eCross : ℝ)
          ≤ (a : ℝ) * ((2 : ℝ) ^ (1 + ε / 2) * ((Big.card : ℝ) / (a : ℝ)) ^ (1 + ε / 2) *
              (m : ℝ)) := havgR.trans (mul_le_mul_of_nonneg_left hBT_ub hA_pos.le)
        _ = (2 : ℝ) ^ (1 + ε / 2) * ((a : ℝ) * ((Big.card : ℝ) / (a : ℝ)) ^ (1 + ε / 2)) *
              (m : ℝ) := by ring
        _ = (Big.card : ℝ) * ((2 : ℝ) ^ (1 + ε / 2) * ((Big.card : ℝ) / (a : ℝ)) ^ (ε / 2) *
              (m : ℝ)) := by rw [hsplit_pow]; ring
    have h2pow : (2 : ℝ) ^ (1 + ε / 2) ≤ 4 :=
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 + ε / 2 ≤ 2)).trans
        (by norm_num)
    have hKpow : ((Big.card : ℝ) / (a : ℝ)) ^ (ε / 2) ≤ 1 / 16 := by
      calc ((Big.card : ℝ) / (a : ℝ)) ^ (ε / 2)
          ≤ (1 / (K₀ : ℝ)) ^ (ε / 2) :=
            Real.rpow_le_rpow (by positivity) hBig_ratio (by positivity)
        _ = 1 / (K₀ : ℝ) ^ (ε / 2) := by
            rw [Real.div_rpow (by norm_num) hK₀_pos.le, Real.one_rpow]
        _ ≤ 1 / 16 := by
            rw [one_div_le_one_div (by positivity) (by norm_num : (0 : ℝ) < 16)]; exact hK₀_pow
    calc (eCross : ℝ)
        ≤ (2 : ℝ) ^ (1 + ε / 2) * ((Big.card : ℝ) / (a : ℝ)) ^ (ε / 2) * (m : ℝ) := heC1
      _ ≤ 4 * (1 / 16) * (m : ℝ) := by gcongr
      _ = (m : ℝ) / 4 := by ring

/-- Deleting high-degree vertices from a `Ψ`-maximizer `A` leaves `Small ⊆ A` retaining at least
half the edges and having maximum degree bounded by `K₀ * avg`. -/
private lemma almostRegular_split_high_degree
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {K₀ : ℕ} (hK₀_16 : 16 ≤ K₀) (hK₀_pow : (16 : ℝ) ≤ (K₀ : ℝ) ^ (ε / 2))
    {A : Finset V} (hA2 : 2 ≤ A.card) (hm_pos : 0 < (G.induce (A : Set V)).edgeFinset.card)
    (hA_max : ∀ B : Finset V, 2 ≤ B.card →
      ((G.induce (B : Set V)).edgeFinset.card : ℝ) / (B.card : ℝ) ^ (1 + ε / 2) ≤
      ((G.induce (A : Set V)).edgeFinset.card : ℝ) / (A.card : ℝ) ^ (1 + ε / 2)) :
    ∃ (Small : Finset V) (hSmall : Small ⊆ A), 0 < Small.card ∧
      (G.induce (A : Set V)).edgeFinset.card ≤
        2 * (G.induce (Small : Set V)).edgeFinset.card ∧
      ∀ (v : V) (hv : v ∈ Small),
        ((G.induce (A : Set V)).degree ⟨v, hSmall hv⟩ : ℝ) ≤
          (K₀ : ℝ) * (2 * ((G.induce (A : Set V)).edgeFinset.card : ℝ) / (A.card : ℝ)) := by
  classical
  let a : ℕ := A.card
  let H : SimpleGraph A := G.induce (A : Set V)
  let m : ℕ := H.edgeFinset.card
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := by exact_mod_cast (by omega : 0 < K₀)
  let avg : ℝ := 2 * (m : ℝ) / (a : ℝ)
  have havg_pos : 0 < avg := by positivity
  let Big : Finset V := A.filter fun v ↦ ∃ hv : v ∈ A, (K₀ : ℝ) * avg < (H.degree ⟨v, hv⟩ : ℝ)
  let Small : Finset V := A \ Big
  have hBig_sub : Big ⊆ A := filter_subset _ _
  have hSmall_sub : Small ⊆ A := sdiff_subset
  have hdisj_BS : Disjoint Big Small := disjoint_sdiff
  have hunion_BS : Big ∪ Small = A := union_sdiff_of_subset hBig_sub
  have hBig_card : (Big.card : ℝ) * (K₀ : ℝ) ≤ (a : ℝ) := by
    let BigA : Finset A := Finset.univ.filter fun v : A ↦ v.val ∈ Big
    have hcard_eq : BigA.card = Big.card :=
      card_bij (fun v _ ↦ v.val) (fun v hv ↦ (mem_filter.mp hv).2)
        (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, hBig_sub hv⟩, by simp [BigA, hv], rfl⟩)
    have hsum_lb : (Big.card : ℝ) * ((K₀ : ℝ) * avg) ≤ ∑ v : A, (H.degree v : ℝ) :=
      calc (Big.card : ℝ) * ((K₀ : ℝ) * avg)
          = ∑ _v ∈ BigA, ((K₀ : ℝ) * avg) := by rw [sum_const, nsmul_eq_mul, hcard_eq]
        _ ≤ ∑ v ∈ BigA, (H.degree v : ℝ) :=
            Finset.sum_le_sum fun v hv ↦ ((mem_filter.mp (mem_filter.mp hv).2).2).choose_spec.le
        _ ≤ ∑ v : A, (H.degree v : ℝ) :=
            Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.cast_nonneg _
    have hhand : ∑ v : A, (H.degree v : ℝ) = (a : ℝ) * avg := by
      have hsR : ∑ v : A, (H.degree v : ℝ) = 2 * (m : ℝ) := by
        exact_mod_cast H.sum_degrees_eq_twice_card_edges
      rw [hsR]; dsimp only [avg]; field_simp [ha_pos.ne']
    rw [hhand] at hsum_lb
    exact le_of_mul_le_mul_right (by linarith : (Big.card : ℝ) * (K₀ : ℝ) * avg ≤ (a : ℝ) * avg)
      havg_pos
  have h16Big : 16 * Big.card ≤ a :=
    (Nat.mul_le_mul_right _ hK₀_16).trans (by
      have : ((K₀ * Big.card : ℕ) : ℝ) ≤ (a : ℝ) := by push_cast; linarith
      exact_mod_cast this)
  have hsum_BS : Big.card + Small.card = a := by
    rw [← card_union_of_disjoint hdisj_BS, hunion_BS]
  have hBig_ratio : (Big.card : ℝ) / (a : ℝ) ≤ 1 / (K₀ : ℝ) := by
    rw [div_le_div_iff₀ ha_pos hK₀_pos, one_mul]; exact hBig_card
  have heBig : ((G.induce (Big : Set V)).edgeFinset.card : ℝ) ≤ (m : ℝ) / 16 := by
    by_cases hB2 : 2 ≤ Big.card
    · have hmax := hA_max Big hB2
      have hBpos : (0 : ℝ) < (Big.card : ℝ) := by exact_mod_cast (by omega : 0 < Big.card)
      have hle1 : ((G.induce (Big : Set V)).edgeFinset.card : ℝ) ≤
          (m : ℝ) * ((Big.card : ℝ) / (a : ℝ)) ^ (1 + ε / 2) := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < (Big.card : ℝ) ^ (1 + ε / 2))] at hmax
        rw [Real.div_rpow hBpos.le ha_pos.le]
        linarith [show (m : ℝ) / (a : ℝ) ^ (1 + ε / 2) * (Big.card : ℝ) ^ (1 + ε / 2) =
          (m : ℝ) * ((Big.card : ℝ) ^ (1 + ε / 2) / (a : ℝ) ^ (1 + ε / 2)) by ring]
      have hratio_le1 : (Big.card : ℝ) / (a : ℝ) ≤ 1 :=
        hBig_ratio.trans (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K₀)) hK₀_pos.le)
      have hpow_le : ((Big.card : ℝ) / (a : ℝ)) ^ (1 + ε / 2) ≤ 1 / 16 :=
        calc ((Big.card : ℝ) / (a : ℝ)) ^ (1 + ε / 2)
            ≤ ((Big.card : ℝ) / (a : ℝ)) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_ge (by positivity) hratio_le1 (by linarith)
          _ = (Big.card : ℝ) / (a : ℝ) := Real.rpow_one _
          _ ≤ 1 / (K₀ : ℝ) := hBig_ratio
          _ ≤ 1 / 16 := by
              rw [one_div_le_one_div hK₀_pos (by norm_num : (0 : ℝ) < 16)]
              exact_mod_cast hK₀_16
      calc ((G.induce (Big : Set V)).edgeFinset.card : ℝ)
          ≤ (m : ℝ) * ((Big.card : ℝ) / (a : ℝ)) ^ (1 + ε / 2) := hle1
        _ ≤ (m : ℝ) * (1 / 16) := by gcongr
        _ = (m : ℝ) / 16 := by ring
    · have hzero : (G.induce (Big : Set V)).edgeFinset.card = 0 := by
        have hch : (G.induce (Big : Set V)).edgeFinset.card ≤ (Fintype.card Big).choose 2 :=
          (G.induce (Big : Set V)).card_edgeFinset_le_card_choose_two
        rw [Fintype.card_coe] at hch
        have : Big.card.choose 2 = 0 := Nat.choose_eq_zero_of_lt (by omega)
        omega
      rw [hzero, Nat.cast_zero]; positivity
  have heCross := almostRegular_crossing_bound G hε0 hε1 hK₀_pos hK₀_pow ha_pos hSmall_sub
    hdisj_BS (by omega) hBig_ratio hA_max
  have hm_split : m = (G.induce (Big : Set V)).edgeFinset.card +
      (G.induce (Small : Set V)).edgeFinset.card +
      ((Big ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2).card := by
    have := card_edgeFinset_induce_union_disjoint G hdisj_BS
    rwa [hunion_BS] at this
  have hm₁_nat : m ≤ 2 * (G.induce (Small : Set V)).edgeFinset.card := by
    have hm_splitR : (m : ℝ) = ((G.induce (Big : Set V)).edgeFinset.card : ℝ) +
        ((G.induce (Small : Set V)).edgeFinset.card : ℝ) +
        (((Big ×ˢ Small).filter fun p ↦ G.Adj p.1 p.2).card : ℝ) := by exact_mod_cast hm_split
    exact_mod_cast (by push_cast; linarith :
      (m : ℝ) ≤ ((2 * (G.induce (Small : Set V)).edgeFinset.card : ℕ) : ℝ))
  refine ⟨Small, hSmall_sub, by omega, hm₁_nat, fun v hvSmall ↦ ?_⟩
  by_contra hgt; push Not at hgt
  exact (mem_sdiff.mp hvSmall).2 (mem_filter.mpr ⟨hSmall_sub hvSmall, hSmall_sub hvSmall, hgt⟩)

/-- Maximizer `A` of `|E(G[A])| / |A| ^ (1 + ε / 2)` over `|A| ≥ 2` and its size/edge bounds. -/
private lemma almostRegular_exists_maximizer [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {ε c : ℝ} (hε0 : 0 < ε) (hc : 0 < c)
    (hn2 : 2 ≤ Fintype.card V) (hc_n6 : (1 : ℝ) ≤ c * (Fintype.card V : ℝ) ^ (ε / 6))
    (hE : c * (Fintype.card V : ℝ) ^ (1 + ε) ≤ (G.edgeFinset.card : ℝ)) :
    ∃ A : Finset V, 2 ≤ A.card ∧
      (Fintype.card V : ℝ) ^ (ε / 3) ≤ (A.card : ℝ) ∧
      c * (A.card : ℝ) ^ (1 + ε) ≤ ((G.induce (A : Set V)).edgeFinset.card : ℝ) ∧
      ∀ B : Finset V, 2 ≤ B.card →
        ((G.induce (B : Set V)).edgeFinset.card : ℝ) / (B.card : ℝ) ^ (1 + ε / 2) ≤
        ((G.induce (A : Set V)).edgeFinset.card : ℝ) / (A.card : ℝ) ^ (1 + ε / 2) := by
  classical
  let n : ℕ := Fintype.card V
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  let cand : Finset (Finset V) := Finset.univ.filter fun A : Finset V ↦ 2 ≤ A.card
  let Ψ : Finset V → ℝ := fun A ↦
    ((G.induce (A : Set V)).edgeFinset.card : ℝ) / (A.card : ℝ) ^ (1 + ε / 2)
  have huniv_mem : (Finset.univ : Finset V) ∈ cand :=
    mem_filter.mpr ⟨mem_univ _, by simpa [n] using hn2⟩
  obtain ⟨A, hA_mem, hA_max⟩ := exists_max_image cand Ψ ⟨Finset.univ, huniv_mem⟩
  have hA2 : 2 ≤ A.card := (mem_filter.mp hA_mem).2
  let a : ℕ := A.card
  let m : ℕ := (G.induce (A : Set V)).edgeFinset.card
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 1 ≤ a)
  have hΨ_univ : c * (n : ℝ) ^ (ε / 2) ≤ Ψ Finset.univ := by
    let eU : G.induce ((Finset.univ : Finset V) : Set V) ≃g G :=
      { toFun := Subtype.val, invFun := fun v ↦ ⟨v, mem_univ v⟩,
        left_inv := fun ⟨_, _⟩ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
    dsimp only [Ψ]
    rw [eU.card_edgeFinset_eq, card_univ,
      le_div_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) ^ (1 + ε / 2))]
    calc c * (n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 + ε / 2)
        = c * ((n : ℝ) ^ (ε / 2) * (n : ℝ) ^ (1 + ε / 2)) := by ring
      _ = c * (n : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add hn_pos]; congr 2; ring
      _ ≤ (G.edgeFinset.card : ℝ) := hE
  have hΨA : c * (n : ℝ) ^ (ε / 2) ≤ (m : ℝ) / (a : ℝ) ^ (1 + ε / 2) :=
    hΨ_univ.trans (hA_max Finset.univ huniv_mem)
  have ha_lb : (n : ℝ) ^ (ε / 3) ≤ (a : ℝ) := by
    have hm_le : m ≤ a ^ 2 := by
      have hch : m ≤ (Fintype.card A).choose 2 :=
        (G.induce (A : Set V)).card_edgeFinset_le_card_choose_two
      rw [Fintype.card_coe, Nat.choose_two_right] at hch
      exact hch.trans ((Nat.div_le_self _ 2).trans (by nlinarith [Nat.sub_le a 1]))
    have hΨ_ub : (m : ℝ) / (a : ℝ) ^ (1 + ε / 2) ≤ (a : ℝ) :=
      calc (m : ℝ) / (a : ℝ) ^ (1 + ε / 2)
          ≤ ((a : ℝ) ^ (2 : ℝ)) / (a : ℝ) ^ (1 + ε / 2) := by gcongr; exact_mod_cast hm_le
        _ = (a : ℝ) ^ (1 - ε / 2) := by rw [← Real.rpow_sub ha_pos]; congr 1; ring
        _ ≤ (a : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le ha1R (by linarith)
        _ = (a : ℝ) := Real.rpow_one _
    calc (n : ℝ) ^ (ε / 3) = 1 * (n : ℝ) ^ (ε / 3) := (one_mul _).symm
      _ ≤ (c * (n : ℝ) ^ (ε / 6)) * (n : ℝ) ^ (ε / 3) := by gcongr
      _ = c * ((n : ℝ) ^ (ε / 6) * (n : ℝ) ^ (ε / 3)) := by ring
      _ = c * (n : ℝ) ^ (ε / 2) := by rw [← Real.rpow_add hn_pos]; congr 2; ring
      _ ≤ (a : ℝ) := hΨA.trans hΨ_ub
  have hm_lb : c * (a : ℝ) ^ (1 + ε) ≤ (m : ℝ) := by
    have hna : (a : ℝ) ^ (ε / 2) ≤ (n : ℝ) ^ (ε / 2) :=
      Real.rpow_le_rpow (by positivity) (by exact_mod_cast card_le_univ A) (by positivity)
    have h2 := (le_div_iff₀ (by positivity : (0 : ℝ) < (a : ℝ) ^ (1 + ε / 2))).mp
      ((mul_le_mul_of_nonneg_left hna hc.le).trans hΨA)
    calc c * (a : ℝ) ^ (1 + ε)
        = c * ((a : ℝ) ^ (ε / 2) * (a : ℝ) ^ (1 + ε / 2)) := by
          rw [← Real.rpow_add ha_pos]; congr 2; ring
      _ = c * (a : ℝ) ^ (ε / 2) * (a : ℝ) ^ (1 + ε / 2) := by ring
      _ ≤ (m : ℝ) := h2
  exact ⟨A, hA2, ha_lb, hm_lb, fun B hB ↦ hA_max B (mem_filter.mpr ⟨mem_univ _, hB⟩)⟩

/-- **Erdős–Simonovits / Jiang–Seiver Almost-Regularization Lemma**: for every `0 < ε < 1`,
there exist `K ≥ 1` and `δ > 0` (depending only on `ε`) such that for every `c > 0`, every
sufficiently large finite graph `G` on `n` vertices with at least `c * n ^ (1 + ε)` edges
contains a nonempty `(K, d)`-almost-regular induced subgraph `G[S]` with `|S| ≥ n ^ δ`,
`|E(G[S])| ≥ δ * c * |S| ^ (1 + ε)`, and `d ≥ δ * c * |S| ^ ε`. -/
theorem exists_almostRegular_inducedSubgraph {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ (K : ℕ) (δ : ℝ), 1 ≤ K ∧ 0 < δ ∧
      ∀ {c : ℝ}, 0 < c →
        ∃ N₀ : ℕ, ∀ {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
          N₀ ≤ Fintype.card V →
          c * (Fintype.card V : ℝ) ^ (1 + ε) ≤ (G.edgeFinset.card : ℝ) →
          ∃ (S : Finset V) (d : ℕ), S.Nonempty ∧
            (Fintype.card V : ℝ) ^ δ ≤ (S.card : ℝ) ∧
            δ * c * (S.card : ℝ) ^ (1 + ε) ≤ ((G.induce (S : Set V)).edgeFinset.card : ℝ) ∧
            δ * c * (S.card : ℝ) ^ ε ≤ (d : ℝ) ∧
            (G.induce (S : Set V)).IsAlmostRegular K d := by
  let K₀ : ℕ := max 16 ⌈(16 : ℝ) ^ (2 / ε)⌉₊
  have hK₀_16 : 16 ≤ K₀ := le_max_left _ _
  have hK₀_pow : (16 : ℝ) ≤ (K₀ : ℝ) ^ (ε / 2) := by
    have hle : (16 : ℝ) ^ (2 / ε) ≤ (K₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 16 ⌈(16 : ℝ) ^ (2 / ε)⌉₊)
    calc (16 : ℝ) = ((16 : ℝ) ^ (2 / ε)) ^ (ε / 2) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 16)]
          rw [show (2 / ε) * (ε / 2) = 1 by field_simp, Real.rpow_one]
      _ ≤ (K₀ : ℝ) ^ (ε / 2) := Real.rpow_le_rpow (by positivity) hle (by positivity)
  let K : ℕ := 16 * K₀
  let δ : ℝ := min (1 / 16) (ε ^ 2 / 4)
  refine ⟨K, δ, by omega, lt_min (by norm_num) (by positivity), fun {c} hc ↦ ?_⟩
  refine ⟨max 2 ⌈(16 / c) ^ (12 / ε ^ 2)⌉₊, fun {V} _ G _ hn hE ↦ ?_⟩
  classical
  let n : ℕ := Fintype.card V
  have hn2 : 2 ≤ n := (le_max_left _ _).trans hn
  have hn1R : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_large : (16 : ℝ) ≤ c * (n : ℝ) ^ (ε ^ 2 / 12) := by
    have hle : (16 / c) ^ (12 / ε ^ 2) ≤ (n : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hn)
    have h1 : 16 / c ≤ (n : ℝ) ^ (ε ^ 2 / 12) :=
      calc 16 / c = ((16 / c) ^ (12 / ε ^ 2)) ^ (ε ^ 2 / 12) := by
            rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 16 / c)]
            rw [show (12 / ε ^ 2) * (ε ^ 2 / 12) = 1 by field_simp, Real.rpow_one]
        _ ≤ (n : ℝ) ^ (ε ^ 2 / 12) := Real.rpow_le_rpow (by positivity) hle (by positivity)
    linarith [(div_le_iff₀ hc).mp h1]
  have hc_n6 : (1 : ℝ) ≤ c * (n : ℝ) ^ (ε / 6) :=
    calc (1 : ℝ) ≤ 16 := by norm_num
      _ ≤ c * (n : ℝ) ^ (ε ^ 2 / 12) := hn_large
      _ ≤ c * (n : ℝ) ^ (ε / 6) := by
          have : ε ^ 2 / 12 ≤ ε / 6 := by nlinarith
          gcongr
  obtain ⟨A, hA2, ha_lb, hm_lb, hA_max⟩ :=
    almostRegular_exists_maximizer G hε0 hc hn2 hc_n6 hE
  let a : ℕ := A.card
  let m : ℕ := (G.induce (A : Set V)).edgeFinset.card
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hm_posR : (0 : ℝ) < (m : ℝ) := lt_of_lt_of_le (by positivity) hm_lb
  have hm_pos : 0 < m := by exact_mod_cast hm_posR
  obtain ⟨Small, hSmall_sub, hs_pos, hm₁_nat, hSmall_deg⟩ :=
    almostRegular_split_high_degree G hε0 hε1 hK₀_16 hK₀_pow hA2 hm_pos hA_max
  let m₁ : ℕ := (G.induce (Small : Set V)).edgeFinset.card
  let s : ℕ := Small.card
  have hs_le_a : s ≤ a := card_le_card hSmall_sub
  have ha_eps_lb : (n : ℝ) ^ (ε ^ 2 / 3) ≤ (a : ℝ) ^ ε :=
    calc (n : ℝ) ^ (ε ^ 2 / 3) = ((n : ℝ) ^ (ε / 3)) ^ ε := by
          rw [← Real.rpow_mul hn_pos.le]; congr 1; ring
      _ ≤ (a : ℝ) ^ ε := Real.rpow_le_rpow (by positivity) ha_lb hε0.le
  have hm₁_ge_4s : 4 * s ≤ m₁ := by
    have hc_n3 : (8 : ℝ) ≤ c * (n : ℝ) ^ (ε ^ 2 / 3) :=
      calc (8 : ℝ) ≤ 16 := by norm_num
        _ ≤ c * (n : ℝ) ^ (ε ^ 2 / 12) := hn_large
        _ ≤ c * (n : ℝ) ^ (ε ^ 2 / 3) := by
            have : ε ^ 2 / 12 ≤ ε ^ 2 / 3 := by nlinarith
            gcongr
    have hm₁_lb : (m : ℝ) / 2 ≤ (m₁ : ℝ) := by
      have : (m : ℝ) ≤ 2 * (m₁ : ℝ) := by exact_mod_cast hm₁_nat
      linarith
    have hm₁_4a : 4 * (a : ℝ) ≤ (m₁ : ℝ) :=
      calc 4 * (a : ℝ) = (8 / 2) * (a : ℝ) := by ring
        _ ≤ (c * (n : ℝ) ^ (ε ^ 2 / 3) / 2) * (a : ℝ) := by gcongr
        _ ≤ (c * (a : ℝ) ^ ε / 2) * (a : ℝ) := by gcongr
        _ = c * ((a : ℝ) ^ (1 : ℝ) * (a : ℝ) ^ ε) / 2 := by rw [Real.rpow_one]; ring
        _ = c * (a : ℝ) ^ (1 + ε) / 2 := by rw [← Real.rpow_add ha_pos]
        _ ≤ (m : ℝ) / 2 := by gcongr
        _ ≤ (m₁ : ℝ) := hm₁_lb
    have hSa : (s : ℝ) ≤ (a : ℝ) := by exact_mod_cast hs_le_a
    exact_mod_cast (by push_cast; linarith : ((4 * s : ℕ) : ℝ) ≤ (m₁ : ℝ))
  let d : ℕ := m₁ / (2 * s)
  have hd_pos : 1 ≤ d := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have h2sd_le : 2 * s * d ≤ m₁ := Nat.mul_div_le m₁ (2 * s)
  have hm₁_le_4sd : m₁ ≤ 4 * s * d := by
    have hmod : m₁ % (2 * s) < 2 * s := Nat.mod_lt m₁ (by omega)
    have hdiv : 2 * s * d + m₁ % (2 * s) = m₁ := Nat.div_add_mod m₁ (2 * s)
    have h2s_le : 2 * s ≤ 2 * s * d := Nat.le_mul_of_pos_right _ hd_pos
    have h4 : 4 * s * d = 2 * s * d + 2 * s * d := by ring
    omega
  have hm_le_8ad : m ≤ 8 * a * d := by nlinarith
  obtain ⟨S, hS_sub, hSne, hS_deg_lb, hS_edges⟩ :=
    exists_subset_induce_degree_ge_and_edges_ge G Small (by nlinarith : d * s < m₁)
  have hS_sub_A : S ⊆ A := hS_sub.trans hSmall_sub
  have hS_le_a : S.card ≤ a := card_le_card hS_sub_A
  have hS_edges_half : m₁ ≤ 2 * (G.induce (S : Set V)).edgeFinset.card := by
    have hsub : d * (s - S.card) ≤ d * s := Nat.mul_le_mul_left d (Nat.sub_le s S.card)
    have h2ds : 2 * (d * s) ≤ m₁ := by linarith [show 2 * (d * s) = 2 * s * d by ring]
    change m₁ ≤ (G.induce (S : Set V)).edgeFinset.card + d * (s - S.card) at hS_edges
    omega
  have hd_lb_a : (c / 8) * (a : ℝ) ^ ε ≤ (d : ℝ) := by
    have h1 : (a : ℝ) * (c * (a : ℝ) ^ ε) ≤ (a : ℝ) * (8 * (d : ℝ)) :=
      calc (a : ℝ) * (c * (a : ℝ) ^ ε)
          = c * ((a : ℝ) ^ (1 : ℝ) * (a : ℝ) ^ ε) := by rw [Real.rpow_one]; ring
        _ = c * (a : ℝ) ^ (1 + ε) := by rw [← Real.rpow_add ha_pos]
        _ ≤ (m : ℝ) := hm_lb
        _ ≤ ((8 * a * d : ℕ) : ℝ) := by exact_mod_cast hm_le_8ad
        _ = (a : ℝ) * (8 * (d : ℝ)) := by push_cast; ring
    linarith [le_of_mul_le_mul_left h1 ha_pos]
  have hAR : (G.induce (S : Set V)).IsAlmostRegular K d := fun ⟨v, hvS⟩ ↦ by
    refine ⟨hS_deg_lb ⟨v, hvS⟩, ?_⟩
    have havg_le : 2 * (m : ℝ) / (a : ℝ) ≤ 16 * (d : ℝ) := by
      rw [div_le_iff₀ ha_pos]
      have hR : (m : ℝ) ≤ ((8 * a * d : ℕ) : ℝ) := by exact_mod_cast hm_le_8ad
      push_cast at hR; linarith
    have hR : ((G.induce (S : Set V)).degree ⟨v, hvS⟩ : ℝ) ≤ ((K * d : ℕ) : ℝ) :=
      calc ((G.induce (S : Set V)).degree ⟨v, hvS⟩ : ℝ)
          ≤ ((G.induce (A : Set V)).degree ⟨v, hS_sub_A hvS⟩ : ℝ) := by
            exact_mod_cast degree_induce_le_of_subset G hS_sub_A hvS
        _ ≤ (K₀ : ℝ) * (2 * (m : ℝ) / (a : ℝ)) := hSmall_deg v (hS_sub hvS)
        _ ≤ (K₀ : ℝ) * (16 * (d : ℝ)) := by gcongr
        _ = ((K * d : ℕ) : ℝ) := by push_cast [K]; ring
    exact_mod_cast hR
  have hS_card_lb : (n : ℝ) ^ δ ≤ (S.card : ℝ) := by
    obtain ⟨v₀, hv₀⟩ := hSne
    have hd_lt_S : d < S.card := lt_of_le_of_lt (hS_deg_lb ⟨v₀, hv₀⟩) (by
      have hlt : (G.induce (S : Set V)).degree ⟨v₀, hv₀⟩ < Fintype.card S :=
        (G.induce (S : Set V)).degree_lt_card_verts ⟨v₀, hv₀⟩
      rwa [Fintype.card_coe] at hlt)
    have h1_le : (1 : ℝ) ≤ (c / 16) * (n : ℝ) ^ (ε ^ 2 / 12) := by linarith
    calc (n : ℝ) ^ δ
        ≤ (n : ℝ) ^ (ε ^ 2 / 4) := Real.rpow_le_rpow_of_exponent_le hn1R (min_le_right _ _)
      _ = 1 * (n : ℝ) ^ (ε ^ 2 / 4) := (one_mul _).symm
      _ ≤ ((c / 16) * (n : ℝ) ^ (ε ^ 2 / 12)) * (n : ℝ) ^ (ε ^ 2 / 4) := by gcongr
      _ = (c / 16) * ((n : ℝ) ^ (ε ^ 2 / 12) * (n : ℝ) ^ (ε ^ 2 / 4)) := by ring
      _ = (c / 16) * (n : ℝ) ^ (ε ^ 2 / 3) := by rw [← Real.rpow_add hn_pos]; congr 2; ring
      _ ≤ (c / 8) * (n : ℝ) ^ (ε ^ 2 / 3) := by gcongr; norm_num
      _ ≤ (c / 8) * (a : ℝ) ^ ε := by gcongr
      _ ≤ (d : ℝ) := hd_lb_a
      _ ≤ (S.card : ℝ) := by exact_mod_cast hd_lt_S.le
  have hδ_le16 : δ ≤ 1 / 16 := min_le_left _ _
  have hS_edges_lb :
      δ * c * (S.card : ℝ) ^ (1 + ε) ≤ ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
    have hpow : (S.card : ℝ) ^ (1 + ε) ≤ (a : ℝ) ^ (1 + ε) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hS_le_a) (by positivity)
    have hm_le_4S : (m : ℝ) ≤ 4 * ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by
      exact_mod_cast (by omega : m ≤ 4 * (G.induce (S : Set V)).edgeFinset.card)
    calc δ * c * (S.card : ℝ) ^ (1 + ε)
        ≤ (1 / 4) * c * (a : ℝ) ^ (1 + ε) :=
          mul_le_mul (by nlinarith) hpow (by positivity) (by positivity)
      _ = c * (a : ℝ) ^ (1 + ε) / 4 := by ring
      _ ≤ (m : ℝ) / 4 := by gcongr
      _ ≤ ((G.induce (S : Set V)).edgeFinset.card : ℝ) := by linarith
  have hd_lb : δ * c * (S.card : ℝ) ^ ε ≤ (d : ℝ) :=
    (mul_le_mul (by nlinarith : δ * c ≤ c / 8)
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hS_le_a) hε0.le)
      (by positivity) (by positivity)).trans hd_lb_a
  exact ⟨S, d, hSne, hS_card_lb, hS_edges_lb, hd_lb, hAR⟩

end AlmostRegularization

/-! ### Bipartite tree embedding from minimum and average degree -/

section BipartiteTreeEmbedding

private lemma fin_two_ne_iff (a b : Fin 2) : a ≠ b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  fin_cases a <;> fin_cases b <;> decide

/-- **Greedy bipartite tree embedding from minimum degree**: if `H` is a nonempty finite bipartite
graph with bipartition `(A, B)` (`H.IsBipartiteWith A B`) and minimum degree at least
`max 1 (|V(T)| - 1)`, then every nonempty finite tree `T` equipped with a 2-coloring `c` embeds
into `H` sending color `0` into `A` and color `1` into `B`. -/
theorem exists_copy_isTree_of_isBipartiteWith_of_le_degree
    {W T_V : Type*} [Fintype W] [Nonempty W] [Fintype T_V] [Nonempty T_V]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    {A B : Set W} (hbip : H.IsBipartiteWith A B)
    {T : SimpleGraph T_V} (hT : T.IsTree) (c : T.Coloring (Fin 2))
    (hdeg : ∀ v : W, max 1 (Fintype.card T_V - 1) ≤ H.degree v) :
    ∃ f : T.Copy H, ∀ x : T_V, (c x = 0 → f x ∈ A) ∧ (c x = 1 → f x ∈ B) := by
  classical
  obtain ⟨k, hk⟩ : ∃ k : ℕ, Fintype.card T_V = k := ⟨_, rfl⟩
  induction k generalizing T_V with
  | zero => exact False.elim (Nat.ne_of_gt Fintype.card_pos hk)
  | succ k ih =>
    cases k with
    | zero =>
      have hsub : Subsingleton T_V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      obtain ⟨v₀⟩ := ‹Nonempty W›
      have hv₀_deg : 1 ≤ (H.neighborFinset v₀).card := by
        rw [card_neighborFinset_eq_degree]; exact (le_max_left _ _).trans (hdeg v₀)
      obtain ⟨w₀, hw₀⟩ := card_pos.mp (by omega : 0 < (H.neighborFinset v₀).card)
      obtain ⟨a₀, ha₀, b₀, hb₀⟩ : ∃ a₀ ∈ A, ∃ b₀ ∈ B, True := by
        rcases hbip.mem_of_adj ((mem_neighborFinset H v₀ w₀).mp hw₀) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨v₀, h1, w₀, h2, trivial⟩
        · exact ⟨w₀, h2, v₀, h1, trivial⟩
      let ffun : T_V → W := fun x ↦ if c x = 0 then a₀ else b₀
      refine ⟨⟨⟨ffun, fun {x y} hxy ↦ False.elim (T.ne_of_adj hxy (Subsingleton.elim x y))⟩,
        fun x y _ ↦ Subsingleton.elim x y⟩, fun x ↦ ?_⟩
      change (c x = 0 → ffun x ∈ A) ∧ (c x = 1 → ffun x ∈ B)
      exact ⟨fun h0 ↦ by simp [ffun, h0, ha₀], fun h1 ↦ by simp [ffun, h1, hb₀]⟩
    | succ m =>
      have hnt : Nontrivial T_V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
      obtain ⟨ℓ, hℓdeg⟩ := hT.exists_vert_degree_one_of_nontrivial
      obtain ⟨p, hℓp, hℓuniq⟩ := degree_eq_one_iff_existsUnique_adj.mp hℓdeg
      let T' : SimpleGraph ({ℓ}ᶜ : Set T_V) := T.induce ({ℓ}ᶜ : Set T_V)
      have hT'_tree : T'.IsTree :=
        ⟨hT.connected.induce_compl_singleton_of_degree_eq_one hℓdeg, hT.isAcyclic.induce _⟩
      have hp_mem : p ∈ ({ℓ}ᶜ : Set T_V) := Set.mem_compl_singleton_iff.mpr hℓp.ne.symm
      have hT'_ne : Nonempty ({ℓ}ᶜ : Set T_V) := ⟨⟨p, hp_mem⟩⟩
      have hT'_card : Fintype.card ({ℓ}ᶜ : Set T_V) = m + 1 := by
        have h1 := Fintype.card_subtype_compl (fun x : T_V ↦ x ∈ ({ℓ} : Set T_V))
        have h2 : Fintype.card ({ℓ} : Set T_V) = 1 := Fintype.card_unique
        change Fintype.card {x : T_V // ¬ x ∈ ({ℓ} : Set T_V)} = m + 1
        rw [h1, h2, hk]; omega
      let c' : T'.Coloring (Fin 2) := c.comp (Embedding.induce ({ℓ}ᶜ : Set T_V)).toHom
      have hdeg' : ∀ v : W, max 1 (Fintype.card ({ℓ}ᶜ : Set T_V) - 1) ≤ H.degree v := fun v ↦
        (max_le_max_left 1 (by omega : Fintype.card ({ℓ}ᶜ : Set T_V) - 1 ≤
          Fintype.card T_V - 1)).trans (hdeg v)
      obtain ⟨f', hf'_bip⟩ := ih hT'_tree c' hdeg' hT'_card
      let vp : W := f' ⟨p, hp_mem⟩
      let used : Finset W := Finset.univ.image f'
      have hvp_mem : vp ∈ used := mem_image.mpr ⟨⟨p, hp_mem⟩, mem_univ _, rfl⟩
      have hused_card : (used.erase vp).card ≤ m := by
        have h1 : used.card ≤ m + 1 :=
          card_image_le.trans (by rw [card_univ, hT'_card])
        rw [card_erase_of_mem hvp_mem]; omega
      have hvp_deg : m + 1 ≤ (H.neighborFinset vp).card := by
        rw [card_neighborFinset_eq_degree]
        have := (le_max_right 1 (Fintype.card T_V - 1)).trans (hdeg vp); omega
      obtain ⟨y, hy⟩ := card_pos.mp (by
        have := Finset.le_card_sdiff (used.erase vp) (H.neighborFinset vp); omega :
        0 < (H.neighborFinset vp \ used.erase vp).card)
      rw [mem_sdiff, mem_neighborFinset] at hy
      obtain ⟨hadj_py, hy_not_er⟩ := hy
      have hy_not_used : y ∉ used := fun hyu ↦ hy_not_er (mem_erase.mpr ⟨hadj_py.ne.symm, hyu⟩)
      let ffun : T_V → W := fun x ↦
        if hx : x = ℓ then y else f' ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩
      have hfinj : Function.Injective ffun := fun x₁ x₂ heq ↦ by
        dsimp only [ffun] at heq
        by_cases h1 : x₁ = ℓ <;> by_cases h2 : x₂ = ℓ
        · exact h1.trans h2.symm
        · simp only [h1, ↓reduceDIte, h2] at heq
          exact False.elim (hy_not_used (mem_image.mpr
            ⟨⟨x₂, Set.mem_compl_singleton_iff.mpr h2⟩, mem_univ _, heq.symm⟩))
        · simp only [h1, ↓reduceDIte, h2] at heq
          exact False.elim (hy_not_used (mem_image.mpr
            ⟨⟨x₁, Set.mem_compl_singleton_iff.mpr h1⟩, mem_univ _, heq⟩))
        · simp only [h1, ↓reduceDIte, h2] at heq
          exact congrArg Subtype.val (f'.injective heq)
      have hfhom : ∀ {x₁ x₂ : T_V}, T.Adj x₁ x₂ → H.Adj (ffun x₁) (ffun x₂) := by
        intro x₁ x₂ h12; dsimp only [ffun]
        by_cases h1 : x₁ = ℓ
        · subst h1; have hxp := hℓuniq x₂ h12; subst hxp
          simp only [↓reduceDIte, hℓp.ne.symm]; exact hadj_py.symm
        · by_cases h2 : x₂ = ℓ
          · subst h2; have hxp := hℓuniq x₁ h12.symm; subst hxp
            simp only [↓reduceDIte, hℓp.ne.symm]; exact hadj_py
          · simp only [h1, ↓reduceDIte, h2]
            exact f'.toHom.map_rel (show T'.Adj ⟨x₁, Set.mem_compl_singleton_iff.mpr h1⟩
              ⟨x₂, Set.mem_compl_singleton_iff.mpr h2⟩ from h12)
      refine ⟨⟨⟨ffun, hfhom⟩, hfinj⟩, fun x ↦ ?_⟩
      change (c x = 0 → ffun x ∈ A) ∧ (c x = 1 → ffun x ∈ B)
      by_cases hx : x = ℓ
      · rw [hx]; simp only [ffun, ↓reduceDIte]
        rcases (fin_two_ne_iff (c ℓ) (c p)).mp (c.valid hℓp) with ⟨h0, h1⟩ | ⟨h1, h0⟩
        · have hvpB : vp ∈ B := (hf'_bip ⟨p, hp_mem⟩).2 h1
          have hyA : y ∈ A := (hbip.mem_of_adj hadj_py).elim
            (fun h ↦ False.elim (Set.disjoint_left.mp hbip.disjoint h.1 hvpB)) And.right
          exact ⟨fun _ ↦ hyA, fun h ↦ False.elim (by rw [h0] at h; exact zero_ne_one h)⟩
        · have hvpA : vp ∈ A := (hf'_bip ⟨p, hp_mem⟩).1 h0
          have hyB : y ∈ B := (hbip.mem_of_adj hadj_py).elim And.right
            (fun h ↦ False.elim (Set.disjoint_left.mp hbip.disjoint hvpA h.1))
          exact ⟨fun h ↦ False.elim (by rw [h1] at h; exact one_ne_zero h), fun _ ↦ hyB⟩
      · simp only [ffun, hx, ↓reduceDIte]
        exact hf'_bip ⟨x, Set.mem_compl_singleton_iff.mpr hx⟩

/-- **Bipartite tree embedding from average degree (strict threshold)**: if `U` and `W` are
disjoint finite subsets of `V` with strictly more than `(|U| + |W|) * (|V(T)| - 1)` crossing
edges in `G`, then every nonempty finite tree `T` with a 2-coloring `c` admits a copy in `G`
sending color `0` into `U` and color `1` into `W`. -/
theorem exists_copy_isTree_respecting_bipartition_of_gt {V T_V : Type*}
    [Fintype T_V] [Nonempty T_V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Finset V} (hdisj : Disjoint U W)
    {T : SimpleGraph T_V} (hT : T.IsTree) (c : T.Coloring (Fin 2))
    (hcard : (U.card + W.card) * (Fintype.card T_V - 1) <
      ((U ×ˢ W).filter fun p ↦ G.Adj p.1 p.2).card) :
    ∃ f : T.Copy G, ∀ x : T_V, (c x = 0 → f x ∈ U) ∧ (c x = 1 → f x ∈ W) := by
  classical
  let G' : SimpleGraph V := G.between (U : Set V) (W : Set V)
  let H : SimpleGraph (U ∪ W : Finset V) := G'.induce ((U ∪ W : Finset V) : Set V)
  have hU0 : (G'.induce (U : Set V)).edgeFinset = ∅ := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; simp only [mem_edgeFinset, mem_edgeSet, notMem_empty, iff_false]
    rintro ⟨_, ⟨_, hbW⟩ | ⟨haW, _⟩⟩
    · exact Finset.disjoint_left.mp hdisj hb hbW
    · exact Finset.disjoint_left.mp hdisj ha haW
  have hW0 : (G'.induce (W : Set V)).edgeFinset = ∅ := by
    ext ⟨⟨a, ha⟩, ⟨b, hb⟩⟩; simp only [mem_edgeFinset, mem_edgeSet, notMem_empty, iff_false]
    rintro ⟨_, ⟨haU, _⟩ | ⟨_, hbU⟩⟩
    · exact Finset.disjoint_left.mp hdisj haU ha
    · exact Finset.disjoint_left.mp hdisj hbU hb
  have hfilt : ((U ×ˢ W).filter fun p ↦ G'.Adj p.1 p.2) =
      ((U ×ˢ W).filter fun p ↦ G.Adj p.1 p.2) := by
    ext ⟨u, w⟩; simp only [mem_filter, mem_product, G', between_adj, mem_coe]
    exact ⟨fun ⟨h, h'⟩ ↦ ⟨h, h'.1⟩, fun ⟨h, hadj⟩ ↦ ⟨h, hadj, Or.inl h⟩⟩
  have hH_edges : (Fintype.card T_V - 1) * Fintype.card (U ∪ W : Finset V) <
      H.edgeFinset.card := by
    change _ < (G'.induce ((U ∪ W : Finset V) : Set V)).edgeFinset.card
    rw [card_edgeFinset_induce_union_disjoint G' hdisj, hU0, hW0, hfilt, card_empty, card_empty,
      zero_add, zero_add, Fintype.card_coe, card_union_of_disjoint hdisj, mul_comm]
    exact hcard
  obtain ⟨S, hSne, hSmin⟩ := exists_induce_minDegree_ge_of_card_edgeFinset_gt hH_edges
  have hS_ne : Nonempty S := S.nonempty_coe_sort.mpr hSne
  let K : SimpleGraph S := H.induce (S : Set (U ∪ W : Finset V))
  have hK_bip : K.IsBipartiteWith {v : S | v.val.val ∈ U} {v : S | v.val.val ∈ W} :=
    ⟨Set.disjoint_left.mpr fun _ hvA hvB ↦ Finset.disjoint_left.mp hdisj hvA hvB,
      fun _ _ hvw ↦ hvw.2⟩
  have hK_deg : ∀ v : S, max 1 (Fintype.card T_V - 1) ≤ K.degree v := fun v ↦ by
    have h1 : Fintype.card T_V - 1 + 1 ≤ K.degree v := hSmin.trans (K.minDegree_le_degree v)
    have hTpos : 1 ≤ Fintype.card T_V := Fintype.card_pos
    omega
  obtain ⟨fK, hfK⟩ := exists_copy_isTree_of_isBipartiteWith_of_le_degree hK_bip hT c hK_deg
  exact ⟨⟨⟨fun x ↦ (fK x).val.val, fun {x y} hxy ↦ (fK.toHom.map_rel hxy).1⟩,
    fun x y heq ↦ fK.injective (Subtype.ext (Subtype.ext heq))⟩, fun x ↦ hfK x⟩

/-- **Bipartite tree embedding from average degree**: if `U` and `W` are disjoint finite subsets
of `V` with at least one of `U`, `W` nonempty and at least `(|U| + |W|) * |V(T)|` crossing edges
in `G`, then every nonempty finite tree `T` with a 2-coloring `c` admits a copy in `G` sending
color `0` into `U` and color `1` into `W`. -/
theorem exists_copy_isTree_respecting_bipartition {V T_V : Type*}
    [Fintype T_V] [Nonempty T_V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Finset V} (hdisj : Disjoint U W) (hUW : U.Nonempty ∨ W.Nonempty)
    {T : SimpleGraph T_V} (hT : T.IsTree) (c : T.Coloring (Fin 2))
    (hcard : (U.card + W.card) * Fintype.card T_V ≤
      ((U ×ˢ W).filter fun p ↦ G.Adj p.1 p.2).card) :
    ∃ f : T.Copy G, ∀ x : T_V, (c x = 0 → f x ∈ U) ∧ (c x = 1 → f x ∈ W) := by
  have hpos : 0 < U.card + W.card := hUW.elim
    (fun hU ↦ Nat.add_pos_left (card_pos.mpr hU) _)
    (fun hW ↦ Nat.add_pos_right _ (card_pos.mpr hW))
  have hTpos : 0 < Fintype.card T_V := Fintype.card_pos
  have hstrict : (U.card + W.card) * (Fintype.card T_V - 1) <
      ((U ×ˢ W).filter fun p ↦ G.Adj p.1 p.2).card :=
    lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left (by omega) hpos) hcard
  exact exists_copy_isTree_respecting_bipartition_of_gt hdisj hT c hstrict

end BipartiteTreeEmbedding

end SimpleGraph
