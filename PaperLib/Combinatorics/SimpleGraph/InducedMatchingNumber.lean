module

public import PaperLib.Combinatorics.SimpleGraph.InducedMatching
public import PaperLib.Combinatorics.SimpleGraph.MatchingNumber

import PaperLib.Combinatorics.ExtremalGraphTheory.InducedMatching
import TauCeti.Combinatorics.SimpleGraph.Sum

/-!
# Induced Matching Number and Maximum Induced Matchings of Simple Graphs

This module defines vertex saturation under edge sets (`SimpleGraph.IsMatchingSaturated`), finite
`n`-edge induced matchings (`SimpleGraph.IsNInducedMatching`), the induced matching number
(`SimpleGraph.inducedMatchingNumber`), and maximum induced matchings
(`SimpleGraph.IsMaximumInducedMatching`) on simple graphs, and establishes attainment and order
characterizations on finite vertex types, cardinality bounds (`2 * im(G) ≤ |V|`), comparison with
`SimpleGraph.matchingNumber`, exact evaluations on edgeless, subsingleton, and complete graphs,
behavior under induced subgraph embeddings, induced subgraphs, and graph isomorphisms, exact
additivity over disjoint graph sums (including stability under arbitrary edgeless summands),
neighborhood-deletion lower bounds, the exact path-graph formula `im(P_n) = ⌊(n + 1) / 3⌋`, and
concrete separation witnesses (`P_4`, `P_5`, `C_4`, and nontrivial positive/zero witnesses) under
standard Lean axioms.

## Main declarations

- **Vertex saturation, `n`-edge induced matchings, and maximum induced matchings**:
  `SimpleGraph.IsMatchingSaturated`, `SimpleGraph.isMatchingSaturated_def`,
  `SimpleGraph.isMatchingSaturated_iff`, `SimpleGraph.isMatchingSaturated_empty`,
  `SimpleGraph.isMatchingSaturated_singleton_iff`, `SimpleGraph.isMatchingSaturated_insert_iff`,
  `SimpleGraph.IsNInducedMatching`, `SimpleGraph.isNInducedMatching_def`,
  `SimpleGraph.isNInducedMatching_iff`, `SimpleGraph.IsNInducedMatching.isInducedMatching`,
  `SimpleGraph.IsNInducedMatching.card_eq`, `SimpleGraph.isNInducedMatching_empty`,
  `SimpleGraph.IsNInducedMatching.of_embedding`, `SimpleGraph.Embedding.isInducedMatching_iff`,
  `SimpleGraph.inducedMatchingNumber`, `SimpleGraph.inducedMatchingNumber_def`,
  `SimpleGraph.IsMaximumInducedMatching`, `SimpleGraph.isMaximumInducedMatching_def`,
  `SimpleGraph.isMaximumInducedMatching_iff`.
- **Finite attainment, characterizations, evaluations, and bounds**:
  `SimpleGraph.two_mul_card_le_natCard_of_isInducedMatching`,
  `SimpleGraph.bddAbove_isNInducedMatching`,
  `SimpleGraph.IsInducedMatching.ncard_le_inducedMatchingNumber`,
  `SimpleGraph.IsInducedMatching.card_le_inducedMatchingNumber`,
  `SimpleGraph.exists_isInducedMatching_ncard_eq_inducedMatchingNumber`,
  `SimpleGraph.exists_isNInducedMatching_inducedMatchingNumber`,
  `SimpleGraph.isMaximumInducedMatching_iff_ncard_eq`,
  `SimpleGraph.exists_isMaximumInducedMatching`,
  `SimpleGraph.le_inducedMatchingNumber_iff`, `SimpleGraph.inducedMatchingNumber_le_iff`,
  `SimpleGraph.inducedMatchingNumber_eq_iff`, `SimpleGraph.inducedMatchingNumber_bot`,
  `SimpleGraph.inducedMatchingNumber_of_subsingleton`,
  `SimpleGraph.inducedMatchingNumber_of_isEmpty`,
  `SimpleGraph.inducedMatchingNumber_eq_zero_iff`, `SimpleGraph.inducedMatchingNumber_pos_iff`,
  `SimpleGraph.two_mul_inducedMatchingNumber_le_natCard`,
  `SimpleGraph.two_mul_inducedMatchingNumber_le_card`,
  `SimpleGraph.inducedMatchingNumber_top_of_two_le`,
  `SimpleGraph.inducedMatchingNumber_le_matchingNumber`.
- **Functoriality, disjoint sums, neighborhood deletion, paths, and witnesses**:
  `SimpleGraph.Embedding.inducedMatchingNumber_le`,
  `SimpleGraph.inducedMatchingNumber_induce_le`,
  `SimpleGraph.Iso.inducedMatchingNumber_eq`, `SimpleGraph.inducedMatchingNumber_sum`,
  `SimpleGraph.inducedMatchingNumber_sum_bot`, `SimpleGraph.inducedMatchingNumber_bot_sum`,
  `SimpleGraph.succ_inducedMatchingNumber_induce_compl_union_le`,
  `SimpleGraph.succ_inducedMatchingNumber_induce_compl_closedNeighbor_le`,
  `SimpleGraph.inducedMatchingNumber_pathGraph`,
  `SimpleGraph.inducedMatchingNumber_pathGraph_four`,
  `SimpleGraph.inducedMatchingNumber_pathGraph_five`,
  `SimpleGraph.inducedMatchingNumber_cycleGraph_four`,
  `SimpleGraph.exists_nontrivial_inducedMatchingNumber_pos`,
  `SimpleGraph.exists_nontrivial_inducedMatchingNumber_eq_zero`.

## References

* Tayo Charles Adefokun, Opeoluwa Lawrence Ogundipe, Deborah Olayide Ajayi, *On the Maximum
  Induced Matching Number of a Stacked-book graph*, arXiv:2209.10855 (2022) (source licensed
  under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Vertex Saturation, Induced Matching Number, and Maximum Induced Matchings -/

section Defs

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex `v : V` is **saturated** by an edge set `M : Set (Sym2 V)` if `v` belongs to some edge
`e ∈ M`. -/
def IsMatchingSaturated (M : Set (Sym2 V)) (v : V) : Prop :=
  ∃ e ∈ M, v ∈ e

/-- Definitional expansion of `SimpleGraph.IsMatchingSaturated`. -/
lemma isMatchingSaturated_def (M : Set (Sym2 V)) (v : V) :
    IsMatchingSaturated M v = (∃ e ∈ M, v ∈ e) :=
  (rfl)

-- `@[simp]` omitted so empty/singleton/insert simp lemmas remain in `simpNF`.
/-- Logical characterization of `SimpleGraph.IsMatchingSaturated`. -/
@[grind =]
theorem isMatchingSaturated_iff {M : Set (Sym2 V)} {v : V} :
    IsMatchingSaturated M v ↔ ∃ e ∈ M, v ∈ e :=
  Iff.rfl

/-- No vertex is saturated by the empty edge set. -/
@[simp]
theorem isMatchingSaturated_empty (v : V) : ¬ IsMatchingSaturated (∅ : Set (Sym2 V)) v := by
  rintro ⟨_, h, _⟩
  exact h

/-- A vertex `v` is saturated by a singleton `{e}` if and only if `v ∈ e`. -/
@[simp]
theorem isMatchingSaturated_singleton_iff {e : Sym2 V} {v : V} :
    IsMatchingSaturated {e} v ↔ v ∈ e := by
  simp [isMatchingSaturated_iff]

/-- A vertex `v` is saturated by `insert e M` if and only if `v ∈ e` or `v` is saturated by `M`. -/
@[simp]
theorem isMatchingSaturated_insert_iff {e : Sym2 V} {M : Set (Sym2 V)} {v : V} :
    IsMatchingSaturated (insert e M) v ↔ v ∈ e ∨ IsMatchingSaturated M v := by
  simp [isMatchingSaturated_iff]

/-- A finite edge set `M : Finset (Sym2 V)` is an **`n`-edge induced matching** of `G` if `M` is
an induced matching of `G` and `M.card = n`. -/
@[expose] def IsNInducedMatching (G : SimpleGraph V) (n : ℕ) (M : Finset (Sym2 V)) : Prop :=
  G.IsInducedMatching (M : Set (Sym2 V)) ∧ M.card = n

/-- Definitional expansion of `SimpleGraph.IsNInducedMatching`. -/
lemma isNInducedMatching_def (G : SimpleGraph V) (n : ℕ) (M : Finset (Sym2 V)) :
    G.IsNInducedMatching n M = (G.IsInducedMatching (M : Set (Sym2 V)) ∧ M.card = n) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsNInducedMatching`. -/
@[simp, grind =]
theorem isNInducedMatching_iff {n : ℕ} {M : Finset (Sym2 V)} :
    G.IsNInducedMatching n M ↔ G.IsInducedMatching (M : Set (Sym2 V)) ∧ M.card = n :=
  Iff.rfl

/-- Extract the underlying `SimpleGraph.IsInducedMatching` predicate from
`SimpleGraph.IsNInducedMatching`. -/
theorem IsNInducedMatching.isInducedMatching {n : ℕ} {M : Finset (Sym2 V)}
    (h : G.IsNInducedMatching n M) : G.IsInducedMatching (M : Set (Sym2 V)) :=
  h.1

/-- Extract the cardinality equality from `SimpleGraph.IsNInducedMatching`. -/
theorem IsNInducedMatching.card_eq {n : ℕ} {M : Finset (Sym2 V)}
    (h : G.IsNInducedMatching n M) : M.card = n :=
  h.2

/-- The empty finset is always a `0`-edge induced matching. -/
theorem isNInducedMatching_empty (G : SimpleGraph V) : G.IsNInducedMatching 0 ∅ :=
  ⟨by simp, Finset.card_empty⟩

/-- Induced embeddings push `n`-edge induced matchings forward while preserving cardinality. -/
theorem IsNInducedMatching.of_embedding {n : ℕ} {M : Finset (Sym2 V)}
    (h : G.IsNInducedMatching n M) (f : G ↪g H) :
    H.IsNInducedMatching n (M.map f.toEmbedding.sym2Map) := by
  refine ⟨?_, by simp [h.card_eq]⟩
  rw [Finset.coe_map]
  exact h.isInducedMatching.of_embedding f

/-- An induced embedding preserves and reflects the induced-matching property of edge sets. -/
theorem Embedding.isInducedMatching_iff (f : G ↪g H) {M : Set (Sym2 V)} :
    G.IsInducedMatching M ↔ H.IsInducedMatching (Sym2.map f '' M) := by
  refine ⟨fun h ↦ h.of_embedding f, fun h ↦ ?_⟩
  rw [SimpleGraph.isInducedMatching_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne u hu v hv ↦ ?_⟩
  · exact f.map_mem_edgeSet_iff.mp (h.subset_edgeSet ⟨e, he, rfl⟩)
  · have hne' : Sym2.map f e₁ ≠ Sym2.map f e₂ := (Sym2.map.injective f.injective).ne hne
    obtain ⟨huv, hnadj⟩ := h.2 ⟨e₁, he₁, rfl⟩ ⟨e₂, he₂, rfl⟩ hne'
      (Sym2.mem_map.mpr ⟨u, hu, rfl⟩) (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)
    exact ⟨fun heq ↦ huv (congrArg f heq), fun hadj ↦ hnadj (f.map_adj_iff.mpr hadj)⟩

/-- The **induced matching number** `im(G)` of a simple graph `G : SimpleGraph V`, defined as the
supremum of cardinalities `M.ncard` over all finite induced matchings `M` of `G`. -/
noncomputable def inducedMatchingNumber (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | ∃ M : Set (Sym2 V), M.Finite ∧ M.ncard = k ∧ G.IsInducedMatching M}

/-- Definitional expansion of `SimpleGraph.inducedMatchingNumber`. -/
lemma inducedMatchingNumber_def (G : SimpleGraph V) :
    G.inducedMatchingNumber =
      sSup {k : ℕ | ∃ M : Set (Sym2 V), M.Finite ∧ M.ncard = k ∧ G.IsInducedMatching M} :=
  (rfl)

/-- An edge set `M : Set (Sym2 V)` is a **maximum induced matching** of `G` if `M` is a finite
induced matching of `G` of maximum cardinality among all finite induced matchings of `G`. -/
def IsMaximumInducedMatching (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  G.IsInducedMatching M ∧ M.Finite ∧
    ∀ ⦃M' : Set (Sym2 V)⦄, M'.Finite → G.IsInducedMatching M' → M'.ncard ≤ M.ncard

/-- Definitional expansion of `SimpleGraph.IsMaximumInducedMatching`. -/
lemma isMaximumInducedMatching_def (G : SimpleGraph V) (M : Set (Sym2 V)) :
    G.IsMaximumInducedMatching M =
      (G.IsInducedMatching M ∧ M.Finite ∧
        ∀ ⦃M' : Set (Sym2 V)⦄, M'.Finite → G.IsInducedMatching M' → M'.ncard ≤ M.ncard) :=
  (rfl)

/-- Logical characterization of `SimpleGraph.IsMaximumInducedMatching`. -/
@[grind =]
theorem isMaximumInducedMatching_iff {G : SimpleGraph V} {M : Set (Sym2 V)} :
    G.IsMaximumInducedMatching M ↔
      G.IsInducedMatching M ∧ M.Finite ∧
        ∀ ⦃M' : Set (Sym2 V)⦄, M'.Finite → G.IsInducedMatching M' → M'.ncard ≤ M.ncard :=
  Iff.rfl

end Defs

/-! ### 2. Finite Attainment, Characterizations, Evaluations, and Bounds -/

section FiniteAPI

private def inducedMatchingCardSet {V : Type*} (G : SimpleGraph V) : Set ℕ :=
  {k : ℕ | ∃ M : Set (Sym2 V), M.Finite ∧ M.ncard = k ∧ G.IsInducedMatching M}

private lemma zero_mem_inducedMatchingCardSet {V : Type*} (G : SimpleGraph V) :
    0 ∈ inducedMatchingCardSet G :=
  ⟨∅, Set.finite_empty, Set.ncard_empty _, isInducedMatching_empty⟩

private lemma bddAbove_inducedMatchingCardSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove (inducedMatchingCardSet G) := by
  have _ : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, ?_⟩
  rintro k ⟨M, _, rfl, hM⟩
  have h2 := hM.two_mul_ncard_le_card
  omega

/-- Any finite induced matching `M` of a graph on a finite vertex type covers `2 * M.card` distinct
vertices, so `2 * M.card ≤ Nat.card V`. -/
theorem two_mul_card_le_natCard_of_isInducedMatching {V : Type*} [Finite V] {G : SimpleGraph V}
    {M : Finset (Sym2 V)} (hM : G.IsInducedMatching (M : Set (Sym2 V))) :
    2 * M.card ≤ Nat.card V := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card]
  exact hM.two_mul_card_le_card

/-- On a finite vertex type, the set of sizes of induced matchings of `G` is bounded above. -/
theorem bddAbove_isNInducedMatching {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove {n | ∃ M : Finset (Sym2 V), G.IsNInducedMatching n M} := by
  refine ⟨Nat.card V, ?_⟩
  rintro n ⟨M, hM⟩
  have h2 := two_mul_card_le_natCard_of_isInducedMatching hM.isInducedMatching
  have hc := hM.card_eq
  omega

/-- On the edgeless graph `⊥`, the induced matching number is `0`. -/
@[simp]
theorem inducedMatchingNumber_bot (V : Type*) :
    (⊥ : SimpleGraph V).inducedMatchingNumber = 0 := by
  rw [inducedMatchingNumber_def]
  have hset : {k : ℕ | ∃ M : Set (Sym2 V), M.Finite ∧ M.ncard = k ∧
      (⊥ : SimpleGraph V).IsInducedMatching M} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, isInducedMatching_bot_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨M, _, rfl, rfl⟩
      exact Set.ncard_empty _
    · rintro rfl
      exact ⟨∅, Set.finite_empty, Set.ncard_empty _, rfl⟩
  rw [hset, csSup_singleton]

/-- Any graph on a subsingleton vertex type has induced matching number `0`. -/
theorem inducedMatchingNumber_of_subsingleton {V : Type*} [Subsingleton V] (G : SimpleGraph V) :
    G.inducedMatchingNumber = 0 := by
  rw [Subsingleton.elim G ⊥, inducedMatchingNumber_bot]

/-- Any graph on an empty vertex type has induced matching number `0`. -/
theorem inducedMatchingNumber_of_isEmpty {V : Type*} [IsEmpty V] (G : SimpleGraph V) :
    G.inducedMatchingNumber = 0 :=
  G.inducedMatchingNumber_of_subsingleton

/-- Every induced matching of a finite simple graph has cardinality at most
`G.inducedMatchingNumber`. -/
theorem IsInducedMatching.ncard_le_inducedMatchingNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : Set (Sym2 V)} (hM : G.IsInducedMatching M) :
    M.ncard ≤ G.inducedMatchingNumber := by
  rw [inducedMatchingNumber_def]
  exact le_csSup (bddAbove_inducedMatchingCardSet G) ⟨M, Set.toFinite M, rfl, hM⟩

/-- Every `Finset` induced matching of a finite simple graph has cardinality at most
`G.inducedMatchingNumber`. -/
theorem IsInducedMatching.card_le_inducedMatchingNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : Finset (Sym2 V)} (hM : G.IsInducedMatching (M : Set (Sym2 V))) :
    M.card ≤ G.inducedMatchingNumber := by
  simpa [Set.ncard_coe_finset] using hM.ncard_le_inducedMatchingNumber

/-- Every finite simple graph `G` admits an induced matching of cardinality
`G.inducedMatchingNumber`. -/
theorem exists_isInducedMatching_ncard_eq_inducedMatchingNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∃ M : Set (Sym2 V), M.ncard = G.inducedMatchingNumber ∧ G.IsInducedMatching M := by
  have hmem : G.inducedMatchingNumber ∈ inducedMatchingCardSet G :=
    Nat.sSup_mem ⟨0, zero_mem_inducedMatchingCardSet G⟩ (bddAbove_inducedMatchingCardSet G)
  rcases hmem with ⟨M, _, hcard, hM⟩
  exact ⟨M, hcard, hM⟩

/-- Every graph on a finite vertex type admits a `Finset` induced matching attaining
`G.inducedMatchingNumber`. -/
theorem exists_isNInducedMatching_inducedMatchingNumber {V : Type*} [Finite V]
    (G : SimpleGraph V) :
    ∃ M : Finset (Sym2 V), G.IsNInducedMatching G.inducedMatchingNumber M := by
  classical
  obtain ⟨M, hcard, hM⟩ := G.exists_isInducedMatching_ncard_eq_inducedMatchingNumber
  let MF : Finset (Sym2 V) := (Set.toFinite M).toFinset
  have hMF_coe : (MF : Set (Sym2 V)) = M := Set.Finite.coe_toFinset _
  exact ⟨MF, hMF_coe ▸ hM, by simpa [← hMF_coe, Set.ncard_coe_finset] using hcard⟩

/-- On a finite vertex type, `M` is a maximum induced matching of `G` if and only if `M` is an
induced matching with `M.ncard = G.inducedMatchingNumber`. -/
theorem isMaximumInducedMatching_iff_ncard_eq {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : Set (Sym2 V)} :
    G.IsMaximumInducedMatching M ↔
      G.IsInducedMatching M ∧ M.ncard = G.inducedMatchingNumber := by
  rw [isMaximumInducedMatching_iff]
  constructor
  · rintro ⟨hM, _, hmax⟩
    obtain ⟨M₀, hcard₀, hM₀⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
    refine ⟨hM, le_antisymm hM.ncard_le_inducedMatchingNumber ?_⟩
    rw [← hcard₀]
    exact hmax (Set.toFinite M₀) hM₀
  · rintro ⟨hM, hcard⟩
    refine ⟨hM, Set.toFinite M, fun M' _ hM' ↦ ?_⟩
    rw [hcard]
    exact hM'.ncard_le_inducedMatchingNumber

/-- Every finite simple graph possesses at least one maximum induced matching. -/
theorem exists_isMaximumInducedMatching {V : Type*} [Finite V] (G : SimpleGraph V) :
    ∃ M : Set (Sym2 V), G.IsMaximumInducedMatching M := by
  obtain ⟨M, hcard, hM⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
  exact ⟨M, isMaximumInducedMatching_iff_ncard_eq.mpr ⟨hM, hcard⟩⟩

/-- On a finite vertex type, `k ≤ G.inducedMatchingNumber` if and only if `G` admits an induced
matching of cardinality `k`. -/
theorem le_inducedMatchingNumber_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.inducedMatchingNumber ↔
      ∃ M : Set (Sym2 V), M.ncard = k ∧ G.IsInducedMatching M := by
  constructor
  · intro hk
    obtain ⟨M₀, hcard₀, hM₀⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
    have hle : k ≤ M₀.ncard := by omega
    obtain ⟨M, hsub, hcard⟩ := Set.exists_subset_card_eq hle
    exact ⟨M, hcard, hM₀.mono_subset hsub⟩
  · rintro ⟨M, rfl, hM⟩
    exact hM.ncard_le_inducedMatchingNumber

/-- On a finite vertex type, `G.inducedMatchingNumber ≤ k` if and only if every induced matching of
`G` has cardinality at most `k`. -/
theorem inducedMatchingNumber_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.inducedMatchingNumber ≤ k ↔
      ∀ M : Set (Sym2 V), G.IsInducedMatching M → M.ncard ≤ k := by
  constructor
  · intro hk M hM
    exact hM.ncard_le_inducedMatchingNumber.trans hk
  · intro hall
    obtain ⟨M, hcard, hM⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
    rw [← hcard]
    exact hall M hM

/-- Characterization of `G.inducedMatchingNumber = k` on a finite vertex type. -/
theorem inducedMatchingNumber_eq_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.inducedMatchingNumber = k ↔
      (∃ M : Set (Sym2 V), M.ncard = k ∧ G.IsInducedMatching M) ∧
        ∀ M : Set (Sym2 V), G.IsInducedMatching M → M.ncard ≤ k := by
  rw [le_antisymm_iff, inducedMatchingNumber_le_iff, le_inducedMatchingNumber_iff, and_comm]

/-- On a finite vertex type, `G.inducedMatchingNumber = 0` if and only if `G = ⊥`. -/
theorem inducedMatchingNumber_eq_zero_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.inducedMatchingNumber = 0 ↔ G = ⊥ := by
  constructor
  · intro h0
    ext u v
    simp only [bot_adj, iff_false]
    intro huv
    have h1 : ({s(u, v)} : Set (Sym2 V)).ncard ≤ 0 := by
      rw [← h0]
      exact (isInducedMatching_singleton_iff.mpr huv).ncard_le_inducedMatchingNumber
    rw [Set.ncard_singleton] at h1
    omega
  · rintro rfl
    exact inducedMatchingNumber_bot V

/-- On a finite vertex type, `1 ≤ G.inducedMatchingNumber` if and only if `G ≠ ⊥`. -/
theorem inducedMatchingNumber_pos_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    1 ≤ G.inducedMatchingNumber ↔ G ≠ ⊥ := by
  rw [← not_iff_not]
  push Not
  simpa [Nat.lt_one_iff] using inducedMatchingNumber_eq_zero_iff (G := G)

/-- On a finite vertex type, `2 * G.inducedMatchingNumber ≤ Nat.card V`. -/
theorem two_mul_inducedMatchingNumber_le_natCard {V : Type*} [Finite V] (G : SimpleGraph V) :
    2 * G.inducedMatchingNumber ≤ Nat.card V := by
  obtain ⟨M, hM⟩ := G.exists_isNInducedMatching_inducedMatchingNumber
  exact hM.card_eq ▸ two_mul_card_le_natCard_of_isInducedMatching hM.isInducedMatching

/-- On a finite vertex type, `2 * G.inducedMatchingNumber ≤ Fintype.card V`. -/
theorem two_mul_inducedMatchingNumber_le_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    2 * G.inducedMatchingNumber ≤ Fintype.card V := by
  simpa [Nat.card_eq_fintype_card] using G.two_mul_inducedMatchingNumber_le_natCard

/-- Any finite complete graph on at least `2` vertices has induced matching number `1`. -/
theorem inducedMatchingNumber_top_of_two_le {V : Type*} [Finite V] (hV : 2 ≤ Nat.card V) :
    (⊤ : SimpleGraph V).inducedMatchingNumber = 1 := by
  refine le_antisymm ?_ ?_
  · rw [inducedMatchingNumber_le_iff]
    intro M hM
    classical
    let MF : Finset (Sym2 V) := (Set.toFinite M).toFinset
    have hMF_coe : (MF : Set (Sym2 V)) = M := Set.Finite.coe_toFinset _
    have hMF : (⊤ : SimpleGraph V).IsInducedMatching (MF : Set (Sym2 V)) := hMF_coe ▸ hM
    rw [← hMF_coe, Set.ncard_coe_finset]
    by_contra! hgt
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
    obtain ⟨hne_v, hnadj⟩ := hMF.2 he₁ he₂ hne e₁.out_fst_mem e₂.out_fst_mem
    exact hnadj ((top_adj _ _).mpr hne_v)
  · have := Fintype.ofFinite V
    rw [Nat.card_eq_fintype_card] at hV
    obtain ⟨u, v, huv⟩ := (Fintype.one_lt_card_iff (α := V)).mp (by omega)
    have hM : (⊤ : SimpleGraph V).IsInducedMatching
        (({s(u, v)} : Finset (Sym2 V)) : Set (Sym2 V)) := by
      simpa [isInducedMatching_singleton_iff] using huv
    simpa using hM.card_le_inducedMatchingNumber

/-- On a finite vertex type, the induced matching number is bounded above by the ordinary matching
number: `G.inducedMatchingNumber ≤ G.matchingNumber`. -/
theorem inducedMatchingNumber_le_matchingNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    G.inducedMatchingNumber ≤ G.matchingNumber := by
  classical
  obtain ⟨M, hcard, hM⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
  rw [← hcard]
  let MF : Finset (Sym2 V) := (Set.toFinite M).toFinset
  have hMF_coe : (MF : Set (Sym2 V)) = M := Set.Finite.coe_toFinset _
  have hncard : M.ncard = MF.card := by rw [← hMF_coe, Set.ncard_coe_finset]
  rw [hncard, le_matchingNumber_iff]
  let φ : Fin MF.card ≃ MF := (Finset.equivFin MF).symm
  let f : Fin MF.card → V := fun i ↦ ((φ i).val : Sym2 V).out.1
  let g : Fin MF.card → V := fun i ↦ ((φ i).val : Sym2 V).out.2
  have hadj : ∀ i : Fin MF.card, G.Adj (f i) (g i) := fun i ↦ by
    have heM : (φ i).val ∈ M := hMF_coe ▸ (φ i).property
    change s(f i, g i) ∈ G.edgeSet
    rw [Sym2.mk_fst_out_snd_out (φ i).val]
    exact hM.subset_edgeSet heM
  have hf_mem : ∀ i : Fin MF.card, f i ∈ ((φ i).val : Sym2 V) := fun i ↦ Sym2.out_fst_mem _
  have hg_mem : ∀ i : Fin MF.card, g i ∈ ((φ i).val : Sym2 V) := fun i ↦ Sym2.out_snd_mem _
  refine cliqueUnion_two_isContained_iff.mpr ⟨f, g, ?_, ?_, ?_, hadj⟩
  · intro i j hij
    by_contra hne
    have hne_e : (φ i).val ≠ (φ j).val := fun h ↦ hne (φ.injective (Subtype.ext h))
    exact hM.not_mem_of_ne (hMF_coe ▸ (φ i).property) (hMF_coe ▸ (φ j).property) hne_e
      (hf_mem i) (hij ▸ hf_mem j)
  · intro i j hij
    by_contra hne
    have hne_e : (φ i).val ≠ (φ j).val := fun h ↦ hne (φ.injective (Subtype.ext h))
    exact hM.not_mem_of_ne (hMF_coe ▸ (φ i).property) (hMF_coe ▸ (φ j).property) hne_e
      (hg_mem i) (hij ▸ hg_mem j)
  · intro i j hij
    by_cases hEq : i = j
    · subst hEq
      exact G.ne_of_adj (hadj i) hij
    · have hne_e : (φ i).val ≠ (φ j).val := fun h ↦ hEq (φ.injective (Subtype.ext h))
      exact hM.not_mem_of_ne (hMF_coe ▸ (φ i).property) (hMF_coe ▸ (φ j).property) hne_e
        (hf_mem i) (hij ▸ hg_mem j)

end FiniteAPI

/-! ### 3. Functoriality, Disjoint Sums, Neighborhood Deletion, and Path Graphs -/

section FunctorialitySumsAndPaths

/-- An induced subgraph embedding into a finite simple graph preserves or increases the induced
matching number. -/
theorem Embedding.inducedMatchingNumber_le {V W : Type*} [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (f : G ↪g H) :
    G.inducedMatchingNumber ≤ H.inducedMatchingNumber := by
  have _ : Finite V := Finite.of_injective f f.injective
  obtain ⟨M, hcard, hM⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
  rw [← hcard]
  have hM' : H.IsInducedMatching (Sym2.map f '' M) := hM.of_embedding f
  have hinj : Function.Injective (Sym2.map f) := Sym2.map.injective f.injective
  rw [← Set.ncard_image_of_injective M hinj]
  exact hM'.ncard_le_inducedMatchingNumber

/-- Passing to an induced subgraph cannot increase the induced matching number. -/
theorem inducedMatchingNumber_induce_le {V : Type*} [Finite V] (G : SimpleGraph V) (S : Set V) :
    (G.induce S).inducedMatchingNumber ≤ G.inducedMatchingNumber :=
  (Embedding.induce S).inducedMatchingNumber_le

/-- Graph isomorphisms preserve the induced matching number without any finiteness assumptions. -/
theorem Iso.inducedMatchingNumber_eq {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.inducedMatchingNumber = H.inducedMatchingNumber := by
  rw [inducedMatchingNumber_def, inducedMatchingNumber_def]
  congr 1
  ext k
  constructor
  · rintro ⟨M, hfin, rfl, hM⟩
    refine ⟨Sym2.map e '' M, hfin.image _, ?_, hM.of_iso e⟩
    exact Set.ncard_image_of_injective M (Sym2.map.injective e.injective)
  · rintro ⟨M, hfin, rfl, hM⟩
    refine ⟨Sym2.map e.symm '' M, hfin.image _, ?_, hM.of_iso e.symm⟩
    exact Set.ncard_image_of_injective M (Sym2.map.injective e.symm.injective)

private lemma disjoint_image_sum_inl_inr {V W : Type*}
    (M₁ : Set (Sym2 V)) (M₂ : Set (Sym2 W)) :
    Disjoint (Sym2.map Sum.inl '' M₁) (Sym2.map Sum.inr '' M₂) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨e₁, _, rfl⟩ ⟨e₂, _, hEq⟩
  induction e₁ using Sym2.ind with
  | _ u v =>
    have hmem : (Sum.inl u : V ⊕ W) ∈ Sym2.map (Sum.inr : W → V ⊕ W) e₂ := by
      rw [hEq]
      exact Sym2.mem_map.mpr ⟨u, Sym2.mem_mk_left u v, rfl⟩
    rcases Sym2.mem_map.mp hmem with ⟨w, _, hw⟩
    exact Sum.inr_ne_inl hw

private lemma sum_isInducedMatching_decomp {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {M : Set (Sym2 (V ⊕ W))}
    (hM : (G ⊕g H).IsInducedMatching M) :
    let M₁ : Set (Sym2 V) := Sym2.map Sum.inl ⁻¹' M
    let M₂ : Set (Sym2 W) := Sym2.map Sum.inr ⁻¹' M
    G.IsInducedMatching M₁ ∧ H.IsInducedMatching M₂ ∧
      M = (Sym2.map Sum.inl '' M₁) ∪ (Sym2.map Sum.inr '' M₂) ∧
      Disjoint (Sym2.map Sum.inl '' M₁) (Sym2.map Sum.inr '' M₂) := by
  intro M₁ M₂
  have hM₁ : G.IsInducedMatching M₁ := by
    rw [Embedding.isInducedMatching_iff (Embedding.sumInl (G := G) (H := H))]
    exact hM.mono_subset fun _ ⟨_, he, hEq⟩ ↦ hEq ▸ he
  have hM₂ : H.IsInducedMatching M₂ := by
    rw [Embedding.isInducedMatching_iff (Embedding.sumInr (G := G) (H := H))]
    exact hM.mono_subset fun _ ⟨_, he, hEq⟩ ↦ hEq ▸ he
  have hpart : M = (Sym2.map Sum.inl '' M₁) ∪ (Sym2.map Sum.inr '' M₂) := by
    ext e
    simp only [Set.mem_union, Set.mem_image, M₁, M₂, Set.mem_preimage]
    constructor
    · intro he
      have hadj := hM.subset_edgeSet he
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with u₁ | w₁ <;> rcases y with u₂ | w₂
        · exact Or.inl ⟨s(u₁, u₂), he, rfl⟩
        · simp at hadj
        · simp at hadj
        · exact Or.inr ⟨s(w₁, w₂), he, rfl⟩
    · rintro (⟨_, he₁, rfl⟩ | ⟨_, he₂, rfl⟩)
      · exact he₁
      · exact he₂
  exact ⟨hM₁, hM₂, hpart, disjoint_image_sum_inl_inr M₁ M₂⟩

/-- On finite vertex types, the induced matching number is additive over disjoint graph sums
`G ⊕g H`. -/
theorem inducedMatchingNumber_sum {V W : Type*} [Finite V] [Finite W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    (G ⊕g H).inducedMatchingNumber = G.inducedMatchingNumber + H.inducedMatchingNumber := by
  apply le_antisymm
  · rw [inducedMatchingNumber_le_iff]
    intro M hM
    obtain ⟨hM₁, hM₂, hpart, hdisj⟩ := sum_isInducedMatching_decomp hM
    rw [hpart, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
      Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective),
      Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inr_injective)]
    exact Nat.add_le_add hM₁.ncard_le_inducedMatchingNumber hM₂.ncard_le_inducedMatchingNumber
  · obtain ⟨M₁, hcard₁, hM₁⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
    obtain ⟨M₂, hcard₂, hM₂⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber H
    let E₁ : Set (Sym2 (V ⊕ W)) := Sym2.map Sum.inl '' M₁
    let E₂ : Set (Sym2 (V ⊕ W)) := Sym2.map Sum.inr '' M₂
    have hE₁ : (G ⊕g H).IsInducedMatching E₁ :=
      hM₁.of_embedding (Embedding.sumInl (G := G) (H := H))
    have hE₂ : (G ⊕g H).IsInducedMatching E₂ :=
      hM₂.of_embedding (Embedding.sumInr (G := G) (H := H))
    have hdisj : Disjoint E₁ E₂ := disjoint_image_sum_inl_inr M₁ M₂
    have hunion : (G ⊕g H).IsInducedMatching (E₁ ∪ E₂) := by
      refine isInducedMatching_iff.mpr ⟨?_, ?_⟩
      · rintro e (he₁ | he₂)
        · exact hE₁.subset_edgeSet he₁
        · exact hE₂.subset_edgeSet he₂
      · rintro e₁ (he₁ | he₁) e₂ (he₂ | he₂) hne x hx y hy
        · exact ⟨fun hEq ↦ hE₁.not_mem_of_ne he₁ he₂ hne hx (hEq ▸ hy),
            hE₁.not_adj he₁ he₂ hne hx hy⟩
        · rcases he₁ with ⟨a₁, _, rfl⟩
          rcases he₂ with ⟨a₂, _, rfl⟩
          rcases Sym2.mem_map.mp hx with ⟨u, _, rfl⟩
          rcases Sym2.mem_map.mp hy with ⟨w, _, rfl⟩
          exact ⟨Sum.inl_ne_inr, by simp⟩
        · rcases he₁ with ⟨a₁, _, rfl⟩
          rcases he₂ with ⟨a₂, _, rfl⟩
          rcases Sym2.mem_map.mp hx with ⟨w, _, rfl⟩
          rcases Sym2.mem_map.mp hy with ⟨u, _, rfl⟩
          exact ⟨Sum.inr_ne_inl, by simp⟩
        · exact ⟨fun hEq ↦ hE₂.not_mem_of_ne he₁ he₂ hne hx (hEq ▸ hy),
            hE₂.not_adj he₁ he₂ hne hx hy⟩
    have hcard_union : (E₁ ∪ E₂).ncard = G.inducedMatchingNumber + H.inducedMatchingNumber := by
      rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
        Set.ncard_image_of_injective M₁ (Sym2.map.injective Sum.inl_injective),
        Set.ncard_image_of_injective M₂ (Sym2.map.injective Sum.inr_injective),
        hcard₁, hcard₂]
    rw [← hcard_union]
    exact hunion.ncard_le_inducedMatchingNumber

/-- Taking the disjoint sum with an edgeless graph on an arbitrary vertex type preserves the
induced matching number. -/
@[simp]
theorem inducedMatchingNumber_sum_bot {V : Type*} [Finite V] (G : SimpleGraph V) (W : Type*) :
    (G ⊕g (⊥ : SimpleGraph W)).inducedMatchingNumber = G.inducedMatchingNumber := by
  have hle_bound : ∀ k ∈ inducedMatchingCardSet (G ⊕g (⊥ : SimpleGraph W)),
      k ≤ G.inducedMatchingNumber := by
    rintro k ⟨M, _, rfl, hM⟩
    obtain ⟨hM₁, hM₂, hpart, _⟩ := sum_isInducedMatching_decomp hM
    have hM₂0 : Sym2.map (Sum.inr : W → V ⊕ W) ⁻¹' M = ∅ := isInducedMatching_bot_iff.mp hM₂
    have hpart' : M = Sym2.map (Sum.inl : V → V ⊕ W) '' (Sym2.map Sum.inl ⁻¹' M) := by
      simpa [hM₂0] using hpart
    rw [hpart', Set.ncard_image_of_injective _ (Sym2.map.injective Sum.inl_injective)]
    exact hM₁.ncard_le_inducedMatchingNumber
  refine le_antisymm ?_ ?_
  · rw [inducedMatchingNumber_def]
    exact csSup_le' hle_bound
  · obtain ⟨M₁, hcard₁, hM₁⟩ := exists_isInducedMatching_ncard_eq_inducedMatchingNumber G
    let M : Set (Sym2 (V ⊕ W)) := Sym2.map Sum.inl '' M₁
    have hM : (G ⊕g (⊥ : SimpleGraph W)).IsInducedMatching M :=
      hM₁.of_embedding (Embedding.sumInl (G := G) (H := (⊥ : SimpleGraph W)))
    have hfin : M.Finite := (Set.toFinite M₁).image _
    have hcard : M.ncard = G.inducedMatchingNumber := by
      rw [Set.ncard_image_of_injective M₁ (Sym2.map.injective Sum.inl_injective), hcard₁]
    have hbdd : BddAbove (inducedMatchingCardSet (G ⊕g (⊥ : SimpleGraph W))) :=
      ⟨G.inducedMatchingNumber, hle_bound⟩
    rw [← hcard, inducedMatchingNumber_def]
    exact le_csSup hbdd ⟨M, hfin, rfl, hM⟩

/-- Taking the disjoint sum on the left with an edgeless graph on an arbitrary vertex type
preserves the induced matching number. -/
@[simp]
theorem inducedMatchingNumber_bot_sum {W : Type*} [Finite W] (V : Type*) (H : SimpleGraph W) :
    ((⊥ : SimpleGraph V) ⊕g H).inducedMatchingNumber = H.inducedMatchingNumber := by
  rw [(Iso.sumComm (G := (⊥ : SimpleGraph V)) (H := H)).inducedMatchingNumber_eq,
    inducedMatchingNumber_sum_bot]

/-- Deleting the closed union of neighborhoods `N(u) ∪ N(v)` of an edge `{u, v}` decreases the
induced matching number by at least `1`. -/
theorem succ_inducedMatchingNumber_induce_compl_union_le {V : Type*} [Finite V] {G : SimpleGraph V}
    {u v : V} (huv : G.Adj u v) :
    (G.induce (G.neighborSet u ∪ G.neighborSet v)ᶜ).inducedMatchingNumber + 1 ≤
      G.inducedMatchingNumber := by
  classical
  let S : Set V := (G.neighborSet u ∪ G.neighborSet v)ᶜ
  obtain ⟨M₀, hM₀⟩ := (G.induce S).exists_isNInducedMatching_inducedMatchingNumber
  let M' : Finset (Sym2 V) := M₀.map (Embedding.induce (G := G) S).toEmbedding.sym2Map
  have hM' : G.IsInducedMatching (M' : Set (Sym2 V)) := by
    rw [Finset.coe_map]
    exact hM₀.isInducedMatching.of_embedding (Embedding.induce (G := G) S)
  have hS_spec : ∀ w ∈ S, w ≠ u ∧ w ≠ v ∧ ¬ G.Adj u w ∧ ¬ G.Adj v w := fun w hw ↦ by
    have hnu : ¬ G.Adj u w := fun hadj ↦ hw (Or.inl hadj)
    have hnv : ¬ G.Adj v w := fun hadj ↦ hw (Or.inr hadj)
    refine ⟨fun hwu ↦ hnv (hwu ▸ huv.symm), fun hwv ↦ hnu (hwv ▸ huv), hnu, hnv⟩
  have hM'_mem : ∀ e ∈ M', ∀ w ∈ e, w ∈ S := fun e he w hw ↦ by
    obtain ⟨e₀, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨x, _, rfl⟩ := Sym2.mem_map.mp hw
    exact x.property
  have huv_not_mem : s(u, v) ∉ M' := fun hmem ↦
    (hS_spec u (hM'_mem s(u, v) hmem u (Sym2.mem_mk_left u v))).1 rfl
  let M : Finset (Sym2 V) := insert s(u, v) M'
  have hM : G.IsInducedMatching (M : Set (Sym2 V)) := by
    refine ⟨?_, ?_⟩
    · intro e he
      rw [Finset.coe_insert, Set.mem_insert_iff] at he
      rcases he with rfl | he
      · exact huv
      · exact hM'.subset_edgeSet he
    · intro e₁ he₁ e₂ he₂ hne x hx y hy
      rw [Finset.coe_insert, Set.mem_insert_iff] at he₁ he₂
      rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
      · exact absurd rfl hne
      · have hyS := hS_spec y (hM'_mem e₂ he₂ y hy)
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact ⟨hyS.1.symm, hyS.2.2.1⟩
        · exact ⟨hyS.2.1.symm, hyS.2.2.2⟩
      · have hxS := hS_spec x (hM'_mem e₁ he₁ x hx)
        rcases Sym2.mem_iff.mp hy with rfl | rfl
        · exact ⟨hxS.1, fun hadj ↦ hxS.2.2.1 hadj.symm⟩
        · exact ⟨hxS.2.1, fun hadj ↦ hxS.2.2.2 hadj.symm⟩
      · exact hM'.2 he₁ he₂ hne hx hy
  have hcard : M.card = (G.induce S).inducedMatchingNumber + 1 := by
    rw [Finset.card_insert_of_notMem huv_not_mem, Finset.card_map, hM₀.card_eq]
  exact hcard ▸ hM.card_le_inducedMatchingNumber

/-- Leaf / closed-neighborhood deletion bound: if `u` is a leaf adjacent to `v`
(`G.neighborSet u = {v}`), then deleting `{v} ∪ N(v)` decreases the induced matching number by at
least `1`. -/
theorem succ_inducedMatchingNumber_induce_compl_closedNeighbor_le {V : Type*} [Finite V]
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) (hleaf : G.neighborSet u = {v}) :
    (G.induce (insert v (G.neighborSet v))ᶜ).inducedMatchingNumber + 1 ≤
      G.inducedMatchingNumber := by
  rw [← Set.singleton_union, ← hleaf]
  exact succ_inducedMatchingNumber_induce_compl_union_le huv

/-- Exact induced matching number of the `n`-vertex path graph:
`(pathGraph n).inducedMatchingNumber = (n + 1) / 3`. -/
theorem inducedMatchingNumber_pathGraph (n : ℕ) :
    (pathGraph n).inducedMatchingNumber = (n + 1) / 3 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [inducedMatchingNumber_le_iff]
    intro MS hMS
    let M : Finset (Sym2 (Fin n)) := (Set.toFinite MS).toFinset
    have hM_coe : (M : Set (Sym2 (Fin n))) = MS := Set.Finite.coe_toFinset _
    have hM : (pathGraph n).IsInducedMatching (M : Set (Sym2 (Fin n))) := hM_coe ▸ hMS
    rw [← hM_coe, Set.ncard_coe_finset]
    let bucket : Sym2 (Fin n) → ℕ :=
      Sym2.lift ⟨fun u v ↦ min u.val v.val / 3, fun u v ↦ by dsimp only; rw [min_comm]⟩
    have hsub : M.image bucket ⊆ Finset.range ((n + 1) / 3) := by
      intro k hk
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
      rw [Finset.mem_range]
      induction e using Sym2.ind with
      | _ u v =>
        have huv : (pathGraph n).Adj u v := hM.subset_edgeSet he
        rw [pathGraph_adj] at huv
        change min u.val v.val / 3 < (n + 1) / 3
        omega
    have hinj : (M : Set (Sym2 (Fin n))).InjOn bucket := by
      intro e₁ he₁ e₂ he₂ heq
      by_contra hne
      induction e₁ using Sym2.ind with
      | _ u₁ v₁ =>
        induction e₂ using Sym2.ind with
        | _ u₂ v₂ =>
          have h1 : (pathGraph n).Adj u₁ v₁ := hM.subset_edgeSet he₁
          have h2 : (pathGraph n).Adj u₂ v₂ := hM.subset_edgeSet he₂
          rw [pathGraph_adj] at h1 h2
          let a₁ := min u₁.val v₁.val
          let a₂ := min u₂.val v₂.val
          let x₁ : Fin n := ⟨a₁, by omega⟩
          let y₁ : Fin n := ⟨a₁ + 1, by omega⟩
          let x₂ : Fin n := ⟨a₂, by omega⟩
          let y₂ : Fin n := ⟨a₂ + 1, by omega⟩
          have hx₁ : x₁ ∈ s(u₁, v₁) := by
            rcases h1 with h1 | h1
            · exact Sym2.mem_iff.mpr (Or.inl (Fin.ext (by simp [a₁, x₁]; omega)))
            · exact Sym2.mem_iff.mpr (Or.inr (Fin.ext (by simp [a₁, x₁]; omega)))
          have hy₁ : y₁ ∈ s(u₁, v₁) := by
            rcases h1 with h1 | h1
            · exact Sym2.mem_iff.mpr (Or.inr (Fin.ext (by simp [a₁, y₁]; omega)))
            · exact Sym2.mem_iff.mpr (Or.inl (Fin.ext (by simp [a₁, y₁]; omega)))
          have hx₂ : x₂ ∈ s(u₂, v₂) := by
            rcases h2 with h2 | h2
            · exact Sym2.mem_iff.mpr (Or.inl (Fin.ext (by simp [a₂, x₂]; omega)))
            · exact Sym2.mem_iff.mpr (Or.inr (Fin.ext (by simp [a₂, x₂]; omega)))
          have hy₂ : y₂ ∈ s(u₂, v₂) := by
            rcases h2 with h2 | h2
            · exact Sym2.mem_iff.mpr (Or.inr (Fin.ext (by simp [a₂, y₂]; omega)))
            · exact Sym2.mem_iff.mpr (Or.inl (Fin.ext (by simp [a₂, y₂]; omega)))
          obtain ⟨hne_xx, _⟩ := hM.2 he₁ he₂ hne hx₁ hx₂
          obtain ⟨hne_yx, hnadj_yx⟩ := hM.2 he₁ he₂ hne hy₁ hx₂
          obtain ⟨hne_xy, hnadj_xy⟩ := hM.2 he₁ he₂ hne hx₁ hy₂
          have ha_xx : a₁ ≠ a₂ := fun h ↦ hne_xx (Fin.ext h)
          have ha_yx : a₁ + 1 ≠ a₂ := fun h ↦ hne_yx (Fin.ext h)
          have ha_xy : a₁ ≠ a₂ + 1 := fun h ↦ hne_xy (Fin.ext h)
          have hadj_yx : a₁ + 2 ≠ a₂ := fun h ↦
            hnadj_yx (pathGraph_adj.mpr (Or.inl (by simp [y₁, x₂, h])))
          have hadj_xy : a₂ + 2 ≠ a₁ := fun h ↦
            hnadj_xy (pathGraph_adj.mpr (Or.inr (by simp [x₁, y₂, h])))
          change a₁ / 3 = a₂ / 3 at heq
          omega
    calc M.card
        = (M.image bucket).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range ((n + 1) / 3)).card := Finset.card_le_card hsub
      _ = (n + 1) / 3 := Finset.card_range _
  · let f : Fin ((n + 1) / 3) → Sym2 (Fin n) := fun i ↦
      s(⟨3 * i.val, by omega⟩, ⟨3 * i.val + 1, by omega⟩)
    have hf_inj : Function.Injective f := fun i j hij ↦ by
      dsimp only [f] at hij
      rw [Sym2.eq_iff] at hij
      rcases hij with ⟨h1, _⟩ | ⟨h1, h2⟩
      · exact Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)
      · exfalso
        have hv1 := congrArg Fin.val h1
        have hv2 := congrArg Fin.val h2
        dsimp at hv1 hv2
        omega
    let M : Finset (Sym2 (Fin n)) := Finset.univ.image f
    have hM : (pathGraph n).IsInducedMatching (M : Set (Sym2 (Fin n))) := by
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        exact pathGraph_adj.mpr (Or.inl rfl)
      · intro e₁ he₁ e₂ he₂ hne u hu v hv
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
        have hij : i ≠ j := fun h ↦ hne (congrArg f h)
        dsimp only [f] at hu hv
        rw [Sym2.mem_iff] at hu hv
        have hgap : u.val + 1 < v.val ∨ v.val + 1 < u.val := by
          rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
            dsimp <;> have := Fin.val_ne_of_ne hij <;> omega
        refine ⟨fun h ↦ by subst h; omega, fun hadj ↦ ?_⟩
        rw [pathGraph_adj] at hadj
        omega
    have hcard : M.card = (n + 1) / 3 := by
      rw [Finset.card_image_of_injective _ hf_inj, Finset.card_fin]
    exact hcard ▸ hM.card_le_inducedMatchingNumber

/-- The path graph `pathGraph 4` has induced matching number `1`. -/
theorem inducedMatchingNumber_pathGraph_four :
    (pathGraph 4).inducedMatchingNumber = 1 := by
  rw [inducedMatchingNumber_pathGraph]

/-- The path graph `pathGraph 5` has induced matching number `2`. -/
theorem inducedMatchingNumber_pathGraph_five :
    (pathGraph 5).inducedMatchingNumber = 2 := by
  rw [inducedMatchingNumber_pathGraph]

/-- The `4`-cycle `C₄` has induced matching number `1`. -/
theorem inducedMatchingNumber_cycleGraph_four :
    (cycleGraph 4).inducedMatchingNumber = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [inducedMatchingNumber_le_iff]
    intro MS hMS
    let M : Finset (Sym2 (Fin 4)) := (Set.toFinite MS).toFinset
    have hM_coe : (M : Set (Sym2 (Fin 4))) = MS := Set.Finite.coe_toFinset _
    have hM : (cycleGraph 4).IsInducedMatching (M : Set (Sym2 (Fin 4))) := hM_coe ▸ hMS
    rw [← hM_coe, Set.ncard_coe_finset]
    by_contra! hgt
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := Finset.one_lt_card.mp hgt
    have h2 : (cycleGraph 4).IsInducedMatching {e₁, e₂} := hM.mono_subset fun e he ↦ by
      rcases Set.mem_insert_iff.mp he with rfl | he
      · exact he₁
      · exact (Set.mem_singleton_iff.mp he) ▸ he₂
    obtain ⟨a, b, c, d, hab_ne, hac_ne, had_ne, hbc_ne, hbd_ne, hcd_ne,
      _, _, hac, had, _, _⟩ := exists_isInducedMatching_card_two_iff.mp ⟨e₁, e₂, hne, h2⟩
    have huniv : ({a, b, c, d} : Finset (Fin 4)) = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      have h1 : c ∉ ({d} : Finset (Fin 4)) := by simp [hcd_ne]
      have h2' : b ∉ ({c, d} : Finset (Fin 4)) := by simp [hbc_ne, hbd_ne]
      have h3 : a ∉ ({b, c, d} : Finset (Fin 4)) := by simp [hab_ne, hac_ne, had_ne]
      rw [Finset.card_insert_of_notMem h3, Finset.card_insert_of_notMem h2',
        Finset.card_insert_of_notMem h1, Finset.card_singleton]
      exact (Fintype.card_fin 4).symm
    have hsub : (cycleGraph 4).neighborFinset a ⊆ {b} := by
      intro x hx
      rw [mem_neighborFinset] at hx
      have hx' : x ∈ ({a, b, c, d} : Finset (Fin 4)) := huniv ▸ Finset.mem_univ x
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl | rfl
      · exact absurd hx ((cycleGraph 4).irrefl)
      · exact Finset.mem_singleton_self _
      · exact absurd hx hac
      · exact absurd hx had
    have hdeg := Finset.card_le_card hsub
    rw [card_neighborFinset_eq_degree, cycleGraph_degree_three_le, Finset.card_singleton] at hdeg
    omega
  · have hM : (cycleGraph 4).IsInducedMatching
        (({s((0 : Fin 4), (1 : Fin 4))} : Finset (Sym2 (Fin 4))) : Set (Sym2 (Fin 4))) := by
      simpa [isInducedMatching_singleton_iff] using (by decide : (cycleGraph 4).Adj 0 1)
    simpa using hM.card_le_inducedMatchingNumber

/-- Non-vacuity witness: there exists a finite graph on a nontrivial vertex type with positive
induced matching number. -/
theorem exists_nontrivial_inducedMatchingNumber_pos :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), 0 < G.inducedMatchingNumber :=
  ⟨Fin 5, inferInstance, pathGraph 5, by simp [inducedMatchingNumber_pathGraph_five]⟩

/-- Zero witness on a nontrivial vertex type: the edgeless graph on `Fin 2` has induced matching
number `0`. -/
theorem exists_nontrivial_inducedMatchingNumber_eq_zero :
    ∃ (V : Type) (_ : Nontrivial V) (G : SimpleGraph V), G.inducedMatchingNumber = 0 :=
  ⟨Fin 2, inferInstance, ⊥, inducedMatchingNumber_bot (Fin 2)⟩

end FunctorialitySumsAndPaths

end SimpleGraph
