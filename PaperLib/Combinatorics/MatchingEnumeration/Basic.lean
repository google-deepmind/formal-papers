/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Domination.Product
public import PaperLib.Combinatorics.SkewSpectrum.MatchingSachs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Edge-Indexed Matching Enumeration and the Upper Matching Conjecture

Edge-indexed matchings (`SimpleGraph.IsEdgeMatching`, `SimpleGraph.edgeMatchings`,
`SimpleGraph.edgeMatchingCount`), perfect matching counts (`SimpleGraph.perfectMatchingCount`),
degree elementary symmetric sums (`SimpleGraph.degreeElemSymm`), bipartite left-subset and
injection decompositions, disjoint-union convolutions, complete bipartite matching counts, the
canonical `Prop` statement of the Friedland–Krop–Markström Upper Matching Conjecture
(`SimpleGraph.UpperMatchingConjectureAt`, `SimpleGraph.UpperMatchingConjecture`), and unconditional
proofs for `ℓ ≤ 2` via the exact `2`-matching identity.

## Main declarations

* `SimpleGraph.IsEdgeMatching`, `SimpleGraph.isEdgeMatching_iff_isKMatching`,
  `SimpleGraph.isEdgeMatching_iff_card`, `SimpleGraph.isEdgeMatching_iff_isMatchingSet`,
  `SimpleGraph.edgeMatchings`, `SimpleGraph.edgeMatchingCount`, `SimpleGraph.perfectMatchingCount`,
  `SimpleGraph.edgeMatchingCount_zero`, `SimpleGraph.edgeMatchingCount_one`,
  `SimpleGraph.two_mul_edgeMatchingCount_one`, `SimpleGraph.edgeMatchingCount_eq_zero_of_gt`,
  `SimpleGraph.edgeMatchingCount_mono`, `SimpleGraph.Iso.edgeMatchingCount_eq`.
* `SimpleGraph.degreeElemSymm`, `SimpleGraph.degreeElemSymm_map`,
  `SimpleGraph.degreeElemSymm_of_isRegularOfDegree`,
  `SimpleGraph.IsBipartiteWith.edgeMatchingCount_eq_sum_powersetCard`,
  `SimpleGraph.IsBipartiteWith.edgeMatchingsEquivInjections`,
  `SimpleGraph.IsBipartiteWith.edgeMatchingCount_le_degreeElemSymm`,
  `SimpleGraph.edgeMatchingCount_sum`, `SimpleGraph.edgeMatchingCount_sigmaGraph`.
* `SimpleGraph.edgeMatchingCount_completeBipartiteGraph`,
  `SimpleGraph.perfectMatchingCount_completeBipartiteGraph`,
  `SimpleGraph.disjointCompleteBipartite`,
  `SimpleGraph.isRegularOfDegree_disjointCompleteBipartite`,
  `SimpleGraph.edgeMatchingCount_disjointCompleteBipartite`,
  `SimpleGraph.perfectMatchingCount_disjointCompleteBipartite`,
  `SimpleGraph.UpperMatchingConjectureAt`, `SimpleGraph.UpperMatchingConjecture`,
  `SimpleGraph.upperMatchingConjecture_iff_forall_fintype`.
* `SimpleGraph.edgeMatchingCount_two`,
  `SimpleGraph.IsRegularOfDegree.edgeMatchingCount_eq_of_le_two`,
  `SimpleGraph.upperMatchingConjectureAt_zero`, `SimpleGraph.upperMatchingConjectureAt_one`,
  `SimpleGraph.upperMatchingConjectureAt_two`, `SimpleGraph.upperMatchingConjectureAt_of_le_two`.
-/

@[expose] public section

open scoped Finset

namespace SimpleGraph

/-! ### 1. `ℓ`-Edge Matchings and Matching Counts -/

section EdgeMatchings

variable {V W : Type*}

/-- A finite edge set `M : Finset (Sym2 V)` is an *`ℓ`-edge matching* of `G` if `M` is a matching
set in `G` of cardinality `ℓ`. -/
def IsEdgeMatching (G : SimpleGraph V) (ℓ : ℕ) (M : Finset (Sym2 V)) : Prop :=
  G.IsMatchingSet (M : Set (Sym2 V)) ∧ #M = ℓ

theorem isEdgeMatching_def (G : SimpleGraph V) (ℓ : ℕ) (M : Finset (Sym2 V)) :
    G.IsEdgeMatching ℓ M = (G.IsMatchingSet (M : Set (Sym2 V)) ∧ #M = ℓ) := rfl

@[grind =]
theorem isEdgeMatching_iff_isMatchingSet (G : SimpleGraph V) (ℓ : ℕ) (M : Finset (Sym2 V)) :
    G.IsEdgeMatching ℓ M ↔ G.IsMatchingSet (M : Set (Sym2 V)) ∧ #M = ℓ := Iff.rfl

/-- Characterization of `SimpleGraph.IsEdgeMatching` via edge membership, disjointness of endpoint
finsets, and edge cardinality `#M = ℓ`. -/
theorem isEdgeMatching_iff_card [DecidableEq V] {G : SimpleGraph V} {ℓ : ℕ} {M : Finset (Sym2 V)} :
    G.IsEdgeMatching ℓ M ↔
      (∀ e ∈ M, e ∈ G.edgeSet) ∧
        (∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) ∧
        #M = ℓ := by
  rw [isEdgeMatching_iff_isMatchingSet, isMatchingSet_iff]
  refine ⟨fun ⟨⟨hs, hp⟩, hc⟩ ↦ ⟨fun e he ↦ hs he, fun _ h₁ _ h₂ hn ↦ Finset.disjoint_left.mpr
    fun _ v₁ v₂ ↦ Set.disjoint_left.mp (hp h₁ h₂ hn) (Sym2.mem_toFinset.mp v₁)
      (Sym2.mem_toFinset.mp v₂), hc⟩,
    fun ⟨hs, hp, hc⟩ ↦ ⟨⟨fun e he ↦ hs e he, fun _ h₁ _ h₂ hn ↦ Set.disjoint_left.mpr
      fun _ v₁ v₂ ↦ Finset.disjoint_left.mp (hp h₁ h₂ hn) (Sym2.mem_toFinset.mpr v₁)
        (Sym2.mem_toFinset.mpr v₂)⟩, hc⟩⟩

/-- An `ℓ`-edge matching is equivalent to a `(2 * ℓ)`-vertex matching
(`SimpleGraph.IsKMatching`). -/
theorem isEdgeMatching_iff_isKMatching [DecidableEq V] {G : SimpleGraph V} {ℓ : ℕ}
    {M : Finset (Sym2 V)} : G.IsEdgeMatching ℓ M ↔ G.IsKMatching (2 * ℓ) M := by
  rw [isEdgeMatching_iff_card, isKMatching_iff]
  refine ⟨fun ⟨hs, hp, hc⟩ ↦ ⟨hs, hp, ?_⟩, fun hM ↦ ⟨hM.1, hM.2.1,
    Nat.eq_of_mul_eq_mul_left zero_lt_two (isKMatching_iff.mpr hM).two_mul_card_eq⟩⟩
  have htwo : ∑ e ∈ M, #e.toFinset = ∑ _e ∈ M, 2 := Finset.sum_congr rfl fun e he ↦
    Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet (hs e he))
  rw [Finset.card_biUnion (fun _ h₁ _ h₂ hn ↦ hp h₁ h₂ hn), htwo, Finset.sum_const, smul_eq_mul,
    hc, mul_comm]

@[simp]
theorem isEdgeMatching_zero_iff {G : SimpleGraph V} {M : Finset (Sym2 V)} :
    G.IsEdgeMatching 0 M ↔ M = ∅ := by
  classical rw [isEdgeMatching_iff_isKMatching, Nat.mul_zero, isKMatching_zero_iff]

@[simp]
theorem isEdgeMatching_one_singleton_iff {G : SimpleGraph V} {e : Sym2 V} :
    G.IsEdgeMatching 1 {e} ↔ e ∈ G.edgeSet := by simp [isEdgeMatching_iff_isMatchingSet]

theorem IsEdgeMatching.of_le {G H : SimpleGraph V} {ℓ : ℕ} {M : Finset (Sym2 V)}
    (hM : G.IsEdgeMatching ℓ M) (hGH : G ≤ H) : H.IsEdgeMatching ℓ M := ⟨hM.1.of_le hGH, hM.2⟩

theorem Iso.isEdgeMatching_map_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {ℓ : ℕ} (M : Finset (Sym2 V)) :
    H.IsEdgeMatching ℓ (M.map e.toEquiv.toEmbedding.sym2Map) ↔ G.IsEdgeMatching ℓ M := by
  rw [isEdgeMatching_iff_isMatchingSet, isEdgeMatching_iff_isMatchingSet, Finset.card_map,
    Finset.coe_map]
  simpa [Function.Embedding.sym2Map_apply] using
    and_congr_left' (e.isMatchingSet_image_iff (M : Set (Sym2 V)))

/-- Positive nontrivial witness for `SimpleGraph.IsEdgeMatching`: `⊤` has a `1`-edge matching. -/
theorem exists_isEdgeMatching_one_top [Nontrivial V] :
    ∃ M : Finset (Sym2 V), (⊤ : SimpleGraph V).IsEdgeMatching 1 M := by
  obtain ⟨u, v, huv⟩ := exists_pair_ne V; exact ⟨{s(u, v)}, by simpa using huv⟩

/-- Negative witness for `SimpleGraph.IsEdgeMatching`: `⊥` has no `1`-edge matching. -/
theorem not_isEdgeMatching_one_bot (M : Finset (Sym2 V)) :
    ¬ (⊥ : SimpleGraph V).IsEdgeMatching 1 M := by
  rintro ⟨hM, hcard⟩
  obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < #M)
  exact absurd (hM.1 he) (by simp)

private lemma disjoint_toFinset_sym2Map_iff {V W : Type*} [DecidableEq V] [DecidableEq W]
    (f : V ↪ W) (e₁ e₂ : Sym2 V) :
    Disjoint (f.sym2Map e₁).toFinset (f.sym2Map e₂).toFinset ↔
      Disjoint e₁.toFinset e₂.toFinset := by
  refine ⟨fun hd ↦ Finset.disjoint_left.mpr fun u h₁ h₂ ↦ Finset.disjoint_left.mp hd
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp h₁, rfl⟩))
      (Sym2.mem_toFinset.mpr (Sym2.mem_map.mpr ⟨u, Sym2.mem_toFinset.mp h₂, rfl⟩)),
    fun hd ↦ Finset.disjoint_left.mpr fun w h₁ h₂ ↦ ?_⟩
  obtain ⟨u₁, hu₁, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp h₁)
  obtain ⟨u₂, hu₂, hu_eq⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp h₂)
  exact Finset.disjoint_left.mp hd (Sym2.mem_toFinset.mpr hu₁)
    (Sym2.mem_toFinset.mpr (f.injective hu_eq ▸ hu₂))

section FiniteCounts

variable [Fintype V]

/-- The finite set of all `ℓ`-edge matchings of a finite simple graph `G`. -/
noncomputable def edgeMatchings [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ) :
    Finset (Finset (Sym2 V)) := G.kMatchings (2 * ℓ)

theorem edgeMatchings_def [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ) :
    G.edgeMatchings ℓ = G.kMatchings (2 * ℓ) := rfl

@[simp, grind =]
theorem mem_edgeMatchings_iff [DecidableEq V] {G : SimpleGraph V} {ℓ : ℕ} {M : Finset (Sym2 V)} :
    M ∈ G.edgeMatchings ℓ ↔ G.IsEdgeMatching ℓ M := by
  rw [edgeMatchings_def, mem_kMatchings_iff, isEdgeMatching_iff_isKMatching]

/-- The number `m_ℓ(G)` of `ℓ`-edge matchings of a finite simple graph `G`. -/
noncomputable def edgeMatchingCount (G : SimpleGraph V) (ℓ : ℕ) : ℕ := by
  classical exact #(G.edgeMatchings ℓ)

theorem edgeMatchingCount_def (G : SimpleGraph V) (ℓ : ℕ) :
    G.edgeMatchingCount ℓ = @Finset.card _ (@edgeMatchings V _ (Classical.decEq V) G ℓ) := rfl

theorem edgeMatchingCount_eq_card_edgeMatchings [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ) :
    G.edgeMatchingCount ℓ = #(G.edgeMatchings ℓ) := by
  rw [edgeMatchingCount_def]; congr 1; ext M; simp [mem_edgeMatchings_iff]

theorem edgeMatchingCount_eq_matchingCount [DecidableEq V] (G : SimpleGraph V) (ℓ : ℕ) :
    G.edgeMatchingCount ℓ = G.matchingCount (2 * ℓ) := by
  rw [edgeMatchingCount_eq_card_edgeMatchings, edgeMatchings_def, matchingCount_def]

/-- The number `Φ(G)` of perfect matchings of a finite simple graph `G`. -/
noncomputable def perfectMatchingCount (G : SimpleGraph V) : ℕ :=
  if Even (Fintype.card V) then G.edgeMatchingCount (Fintype.card V / 2) else 0

theorem perfectMatchingCount_def (G : SimpleGraph V) :
    G.perfectMatchingCount =
      if Even (Fintype.card V) then G.edgeMatchingCount (Fintype.card V / 2) else 0 := rfl

theorem perfectMatchingCount_of_even (G : SimpleGraph V) (h : Even (Fintype.card V)) :
    G.perfectMatchingCount = G.edgeMatchingCount (Fintype.card V / 2) := by
  simp [perfectMatchingCount_def, h]

theorem perfectMatchingCount_of_odd (G : SimpleGraph V) (h : Odd (Fintype.card V)) :
    G.perfectMatchingCount = 0 := by simp [perfectMatchingCount_def, Nat.not_even_iff_odd.mpr h]

@[simp]
theorem edgeMatchingCount_zero (G : SimpleGraph V) : G.edgeMatchingCount 0 = 1 := by
  classical rw [edgeMatchingCount_eq_matchingCount, Nat.mul_zero, matchingCount_zero]

/-- The number of `1`-edge matchings equals `#G.edgeFinset`. -/
theorem edgeMatchingCount_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeMatchingCount 1 = #G.edgeFinset := by
  classical
  rw [edgeMatchingCount_eq_card_edgeMatchings]
  refine (Finset.card_bij (fun e _ ↦ ({e} : Finset (Sym2 V)))
    (fun _ he ↦ mem_edgeMatchings_iff.mpr (isEdgeMatching_one_singleton_iff.mpr
      (G.mem_edgeFinset.mp he)))
    (fun _ _ _ _ h ↦ Finset.singleton_injective h)
    (fun M hM ↦ ?_)).symm
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp (mem_edgeMatchings_iff.mp hM).2
  exact ⟨e, G.mem_edgeFinset.mpr ((mem_edgeMatchings_iff.mp hM).1.1 (Finset.mem_singleton_self e)),
    rfl⟩

/-- Handshaking identity in terms of `1`-edge matchings: `2 * m_1(G) = ∑ v, G.degree v`. -/
theorem two_mul_edgeMatchingCount_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * G.edgeMatchingCount 1 = ∑ v : V, G.degree v := by
  rw [edgeMatchingCount_one, ← G.sum_degrees_eq_twice_card_edges]

/-- Edge matching counts vanish when `2 * ℓ > Fintype.card V`. -/
theorem edgeMatchingCount_eq_zero_of_gt (G : SimpleGraph V) {ℓ : ℕ} (h : Fintype.card V < 2 * ℓ) :
    G.edgeMatchingCount ℓ = 0 := by
  classical rw [edgeMatchingCount_eq_matchingCount]; exact G.matchingCount_eq_zero_of_gt h

/-- Monotonicity of `edgeMatchingCount` with respect to graph inclusion. -/
theorem edgeMatchingCount_mono {G H : SimpleGraph V} (h : G ≤ H) (ℓ : ℕ) :
    G.edgeMatchingCount ℓ ≤ H.edgeMatchingCount ℓ := by
  classical
  rw [edgeMatchingCount_eq_card_edgeMatchings, edgeMatchingCount_eq_card_edgeMatchings]
  exact Finset.card_le_card fun _ hM ↦
    mem_edgeMatchings_iff.mpr ((mem_edgeMatchings_iff.mp hM).of_le h)

/-- Isomorphic finite graphs have equal `ℓ`-edge matching counts. -/
theorem Iso.edgeMatchingCount_eq [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (ℓ : ℕ) : G.edgeMatchingCount ℓ = H.edgeMatchingCount ℓ := by
  classical
  rw [edgeMatchingCount_eq_card_edgeMatchings, edgeMatchingCount_eq_card_edgeMatchings]
  refine Finset.card_bij (fun M _ ↦ M.map e.toEquiv.toEmbedding.sym2Map)
    (fun M hM ↦ mem_edgeMatchings_iff.mpr
      ((e.isEdgeMatching_map_iff M).mpr (mem_edgeMatchings_iff.mp hM)))
    (fun _ _ _ _ heq ↦ Finset.map_injective _ heq)
    (fun N hN ↦ ⟨N.map e.symm.toEquiv.toEmbedding.sym2Map, mem_edgeMatchings_iff.mpr
      ((e.symm.isEdgeMatching_map_iff N).mpr (mem_edgeMatchings_iff.mp hN)),
      by rw [Finset.map_map]; ext x; simp [Sym2.map_map]⟩)

end FiniteCounts

end EdgeMatchings

/-! ### 2. Degree Elementary Symmetric Sums and Bipartite Decompositions -/

section DegreeElemSymm

variable {V : Type*}

/-- The `ℓ`-th elementary symmetric sum of vertex degrees over `W : Finset V`,
namely `d_ℓ(W) = ∑_{S ∈ powersetCard ℓ W} ∏_{v ∈ S} G.degree v`. -/
noncomputable def degreeElemSymm (G : SimpleGraph V) (W : Finset V) (ℓ : ℕ) : ℕ :=
  ∑ S ∈ W.powersetCard ℓ, ∏ v ∈ S, Nat.card (G.neighborSet v)

theorem degreeElemSymm_def (G : SimpleGraph V) (W : Finset V) (ℓ : ℕ) :
    G.degreeElemSymm W ℓ = ∑ S ∈ W.powersetCard ℓ, ∏ v ∈ S, Nat.card (G.neighborSet v) := rfl

theorem degreeElemSymm_eq_sum [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (W : Finset V) (ℓ : ℕ) :
    G.degreeElemSymm W ℓ = ∑ S ∈ W.powersetCard ℓ, ∏ v ∈ S, G.degree v :=
  Finset.sum_congr rfl fun _ _ ↦ Finset.prod_congr rfl fun v _ ↦ by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]

@[simp]
theorem degreeElemSymm_zero (G : SimpleGraph V) (W : Finset V) : G.degreeElemSymm W 0 = 1 := by
  simp [degreeElemSymm_def]

theorem degreeElemSymm_eq_zero_of_lt (G : SimpleGraph V) {W : Finset V} {ℓ : ℕ} (h : #W < ℓ) :
    G.degreeElemSymm W ℓ = 0 := by
  rw [degreeElemSymm_def, Finset.powersetCard_eq_empty.mpr h, Finset.sum_empty]

/-- For a `d`-regular graph, `d_ℓ(W) = (#W).choose ℓ * d ^ ℓ`. -/
theorem degreeElemSymm_of_isRegularOfDegree [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {d : ℕ} (hreg : G.IsRegularOfDegree d) (W : Finset V) (ℓ : ℕ) :
    G.degreeElemSymm W ℓ = (#W).choose ℓ * d ^ ℓ := by
  rw [degreeElemSymm_eq_sum, Finset.sum_congr rfl fun S hS ↦ by
      rw [Finset.prod_congr rfl (fun v _ ↦ hreg.degree_eq v), Finset.prod_const,
        (Finset.mem_powersetCard.mp hS).2],
    Finset.sum_const, Finset.card_powersetCard, smul_eq_mul]

/-- Positivity of `SimpleGraph.degreeElemSymm` when `ℓ ≤ #W` and degrees on `W` are positive. -/
theorem degreeElemSymm_pos [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {W : Finset V}
    {ℓ : ℕ} (hℓ : ℓ ≤ #W) (hdeg : ∀ v ∈ W, 0 < G.degree v) : 0 < G.degreeElemSymm W ℓ := by
  rw [degreeElemSymm_eq_sum]
  obtain ⟨S, hSW, hScard⟩ := Finset.exists_subset_card_eq hℓ
  exact Finset.sum_pos' (fun _ _ ↦ Nat.zero_le _)
    ⟨S, Finset.mem_powersetCard.mpr ⟨hSW, hScard⟩, Finset.prod_pos fun v hv ↦ hdeg v (hSW hv)⟩

/-- Pushing `degreeElemSymm` forward along an embedding that preserves neighbor cardinalities. -/
theorem degreeElemSymm_map {V' : Type*} (G : SimpleGraph V) (H : SimpleGraph V')
    (W : Finset V) (k : ℕ) (emb : V ↪ V')
    (hdeg : ∀ v ∈ W, Nat.card (H.neighborSet (emb v)) = Nat.card (G.neighborSet v)) :
    H.degreeElemSymm (W.map emb) k = G.degreeElemSymm W k := by
  rw [degreeElemSymm_def, degreeElemSymm_def]
  refine (Finset.sum_bij (fun S _ ↦ S.map emb)
    (fun S hS ↦ Finset.mem_powersetCard.mpr ⟨Finset.map_subset_map.mpr
      (Finset.mem_powersetCard.mp hS).1, by simp [(Finset.mem_powersetCard.mp hS).2]⟩)
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) (fun T hT ↦ ?_) (fun S hS ↦ ?_)).symm
  · obtain ⟨hTW, hTcard⟩ := Finset.mem_powersetCard.mp hT
    let S : Finset V := T.preimage emb emb.injective.injOn
    have hmap : S.map emb = T := Finset.ext fun x ↦ by
      simp only [S, Finset.mem_map, Finset.mem_preimage]
      refine ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hx ↦ ?_⟩
      obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp (hTW hx); exact ⟨u, hx, rfl⟩
    refine ⟨S, Finset.mem_powersetCard.mpr ⟨fun u hu ↦ ?_, ?_⟩, hmap⟩
    · obtain ⟨w, hw, heq⟩ := Finset.mem_map.mp (hTW (Finset.mem_preimage.mp hu))
      exact emb.injective heq ▸ hw
    · rw [← Finset.card_map emb, hmap, hTcard]
  · rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun v hv ↦
      (hdeg v ((Finset.mem_powersetCard.mp hS).1 hv)).symm

end DegreeElemSymm

section BipartiteDecomposition

private lemma bipartite_edge_mem_iff {V : Type*} {G : SimpleGraph V} {X Y : Finset V}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) {e : Sym2 V} (he : e ∈ G.edgeSet) :
    ∃ x ∈ X, ∃ y ∈ Y, e = s(x, y) := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases hbip.mem_of_adj he with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨u, hu, v, hv, rfl⟩
    · exact ⟨v, hv, u, hu, Sym2.eq_swap⟩

private lemma bipartite_card_filter_biUnion {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) {ℓ : ℕ}
    {M : Finset (Sym2 V)} (hM : G.IsEdgeMatching ℓ M) :
    #(X.filter fun x ↦ x ∈ M.biUnion Sym2.toFinset) = ℓ := by
  have hM' := isEdgeMatching_iff_card.mp hM
  have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hbip.disjoint
  have hbi : X.filter (fun x ↦ x ∈ M.biUnion Sym2.toFinset) = M.biUnion (fun e ↦ X ∩ e.toFinset) :=
    Finset.ext fun x ↦ by
      simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_inter]
      exact ⟨fun ⟨hx, e, he, hxe⟩ ↦ ⟨e, he, hx, hxe⟩, fun ⟨e, he, hx, hxe⟩ ↦ ⟨hx, e, he, hxe⟩⟩
  rw [hbi, Finset.card_biUnion (fun _ h₁ _ h₂ hn ↦
    (hM'.2.1 h₁ h₂ hn).mono Finset.inter_subset_right Finset.inter_subset_right),
    Finset.sum_congr rfl fun e he ↦ ?_, Finset.sum_const, smul_eq_mul, mul_one, hM'.2.2]
  obtain ⟨x, hx, y, hy, rfl⟩ := bipartite_edge_mem_iff hbip (hM'.1 e he)
  have hinter : X ∩ s(x, y).toFinset = {x} := Finset.ext fun z ↦ by
    simp only [Finset.mem_inter, Sym2.mem_toFinset, Sym2.mem_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hzX, h⟩ ↦ h.elim id (fun hyz ↦ (Finset.disjoint_right.mp hdisj hy
      (hyz ▸ hzX)).elim), fun h ↦ by subst h; exact ⟨hx, Or.inl rfl⟩⟩
  rw [hinter, Finset.card_singleton]

private lemma bipartite_induce_left_right {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {X Y S : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (hSX : S ⊆ X) :
    (G.induce ((S ∪ Y : Finset V) : Set V)).IsBipartiteWith
      ((Finset.univ.filter fun u : ((S ∪ Y : Finset V) : Set V) ↦ u.val ∈ S : Finset _) : Set _)
      ((Finset.univ.filter fun u :
          ((S ∪ Y : Finset V) : Set V) ↦ u.val ∈ Y : Finset _) : Set _) := by
  refine ⟨Set.disjoint_left.mpr fun u huS huY ↦ Set.disjoint_left.mp hbip.disjoint
    (hSX (Finset.mem_filter.mp huS).2) (Finset.mem_filter.mp huY).2, fun u v hadj ↦ ?_⟩
  rcases hbip.mem_of_adj hadj with ⟨huX, hvY⟩ | ⟨huY, hvX⟩
  · exact Or.inl ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_union.mp u.property).resolve_right (Set.disjoint_left.mp hbip.disjoint huX)⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvY⟩⟩
  · exact Or.inr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, huY⟩, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_union.mp v.property).resolve_right
        (Set.disjoint_left.mp hbip.disjoint hvX)⟩⟩

private lemma card_filter_mem_union_left {V : Type*} [DecidableEq V] (S Y : Finset V) :
    #(Finset.univ.filter fun u : ((S ∪ Y : Finset V) : Set V) ↦ u.val ∈ S) = #S :=
  Finset.card_bij (fun u _ ↦ u.val) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦
      ⟨⟨x, Finset.mem_union_left Y hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)

/-- Bipartite left-subset decomposition: `m_ℓ(G) = ∑_{S ∈ powersetCard ℓ X} m_ℓ(G[S ∪ Y])`. -/
theorem IsBipartiteWith.edgeMatchingCount_eq_sum_powersetCard {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) (ℓ : ℕ) :
    G.edgeMatchingCount ℓ =
      ∑ S ∈ X.powersetCard ℓ, (G.induce ((S ∪ Y : Finset V) : Set V)).edgeMatchingCount ℓ := by
  classical
  rw [edgeMatchingCount_eq_card_edgeMatchings]
  have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hbip.disjoint
  let f : Finset (Sym2 V) → Finset V := fun M ↦ X.filter fun x ↦ x ∈ M.biUnion Sym2.toFinset
  rw [Finset.card_eq_sum_card_fiberwise (f := f) fun M hM ↦ Finset.mem_powersetCard.mpr
    ⟨Finset.filter_subset _ _, bipartite_card_filter_biUnion hbip (mem_edgeMatchings_iff.mp hM)⟩]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  obtain ⟨_, hScard⟩ := Finset.mem_powersetCard.mp hS
  rw [edgeMatchingCount_eq_card_edgeMatchings]
  let inc : ((S ∪ Y : Finset V) : Set V) ↪ V := Function.Embedding.subtype _
  refine (Finset.card_bij (fun N _ ↦ N.map inc.sym2Map) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective _ h) ?_).symm
  · intro N hN
    have hN' := isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp hN)
    have hM_match : G.IsEdgeMatching ℓ (N.map inc.sym2Map) := isEdgeMatching_iff_card.mpr
      ⟨fun e he ↦ by obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he; have := hN'.1 e' he'
                     induction e' using Sym2.ind with | _ a b => exact this,
       fun e₁ h₁ e₂ h₂ hn ↦ by
         obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp h₁
         obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp h₂
         exact (disjoint_toFinset_sym2Map_iff inc a₁ a₂).mpr
           (hN'.2.1 ha₁ ha₂ fun h ↦ hn (congrArg _ h)),
       by rw [Finset.card_map, hN'.2.2]⟩
    refine Finset.mem_filter.mpr ⟨mem_edgeMatchings_iff.mpr hM_match,
      Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_)
        (by rw [bipartite_card_filter_biUnion hbip hM_match, hScard])⟩
    obtain ⟨hxX, hxU⟩ := Finset.mem_filter.mp hx
    obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hxU
    obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨u, _, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp hxe)
    exact (Finset.mem_union.mp u.property).resolve_right (Finset.disjoint_left.mp hdisj hxX)
  · intro M hM
    obtain ⟨hM_mem, hfM⟩ := Finset.mem_filter.mp hM
    have hM' := isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp hM_mem)
    have hmem_SY : ∀ e ∈ M, ∀ v ∈ e, v ∈ ((S ∪ Y : Finset V) : Set V) := fun e he v hv ↦ by
      obtain ⟨x, hx, y, hy, rfl⟩ := bipartite_edge_mem_iff hbip (hM'.1 e he)
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact Finset.mem_union_left Y (hfM ▸ Finset.mem_filter.mpr
          ⟨hx, Finset.mem_biUnion.mpr ⟨s(v, y), he, by simp⟩⟩)
      · exact Finset.mem_union_right S hy
    have hM_sub : ∀ e ∈ M, ∃ e' : Sym2 ((S ∪ Y : Finset V) : Set V), inc.sym2Map e' = e :=
      fun e he ↦ by induction e using Sym2.ind with
        | _ u v => exact ⟨s(⟨u, hmem_SY _ he u (by simp)⟩, ⟨v, hmem_SY _ he v (by simp)⟩), rfl⟩
    let N : Finset (Sym2 ((S ∪ Y : Finset V) : Set V)) :=
      M.attach.image fun e ↦ (hM_sub e.val e.property).choose
    have hN_map : N.map inc.sym2Map = M := Finset.ext fun e ↦ by
      simp only [Finset.mem_map, N, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
      refine ⟨fun ⟨_, ⟨a, ha, he'⟩, hm⟩ ↦ ?_,
        fun he ↦ ⟨(hM_sub e he).choose, ⟨e, he, rfl⟩, (hM_sub e he).choose_spec⟩⟩
      rw [← hm, ← he', (hM_sub a ha).choose_spec]; exact ha
    refine ⟨N, mem_edgeMatchings_iff.mpr (isEdgeMatching_iff_card.mpr
      ⟨fun e' he' ↦ by have := hM'.1 _ (hN_map ▸ Finset.mem_map_of_mem _ he')
                       induction e' using Sym2.ind with | _ a b => exact this,
       fun e₁ h₁ e₂ h₂ hn ↦ (disjoint_toFinset_sym2Map_iff inc e₁ e₂).mp
         (hM'.2.1 (hN_map ▸ Finset.mem_map_of_mem _ h₁) (hN_map ▸ Finset.mem_map_of_mem _ h₂)
           (fun h ↦ hn (inc.sym2Map.injective h))),
       by rw [← Finset.card_map inc.sym2Map, hN_map, hM'.2.2]⟩), hN_map⟩

/-- Every left vertex `x ∈ X` has a unique matched partner `y ∈ Y` in any `#X`-edge matching. -/
theorem IsBipartiteWith.existsUnique_partner {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (M : G.edgeMatchings #X) (x : X) : ∃! y : Y, s(x.val, y.val) ∈ M.val := by
  have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hbip.disjoint
  have hM := mem_edgeMatchings_iff.mp M.property
  have hM' := isEdgeMatching_iff_card.mp hM
  have hfilt_eq : X.filter (fun z ↦ z ∈ M.val.biUnion Sym2.toFinset) = X :=
    Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
      (by rw [bipartite_card_filter_biUnion hbip hM])
  have hxU : x.val ∈ M.val.biUnion Sym2.toFinset :=
    (Finset.mem_filter.mp (by rw [hfilt_eq]; exact x.property)).2
  obtain ⟨e, he, hxe⟩ := Finset.mem_biUnion.mp hxU
  obtain ⟨x', _, y, hy, rfl⟩ := bipartite_edge_mem_iff hbip (hM'.1 e he)
  have hxy : s(x.val, y) ∈ M.val := by
    rwa [(Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hxe)).resolve_right
      fun h ↦ Finset.disjoint_left.mp hdisj x.property (h ▸ hy)]
  refine ⟨⟨y, hy⟩, hxy, fun ⟨y', hy'⟩ he' ↦ by_contra fun hne ↦ ?_⟩
  have hene : s(x.val, y') ≠ s(x.val, y) := fun h ↦
    (Sym2.eq_iff.mp h).elim (fun ⟨_, h2⟩ ↦ hne (Subtype.ext h2))
      (fun ⟨h1, _⟩ ↦ Finset.disjoint_left.mp hdisj x.property (h1 ▸ hy))
  exact Finset.disjoint_left.mp (hM'.2.1 he' hxy hene)
    (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)) (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _))

/-- In a bipartite graph `G` with parts `X, Y : Finset V`, `#X`-edge matchings correspond
bijectively to adjacency-respecting injections `f : X → Y`. -/
noncomputable def IsBipartiteWith.edgeMatchingsEquivInjections {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} {X Y : Finset V}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) :
    G.edgeMatchings #X ≃ {f : X → Y // Function.Injective f ∧ ∀ x : X, G.Adj x.val (f x).val} where
  toFun M :=
    ⟨fun x ↦ (hbip.existsUnique_partner M x).choose,
      fun x₁ x₂ hfx ↦ by_contra fun hne ↦ by
        have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hbip.disjoint
        have hM' := isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp M.property)
        let y : Y := (hbip.existsUnique_partner M x₁).choose
        have he₁ : s(x₁.val, y.val) ∈ M.val := (hbip.existsUnique_partner M x₁).choose_spec.1
        have he₂ : s(x₂.val, y.val) ∈ M.val := by
          have h2 := (hbip.existsUnique_partner M x₂).choose_spec.1
          rwa [show (hbip.existsUnique_partner M x₂).choose = y from hfx.symm] at h2
        have hene : s(x₁.val, y.val) ≠ s(x₂.val, y.val) := fun h ↦ (Sym2.eq_iff.mp h).elim
          (fun ⟨h1, _⟩ ↦ hne (Subtype.ext h1))
          (fun ⟨h1, _⟩ ↦ Finset.disjoint_left.mp hdisj x₁.property (h1 ▸ y.property))
        exact Finset.disjoint_left.mp (hM'.2.1 he₁ he₂ hene)
          (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _))
          (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right _ _)),
      fun x ↦ (isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp M.property)).1 _
        (hbip.existsUnique_partner M x).choose_spec.1⟩
  invFun f :=
    ⟨Finset.univ.image fun x : X ↦ s(x.val, (f.val x).val), by
      have hdisj : Disjoint X Y := Finset.disjoint_coe.mp hbip.disjoint
      rw [mem_edgeMatchings_iff, isEdgeMatching_iff_card]
      refine ⟨fun e he ↦ by obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he; exact f.property.2 x,
        fun e₁ h₁ e₂ h₂ hne ↦ ?_, Finset.card_image_of_injective _ (fun x₁ x₂ h ↦
          (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ Subtype.ext h1)
            (fun ⟨h1, _⟩ ↦ (Finset.disjoint_left.mp hdisj x₁.property (h1 ▸
                (f.val x₂).property)).elim))
          |>.trans (by simp)⟩
      obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp h₁
      obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp h₂
      have hxne : x₁ ≠ x₂ := fun h ↦ hne (h ▸ rfl)
      refine Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ ?_
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv₁) with rfl | rfl <;>
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv₂) with h | h
      · exact hxne (Subtype.ext h)
      · exact Finset.disjoint_left.mp hdisj x₁.property (h ▸ (f.val x₂).property)
      · exact Finset.disjoint_left.mp hdisj x₂.property (h ▸ (f.val x₁).property)
      · exact hxne (f.property.1 (Subtype.ext h))⟩
  left_inv M := Subtype.ext <| Finset.ext fun e ↦ by
    have hM' := isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp M.property)
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun ⟨x, hx⟩ ↦ hx ▸ (hbip.existsUnique_partner M x).choose_spec.1, fun he ↦ ?_⟩
    obtain ⟨x, hx, y, hy, rfl⟩ := bipartite_edge_mem_iff hbip (hM'.1 e he)
    exact ⟨⟨x, hx⟩, by rw [← (hbip.existsUnique_partner M ⟨x, hx⟩).choose_spec.2 ⟨y, hy⟩ he]⟩
  right_inv f := Subtype.ext <| funext fun x ↦
    ((hbip.existsUnique_partner _ x).choose_spec.2 (f.val x)
      (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩)).symm

/-- Number of `#X`-edge matchings equals the cardinality of adjacency-respecting injections. -/
theorem IsBipartiteWith.edgeMatchingCount_card_left {V : Type*} [Fintype V] {G : SimpleGraph V}
    {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) :
    G.edgeMatchingCount #X =
      Nat.card {f : X → Y // Function.Injective f ∧ ∀ x : X, G.Adj x.val (f x).val} := by
  classical
  rw [edgeMatchingCount_eq_card_edgeMatchings, ← Fintype.card_coe, Nat.card_eq_fintype_card]
  exact Fintype.card_congr hbip.edgeMatchingsEquivInjections

/-- In a bipartite graph with parts `X, Y`, `m_{|X|}(G) ≤ ∏ x ∈ X, G.degree x`. -/
theorem IsBipartiteWith.edgeMatchingCount_card_left_le_prod_degree {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {X Y : Finset V}
    (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V)) :
    G.edgeMatchingCount #X ≤ ∏ x ∈ X, G.degree x := by
  classical
  rw [hbip.edgeMatchingCount_card_left, Nat.card_eq_fintype_card]
  let φ : {f : X → Y // Function.Injective f ∧ ∀ x : X, G.Adj x.val (f x).val} →
      (∀ x : X, G.neighborFinset x.val) :=
    fun f x ↦ ⟨(f.val x).val, (G.mem_neighborFinset x.val (f.val x).val).mpr (f.property.2 x)⟩
  have hφ : Function.Injective φ := fun _ _ h ↦ Subtype.ext <| funext fun x ↦
    Subtype.ext (congrArg (fun u : G.neighborFinset x.val ↦ u.val) (congrFun h x))
  calc Fintype.card _ ≤ Fintype.card (∀ x : X, G.neighborFinset x.val) :=
        Fintype.card_le_of_injective φ hφ
    _ = ∏ x ∈ X, G.degree x := by
        rw [Fintype.card_pi]; simp_rw [Fintype.card_coe, G.card_neighborFinset_eq_degree]
        exact Finset.prod_coe_sort X (fun x ↦ G.degree x)

/-- Upper bound for `ℓ`-edge matchings in a bipartite graph: `m_ℓ(G) ≤ d_ℓ(X)`. -/
theorem IsBipartiteWith.edgeMatchingCount_le_degreeElemSymm {V : Type*} [Fintype V]
    {G : SimpleGraph V} {X Y : Finset V} (hbip : G.IsBipartiteWith (X : Set V) (Y : Set V))
    (ℓ : ℕ) : G.edgeMatchingCount ℓ ≤ G.degreeElemSymm X ℓ := by
  classical
  rw [hbip.edgeMatchingCount_eq_sum_powersetCard, degreeElemSymm_eq_sum]
  refine Finset.sum_le_sum fun S hS ↦ ?_
  obtain ⟨hSX, hScard⟩ := Finset.mem_powersetCard.mp hS
  rw [← (card_filter_mem_union_left S Y).trans hScard]
  have hbip' := bipartite_induce_left_right hbip hSX
  refine hbip'.edgeMatchingCount_card_left_le_prod_degree.trans
    (Finset.prod_bij (fun u _ ↦ u.val) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun x hx ↦
        ⟨⟨x, Finset.mem_union_left Y hx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩)
      fun u hu ↦ ?_).le
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  exact Finset.card_bij (fun w _ ↦ w.val)
    (fun w hw ↦ (G.mem_neighborFinset _ _).mpr (((G.induce _).mem_neighborFinset _ _).mp hw))
    (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun w hw ↦ ⟨⟨w, Finset.mem_union_right S
      (hbip.mem_of_mem_adj (hSX (Finset.mem_filter.mp hu).2) ((G.mem_neighborFinset _ _).mp hw))⟩,
      ((G.induce _).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp hw), rfl⟩)

end BipartiteDecomposition

/-! ### 3. Disjoint Union Convolutions -/

section DisjointUnion

private lemma preimage_sym2Map_isEdgeMatching {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} {f : V ↪ W}
    (hf : ∀ u v, H.Adj (f u) (f v) → G.Adj u v) {M : Finset (Sym2 W)} {k : ℕ}
    (hM : H.IsEdgeMatching k M) :
    G.IsEdgeMatching #(M.preimage f.sym2Map f.sym2Map.injective.injOn)
      (M.preimage f.sym2Map f.sym2Map.injective.injOn) := by
  classical
  have hM' := isEdgeMatching_iff_card.mp hM
  refine isEdgeMatching_iff_card.mpr ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hn ↦ ?_, rfl⟩
  · have hadj := hM'.1 _ (Finset.mem_preimage.mp he)
    induction e using Sym2.ind with | _ a b => exact hf a b hadj
  · exact (disjoint_toFinset_sym2Map_iff f e₁ e₂).mp
      (hM'.2.1 (Finset.mem_preimage.mp h₁) (Finset.mem_preimage.mp h₂)
        fun h ↦ hn (f.sym2Map.injective h))

/-- Matching count of a binary disjoint sum `G ⊕g H`: convolution over `i ∈ range (ℓ + 1)`. -/
theorem edgeMatchingCount_sum {V W : Type*} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (ℓ : ℕ) :
    (G ⊕g H).edgeMatchingCount ℓ =
      ∑ i ∈ Finset.range (ℓ + 1), G.edgeMatchingCount i * H.edgeMatchingCount (ℓ - i) := by
  classical
  rw [edgeMatchingCount_eq_card_edgeMatchings]
  let inlE : Sym2 V ↪ Sym2 (V ⊕ W) := Function.Embedding.inl.sym2Map
  let inrE : Sym2 W ↪ Sym2 (V ⊕ W) := Function.Embedding.inr.sym2Map
  have hne_lr : ∀ (a : Sym2 V) (b : Sym2 W), inlE a ≠ inrE b := fun a b h ↦ by
    induction a using Sym2.ind with | _ x y =>
    induction b using Sym2.ind with | _ z w => simp [inlE, inrE] at h
  have hdisj_lr : ∀ (a : Sym2 V) (b : Sym2 W), Disjoint (inlE a).toFinset (inrE b).toFinset :=
    fun a b ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp h₁)
      obtain ⟨_, _, h⟩ := Sym2.mem_map.mp (Sym2.mem_toFinset.mp h₂)
      exact Sum.inl_ne_inr h.symm
  have hdisj_img : ∀ (M₁ : Finset (Sym2 V)) (M₂ : Finset (Sym2 W)),
      Disjoint (M₁.map inlE) (M₂.map inrE) := fun _ _ ↦ Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ by
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp h₁
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h₂; exact hne_lr a b hb.symm
  have hsum_card :
      ∑ i ∈ Finset.range (ℓ + 1), G.edgeMatchingCount i * H.edgeMatchingCount (ℓ - i) =
        #((Finset.range (ℓ + 1)).sigma fun i ↦ G.edgeMatchings i ×ˢ H.edgeMatchings (ℓ - i)) := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      rw [Finset.card_product, edgeMatchingCount_eq_card_edgeMatchings,
        edgeMatchingCount_eq_card_edgeMatchings]
  rw [hsum_card]
  refine (Finset.card_bij (fun p _ ↦ p.2.1.map inlE ∪ p.2.2.map inrE) ?_ ?_ ?_).symm
  · rintro ⟨i, M₁, M₂⟩ hp
    obtain ⟨hi, hM₁, hM₂⟩ := (Finset.mem_sigma.mp hp).imp_right Finset.mem_product.mp
    dsimp only at hi hM₁ hM₂
    have hi_le : i ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h₁ := isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp hM₁)
    have h₂ := isEdgeMatching_iff_card.mp (mem_edgeMatchings_iff.mp hM₂)
    rw [mem_edgeMatchings_iff, isEdgeMatching_iff_card]
    refine ⟨fun e he ↦ (Finset.mem_union.mp he).elim
        (fun h ↦ by
          obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_map.mp h; have hadj := h₁.1 e₁ he₁
          induction e₁ using Sym2.ind with | _ a b => exact (sum_adj_inl (H := H)).mpr hadj)
        (fun h ↦ by
          obtain ⟨e₂, he₂, rfl⟩ := Finset.mem_map.mp h; have hadj := h₂.1 e₂ he₂
          induction e₂ using Sym2.ind with | _ a b => exact (sum_adj_inr (G := G)).mpr hadj),
      fun e₁ he₁ e₂ he₂ hne ↦ ?_,
      by rw [Finset.card_union_of_disjoint (hdisj_img M₁ M₂), Finset.card_map, Finset.card_map,
        h₁.2.2, h₂.2.2, Nat.add_sub_cancel' hi_le]⟩
    rcases Finset.mem_union.mp he₁ with he₁ | he₁ <;> rcases Finset.mem_union.mp he₂ with he₂ | he₂
    · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp he₁; obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp he₂
      exact (disjoint_toFinset_sym2Map_iff _ a₁ a₂).mpr (h₁.2.1 ha₁ ha₂ fun h ↦ hne (congrArg _ h))
    · obtain ⟨a₁, _, rfl⟩ := Finset.mem_map.mp he₁; obtain ⟨a₂, _, rfl⟩ := Finset.mem_map.mp he₂
      exact hdisj_lr a₁ a₂
    · obtain ⟨a₁, _, rfl⟩ := Finset.mem_map.mp he₁; obtain ⟨a₂, _, rfl⟩ := Finset.mem_map.mp he₂
      exact (hdisj_lr a₂ a₁).symm
    · obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_map.mp he₁; obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_map.mp he₂
      exact (disjoint_toFinset_sym2Map_iff _ a₁ a₂).mpr (h₂.2.1 ha₁ ha₂ fun h ↦ hne (congrArg _ h))
  · rintro ⟨i₁, M₁, N₁⟩ hp₁ ⟨i₂, M₂, N₂⟩ hp₂ heq
    obtain ⟨_, hM₁, _⟩ := (Finset.mem_sigma.mp hp₁).imp_right Finset.mem_product.mp
    obtain ⟨_, hM₂, _⟩ := (Finset.mem_sigma.mp hp₂).imp_right Finset.mem_product.mp
    dsimp only at hM₁ hM₂ heq
    have hM_eq : M₁ = M₂ := Finset.ext fun e ↦ by
      have hm : inlE e ∈ M₁.map inlE ∪ N₁.map inrE ↔ inlE e ∈ M₂.map inlE ∪ N₂.map inrE := by
        rw [heq]
      simpa [inlE.injective.eq_iff, fun a ↦ (hne_lr e a).symm] using hm
    have hN_eq : N₁ = N₂ := Finset.ext fun e ↦ by
      have hm : inrE e ∈ M₁.map inlE ∪ N₁.map inrE ↔ inrE e ∈ M₂.map inlE ∪ N₂.map inrE := by
        rw [heq]
      simpa [inrE.injective.eq_iff, fun a ↦ hne_lr a e] using hm
    have hi_eq : i₁ = i₂ := by
      rw [← (mem_edgeMatchings_iff.mp hM₁).2, ← (mem_edgeMatchings_iff.mp hM₂).2, hM_eq]
    subst hi_eq hM_eq hN_eq; rfl
  · intro M hM
    have hMm := mem_edgeMatchings_iff.mp hM
    have hM' := isEdgeMatching_iff_card.mp hMm
    let M₁ : Finset (Sym2 V) := M.preimage inlE inlE.injective.injOn
    let M₂ : Finset (Sym2 W) := M.preimage inrE inrE.injective.injOn
    have hU : M₁.map inlE ∪ M₂.map inrE = M := Finset.ext fun e ↦ by
      simp only [Finset.mem_union, Finset.mem_map, Finset.mem_preimage, M₁, M₂]
      refine ⟨fun h ↦ h.elim (fun ⟨_, ha, h⟩ ↦ h ▸ ha) (fun ⟨_, hb, h⟩ ↦ h ▸ hb), fun he ↦ ?_⟩
      have hadj := hM'.1 e he
      induction e using Sym2.ind with | _ x y =>
        rcases x with a | a <;> rcases y with b | b
        · exact Or.inl ⟨s(a, b), he, rfl⟩
        · simp at hadj
        · simp at hadj
        · exact Or.inr ⟨s(a, b), he, rfl⟩
    have hcard_sum : #M₁ + #M₂ = ℓ := by
      have h := congrArg Finset.card hU
      rwa [Finset.card_union_of_disjoint (hdisj_img M₁ M₂), Finset.card_map, Finset.card_map,
        hM'.2.2] at h
    have hM₁_match : G.IsEdgeMatching #M₁ M₁ :=
      preimage_sym2Map_isEdgeMatching (fun _ _ h ↦ (sum_adj_inl (H := H)).mp h) hMm
    have hM₂_match : H.IsEdgeMatching (ℓ - #M₁) M₂ := by
      rw [show ℓ - #M₁ = #M₂ by omega]
      exact preimage_sym2Map_isEdgeMatching (fun _ _ h ↦ (sum_adj_inr (G := G)).mp h) hMm
    have hM₁_lt : #M₁ < ℓ + 1 := by omega
    exact ⟨⟨#M₁, M₁, M₂⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hM₁_lt,
      Finset.mem_product.mpr ⟨mem_edgeMatchings_iff.mpr hM₁_match,
        mem_edgeMatchings_iff.mpr hM₂_match⟩⟩, hU⟩

private lemma edgeMatchingCount_sigmaGraph_fin {n : ℕ} {W : Fin n → Type*} [∀ i, Fintype (W i)]
    (G : ∀ i, SimpleGraph (W i)) (ℓ : ℕ) :
    (sigmaGraph G).edgeMatchingCount ℓ =
      ∑ c ∈ Finset.univ.filter (fun c : Fin n → Fin (ℓ + 1) ↦ ∑ i, (c i : ℕ) = ℓ),
        ∏ i, (G i).edgeMatchingCount (c i) := by
  classical
  induction n generalizing ℓ with
  | zero =>
    by_cases hℓ : ℓ = 0
    · subst hℓ; simp
    · rw [edgeMatchingCount_eq_zero_of_gt _ (by simp; omega)]
      exact (Finset.sum_eq_zero fun c hc ↦ by
        have hsum := (Finset.mem_filter.mp hc).2; simp at hsum; exact (hℓ hsum.symm).elim).symm
  | succ n ih =>
    let eOpt : Option (Fin n) ≃ Fin (n + 1) := (finSuccEquiv n).symm
    let G' : ∀ i : Option (Fin n), SimpleGraph (W (eOpt i)) := fun i ↦ G (eOpt i)
    have hiso : sigmaGraph G ≃g sigmaGraph G' := (sigmaGraphCongrIso eOpt fun _ ↦ Iso.refl).symm
    rw [hiso.edgeMatchingCount_eq, (sigmaGraphOptionIso G').edgeMatchingCount_eq,
      edgeMatchingCount_sum]
    simp_rw [ih (fun i ↦ G' (some i)), Finset.mul_sum]; rw [Finset.sum_sigma']
    refine Finset.sum_bij (fun p hp j ↦ Option.elim'
        (⟨p.1, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp
          (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1))⟩ : Fin (ℓ + 1))
        (fun i ↦ ⟨(p.2 i : ℕ), Nat.lt_succ_of_le
          ((Nat.lt_succ_iff.mp (p.2 i).isLt).trans (Nat.sub_le ℓ p.1))⟩) (eOpt.symm j)) ?_ ?_ ?_ ?_
    · rintro ⟨k, c⟩ hp
      obtain ⟨hk, hc⟩ := Finset.mem_sigma.mp hp
      have hk_le : k ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      let val : Option (Fin n) → ℕ := Option.elim' k fun i ↦ (c i : ℕ)
      have hsum : ∑ j : Fin (n + 1), Fin.val (Option.elim' (⟨k, Nat.lt_succ_of_le hk_le⟩ :
          Fin (ℓ + 1)) (fun i ↦ (⟨(c i : ℕ), Nat.lt_succ_of_le
            ((Nat.lt_succ_iff.mp (c i).isLt).trans (Nat.sub_le ℓ k))⟩ : Fin (ℓ + 1)))
          (eOpt.symm j)) = ∑ x : Option (Fin n), val x :=
        (Fintype.sum_equiv eOpt val _ fun x ↦ by cases x <;> simp [val]).symm
      rw [hsum, Fintype.sum_option]
      simpa [val, (Finset.mem_filter.mp hc).2] using Nat.add_sub_cancel' hk_le
    · rintro ⟨k₁, c₁⟩ _ ⟨k₂, c₂⟩ _ heq
      have hk : k₁ = k₂ := by simpa using congrArg Fin.val (congrFun heq (eOpt none))
      subst hk; congr 1
      exact funext fun i ↦ Fin.ext (by simpa using congrArg Fin.val (congrFun heq (eOpt (some i))))
    · intro c hc
      have hcsum := (Finset.mem_filter.mp hc).2
      rw [← Fintype.sum_equiv eOpt (fun x ↦ (c (eOpt x) : ℕ)) (fun j ↦ (c j : ℕ)) (fun _ ↦ rfl),
        Fintype.sum_option] at hcsum
      have hle : ∀ i, (c (eOpt (some i)) : ℕ) ≤ ℓ - (c (eOpt none) : ℕ) := fun i ↦ by
        have hi : (c (eOpt (some i)) : ℕ) ≤ ∑ j : Fin n, (c (eOpt (some j)) : ℕ) :=
          Finset.single_le_sum (f := fun j : Fin n ↦ (c (eOpt (some j)) : ℕ))
            (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
        omega
      refine ⟨⟨(c (eOpt none) : ℕ), fun i ↦ ⟨(c (eOpt (some i)) : ℕ), Nat.lt_succ_of_le (hle i)⟩⟩,
        Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr (c (eOpt none)).isLt,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            change ∑ i, (c (eOpt (some i)) : ℕ) = ℓ - (c (eOpt none) : ℕ); omega⟩⟩,
        funext fun j ↦ ?_⟩
      cases h : eOpt.symm j with
      | none => rw [eOpt.symm_apply_eq.mp h]; exact Fin.ext rfl
      | some i => rw [eOpt.symm_apply_eq.mp h]; exact Fin.ext rfl
    · rintro ⟨k, c⟩ hp
      let term : Option (Fin n) → ℕ :=
        Option.elim' ((G' none).edgeMatchingCount k) fun i ↦ (G' (some i)).edgeMatchingCount (c i)
      have hprod : ∏ j : Fin (n + 1), (G j).edgeMatchingCount (Fin.val (Option.elim'
          (⟨k, Nat.lt_succ_of_le (Nat.lt_succ_iff.mp
            (Finset.mem_range.mp (Finset.mem_sigma.mp hp).1))⟩ : Fin (ℓ + 1))
          (fun i ↦ (⟨(c i : ℕ), Nat.lt_succ_of_le
            ((Nat.lt_succ_iff.mp (c i).isLt).trans (Nat.sub_le ℓ k))⟩ : Fin (ℓ + 1)))
          (eOpt.symm j))) = ∏ x : Option (Fin n), term x :=
        (Fintype.prod_equiv eOpt term _ fun x ↦ by cases x <;> simp [term, G']).symm
      rw [hprod, Fintype.prod_option]; rfl

/-- Matching count of an indexed disjoint union `sigmaGraph G`: sum over compositions
`c : ι → Fin (ℓ + 1)` with `∑ i, (c i : ℕ) = ℓ` of `∏ i, (G i).edgeMatchingCount (c i)`. -/
theorem edgeMatchingCount_sigmaGraph {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*}
    [∀ i, Fintype (W i)] (G : ∀ i, SimpleGraph (W i)) (ℓ : ℕ) :
    (sigmaGraph G).edgeMatchingCount ℓ =
      ∑ c ∈ Finset.univ.filter (fun c : ι → Fin (ℓ + 1) ↦ ∑ i, (c i : ℕ) = ℓ),
        ∏ i, (G i).edgeMatchingCount (c i) := by
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin ι
  let iso : sigmaGraph G ≃g sigmaGraph (fun i : Fin (Fintype.card ι) ↦ G (e.symm i)) :=
    (sigmaGraphCongrIso e.symm fun _ ↦ Iso.refl).symm
  rw [iso.edgeMatchingCount_eq, edgeMatchingCount_sigmaGraph_fin]
  refine Finset.sum_bij (fun c _ j ↦ c (e j))
    (fun c hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Fintype.sum_equiv e (fun x ↦ (c (e x) : ℕ)) (fun i ↦ (c i : ℕ)) (fun _ ↦ rfl),
        (Finset.mem_filter.mp hc).2]⟩)
    (fun _ _ _ _ h ↦ funext fun i ↦ by simpa using congrFun h (e.symm i))
    (fun c hc ↦ ⟨fun i ↦ c (e.symm i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      rw [Fintype.sum_equiv e.symm (fun x ↦ (c (e.symm x) : ℕ)) (fun i ↦ (c i : ℕ)) (fun _ ↦ rfl),
        (Finset.mem_filter.mp hc).2]⟩, funext fun j ↦ by simp⟩)
    (fun c _ ↦ Fintype.prod_equiv e.symm _ _ fun i ↦ by simp)

end DisjointUnion

/-! ### 4. Complete Bipartite Graphs and the Upper Matching Conjecture -/

section CompleteBipartiteAndUMC

/-- Exact number of `ℓ`-edge matchings in `K_{a,b}`: `a.choose ℓ * b.choose ℓ * ℓ!`. -/
theorem edgeMatchingCount_completeBipartiteGraph {α β : Type*} [Fintype α] [Fintype β] (ℓ : ℕ) :
    (completeBipartiteGraph α β).edgeMatchingCount ℓ =
      (Fintype.card α).choose ℓ * (Fintype.card β).choose ℓ * ℓ.factorial := by
  classical
  let X : Finset (α ⊕ β) := Finset.univ.map Function.Embedding.inl
  let Y : Finset (α ⊕ β) := Finset.univ.map Function.Embedding.inr
  have hbip : (completeBipartiteGraph α β).IsBipartiteWith (X : Set (α ⊕ β)) (Y : Set (α ⊕ β)) := by
    rw [show (X : Set (α ⊕ β)) = Set.range Sum.inl by ext; simp [X],
      show (Y : Set (α ⊕ β)) = Set.range Sum.inr by ext; simp [Y]]
    exact IsBipartiteWith.completeBipartiteGraph α β
  rw [hbip.edgeMatchingCount_eq_sum_powersetCard, Finset.sum_congr rfl fun S hS ↦ ?_,
    Finset.sum_const, Finset.card_powersetCard, smul_eq_mul,
    show #X = Fintype.card α by simp [X], mul_assoc]
  obtain ⟨hSX, hScard⟩ := Finset.mem_powersetCard.mp hS
  let S' : Finset ((S ∪ Y : Finset (α ⊕ β)) : Set (α ⊕ β)) := Finset.univ.filter fun u ↦ u.val ∈ S
  let Y' : Finset ((S ∪ Y : Finset (α ⊕ β)) : Set (α ⊕ β)) := Finset.univ.filter fun u ↦ u.val ∈ Y
  have hS'_card : #S' = ℓ := (card_filter_mem_union_left S Y).trans hScard
  have hY'_card : #Y' = Fintype.card β :=
    (Finset.card_bij (fun u _ ↦ u.val) (fun _ hu ↦ (Finset.mem_filter.mp hu).2)
      (fun _ _ _ _ h ↦ Subtype.ext h) (fun y hy ↦
        ⟨⟨y, Finset.mem_union_right S hy⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩, rfl⟩)).trans
      (by simp [Y])
  rw [← hS'_card, (bipartite_induce_left_right hbip hSX).edgeMatchingCount_card_left,
    Nat.card_eq_fintype_card]
  have hadj_all : ∀ (x : S') (y : Y'),
      ((completeBipartiteGraph α β).induce ((S ∪ Y : Finset (α ⊕ β)) : Set (α ⊕ β))).Adj
        x.val y.val := fun x y ↦ by
    obtain ⟨a, _, ha⟩ := Finset.mem_map.mp (hSX (Finset.mem_filter.mp x.property).2)
    obtain ⟨b, _, hb⟩ := Finset.mem_map.mp (Finset.mem_filter.mp y.property).2
    change (completeBipartiteGraph α β).Adj x.val.val y.val.val; rw [← ha, ← hb]; exact Or.inl
        ⟨rfl, rfl⟩
  let eqv : {f : S' → Y' // Function.Injective f ∧ ∀ x : S',
      ((completeBipartiteGraph α β).induce ((S ∪ Y : Finset (α ⊕ β)) : Set (α ⊕ β))).Adj
        x.val (f x).val} ≃ (S' ↪ Y') :=
    ⟨fun f ↦ ⟨f.val, f.property.1⟩, fun f ↦ ⟨f, f.injective, fun x ↦ hadj_all x (f x)⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [Fintype.card_congr eqv, Fintype.card_embedding_eq, Fintype.card_coe, Fintype.card_coe,
    hS'_card, hY'_card, Nat.descFactorial_eq_factorial_mul_choose, mul_comm]

/-- The balanced complete bipartite graph `K_{d, d}` has `d!` perfect matchings. -/
theorem perfectMatchingCount_completeBipartiteGraph (d : ℕ) :
    (completeBipartiteGraph (Fin d) (Fin d)).perfectMatchingCount = d.factorial := by
  have heven : Even (Fintype.card (Fin d ⊕ Fin d)) :=
    ⟨d, by simp only [Fintype.card_sum, Fintype.card_fin]⟩
  rw [perfectMatchingCount_of_even _ heven,
    show Fintype.card (Fin d ⊕ Fin d) / 2 = d by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega,
    edgeMatchingCount_completeBipartiteGraph]
  simp

/-- The extremal model graph `t K_{d, d}` consisting of `t` disjoint copies of `K_{d, d}`. -/
def disjointCompleteBipartite (t d : ℕ) : SimpleGraph (Σ _ : Fin t, Fin d ⊕ Fin d) :=
  sigmaGraph fun _ : Fin t ↦ completeBipartiteGraph (Fin d) (Fin d)

theorem disjointCompleteBipartite_def (t d : ℕ) :
    disjointCompleteBipartite t d =
      sigmaGraph fun _ : Fin t ↦ completeBipartiteGraph (Fin d) (Fin d) := rfl

@[simp, grind =]
theorem disjointCompleteBipartite_adj_iff (t d : ℕ) (x y : Σ _ : Fin t, Fin d ⊕ Fin d) :
    (disjointCompleteBipartite t d).Adj x y ↔
      x.1 = y.1 ∧ ((x.2.isLeft ∧ y.2.isRight) ∨ (x.2.isRight ∧ y.2.isLeft)) := by
  rcases x with ⟨i, u⟩; rcases y with ⟨j, v⟩
  rw [disjointCompleteBipartite_def, sigmaGraph_adj_mk]
  constructor
  · rintro ⟨rfl, hadj⟩; refine ⟨rfl, ?_⟩
    rcases u with a | a <;> rcases v with b | b <;> simp at hadj ⊢
  · rintro ⟨rfl, h⟩; refine ⟨rfl, ?_⟩
    rcases u with a | a <;> rcases v with b | b <;> simp at h ⊢

/-- Vertex cardinality of `disjointCompleteBipartite t d` is `2 * t * d`. -/
theorem card_disjointCompleteBipartite (t d : ℕ) :
    Fintype.card (Σ _ : Fin t, Fin d ⊕ Fin d) = 2 * t * d := by
  simp only [Fintype.card_sigma, Fintype.card_sum, Fintype.card_fin, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]; ring

/-- The graph `disjointCompleteBipartite t d` (`t K_{d,d}`) is `d`-regular. -/
theorem isRegularOfDegree_disjointCompleteBipartite (t d : ℕ)
    [DecidableRel (disjointCompleteBipartite t d).Adj] :
    (disjointCompleteBipartite t d).IsRegularOfDegree d := by
  intro ⟨i, u⟩
  rw [← card_neighborFinset_eq_degree]
  cases u with
  | inl a =>
    refine (Finset.card_bij (fun (b : Fin d) _ ↦ (⟨i, .inr b⟩ : Σ _ : Fin t, Fin d ⊕ Fin d))
      (fun _ _ ↦ ((disjointCompleteBipartite t d).mem_neighborFinset _ _).mpr
        ((disjointCompleteBipartite_adj_iff t d _ _).mpr (by simp)))
      (fun _ _ _ _ h ↦ Sum.inr.inj (eq_of_heq (Sigma.mk.inj h).2))
      (fun ⟨j, v⟩ hv ↦ ?_)).symm.trans (by rw [Finset.card_univ, Fintype.card_fin])
    have h := (disjointCompleteBipartite_adj_iff t d _ _).mp
      (((disjointCompleteBipartite t d).mem_neighborFinset _ _).mp hv)
    obtain rfl : i = j := h.1
    rcases v with b | b
    · simp at h
    · exact ⟨b, Finset.mem_univ _, rfl⟩
  | inr b =>
    refine (Finset.card_bij (fun (a : Fin d) _ ↦ (⟨i, .inl a⟩ : Σ _ : Fin t, Fin d ⊕ Fin d))
      (fun _ _ ↦ ((disjointCompleteBipartite t d).mem_neighborFinset _ _).mpr
        ((disjointCompleteBipartite_adj_iff t d _ _).mpr (by simp)))
      (fun _ _ _ _ h ↦ Sum.inl.inj (eq_of_heq (Sigma.mk.inj h).2))
      (fun ⟨j, v⟩ hv ↦ ?_)).symm.trans (by rw [Finset.card_univ, Fintype.card_fin])
    have h := (disjointCompleteBipartite_adj_iff t d _ _).mp
      (((disjointCompleteBipartite t d).mem_neighborFinset _ _).mp hv)
    obtain rfl : i = j := h.1
    rcases v with a | a
    · exact ⟨a, Finset.mem_univ _, rfl⟩
    · simp at h

/-- Composition-sum formula for `m_ℓ(t K_{d, d})`. -/
theorem edgeMatchingCount_disjointCompleteBipartite (t d ℓ : ℕ) :
    (disjointCompleteBipartite t d).edgeMatchingCount ℓ =
      ∑ c ∈ Finset.univ.filter (fun c : Fin t → Fin (ℓ + 1) ↦ ∑ i, (c i : ℕ) = ℓ),
        ∏ i : Fin t, (completeBipartiteGraph (Fin d) (Fin d)).edgeMatchingCount (c i) := by
  rw [disjointCompleteBipartite_def, edgeMatchingCount_sigmaGraph]

/-- Exact perfect-matching count of `t K_{d, d}`: `Φ(t K_{d, d}) = (d!)^t`. -/
theorem perfectMatchingCount_disjointCompleteBipartite (t d : ℕ) :
    (disjointCompleteBipartite t d).perfectMatchingCount = d.factorial ^ t := by
  have heven : Even (Fintype.card (Σ _ : Fin t, Fin d ⊕ Fin d)) :=
    ⟨t * d, by rw [card_disjointCompleteBipartite]; ring⟩
  have hhalf : Fintype.card (Σ _ : Fin t, Fin d ⊕ Fin d) / 2 = t * d := by
    rw [card_disjointCompleteBipartite, mul_assoc, Nat.mul_div_right _ (by decide)]
  rw [perfectMatchingCount_of_even _ heven, hhalf, edgeMatchingCount_disjointCompleteBipartite]
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · have hfilt : (Finset.univ.filter (fun c : Fin 0 → Fin (0 * d + 1) ↦ ∑ i, (c i : ℕ) = 0 * d)) =
        {Fin.elim0} := by
      ext c
      exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subsingleton.elim c Fin.elim0),
        fun _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    rw [hfilt, Finset.sum_singleton]; simp
  · have hd_lt : d < t * d + 1 :=
      (Nat.le_mul_of_pos_left d ht).trans_lt (Nat.lt_succ_self _)
    let c₀ : Fin t → Fin (t * d + 1) := fun _ ↦ ⟨d, hd_lt⟩
    have hc₀_mem : c₀ ∈ Finset.univ.filter
        (fun c : Fin t → Fin (t * d + 1) ↦ ∑ i, (c i : ℕ) = t * d) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [c₀]⟩
    rw [Finset.sum_eq_single c₀]
    · simp [c₀, edgeMatchingCount_completeBipartiteGraph]
    · intro c hc hne
      have hsum : ∑ i : Fin t, (c i : ℕ) = t * d := (Finset.mem_filter.mp hc).2
      have hex : ∃ i : Fin t, d < (c i : ℕ) := by
        by_contra hnot
        push Not at hnot
        have hle : ∀ i ∈ (Finset.univ : Finset (Fin t)), (c i : ℕ) ≤ d := fun i _ ↦ hnot i
        have heq_sum : ∑ i : Fin t, (c i : ℕ) = ∑ _i : Fin t, d := by simp [hsum]
        have hall := (Finset.sum_eq_sum_iff_of_le hle).mp heq_sum
        exact hne (funext fun i ↦ Fin.ext (hall i (Finset.mem_univ i)))
      obtain ⟨i, hi⟩ := hex
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [edgeMatchingCount_completeBipartiteGraph, Fintype.card_fin,
        Nat.choose_eq_zero_of_lt hi, zero_mul, zero_mul]
    · intro hnot; exact (hnot hc₀_mem).elim

/-- Object-level statement of the Friedland–Krop–Markström Upper Matching Conjecture at
`(G, d, ℓ)`: if `G` is `d`-regular on `N` vertices with `2 * d ∣ N`, then
`m_ℓ(G) ≤ m_ℓ((N / (2 * d)) K_{d, d})`. -/
def UpperMatchingConjectureAt {V : Type*} [Fintype V] (G : SimpleGraph V) (d ℓ : ℕ) : Prop :=
  (∀ v : V, Nat.card (G.neighborSet v) = d) → 2 * d ∣ Fintype.card V →
    G.edgeMatchingCount ℓ ≤
      (disjointCompleteBipartite (Fintype.card V / (2 * d)) d).edgeMatchingCount ℓ

theorem upperMatchingConjectureAt_def {V : Type*} [Fintype V] (G : SimpleGraph V) (d ℓ : ℕ) :
    G.UpperMatchingConjectureAt d ℓ =
      ((∀ v : V, Nat.card (G.neighborSet v) = d) → 2 * d ∣ Fintype.card V →
        G.edgeMatchingCount ℓ ≤
          (disjointCompleteBipartite (Fintype.card V / (2 * d)) d).edgeMatchingCount ℓ) := rfl

theorem upperMatchingConjectureAt_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d ℓ : ℕ) :
    G.UpperMatchingConjectureAt d ℓ ↔
      (G.IsRegularOfDegree d → 2 * d ∣ Fintype.card V →
        G.edgeMatchingCount ℓ ≤
          (disjointCompleteBipartite (Fintype.card V / (2 * d)) d).edgeMatchingCount ℓ) := by
  rw [upperMatchingConjectureAt_def]
  have hdeg : ∀ v : V, Nat.card (G.neighborSet v) = G.degree v := fun v ↦ by
    rw [Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
  simp only [hdeg, IsRegularOfDegree]

/-- The **Upper Matching Conjecture** (Friedland–Krop–Markström 2008). -/
def UpperMatchingConjecture : Prop :=
  ∀ (n d ℓ : ℕ) (G : SimpleGraph (Fin n)), G.UpperMatchingConjectureAt d ℓ

theorem upperMatchingConjecture_def :
    UpperMatchingConjecture =
      ∀ (n d ℓ : ℕ) (G : SimpleGraph (Fin n)), G.UpperMatchingConjectureAt d ℓ := rfl

/-- Equivalence between `SimpleGraph.UpperMatchingConjecture` on `Fin n` and over all finite
types `V : Type`. -/
theorem upperMatchingConjecture_iff_forall_fintype :
    UpperMatchingConjecture ↔
      ∀ ⦃V : Type⦄ [Fintype V] (G : SimpleGraph V) (d ℓ : ℕ), G.UpperMatchingConjectureAt d ℓ := by
  refine ⟨fun h V _ G d ℓ ↦ ?_, fun h n d ℓ G ↦ h G d ℓ⟩
  classical
  obtain ⟨e⟩ := Fintype.truncEquivFin V
  let G' : SimpleGraph (Fin (Fintype.card V)) := G.map e.toEmbedding
  let iso : G ≃g G' := ⟨e, fun {u v} ↦ by
    simp only [G', Equiv.coe_toEmbedding]
    exact ⟨fun ⟨_, a, b, hab, ha, hb⟩ ↦ by rwa [← e.injective ha, ← e.injective hb],
      fun huv ↦ ⟨fun heq ↦ G.ne_of_adj huv (e.injective heq), u, v, huv, rfl, rfl⟩⟩⟩
  rw [upperMatchingConjectureAt_iff]
  intro hreg hdvd
  have hreg' : G'.IsRegularOfDegree d := fun w ↦ by
    rw [← card_neighborFinset_eq_degree, ← hreg.degree_eq (iso.symm w),
      ← card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun x _ ↦ iso.symm x)
      (fun _ hx ↦ (G.mem_neighborFinset _ _).mpr
        (iso.symm.map_rel_iff.mpr ((G'.mem_neighborFinset _ _).mp hx)))
      (fun _ _ _ _ heq ↦ iso.symm.injective heq)
      (fun y hy ↦ ⟨iso y, (G'.mem_neighborFinset _ _).mpr
        (by simpa using iso.map_rel_iff.mpr ((G.mem_neighborFinset _ _).mp hy)), by simp⟩)
  have hcard : Fintype.card (Fin (Fintype.card V)) = Fintype.card V := Fintype.card_fin _
  have hres := (upperMatchingConjectureAt_iff G' d ℓ).mp (h (Fintype.card V) d ℓ G') hreg'
    (hcard.symm ▸ hdvd)
  rw [iso.edgeMatchingCount_eq]
  have hq : Fintype.card (Fin (Fintype.card V)) / (2 * d) = Fintype.card V / (2 * d) := by
    rw [hcard]
  let isoR : disjointCompleteBipartite (Fintype.card (Fin (Fintype.card V)) / (2 * d)) d ≃g
      disjointCompleteBipartite (Fintype.card V / (2 * d)) d :=
    sigmaGraphCongrIso (finCongr hq) fun _ ↦ Iso.refl
  exact hres.trans_eq (isoR.edgeMatchingCount_eq ℓ)

end CompleteBipartiteAndUMC

/-! ### 5. Exact `2`-Matching Identity and Unconditional `ℓ ≤ 2` Cases -/

section SmallMatchings

variable {V W : Type*} [Fintype V]

/-- Exact `2`-matching identity for any finite simple graph `G`:
`m_2(G) + ∑ v, (G.degree v).choose 2 = (#G.edgeFinset).choose 2`. -/
theorem edgeMatchingCount_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeMatchingCount 2 + ∑ v : V, (G.degree v).choose 2 = (#G.edgeFinset).choose 2 := by
  classical
  rw [edgeMatchingCount_eq_card_edgeMatchings]
  let P : Finset (Finset (Sym2 V)) := G.edgeFinset.powersetCard 2
  let p : Finset (Sym2 V) → Prop :=
    fun M ↦ ∀ ⦃e₁⦄, e₁ ∈ M → ∀ ⦃e₂⦄, e₂ ∈ M → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset
  have hdisj_eq : P.filter p = G.edgeMatchings 2 := Finset.ext fun M ↦ by
    simp only [P, p, Finset.mem_filter, Finset.mem_powersetCard, mem_edgeMatchings_iff,
      isEdgeMatching_iff_card, Finset.subset_iff, G.mem_edgeFinset]; tauto
  have hpart : #(P.filter p) + #(P.filter fun M ↦ ¬ p M) = #P :=
    Finset.card_filter_add_card_filter_not p
  have hinter_eq : #(P.filter fun M ↦ ¬ p M) = ∑ v : V, (G.degree v).choose 2 := by
    have hsum_card : ∑ v : V, (G.degree v).choose 2 =
        #(Finset.univ.sigma fun v : V ↦ (G.incidenceFinset v).powersetCard 2) := by
      rw [Finset.card_sigma]
      exact Finset.sum_congr rfl fun v _ ↦ by
        rw [Finset.card_powersetCard, G.card_incidenceFinset_eq_degree]
    rw [hsum_card]
    refine (Finset.card_bij (fun q _ ↦ q.2) ?_ ?_ ?_).symm
    · rintro ⟨v, M⟩ hq
      obtain ⟨hMsub, hMcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨fun e he ↦
        G.mem_edgeFinset.mpr (G.mem_incidenceFinset.mp (hMsub he)).1, hMcard⟩, fun hdisj ↦ ?_⟩
      obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hMcard
      exact Finset.disjoint_left.mp (hdisj (by simp) (by simp) hne)
        (Sym2.mem_toFinset.mpr (G.mem_incidenceFinset.mp (hMsub (by simp))).2)
        (Sym2.mem_toFinset.mpr (G.mem_incidenceFinset.mp (hMsub (by simp))).2)
    · rintro ⟨v₁, M₁⟩ hq₁ ⟨v₂, M₂⟩ hq₂ hMeq
      dsimp only at hMeq; subst hMeq; congr 1
      obtain ⟨hsub₁, hcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq₁).2
      obtain ⟨hsub₂, _⟩ := Finset.mem_powersetCard.mp (Finset.mem_sigma.mp hq₂).2
      obtain ⟨e₁, e₂, hne, rfl⟩ := Finset.card_eq_two.mp hcard
      by_contra hvne
      have he₁ : e₁ = s(v₁, v₂) := (Sym2.mem_and_mem_iff hvne).mp
        ⟨(G.mem_incidenceFinset.mp (hsub₁ (by simp))).2,
          (G.mem_incidenceFinset.mp (hsub₂ (by simp))).2⟩
      have he₂ : e₂ = s(v₁, v₂) := (Sym2.mem_and_mem_iff hvne).mp
        ⟨(G.mem_incidenceFinset.mp (hsub₁ (by simp))).2,
          (G.mem_incidenceFinset.mp (hsub₂ (by simp))).2⟩
      exact hne (he₁.trans he₂.symm)
    · intro M hM
      obtain ⟨hMP, hnot⟩ := Finset.mem_filter.mp hM
      obtain ⟨hMsub, hMcard⟩ := Finset.mem_powersetCard.mp hMP
      dsimp only [p] at hnot; push Not at hnot
      obtain ⟨e₁, he₁, e₂, he₂, hne, hnd⟩ := hnot
      obtain ⟨v, hv₁, hv₂⟩ := Finset.not_disjoint_iff.mp hnd
      have hM_pair : M = {e₁, e₂} := (Finset.eq_of_subset_of_card_le
        (fun e he ↦ (Finset.mem_insert.mp he).elim (· ▸ he₁)
          (fun h ↦ Finset.mem_singleton.mp h ▸ he₂))
        (by rw [hMcard, Finset.card_pair hne])).symm
      refine ⟨⟨v, M⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ v,
        Finset.mem_powersetCard.mpr ⟨fun e he ↦ ?_, hMcard⟩⟩, rfl⟩
      rw [hM_pair, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl
      · exact G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp (hMsub he₁), Sym2.mem_toFinset.mp hv₁⟩
      · exact G.mem_incidenceFinset.mpr ⟨G.mem_edgeFinset.mp (hMsub he₂), Sym2.mem_toFinset.mp hv₂⟩
  rw [← hdisj_eq, ← hinter_eq, hpart, Finset.card_powersetCard]

/-- Any two `d`-regular finite simple graphs on the same number of vertices have identical
`ℓ`-edge matching counts for all `ℓ ≤ 2`. -/
theorem IsRegularOfDegree.edgeMatchingCount_eq_of_le_two [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    {d ℓ : ℕ} (hG : G.IsRegularOfDegree d) (hH : H.IsRegularOfDegree d)
    (hcard : Fintype.card V = Fintype.card W) (hℓ : ℓ ≤ 2) :
    G.edgeMatchingCount ℓ = H.edgeMatchingCount ℓ := by
  have hedges : #G.edgeFinset = #H.edgeFinset := by
    have h₁ := G.sum_degrees_eq_twice_card_edges; have h₂ := H.sum_degrees_eq_twice_card_edges
    simp only [hG.degree_eq, hH.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h₁ h₂
    rw [hcard] at h₁; omega
  interval_cases ℓ
  · simp
  · rw [edgeMatchingCount_one, edgeMatchingCount_one, hedges]
  · have h₁ := G.edgeMatchingCount_two; have h₂ := H.edgeMatchingCount_two
    simp only [hG.degree_eq, hH.degree_eq, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h₁ h₂
    rw [hcard, hedges] at h₁; omega

/-- Unconditional proof of the Friedland–Krop–Markström Upper Matching Conjecture for `ℓ ≤ 2`. -/
theorem upperMatchingConjectureAt_of_le_two (G : SimpleGraph V) {d ℓ : ℕ} (hℓ : ℓ ≤ 2) :
    G.UpperMatchingConjectureAt d ℓ := by
  classical
  rw [upperMatchingConjectureAt_iff]
  intro hreg hdvd
  have hcard : Fintype.card V =
      Fintype.card (Σ _ : Fin (Fintype.card V / (2 * d)), Fin d ⊕ Fin d) := by
    rw [card_disjointCompleteBipartite]
    have hmul : 2 * d * (Fintype.card V / (2 * d)) = Fintype.card V := Nat.mul_div_cancel' hdvd
    linarith
  exact (hreg.edgeMatchingCount_eq_of_le_two
    (isRegularOfDegree_disjointCompleteBipartite _ d) hcard hℓ).le

/-- Unconditional `ℓ = 0` case of the Upper Matching Conjecture. -/
theorem upperMatchingConjectureAt_zero (G : SimpleGraph V) (d : ℕ) :
    G.UpperMatchingConjectureAt d 0 := upperMatchingConjectureAt_of_le_two G (by omega)

/-- Unconditional `ℓ = 1` case of the Upper Matching Conjecture. -/
theorem upperMatchingConjectureAt_one (G : SimpleGraph V) (d : ℕ) :
    G.UpperMatchingConjectureAt d 1 := upperMatchingConjectureAt_of_le_two G (by omega)

/-- Unconditional `ℓ = 2` case of the Upper Matching Conjecture. -/
theorem upperMatchingConjectureAt_two (G : SimpleGraph V) (d : ℕ) :
    G.UpperMatchingConjectureAt d 2 := upperMatchingConjectureAt_of_le_two G le_rfl

/-- Concrete evaluation witness: `m_2(K_4) = 3`. -/
theorem edgeMatchingCount_two_top_fin_four : (⊤ : SimpleGraph (Fin 4)).edgeMatchingCount 2 = 3 := by
  have h2 := (⊤ : SimpleGraph (Fin 4)).edgeMatchingCount_two
  have hedges : #(⊤ : SimpleGraph (Fin 4)).edgeFinset = 6 := by
    rw [card_edgeFinset_top_eq_card_choose_two]; decide
  have hdeg : ∑ v : Fin 4, ((⊤ : SimpleGraph (Fin 4)).degree v).choose 2 = 12 := by
    simp [complete_graph_degree]
  rw [hedges, hdeg] at h2
  change (⊤ : SimpleGraph (Fin 4)).edgeMatchingCount 2 + 12 = 15 at h2; omega

/-- Concrete evaluation witness: `m_2(K_{2,2}) = 2`. -/
theorem edgeMatchingCount_two_completeBipartiteGraph_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).edgeMatchingCount 2 = 2 := by
  rw [edgeMatchingCount_completeBipartiteGraph]; decide

/-- Positive witness for `UpperMatchingConjectureAt` on `K_{2,2}` at `d = 2, ℓ = 2`. -/
theorem upperMatchingConjectureAt_completeBipartiteGraph_two :
    (completeBipartiteGraph (Fin 2) (Fin 2)).UpperMatchingConjectureAt 2 2 :=
  upperMatchingConjectureAt_two _ 2

/-- Sharpness witness: dropping `2`-regularity allows `K_4` to exceed `m_2(K_{2,2}) = 2`. -/
theorem edgeMatchingCount_two_completeBipartiteGraph_lt_top_fin_four :
    (disjointCompleteBipartite 1 2).edgeMatchingCount 2 <
      (⊤ : SimpleGraph (Fin 4)).edgeMatchingCount 2 := by
  have h1 : (disjointCompleteBipartite 1 2).edgeMatchingCount 2 = 2 := by
    rw [disjointCompleteBipartite_def, (sigmaGraphUniqueIso _).edgeMatchingCount_eq]
    exact edgeMatchingCount_two_completeBipartiteGraph_two
  rw [h1, edgeMatchingCount_two_top_fin_four]; omega

end SmallMatchings

end SimpleGraph
