/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.SimpleGraph.BlockGraph.Basic

/-!
# Total Mutual-Visibility Sets, Numbers, and Bypass Vertices

This module develops total mutual-visibility sets, the total and independent total
mutual-visibility numbers $\mu_{\mathrm{t}}(G)$ and $\mu_{\mathrm{it}}(G)$, bypass vertices and
the bypass number $\mathrm{bp}(G)$, the exact characterization of graphs with
$\mu_{\mathrm{t}}(G) = 0$, standard graph evaluations, and bypass over-visibility, all proved
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Total mutual-visibility sets (`PaperLib.SimpleGraph.IsTotalMutualVisibilitySet`)**:
   monotonicity under subsets, relationship to mutual-visibility sets and preconnectedness,
   characterizations on `∅`, `⊤`, and `Set.univ`, universal-vertex complements, leaf sets,
   non-cut vertices of block graphs, isomorphism invariance, and geodesic convexity transfer.
2. **Total and independent total mutual-visibility numbers
   (`PaperLib.SimpleGraph.totalMutualVisibilityNumber`,
   `PaperLib.SimpleGraph.indepTotalMutualVisibilityNumber`)**:
   finite attainment, bounds against `Nat.card V`, `PaperLib.SimpleGraph.mutualVisibilityNumber`,
   and `indepNum`, isomorphism invariance, convex-cover criterion for $\mu_{\mathrm{t}}(G) = 0$,
   and $(\mu, \mu_{\mathrm{t}})$ formulas for block graphs, trees, and graphs with a universal
   vertex.
3. **Bypass vertices and the $\mu_{\mathrm{t}}(G) = 0$ characterization
   (`PaperLib.SimpleGraph.IsBypassVertex`, `PaperLib.SimpleGraph.bypassVerts`,
   `PaperLib.SimpleGraph.bypassNumber`)**:
   equivalences with absence of convex $P_3$s (`pathGraph 3 ↪g G`), decidability, isomorphism
   invariance, the bound $\mu_{\mathrm{t}}(G) \le \mathrm{bp}(G)$, singleton total
   mutual-visibility characterization, equivalence
   $\mu_{\mathrm{t}}(G) = 0 \iff \mathrm{bp}(G) = 0$, minimum-degree lower bound $2 \le \delta(G)$,
   and the girth $\ge 5$ characterization.
4. **Standard evaluations, bypass over-visibility (`PaperLib.SimpleGraph.IsBypassOverVisible`), and
   concrete witnesses**:
   exact formulas for complete graphs `⊤`, complete bipartite graphs `completeBipartiteGraph`,
   and cycles `cycleGraph n` ($n = 4$ and $n \ge 5$); the definition and API of
   `PaperLib.SimpleGraph.IsBypassOverVisible`; and concrete non-vacuity and sharpness witnesses on
   $C_4$, $K_{3,3}$, and a $6$-vertex theta graph.

## Main declarations

All declarations below live in `namespace PaperLib.SimpleGraph`:

- **Total mutual-visibility sets**: `PaperLib.SimpleGraph.IsTotalMutualVisibilitySet`,
  `PaperLib.SimpleGraph.isTotalMutualVisibilitySet_def`,
  `PaperLib.SimpleGraph.isTotalMutualVisibilitySet_iff`,
  `PaperLib.SimpleGraph.IsTotalMutualVisibilitySet.subset`,
  `PaperLib.SimpleGraph.IsTotalMutualVisibilitySet.isMutualVisibilitySet`,
  `PaperLib.SimpleGraph.IsTotalMutualVisibilitySet.preconnected`,
  `PaperLib.SimpleGraph.isTotalMutualVisibilitySet_empty_iff_preconnected`,
  `PaperLib.SimpleGraph.Connected.isTotalMutualVisibilitySet_empty`,
  `PaperLib.SimpleGraph.isTotalMutualVisibilitySet_top`,
  `PaperLib.SimpleGraph.isTotalMutualVisibilitySet_univ_iff`,
  `PaperLib.SimpleGraph.IsUniversal.isTotalMutualVisibilitySet_sdiff_singleton`,
  `PaperLib.SimpleGraph.Connected.isTotalMutualVisibilitySet_leafSet`,
  `PaperLib.SimpleGraph.IsBlockGraph.isTotalMutualVisibilitySet_nonCutVerts`,
  `PaperLib.SimpleGraph.Iso.isTotalMutualVisibilitySet_image_iff`,
  `PaperLib.SimpleGraph.Iso.isTotalMutualVisibilitySet_preimage_iff`,
  `PaperLib.SimpleGraph.IsConvexSet.isTotalMutualVisibilitySet_induce`,
  `PaperLib.SimpleGraph.Subgraph.IsConvex.isTotalMutualVisibilitySet_coe`.
- **Total & independent total mutual-visibility numbers**:
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_def`,
  `PaperLib.SimpleGraph.IsTotalMutualVisibilitySet.card_le_totalMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.IsTotalMutualVisibilitySet.ncard_le_totalMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.Connected.exists_isTotalMutualVisibilitySet_ncard_eq`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_le_card`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_le_mutualVisibilityNumber`,
  `PaperLib.SimpleGraph.Iso.totalMutualVisibilityNumber_eq`,
  `PaperLib.SimpleGraph.indepTotalMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.indepTotalMutualVisibilityNumber_def`,
  `PaperLib.SimpleGraph.card_le_indepTotalMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.ncard_le_indepTotalMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.Connected.exists_isIndepSet_isTotalMutualVisibilitySet_ncard_eq`,
  `PaperLib.SimpleGraph.indepTotalMutualVisibilityNumber_le_totalMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.indepTotalMutualVisibilityNumber_le_indepNum`,
  `PaperLib.SimpleGraph.Iso.indepTotalMutualVisibilityNumber_eq`,
  `Connected.one_le_indepTotalMutualVisibilityNumber_iff_one_le_totalMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.Connected.totalMutualVisibilityNumber_eq_zero_iff`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_eq_zero_of_convex_cover`,
  `PaperLib.SimpleGraph.IsBlockGraph.totalMutualVisibilityNumber_eq_mutualVisibilityNumber`,
  `PaperLib.SimpleGraph.IsTree.totalMutualVisibilityNumber_eq_mutualVisibilityNumber`,
  `PaperLib.SimpleGraph.IsTree.totalMutualVisibilityNumber_eq_ncard_leafSet`,
  `PaperLib.SimpleGraph.IsTree.indepTotalMutualVisibilityNumber_eq_totalMutualVisibilityNumber`,
  `PaperLib.SimpleGraph.IsUniversal.totalMutualVisibilityNumber_eq_mutualVisibilityNumber`,
  `PaperLib.SimpleGraph.IsUniversal.totalMutualVisibilityNumber_eq_card_sub_one_of_ne_top`.
- **Bypass vertices & $\mu_{\mathrm{t}} = 0$**: `PaperLib.SimpleGraph.IsBypassVertex`,
  `PaperLib.SimpleGraph.isBypassVertex_def`, `PaperLib.SimpleGraph.isBypassVertex_iff`,
  `PaperLib.SimpleGraph.instDecidablePredIsBypassVertex`,
  `PaperLib.SimpleGraph.isBypassVertex_iff_not_exists_convex_p3`,
  `PaperLib.SimpleGraph.isBypassVertex_iff_not_exists_pathGraph_three_convex`,
  `PaperLib.SimpleGraph.Iso.isBypassVertex_iff`, `PaperLib.SimpleGraph.bypassVerts`,
  `PaperLib.SimpleGraph.bypassVerts_def`, `PaperLib.SimpleGraph.mem_bypassVerts_iff`,
  `PaperLib.SimpleGraph.bypassNumber`, `PaperLib.SimpleGraph.bypassNumber_def`,
  `PaperLib.SimpleGraph.Iso.bypassVerts_image`, `PaperLib.SimpleGraph.Iso.bypassNumber_eq`,
  `PaperLib.SimpleGraph.bypassNumber_le_card`,
  `PaperLib.SimpleGraph.IsTotalMutualVisibilitySet.not_mem_of_not_isBypassVertex`,
  `PaperLib.SimpleGraph.IsTotalMutualVisibilitySet.subset_bypassVerts`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_le_bypassNumber`,
  `PaperLib.SimpleGraph.Connected.isTotalMutualVisibilitySet_singleton_iff_isBypassVertex`,
  `PaperLib.SimpleGraph.Connected.totalMutualVisibilityNumber_eq_zero_iff_bypassNumber_eq_zero`,
  `PaperLib.SimpleGraph.Connected.two_le_minDegree_of_totalMutualVisibilityNumber_eq_zero`,
  `Connected.totalMutualVisibilityNumber_eq_zero_iff_two_le_minDegree_of_five_le_egirth`,
  `Connected.totalMutualVisibilityNumber_eq_zero_iff_two_le_minDegree_of_five_le_girth`.
- **Standard evaluations, bypass over-visibility & witnesses**:
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_top`,
  `PaperLib.SimpleGraph.indepTotalMutualVisibilityNumber_top`,
  `PaperLib.SimpleGraph.bypassVerts_top`, `PaperLib.SimpleGraph.bypassNumber_top`,
  `PaperLib.SimpleGraph.bypassVerts_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.bypassNumber_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_completeBipartiteGraph`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_completeBipartiteGraph_fin`,
  `PaperLib.SimpleGraph.bypassVerts_cycleGraph_of_five_le`,
  `PaperLib.SimpleGraph.bypassNumber_cycleGraph_of_five_le`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_cycleGraph_of_five_le`,
  `PaperLib.SimpleGraph.bypassVerts_cycleGraph_four`,
  `PaperLib.SimpleGraph.bypassNumber_cycleGraph_four`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_cycleGraph_four`,
  `PaperLib.SimpleGraph.indepTotalMutualVisibilityNumber_cycleGraph_four`,
  `PaperLib.SimpleGraph.IsBypassOverVisible`, `PaperLib.SimpleGraph.isBypassOverVisible_def`,
  `PaperLib.SimpleGraph.isBypassOverVisible_iff`,
  `PaperLib.SimpleGraph.IsBypassOverVisible.connected`,
  `PaperLib.SimpleGraph.IsBypassOverVisible.exists_mem_sdiff`,
  `PaperLib.SimpleGraph.IsBypassOverVisible.indepTotalMutualVisibilityNumber_eq`,
  `PaperLib.SimpleGraph.Iso.isBypassOverVisible_iff`,
  `PaperLib.SimpleGraph.not_isTotalMutualVisibilitySet_cycleGraph_four_zero_two`,
  `PaperLib.SimpleGraph.totalMutualVisibilityNumber_lt_bypassNumber_k33`,
  `PaperLib.SimpleGraph.not_isBypassOverVisible_cycleGraph_four`,
  `PaperLib.SimpleGraph.exists_isBypassOverVisible_fin_six`.

## References

* Jing Tian, Sandi Klavžar, *Graphs with total mutual-visibility number zero and total
  mutual-visibility in Cartesian products*, arXiv:2212.07193 (2022) (source licensed under CC BY
  4.0).
-/

public section

namespace PaperLib.SimpleGraph

open _root_.SimpleGraph

/-! ### 1. Total Mutual-Visibility Sets -/

section TotalMutualVisibilitySet

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex subset `S : Set V` is a *total mutual-visibility set* of `G` if every pair of
vertices `u` and `v` of `G` is `S`-mutually visible. -/
@[expose]
def IsTotalMutualVisibilitySet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃u v : V⦄, G.IsMutualVisible S u v

/-- Definitional expansion of `PaperLib.SimpleGraph.IsTotalMutualVisibilitySet`. -/
lemma isTotalMutualVisibilitySet_def (G : SimpleGraph V) (S : Set V) :
    IsTotalMutualVisibilitySet G S ↔ ∀ ⦃u v : V⦄, G.IsMutualVisible S u v :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsTotalMutualVisibilitySet`. -/
@[grind =]
theorem isTotalMutualVisibilitySet_iff {S : Set V} :
    IsTotalMutualVisibilitySet G S ↔ ∀ ⦃u v : V⦄, G.IsMutualVisible S u v :=
  Iff.rfl

/-- Total mutual-visibility sets are downward closed under subset inclusion. -/
theorem IsTotalMutualVisibilitySet.subset {S S' : Set V} (hsub : S' ⊆ S)
    (hS : IsTotalMutualVisibilitySet G S) : IsTotalMutualVisibilitySet G S' :=
  fun _ _ ↦ (hS).anti hsub

/-- Every total mutual-visibility set is a mutual-visibility set. -/
theorem IsTotalMutualVisibilitySet.isMutualVisibilitySet {S : Set V}
    (hS : IsTotalMutualVisibilitySet G S) : G.IsMutualVisibilitySet S :=
  fun _ _ _ _ ↦ @hS _ _

/-- Any graph admitting a total mutual-visibility set is preconnected. -/
theorem IsTotalMutualVisibilitySet.preconnected {S : Set V}
    (hS : IsTotalMutualVisibilitySet G S) : G.Preconnected :=
  fun u v ↦ let ⟨p, _⟩ := hS (u := u) (v := v); ⟨p⟩

/-- The empty vertex set `∅` is a total mutual-visibility set if and only if `G` is
preconnected. -/
theorem isTotalMutualVisibilitySet_empty_iff_preconnected :
    IsTotalMutualVisibilitySet G ∅ ↔ G.Preconnected := by
  refine ⟨IsTotalMutualVisibilitySet.preconnected, fun h u v ↦ ?_⟩
  obtain ⟨p, hlen⟩ := (h u v).exists_walk_length_eq_edist
  exact ⟨p, hlen, fun _ _ hx ↦ hx⟩

/-- In any connected simple graph, `∅` is a total mutual-visibility set. -/
theorem Connected.isTotalMutualVisibilitySet_empty (hG : G.Connected) :
    IsTotalMutualVisibilitySet G ∅ :=
  isTotalMutualVisibilitySet_empty_iff_preconnected.mpr hG.preconnected

/-- In the complete graph `⊤`, every subset of vertices is a total mutual-visibility set. -/
theorem isTotalMutualVisibilitySet_top (S : Set V) :
    IsTotalMutualVisibilitySet (⊤ : SimpleGraph V) S := fun u v ↦ by
  by_cases huv : u = v
  · exact huv ▸ (⊤ : SimpleGraph V).isMutualVisible_self S u
  · exact ((top_adj u v).mpr huv).isMutualVisible S

/-- `Set.univ` is a total mutual-visibility set of `G` if and only if `G = ⊤`. -/
theorem isTotalMutualVisibilitySet_univ_iff :
    IsTotalMutualVisibilitySet G Set.univ ↔ G = ⊤ :=
  ⟨fun h ↦ isMutualVisibilitySet_univ_iff.mp h.isMutualVisibilitySet,
    fun h ↦ h ▸ isTotalMutualVisibilitySet_top Set.univ⟩

/-- If `u` is a universal vertex of `G`, then `{u}ᶜ` is a total mutual-visibility set. -/
theorem IsUniversal.isTotalMutualVisibilitySet_sdiff_singleton {u : V} (hu : G.IsUniversal u) :
    IsTotalMutualVisibilitySet G {u}ᶜ :=
  fun x y ↦ PaperLib.SimpleGraph.IsUniversal.isMutualVisible_sdiff_singleton hu x y

/-- In any connected simple graph, the leaf set `G.leafSet` is a total mutual-visibility set. -/
theorem Connected.isTotalMutualVisibilitySet_leafSet (hG : G.Connected) :
    IsTotalMutualVisibilitySet G G.leafSet :=
  fun u v ↦ PaperLib.SimpleGraph.isMutualVisible_leafSet (hG u v)

/-- In any connected block graph, the set of non-cut vertices is a total mutual-visibility set. -/
theorem IsBlockGraph.isTotalMutualVisibilitySet_nonCutVerts (hConn : G.Connected)
    (hBG : IsBlockGraph G) : IsTotalMutualVisibilitySet G {v : V | ¬ G.IsCutVertex v} :=
  fun u v ↦ hBG.isMutualVisible_nonCutVerts hConn u v

/-- Graph isomorphisms preserve and reflect total mutual-visibility sets under direct image. -/
theorem Iso.isTotalMutualVisibilitySet_image_iff (e : G ≃g H) {S : Set V} :
    IsTotalMutualVisibilitySet H (e '' S) ↔ IsTotalMutualVisibilitySet G S := by
  refine ⟨fun h u v ↦ e.isMutualVisible_image_iff.mp (h (u := e u) (v := e v)), fun h u' v' ↦ ?_⟩
  obtain ⟨u, rfl⟩ := e.surjective u'
  obtain ⟨v, rfl⟩ := e.surjective v'
  exact e.isMutualVisible_image_iff.mpr (h (u := u) (v := v))

/-- Graph isomorphisms preserve and reflect total mutual-visibility sets under preimage. -/
theorem Iso.isTotalMutualVisibilitySet_preimage_iff (e : G ≃g H) {T : Set W} :
    IsTotalMutualVisibilitySet G (e ⁻¹' T) ↔ IsTotalMutualVisibilitySet H T := by
  simpa [Set.image_preimage_eq T e.surjective] using
    (Iso.isTotalMutualVisibilitySet_image_iff e (S := e ⁻¹' T)).symm

/-- Restricting a total mutual-visibility set `X` of `G` to a geodesically convex subset `S`
yields a total mutual-visibility set in `G.induce S`. -/
theorem IsConvexSet.isTotalMutualVisibilitySet_induce {S X : Set V} (hS : IsConvexSet G S)
    (hX : IsTotalMutualVisibilitySet G X) :
    IsTotalMutualVisibilitySet (G.induce S) (Subtype.val ⁻¹' X) :=
  fun u v ↦ (hS.isMutualVisible_induce_iff u.property v.property).mpr (hX (u := u.val) (v := v.val))

/-- Restricting a total mutual-visibility set `X` of `G` to a geodesically convex subgraph `K`
yields a total mutual-visibility set in `K.coe`. -/
theorem Subgraph.IsConvex.isTotalMutualVisibilitySet_coe {K : G.Subgraph} (hK : Subgraph.IsConvex K)
    {X : Set V} (hX : IsTotalMutualVisibilitySet G X) :
    IsTotalMutualVisibilitySet K.coe (Subtype.val ⁻¹' X) :=
  fun u v ↦ (hK.isMutualVisible_coe_iff u.property v.property).mpr (hX (u := u.val) (v := v.val))

end TotalMutualVisibilitySet

/-! ### 2. Total and Independent Total Mutual-Visibility Numbers -/

section TotalMutualVisibilityNumber

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The *total mutual-visibility number* `totalMutualVisibilityNumber G` ($\mu_{\mathrm{t}}(G)$):
the maximum cardinality of a finite total mutual-visibility set of `G` (totalized to `0` if empty
or unbounded). -/
@[expose]
noncomputable def totalMutualVisibilityNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : Finset V, S.card = n ∧ IsTotalMutualVisibilitySet G (S : Set V)}

/-- Definitional expansion of `PaperLib.SimpleGraph.totalMutualVisibilityNumber`. -/
lemma totalMutualVisibilityNumber_def (G : SimpleGraph V) :
    totalMutualVisibilityNumber G =
      sSup {n | ∃ S : Finset V, S.card = n ∧ IsTotalMutualVisibilitySet G (S : Set V)} :=
  rfl

private lemma bddAbove_tmvCardSet (G : SimpleGraph V) [Finite V] :
    BddAbove {n | ∃ S : Finset V, S.card = n ∧ IsTotalMutualVisibilitySet G (S : Set V)} := by
  have _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨S, h, _⟩ ↦ h ▸ Finset.card_le_univ S⟩

private lemma nonempty_tmvCardSet (hG : G.Preconnected) :
    {n | ∃ S : Finset V, S.card = n ∧ IsTotalMutualVisibilitySet G (S : Set V)}.Nonempty :=
  ⟨0, ∅, Finset.card_empty, by
    simpa [Finset.coe_empty] using isTotalMutualVisibilitySet_empty_iff_preconnected.mpr hG⟩

/-- The cardinality of any finite total mutual-visibility set is at most
`totalMutualVisibilityNumber G`. -/
theorem IsTotalMutualVisibilitySet.card_le_totalMutualVisibilityNumber [Finite V] {S : Finset V}
    (hS : IsTotalMutualVisibilitySet G (S : Set V)) :
    S.card ≤ totalMutualVisibilityNumber G :=
  le_csSup (bddAbove_tmvCardSet G) ⟨S, rfl, hS⟩

/-- On a finite vertex type, the `ncard` of any total mutual-visibility set is at most
`totalMutualVisibilityNumber G`. -/
theorem IsTotalMutualVisibilitySet.ncard_le_totalMutualVisibilityNumber [Finite V] {S : Set V}
    (hS : IsTotalMutualVisibilitySet G S) : S.ncard ≤ totalMutualVisibilityNumber G := by
  have hfin : S.Finite := S.toFinite
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact IsTotalMutualVisibilitySet.card_le_totalMutualVisibilityNumber (by simpa using hS)

/-- Every finite connected graph admits a total mutual-visibility set attaining
`totalMutualVisibilityNumber G`. -/
theorem Connected.exists_isTotalMutualVisibilitySet_ncard_eq [Finite V] (hConn : G.Connected) :
    ∃ S : Set V, IsTotalMutualVisibilitySet G S ∧ S.ncard = totalMutualVisibilityNumber G := by
  obtain ⟨S, hcard, hS⟩ :=
    Nat.sSup_mem (nonempty_tmvCardSet hConn.preconnected) (bddAbove_tmvCardSet G)
  exact ⟨S, hS, by rw [Set.ncard_coe_finset, hcard, ← totalMutualVisibilityNumber_def]⟩

private lemma nat_sSup_le {S : Set ℕ} {k : ℕ} (h : ∀ n ∈ S, n ≤ k) : sSup S ≤ k := by
  by_cases hne : S.Nonempty
  · exact csSup_le hne h
  · simp [Set.not_nonempty_iff_eq_empty.mp hne]

/-- On a finite vertex type, `totalMutualVisibilityNumber G ≤ Nat.card V`. -/
theorem totalMutualVisibilityNumber_le_card [Finite V] (G : SimpleGraph V) :
    totalMutualVisibilityNumber G ≤ Nat.card V := by
  have _ : Fintype V := Fintype.ofFinite V
  rw [totalMutualVisibilityNumber_def, Nat.card_eq_fintype_card]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, _⟩
  exact Finset.card_le_univ S

/-- On a finite vertex type, `totalMutualVisibilityNumber G ≤ mutualVisibilityNumber G`. -/
theorem totalMutualVisibilityNumber_le_mutualVisibilityNumber [Finite V] (G : SimpleGraph V) :
    totalMutualVisibilityNumber G ≤ mutualVisibilityNumber G := by
  rw [totalMutualVisibilityNumber_def]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, hS⟩
  exact PaperLib.SimpleGraph.IsMutualVisibilitySet.card_le_mutualVisibilityNumber
    hS.isMutualVisibilitySet

/-- Graph isomorphisms preserve `totalMutualVisibilityNumber`. -/
theorem Iso.totalMutualVisibilityNumber_eq (e : G ≃g H) :
    totalMutualVisibilityNumber G = totalMutualVisibilityNumber H := by
  rw [totalMutualVisibilityNumber_def, totalMutualVisibilityNumber_def]
  congr 1
  ext n
  constructor
  · rintro ⟨S, rfl, hS⟩
    refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact (Iso.isTotalMutualVisibilitySet_image_iff e).mpr hS
  · rintro ⟨T, rfl, hT⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, Finset.card_map _, ?_⟩
    rw [Finset.coe_map]
    exact (Iso.isTotalMutualVisibilitySet_image_iff e.symm).mpr hT

/-- The *independent total mutual-visibility number* `indepTotalMutualVisibilityNumber G`
($\mu_{\mathrm{it}}(G)$): the maximum cardinality of a finite independent total mutual-visibility
set of `G` (totalized to `0` if empty or unbounded). -/
@[expose]
noncomputable def indepTotalMutualVisibilityNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V) ∧
    IsTotalMutualVisibilitySet G (S : Set V)}

/-- Definitional expansion of `PaperLib.SimpleGraph.indepTotalMutualVisibilityNumber`. -/
lemma indepTotalMutualVisibilityNumber_def (G : SimpleGraph V) :
    indepTotalMutualVisibilityNumber G =
      sSup {n | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V) ∧
        IsTotalMutualVisibilitySet G (S : Set V)} :=
  rfl

private lemma bddAbove_itmvCardSet (G : SimpleGraph V) [Finite V] :
    BddAbove {n | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V) ∧
      IsTotalMutualVisibilitySet G (S : Set V)} := by
  have _ : Fintype V := Fintype.ofFinite V
  exact ⟨Fintype.card V, fun _ ⟨S, h, _, _⟩ ↦ h ▸ Finset.card_le_univ S⟩

private lemma nonempty_itmvCardSet (hG : G.Preconnected) :
    {n | ∃ S : Finset V, S.card = n ∧ G.IsIndepSet (S : Set V) ∧
      IsTotalMutualVisibilitySet G (S : Set V)}.Nonempty :=
  ⟨0, ∅, Finset.card_empty, by simp [Set.pairwise_empty], by
    simpa [Finset.coe_empty] using isTotalMutualVisibilitySet_empty_iff_preconnected.mpr hG⟩

/-- The cardinality of any finite independent total mutual-visibility set is at most
`indepTotalMutualVisibilityNumber G`. -/
theorem card_le_indepTotalMutualVisibilityNumber [Finite V] {S : Finset V}
    (hInd : G.IsIndepSet (S : Set V)) (hTot : IsTotalMutualVisibilitySet G (S : Set V)) :
    S.card ≤ indepTotalMutualVisibilityNumber G :=
  le_csSup (bddAbove_itmvCardSet G) ⟨S, rfl, hInd, hTot⟩

/-- On a finite vertex type, the `ncard` of any independent total mutual-visibility set is at most
`indepTotalMutualVisibilityNumber G`. -/
theorem ncard_le_indepTotalMutualVisibilityNumber [Finite V] {S : Set V}
    (hInd : G.IsIndepSet S) (hTot : IsTotalMutualVisibilitySet G S) :
    S.ncard ≤ indepTotalMutualVisibilityNumber G := by
  have hfin : S.Finite := S.toFinite
  rw [Set.ncard_eq_toFinset_card S hfin]
  exact card_le_indepTotalMutualVisibilityNumber (by simpa using hInd) (by simpa using hTot)

/-- Every finite connected graph admits an independent total mutual-visibility set attaining
`indepTotalMutualVisibilityNumber G`. -/
theorem Connected.exists_isIndepSet_isTotalMutualVisibilitySet_ncard_eq [Finite V]
    (hConn : G.Connected) :
    ∃ S : Set V, G.IsIndepSet S ∧ IsTotalMutualVisibilitySet G S ∧
      S.ncard = indepTotalMutualVisibilityNumber G := by
  obtain ⟨S, hcard, hInd, hTot⟩ :=
    Nat.sSup_mem (nonempty_itmvCardSet hConn.preconnected) (bddAbove_itmvCardSet G)
  exact ⟨S, hInd, hTot, by rw [Set.ncard_coe_finset, hcard, ← indepTotalMutualVisibilityNumber_def]⟩

/-- On a finite vertex type,
`indepTotalMutualVisibilityNumber G ≤ totalMutualVisibilityNumber G`. -/
theorem indepTotalMutualVisibilityNumber_le_totalMutualVisibilityNumber [Finite V]
    (G : SimpleGraph V) :
    indepTotalMutualVisibilityNumber G ≤ totalMutualVisibilityNumber G := by
  rw [indepTotalMutualVisibilityNumber_def]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, _, hTot⟩
  exact hTot.card_le_totalMutualVisibilityNumber

/-- On a finite vertex type, `indepTotalMutualVisibilityNumber G ≤ G.indepNum`. -/
theorem indepTotalMutualVisibilityNumber_le_indepNum [Finite V] (G : SimpleGraph V) :
    indepTotalMutualVisibilityNumber G ≤ G.indepNum := by
  rw [indepTotalMutualVisibilityNumber_def]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, hInd, _⟩
  exact IsIndepSet.card_le_indepNum hInd

private lemma iso_isIndepSet_image_iff (e : G ≃g H) {S : Set V} :
    H.IsIndepSet (e '' S) ↔ G.IsIndepSet S := by
  refine ⟨fun h u hu v hv huv hadj ↦
      h (Set.mem_image_of_mem e hu) (Set.mem_image_of_mem e hv)
        (e.injective.ne huv) (e.map_adj_iff.mpr hadj),
    fun h _ ⟨u, hu, hux⟩ _ ⟨v, hv, hvy⟩ huv hadj ↦ ?_⟩
  subst hux hvy
  exact h hu hv (e.injective.ne_iff.mp huv) (e.map_adj_iff.mp hadj)

/-- Graph isomorphisms preserve `indepTotalMutualVisibilityNumber`. -/
theorem Iso.indepTotalMutualVisibilityNumber_eq (e : G ≃g H) :
    indepTotalMutualVisibilityNumber G = indepTotalMutualVisibilityNumber H := by
  rw [indepTotalMutualVisibilityNumber_def, indepTotalMutualVisibilityNumber_def]
  congr 1
  ext n
  constructor
  · rintro ⟨S, rfl, hInd, hTot⟩
    refine ⟨S.map e.toEquiv.toEmbedding, Finset.card_map _, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact (iso_isIndepSet_image_iff e).mpr hInd
    · rw [Finset.coe_map]
      exact (Iso.isTotalMutualVisibilitySet_image_iff e).mpr hTot
  · rintro ⟨T, rfl, hInd, hTot⟩
    refine ⟨T.map e.symm.toEquiv.toEmbedding, Finset.card_map _, ?_, ?_⟩
    · rw [Finset.coe_map]
      exact (iso_isIndepSet_image_iff e.symm).mpr hInd
    · rw [Finset.coe_map]
      exact (Iso.isTotalMutualVisibilitySet_image_iff e.symm).mpr hTot

/-- In any finite connected graph, `1 ≤ indepTotalMutualVisibilityNumber G` if and only if
`1 ≤ totalMutualVisibilityNumber G`. -/
theorem Connected.one_le_indepTotalMutualVisibilityNumber_iff_one_le_totalMutualVisibilityNumber
    [Finite V] (hConn : G.Connected) :
    1 ≤ indepTotalMutualVisibilityNumber G ↔ 1 ≤ totalMutualVisibilityNumber G := by
  refine ⟨fun h ↦ h.trans (indepTotalMutualVisibilityNumber_le_totalMutualVisibilityNumber G),
    fun h ↦ ?_⟩
  obtain ⟨S, hS, hcard⟩ := Connected.exists_isTotalMutualVisibilitySet_ncard_eq hConn
  have hne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  obtain ⟨x, hx⟩ := hne
  have hsub : IsTotalMutualVisibilitySet G ({x} : Set V) :=
    hS.subset (Set.singleton_subset_iff.mpr hx)
  simpa using ncard_le_indepTotalMutualVisibilityNumber (Set.pairwise_singleton x _) hsub

/-- In any finite connected graph, `totalMutualVisibilityNumber G = 0` if and only if no singleton
`{x}` is a total mutual-visibility set of `G`. -/
theorem Connected.totalMutualVisibilityNumber_eq_zero_iff [Finite V] (hConn : G.Connected) :
    totalMutualVisibilityNumber G = 0 ↔ ∀ x : V, ¬ IsTotalMutualVisibilitySet G {x} := by
  refine ⟨fun hzero x hx ↦ ?_, fun hno ↦ ?_⟩
  · have hle : ({x} : Set V).ncard ≤ totalMutualVisibilityNumber G :=
      hx.ncard_le_totalMutualVisibilityNumber
    rw [Set.ncard_singleton, hzero] at hle
    omega
  · by_contra hne
    obtain ⟨S, hS, hcard⟩ := Connected.exists_isTotalMutualVisibilitySet_ncard_eq hConn
    have hSne : S.Nonempty := Set.nonempty_of_ncard_ne_zero (hcard ▸ hne)
    obtain ⟨x, hx⟩ := hSne
    exact hno x (hS.subset (Set.singleton_subset_iff.mpr hx))

/-- If `V` is covered by geodesically convex subsets `V_i i` each inducing a graph with
`totalMutualVisibilityNumber = 0`, then `totalMutualVisibilityNumber G = 0`. -/
theorem totalMutualVisibilityNumber_eq_zero_of_convex_cover [Finite V] {ι : Type*}
    (V_i : ι → Set V) (hcov : (⋃ i, V_i i) = Set.univ) (hconv : ∀ i, IsConvexSet G (V_i i))
    (hzero : ∀ i, totalMutualVisibilityNumber (G.induce (V_i i)) = 0) :
    totalMutualVisibilityNumber G = 0 := by
  rw [totalMutualVisibilityNumber_def]
  refine le_antisymm (nat_sSup_le ?_) (Nat.zero_le _)
  rintro n ⟨S, rfl, hS⟩
  by_contra! hpos
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  have hv_mem : v ∈ ⋃ i, V_i i := hcov ▸ Set.mem_univ v
  obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hv_mem
  have hind : IsTotalMutualVisibilitySet (G.induce (V_i i)) ({⟨v, hvi⟩} : Set (V_i i)) :=
    (IsConvexSet.isTotalMutualVisibilitySet_induce (hconv i) hS).subset
      (Set.singleton_subset_iff.mpr hv)
  have hle : ({⟨v, hvi⟩} : Set (V_i i)).ncard ≤ totalMutualVisibilityNumber (G.induce (V_i i)) :=
    hind.ncard_le_totalMutualVisibilityNumber
  rw [Set.ncard_singleton, hzero i] at hle
  omega

/-- Every finite connected block graph satisfies
`totalMutualVisibilityNumber G = mutualVisibilityNumber G`. -/
theorem IsBlockGraph.totalMutualVisibilityNumber_eq_mutualVisibilityNumber [Finite V]
    (hConn : G.Connected) (hBG : IsBlockGraph G) :
    totalMutualVisibilityNumber G = mutualVisibilityNumber G :=
  le_antisymm (totalMutualVisibilityNumber_le_mutualVisibilityNumber G) <|
    (hBG.mutualVisibilityNumber_eq_ncard_nonCutVerts hConn).symm ▸
      (IsBlockGraph.isTotalMutualVisibilitySet_nonCutVerts
        hConn hBG).ncard_le_totalMutualVisibilityNumber

/-- Every finite tree satisfies `totalMutualVisibilityNumber G = mutualVisibilityNumber G`. -/
theorem IsTree.totalMutualVisibilityNumber_eq_mutualVisibilityNumber [Finite V] (hT : G.IsTree) :
    totalMutualVisibilityNumber G = mutualVisibilityNumber G :=
  IsBlockGraph.totalMutualVisibilityNumber_eq_mutualVisibilityNumber hT.connected
    (PaperLib.SimpleGraph.IsTree.isBlockGraph hT)

/-- For any finite nontrivial tree `T`, `totalMutualVisibilityNumber T = T.leafSet.ncard`. -/
theorem IsTree.totalMutualVisibilityNumber_eq_ncard_leafSet [Finite V] [Nontrivial V]
    (hT : G.IsTree) : totalMutualVisibilityNumber G = G.leafSet.ncard :=
  (IsTree.totalMutualVisibilityNumber_eq_mutualVisibilityNumber hT).trans
    (PaperLib.SimpleGraph.IsTree.mutualVisibilityNumber_eq_ncard_leafSet hT)

/-- For any finite tree `T` with at least `3` vertices,
`indepTotalMutualVisibilityNumber T = totalMutualVisibilityNumber T`. -/
theorem IsTree.indepTotalMutualVisibilityNumber_eq_totalMutualVisibilityNumber [Finite V]
    (hT : G.IsTree) (hcard : 3 ≤ Nat.card V) :
    indepTotalMutualVisibilityNumber G = totalMutualVisibilityNumber G := by
  have : Nontrivial V := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  refine le_antisymm (indepTotalMutualVisibilityNumber_le_totalMutualVisibilityNumber G) ?_
  rw [IsTree.totalMutualVisibilityNumber_eq_ncard_leafSet hT]
  exact ncard_le_indepTotalMutualVisibilityNumber (hT.connected.isIndepSet_leafSet hcard)
    (Connected.isTotalMutualVisibilitySet_leafSet hT.connected)

/-- Every finite graph admitting a universal vertex satisfies
`totalMutualVisibilityNumber G = mutualVisibilityNumber G`. -/
theorem IsUniversal.totalMutualVisibilityNumber_eq_mutualVisibilityNumber [Finite V] {u : V}
    (hu : G.IsUniversal u) : totalMutualVisibilityNumber G = mutualVisibilityNumber G := by
  refine le_antisymm (totalMutualVisibilityNumber_le_mutualVisibilityNumber G) ?_
  by_cases htop : G = ⊤
  · subst htop
    have huniv : (Set.univ : Set V).ncard ≤ totalMutualVisibilityNumber (⊤ : SimpleGraph V) :=
      (isTotalMutualVisibilitySet_top Set.univ).ncard_le_totalMutualVisibilityNumber
    rw [Set.ncard_univ] at huniv
    exact (mutualVisibilityNumber_le_card (⊤ : SimpleGraph V)).trans huniv
  · obtain ⟨X, hX, hcard⟩ := exists_isMutualVisibilitySet_ncard_eq_mutualVisibilityNumber G
    have hss : X ⊂ Set.univ := ssubset_iff_subset_ne.mpr
      ⟨Set.subset_univ X, fun heq ↦ htop (isMutualVisibilitySet_univ_iff.mp (heq ▸ hX))⟩
    have hlt : X.ncard < (Set.univ : Set V).ncard := Set.ncard_lt_ncard hss Set.finite_univ
    rw [hcard, Set.ncard_univ] at hlt
    have hcompl : ({u}ᶜ : Set V).ncard ≤ totalMutualVisibilityNumber G :=
      (IsUniversal.isTotalMutualVisibilitySet_sdiff_singleton
        hu).ncard_le_totalMutualVisibilityNumber
    rw [Set.ncard_compl, Set.ncard_singleton] at hcompl
    omega

/-- In any finite graph `G ≠ ⊤` admitting a universal vertex,
`totalMutualVisibilityNumber G = Nat.card V - 1`. -/
theorem IsUniversal.totalMutualVisibilityNumber_eq_card_sub_one_of_ne_top [Finite V] {u : V}
    (hu : G.IsUniversal u) (hne : G ≠ ⊤) :
    totalMutualVisibilityNumber G = Nat.card V - 1 := by
  refine le_antisymm ?_ ?_
  · obtain ⟨S, hS, hcard⟩ :=
      Connected.exists_isTotalMutualVisibilitySet_ncard_eq (Connected.of_isUniversal hu)
    have hss : S ⊂ Set.univ := ssubset_iff_subset_ne.mpr
      ⟨Set.subset_univ S, fun heq ↦ hne (isTotalMutualVisibilitySet_univ_iff.mp (heq ▸ hS))⟩
    have hlt : S.ncard < (Set.univ : Set V).ncard := Set.ncard_lt_ncard hss Set.finite_univ
    rw [hcard, Set.ncard_univ] at hlt
    omega
  · have hcompl : ({u}ᶜ : Set V).ncard ≤ totalMutualVisibilityNumber G :=
      (IsUniversal.isTotalMutualVisibilitySet_sdiff_singleton
        hu).ncard_le_totalMutualVisibilityNumber
    rwa [Set.ncard_compl, Set.ncard_singleton] at hcompl

end TotalMutualVisibilityNumber

/-! ### 3. Bypass Vertices and Characterization of $\mu_{\mathrm{t}}(G) = 0$ -/

section BypassVertices

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A vertex `u` is a *bypass vertex* of `G` if every pair of distinct neighbors `x ≠ y` of `u`
is either adjacent or shares another common neighbor `u' ≠ u` (equivalently, `u` is not the
middle vertex of any geodesically convex $P_3$ in `G`). -/
@[expose]
def IsBypassVertex (G : SimpleGraph V) (u : V) : Prop :=
  ∀ ⦃x y : V⦄, x ≠ y → G.Adj x u → G.Adj u y →
    G.Adj x y ∨ ∃ u' : V, u' ≠ u ∧ G.Adj x u' ∧ G.Adj u' y

/-- Definitional expansion of `PaperLib.SimpleGraph.IsBypassVertex`. -/
lemma isBypassVertex_def (G : SimpleGraph V) (u : V) :
    IsBypassVertex G u ↔
      ∀ ⦃x y : V⦄, x ≠ y → G.Adj x u → G.Adj u y →
        G.Adj x y ∨ ∃ u' : V, u' ≠ u ∧ G.Adj x u' ∧ G.Adj u' y :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsBypassVertex`. -/
@[grind =]
theorem isBypassVertex_iff {u : V} :
    IsBypassVertex G u ↔
      ∀ ⦃x y : V⦄, x ≠ y → G.Adj x u → G.Adj u y →
        G.Adj x y ∨ ∃ u' : V, u' ≠ u ∧ G.Adj x u' ∧ G.Adj u' y :=
  Iff.rfl

/-- Decidability of `PaperLib.SimpleGraph.IsBypassVertex` on finite graphs with decidable
adjacency. -/
instance instDecidablePredIsBypassVertex [Fintype V] [DecidableEq V] [DecidableRel G.Adj] :
    DecidablePred (IsBypassVertex G) := fun u ↦
  decidable_of_iff
    (∀ x y : V, x ≠ y → G.Adj x u → G.Adj u y →
      G.Adj x y ∨ ∃ u' : V, u' ≠ u ∧ G.Adj x u' ∧ G.Adj u' y)
    ⟨fun h _ _ hxy ↦ h _ _ hxy, fun h _ _ hxy ↦ h hxy⟩

/-- A vertex `u` is a bypass vertex iff it is not the central vertex of any geodesically convex
induced `P_3` `{x, u, y}`. -/
theorem isBypassVertex_iff_not_exists_convex_p3 {u : V} :
    IsBypassVertex G u ↔
      ¬ ∃ x y : V, x ≠ y ∧ G.Adj x u ∧ G.Adj u y ∧ ¬ G.Adj x y ∧ IsConvexSet G {x, u, y} := by
  refine ⟨fun h ⟨x, y, hxy, hxu, huy, hnadj, hconv⟩ ↦ ?_, fun h x y hxy hxu huy ↦ ?_⟩
  · rcases h hxy hxu huy with hadj | ⟨u', hu', hxu', hu'y⟩
    · exact hnadj hadj
    · have hed : G.edist x y = 2 := edist_eq_two_iff.mpr ⟨hxy, hnadj, ⟨u', hxu', hu'y.symm⟩⟩
      let p : G.Walk x y := Walk.cons hxu' (Walk.cons hu'y Walk.nil)
      have hu'_mem : u' ∈ ({x, u, y} : Set V) :=
        hconv (by simp) (by simp) p (by simp [p, hed]) u' (by simp [p])
      rcases hu'_mem with rfl | rfl | rfl
      · exact hxu'.ne rfl
      · exact hu' rfl
      · exact hu'y.ne rfl
  · by_cases hadj : G.Adj x y
    · exact Or.inl hadj
    · right
      by_contra hno
      push Not at hno
      refine h ⟨x, y, hxy, hxu, huy, hadj, ?_⟩
      intro a b ha hb p hlen z hz
      have hsub_pair : ∀ c ∈ ({x, u, y} : Set V), c = x ∨ c = u ∨ c = y := by
        intro c hc
        simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using hc
      rcases eq_or_ne a b with rfl | hab
      · cases p with
        | nil => simp only [Walk.support_nil, List.mem_singleton] at hz; exact hz ▸ ha
        | cons _ _ => simp at hlen
      · by_cases hadj_ab : G.Adj a b
        · have hlen1 : p.length = 1 := by
            rw [edist_eq_one_iff_adj.mpr hadj_ab] at hlen; exact Nat.cast_injective hlen
          cases p with
          | nil => simp at hlen1
          | @cons _ w _ _ q =>
            cases q with
            | nil =>
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false] at hz
              rcases hz with rfl | rfl <;> assumption
            | cons _ _ => simp at hlen1
        · have hpair_xy : (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
            rcases hsub_pair a ha with rfl | rfl | rfl <;>
              rcases hsub_pair b hb with rfl | rfl | rfl <;>
              simp_all [hxu.symm, huy.symm]
          have hed_xy : G.edist x y = 2 := edist_eq_two_iff.mpr ⟨hxy, hadj, ⟨u, hxu, huy.symm⟩⟩
          have hed_ab : G.edist a b = 2 := by
            rcases hpair_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hed_xy
            · rw [edist_comm]; exact hed_xy
          have hlen2 : p.length = 2 := Nat.cast_injective (hlen.trans hed_ab)
          cases p with
          | nil => simp at hlen2
          | @cons _ m _ h₁ q =>
            cases q with
            | nil => simp at hlen2
            | @cons _ b' _ h₂ r =>
              cases r with
              | nil =>
                have hm_u : m = u := by
                  by_contra hmu
                  rcases hpair_xy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                  · exact hno m hmu h₁ h₂
                  · exact hno m hmu h₂.symm h₁.symm
                simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                  or_false] at hz
                rcases hz with rfl | rfl | rfl
                · exact ha
                · simp [hm_u]
                · exact hb
              | cons _ _ => simp at hlen2

/-- A vertex `u` is a bypass vertex iff no graph embedding `f : pathGraph 3 ↪g G` maps `1 ↦ u`
onto a geodesically convex set `Set.range f`. -/
theorem isBypassVertex_iff_not_exists_pathGraph_three_convex {u : V} :
    IsBypassVertex G u ↔ ¬ ∃ f : pathGraph 3 ↪g G, f 1 = u ∧ IsConvexSet G (Set.range f) := by
  rw [isBypassVertex_iff_not_exists_convex_p3]
  refine not_congr ⟨fun ⟨x, y, hxy, hxu, huy, hnadj, hconv⟩ ↦ ?_, fun ⟨f, hf1, hconv⟩ ↦ ?_⟩
  · let fn : Fin 3 → V := ![x, u, y]
    have hinj : Function.Injective fn := by
      intro i j hij
      fin_cases i <;> fin_cases j
      all_goals
        first
        | rfl
        | exact absurd hij hxu.ne
        | exact absurd hij hxy
        | exact absurd hij.symm hxu.ne
        | exact absurd hij huy.ne
        | exact absurd hij.symm hxy
        | exact absurd hij.symm huy.ne
    have hyx : ¬ G.Adj y x := fun h ↦ hnadj h.symm
    let f : pathGraph 3 ↪g G :=
      { toFun := fn
        inj' := hinj
        map_rel_iff' := fun {i j} ↦ by
          fin_cases i <;> fin_cases j <;>
            simp [fn, pathGraph_adj, hxu, hxu.symm, huy, huy.symm, hnadj, hyx] }
    have hrange : Set.range f = {x, u, y} := by
      ext z
      simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [f, fn]
      · rintro (rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
    exact ⟨f, rfl, hrange ▸ hconv⟩
  · refine ⟨f 0, f 2, f.injective.ne (by decide), ?_, ?_, ?_, ?_⟩
    · simpa [hf1] using f.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 0 1)
    · simpa [hf1] using f.map_adj_iff.mpr (by decide : (pathGraph 3).Adj 1 2)
    · exact mt f.map_adj_iff.mp (by decide : ¬ (pathGraph 3).Adj 0 2)
    · have hrange : Set.range f = {f 0, u, f 2} := by
        ext z
        simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨i, rfl⟩; fin_cases i <;> simp [hf1]
        · rintro (rfl | rfl | rfl)
          · exact ⟨0, rfl⟩
          · exact ⟨1, hf1⟩
          · exact ⟨2, rfl⟩
      exact hrange ▸ hconv

private lemma isBypassVertex_of_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (e : GA ≃g GB) {u : A} (hu : IsBypassVertex GA u) : IsBypassVertex GB (e u) := by
  intro x y hxy hxu huy
  obtain ⟨x', rfl⟩ := e.surjective x
  obtain ⟨y', rfl⟩ := e.surjective y
  rcases hu (e.injective.ne_iff.mp hxy) (e.map_adj_iff.mp hxu) (e.map_adj_iff.mp huy) with
    hadj | ⟨u', hu', hxu', hu'y⟩
  · exact Or.inl (e.map_adj_iff.mpr hadj)
  · exact Or.inr ⟨e u', e.injective.ne hu', e.map_adj_iff.mpr hxu', e.map_adj_iff.mpr hu'y⟩

/-- Graph isomorphisms preserve and reflect bypass vertices. -/
theorem Iso.isBypassVertex_iff (e : G ≃g H) (u : V) :
    IsBypassVertex H (e u) ↔ IsBypassVertex G u :=
  ⟨fun h ↦ by simpa using isBypassVertex_of_iso e.symm h, isBypassVertex_of_iso e⟩

/-- The set of bypass vertices `bypassVerts G` ($\mathrm{BP}(G)$) of `G`. -/
@[expose]
def bypassVerts (G : SimpleGraph V) : Set V :=
  {u : V | IsBypassVertex G u}

/-- Definitional expansion of `PaperLib.SimpleGraph.bypassVerts`. -/
lemma bypassVerts_def (G : SimpleGraph V) : bypassVerts G = {u : V | IsBypassVertex G u} :=
  rfl

/-- Membership characterization for `PaperLib.SimpleGraph.bypassVerts`. -/
@[simp, grind =]
theorem mem_bypassVerts_iff {u : V} : u ∈ bypassVerts G ↔ IsBypassVertex G u :=
  Iff.rfl

/-- The *bypass number* `bypassNumber G` ($\mathrm{bp}(G)$): the cardinality
`(bypassVerts G).ncard` of the set of bypass vertices of `G`. -/
@[expose]
noncomputable def bypassNumber (G : SimpleGraph V) : ℕ :=
  (bypassVerts G).ncard

/-- Definitional expansion of `PaperLib.SimpleGraph.bypassNumber`. -/
lemma bypassNumber_def (G : SimpleGraph V) : bypassNumber G = (bypassVerts G).ncard :=
  rfl

/-- Graph isomorphisms map `bypassVerts G` onto `bypassVerts H`. -/
theorem Iso.bypassVerts_image (e : G ≃g H) : e '' bypassVerts G = bypassVerts H := by
  ext w
  simp only [Set.mem_image, mem_bypassVerts_iff]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact (Iso.isBypassVertex_iff e u).mpr hu
  · intro hw
    exact ⟨e.symm w, (Iso.isBypassVertex_iff e (e.symm w)).mp (by simpa using hw),
      e.apply_symm_apply w⟩

/-- Graph isomorphisms preserve `bypassNumber`. -/
theorem Iso.bypassNumber_eq (e : G ≃g H) : bypassNumber G = bypassNumber H := by
  rw [bypassNumber_def, bypassNumber_def, ← Iso.bypassVerts_image e,
    Set.ncard_image_of_injective _ e.injective]

/-- On a finite vertex type, `bypassNumber G ≤ Nat.card V`. -/
theorem bypassNumber_le_card [Finite V] (G : SimpleGraph V) : bypassNumber G ≤ Nat.card V := by
  rw [bypassNumber_def, ← Set.ncard_univ]
  exact Set.ncard_le_ncard (Set.subset_univ _)

/-- No non-bypass vertex can belong to a total mutual-visibility set. -/
theorem IsTotalMutualVisibilitySet.not_mem_of_not_isBypassVertex {X : Set V}
    (hX : IsTotalMutualVisibilitySet G X) {u : V} (hu : ¬ IsBypassVertex G u) : u ∉ X := by
  intro huX
  rw [isBypassVertex_iff] at hu
  push Not at hu
  obtain ⟨x, y, hxy, hxu, huy, hnadj, hno⟩ := hu
  obtain ⟨p, hlen, hint⟩ := hX (u := x) (v := y)
  have hed : G.edist x y = 2 := edist_eq_two_iff.mpr ⟨hxy, hnadj, ⟨u, hxu, huy.symm⟩⟩
  have hlen2 : p.length = 2 := Nat.cast_injective (hlen.trans hed)
  obtain ⟨hlist, hmem⟩ := Walk.internalVertices_length_two hlen2
  rw [mem_commonNeighbors] at hmem
  have hm_u : p.getVert 1 = u := by
    by_contra hmu
    exact hno (p.getVert 1) hmu hmem.1 hmem.2.symm
  exact hint u (hm_u ▸ (hlist ▸ List.mem_singleton_self _)) huX

/-- Every total mutual-visibility set is contained in `bypassVerts G`. -/
theorem IsTotalMutualVisibilitySet.subset_bypassVerts {X : Set V}
    (hX : IsTotalMutualVisibilitySet G X) : X ⊆ bypassVerts G :=
  fun _ huX ↦ by_contra fun hnot ↦ hX.not_mem_of_not_isBypassVertex hnot huX

/-- On any finite graph, `totalMutualVisibilityNumber G ≤ bypassNumber G`. -/
theorem totalMutualVisibilityNumber_le_bypassNumber [Finite V] (G : SimpleGraph V) :
    totalMutualVisibilityNumber G ≤ bypassNumber G := by
  rw [totalMutualVisibilityNumber_def, bypassNumber_def]
  refine nat_sSup_le ?_
  rintro n ⟨S, rfl, hS⟩
  rw [← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hS.subset_bypassVerts (bypassVerts G).toFinite

private lemma mem_support_of_mem_internalVertices :
    ∀ {u v x : V} {p : G.Walk u v}, x ∈ p.internalVertices → x ∈ p.support
  | _, _, _, .nil, hx => by simp at hx
  | _, _, _, .cons _ .nil, hx => by simp at hx
  | _, _, _, .cons _ (.cons _ _), hx => by
    rw [Walk.internalVertices_def] at hx
    exact List.mem_of_mem_tail (List.mem_of_mem_dropLast hx)

private lemma mem_support_and_ne_of_mem_internalVertices_isPath {u v x : V} {p : G.Walk u v}
    (hp : p.IsPath) (hx : x ∈ p.internalVertices) : x ∈ p.support ∧ x ≠ u ∧ x ≠ v := by
  have hxp : x ∈ p.support := mem_support_of_mem_internalVertices hx
  have hxu : x ≠ u := by
    intro h; subst h
    rw [Walk.internalVertices_def] at hx
    exact hp.start_notMem_tail_support (List.mem_of_mem_dropLast hx)
  have hxv : x ≠ v := by
    intro h; subst h
    have hxrev : x ∈ p.reverse.internalVertices := by
      rw [Walk.internalVertices_reverse, List.mem_reverse]; exact hx
    rw [Walk.internalVertices_def] at hxrev
    exact hp.reverse.start_notMem_tail_support (List.mem_of_mem_dropLast hxrev)
  exact ⟨hxp, hxu, hxv⟩

private lemma isMutualVisible_singleton_of_isBypassVertex {u : V} (hu : IsBypassVertex G u)
    {x y : V} (hr : G.Reachable x y) : G.IsMutualVisible {u} x y := by
  classical
  obtain ⟨p, hlen⟩ := hr.exists_walk_length_eq_edist
  by_cases huint : u ∈ p.internalVertices
  · have hp : p.IsPath := p.isPath_of_length_eq_edist hlen
    obtain ⟨hup, hux, huy⟩ := mem_support_and_ne_of_mem_internalVertices_isPath hp huint
    let q := p.takeUntil u hup
    let r := p.dropUntil u hup
    have hqnil : ¬ q.Nil := (Walk.nil_takeUntil p hup).not.mpr hux.symm
    have hrnil : ¬ r.Nil := Walk.not_nil_of_ne huy
    have hqr_len : q.length + r.length = p.length := by
      rw [← Walk.length_append, Walk.take_spec]
    have hp_supp : p.support = q.dropLast.support ++ (u :: r.tail.support) := by
      have h1 : p.support = (q.append r).support :=
        congrArg Walk.support (Walk.take_spec p hup).symm
      rw [h1, Walk.support_append, ← q.support_dropLast_concat hqnil,
        ← r.support_tail_of_not_nil hrnil, List.append_assoc, List.singleton_append]
    have hnd : (q.dropLast.support ++ (u :: r.tail.support)).Nodup := hp_supp ▸ hp.support_nodup
    have hdisj := List.disjoint_of_nodup_append hnd
    have hu_q : u ∉ q.dropLast.support := fun h ↦ hdisj h List.mem_cons_self
    have hu_r : u ∉ r.tail.support := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
    have hne_end : q.penultimate ≠ r.snd := fun heq ↦ hdisj q.dropLast.end_mem_support
      (List.mem_cons_of_mem _ (by rw [heq]; exact r.tail.start_mem_support))
    have hadj₁ : G.Adj q.penultimate u := q.adj_penultimate hqnil
    have hadj₂ : G.Adj u r.snd := r.adj_snd hrnil
    rcases hu hne_end hadj₁ hadj₂ with hadj | ⟨u', hu'ne, hqu', hu'r⟩
    · exfalso
      let p' : G.Walk x y := q.dropLast.append (Walk.cons hadj r.tail)
      have hlt : p'.length < p.length := by
        have hql := Walk.length_dropLast_add_one hqnil
        have hrl := Walk.length_tail_add_one hrnil
        simp only [p', Walk.length_append, Walk.length_cons]
        omega
      have hle := edist_le p'
      rw [← hlen] at hle
      exact not_lt_of_ge (Nat.cast_le.mp hle) hlt
    · let p' : G.Walk x y :=
        q.dropLast.append (Walk.cons hqu' (Walk.cons hu'r r.tail))
      have hlen' : p'.length = p.length := by
        have hql := Walk.length_dropLast_add_one hqnil
        have hrl := Walk.length_tail_add_one hrnil
        simp only [p', Walk.length_append, Walk.length_cons]
        omega
      refine ⟨p', by rw [hlen', hlen], fun z hz hzu ↦ ?_⟩
      rw [Set.mem_singleton_iff] at hzu
      rw [hzu] at hz
      have hu_supp : u ∈ p'.support := mem_support_of_mem_internalVertices hz
      simp only [p', Walk.support_append, Walk.support_cons, List.tail_cons,
        List.mem_append, List.mem_cons] at hu_supp
      rcases hu_supp with h | rfl | h
      · exact hu_q h
      · exact hu'ne rfl
      · exact hu_r h
  · exact ⟨p, hlen, fun z hz hzu ↦ huint (Set.mem_singleton_iff.mp hzu ▸ hz)⟩

/-- In any connected graph, `{u}` is a total mutual-visibility set if and only if `u` is a
bypass vertex. -/
theorem Connected.isTotalMutualVisibilitySet_singleton_iff_isBypassVertex
    (hConn : G.Connected) {u : V} :
    IsTotalMutualVisibilitySet G {u} ↔ IsBypassVertex G u := by
  refine ⟨fun h ↦ by_contra fun hnot ↦ h.not_mem_of_not_isBypassVertex hnot rfl,
    fun hu x y ↦ isMutualVisible_singleton_of_isBypassVertex hu (hConn x y)⟩

/-- In any finite connected graph, `totalMutualVisibilityNumber G = 0` if and only if
`bypassNumber G = 0`. -/
theorem Connected.totalMutualVisibilityNumber_eq_zero_iff_bypassNumber_eq_zero [Finite V]
    (hConn : G.Connected) : totalMutualVisibilityNumber G = 0 ↔ bypassNumber G = 0 := by
  rw [Connected.totalMutualVisibilityNumber_eq_zero_iff hConn, bypassNumber_def,
    Set.ncard_eq_zero (bypassVerts G).toFinite, Set.eq_empty_iff_forall_notMem]
  exact forall_congr' fun _ ↦
    not_congr (Connected.isTotalMutualVisibilitySet_singleton_iff_isBypassVertex hConn)

/-- Every finite connected graph with `totalMutualVisibilityNumber G = 0` has minimum degree
at least `2`. -/
theorem Connected.two_le_minDegree_of_totalMutualVisibilityNumber_eq_zero [Fintype V]
    [DecidableRel G.Adj] (hConn : G.Connected) (hzero : totalMutualVisibilityNumber G = 0) :
    2 ≤ G.minDegree := by
  have _ : Nonempty V := hConn.nonempty
  have hbp : bypassNumber G = 0 :=
    (Connected.totalMutualVisibilityNumber_eq_zero_iff_bypassNumber_eq_zero hConn).mp hzero
  have hno_bp : ∀ v : V, ¬ IsBypassVertex G v := by
    rw [bypassNumber_def, Set.ncard_eq_zero (bypassVerts G).toFinite,
      Set.eq_empty_iff_forall_notMem] at hbp
    exact hbp
  refine le_minDegree_of_forall_le_degree _ _ fun v ↦ ?_
  by_contra! hlt
  refine hno_bp v fun x y hxy hxv hvy ↦ ?_
  have hle : (G.neighborFinset v).card ≤ 1 := by simpa [card_neighborFinset_eq_degree] using hlt
  have hx : x ∈ G.neighborFinset v := (mem_neighborFinset G v x).mpr hxv.symm
  have hy : y ∈ G.neighborFinset v := (mem_neighborFinset G v y).mpr hvy
  exact absurd (Finset.card_le_one.mp hle x hx y hy) hxy

/-- In any finite connected graph of extended girth at least `5`,
`totalMutualVisibilityNumber G = 0` if and only if `2 ≤ G.minDegree`. -/
theorem Connected.totalMutualVisibilityNumber_eq_zero_iff_two_le_minDegree_of_five_le_egirth
    [Fintype V] [DecidableRel G.Adj] (hConn : G.Connected) (hg : 5 ≤ G.egirth) :
    totalMutualVisibilityNumber G = 0 ↔ 2 ≤ G.minDegree := by
  refine ⟨Connected.two_le_minDegree_of_totalMutualVisibilityNumber_eq_zero hConn, fun hdeg ↦ ?_⟩
  rw [Connected.totalMutualVisibilityNumber_eq_zero_iff_bypassNumber_eq_zero hConn,
    bypassNumber_def, Set.ncard_eq_zero (bypassVerts G).toFinite,
    Set.eq_empty_iff_forall_notMem]
  intro u hu
  have hcard : 1 < (G.neighborFinset u).card := by
    rw [card_neighborFinset_eq_degree]
    exact lt_of_lt_of_le (by decide) (hdeg.trans (G.minDegree_le_degree u))
  obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hcard
  rw [mem_neighborFinset] at hx hy
  rcases hu hxy hx.symm hy with hadj | ⟨u', hu'ne, hxu', hu'y⟩
  · let c : G.Walk u u := Walk.cons hx (Walk.cons hadj (Walk.cons hy.symm Walk.nil))
    have htail_path : c.tail.IsPath := by
      simp [c, Walk.isPath_def, hxy, hx.ne', hy.ne']
    have hc_cyc : c.IsCycle :=
      Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨htail_path, by simp [c]⟩
    have hle : (5 : ℕ∞) ≤ 3 := by simpa [c] using hg.trans hc_cyc.egirth_le_length
    exact absurd hle (by decide)
  · let c : G.Walk u u :=
      Walk.cons hx (Walk.cons hxu' (Walk.cons hu'y (Walk.cons hy.symm Walk.nil)))
    have htail_path : c.tail.IsPath := by
      simp [c, Walk.isPath_def, hxu'.ne, hu'y.ne, hxy, hx.ne', hu'ne, hy.ne']
    have hc_cyc : c.IsCycle :=
      Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨htail_path, by simp [c]⟩
    have hle : (5 : ℕ∞) ≤ 4 := by simpa [c] using hg.trans hc_cyc.egirth_le_length
    exact absurd hle (by decide)

/-- In any finite connected graph of girth at least `5`, `totalMutualVisibilityNumber G = 0` if
and only if `2 ≤ G.minDegree`. -/
theorem Connected.totalMutualVisibilityNumber_eq_zero_iff_two_le_minDegree_of_five_le_girth
    [Fintype V] [DecidableRel G.Adj] (hConn : G.Connected) (hg : 5 ≤ G.girth) :
    totalMutualVisibilityNumber G = 0 ↔ 2 ≤ G.minDegree :=
  Connected.totalMutualVisibilityNumber_eq_zero_iff_two_le_minDegree_of_five_le_egirth hConn <|
    (by exact_mod_cast hg : (5 : ℕ∞) ≤ (G.girth : ℕ∞)).trans natCast_girth_le_egirth

end BypassVertices

/-! ### 4. Standard Evaluations, Bypass Over-Visibility, and Concrete Witnesses -/

section EvaluationsAndOverVisible

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- On any finite vertex type, `totalMutualVisibilityNumber (⊤ : SimpleGraph V) = Nat.card V`. -/
theorem totalMutualVisibilityNumber_top [Finite V] :
    totalMutualVisibilityNumber (⊤ : SimpleGraph V) = Nat.card V := by
  refine le_antisymm (totalMutualVisibilityNumber_le_card ⊤) ?_
  have hle : (Set.univ : Set V).ncard ≤ totalMutualVisibilityNumber (⊤ : SimpleGraph V) :=
    (isTotalMutualVisibilitySet_top Set.univ).ncard_le_totalMutualVisibilityNumber
  rwa [Set.ncard_univ] at hle

/-- On any finite nonempty vertex type,
`indepTotalMutualVisibilityNumber (⊤ : SimpleGraph V) = 1`. -/
theorem indepTotalMutualVisibilityNumber_top [Finite V] [Nonempty V] :
    indepTotalMutualVisibilityNumber (⊤ : SimpleGraph V) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [indepTotalMutualVisibilityNumber_def]
    refine nat_sSup_le ?_
    rintro n ⟨S, rfl, hInd, _⟩
    refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
    by_contra hab
    exact hInd ha hb hab ((top_adj a b).mpr hab)
  · obtain ⟨v⟩ := ‹Nonempty V›
    simpa using ncard_le_indepTotalMutualVisibilityNumber
      (G := (⊤ : SimpleGraph V)) (Set.pairwise_singleton v _) (isTotalMutualVisibilitySet_top {v})

/-- Every vertex of a complete graph `⊤` is a bypass vertex. -/
theorem bypassVerts_top : bypassVerts (⊤ : SimpleGraph V) = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun _ _ _ hxy _ _ ↦ Or.inl hxy

/-- For any vertex type, `bypassNumber (⊤ : SimpleGraph V) = Nat.card V`. -/
theorem bypassNumber_top : bypassNumber (⊤ : SimpleGraph V) = Nat.card V := by
  rw [bypassNumber_def, bypassVerts_top, Set.ncard_univ]

/-- When both parts `V` and `W` are nontrivial, every vertex of `completeBipartiteGraph V W` is a
bypass vertex. -/
theorem bypassVerts_completeBipartiteGraph [Nontrivial V] [Nontrivial W] :
    bypassVerts (completeBipartiteGraph V W) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun u x y hxy hxu huy ↦ Or.inr ?_
  rcases u with v | w
  · obtain ⟨v', hv'⟩ := exists_ne v
    rcases x with _ | wx <;> [simp at hxu; skip]
    rcases y with _ | wy <;> [simp at huy; skip]
    exact ⟨.inl v', Sum.inl_injective.ne hv', by simp, by simp⟩
  · obtain ⟨w', hw'⟩ := exists_ne w
    rcases x with vx | _ <;> [skip; simp at hxu]
    rcases y with vy | _ <;> [skip; simp at huy]
    exact ⟨.inr w', Sum.inr_injective.ne hw', by simp, by simp⟩

/-- When `V` and `W` are finite and nontrivial,
`bypassNumber (completeBipartiteGraph V W) = Nat.card V + Nat.card W`. -/
theorem bypassNumber_completeBipartiteGraph [Nontrivial V] [Nontrivial W] [Finite V] [Finite W] :
    bypassNumber (completeBipartiteGraph V W) = Nat.card V + Nat.card W := by
  rw [bypassNumber_def, bypassVerts_completeBipartiteGraph, Set.ncard_univ, Nat.card_sum]

/-- For finite nontrivial parts `V` and `W`,
`totalMutualVisibilityNumber (completeBipartiteGraph V W) = Nat.card V + Nat.card W - 2`. -/
theorem totalMutualVisibilityNumber_completeBipartiteGraph [Finite V] [Finite W]
    [Nontrivial V] [Nontrivial W] :
    totalMutualVisibilityNumber (completeBipartiteGraph V W) = Nat.card V + Nat.card W - 2 := by
  let G := completeBipartiteGraph V W
  refine le_antisymm ?_ ?_
  · rw [totalMutualVisibilityNumber_def]
    refine nat_sSup_le ?_
    rintro n ⟨S, rfl, hS⟩
    have hex_v : ∃ v : V, Sum.inl v ∉ (S : Set (V ⊕ W)) := by
      by_contra! hall
      obtain ⟨w₁, w₂, hw⟩ := exists_pair_ne W
      obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty
      have hed : G.edist (.inr w₁) (.inr w₂) = 2 :=
        edist_eq_two_iff.mpr ⟨Sum.inr_injective.ne hw, by simp [G],
          ⟨.inl v₀, by simp [G, mem_commonNeighbors]⟩⟩
      obtain ⟨p, hlen, hint⟩ := hS (u := .inr w₁) (v := .inr w₂)
      obtain ⟨hlist, hmem⟩ := Walk.internalVertices_length_two (Nat.cast_injective (hlen.trans hed))
      rw [mem_commonNeighbors] at hmem
      rcases h : p.getVert 1 with v | w
      · exact hint (.inl v) (h ▸ (hlist ▸ List.mem_singleton_self _)) (hall v)
      · have hbad := hmem.1
        simp [h] at hbad
    have hex_w : ∃ w : W, Sum.inr w ∉ (S : Set (V ⊕ W)) := by
      by_contra! hall
      obtain ⟨v₁, v₂, hv⟩ := exists_pair_ne V
      obtain ⟨w₀⟩ := ‹Nontrivial W›.to_nonempty
      have hed : G.edist (.inl v₁) (.inl v₂) = 2 :=
        edist_eq_two_iff.mpr ⟨Sum.inl_injective.ne hv, by simp [G],
          ⟨.inr w₀, by simp [G, mem_commonNeighbors]⟩⟩
      obtain ⟨p, hlen, hint⟩ := hS (u := .inl v₁) (v := .inl v₂)
      obtain ⟨hlist, hmem⟩ := Walk.internalVertices_length_two (Nat.cast_injective (hlen.trans hed))
      rw [mem_commonNeighbors] at hmem
      rcases h : p.getVert 1 with v | w
      · have hbad := hmem.1
        simp [h] at hbad
      · exact hint (.inr w) (h ▸ (hlist ▸ List.mem_singleton_self _)) (hall w)
    obtain ⟨v₀, hv₀⟩ := hex_v
    obtain ⟨w₀, hw₀⟩ := hex_w
    have hsub : (S : Set (V ⊕ W)) ⊆ ({.inl v₀, .inr w₀} : Set (V ⊕ W))ᶜ := by
      intro x hx
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨fun h ↦ hv₀ (h ▸ hx), fun h ↦ hw₀ (h ▸ hx)⟩
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_coe_finset, Set.ncard_compl, Set.ncard_pair (by simp), Nat.card_sum] at hle
    exact hle
  · obtain ⟨v₀⟩ := ‹Nontrivial V›.to_nonempty
    obtain ⟨w₀⟩ := ‹Nontrivial W›.to_nonempty
    let S : Set (V ⊕ W) := ({.inl v₀, .inr w₀} : Set (V ⊕ W))ᶜ
    have htot : IsTotalMutualVisibilitySet G S := by
      intro x y
      by_cases hxy : x = y
      · exact hxy ▸ G.isMutualVisible_self S x
      · by_cases hadj : G.Adj x y
        · exact hadj.isMutualVisible S
        · rcases x with v₁ | w₁ <;> rcases y with v₂ | w₂
          · have hed : G.edist (.inl v₁) (.inl v₂) = 2 :=
              edist_eq_two_iff.mpr ⟨hxy, hadj, ⟨.inr w₀, by simp [G, mem_commonNeighbors]⟩⟩
            refine ⟨Walk.cons (v := .inr w₀) (by simp [G]) (Walk.cons (by simp [G]) Walk.nil),
              by simp [hed], ?_⟩
            simp [S]
          · exact absurd (by simp [G]) hadj
          · exact absurd (by simp [G]) hadj
          · have hed : G.edist (.inr w₁) (.inr w₂) = 2 :=
              edist_eq_two_iff.mpr ⟨hxy, hadj, ⟨.inl v₀, by simp [G, mem_commonNeighbors]⟩⟩
            refine ⟨Walk.cons (v := .inl v₀) (by simp [G]) (Walk.cons (by simp [G]) Walk.nil),
              by simp [hed], ?_⟩
            simp [S]
    have hle := htot.ncard_le_totalMutualVisibilityNumber
    rwa [Set.ncard_compl, Set.ncard_pair (by simp), Nat.card_sum] at hle

/-- For `2 ≤ n` and `2 ≤ m`,
`totalMutualVisibilityNumber (completeBipartiteGraph (Fin n) (Fin m)) = n + m - 2`. -/
theorem totalMutualVisibilityNumber_completeBipartiteGraph_fin {n m : ℕ} (hn : 2 ≤ n)
    (hm : 2 ≤ m) :
    totalMutualVisibilityNumber (completeBipartiteGraph (Fin n) (Fin m)) = n + m - 2 := by
  have _ : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  simpa using totalMutualVisibilityNumber_completeBipartiteGraph (V := Fin n) (W := Fin m)

private def cycleGraphShiftIso (n : ℕ) (u : Fin (n + 1)) :
    cycleGraph (n + 1) ≃g cycleGraph (n + 1) where
  toEquiv := Equiv.addRight u
  map_rel_iff' {a b} := by
    cases n with
    | zero => simp [cycleGraph_one_eq_bot]
    | succ m => simp [cycleGraph_adj]

/-- For `5 ≤ n`, the cycle graph `cycleGraph n` has no bypass vertices. -/
theorem bypassVerts_cycleGraph_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    bypassVerts (cycleGraph n) = ∅ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 5 := ⟨n - 5, by omega⟩
  rw [Set.eq_empty_iff_forall_notMem]
  intro u hu
  rw [mem_bypassVerts_iff, ← zero_add u] at hu
  have h0 : IsBypassVertex (cycleGraph (m + 5)) 0 :=
    (Iso.isBypassVertex_iff (cycleGraphShiftIso (m + 4) u) 0).mp hu
  have h1 : (1 : Fin (m + 5)).val = 1 := by
    change 1 % (m + 5) = 1
    exact Nat.mod_eq_of_lt (by omega)
  let x : Fin (m + 5) := ⟨m + 4, Nat.lt_succ_self _⟩
  let y : Fin (m + 5) := 1
  have hx1 : x + 1 = 0 := Fin.ext (by simp [x, Fin.val_add])
  have hne : x ≠ y := fun h ↦ by
    have hv := congrArg Fin.val h
    rw [h1] at hv
    dsimp [x] at hv
    omega
  have hadj1 : (cycleGraph (m + 5)).Adj x 0 :=
    cycleGraph_adj.mpr (Or.inr (sub_eq_iff_eq_add'.mpr hx1.symm))
  have hadj2 : (cycleGraph (m + 5)).Adj 0 y :=
    cycleGraph_adj.mpr (Or.inr (sub_eq_iff_eq_add'.mpr (by simp [y])))
  rcases h0 hne hadj1 hadj2 with hadj | ⟨u', hu'ne, hxu', hu'y⟩
  · rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add'] at hadj
    rcases hadj with h | h
    · have hv := congrArg Fin.val h
      simp only [x, y, Fin.val_add, h1, Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 5)] at hv
      omega
    · have hv := congrArg Fin.val (h.trans hx1)
      simp only [y, h1, Fin.val_zero] at hv
      omega
  · rw [cycleGraph_adj, sub_eq_iff_eq_add', sub_eq_iff_eq_add'] at hxu' hu'y
    rcases hxu' with h1' | h1'
    · rcases hu'y with h2' | h2'
      · have hv := congrArg Fin.val (h1'.trans (congrArg (· + 1) h2'))
        simp only [x, y, Fin.val_add, h1] at hv
        rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < m + 5),
          Nat.mod_eq_of_lt (by omega : 1 + 1 + 1 < m + 5)] at hv
        omega
      · exact hne (h1'.trans h2'.symm)
    · exact hu'ne (h1'.trans hx1)

/-- For `5 ≤ n`, the cycle graph `cycleGraph n` has bypass number `0`. -/
theorem bypassNumber_cycleGraph_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    bypassNumber (cycleGraph n) = 0 := by
  rw [bypassNumber_def, bypassVerts_cycleGraph_of_five_le hn, Set.ncard_empty]

/-- For `5 ≤ n`, the cycle graph `cycleGraph n` has total mutual-visibility number `0`. -/
theorem totalMutualVisibilityNumber_cycleGraph_of_five_le {n : ℕ} (hn : 5 ≤ n) :
    totalMutualVisibilityNumber (cycleGraph n) = 0 :=
  Nat.le_zero.mp <| (totalMutualVisibilityNumber_le_bypassNumber (cycleGraph n)).trans
    (bypassNumber_cycleGraph_of_five_le hn).le

private def cycleGraphFourIsoCompleteBipartite :
    cycleGraph 4 ≃g completeBipartiteGraph (Fin 2) (Fin 2) where
  toFun
    | 0 => .inl 0
    | 1 => .inr 0
    | 2 => .inl 1
    | 3 => .inr 1
  invFun
    | .inl 0 => 0
    | .inr 0 => 1
    | .inl 1 => 2
    | .inr 1 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv y := by rcases y with i | i <;> fin_cases i <;> rfl
  map_rel_iff' {x y} := by
    fin_cases x <;> fin_cases y <;> rw [completeBipartiteGraph_adj, cycleGraph_adj] <;> decide

/-- Every vertex of `cycleGraph 4` is a bypass vertex. -/
theorem bypassVerts_cycleGraph_four : bypassVerts (cycleGraph 4) = Set.univ := by
  have himg := Iso.bypassVerts_image cycleGraphFourIsoCompleteBipartite.symm
  rw [bypassVerts_completeBipartiteGraph, Set.image_univ,
    cycleGraphFourIsoCompleteBipartite.symm.surjective.range_eq] at himg
  exact himg.symm

/-- The $4$-cycle `cycleGraph 4` has bypass number `4`. -/
theorem bypassNumber_cycleGraph_four : bypassNumber (cycleGraph 4) = 4 := by
  rw [bypassNumber_def, bypassVerts_cycleGraph_four, Set.ncard_univ, Nat.card_fin]

/-- The $4$-cycle `cycleGraph 4` has total mutual-visibility number `2`. -/
theorem totalMutualVisibilityNumber_cycleGraph_four :
    totalMutualVisibilityNumber (cycleGraph 4) = 2 := by
  rw [Iso.totalMutualVisibilityNumber_eq cycleGraphFourIsoCompleteBipartite,
    totalMutualVisibilityNumber_completeBipartiteGraph_fin (by decide) (by decide)]

/-- The two opposite vertices `{0, 2}` of `cycleGraph 4` are bypass vertices yet do not form a
total mutual-visibility set. -/
theorem not_isTotalMutualVisibilitySet_cycleGraph_four_zero_two :
    ¬ IsTotalMutualVisibilitySet (cycleGraph 4) ({0, 2} : Set (Fin 4)) := by
  intro h
  obtain ⟨p, hlen, hint⟩ := h (u := 1) (v := 3)
  have hed : (cycleGraph 4).edist 1 3 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨0, by decide, by decide⟩⟩
  obtain ⟨hlist, hmem⟩ := Walk.internalVertices_length_two (Nat.cast_injective (hlen.trans hed))
  rw [mem_commonNeighbors] at hmem
  have h02 : p.getVert 1 = 0 ∨ p.getVert 1 = 2 := by
    rcases hmem with ⟨h1, h2⟩
    revert h1 h2
    generalize p.getVert 1 = m
    intro h1 h2
    fin_cases m <;> simp_all
  exact hint (p.getVert 1) (hlist ▸ List.mem_singleton_self _) (by simpa using h02)

private lemma not_isTotalMutualVisibilitySet_cycleGraph_four_one_three :
    ¬ IsTotalMutualVisibilitySet (cycleGraph 4) ({1, 3} : Set (Fin 4)) := by
  intro h
  obtain ⟨p, hlen, hint⟩ := h (u := 0) (v := 2)
  have hed : (cycleGraph 4).edist 0 2 = 2 :=
    edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨1, by decide, by decide⟩⟩
  obtain ⟨hlist, hmem⟩ := Walk.internalVertices_length_two (Nat.cast_injective (hlen.trans hed))
  rw [mem_commonNeighbors] at hmem
  have h13 : p.getVert 1 = 1 ∨ p.getVert 1 = 3 := by
    rcases hmem with ⟨h1, h2⟩
    revert h1 h2
    generalize p.getVert 1 = m
    intro h1 h2
    fin_cases m <;> simp_all
  exact hint (p.getVert 1) (hlist ▸ List.mem_singleton_self _) (by simpa using h13)

/-- The $4$-cycle `cycleGraph 4` has independent total mutual-visibility number `1`. -/
theorem indepTotalMutualVisibilityNumber_cycleGraph_four :
    indepTotalMutualVisibilityNumber (cycleGraph 4) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [indepTotalMutualVisibilityNumber_def]
    refine nat_sSup_le ?_
    rintro n ⟨S, rfl, hInd, hTot⟩
    by_contra! hgt
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hgt
    have hnadj : ¬ (cycleGraph 4).Adj a b := hInd ha hb hab
    have hpair : (a = 0 ∧ b = 2) ∨ (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 3) ∨ (a = 3 ∧ b = 1) := by
      revert hab hnadj
      fin_cases a <;> fin_cases b <;> decide
    rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact not_isTotalMutualVisibilitySet_cycleGraph_four_zero_two
        (hTot.subset (by rintro z (rfl | rfl) <;> assumption))
    · exact not_isTotalMutualVisibilitySet_cycleGraph_four_zero_two
        (hTot.subset (by rintro z (rfl | rfl) <;> assumption))
    · exact not_isTotalMutualVisibilitySet_cycleGraph_four_one_three
        (hTot.subset (by rintro z (rfl | rfl) <;> assumption))
    · exact not_isTotalMutualVisibilitySet_cycleGraph_four_one_three
        (hTot.subset (by rintro z (rfl | rfl) <;> assumption))
  · have hconn : (cycleGraph 4).Connected := connected_cycleGraph_add_one
    have h0 : IsTotalMutualVisibilitySet (cycleGraph 4) ({0} : Set (Fin 4)) :=
      (Connected.isTotalMutualVisibilitySet_singleton_iff_isBypassVertex hconn).mpr
        (by rw [← mem_bypassVerts_iff, bypassVerts_cycleGraph_four]; trivial)
    simpa using ncard_le_indepTotalMutualVisibilityNumber (Set.pairwise_singleton 0 _) h0

/-- A simple graph `G` is *bypass over-visible* if it admits an independent set `U` of bypass
vertices containing a total mutual-visibility set `S` of maximum size
`totalMutualVisibilityNumber G` as a proper subset `S ⊂ U`. -/
@[expose]
def IsBypassOverVisible (G : SimpleGraph V) : Prop :=
  ∃ U S : Set V, G.IsIndepSet U ∧ U ⊆ bypassVerts G ∧ S ⊂ U ∧
    IsTotalMutualVisibilitySet G S ∧ S.ncard = totalMutualVisibilityNumber G

/-- Definitional expansion of `PaperLib.SimpleGraph.IsBypassOverVisible`. -/
lemma isBypassOverVisible_def (G : SimpleGraph V) :
    IsBypassOverVisible G ↔
      ∃ U S : Set V, G.IsIndepSet U ∧ U ⊆ bypassVerts G ∧ S ⊂ U ∧
        IsTotalMutualVisibilitySet G S ∧ S.ncard = totalMutualVisibilityNumber G :=
  Iff.rfl

/-- Characterization of `PaperLib.SimpleGraph.IsBypassOverVisible`. -/
@[grind =]
theorem isBypassOverVisible_iff :
    IsBypassOverVisible G ↔
      ∃ U S : Set V, G.IsIndepSet U ∧ U ⊆ bypassVerts G ∧ S ⊂ U ∧
        IsTotalMutualVisibilitySet G S ∧ S.ncard = totalMutualVisibilityNumber G :=
  Iff.rfl

/-- Every bypass over-visible graph is connected. -/
theorem IsBypassOverVisible.connected (h : IsBypassOverVisible G) : G.Connected := by
  obtain ⟨U, S, _, _, hSU, hS, _⟩ := h
  obtain ⟨u, _, _⟩ := Set.exists_of_ssubset hSU
  have _ : Nonempty V := ⟨u⟩
  exact ⟨hS.preconnected⟩

/-- Every bypass over-visible graph admits witness sets `U` and `S` together with an extra
independent bypass vertex `u ∈ U \ S`. -/
theorem IsBypassOverVisible.exists_mem_sdiff (h : IsBypassOverVisible G) :
    ∃ U S : Set V, G.IsIndepSet U ∧ U ⊆ bypassVerts G ∧ S ⊂ U ∧
      IsTotalMutualVisibilitySet G S ∧ S.ncard = totalMutualVisibilityNumber G ∧
      ∃ u : V, u ∈ U \ S := by
  obtain ⟨U, S, hInd, hBP, hSU, hTot, hcard⟩ := h
  exact ⟨U, S, hInd, hBP, hSU, hTot, hcard, Set.exists_of_ssubset hSU⟩

/-- Every finite bypass over-visible graph is a $(\mu_{\mathrm{it}}, \mu_{\mathrm{t}})$-graph:
`indepTotalMutualVisibilityNumber G = totalMutualVisibilityNumber G`. -/
theorem IsBypassOverVisible.indepTotalMutualVisibilityNumber_eq [Finite V]
    (h : IsBypassOverVisible G) :
    indepTotalMutualVisibilityNumber G = totalMutualVisibilityNumber G := by
  obtain ⟨U, S, hInd, _, hSU, hTot, hcard⟩ := h
  refine le_antisymm (indepTotalMutualVisibilityNumber_le_totalMutualVisibilityNumber G) ?_
  rw [← hcard]
  exact ncard_le_indepTotalMutualVisibilityNumber (hInd.mono hSU.subset) hTot

private lemma isBypassOverVisible_of_iso {A B : Type*} {GA : SimpleGraph A} {GB : SimpleGraph B}
    (φ : GA ≃g GB) (h : IsBypassOverVisible GA) : IsBypassOverVisible GB := by
  obtain ⟨U, S, hInd, hBP, hSU, hTot, hcard⟩ := h
  refine ⟨φ '' U, φ '' S, (iso_isIndepSet_image_iff φ).mpr hInd, ?_, ?_,
    (Iso.isTotalMutualVisibilitySet_image_iff φ).mpr hTot, ?_⟩
  · rw [← Iso.bypassVerts_image φ]
    exact Set.image_mono hBP
  · refine ssubset_iff_subset_ne.mpr ⟨Set.image_mono hSU.subset, fun heq ↦ hSU.ne ?_⟩
    exact (Set.image_injective.mpr φ.injective) heq
  · rw [Set.ncard_image_of_injective _ φ.injective, hcard, Iso.totalMutualVisibilityNumber_eq φ]

/-- Graph isomorphisms preserve and reflect `PaperLib.SimpleGraph.IsBypassOverVisible`. -/
theorem Iso.isBypassOverVisible_iff (e : G ≃g H) :
    IsBypassOverVisible G ↔ IsBypassOverVisible H :=
  ⟨isBypassOverVisible_of_iso e, isBypassOverVisible_of_iso e.symm⟩

/-- Strict gap witness on `K_{3,3}`: $\mu_{\mathrm{t}}(K_{3,3}) = 4 < 6 = \mathrm{bp}(K_{3,3})$. -/
theorem totalMutualVisibilityNumber_lt_bypassNumber_k33 :
    totalMutualVisibilityNumber (completeBipartiteGraph (Fin 3) (Fin 3)) <
      bypassNumber (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  rw [totalMutualVisibilityNumber_completeBipartiteGraph, bypassNumber_completeBipartiteGraph,
    Nat.card_fin]
  decide

/-- Negative witness for `IsBypassOverVisible`: `cycleGraph 4` is not bypass over-visible
(since $\mu_{\mathrm{it}}(C_4) = 1 \neq 2 = \mu_{\mathrm{t}}(C_4)$). -/
theorem not_isBypassOverVisible_cycleGraph_four : ¬ IsBypassOverVisible (cycleGraph 4) := by
  intro h
  have heq := h.indepTotalMutualVisibilityNumber_eq
  rw [indepTotalMutualVisibilityNumber_cycleGraph_four,
    totalMutualVisibilityNumber_cycleGraph_four] at heq
  omega

private def thetaTwoTwoThree : SimpleGraph (Fin 6) :=
  fromRel fun a b ↦
    (a = 0 ∧ (b = 2 ∨ b = 3)) ∨
    (a = 1 ∧ (b = 2 ∨ b = 3)) ∨
    (a = 2 ∧ b = 4) ∨
    (a = 4 ∧ b = 5) ∨
    (a = 5 ∧ b = 3)

private instance instDecidableRelThetaTwoTwoThreeAdj : DecidableRel thetaTwoTwoThree.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ≠ _ ∧ _))

private lemma connected_thetaTwoTwoThree : thetaTwoTwoThree.Connected := by
  have hr : ∀ v : Fin 6, thetaTwoTwoThree.Reachable v 2 := fun v ↦ by
    fin_cases v
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact .refl 2
    · exact (Adj.reachable (by decide : thetaTwoTwoThree.Adj 3 0)).trans
        (Adj.reachable (by decide : thetaTwoTwoThree.Adj 0 2))
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : thetaTwoTwoThree.Adj 5 4)).trans
        (Adj.reachable (by decide : thetaTwoTwoThree.Adj 4 2))
  exact ⟨fun a b ↦ (hr a).trans (hr b).symm⟩

/-- Positive non-vacuity witness for `IsBypassOverVisible`: the theta graph $\Theta(2, 2, 3)$ on
$6$ vertices is bypass over-visible (with independent bypass set `{0, 1}` and $\mu_{\mathrm{t}}$-set
`{0}`). -/
theorem exists_isBypassOverVisible_fin_six :
    ∃ G : SimpleGraph (Fin 6), IsBypassOverVisible G := by
  have h0 : IsTotalMutualVisibilitySet thetaTwoTwoThree ({0} : Set (Fin 6)) :=
    (Connected.isTotalMutualVisibilitySet_singleton_iff_isBypassVertex
      connected_thetaTwoTwoThree).mpr (by decide)
  refine ⟨thetaTwoTwoThree, {0, 1}, {0}, ?_, ?_, ?_, h0, ?_⟩
  · intro a ha b hb hab
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | decide
  · intro u hu
    rw [mem_bypassVerts_iff]
    rcases hu with rfl | rfl <;> decide
  · refine ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr (by simp), fun heq ↦ ?_⟩
    have h1 : (1 : Fin 6) ∈ ({0} : Set (Fin 6)) := heq ▸ by simp
    revert h1; decide
  · have hbp_fin : ∀ u : Fin 6, IsBypassVertex thetaTwoTwoThree u → u = 0 ∨ u = 1 := by decide
    have hbp : bypassVerts thetaTwoTwoThree ⊆ ({0, 1} : Set (Fin 6)) := fun u hu ↦ hbp_fin u hu
    have hnot01 : ¬ IsTotalMutualVisibilitySet thetaTwoTwoThree ({0, 1} : Set (Fin 6)) := by
      intro htot
      obtain ⟨p, hlen, hint⟩ := htot (u := 2) (v := 3)
      have hed : thetaTwoTwoThree.edist 2 3 = 2 :=
        edist_eq_two_iff.mpr ⟨by decide, by decide, ⟨0, by decide, by decide⟩⟩
      obtain ⟨hlist, hmem⟩ := Walk.internalVertices_length_two (Nat.cast_injective (hlen.trans hed))
      rw [mem_commonNeighbors] at hmem
      have hcn : ∀ m : Fin 6,
          thetaTwoTwoThree.Adj 2 m → thetaTwoTwoThree.Adj 3 m → m = 0 ∨ m = 1 := by decide
      exact hint (p.getVert 1) (hlist ▸ List.mem_singleton_self _) (hcn _ hmem.1 hmem.2)
    have hle : totalMutualVisibilityNumber thetaTwoTwoThree ≤ 1 := by
      rw [totalMutualVisibilityNumber_def]
      refine nat_sSup_le ?_
      rintro n ⟨S, rfl, hS⟩
      by_contra! hgt
      have hsub_fin : S ⊆ ({0, 1} : Finset (Fin 6)) := fun x hx ↦ by
        simpa using (hS.subset_bypassVerts.trans hbp) hx
      have heq_fin : S = ({0, 1} : Finset (Fin 6)) :=
        Finset.eq_of_subset_of_card_le hsub_fin (by simp; omega)
      have htot01 : IsTotalMutualVisibilitySet thetaTwoTwoThree ({0, 1} : Set (Fin 6)) := by
        simpa [heq_fin] using hS
      exact hnot01 htot01
    have hge : 1 ≤ totalMutualVisibilityNumber thetaTwoTwoThree := by
      simpa using h0.ncard_le_totalMutualVisibilityNumber
    rw [Set.ncard_singleton]
    omega

end EvaluationsAndOverVisible

end PaperLib.SimpleGraph
