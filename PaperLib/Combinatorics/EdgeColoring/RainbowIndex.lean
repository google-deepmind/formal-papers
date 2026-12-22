module

public import PaperLib.Combinatorics.EdgeColoring.RainbowSteinerTree
public import Mathlib.Combinatorics.SimpleGraph.Clique

import Mathlib.Tactic.FinCases

/-!
# $k$-Rainbow Colorings and the $k$-Rainbow Index

This module develops the Chartrand--Okamoto--Zhang theory of $k$-rainbow edge colorings,
`(k, m)`-rainbow-colorability, and the $k$-rainbow index $\mathrm{rx}_k(G) \in \mathbb{N} \cup
\{\infty\}$ on `SimpleGraph V`, building on
`PaperLib.Combinatorics.EdgeColoring.RainbowSteinerTree`:

1. **$k$-Rainbow colorings and `(k, m)`-rainbow-colorability (`SimpleGraph.IsRainbowColoring`,
   `SimpleGraph.IsRainbowColorable`)**: an edge labeling is $k$-rainbow if every $k$-element vertex
   subset admits a rainbow Steiner tree. Includes boundary cases ($k = 0$, $k = 1$, $k > |V|$),
   monotonicity in $k$ and in $m$, supergraph extension, injective color-map and graph-isomorphism
   invariance, connectivity forcing, and equivalence with rainbow connectivity at $k = 2$.
2. **The $k$-rainbow index (`SimpleGraph.rainbowIndex`)**: defined as the infimum in `ℕ∞` of all
   `m : ℕ` for which `G` is `(k, m)`-rainbow-colorable, with `ℕ∞` threshold equivalences,
   unconditional identification $\mathrm{rx}_2(G) = \mathrm{rc}(G)$, monotonicity in $k$, lower
   bound $k - 1 \le \mathrm{rx}_k(G)$, supergraph antitonicity, isomorphism invariance,
   connectivity dichotomy, spanning-tree upper bound $\mathrm{rx}_k(G) \le |V| - 1$, exact
   evaluation $\mathrm{rx}_n(G) = n - 1$ for finite connected $n$-vertex graphs and tree
   characterization, and the independent-terminal color lower bound (`SimpleGraph.IsIndepSet`).
3. **Exact evaluations and `[Nontrivial]` witnesses**: computes $\mathrm{rx}_2(K_3) = 1 < 2 =
   \mathrm{rx}_3(K_3)$, $\mathrm{rx}_3(P_3) = 2$, $\mathrm{rx}_3(C_4) = 2 < 3 =
   \mathrm{rx}_4(C_4)$, and $\mathrm{rx}_3(\bot_{3}) = \infty$, alongside positive and negative
   witnesses for `SimpleGraph.IsRainbowSteinerTree` and `SimpleGraph.IsRainbowColoring`.

## Main declarations

- `SimpleGraph.IsRainbowColoring`, `SimpleGraph.IsRainbowColorable`,
  `SimpleGraph.rainbowIndex`, `SimpleGraph.rainbowIndex_le_iff_isRainbowColorable`,
  `SimpleGraph.rainbowIndex_eq_add_one_iff`,
  `SimpleGraph.isRainbowColoring_two_iff_isRainbowConnectedColoring`,
  `SimpleGraph.rainbowIndex_two_eq_rainbowConnectionNumber`, `SimpleGraph.rainbowIndex_mono_k`,
  `SimpleGraph.sub_one_le_rainbowIndex`, `SimpleGraph.rainbowIndex_anti`,
  `SimpleGraph.Iso.rainbowIndex_eq`, `SimpleGraph.Connected.rainbowIndex_le_natCard_sub_one`,
  `SimpleGraph.Connected.rainbowIndex_natCard_eq`,
  `SimpleGraph.IsTree.isRainbowColoring_natCard_iff_injective`,
  `SimpleGraph.IsRainbowSteinerTree.exists_inj_adj_of_isIndepSet`,
  `SimpleGraph.IsRainbowSteinerTree.exists_finset_adj_of_isIndepSet`,
  `SimpleGraph.IsRainbowSteinerTree.card_le_of_isIndepSet`,
  `SimpleGraph.IsIndepSet.card_le_rainbowIndex`.
- `SimpleGraph.rainbowIndex_top_fin_three_two`, `SimpleGraph.rainbowIndex_top_fin_three_three`,
  `SimpleGraph.rainbowIndex_top_fin_three_two_lt_three`,
  `SimpleGraph.rainbowIndex_pathGraph_three_three`,
  `SimpleGraph.rainbowIndex_cycleGraph_four_three`,
  `SimpleGraph.rainbowIndex_cycleGraph_four_four`,
  `SimpleGraph.rainbowIndex_bot_fin_three_three`,
  `SimpleGraph.exists_nontrivial_isRainbowSteinerTree_separation`,
  `SimpleGraph.exists_nontrivial_isRainbowColoring_separation`.

## References

* Tingting Liu, Yumei Hu, *A note on the 3-rainbow index of $K_{2,t}$*, arXiv:1310.2353 (2013)
  (source licensed under CC BY 3.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Auxiliary Cardinality and Subgraph Coercion Helpers -/

section Helpers

private lemma exists_finset_card_eq_of_le_enatCard {V : Type*} {k : ℕ}
    (hk : (k : ℕ∞) ≤ ENat.card V) : ∃ S : Finset V, S.card = k := by
  by_cases hfin : Finite V
  · have := Fintype.ofFinite V
    have hle : k ≤ (Finset.univ : Finset V).card := by
      simpa [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card] using hk
    obtain ⟨S, -, hS⟩ := Finset.exists_subset_card_eq hle
    exact ⟨S, hS⟩
  · have := not_finite_iff_infinite.mp hfin
    exact Infinite.exists_subset_card_eq V k

private lemma exists_superset_card_eq_of_le_enatCard {V : Type*} (S : Finset V) {l : ℕ}
    (hSl : S.card ≤ l) (hl : (l : ℕ∞) ≤ ENat.card V) :
    ∃ S' : Finset V, S ⊆ S' ∧ S'.card = l := by
  by_cases hfin : Finite V
  · have := Fintype.ofFinite V
    have hle : l ≤ (Finset.univ : Finset V).card := by
      simpa [ENat.card_eq_coe_natCard, Nat.card_eq_fintype_card] using hl
    obtain ⟨S', hSS', -, hS'⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ S) hSl hle
    exact ⟨S', hSS', hS'⟩
  · have := not_finite_iff_infinite.mp hfin
    have hinf : ((S : Set V)ᶜ).Infinite := by
      rw [Set.compl_eq_univ_sdiff]
      exact Set.infinite_univ.sdiff S.finite_toSet
    obtain ⟨U, hUsub, hUfin, hUcard⟩ := hinf.exists_subset_ncard_eq (l - S.card)
    classical
    let Uf : Finset V := hUfin.toFinset
    have hdisj : Disjoint S Uf := by
      rw [Finset.disjoint_left]
      intro v hvS hvU
      exact hUsub (hUfin.mem_toFinset.mp hvU) hvS
    refine ⟨S ∪ Uf, Finset.subset_union_left, ?_⟩
    rw [Finset.card_union_of_disjoint hdisj]
    have hUfcard : Uf.card = l - S.card := by
      simpa [Uf, Set.ncard_eq_toFinset_card U hUfin] using hUcard
    omega

private lemma nonempty_of_one_le_enatCard {V : Type*} (h : (1 : ℕ∞) ≤ ENat.card V) :
    Nonempty V := by
  rw [← Set.encard_univ V, Set.one_le_encard_iff_nonempty] at h
  exact Set.nonempty_iff_univ_nonempty.mpr h

private def subgraphCoeIsoOfSimpleGraph {V : Type*} {G H : SimpleGraph V} (h : H ≤ G) :
    (SimpleGraph.toSubgraph H h).coe ≃g H where
  toFun v := v.val
  invFun v := ⟨v, Set.mem_univ v⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

end Helpers

/-! ### `k`-Rainbow Colorings and the `k`-Rainbow Index -/

section RainbowIndex

variable {V W α β : Type*} {G H : SimpleGraph V} {G' : SimpleGraph W}

/-- An edge labeling `c : G.EdgeLabeling α` is a *`k`-rainbow coloring* of `G` if every
`k`-element subset `S : Finset V` admits a rainbow `S`-Steiner tree in `G` under `c`. -/
def IsRainbowColoring (G : SimpleGraph V) (k : ℕ) (c : G.EdgeLabeling α) : Prop :=
  ∀ S : Finset V, S.card = k → ∃ T : G.Subgraph, G.IsRainbowSteinerTree c (S : Set V) T

/-- Definitional expansion of `SimpleGraph.IsRainbowColoring`. -/
lemma isRainbowColoring_def (G : SimpleGraph V) (k : ℕ) (c : G.EdgeLabeling α) :
    G.IsRainbowColoring k c =
      (∀ S : Finset V, S.card = k → ∃ T : G.Subgraph, G.IsRainbowSteinerTree c (S : Set V) T) :=
  rfl

/-- Characterization of `SimpleGraph.IsRainbowColoring`. -/
@[grind =]
theorem isRainbowColoring_iff {k : ℕ} {c : G.EdgeLabeling α} :
    G.IsRainbowColoring k c ↔
      ∀ S : Finset V, S.card = k → ∃ T : G.Subgraph, G.IsRainbowSteinerTree c (S : Set V) T :=
  Iff.rfl

/-- `Set`-level characterization of `SimpleGraph.IsRainbowColoring` over finite subsets of size `k`.
-/
theorem isRainbowColoring_iff_set {k : ℕ} {c : G.EdgeLabeling α} :
    G.IsRainbowColoring k c ↔
      ∀ S : Set V, S.Finite → S.ncard = k → ∃ T : G.Subgraph, G.IsRainbowSteinerTree c S T := by
  refine ⟨fun h S hfin hnc ↦ ?_, fun h S hS ↦ ?_⟩
  · have hc : hfin.toFinset.card = k := by rwa [← Set.ncard_eq_toFinset_card S hfin]
    simpa [hfin.coe_toFinset] using h hfin.toFinset hc
  · exact h (S : Set V) S.finite_toSet (by simpa using hS)

/-- `Set`-level characterization of `SimpleGraph.IsRainbowColoring` on a finite vertex type. -/
theorem isRainbowColoring_iff_set_of_finite [Finite V] {k : ℕ} {c : G.EdgeLabeling α} :
    G.IsRainbowColoring k c ↔
      ∀ S : Set V, S.ncard = k → ∃ T : G.Subgraph, G.IsRainbowSteinerTree c S T := by
  rw [isRainbowColoring_iff_set]
  exact ⟨fun h S hS ↦ h S (Set.toFinite S) hS, fun h S _ hS ↦ h S hS⟩

/-- On a nonempty vertex set, every edge labeling is `0`-rainbow. -/
theorem isRainbowColoring_zero_of_nonempty [Nonempty V] (G : SimpleGraph V)
    (c : G.EdgeLabeling α) : G.IsRainbowColoring 0 c := by
  intro S hS
  rw [Finset.card_eq_zero.mp hS]
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  exact ⟨G.singletonSubgraph v, ⟨⟨IsTree.coe_singletonSubgraph G v, by simp⟩,
    Subgraph.isRainbow_singletonSubgraph v c⟩⟩

/-- On an empty vertex set, no edge labeling is `0`-rainbow (since a tree subgraph is nonempty). -/
theorem not_isRainbowColoring_zero_of_isEmpty [IsEmpty V] (G : SimpleGraph V)
    (c : G.EdgeLabeling α) : ¬ G.IsRainbowColoring 0 c := by
  intro h
  obtain ⟨T, hT⟩ := h ∅ rfl
  obtain ⟨v, _⟩ := hT.connected.nonempty
  exact IsEmpty.false v

/-- Every edge labeling on any simple graph is `1`-rainbow. -/
theorem isRainbowColoring_one (G : SimpleGraph V) (c : G.EdgeLabeling α) :
    G.IsRainbowColoring 1 c := by
  intro S hS
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS
  exact ⟨G.singletonSubgraph v, ⟨⟨IsTree.coe_singletonSubgraph G v, by simp⟩,
    Subgraph.isRainbow_singletonSubgraph v c⟩⟩

/-- Whenever `ENat.card V < k`, every edge labeling is vacuously `k`-rainbow. -/
theorem isRainbowColoring_of_enatCard_lt {k : ℕ} (hk : ENat.card V < k) (G : SimpleGraph V)
    (c : G.EdgeLabeling α) : G.IsRainbowColoring k c := by
  intro S hS
  exfalso
  have hle : (k : ℕ∞) ≤ ENat.card V := by
    rw [← hS, ← Set.encard_coe_eq_coe_finsetCard]
    exact (Set.encard_le_card : (S : Set V).encard ≤ ENat.card V)
  exact (hle.trans_lt hk).false

/-- Decreasing `k` preserves `k`-rainbow colorings whenever `l ≤ ENat.card V`. -/
theorem IsRainbowColoring.mono_k {k l : ℕ} (hkl : k ≤ l) (hl : (l : ℕ∞) ≤ ENat.card V)
    {c : G.EdgeLabeling α} (hc : G.IsRainbowColoring l c) : G.IsRainbowColoring k c := by
  rcases Nat.eq_zero_or_pos k with rfl | _
  · rcases Nat.eq_zero_or_pos l with rfl | hlpos
    · exact hc
    · have : Nonempty V := nonempty_of_one_le_enatCard ((Nat.cast_le.mpr hlpos).trans hl)
      exact isRainbowColoring_zero_of_nonempty G c
  · intro S hS
    obtain ⟨S', hSS', hS'⟩ := exists_superset_card_eq_of_le_enatCard S (hS.symm ▸ hkl) hl
    obtain ⟨T, hT⟩ := hc S' hS'
    exact ⟨T, hT.mono_terminals (by exact_mod_cast hSS')⟩

/-- If the restriction of `c : H.EdgeLabeling α` to `G ≤ H` is `k`-rainbow on `G`, then `c` is
`k`-rainbow on `H`. -/
theorem IsRainbowColoring.mono_graph (h : G ≤ H) {k : ℕ} {c : H.EdgeLabeling α}
    (hc : G.IsRainbowColoring k (c.pullback (.ofLE h))) : H.IsRainbowColoring k c := by
  intro S hS
  obtain ⟨T, hT⟩ := hc S hS
  exact ⟨T.map (.ofLE h), hT.mapLe h⟩

/-- Any `k`-rainbow coloring of `G` with a nonempty color palette extends to a `k`-rainbow coloring
of any supergraph `H ≥ G`. -/
theorem IsRainbowColoring.exists_of_le (h : G ≤ H) {k : ℕ} {c : G.EdgeLabeling α}
    (hc : G.IsRainbowColoring k c) [Nonempty α] :
    ∃ c' : H.EdgeLabeling α, H.IsRainbowColoring k c' := by
  classical
  obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
  let c' : H.EdgeLabeling α := fun e ↦ if he : e.val ∈ G.edgeSet then c ⟨e.val, he⟩ else a₀
  refine ⟨c', IsRainbowColoring.mono_graph h ?_⟩
  have hpb : c'.pullback (.ofLE h) = c := by
    funext ⟨e, he⟩
    change (if h' : Sym2.map id e ∈ G.edgeSet then c ⟨Sym2.map id e, h'⟩ else a₀) = c ⟨e, he⟩
    simp [he]
  rwa [hpb]

/-- Post-composing an edge labeling with an injective map preserves and reflects `k`-rainbow
colorings. -/
@[simp]
theorem isRainbowColoring_compRight_iff_of_injective {k : ℕ} {c : G.EdgeLabeling α} {f : α → β}
    (hf : Function.Injective f) :
    G.IsRainbowColoring k (c.compRight f) ↔ G.IsRainbowColoring k c := by
  simp only [isRainbowColoring_iff, isRainbowSteinerTree_compRight_iff_of_injective _ hf]

/-- Post-composing a `k`-rainbow coloring with an injective map yields a `k`-rainbow coloring. -/
theorem IsRainbowColoring.compRight_of_injective {k : ℕ} {c : G.EdgeLabeling α}
    (hc : G.IsRainbowColoring k c) {f : α → β} (hf : Function.Injective f) :
    G.IsRainbowColoring k (c.compRight f) :=
  (isRainbowColoring_compRight_iff_of_injective hf).mpr hc

/-- Graph isomorphisms preserve and reflect `k`-rainbow colorings under pullback. -/
theorem Iso.isRainbowColoring_pullback_iff (e : G ≃g G') (k : ℕ) (c' : G'.EdgeLabeling α) :
    G.IsRainbowColoring k (c'.pullback e.toHom) ↔ G'.IsRainbowColoring k c' := by
  refine ⟨fun h S' hS' ↦ ?_, fun h S hS ↦ ?_⟩
  · let S : Finset V := S'.map e.symm.toEquiv.toEmbedding
    obtain ⟨T, hT⟩ := h S (by simpa [S] using hS')
    have himg : e '' (S : Set V) = (S' : Set W) := by ext w; simp [S]
    exact ⟨T.map e.toHom, himg ▸ (e.isRainbowSteinerTree_map_iff (S : Set V) T c').mpr hT⟩
  · let S' : Finset W := S.map e.toEquiv.toEmbedding
    obtain ⟨T', hT'⟩ := h S' (by simpa [S'] using hS)
    have hpb : (c'.pullback e.toHom).pullback e.symm.toHom = c' := by
      funext ⟨x, hx⟩
      change c' (e.mapEdgeSet (e.mapEdgeSet.symm ⟨x, hx⟩)) = c' ⟨x, hx⟩
      rw [Equiv.apply_symm_apply]
    have hinv : e.symm '' (S' : Set W) = (S : Set V) := by ext v; simp [S']
    refine ⟨T'.map e.symm.toHom, ?_⟩
    rw [← hinv, e.symm.isRainbowSteinerTree_map_iff (S' : Set W) T' (c'.pullback e.toHom), hpb]
    exact hT'

/-- Unconditional identification of `2`-rainbow colorings and rainbow-connected edge labelings. -/
theorem isRainbowColoring_two_iff_isRainbowConnectedColoring (G : SimpleGraph V)
    (c : G.EdgeLabeling α) :
    G.IsRainbowColoring 2 c ↔ G.IsRainbowConnectedColoring c := by
  classical
  constructor
  · intro hc u v huv
    obtain ⟨T, hT⟩ := hc {u, v} (Finset.card_pair huv)
    have hT' : G.IsRainbowSteinerTree c ({u, v} : Set V) T := by simpa using hT
    obtain ⟨p, -, hr⟩ := hT'.exists_isPath_isRainbow_pair
    exact ⟨p, hr⟩
  · intro hc S hS
    obtain ⟨u, v, _, rfl⟩ := Finset.card_eq_two.mp hS
    obtain ⟨p, hp, hr⟩ := isRainbowConnectedColoring_iff_isPath.mp hc u v
    refine ⟨p.toSubgraph, ?_⟩
    simpa [Finset.coe_insert, Finset.coe_singleton] using hp.isRainbowSteinerTree_toSubgraph hr

/-- If `2 ≤ k ≤ ENat.card V` and `G` admits a `k`-rainbow coloring, then `G` is preconnected. -/
theorem IsRainbowColoring.preconnected {k : ℕ} (hk : 2 ≤ k) (hcard : (k : ℕ∞) ≤ ENat.card V)
    {c : G.EdgeLabeling α} (hc : G.IsRainbowColoring k c) : G.Preconnected :=
  ((isRainbowColoring_two_iff_isRainbowConnectedColoring G c).mp
    (hc.mono_k hk hcard)).preconnected

/-- If `2 ≤ k ≤ ENat.card V` and `G` admits a `k`-rainbow coloring, then `G` is connected. -/
theorem IsRainbowColoring.connected {k : ℕ} (hk : 2 ≤ k) (hcard : (k : ℕ∞) ≤ ENat.card V)
    {c : G.EdgeLabeling α} (hc : G.IsRainbowColoring k c) : G.Connected :=
  have : Nonempty V := nonempty_of_one_le_enatCard
    ((le_trans (by norm_num) (Nat.cast_le.mpr hk)).trans hcard)
  ⟨hc.preconnected hk hcard⟩

/-- On a connected graph, any injective edge labeling is `k`-rainbow for every `k : ℕ`. -/
theorem Connected.isRainbowColoring_of_injective (hG : G.Connected) (k : ℕ)
    {c : G.EdgeLabeling α} (hc : Function.Injective c) : G.IsRainbowColoring k c := by
  intro S _
  obtain ⟨T, hT⟩ := hG.exists_isSteinerTree (S : Set V)
  exact ⟨T, hT, T.isRainbow_of_injective hc⟩

/-- A simple graph `G` is *`(k, m)`-rainbow-colorable* if it admits a `k`-rainbow edge labeling
using `Fin m` as its color palette. -/
def IsRainbowColorable (G : SimpleGraph V) (k m : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin m), G.IsRainbowColoring k c

/-- Definitional expansion of `SimpleGraph.IsRainbowColorable`. -/
lemma isRainbowColorable_def (G : SimpleGraph V) (k m : ℕ) :
    G.IsRainbowColorable k m = (∃ c : G.EdgeLabeling (Fin m), G.IsRainbowColoring k c) := rfl

/-- Characterization of `SimpleGraph.IsRainbowColorable`. -/
@[grind =]
theorem isRainbowColorable_iff {k m : ℕ} :
    G.IsRainbowColorable k m ↔ ∃ c : G.EdgeLabeling (Fin m), G.IsRainbowColoring k c :=
  Iff.rfl

/-- For `0 < m`, `(k, m)`-rainbow-colorability is equivalent to existence of a `k`-rainbow coloring
induced by a symmetric pair map `Sym2 V → Fin m`. -/
theorem isRainbowColorable_iff_exists_sym2 {k m : ℕ} (hm : 0 < m) :
    G.IsRainbowColorable k m ↔
      ∃ c₀ : Sym2 V → Fin m, G.IsRainbowColoring k (EdgeLabeling.ofSym2 G c₀) := by
  rw [isRainbowColorable_iff]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun ⟨c₀, hc₀⟩ ↦ ⟨EdgeLabeling.ofSym2 G c₀, hc₀⟩⟩
  classical
  let c₀ : Sym2 V → Fin m := fun e ↦ if he : e ∈ G.edgeSet then c ⟨e, he⟩ else ⟨0, hm⟩
  refine ⟨c₀, ?_⟩
  have hEq : EdgeLabeling.ofSym2 G c₀ = c := by funext ⟨e, he⟩; simp [c₀, he]
  rwa [hEq]

/-- Monotonicity of `(k, m)`-rainbow-colorability in the palette size `m`. -/
theorem IsRainbowColorable.mono {k m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (h : G.IsRainbowColorable k m₁) : G.IsRainbowColorable k m₂ :=
  let ⟨c, hc⟩ := h
  ⟨c.compRight (Fin.castLE hm), hc.compRight_of_injective (Fin.castLE_injective hm)⟩

/-- Standalone monotonicity of `SimpleGraph.IsRainbowColorable` in `m`. -/
theorem isRainbowColorable_mono {k m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    (h : G.IsRainbowColorable k m₁) : G.IsRainbowColorable k m₂ :=
  h.mono hm

/-- Decreasing `k` preserves `(k, m)`-rainbow-colorability whenever `l ≤ ENat.card V`. -/
theorem IsRainbowColorable.mono_k {k l m : ℕ} (hkl : k ≤ l) (hl : (l : ℕ∞) ≤ ENat.card V)
    (h : G.IsRainbowColorable l m) : G.IsRainbowColorable k m :=
  let ⟨c, hc⟩ := h
  ⟨c, hc.mono_k hkl hl⟩

/-- Any `k`-rainbow coloring over a `Fintype` palette `α` witnesses `(k, Fintype.card α)`-rainbow-
colorability. -/
theorem IsRainbowColoring.isRainbowColorable [Fintype α] {k : ℕ} {c : G.EdgeLabeling α}
    (hc : G.IsRainbowColoring k c) : G.IsRainbowColorable k (Fintype.card α) :=
  ⟨c.compRight (Fintype.equivFin α), hc.compRight_of_injective (Fintype.equivFin α).injective⟩

/-- No graph with `2 ≤ k ≤ ENat.card V` is `(k, 0)`-rainbow-colorable. -/
theorem not_isRainbowColorable_zero_of_two_le {k : ℕ} (hk : 2 ≤ k)
    (hcard : (k : ℕ∞) ≤ ENat.card V) : ¬ G.IsRainbowColorable k 0 := by
  rintro ⟨c, hc⟩
  obtain ⟨S, hS⟩ := exists_finset_card_eq_of_le_enatCard hcard
  obtain ⟨T, hT⟩ := hc S hS
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  exact Fin.elim0 (hT.nonempty_palette_of_nontrivial ⟨a, ha, b, hb, hab⟩).some

/-- Lower bound `k - 1 ≤ m` for any `(k, m)`-rainbow-colorable graph with `k ≤ ENat.card V`. -/
theorem sub_one_le_of_isRainbowColorable {k m : ℕ} (hcard : (k : ℕ∞) ≤ ENat.card V)
    (h : G.IsRainbowColorable k m) : k - 1 ≤ m := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨S, hS⟩ := exists_finset_card_eq_of_le_enatCard hcard
  obtain ⟨T, hT⟩ := hc S hS
  simpa [hS] using hT.sub_one_le_fintypeCard

/-- Supergraph monotonicity of `(k, m)`-rainbow-colorability when `0 < m`. -/
theorem IsRainbowColorable.mono_graph (h : G ≤ H) {k m : ℕ} (hm : 0 < m)
    (hk : G.IsRainbowColorable k m) : H.IsRainbowColorable k m := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  obtain ⟨c, hc⟩ := hk
  exact hc.exists_of_le h

/-- Supergraph monotonicity of `(k, m)`-rainbow-colorability for `2 ≤ k ≤ ENat.card V`. -/
theorem IsRainbowColorable.mono_graph_of_two_le (h : G ≤ H) {k m : ℕ} (hk : 2 ≤ k)
    (hcard : (k : ℕ∞) ≤ ENat.card V) (hm : G.IsRainbowColorable k m) :
    H.IsRainbowColorable k m := by
  rcases Nat.eq_zero_or_pos m with rfl | hpos
  · exact (not_isRainbowColorable_zero_of_two_le hk hcard hm).elim
  · exact hm.mono_graph h hpos

/-- Graph isomorphisms preserve and reflect `(k, m)`-rainbow-colorability. -/
theorem Iso.isRainbowColorable_iff (e : G ≃g G') {k m : ℕ} :
    G.IsRainbowColorable k m ↔ G'.IsRainbowColorable k m := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.pullback e.symm.toHom, ?_⟩,
    fun ⟨c', hc'⟩ ↦ ⟨c'.pullback e.toHom, (e.isRainbowColoring_pullback_iff k c').mpr hc'⟩⟩
  exact (e.symm.isRainbowColoring_pullback_iff k c).mpr hc

/-- `(2, m)`-rainbow-colorability coincides with `m`-rainbow-connectedness. -/
theorem isRainbowColorable_two_iff_isKRainbowConnected (G : SimpleGraph V) (m : ℕ) :
    G.IsRainbowColorable 2 m ↔ G.IsKRainbowConnected m := by
  simp only [isRainbowColorable_iff, isKRainbowConnected_iff,
    isRainbowColoring_two_iff_isRainbowConnectedColoring]

/-- No graph with `3 ≤ k ≤ ENat.card V` is `(k, 1)`-rainbow-colorable. -/
theorem not_isRainbowColorable_one_of_three_le {k : ℕ} (hk : 3 ≤ k)
    (hcard : (k : ℕ∞) ≤ ENat.card V) : ¬ G.IsRainbowColorable k 1 := by
  intro h
  have hle := sub_one_le_of_isRainbowColorable hcard h
  omega

/-- Every graph is `(1, 1)`-rainbow-colorable. -/
theorem isRainbowColorable_one_one (G : SimpleGraph V) : G.IsRainbowColorable 1 1 :=
  ⟨fun _ ↦ 0, isRainbowColoring_one G _⟩

/-- Every graph is `(1, 0)`-rainbow-colorable iff it is edgeless (`G = ⊥`). -/
theorem isRainbowColorable_one_zero_iff (G : SimpleGraph V) : G.IsRainbowColorable 1 0 ↔ G = ⊥ := by
  refine ⟨fun ⟨c, _⟩ ↦ ?_, fun h ↦ ?_⟩
  · ext u v
    simp only [bot_adj, iff_false]
    intro hadj
    exact Fin.elim0 (c ⟨s(u, v), hadj⟩)
  · subst h
    have hempty : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ u v => exact (bot_adj u v).mp he⟩
    exact ⟨fun e ↦ isEmptyElim e, isRainbowColoring_one _ _⟩

/-- The *$k$-rainbow index* $\mathrm{rx}_k(G) \in \mathbb{N} \cup \{\infty\}$ of a simple graph
`G`, defined as the infimum of all `m : ℕ` for which `G` admits a `k`-rainbow edge labeling with
`Fin m`. -/
noncomputable def rainbowIndex (G : SimpleGraph V) (k : ℕ) : ℕ∞ :=
  ⨅ m ∈ Set.ofPred (G.IsRainbowColorable k), (m : ℕ∞)

/-- Definitional expansion of `SimpleGraph.rainbowIndex`. -/
lemma rainbowIndex_def (G : SimpleGraph V) (k : ℕ) :
    G.rainbowIndex k = ⨅ m ∈ Set.ofPred (G.IsRainbowColorable k), (m : ℕ∞) := rfl

/-- When `G` is `(k, m)`-rainbow-colorable, `G.rainbowIndex k` equals the `ℕ` infimum cast to `ℕ∞`.
-/
theorem IsRainbowColorable.rainbowIndex_eq_sInf {k m : ℕ} (hm : G.IsRainbowColorable k m) :
    G.rainbowIndex k = sInf {n : ℕ | G.IsRainbowColorable k n} := by
  rw [ENat.natCast_sInf ⟨m, hm⟩, rainbowIndex]

/-- Upper bound `G.rainbowIndex k ≤ m` from `(k, m)`-rainbow-colorability. -/
theorem IsRainbowColorable.rainbowIndex_le {k m : ℕ} (hm : G.IsRainbowColorable k m) :
    G.rainbowIndex k ≤ m := by
  rw [hm.rainbowIndex_eq_sInf]
  exact Nat.cast_le.mpr (Nat.sInf_le hm)

/-- `G.rainbowIndex k` is finite (`≠ ⊤`) iff `G` is `(k, m)`-rainbow-colorable for some `m : ℕ`. -/
theorem rainbowIndex_ne_top_iff_exists {k : ℕ} :
    G.rainbowIndex k ≠ ⊤ ↔ ∃ m : ℕ, G.IsRainbowColorable k m := by
  simp [rainbowIndex]

/-- Universal lower-bound characterization of `(m : ℕ∞) ≤ G.rainbowIndex k`. -/
theorem le_rainbowIndex_iff {k m : ℕ} :
    (m : ℕ∞) ≤ G.rainbowIndex k ↔ ∀ n : ℕ, G.IsRainbowColorable k n → m ≤ n := by
  simp [rainbowIndex]

/-- Threshold equivalence: `G.rainbowIndex k ≤ m` iff `G` is `(k, m)`-rainbow-colorable. -/
theorem rainbowIndex_le_iff_isRainbowColorable {k m : ℕ} :
    G.rainbowIndex k ≤ m ↔ G.IsRainbowColorable k m := by
  refine ⟨fun h ↦ ?_, IsRainbowColorable.rainbowIndex_le⟩
  have hne : G.rainbowIndex k ≠ ⊤ := (h.trans_lt (ENat.natCast_lt_top m)).ne
  obtain ⟨n, hn⟩ := rainbowIndex_ne_top_iff_exists.mp hne
  rw [hn.rainbowIndex_eq_sInf, Nat.cast_le] at h
  have hmem : G.IsRainbowColorable k (sInf {r : ℕ | G.IsRainbowColorable k r}) :=
    Nat.sInf_mem (⟨n, hn⟩ : {r : ℕ | G.IsRainbowColorable k r}.Nonempty)
  exact hmem.mono h

/-- Lower-threshold equivalence: `(m : ℕ∞) + 1 ≤ G.rainbowIndex k` iff `G` is not
`(k, m)`-rainbow-colorable. -/
theorem add_one_le_rainbowIndex_iff {k m : ℕ} :
    (m : ℕ∞) + 1 ≤ G.rainbowIndex k ↔ ¬ G.IsRainbowColorable k m := by
  rw [ENat.add_one_le_iff (ENat.natCast_ne_top m), ← not_le,
    rainbowIndex_le_iff_isRainbowColorable]

/-- Lower bound `(m : ℕ∞) + 1 ≤ G.rainbowIndex k` from failure of `(k, m)`-rainbow-colorability. -/
theorem add_one_le_rainbowIndex_of_not_isRainbowColorable {k m : ℕ}
    (h : ¬ G.IsRainbowColorable k m) : (m : ℕ∞) + 1 ≤ G.rainbowIndex k :=
  add_one_le_rainbowIndex_iff.mpr h

/-- Exact positive-value characterization: `G.rainbowIndex k = m + 1` iff `G` is `(k, m + 1)`-
rainbow-colorable and not `(k, m)`-rainbow-colorable. -/
theorem rainbowIndex_eq_add_one_iff {k m : ℕ} :
    G.rainbowIndex k = m + 1 ↔
      G.IsRainbowColorable k (m + 1) ∧ ¬ G.IsRainbowColorable k m := by
  rw [eq_iff_le_not_lt, not_lt, ENat.add_one_le_iff (ENat.natCast_ne_top m), ← not_le,
    rainbowIndex_le_iff_isRainbowColorable, ← Nat.cast_add_one,
    rainbowIndex_le_iff_isRainbowColorable]

/-- Any `(k, m)`-rainbow-colorable graph attains `(k, (G.rainbowIndex k).toNat)`-rainbow-
colorability. -/
theorem IsRainbowColorable.isRainbowColorable_toNat {k m : ℕ} (hm : G.IsRainbowColorable k m) :
    G.IsRainbowColorable k (G.rainbowIndex k).toNat := by
  have hmem : G.IsRainbowColorable k (sInf {r : ℕ | G.IsRainbowColorable k r}) :=
    Nat.sInf_mem (⟨m, hm⟩ : {r : ℕ | G.IsRainbowColorable k r}.Nonempty)
  rwa [hm.rainbowIndex_eq_sInf, ENat.toNat_natCast]

/-- Whenever `G.rainbowIndex k ≠ ⊤`, `G` is `(k, (G.rainbowIndex k).toNat)`-rainbow-colorable. -/
theorem isRainbowColorable_toNat_of_ne_top {k : ℕ} (h : G.rainbowIndex k ≠ ⊤) :
    G.IsRainbowColorable k (G.rainbowIndex k).toNat :=
  let ⟨_, hm⟩ := rainbowIndex_ne_top_iff_exists.mp h
  hm.isRainbowColorable_toNat

/-- Unconditional identification $\mathrm{rx}_2(G) = \mathrm{rc}(G)$ for every simple graph `G`.
-/
theorem rainbowIndex_two_eq_rainbowConnectionNumber (G : SimpleGraph V) :
    G.rainbowIndex 2 = G.rainbowConnectionNumber := by
  simp only [rainbowIndex_def, rainbowConnectionNumber_def, Set.mem_ofPred_eq,
    isRainbowColorable_two_iff_isKRainbowConnected]

/-- The edgeless graph `⊥` has `1`-rainbow index `0`. -/
theorem rainbowIndex_bot_one {V : Type*} : (⊥ : SimpleGraph V).rainbowIndex 1 = 0 := by
  rw [← nonpos_iff_eq_zero, ← Nat.cast_zero, rainbowIndex_le_iff_isRainbowColorable,
    isRainbowColorable_one_zero_iff]

/-- Every graph with at least one edge has `1`-rainbow index `1`. -/
theorem rainbowIndex_one_of_nonempty_edgeSet (hne : G.edgeSet.Nonempty) :
    G.rainbowIndex 1 = 1 := by
  rw [show (1 : ℕ∞) = ((0 : ℕ) : ℕ∞) + 1 by rfl, rainbowIndex_eq_add_one_iff]
  refine ⟨isRainbowColorable_one_one G, ?_⟩
  rw [isRainbowColorable_one_zero_iff]
  intro hbot
  obtain ⟨e, he⟩ := hne
  rw [hbot, edgeSet_bot] at he
  exact he

/-- Monotonicity of the $k$-rainbow index in $k$: if `k ≤ l` and `(l : ℕ∞) ≤ ENat.card V`, then
`G.rainbowIndex k ≤ G.rainbowIndex l`. -/
theorem rainbowIndex_mono_k {k l : ℕ} (hkl : k ≤ l) (hl : (l : ℕ∞) ≤ ENat.card V) :
    G.rainbowIndex k ≤ G.rainbowIndex l := by
  rw [rainbowIndex, rainbowIndex]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  intro m hm
  exact (hm.mono_k hkl hl).rainbowIndex_le

/-- Finite-graph specialization of monotonicity of `SimpleGraph.rainbowIndex` in `k`. -/
theorem rainbowIndex_mono_k_of_finite [Finite V] {k l : ℕ} (hkl : k ≤ l) (hl : l ≤ Nat.card V) :
    G.rainbowIndex k ≤ G.rainbowIndex l :=
  rainbowIndex_mono_k hkl (by simpa [ENat.card_eq_coe_natCard] using hl)

/-- General terminal lower bound: whenever `(k : ℕ∞) ≤ ENat.card V`,
`((k - 1 : ℕ) : ℕ∞) ≤ G.rainbowIndex k`. -/
theorem sub_one_le_rainbowIndex {k : ℕ} (hcard : (k : ℕ∞) ≤ ENat.card V) :
    ((k - 1 : ℕ) : ℕ∞) ≤ G.rainbowIndex k := by
  rw [le_rainbowIndex_iff]
  intro m hm
  exact sub_one_le_of_isRainbowColorable hcard hm

/-- Positivity bound `1 ≤ G.rainbowIndex k` whenever `2 ≤ k` and `(k : ℕ∞) ≤ ENat.card V`. -/
theorem one_le_rainbowIndex {k : ℕ} (hk : 2 ≤ k) (hcard : (k : ℕ∞) ≤ ENat.card V) :
    1 ≤ G.rainbowIndex k :=
  le_trans (Nat.cast_le.mpr (by omega)) (sub_one_le_rainbowIndex hcard)

/-- Supergraph antitonicity of the $k$-rainbow index for `2 ≤ k ≤ ENat.card V`. -/
theorem rainbowIndex_anti (h : G ≤ H) {k : ℕ} (hk : 2 ≤ k) (hcard : (k : ℕ∞) ≤ ENat.card V) :
    H.rainbowIndex k ≤ G.rainbowIndex k := by
  rw [rainbowIndex, rainbowIndex]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  intro m hm
  exact (hm.mono_graph_of_two_le h hk hcard).rainbowIndex_le

/-- Finite-graph supergraph antitonicity of `SimpleGraph.rainbowIndex` for `2 ≤ k ≤ Nat.card V`. -/
theorem rainbowIndex_anti_of_finite [Finite V] (h : G ≤ H) {k : ℕ} (hk : 2 ≤ k)
    (hcard : k ≤ Nat.card V) : H.rainbowIndex k ≤ G.rainbowIndex k :=
  rainbowIndex_anti h hk (by simpa [ENat.card_eq_coe_natCard] using hcard)

/-- Supergraph antitonicity of `SimpleGraph.rainbowIndex` when `G.edgeSet` is nonempty. -/
theorem rainbowIndex_anti_of_nonempty_edgeSet (h : G ≤ H) (hne : G.edgeSet.Nonempty) (k : ℕ) :
    H.rainbowIndex k ≤ G.rainbowIndex k := by
  rw [rainbowIndex, rainbowIndex]
  simp only [Set.mem_ofPred_eq, le_iInf_iff]
  intro m ⟨c, hc⟩
  have hpos : 0 < m := by
    by_contra h0
    obtain rfl : m = 0 := by omega
    obtain ⟨e, he⟩ := hne
    exact Fin.elim0 (c ⟨e, he⟩)
  exact (IsRainbowColorable.mono_graph h hpos ⟨c, hc⟩).rainbowIndex_le

/-- Isomorphic graphs have equal `k`-rainbow index for every `k : ℕ`. -/
theorem Iso.rainbowIndex_eq (e : G ≃g G') (k : ℕ) : G.rainbowIndex k = G'.rainbowIndex k := by
  refine le_antisymm ?_ ?_
  · rw [rainbowIndex, rainbowIndex]; simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro m hm; exact (e.isRainbowColorable_iff.mpr hm).rainbowIndex_le
  · rw [rainbowIndex, rainbowIndex]; simp only [Set.mem_ofPred_eq, le_iInf_iff]
    intro m hm; exact (e.isRainbowColorable_iff.mp hm).rainbowIndex_le

/-- Any non-preconnected graph with `2 ≤ k ≤ ENat.card V` has `k`-rainbow index `⊤`. -/
theorem rainbowIndex_eq_top_of_not_preconnected {k : ℕ} (hk : 2 ≤ k)
    (hcard : (k : ℕ∞) ≤ ENat.card V) (h : ¬ G.Preconnected) : G.rainbowIndex k = ⊤ := by
  by_contra hne
  obtain ⟨m, c, hc⟩ := rainbowIndex_ne_top_iff_exists.mp hne
  exact h (hc.preconnected hk hcard)

/-- Every connected graph with finitely many edges is `(k, G.edgeSet.ncard)`-rainbow-colorable. -/
theorem Connected.isRainbowColorable_ncard_edgeSet [Finite G.edgeSet] (hG : G.Connected)
    (k : ℕ) : G.IsRainbowColorable k G.edgeSet.ncard := by
  have : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  have hc : G.IsRainbowColoring k (id : G.EdgeLabeling G.edgeSet) :=
    hG.isRainbowColoring_of_injective k Function.injective_id
  have hcard : Fintype.card G.edgeSet = G.edgeSet.ncard := Set.fintypeCard_eq_ncard G.edgeSet
  exact hcard ▸ hc.isRainbowColorable

/-- Edge-count upper bound `G.rainbowIndex k ≤ G.edgeSet.ncard` for a connected graph with finitely
many edges. -/
theorem Connected.rainbowIndex_le_ncard_edgeSet [Finite G.edgeSet] (hG : G.Connected) (k : ℕ) :
    G.rainbowIndex k ≤ G.edgeSet.ncard :=
  (hG.isRainbowColorable_ncard_edgeSet k).rainbowIndex_le

/-- For a graph with finitely many edges and `2 ≤ k ≤ ENat.card V`, `G.rainbowIndex k ≠ ⊤` iff `G`
is preconnected. -/
theorem rainbowIndex_ne_top_iff_preconnected [Finite G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (hcard : (k : ℕ∞) ≤ ENat.card V) : G.rainbowIndex k ≠ ⊤ ↔ G.Preconnected := by
  refine ⟨fun hne ↦ ?_, fun hpre ↦ ?_⟩
  · obtain ⟨m, c, hc⟩ := rainbowIndex_ne_top_iff_exists.mp hne
    exact hc.preconnected hk hcard
  · have : Nonempty V := nonempty_of_one_le_enatCard
      ((le_trans (by norm_num) (Nat.cast_le.mpr hk)).trans hcard)
    exact ((⟨hpre⟩ : G.Connected).rainbowIndex_le_ncard_edgeSet k |>.trans_lt
      (ENat.natCast_lt_top _)).ne

/-- For a graph with finitely many edges and `2 ≤ k ≤ ENat.card V`, `G.rainbowIndex k = ⊤` iff `G`
is not preconnected. -/
theorem rainbowIndex_eq_top_iff_not_preconnected [Finite G.edgeSet] {k : ℕ} (hk : 2 ≤ k)
    (hcard : (k : ℕ∞) ≤ ENat.card V) : G.rainbowIndex k = ⊤ ↔ ¬ G.Preconnected := by
  rw [← not_iff_not, not_not]
  exact rainbowIndex_ne_top_iff_preconnected hk hcard

/-- Spanning-tree upper bound: every finite connected graph is `(k, Nat.card V - 1)`-rainbow-
colorable for every `k : ℕ`. -/
theorem Connected.isRainbowColorable_natCard_sub_one [Finite V] (hG : G.Connected) (k : ℕ) :
    G.IsRainbowColorable k (Nat.card V - 1) := by
  by_cases hsub : Subsingleton V
  · have := hG.nonempty
    have hcard1 : Nat.card V = 1 := Nat.card_unique
    have hempty : IsEmpty G.edgeSet := ⟨fun ⟨e, he⟩ ↦ by
      induction e using Sym2.ind with | _ u v =>
      exact G.ne_of_adj he (Subsingleton.elim u v)⟩
    have h0 : G.IsRainbowColorable k 0 := by
      refine ⟨fun e ↦ isEmptyElim e, ?_⟩
      rcases lt_trichotomy k 1 with hk0 | rfl | hk2
      · obtain rfl : k = 0 := by omega
        exact isRainbowColoring_zero_of_nonempty G _
      · exact isRainbowColoring_one G _
      · exact isRainbowColoring_of_enatCard_lt
          (by simpa [ENat.card_eq_coe_natCard, hcard1] using hk2) G _
    simpa [hcard1] using h0
  · have : Nontrivial V := not_subsingleton_iff_nontrivial.mp hsub
    have : Fintype V := Fintype.ofFinite V
    obtain ⟨T₀, hle, hT₀⟩ := hG.exists_isTree_le
    have hcardT₀ : T₀.edgeSet.ncard + 1 = Nat.card V := hT₀.ncard_edgeSet_add_one
    have htwo : 2 ≤ Nat.card V := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.one_lt_card
    have hpos : 0 < Nat.card V - 1 := by omega
    have : Finite T₀.edgeSet := Set.toFinite _
    have : Fintype T₀.edgeSet := Fintype.ofFinite _
    have hcard_eq : Fintype.card T₀.edgeSet = Nat.card V - 1 := by
      rw [Set.fintypeCard_eq_ncard]
      omega
    let eT : T₀.edgeSet ≃ Fin (Nat.card V - 1) :=
      (Fintype.equivFin T₀.edgeSet).trans (finCongr hcard_eq)
    classical
    let c : G.EdgeLabeling (Fin (Nat.card V - 1)) :=
      fun e ↦ if he : e.val ∈ T₀.edgeSet then eT ⟨e.val, he⟩ else ⟨0, hpos⟩
    refine ⟨c, fun S _ ↦ ⟨SimpleGraph.toSubgraph T₀ hle, ⟨?_, Set.subset_univ _⟩, ?_⟩⟩
    · exact ((subgraphCoeIsoOfSimpleGraph hle).isTree_iff).mpr hT₀
    · intro e₁ he₁ e₂ he₂ hc
      have he₁' : e₁ ∈ T₀.edgeSet := by
        induction e₁ using Sym2.ind with | _ a b => exact he₁
      have he₂' : e₂ ∈ T₀.edgeSet := by
        induction e₂ using Sym2.ind with | _ a b => exact he₂
      have hce : eT ⟨e₁, he₁'⟩ = eT ⟨e₂, he₂'⟩ := by simpa [c, he₁', he₂'] using hc
      exact congrArg Subtype.val (eT.injective hce)

/-- Spanning-tree upper bound: for every finite connected graph `G` and `k : ℕ`,
`G.rainbowIndex k ≤ Nat.card V - 1`. -/
theorem Connected.rainbowIndex_le_natCard_sub_one [Finite V] (hG : G.Connected) (k : ℕ) :
    G.rainbowIndex k ≤ ((Nat.card V - 1 : ℕ) : ℕ∞) :=
  (hG.isRainbowColorable_natCard_sub_one k).rainbowIndex_le

/-- For every finite connected graph `G`, `G.rainbowIndex (Nat.card V) = (Nat.card V - 1 : ℕ)`. -/
theorem Connected.rainbowIndex_natCard_eq [Finite V] (hG : G.Connected) :
    G.rainbowIndex (Nat.card V) = ((Nat.card V - 1 : ℕ) : ℕ∞) := by
  refine le_antisymm (hG.rainbowIndex_le_natCard_sub_one (Nat.card V)) ?_
  exact sub_one_le_rainbowIndex (by simp [ENat.card_eq_coe_natCard])

/-- `Fintype` spanning-order identity `G.rainbowIndex (Fintype.card V) = Fintype.card V - 1` for a
connected graph `G`. -/
theorem Connected.rainbowIndex_fintypeCard_eq [Fintype V] (hG : G.Connected) :
    G.rainbowIndex (Fintype.card V) = ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
  simpa [Nat.card_eq_fintype_card] using hG.rainbowIndex_natCard_eq

/-- In a finite tree `G`, an edge labeling `c` is `Nat.card V`-rainbow if and only if `c` is
injective on `G.edgeSet`. -/
theorem IsTree.isRainbowColoring_natCard_iff_injective [Finite V] (hG : G.IsTree)
    (c : G.EdgeLabeling α) :
    G.IsRainbowColoring (Nat.card V) c ↔ Function.Injective c := by
  have := Fintype.ofFinite V
  have := hG.connected.nonempty
  constructor
  · intro hc
    obtain ⟨T, hT⟩ := hc Finset.univ (by simp [Nat.card_eq_fintype_card])
    have hverts : T.verts = Set.univ := Set.univ_subset_iff.mp (by simpa using hT.subset_verts)
    have hconn : T.spanningCoe.Connected := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨p⟩ := hT.connected.coe ⟨a, hverts ▸ Set.mem_univ a⟩
        ⟨b, hverts ▸ Set.mem_univ b⟩
      exact ⟨p.map ⟨Subtype.val, fun h ↦ h⟩⟩
    have hmin := isTree_iff_minimal_connected.mp hG
    have hle' : T.spanningCoe ≤ G := fun x y hxy ↦ T.adj_sub hxy
    have hsp : T.spanningCoe = G := hmin.eq_of_le hconn hle'
    have htop : T = ⊤ := by
      ext u v
      · simp [hverts]
      · refine ⟨fun h ↦ T.adj_sub h, fun h ↦ ?_⟩
        change T.spanningCoe.Adj u v
        rwa [hsp]
    subst htop
    intro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hcol
    exact Subtype.ext (hT.isRainbow (by simpa using he₁) (by simpa using he₂) hcol)
  · intro hc
    exact hG.connected.isRainbowColoring_of_injective (Nat.card V) hc

/-- Every finite tree `G` satisfies `G.rainbowIndex (Nat.card V) = Nat.card V - 1`. -/
theorem IsTree.rainbowIndex_natCard_eq [Finite V] (hG : G.IsTree) :
    G.rainbowIndex (Nat.card V) = ((Nat.card V - 1 : ℕ) : ℕ∞) :=
  hG.connected.rainbowIndex_natCard_eq

/-! ### Independent-Terminal Color Lower Bound -/

/-- In any rainbow `S`-Steiner tree `T` for a nontrivial independent set `S`, each vertex `w ∈ S`
has a neighbor `u(w)` outside `S` such that the edges `{w, u(w)}` (`w ∈ S`) are pairwise distinct
and receive pairwise distinct colors under `c`. -/
theorem IsRainbowSteinerTree.exists_inj_adj_of_isIndepSet {c : G.EdgeLabeling α} {S : Set V}
    {T : G.Subgraph} (hT : G.IsRainbowSteinerTree c S T) (hS : S.Nontrivial)
    (hind : G.IsIndepSet S) :
    ∃ u : S → V, ∃ h : ∀ w : S, T.Adj w.val (u w),
      (∀ w : S, u w ∉ S) ∧
      Function.Injective (fun w : S ↦ s(w.val, u w)) ∧
      Function.Injective (fun w : S ↦ c ⟨s(w.val, u w), T.adj_sub (h w)⟩) := by
  have hTV : T.verts.Nontrivial := hS.mono hT.subset_verts
  have : Nontrivial T.verts := hTV.coe_sort
  have hex : ∀ w : S, ∃ v : V, T.Adj w.val v := fun w ↦
    hT.connected.preconnected.exists_adj_of_nontrivial ⟨w.val, hT.subset_verts w.property⟩
  let u : S → V := fun w ↦ Classical.choose (hex w)
  have hu_adj : ∀ w : S, T.Adj w.val (u w) := fun w ↦ Classical.choose_spec (hex w)
  have hu_not_mem : ∀ w : S, u w ∉ S := fun w hwS ↦
    hind w.property hwS (G.ne_of_adj (T.adj_sub (hu_adj w))) (T.adj_sub (hu_adj w))
  have hinj_edge : Function.Injective (fun w : S ↦ s(w.val, u w)) := by
    intro w₁ w₂ heq
    rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact Subtype.ext h1
    · exact False.elim (hu_not_mem w₂ (h1 ▸ w₁.property))
  refine ⟨u, hu_adj, hu_not_mem, hinj_edge, fun w₁ w₂ hcol ↦ ?_⟩
  exact hinj_edge (hT.isRainbow (T.mem_edgeSet.mpr (hu_adj w₁))
    (T.mem_edgeSet.mpr (hu_adj w₂)) hcol)

/-- `Finset` dependent-choice formulation of the independent-terminal edge injection. -/
theorem IsRainbowSteinerTree.exists_finset_adj_of_isIndepSet {c : G.EdgeLabeling α}
    {S : Finset V} {T : G.Subgraph} (hT : G.IsRainbowSteinerTree c (S : Set V) T)
    (hS : 2 ≤ S.card) (hind : G.IsIndepSet (S : Set V)) :
    ∃ u : ∀ w ∈ S, V, ∃ h : ∀ w (hw : w ∈ S), T.Adj w (u w hw),
      (∀ w (hw : w ∈ S), u w hw ∉ S) ∧
      (∀ ⦃w₁⦄ (hw₁ : w₁ ∈ S) ⦃w₂⦄ (hw₂ : w₂ ∈ S),
        s(w₁, u w₁ hw₁) = s(w₂, u w₂ hw₂) → w₁ = w₂) ∧
      (∀ ⦃w₁⦄ (hw₁ : w₁ ∈ S) ⦃w₂⦄ (hw₂ : w₂ ∈ S),
        c ⟨s(w₁, u w₁ hw₁), T.adj_sub (h w₁ hw₁)⟩ =
          c ⟨s(w₂, u w₂ hw₂), T.adj_sub (h w₂ hw₂)⟩ → w₁ = w₂) := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  obtain ⟨u₀, hadj₀, hnot, hinj_edge, hinj_col⟩ :=
    hT.exists_inj_adj_of_isIndepSet ⟨a, ha, b, hb, hab⟩ hind
  let u : ∀ w ∈ S, V := fun w hw ↦ u₀ ⟨w, hw⟩
  have hadj : ∀ w (hw : w ∈ S), T.Adj w (u w hw) := fun w hw ↦ hadj₀ ⟨w, hw⟩
  refine ⟨u, hadj, fun w hw ↦ hnot ⟨w, hw⟩, ?_, ?_⟩
  · intro w₁ hw₁ w₂ hw₂ heq
    exact congrArg Subtype.val (hinj_edge (a₁ := ⟨w₁, hw₁⟩) (a₂ := ⟨w₂, hw₂⟩) heq)
  · intro w₁ hw₁ w₂ hw₂ hcol
    exact congrArg Subtype.val (hinj_col (a₁ := ⟨w₁, hw₁⟩) (a₂ := ⟨w₂, hw₂⟩) hcol)

/-- Extended-cardinality independent-set bound: if every `G`-edge incident to a nontrivial
independent set `S` has color in `B`, any rainbow `S`-Steiner tree forces `S.encard ≤ B.encard`. -/
theorem IsRainbowSteinerTree.encard_le_of_isIndepSet {c : G.EdgeLabeling α} {S : Set V}
    {T : G.Subgraph} (hT : G.IsRainbowSteinerTree c S T) (hS : S.Nontrivial)
    (hind : G.IsIndepSet S) {B : Set α}
    (hB : ∀ ⦃w v : V⦄, w ∈ S → (hadj : G.Adj w v) → c ⟨s(w, v), hadj⟩ ∈ B) :
    S.encard ≤ B.encard := by
  obtain ⟨u, hadj, _, _, hinj_col⟩ := hT.exists_inj_adj_of_isIndepSet hS hind
  let g : S → B := fun w ↦
    ⟨c ⟨s(w.val, u w), T.adj_sub (hadj w)⟩, hB w.property (T.adj_sub (hadj w))⟩
  have hg : Function.Injective g := fun w₁ w₂ h ↦ hinj_col (congrArg Subtype.val h)
  rw [← ENat.card_coe_set_eq S, ← ENat.card_coe_set_eq B]
  exact ENat.card_le_card_of_injective hg

/-- Finite-palette independent-set bound `S.ncard ≤ B.ncard` for a rainbow `S`-Steiner tree. -/
theorem IsRainbowSteinerTree.ncard_le_of_isIndepSet {c : G.EdgeLabeling α} {S : Set V}
    {T : G.Subgraph} (hT : G.IsRainbowSteinerTree c S T) (hS : S.Nontrivial)
    (hind : G.IsIndepSet S) {B : Set α} (hBfin : B.Finite)
    (hB : ∀ ⦃w v : V⦄, w ∈ S → (hadj : G.Adj w v) → c ⟨s(w, v), hadj⟩ ∈ B) :
    S.ncard ≤ B.ncard := by
  have hle := hT.encard_le_of_isIndepSet hS hind hB
  have hSfin : S.Finite := Set.encard_lt_top_iff.mp
    (hle.trans_lt (Set.encard_lt_top_iff.mpr hBfin))
  rwa [← hSfin.cast_ncard_eq, ← hBfin.cast_ncard_eq, Nat.cast_le] at hle

/-- `Finset` independent-terminal color bound `S.card ≤ B.card` for a rainbow `S`-Steiner tree
(`2 ≤ S.card`). -/
theorem IsRainbowSteinerTree.card_le_of_isIndepSet {c : G.EdgeLabeling α} {S : Finset V}
    {T : G.Subgraph} (hT : G.IsRainbowSteinerTree c (S : Set V) T) (hS : 2 ≤ S.card)
    (hind : G.IsIndepSet (S : Set V)) {B : Finset α}
    (hB : ∀ ⦃w v : V⦄, w ∈ S → (hadj : G.Adj w v) → c ⟨s(w, v), hadj⟩ ∈ B) :
    S.card ≤ B.card := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < S.card)
  simpa using hT.ncard_le_of_isIndepSet ⟨a, ha, b, hb, hab⟩ hind B.finite_toSet hB

/-- Under an `S.card`-rainbow coloring whose edges incident to an independent set `S` (`2 ≤ S.card`)
all take colors in `B`, `S.card ≤ B.card`. -/
theorem IsRainbowColoring.card_le_of_isIndepSet {c : G.EdgeLabeling α} {S : Finset V}
    (hS : 2 ≤ S.card) (hind : G.IsIndepSet (S : Set V)) (hc : G.IsRainbowColoring S.card c)
    {B : Finset α} (hB : ∀ ⦃w v : V⦄, w ∈ S → (hadj : G.Adj w v) → c ⟨s(w, v), hadj⟩ ∈ B) :
    S.card ≤ B.card := by
  obtain ⟨T, hT⟩ := hc S rfl
  exact hT.card_le_of_isIndepSet hS hind hB

/-- Independent-set lower bound on the rainbow index: if `S` is a finite independent set with
`2 ≤ S.card`, then `(S.card : ℕ∞) ≤ G.rainbowIndex S.card`. -/
theorem IsIndepSet.card_le_rainbowIndex {S : Finset V} (hS : 2 ≤ S.card)
    (hind : G.IsIndepSet (S : Set V)) : (S.card : ℕ∞) ≤ G.rainbowIndex S.card := by
  rw [le_rainbowIndex_iff]
  intro m ⟨c, hc⟩
  have hle := hc.card_le_of_isIndepSet hS hind (B := Finset.univ) fun _ _ _ _ ↦ Finset.mem_univ _
  simpa using hle

end RainbowIndex

/-! ### Exact Evaluations and `[Nontrivial]` Witnesses -/

section Witnesses

private lemma twoStepRainbowSteinerTree {V α : Type*} {G : SimpleGraph V}
    {c : G.EdgeLabeling α} {u v w : V} (h₁ : G.Adj u v) (h₂ : G.Adj v w) (hne : u ≠ w)
    (hcol : c ⟨s(u, v), h₁⟩ ≠ c ⟨s(v, w), h₂⟩) :
    G.IsRainbowSteinerTree c {u, v, w} (Walk.cons h₁ (Walk.cons h₂ Walk.nil)).toSubgraph := by
  let p : G.Walk u w := Walk.cons h₁ (Walk.cons h₂ Walk.nil)
  have hp : p.IsPath := by
    rw [Walk.isPath_def]
    simp [p, hne, h₁.ne, h₂.ne]
  have hr : p.IsRainbow c := by
    rw [Walk.isRainbow_cons, Walk.isRainbow_cons]
    simpa [p] using hcol
  refine ⟨⟨hp.coe_isTree_toSubgraph, fun x hx ↦ ?_⟩, hr.isRainbow_toSubgraph⟩
  rcases hx with hx | hx | hx
  · rw [hx]; exact p.start_mem_verts_toSubgraph
  · rw [hx]; exact p.mem_verts_toSubgraph.mpr (by simp [p])
  · rw [hx]; exact p.end_mem_verts_toSubgraph

/-- Complete graph `K₃` has $2$-rainbow index `1`. -/
theorem rainbowIndex_top_fin_three_two : (⊤ : SimpleGraph (Fin 3)).rainbowIndex 2 = 1 := by
  rw [rainbowIndex_two_eq_rainbowConnectionNumber, rainbowConnectionNumber_top_fin_three]

/-- Complete graph `K₃` has $3$-rainbow index `2`. -/
theorem rainbowIndex_top_fin_three_three : (⊤ : SimpleGraph (Fin 3)).rainbowIndex 3 = 2 := by
  simpa using (connected_top (V := Fin 3)).rainbowIndex_fintypeCard_eq

/-- Concrete strict separation $\mathrm{rx}_2(K_3) < \mathrm{rx}_3(K_3)$. -/
theorem rainbowIndex_top_fin_three_two_lt_three :
    (⊤ : SimpleGraph (Fin 3)).rainbowIndex 2 < (⊤ : SimpleGraph (Fin 3)).rainbowIndex 3 := by
  rw [rainbowIndex_top_fin_three_two, rainbowIndex_top_fin_three_three]
  norm_num

/-- The $3$-vertex path `pathGraph 3` has $3$-rainbow index `2`. -/
theorem rainbowIndex_pathGraph_three_three : (pathGraph 3).rainbowIndex 3 = 2 := by
  simpa using (connected_pathGraph_add_one 2).rainbowIndex_fintypeCard_eq

/-- Alternating `Fin 2`-coloring of `cycleGraph 4` assigning `0` to `{0, 1}` and `{2, 3}` and `1`
to `{1, 2}` and `{3, 0}`. -/
private def cycleGraphFourColoring : (cycleGraph 4).EdgeLabeling (Fin 2) :=
  EdgeLabeling.mk (fun u v _ ↦ if u.val + v.val = 1 ∨ u.val + v.val = 5 then 0 else 1) (by
    intro u v _
    simp [Nat.add_comm])

private lemma isRainbowColoring_cycleGraphFourColoring :
    (cycleGraph 4).IsRainbowColoring 3 cycleGraphFourColoring := by
  intro S hS
  have hcompl : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin, hS]
  obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcompl
  have hS_eq : (S : Set (Fin 4)) = (({x} : Finset (Fin 4))ᶜ : Finset (Fin 4)) := by
    rw [← hx, compl_compl]
  have h01 : (cycleGraph 4).Adj (0 : Fin 4) 1 := by decide
  have h12 : (cycleGraph 4).Adj (1 : Fin 4) 2 := by decide
  have h23 : (cycleGraph 4).Adj (2 : Fin 4) 3 := by decide
  have h30 : (cycleGraph 4).Adj (3 : Fin 4) 0 := by decide
  have hc01 : cycleGraphFourColoring ⟨s(0, 1), h01⟩ = 0 := by
    change cycleGraphFourColoring.get 0 1 h01 = 0
    simp [cycleGraphFourColoring, EdgeLabeling.get_mk]
  have hc12 : cycleGraphFourColoring ⟨s(1, 2), h12⟩ = 1 := by
    change cycleGraphFourColoring.get 1 2 h12 = 1
    simp [cycleGraphFourColoring, EdgeLabeling.get_mk]
  have hc23 : cycleGraphFourColoring ⟨s(2, 3), h23⟩ = 0 := by
    change cycleGraphFourColoring.get 2 3 h23 = 0
    simp [cycleGraphFourColoring, EdgeLabeling.get_mk]
  have hc30 : cycleGraphFourColoring ⟨s(3, 0), h30⟩ = 1 := by
    change cycleGraphFourColoring.get 3 0 h30 = 1
    simp [cycleGraphFourColoring, EdgeLabeling.get_mk]
  rw [hS_eq]
  fin_cases x
  · exact ⟨_, (twoStepRainbowSteinerTree h12 h23 (by decide) (by simp [hc12, hc23])).mono_terminals
      (fun v hv ↦ by fin_cases v <;> simp_all)⟩
  · exact ⟨_, (twoStepRainbowSteinerTree h23 h30 (by decide) (by simp [hc23, hc30])).mono_terminals
      (fun v hv ↦ by fin_cases v <;> simp_all)⟩
  · exact ⟨_, (twoStepRainbowSteinerTree h30 h01 (by decide) (by simp [hc30, hc01])).mono_terminals
      (fun v hv ↦ by fin_cases v <;> simp_all)⟩
  · exact ⟨_, (twoStepRainbowSteinerTree h01 h12 (by decide) (by simp [hc01, hc12])).mono_terminals
      (fun v hv ↦ by fin_cases v <;> simp_all)⟩

/-- The $4$-cycle `cycleGraph 4` has $3$-rainbow index `2`. -/
theorem rainbowIndex_cycleGraph_four_three : (cycleGraph 4).rainbowIndex 3 = 2 := by
  refine le_antisymm ?_ ?_
  · exact IsRainbowColorable.rainbowIndex_le
      ⟨cycleGraphFourColoring, isRainbowColoring_cycleGraphFourColoring⟩
  · have hcard : ((3 : ℕ) : ℕ∞) ≤ ENat.card (Fin 4) := by simp; norm_num
    simpa using sub_one_le_rainbowIndex (G := cycleGraph 4) hcard

/-- The $4$-cycle `cycleGraph 4` has $4$-rainbow index `3`. -/
theorem rainbowIndex_cycleGraph_four_four : (cycleGraph 4).rainbowIndex 4 = 3 := by
  simpa using (connected_cycleGraph_add_one (n := 3)).rainbowIndex_fintypeCard_eq

/-- Strict monotonicity separation $\mathrm{rx}_3(C_4) < \mathrm{rx}_4(C_4)$. -/
theorem rainbowIndex_cycleGraph_four_three_lt_four :
    (cycleGraph 4).rainbowIndex 3 < (cycleGraph 4).rainbowIndex 4 := by
  rw [rainbowIndex_cycleGraph_four_three, rainbowIndex_cycleGraph_four_four]
  norm_num

/-- The disconnected edgeless graph `⊥` on `Fin 3` has $3$-rainbow index `⊤`. -/
theorem rainbowIndex_bot_fin_three_three : (⊥ : SimpleGraph (Fin 3)).rainbowIndex 3 = ⊤ :=
  rainbowIndex_eq_top_of_not_preconnected (by decide) (by simp) not_preconnected_bot

/-- Positive and negative `[Nontrivial]` separation witness for `SimpleGraph.IsRainbowSteinerTree`
on `cycleGraph 4` at `{0, 1, 2}`. -/
theorem exists_nontrivial_isRainbowSteinerTree_separation :
    ∃ (T : (cycleGraph 4).Subgraph) (c₁ c₂ : (cycleGraph 4).EdgeLabeling (Fin 2)),
      Nontrivial (Fin 4) ∧
      (cycleGraph 4).IsRainbowSteinerTree c₁ ({0, 1, 2} : Set (Fin 4)) T ∧
      ∀ T' : (cycleGraph 4).Subgraph,
        ¬ (cycleGraph 4).IsRainbowSteinerTree c₂ ({0, 1, 2} : Set (Fin 4)) T' := by
  have h01 : (cycleGraph 4).Adj (0 : Fin 4) 1 := by decide
  have h12 : (cycleGraph 4).Adj (1 : Fin 4) 2 := by decide
  have hcol : cycleGraphFourColoring ⟨s(0, 1), h01⟩ ≠ cycleGraphFourColoring ⟨s(1, 2), h12⟩ := by
    change cycleGraphFourColoring.get 0 1 h01 ≠ cycleGraphFourColoring.get 1 2 h12
    simp [cycleGraphFourColoring, EdgeLabeling.get_mk]
  refine ⟨_, cycleGraphFourColoring, fun _ ↦ 0, inferInstance,
    twoStepRainbowSteinerTree h01 h12 (by decide) hcol, fun T' hT' ↦ ?_⟩
  let c₀ : (cycleGraph 4).EdgeLabeling (Fin 1) := fun _ ↦ 0
  let f : Fin 1 → Fin 2 := Fin.castLE (by decide)
  have hpb : (fun _ : (cycleGraph 4).edgeSet ↦ (0 : Fin 2)) = c₀.compRight f := rfl
  rw [hpb, isRainbowSteinerTree_compRight_iff_of_injective _ (Fin.castLE_injective (by decide))]
    at hT'
  have hc3 : ({0, 1, 2} : Set (Fin 4)).ncard = 3 := by
    have : ({0, 1, 2} : Set (Fin 4)) = (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4)) := by simp
    rw [this, Set.ncard_coe_finset]
    decide
  have hle := hT'.sub_one_le_fintypeCard
  rw [hc3, Fintype.card_fin] at hle
  omega

/-- Positive and negative `[Nontrivial]` separation witness for `SimpleGraph.IsRainbowColoring` on
`cycleGraph 4` at `k = 3`. -/
theorem exists_nontrivial_isRainbowColoring_separation :
    ∃ c₁ c₂ : (cycleGraph 4).EdgeLabeling (Fin 2),
      Nontrivial (Fin 4) ∧
      (cycleGraph 4).IsRainbowColoring 3 c₁ ∧ ¬ (cycleGraph 4).IsRainbowColoring 3 c₂ := by
  refine ⟨cycleGraphFourColoring, fun _ ↦ 0, inferInstance,
    isRainbowColoring_cycleGraphFourColoring, fun hc ↦ ?_⟩
  let c₀ : (cycleGraph 4).EdgeLabeling (Fin 1) := fun _ ↦ 0
  let f : Fin 1 → Fin 2 := Fin.castLE (by decide)
  have h1 : (cycleGraph 4).IsRainbowColorable 3 1 :=
    ⟨c₀, (isRainbowColoring_compRight_iff_of_injective (Fin.castLE_injective (by decide))).mp hc⟩
  exact not_isRainbowColorable_one_of_three_le (by decide) (by simp; norm_num) h1

end Witnesses

end SimpleGraph
