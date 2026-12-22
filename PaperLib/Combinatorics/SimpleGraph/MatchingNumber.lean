module

public import PaperLib.Combinatorics.Ramsey.StahlMatching
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover
public import Mathlib.Data.Set.Card

import PaperLib.Combinatorics.EdgeColoring.Vizing
import TauCeti.Combinatorics.Graph.Bipartition
import TauCeti.Combinatorics.Graph.Matching.VertexCover

/-!
# Matching Number, König's Theorem, Vizing's Edge Bound, and Support Invariance

This module develops the matching number `SimpleGraph.matchingNumber` of a simple graph $G$,
defined via containment of the canonical $k$-edge matching graph
`SimpleGraph.cliqueUnion (fun _ : Fin k ↦ 2)` ($k K_2$), proves its equivalence with Mathlib's
`SimpleGraph.Subgraph.IsMatching`, establishes weak duality and König's matching–vertex cover
theorem for finite bipartite simple graphs by bridging to `TauCeti`'s multigraph theorem,
derives Vizing's edge-count upper bound $|E(G)| \le (\Delta(G) + 1) \nu(G)$ and the exact
`k K_2` structure theorem for isolate-free graphs of maximum degree at most $1$, and packages
isolate-free support (`G.induce G.support`) invariance helpers together with concrete witnesses on
$K_3$ and $P_4$.

## Main declarations

- `SimpleGraph.matchingNumber`, `SimpleGraph.matchingNumber_def`,
  `SimpleGraph.cliqueUnion_two_isContained_matchingNumber`, `SimpleGraph.le_matchingNumber_iff`,
  `SimpleGraph.matchingNumber_lt_iff`, `SimpleGraph.matchingNumber_le_iff`,
  `SimpleGraph.matchingNumber_le_card_div_two`, `SimpleGraph.matchingNumber_isContained`,
  `SimpleGraph.matchingNumber_mono`, `SimpleGraph.Iso.matchingNumber_eq`,
  `SimpleGraph.matchingNumber_bot`, `SimpleGraph.matchingNumber_pos_iff`,
  `SimpleGraph.matchingNumber_eq_zero_iff`, `SimpleGraph.matchingNumber_cliqueUnion_two`:
  definition and basic API for the matching number $\nu(G)$.
- `SimpleGraph.cliqueUnion_two_isContained_iff_exists_isMatching`,
  `SimpleGraph.Subgraph.IsMatching.ncard_coe_edgeSet_le_matchingNumber`:
  equivalence between $k K_2 \sqsubseteq G$ and finite-support `Subgraph.IsMatching` subgraphs.
- `SimpleGraph.matchingNumber_le_vertexCoverNum`,
  `SimpleGraph.IsBipartite.matchingNumber_eq_vertexCoverNum`,
  `SimpleGraph.IsBipartite.exists_isVertexCover_card_lt_of_not_cliqueUnion_two`:
  weak duality $\nu(G) \le \tau(G)$, König's equality $\nu(G) = \tau(G)$ for finite bipartite
  graphs, and its dual small-vertex-cover extraction corollary.
- `SimpleGraph.card_edgeFinset_le_add_one_mul_matchingNumber_of_forall_degree_le`,
  `SimpleGraph.card_edgeFinset_le_maxDegree_add_one_mul_matchingNumber`:
  Vizing edge-count bounds $|E(G)| \le (d + 1)\nu(G)$ and $|E(G)| \le (\Delta(G) + 1)\nu(G)$.
- `SimpleGraph.exists_iso_cliqueUnion_two_of_forall_degree_le_one_of_support_univ`,
  `SimpleGraph.two_mul_matchingNumber_eq_card_of_forall_degree_le_one_of_support_univ`,
  `SimpleGraph.ncard_edgeSet_eq_matchingNumber_of_forall_degree_le_one_of_support_univ`,
  `SimpleGraph.card_edgeFinset_eq_matchingNumber_of_forall_degree_le_one_of_support_univ`:
  characterization of finite isolate-free graphs with $\Delta(G) \le 1$ as $\nu(G) K_2$.
- `SimpleGraph.ncard_edgeSet_induce_support`, `SimpleGraph.card_edgeFinset_induce_support_eq`,
  `SimpleGraph.support_induce_support_eq_univ`, `SimpleGraph.iso_induce_support_sum_bot`,
  `SimpleGraph.matchingNumber_induce_support`, `SimpleGraph.maxDegree_induce_support_eq`,
  `SimpleGraph.card_support_le_two_mul_ncard_edgeSet`:
  isolate-free support (`G.induce G.support`) invariance helpers (complementing Mathlib's
  `SimpleGraph.card_edgeFinset_induce_support`).
- `SimpleGraph.matchingNumber_completeGraph_fin3`,
  `SimpleGraph.matchingNumber_lt_vertexCoverNum_completeGraph_fin3`,
  `SimpleGraph.matchingNumber_pathGraph_four`,
  `SimpleGraph.matchingNumber_eq_vertexCoverNum_pathGraph_four`:
  concrete non-bipartite separation ($\nu(K_3) = 1 < 2 = \tau(K_3)$) and bipartite König equality
  ($\nu(P_4) = \tau(P_4) = 2$) witnesses.

## References

* Yaping Mao, *The Erdős-Faudree Problems and the Isolate-Free Core*, arXiv:2604.16012 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace SimpleGraph

/-! ### 1. Matching Number and Subgraph-Matching Equivalence -/

section MatchingNumber

/-- The **matching number** `G.matchingNumber` ($\nu(G)$) of a simple graph `G`: the supremum of
all `k : ℕ` for which the canonical `k`-edge matching graph `cliqueUnion (fun _ : Fin k ↦ 2)` is
contained in `G`. -/
@[expose] noncomputable def matchingNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sSup {k : ℕ | cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G}

/-- Definitional unfolding of `SimpleGraph.matchingNumber`. -/
lemma matchingNumber_def {V : Type*} (G : SimpleGraph V) :
    G.matchingNumber = sSup {k : ℕ | cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G} :=
  rfl

private lemma two_mul_le_card_of_cliqueUnion_two_isContained {V : Type*} [Finite V]
    {G : SimpleGraph V} {k : ℕ} (h : cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G) :
    2 * k ≤ Nat.card V := by
  cases nonempty_fintype V
  rcases h with ⟨c⟩
  have hle := Fintype.card_le_of_injective c c.injective
  rw [card_cliqueUnion_verts] at hle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Nat.card_eq_fintype_card] at hle ⊢
  omega

private lemma bddAbove_cliqueUnion_two_isContained {V : Type*} [Finite V] (G : SimpleGraph V) :
    BddAbove {k : ℕ | cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G} :=
  ⟨Nat.card V, fun k hk ↦ by
    have h2 := two_mul_le_card_of_cliqueUnion_two_isContained hk
    omega⟩

private lemma bddAbove_of_isContained_finite {V W : Type*} [Finite W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (h : G ⊑ G') :
    BddAbove {k : ℕ | cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G} :=
  ⟨Nat.card W, fun k hk ↦ by
    have h2 := two_mul_le_card_of_cliqueUnion_two_isContained (hk.trans h)
    omega⟩

/-- A finite simple graph `G` contains a matching of size `G.matchingNumber`. -/
theorem cliqueUnion_two_isContained_matchingNumber {V : Type*} [Finite V] (G : SimpleGraph V) :
    cliqueUnion (fun _ : Fin G.matchingNumber ↦ 2) ⊑ G :=
  Nat.sSup_mem ⟨0, cliqueUnion_two_isContained_zero G⟩ (bddAbove_cliqueUnion_two_isContained G)

/-- A finite simple graph `G` has `k ≤ G.matchingNumber` if and only if it contains a `k`-edge
matching. -/
theorem le_matchingNumber_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    k ≤ G.matchingNumber ↔ cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G :=
  ⟨fun h ↦ cliqueUnion_two_isContained_of_le h (cliqueUnion_two_isContained_matchingNumber G),
    fun h ↦ le_csSup (bddAbove_cliqueUnion_two_isContained G) h⟩

/-- A finite simple graph `G` has `G.matchingNumber < k` if and only if it contains no `k`-edge
matching. -/
theorem matchingNumber_lt_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.matchingNumber < k ↔ ¬ cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G := by
  rw [← not_le, le_matchingNumber_iff]

/-- A finite simple graph `G` has `G.matchingNumber ≤ k` if and only if every `k K_2`-type
matching contained in `G` has size at most `k`. -/
theorem matchingNumber_le_iff {V : Type*} [Finite V] {G : SimpleGraph V} {k : ℕ} :
    G.matchingNumber ≤ k ↔ ∀ j, cliqueUnion (fun _ : Fin j ↦ 2) ⊑ G → j ≤ k :=
  ⟨fun h _ hj ↦ (le_matchingNumber_iff.mpr hj).trans h,
    fun h ↦ h G.matchingNumber (cliqueUnion_two_isContained_matchingNumber G)⟩

/-- Twice the matching number of a finite simple graph is at most its vertex cardinality. -/
theorem matchingNumber_le_card_div_two {V : Type*} [Finite V] (G : SimpleGraph V) :
    2 * G.matchingNumber ≤ Nat.card V :=
  two_mul_le_card_of_cliqueUnion_two_isContained (cliqueUnion_two_isContained_matchingNumber G)

/-- Containment monotonicity of `SimpleGraph.matchingNumber` into any finite target graph. -/
theorem matchingNumber_isContained {V W : Type*} [Finite W] {G : SimpleGraph V}
    {G' : SimpleGraph W} (h : G ⊑ G') : G.matchingNumber ≤ G'.matchingNumber := by
  have hmem : cliqueUnion (fun _ : Fin G.matchingNumber ↦ 2) ⊑ G :=
    Nat.sSup_mem ⟨0, cliqueUnion_two_isContained_zero G⟩ (bddAbove_of_isContained_finite h)
  exact le_matchingNumber_iff.mpr (hmem.trans h)

/-- Order monotonicity of `SimpleGraph.matchingNumber` on a finite vertex type. -/
@[gcongr]
theorem matchingNumber_mono {V : Type*} [Finite V] {G G' : SimpleGraph V} (h : G ≤ G') :
    G.matchingNumber ≤ G'.matchingNumber :=
  matchingNumber_isContained (IsContained.of_le h)

/-- Isomorphic simple graphs have equal matching numbers. -/
theorem Iso.matchingNumber_eq {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') : G.matchingNumber = G'.matchingNumber := by
  rw [matchingNumber_def, matchingNumber_def]
  congr 1
  ext k
  exact isContained_congr_right e

/-- The edgeless graph `⊥` on any vertex type has matching number `0`. -/
@[simp]
theorem matchingNumber_bot (V : Type*) : (⊥ : SimpleGraph V).matchingNumber = 0 := by
  have hS : {k : ℕ | cliqueUnion (fun _ : Fin k ↦ 2) ⊑ (⊥ : SimpleGraph V)} = {0} := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro hk
      by_contra hne
      have hkpos : 0 < k := Nat.pos_of_ne_zero hne
      rcases hk with ⟨c⟩
      have hadj : (cliqueUnion (fun _ : Fin k ↦ 2)).Adj ⟨⟨0, hkpos⟩, 0⟩ ⟨⟨0, hkpos⟩, 1⟩ :=
        cliqueUnion_adj_mk_self.mpr (by decide)
      exact c.toHom.map_adj hadj
    · rintro rfl
      exact cliqueUnion_two_isContained_zero _
  rw [matchingNumber_def, hS, csSup_singleton]

/-- A finite simple graph has positive matching number if and only if it is not edgeless. -/
theorem matchingNumber_pos_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    1 ≤ G.matchingNumber ↔ G ≠ ⊥ := by
  rw [le_matchingNumber_iff, cliqueUnion_two_isContained_one_iff, ne_bot_iff_exists_adj]

/-- A finite simple graph has matching number `0` if and only if it is edgeless. -/
theorem matchingNumber_eq_zero_iff {V : Type*} [Finite V] {G : SimpleGraph V} :
    G.matchingNumber = 0 ↔ G = ⊥ := by
  have h := (matchingNumber_pos_iff (G := G)).not
  push Not at h
  simpa [Nat.lt_one_iff] using h

/-- The canonical `k`-edge matching graph `cliqueUnion (fun _ : Fin k ↦ 2)` has matching
number `k`. -/
@[simp]
theorem matchingNumber_cliqueUnion_two (k : ℕ) :
    (cliqueUnion (fun _ : Fin k ↦ 2)).matchingNumber = k := by
  refine le_antisymm ?_ (le_matchingNumber_iff.mpr IsContained.rfl)
  have hle := matchingNumber_le_card_div_two (cliqueUnion (fun _ : Fin k ↦ 2))
  rw [Nat.card_eq_fintype_card, card_cliqueUnion_verts] at hle
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
  omega

private lemma cliqueUnion_two_isContained_of_edgeSet_disjoint {V : Type*} {G : SimpleGraph V}
    {E : Finset G.edgeSet}
    (hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∀ v : V, v ∈ (e₁ : Sym2 V) → v ∈ (e₂ : Sym2 V) → e₁ = e₂) :
    cliqueUnion (fun _ : Fin E.card ↦ 2) ⊑ G := by
  let φ : Fin E.card ≃ E := (Finset.equivFin E).symm
  let f : Fin E.card → V := fun i ↦ ((φ i).val : Sym2 V).out.1
  let g : Fin E.card → V := fun i ↦ ((φ i).val : Sym2 V).out.2
  have hadj : ∀ i : Fin E.card, G.Adj (f i) (g i) := fun i ↦ by
    change s(f i, g i) ∈ G.edgeSet
    rw [Sym2.mk_fst_out_snd_out ((φ i).val : Sym2 V)]
    exact (φ i).val.property
  have hf_mem : ∀ i : Fin E.card, f i ∈ ((φ i).val : Sym2 V) := fun i ↦
    Sym2.out_fst_mem _
  have hg_mem : ∀ i : Fin E.card, g i ∈ ((φ i).val : Sym2 V) := fun i ↦
    Sym2.out_snd_mem _
  refine cliqueUnion_two_isContained_iff.mpr ⟨f, g, ?_, ?_, ?_, hadj⟩
  · intro i j hij
    have heq := hdisj (φ i).val (φ i).property (φ j).val (φ j).property (f i) (hf_mem i)
        (hij ▸ hf_mem j)
    exact φ.injective (Subtype.ext heq)
  · intro i j hij
    have heq := hdisj (φ i).val (φ i).property (φ j).val (φ j).property (g i) (hg_mem i)
        (hij ▸ hg_mem j)
    exact φ.injective (Subtype.ext heq)
  · intro i j hij
    have heq := hdisj (φ i).val (φ i).property (φ j).val (φ j).property (f i) (hf_mem i)
        (hij ▸ hg_mem j)
    have hij' : i = j := φ.injective (Subtype.ext heq)
    subst hij'
    exact G.ne_of_adj (hadj i) hij

private lemma isMatching_edge_eq_of_mem {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}
    (hM : M.IsMatching) {e₁ e₂ : M.coe.edgeSet} {v : V}
    (hv₁ : v ∈ Sym2.map M.hom (e₁ : Sym2 M.verts))
    (hv₂ : v ∈ Sym2.map M.hom (e₂ : Sym2 M.verts)) : e₁ = e₂ := by
  rcases e₁ with ⟨e₁, he₁⟩
  rcases e₂ with ⟨e₂, he₂⟩
  induction e₁ using Sym2.ind with | _ a₁ b₁ =>
  induction e₂ using Sym2.ind with | _ a₂ b₂ =>
  have h1 : M.Adj a₁.val b₁.val := he₁
  have h2 : M.Adj a₂.val b₂.val := he₂
  simp only [Sym2.map_mk, Sym2.mem_iff] at hv₁ hv₂
  rcases hv₁ with rfl | rfl <;> rcases hv₂ with h | h
  · obtain rfl : a₁ = a₂ := Subtype.ext h
    obtain rfl : b₁ = b₂ := Subtype.ext (hM.eq_of_adj_left h1 h2)
    rfl
  · obtain rfl : a₁ = b₂ := Subtype.ext h
    obtain rfl : b₁ = a₂ := Subtype.ext (hM.eq_of_adj_left h1 h2.symm)
    exact Subtype.ext Sym2.eq_swap
  · obtain rfl : b₁ = a₂ := Subtype.ext h
    obtain rfl : a₁ = b₂ := Subtype.ext (hM.eq_of_adj_left h1.symm h2)
    exact Subtype.ext Sym2.eq_swap
  · obtain rfl : b₁ = b₂ := Subtype.ext h
    obtain rfl : a₁ = a₂ := Subtype.ext (hM.eq_of_adj_right h1 h2)
    rfl

/-- Containment of the `k`-edge matching graph `cliqueUnion (fun _ : Fin k ↦ 2)` in `G` is
equivalent to the existence of a finite-vertex subgraph `M` of `G` with `M.IsMatching` and
`k` edges. -/
theorem cliqueUnion_two_isContained_iff_exists_isMatching {V : Type*} {G : SimpleGraph V}
    {k : ℕ} :
    cliqueUnion (fun _ : Fin k ↦ 2) ⊑ G ↔
      ∃ M : G.Subgraph, M.IsMatching ∧ M.verts.Finite ∧ M.coe.edgeSet.ncard = k := by
  classical
  constructor
  · intro h
    rcases cliqueUnion_two_isContained_iff.mp h with ⟨f, g, hf, hg, hfg, hadj⟩
    let M : G.Subgraph :=
      { verts := Set.range f ∪ Set.range g
        Adj := fun u v ↦ ∃ i : Fin k, (u = f i ∧ v = g i) ∨ (u = g i ∧ v = f i)
        adj_sub := by
          rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact hadj i
          · exact (hadj i).symm
        edge_vert := by
          rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact Or.inl ⟨i, rfl⟩
          · exact Or.inr ⟨i, rfl⟩
        symm := ⟨by
          rintro u v ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
          · exact ⟨i, Or.inr ⟨rfl, rfl⟩⟩
          · exact ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩ }
    have hM_match : M.IsMatching := by
      intro v hv
      rcases hv with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · refine ⟨g i, ⟨i, Or.inl ⟨rfl, rfl⟩⟩, ?_⟩
        rintro w ⟨j, ⟨hfi, rfl⟩ | ⟨hfg', -⟩⟩
        · rw [hf hfi]
        · exact absurd hfg' (hfg i j)
      · refine ⟨f i, ⟨i, Or.inr ⟨rfl, rfl⟩⟩, ?_⟩
        rintro w ⟨j, ⟨hgf, -⟩ | ⟨hgi, rfl⟩⟩
        · exact absurd hgf.symm (hfg j i)
        · rw [hg hgi]
    have hM_fin : M.verts.Finite := (Set.finite_range f).union (Set.finite_range g)
    let ψ : Fin k → M.coe.edgeSet := fun i ↦
      ⟨s(⟨f i, Or.inl ⟨i, rfl⟩⟩, ⟨g i, Or.inr ⟨i, rfl⟩⟩), ⟨i, Or.inl ⟨rfl, rfl⟩⟩⟩
    have hψ_bij : Function.Bijective ψ := by
      refine ⟨fun i j hij ↦ ?_, fun ⟨e, he⟩ ↦ ?_⟩
      · have hval : s(f i, g i) = s(f j, g j) :=
          congrArg (Sym2.map Subtype.val ∘ Subtype.val) hij
        rw [Sym2.eq_iff] at hval
        rcases hval with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact hf h1
        · exact absurd h1 (hfg i j)
      · induction e using Sym2.ind with | _ u v =>
        rcases he with ⟨i, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
        · refine ⟨i, Subtype.ext ?_⟩
          have hu' : (⟨f i, Or.inl ⟨i, rfl⟩⟩ : M.verts) = u := Subtype.ext hu.symm
          have hv' : (⟨g i, Or.inr ⟨i, rfl⟩⟩ : M.verts) = v := Subtype.ext hv.symm
          exact congrArg₂ (fun x y ↦ s(x, y)) hu' hv'
        · refine ⟨i, Subtype.ext ?_⟩
          have hu' : (⟨g i, Or.inr ⟨i, rfl⟩⟩ : M.verts) = u := Subtype.ext hu.symm
          have hv' : (⟨f i, Or.inl ⟨i, rfl⟩⟩ : M.verts) = v := Subtype.ext hv.symm
          exact (congrArg₂ (fun x y ↦ s(x, y)) hv' hu').trans Sym2.eq_swap
    have hcard : M.coe.edgeSet.ncard = k := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_fin k]
      exact (Nat.card_congr (Equiv.ofBijective ψ hψ_bij)).symm
    exact ⟨M, hM_match, hM_fin, hcard⟩
  · rintro ⟨M, hM, hfin, hcard⟩
    have _ : Finite M.verts := hfin.to_subtype
    have _ : Fintype M.coe.edgeSet := Fintype.ofFinite _
    let E : Finset G.edgeSet := Finset.univ.image M.hom.mapEdgeSet
    have hE_card : E.card = k := by
      have hinj := Hom.mapEdgeSet.injective M.hom Subgraph.hom_injective
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card,
        Nat.card_coe_set_eq, hcard]
    have hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∀ v : V,
        v ∈ (e₁ : Sym2 V) → v ∈ (e₂ : Sym2 V) → e₁ = e₂ := by
      intro e₁ he₁ e₂ he₂ v hv₁ hv₂
      rcases Finset.mem_image.mp he₁ with ⟨a₁, -, rfl⟩
      rcases Finset.mem_image.mp he₂ with ⟨a₂, -, rfl⟩
      exact congrArg M.hom.mapEdgeSet (isMatching_edge_eq_of_mem hM hv₁ hv₂)
    have hres := cliqueUnion_two_isContained_of_edgeSet_disjoint hdisj
    rwa [hE_card] at hres

/-- Every `Subgraph.IsMatching` of a finite simple graph has at most `G.matchingNumber` edges. -/
theorem Subgraph.IsMatching.ncard_coe_edgeSet_le_matchingNumber {V : Type*} [Finite V]
    {G : SimpleGraph V} {M : G.Subgraph} (hM : M.IsMatching) :
    M.coe.edgeSet.ncard ≤ G.matchingNumber :=
  le_matchingNumber_iff.mpr <|
    cliqueUnion_two_isContained_iff_exists_isMatching.mpr ⟨M, hM, Set.toFinite _, rfl⟩

end MatchingNumber

/-! ### 2. Weak Duality and König's Theorem for Finite Bipartite Simple Graphs -/

section KonigDuality

/-- **Weak duality between matching number and vertex cover number.** For every finite simple
graph `G`, `(G.matchingNumber : ℕ∞) ≤ G.vertexCoverNum`. -/
theorem matchingNumber_le_vertexCoverNum {V : Type*} [Finite V] (G : SimpleGraph V) :
    (G.matchingNumber : ℕ∞) ≤ G.vertexCoverNum := by
  classical
  obtain ⟨C, hCenc, hCcov⟩ := G.vertexCoverNum_exists
  rw [← hCenc, ← (Set.toFinite C).cast_ncard_eq, Nat.cast_le]
  rcases cliqueUnion_two_isContained_iff.mp (cliqueUnion_two_isContained_matchingNumber G) with
    ⟨f, g, hf, hg, hfg, hadj⟩
  let h : Fin G.matchingNumber → C := fun i ↦
    if hfi : f i ∈ C then ⟨f i, hfi⟩
    else ⟨g i, (hCcov (hadj i)).resolve_left hfi⟩
  have hinj : Function.Injective h := by
    intro i j hij
    have hval : (h i).val = (h j).val := congrArg Subtype.val hij
    dsimp only [h] at hval
    by_cases hfi : f i ∈ C <;> by_cases hfj : f j ∈ C
    · simp only [hfi, hfj, ↓reduceDIte] at hval
      exact hf hval
    · simp only [hfi, hfj, ↓reduceDIte] at hval
      exact absurd hval (hfg i j)
    · simp only [hfi, hfj, ↓reduceDIte] at hval
      exact absurd hval.symm (hfg j i)
    · simp only [hfi, hfj, ↓reduceDIte] at hval
      exact hg hval
  have hle := Nat.card_le_card_of_injective h hinj
  simpa [Nat.card_coe_set_eq] using hle

/-- **König's matching–vertex cover theorem for finite bipartite simple graphs.** If `G` is a
finite bipartite simple graph, then `(G.matchingNumber : ℕ∞) = G.vertexCoverNum`. -/
theorem IsBipartite.matchingNumber_eq_vertexCoverNum {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsBipartite) : (G.matchingNumber : ℕ∞) = G.vertexCoverNum := by
  classical
  refine le_antisymm (matchingNumber_le_vertexCoverNum G) ?_
  let H := Graph.ofSimpleGraph G
  obtain ⟨L, R, hLR⟩ := hG.exists_isBipartition_ofSimpleGraph
  obtain ⟨M, hM, hM_card⟩ := hLR.exists_isMatching_card_eq_vertexCoverNum
  let E : Finset G.edgeSet := M.image fun e ↦ ⟨e.val, (Graph.edgeSet_ofSimpleGraph G ▸ e.property)⟩
  have hE_card : E.card = M.card := Finset.card_image_of_injective M fun e₁ e₂ heq ↦
    Subtype.ext (congrArg Subtype.val heq)
  have hdisj : ∀ e₁ ∈ E, ∀ e₂ ∈ E, ∀ v : V,
      v ∈ (e₁ : Sym2 V) → v ∈ (e₂ : Sym2 V) → e₁ = e₂ := by
    intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    rcases Finset.mem_image.mp he₁ with ⟨a₁, ha₁, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨a₂, ha₂, rfl⟩
    have hinc : ∀ (a : H.edgeSet), v ∈ (a : Sym2 V) → H.Inc a.val v := by
      intro a hv
      have ha_mem : a.val ∈ G.edgeSet := Graph.edgeSet_ofSimpleGraph G ▸ a.property
      rw [← Sym2.other_spec hv] at ha_mem
      refine ⟨Sym2.Mem.other hv, ?_⟩
      simpa [H, Graph.ofSimpleGraph_isLink, Sym2.other_spec hv] using ha_mem
    exact Subtype.ext (congrArg Subtype.val (hM.eq_of_inc ha₁ ha₂ (hinc a₁ hv₁) (hinc a₂ hv₂)))
  have hle : M.card ≤ G.matchingNumber := by
    rw [← hE_card]
    exact le_matchingNumber_iff.mpr (cliqueUnion_two_isContained_of_edgeSet_disjoint hdisj)
  have hcov_eq : H.toSimpleGraph.vertexCoverNum = G.vertexCoverNum :=
    vertexCoverNum_congr (Graph.toSimpleGraphOfSimpleGraphIso G)
  rw [← hcov_eq, ← hM_card, Nat.cast_le]
  exact hle

/-- Dual vertex-cover corollary of König's theorem: if a finite bipartite graph `G` contains no
`t`-edge matching, then `G` admits a vertex cover of cardinality strictly less than `t`. -/
theorem IsBipartite.exists_isVertexCover_card_lt_of_not_cliqueUnion_two {V : Type*} [Finite V]
    {G : SimpleGraph V} (hG : G.IsBipartite) {t : ℕ}
    (hnot : ¬ cliqueUnion (fun _ : Fin t ↦ 2) ⊑ G) :
    ∃ S : Finset V, G.IsVertexCover (S : Set V) ∧ S.card < t := by
  classical
  cases nonempty_fintype V
  have hlt : G.matchingNumber < t := matchingNumber_lt_iff.mpr hnot
  obtain ⟨C, hCenc, hCcov⟩ := G.vertexCoverNum_exists
  rw [← hG.matchingNumber_eq_vertexCoverNum] at hCenc
  refine ⟨C.toFinset, by simpa using hCcov, ?_⟩
  have hcard : (C.toFinset.card : ℕ∞) = (G.matchingNumber : ℕ∞) := by
    rw [← Set.encard_coe_eq_coe_finsetCard, Set.coe_toFinset]
    exact hCenc
  rw [Nat.cast_inj] at hcard
  omega

end KonigDuality

/-! ### 3. Vizing Edge-Count Bound and Degree-One Structure -/

section VizingAndDegreeOne

/-- **Vizing matching-number edge bound (bounded-degree form).** If every vertex of a finite
simple graph `G` has degree at most `d`, then `#G.edgeFinset ≤ (d + 1) * G.matchingNumber`. -/
theorem card_edgeFinset_le_add_one_mul_matchingNumber_of_forall_degree_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d) :
    #G.edgeFinset ≤ (d + 1) * G.matchingNumber := by
  classical
  obtain ⟨c, hc⟩ := colorable_lineGraph_iff_exists_isProperEdgeColoring.mp
    (G.colorable_lineGraph_add_one_of_forall_degree_le d hdeg)
  let E : Fin (d + 1) → Finset G.edgeSet := fun a ↦ Finset.univ.filter fun e ↦ c e = a
  have hsum : #G.edgeFinset = ∑ a : Fin (d + 1), (E a).card := by
    rw [← card_edgeSet, ← Finset.card_univ]
    dsimp only [E]
    convert Finset.card_eq_sum_card_fiberwise (f := c) (s := (Finset.univ : Finset G.edgeSet))
      (t := Finset.univ) fun _ _ ↦ Finset.mem_univ _
  have hclass : ∀ a : Fin (d + 1), (E a).card ≤ G.matchingNumber := fun a ↦ by
    refine le_matchingNumber_iff.mpr (cliqueUnion_two_isContained_of_edgeSet_disjoint ?_)
    intro e₁ he₁ e₂ he₂ v hv₁ hv₂
    by_contra hne
    have hadj : G.lineGraph.Adj e₁ e₂ := lineGraph_adj_iff_exists.mpr ⟨hne, v, hv₁, hv₂⟩
    have hc1 := (Finset.mem_filter.mp he₁).2
    have hc2 := (Finset.mem_filter.mp he₂).2
    exact hc hadj (hc1.trans hc2.symm)
  calc
    #G.edgeFinset = ∑ a : Fin (d + 1), (E a).card := hsum
    _ ≤ ∑ _a : Fin (d + 1), G.matchingNumber := Finset.sum_le_sum fun a _ ↦ hclass a
    _ = (d + 1) * G.matchingNumber := by simp

/-- **Vizing matching-number edge bound.** For every finite simple graph `G`,
`#G.edgeFinset ≤ (G.maxDegree + 1) * G.matchingNumber`. -/
theorem card_edgeFinset_le_maxDegree_add_one_mul_matchingNumber {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    #G.edgeFinset ≤ (G.maxDegree + 1) * G.matchingNumber :=
  card_edgeFinset_le_add_one_mul_matchingNumber_of_forall_degree_le G G.degree_le_maxDegree

private lemma exists_iso_cliqueUnion_two_of_deg_one_aux {V : Type*} [Finite V]
    {G : SimpleGraph V} (hsupp : G.support = Set.univ)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 1) :
    Nonempty (G ≃g cliqueUnion (fun _ : Fin G.edgeSet.ncard ↦ 2)) := by
  classical
  cases nonempty_fintype V
  have huniq : ∀ v : V, ∃! w : V, G.Adj v w := fun v ↦ by
    have hv : v ∈ G.support := hsupp ▸ Set.mem_univ v
    obtain ⟨w, hvw⟩ := G.mem_support.mp hv
    refine ⟨w, hvw, fun w' hvw' ↦ ?_⟩
    exact (Set.ncard_le_one (Set.toFinite _)).mp (hdeg v) w' hvw' w hvw
  let e : Fin G.edgeSet.ncard ≃ G.edgeSet :=
    (Fintype.equivFinOfCardEq (by simp [← Nat.card_coe_set_eq])).symm
  let ψ : (Σ _ : Fin G.edgeSet.ncard, Fin 2) → V := fun x ↦
    if x.2 = 0 then (Quot.out (e x.1).val).1 else (Quot.out (e x.1).val).2
  have hψ_adj_pair : ∀ i : Fin G.edgeSet.ncard, G.Adj (ψ ⟨i, 0⟩) (ψ ⟨i, 1⟩) := fun i ↦ by
    dsimp only [ψ]
    change s((Quot.out (e i).val).1, (Quot.out (e i).val).2) ∈ G.edgeSet
    rw [Sym2.mk_fst_out_snd_out]
    exact (e i).property
  have hψ_mem : ∀ x : Σ _ : Fin G.edgeSet.ncard, Fin 2, ψ x ∈ ((e x.1).val : Sym2 V) := by
    rintro ⟨i, b⟩
    fin_cases b
    · exact Sym2.out_fst_mem _
    · exact Sym2.out_snd_mem _
  have hψ_other : ∀ i b, G.Adj (ψ ⟨i, b⟩) (ψ ⟨i, 1 - b⟩) := fun i b ↦ by
    fin_cases b
    · exact hψ_adj_pair i
    · exact (hψ_adj_pair i).symm
  have hψ_inj : Function.Injective ψ := by
    rintro ⟨i, a⟩ ⟨j, b⟩ hEq
    have hadj_i : G.Adj (ψ ⟨i, a⟩) (ψ ⟨i, 1 - a⟩) := hψ_other i a
    have hadj_j : G.Adj (ψ ⟨i, a⟩) (ψ ⟨j, 1 - b⟩) := hEq ▸ hψ_other j b
    have hmate : ψ ⟨i, 1 - a⟩ = ψ ⟨j, 1 - b⟩ :=
      (huniq (ψ ⟨i, a⟩)).unique hadj_i hadj_j
    have hset_i : ((e i).val : Sym2 V) = s(ψ ⟨i, a⟩, ψ ⟨i, 1 - a⟩) := by
      fin_cases a
      · exact (Sym2.mk_fst_out_snd_out _).symm
      · exact (Sym2.mk_fst_out_snd_out _).symm.trans Sym2.eq_swap
    have hset_j : ((e j).val : Sym2 V) = s(ψ ⟨j, b⟩, ψ ⟨j, 1 - b⟩) := by
      fin_cases b
      · exact (Sym2.mk_fst_out_snd_out _).symm
      · exact (Sym2.mk_fst_out_snd_out _).symm.trans Sym2.eq_swap
    have he_eq : e i = e j := Subtype.ext (by rw [hset_i, hset_j, hEq, hmate])
    have hij : i = j := e.injective he_eq
    subst hij
    fin_cases a <;> fin_cases b
    · rfl
    · exact absurd hEq (G.ne_of_adj (hψ_adj_pair i))
    · exact absurd hEq.symm (G.ne_of_adj (hψ_adj_pair i))
    · rfl
  have hψ_surj : Function.Surjective ψ := fun v ↦ by
    obtain ⟨w, hvw, -⟩ := huniq v
    let i : Fin G.edgeSet.ncard := e.symm ⟨s(v, w), hvw⟩
    have hv_mem : v ∈ ((e i).val : Sym2 V) := by
      change v ∈ (e (e.symm ⟨s(v, w), hvw⟩)).val
      rw [e.apply_symm_apply]
      exact Sym2.mem_mk_left v w
    rw [← Sym2.mk_fst_out_snd_out (e i).val, Sym2.mem_iff] at hv_mem
    rcases hv_mem with h | h
    · exact ⟨⟨i, 0⟩, h.symm⟩
    · exact ⟨⟨i, 1⟩, h.symm⟩
  have hψ_rel : ∀ x y, (cliqueUnion (fun _ : Fin G.edgeSet.ncard ↦ 2)).Adj x y ↔
      G.Adj (ψ x) (ψ y) := by
    rintro ⟨i, a⟩ ⟨j, b⟩
    constructor
    · intro h
      rcases cliqueUnion_adj.mp h with ⟨hne, rfl⟩
      fin_cases a <;> fin_cases b
      · exact absurd rfl hne
      · exact hψ_adj_pair i
      · exact (hψ_adj_pair i).symm
      · exact absurd rfl hne
    · intro hadj
      have hmate : ψ ⟨j, b⟩ = ψ ⟨i, 1 - a⟩ :=
        (huniq (ψ ⟨i, a⟩)).unique hadj (hψ_other i a)
      have hy_eq : (⟨j, b⟩ : Σ _ : Fin G.edgeSet.ncard, Fin 2) = ⟨i, 1 - a⟩ := hψ_inj hmate
      rw [hy_eq, cliqueUnion_adj_mk_self]
      fin_cases a <;> decide
  let iso : cliqueUnion (fun _ : Fin G.edgeSet.ncard ↦ 2) ≃g G :=
    { toEquiv := Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩
      map_rel_iff' := fun {x y} ↦ (hψ_rel x y).symm }
  exact ⟨iso.symm⟩

/-- **Structure of isolate-free graphs with maximum degree at most `1`.** Any finite graph `G`
with full support (`G.support = Set.univ`) and all degrees at most `1` is isomorphic to
`cliqueUnion (fun _ : Fin G.matchingNumber ↦ 2)`. -/
theorem exists_iso_cliqueUnion_two_of_forall_degree_le_one_of_support_univ {V : Type*} [Finite V]
    {G : SimpleGraph V} (hsupp : G.support = Set.univ)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 1) :
    Nonempty (G ≃g cliqueUnion (fun _ : Fin G.matchingNumber ↦ 2)) := by
  obtain ⟨iso⟩ := exists_iso_cliqueUnion_two_of_deg_one_aux hsupp hdeg
  have hmatch : G.matchingNumber = G.edgeSet.ncard := by
    rw [iso.matchingNumber_eq, matchingNumber_cliqueUnion_two]
  rw [hmatch]
  exact ⟨iso⟩

/-- Any finite graph `G` with `G.support = Set.univ` and all degrees at most `1` satisfies
`2 * G.matchingNumber = Nat.card V`. -/
theorem two_mul_matchingNumber_eq_card_of_forall_degree_le_one_of_support_univ {V : Type*}
    [Finite V] {G : SimpleGraph V} (hsupp : G.support = Set.univ)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 1) :
    2 * G.matchingNumber = Nat.card V := by
  obtain ⟨e⟩ := exists_iso_cliqueUnion_two_of_forall_degree_le_one_of_support_univ hsupp hdeg
  cases nonempty_fintype V
  rw [Nat.card_eq_fintype_card, Fintype.card_congr e.toEquiv, card_cliqueUnion_verts]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  omega

/-- Any finite graph `G` with `G.support = Set.univ` and all degrees at most `1` satisfies
`G.edgeSet.ncard = G.matchingNumber`. -/
theorem ncard_edgeSet_eq_matchingNumber_of_forall_degree_le_one_of_support_univ {V : Type*}
    [Finite V] {G : SimpleGraph V} (hsupp : G.support = Set.univ)
    (hdeg : ∀ v, (G.neighborSet v).ncard ≤ 1) :
    G.edgeSet.ncard = G.matchingNumber := by
  obtain ⟨iso⟩ := exists_iso_cliqueUnion_two_of_deg_one_aux hsupp hdeg
  rw [iso.matchingNumber_eq, matchingNumber_cliqueUnion_two]

/-- Any finite graph `G` (`[Fintype V] [DecidableRel G.Adj]`) with `G.support = Set.univ` and
`∀ v, G.degree v ≤ 1` satisfies `#G.edgeFinset = G.matchingNumber`. -/
theorem card_edgeFinset_eq_matchingNumber_of_forall_degree_le_one_of_support_univ {V : Type*}
    [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] (hsupp : G.support = Set.univ)
    (hdeg : ∀ v, G.degree v ≤ 1) :
    #G.edgeFinset = G.matchingNumber := by
  have hdeg' : ∀ v, (G.neighborSet v).ncard ≤ 1 := fun v ↦ by
    simpa [ncard_neighborSet] using hdeg v
  rw [← Set.ncard_coe_finset, coe_edgeFinset]
  exact ncard_edgeSet_eq_matchingNumber_of_forall_degree_le_one_of_support_univ hsupp hdeg'

end VizingAndDegreeOne

/-! ### 4. Isolate-Free Support Invariance Helpers -/

section SupportInvariance

/-- Restricting a simple graph `G` to its support `G.support` preserves edge-set cardinality
(`Set.ncard`). -/
theorem ncard_edgeSet_induce_support {V : Type*} (G : SimpleGraph V) :
    (G.induce G.support).edgeSet.ncard = G.edgeSet.ncard := by
  let f : (G.induce G.support).edgeSet → G.edgeSet := (Embedding.induce G.support).mapEdgeSet
  have hbij : Function.Bijective f := by
    refine ⟨(Embedding.induce G.support).mapEdgeSet.injective, fun ⟨e, he⟩ ↦ ?_⟩
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := he
    exact ⟨⟨s(⟨u, huv.mem_support_left⟩, ⟨v, huv.mem_support_right⟩), huv⟩, rfl⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective f hbij)

/-- Decidability-agnostic version of Mathlib's `SimpleGraph.card_edgeFinset_induce_support`. -/
theorem card_edgeFinset_induce_support_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (G.induce G.support).Adj] :
    #(G.induce G.support).edgeFinset = #G.edgeFinset := by
  classical
  convert G.card_edgeFinset_induce_support

/-- Every vertex of `G.induce G.support` is non-isolated: `(G.induce G.support).support = .univ`.
-/
theorem support_induce_support_eq_univ {V : Type*} (G : SimpleGraph V) :
    (G.induce G.support).support = Set.univ :=
  Set.eq_univ_iff_forall.mpr fun ⟨_, w, hvw⟩ ↦ ⟨⟨w, hvw.symm.mem_support_left⟩, hvw⟩

/-- Every simple graph `G` decomposes up to isomorphism as the disjoint sum of `G.induce G.support`
and the edgeless graph on its isolated vertices `V \ G.support`. -/
theorem iso_induce_support_sum_bot {V : Type*} (G : SimpleGraph V) :
    Nonempty (G ≃g (G.induce G.support) ⊕g (⊥ : SimpleGraph {v : V // v ∉ G.support})) := by
  classical
  let toFun : V → G.support ⊕ {v : V // v ∉ G.support} := fun v ↦
    if hv : v ∈ G.support then .inl ⟨v, hv⟩ else .inr ⟨v, hv⟩
  let invFun : G.support ⊕ {v : V // v ∉ G.support} → V
    | .inl u => u.val
    | .inr u => u.val
  have hleft : Function.LeftInverse invFun toFun := fun v ↦ by
    dsimp only [toFun, invFun]
    split_ifs <;> rfl
  have hright : Function.RightInverse invFun toFun := by
    rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    · simp [toFun, invFun, hu]
    · simp [toFun, invFun, hu]
  refine ⟨⟨⟨toFun, invFun, hleft, hright⟩, ?_⟩⟩
  intro u v
  dsimp only [Equiv.coe_fn_mk, toFun]
  by_cases hu : u ∈ G.support <;> by_cases hv : v ∈ G.support
  · simp [hu, hv]
  · simp only [hu, hv, ↓reduceDIte, sum_adj, false_iff]
    exact fun huv ↦ hv huv.mem_support_right
  · simp only [hu, hv, ↓reduceDIte, sum_adj, false_iff]
    exact fun huv ↦ hu huv.mem_support_left
  · simp only [hu, hv, ↓reduceDIte, sum_adj_inr, bot_adj, false_iff]
    exact fun huv ↦ hu huv.mem_support_left

/-- Restricting a simple graph to its support preserves `SimpleGraph.matchingNumber`. -/
theorem matchingNumber_induce_support {V : Type*} (G : SimpleGraph V) :
    (G.induce G.support).matchingNumber = G.matchingNumber := by
  rw [matchingNumber_def, matchingNumber_def]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, cliqueUnion_two_isContained_iff]
  constructor
  · rintro ⟨f, g, hf, hg, hfg, hadj⟩
    exact ⟨fun i ↦ (f i).val, fun i ↦ (g i).val, fun i j h ↦ hf (Subtype.ext h),
      fun i j h ↦ hg (Subtype.ext h), fun i j h ↦ hfg i j (Subtype.ext h), hadj⟩
  · rintro ⟨f, g, hf, hg, hfg, hadj⟩
    exact ⟨fun i ↦ ⟨f i, (hadj i).mem_support_left⟩, fun i ↦ ⟨g i, (hadj i).mem_support_right⟩,
      fun i j h ↦ hf (congrArg Subtype.val h), fun i j h ↦ hg (congrArg Subtype.val h),
      fun i j h ↦ hfg i j (congrArg Subtype.val h), hadj⟩

/-- Restricting a finite simple graph `G` to `G.support` preserves `SimpleGraph.maxDegree`. -/
theorem maxDegree_induce_support_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel (G.induce G.support).Adj] :
    (G.induce G.support).maxDegree = G.maxDegree := by
  classical
  convert G.maxDegree_induce_of_support_subset (s := G.support) subset_rfl

/-- Every vertex in `G.support` contributes at least `1` to the degree sum, so
`Nat.card G.support ≤ 2 * G.edgeSet.ncard` for every finite simple graph `G`. -/
theorem card_support_le_two_mul_ncard_edgeSet {V : Type*} [Finite V] (G : SimpleGraph V) :
    Nat.card G.support ≤ 2 * G.edgeSet.ncard := by
  classical
  cases nonempty_fintype V
  have h1 : Nat.card G.support = (G.support.toFinset).card := by
    rw [Nat.card_coe_set_eq, Set.ncard_eq_toFinset_card']
  have hle : (G.support.toFinset).card ≤ ∑ v ∈ G.support.toFinset, G.degree v := by
    calc
      (G.support.toFinset).card = ∑ _v ∈ G.support.toFinset, 1 := by simp
      _ ≤ ∑ v ∈ G.support.toFinset, G.degree v := Finset.sum_le_sum fun v hv ↦
          (G.degree_pos_iff_mem_support v).mpr (Set.mem_toFinset.mp hv)
  have hsum : ∑ v ∈ G.support.toFinset, G.degree v = 2 * #G.edgeFinset := by
    simpa [Set.coe_toFinset] using G.sum_degrees_support_eq_twice_card_edges
  rw [h1, ← coe_edgeFinset, Set.ncard_coe_finset]
  omega

end SupportInvariance

/-! ### 5. Nontrivial Witnesses and Bipartite Separation -/

section Witnesses

/-- The complete graph `K_3` has matching number `1`. -/
theorem matchingNumber_completeGraph_fin3 : (⊤ : SimpleGraph (Fin 3)).matchingNumber = 1 := by
  refine le_antisymm ?_ (matchingNumber_pos_iff.mpr (ne_bot_iff_exists_adj.mpr ⟨0, 1, by decide⟩))
  have h := matchingNumber_le_card_div_two (⊤ : SimpleGraph (Fin 3))
  rw [Nat.card_fin] at h
  omega

/-- Separation witness on the non-bipartite graph `K_3`: `ν(K_3) = 1 < 2 = τ(K_3)` and
`¬ K_3.IsBipartite`. -/
theorem matchingNumber_lt_vertexCoverNum_completeGraph_fin3 :
    ((⊤ : SimpleGraph (Fin 3)).matchingNumber : ℕ∞) < (⊤ : SimpleGraph (Fin 3)).vertexCoverNum ∧
      (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 ∧
      ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
  have hτ : (⊤ : SimpleGraph (Fin 3)).vertexCoverNum = 2 := by
    rw [← completeGraph_eq_top, vertexCoverNum_top]
    simp
    rfl
  have hnb : ¬ (⊤ : SimpleGraph (Fin 3)).IsBipartite := by
    intro ⟨c⟩
    have h01 : c 0 ≠ c 1 := c.valid (by decide)
    have h02 : c 0 ≠ c 2 := c.valid (by decide)
    have h12 : c 1 ≠ c 2 := c.valid (by decide)
    have hcard := Fintype.card_le_of_injective c fun a b hab ↦ by
      fin_cases a <;> fin_cases b
      · rfl
      · exact False.elim (h01 hab)
      · exact False.elim (h02 hab)
      · exact False.elim (h01 hab.symm)
      · rfl
      · exact False.elim (h12 hab)
      · exact False.elim (h02 hab.symm)
      · exact False.elim (h12 hab.symm)
      · rfl
    simp at hcard
  refine ⟨?_, hτ, hnb⟩
  rw [matchingNumber_completeGraph_fin3, hτ]
  exact_mod_cast (by decide : 1 < 2)

/-- The `4`-vertex path graph `P_4` has matching number `2`. -/
theorem matchingNumber_pathGraph_four : (pathGraph 4).matchingNumber = 2 := by
  refine le_antisymm ?_ ?_
  · have h := matchingNumber_le_card_div_two (pathGraph 4)
    rw [Nat.card_fin] at h
    omega
  · rw [le_matchingNumber_iff, cliqueUnion_two_isContained_iff]
    let f : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 0 else 2
    let g : Fin 2 → Fin 4 := fun i ↦ if i = 0 then 1 else 3
    refine ⟨f, g, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [g]
    · intro i j
      fin_cases i <;> fin_cases j <;> decide
    · intro i
      fin_cases i <;> decide

/-- König equality witness on the bipartite graph `P_4`: `(pathGraph 4).IsBipartite` and
`ν(P_4) = τ(P_4) = 2`. -/
theorem matchingNumber_eq_vertexCoverNum_pathGraph_four :
    (pathGraph 4).IsBipartite ∧
      ((pathGraph 4).matchingNumber : ℕ∞) = (pathGraph 4).vertexCoverNum ∧
      (pathGraph 4).vertexCoverNum = 2 := by
  have hbip : (pathGraph 4).IsBipartite := by
    refine ⟨Coloring.mk (fun v : Fin 4 ↦ ⟨v.val % 2, Nat.mod_lt _ (by decide)⟩) ?_⟩
    intro u v huv
    rw [pathGraph_adj] at huv
    intro heq
    have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
    omega
  have heq := hbip.matchingNumber_eq_vertexCoverNum
  refine ⟨hbip, heq, ?_⟩
  rw [← heq, matchingNumber_pathGraph_four]
  rfl

end Witnesses

end SimpleGraph
