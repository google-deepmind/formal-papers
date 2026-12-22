module

public import PaperLib.Combinatorics.Hypergraph.Factorization

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Pair-Overlap Invariants and Canonical Uniform One-Factorizations of $K_6^3$ and $K_9^3$

This module extends `TauCeti.UniformHypergraph` with the pair-overlap invariant between two
`k`-uniform hypergraphs, proves the Davies–Maenhaut–Mitchell pair-overlap theorem for uniform
`1`-factorizations ($\mathrm{U1F}$) of the complete `3`-uniform hypergraph $K_n^3$ ($n \ge 6$), and
classifies all edge-disjoint pairs of `1`-factors on $6$ vertices and all overlap-$2$ edge-disjoint
pairs of `1`-factors on $9$ vertices up to isomorphism.

## Main declarations

- `TauCeti.UniformHypergraph.repeatedPairs`, `repeatedPairs_def`, `mem_repeatedPairs_iff`,
  `repeatedPairs_comm`.
- `TauCeti.UniformHypergraph.pairOverlapNum`, `pairOverlapNum_def`, `pairOverlapNum_comm`,
  `pairOverlapNum_mapEquiv`, `mem_repeatedPairs_iff_two_le_codegree_union`,
  `pairOverlapNum_eq_of_union_iso`.
- `TauCeti.UniformHypergraph.pairOverlapNum_eq_two_of_isUniformOneFactorization`,
  `not_isUniformOneFactorization_of_pairOverlapNum_ne_two`.
- `TauCeti.UniformHypergraph.canonicalSixFactorOne`, `canonicalSixFactorTwo`,
  `isConnected_union_and_isIso_canonicalSix_of_card_eq_six`,
  `isUniformConnectedOneFactorization_of_card_eq_six`.
- `TauCeti.UniformHypergraph.canonicalNineFactorOne`, `canonicalNineFactorTwo`,
  `isConnected_union_and_isIso_canonicalNine_of_card_eq_nine`,
  `isUniformConnectedOneFactorization_of_card_eq_nine`.
- `TauCeti.UniformHypergraph.exists_pairOverlap_witnesses_fin_nine`.

## References

* Barbara Maenhaut, Jeremy Mitchell, Anna Puskas, *An Infinite Family of Connected
  1-Factorisations of Complete 3-Uniform Hypergraphs*, arXiv:2307.13196 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Finset Function
open scoped Hypergraph TauCeti.UniformHypergraph

namespace TauCeti.UniformHypergraph

/-! ### Repeated pairs and the pair-overlap invariant -/

section PairOverlap

variable {k : ℕ} {V W : Type*}

/-- The finset of `2`-element vertex subsets simultaneously covered by a hyperedge of `F₁` and a
hyperedge of `F₂`. -/
def repeatedPairs [DecidableEq V] (F₁ F₂ : UniformHypergraph k V) : Finset (Finset V) :=
  (F₁.edges.biUnion (·.powersetCard 2)) ∩ (F₂.edges.biUnion (·.powersetCard 2))

/-- Definitional unfolding of `repeatedPairs F₁ F₂`. -/
lemma repeatedPairs_def [DecidableEq V] (F₁ F₂ : UniformHypergraph k V) :
    repeatedPairs F₁ F₂ =
      (F₁.edges.biUnion (·.powersetCard 2)) ∩ (F₂.edges.biUnion (·.powersetCard 2)) := by rfl

/-- Membership characterization of `repeatedPairs F₁ F₂`. -/
@[simp, grind =] lemma mem_repeatedPairs_iff [DecidableEq V]
    {F₁ F₂ : UniformHypergraph k V} {B : Finset V} :
    B ∈ repeatedPairs F₁ F₂ ↔
      #B = 2 ∧ (∃ e₁ ∈ F₁.edges, B ⊆ e₁) ∧ (∃ e₂ ∈ F₂.edges, B ⊆ e₂) := by
  rw [repeatedPairs_def, mem_inter, mem_biUnion, mem_biUnion]
  simp only [mem_powersetCard]
  constructor
  · rintro ⟨⟨e₁, he₁, hB₁, hcard⟩, ⟨e₂, he₂, hB₂, _⟩⟩
    exact ⟨hcard, ⟨e₁, he₁, hB₁⟩, ⟨e₂, he₂, hB₂⟩⟩
  · rintro ⟨hcard, ⟨e₁, he₁, hB₁⟩, ⟨e₂, he₂, hB₂⟩⟩
    exact ⟨⟨e₁, he₁, hB₁, hcard⟩, ⟨e₂, he₂, hB₂, hcard⟩⟩

/-- Symmetry of `repeatedPairs` in its two hypergraph arguments. -/
lemma repeatedPairs_comm [DecidableEq V] (F₁ F₂ : UniformHypergraph k V) :
    repeatedPairs F₁ F₂ = repeatedPairs F₂ F₁ := by
  rw [repeatedPairs_def, repeatedPairs_def, inter_comm]

/-- The *pair-overlap number* `pairOverlapNum F₁ F₂ := #(repeatedPairs F₁ F₂)`, counting `2`-element
subsets covered by both `F₁` and `F₂`. -/
def pairOverlapNum [DecidableEq V] (F₁ F₂ : UniformHypergraph k V) : ℕ :=
  #(repeatedPairs F₁ F₂)

/-- Definitional unfolding of `pairOverlapNum F₁ F₂`. -/
lemma pairOverlapNum_def [DecidableEq V] (F₁ F₂ : UniformHypergraph k V) :
    pairOverlapNum F₁ F₂ = #(repeatedPairs F₁ F₂) := by rfl

/-- Symmetry of `pairOverlapNum` in its two hypergraph arguments. -/
lemma pairOverlapNum_comm [DecidableEq V] (F₁ F₂ : UniformHypergraph k V) :
    pairOverlapNum F₁ F₂ = pairOverlapNum F₂ F₁ := by
  rw [pairOverlapNum_def, pairOverlapNum_def, repeatedPairs_comm]

/-- Pushing forward along a vertex bijection `σ : V ≃ W` preserves `pairOverlapNum`. -/
theorem pairOverlapNum_mapEquiv [DecidableEq V] [DecidableEq W] (σ : V ≃ W)
    (F₁ F₂ : UniformHypergraph k V) :
    pairOverlapNum (F₁.mapEquiv σ) (F₂.mapEquiv σ) = pairOverlapNum F₁ F₂ := by
  rw [pairOverlapNum_def, pairOverlapNum_def]
  symm
  refine card_bij (fun B _ ↦ B.map σ.toEmbedding) ?_ ?_ ?_
  · intro B hB
    rcases mem_repeatedPairs_iff.mp hB with ⟨hcard, ⟨e₁, he₁, hB₁⟩, ⟨e₂, he₂, hB₂⟩⟩
    exact mem_repeatedPairs_iff.mpr ⟨by simpa using hcard,
      ⟨e₁.map σ.toEmbedding, map_mem_mapEquiv_edges_iff.mpr he₁, map_subset_map.mpr hB₁⟩,
      ⟨e₂.map σ.toEmbedding, map_mem_mapEquiv_edges_iff.mpr he₂, map_subset_map.mpr hB₂⟩⟩
  · intro B₁ _ B₂ _ hEq
    exact map_injective σ.toEmbedding hEq
  · intro C hC
    rcases mem_repeatedPairs_iff.mp hC with ⟨hcard, ⟨e₁, he₁, hC₁⟩, ⟨e₂, he₂, hC₂⟩⟩
    refine ⟨C.map σ.symm.toEmbedding, mem_repeatedPairs_iff.mpr ⟨by simpa using hcard,
      ⟨e₁.map σ.symm.toEmbedding, mem_mapEquiv_edges_iff.mp he₁, map_subset_map.mpr hC₁⟩,
      ⟨e₂.map σ.symm.toEmbedding, mem_mapEquiv_edges_iff.mp he₂, map_subset_map.mpr hC₂⟩⟩, ?_⟩
    ext w; simp

private lemma IsOneFactor.codegree_le_one [DecidableEq V] {H F : UniformHypergraph k V}
    (hF : H.IsOneFactor F) {B : Finset V} (hB : B.Nonempty) : F.codegree B ≤ 1 := by
  rw [codegree_def, card_le_one]
  intro e₁ he₁ e₂ he₂
  rcases mem_filter.mp he₁ with ⟨he₁F, hBe₁⟩
  rcases mem_filter.mp he₂ with ⟨he₂F, hBe₂⟩
  rcases hB with ⟨v, hv⟩
  by_contra hne
  exact disjoint_left.mp (hF.disjoint_of_ne he₁F he₂F hne) (hBe₁ hv) (hBe₂ hv)

private lemma codegree_union_of_disjoint [DecidableEq V] {F₁ F₂ : UniformHypergraph k V}
    (hdisj : Disjoint F₁.edges F₂.edges) (B : Finset V) :
    (F₁.union F₂).codegree B = F₁.codegree B + F₂.codegree B := by
  rw [codegree_def, codegree_def, codegree_def, edges_union, filter_union]
  exact card_union_of_disjoint (hdisj.mono (filter_subset _ _) (filter_subset _ _))

/-- For two edge-disjoint `1`-factors `F₁, F₂` of `H`, a vertex subset `B` lies in
`repeatedPairs F₁ F₂` if and only if `#B = 2` and `B` has codegree at least `2` in `F₁.union F₂`. -/
theorem mem_repeatedPairs_iff_two_le_codegree_union [DecidableEq V]
    {H F₁ F₂ : UniformHypergraph k V}
    (hF₁ : H.IsOneFactor F₁) (hF₂ : H.IsOneFactor F₂) (hdisj : Disjoint F₁.edges F₂.edges)
    {B : Finset V} :
    B ∈ repeatedPairs F₁ F₂ ↔ #B = 2 ∧ 2 ≤ (F₁.union F₂).codegree B := by
  rw [mem_repeatedPairs_iff]
  refine and_congr_right fun hcard ↦ ?_
  have hBne : B.Nonempty := card_pos.mp (by omega)
  have hc₁ : F₁.codegree B ≤ 1 := hF₁.codegree_le_one hBne
  have hc₂ : F₂.codegree B ≤ 1 := hF₂.codegree_le_one hBne
  have hsum : (F₁.union F₂).codegree B = F₁.codegree B + F₂.codegree B :=
    codegree_union_of_disjoint hdisj B
  have hpos : ∀ F : UniformHypergraph k V, (∃ e ∈ F.edges, B ⊆ e) ↔ 0 < F.codegree B := fun F ↦ by
    rw [codegree_def, card_pos, Finset.Nonempty]
    simp only [mem_filter]
  rw [hpos F₁, hpos F₂, hsum]; omega

private lemma Iso.codegree_map [DecidableEq V] [DecidableEq W]
    {U₁ : UniformHypergraph k V} {U₂ : UniformHypergraph k W}
    (φ : U₁.Iso U₂) (B : Finset V) :
    U₂.codegree (B.map φ.toEquiv.toEmbedding) = U₁.codegree B := by
  rw [codegree_def, codegree_def]
  symm
  refine card_bij (fun e _ ↦ e.map φ.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro e he
    rcases mem_filter.mp he with ⟨heU, hBe⟩
    exact mem_filter.mpr ⟨φ.map_mem_edges_iff.mpr heU, map_subset_map.mpr hBe⟩
  · intro e₁ _ e₂ _ hEq
    exact map_injective φ.toEquiv.toEmbedding hEq
  · intro f hf
    rcases mem_filter.mp hf with ⟨hfU, hBf⟩
    have hmap : (f.map φ.symm.toEquiv.toEmbedding).map φ.toEquiv.toEmbedding = f := by
      ext w; simp
    refine ⟨f.map φ.symm.toEquiv.toEmbedding, mem_filter.mpr ⟨?_, ?_⟩, hmap⟩
    · exact φ.map_mem_edges_iff.mp (hmap.symm ▸ hfU)
    · rw [← map_subset_map (f := φ.toEquiv.toEmbedding), hmap]; exact hBf

/-- **Isomorphism invariance of `pairOverlapNum`**: if `(F₁, F₂)` and `(G₁, G₂)` are pairs of
edge-disjoint `1`-factors whose unions `F₁.union F₂` and `G₁.union G₂` are isomorphic, then
`pairOverlapNum F₁ F₂ = pairOverlapNum G₁ G₂`. -/
theorem pairOverlapNum_eq_of_union_iso [DecidableEq V] [DecidableEq W]
    {H₁ F₁ F₂ : UniformHypergraph k V} {H₂ G₁ G₂ : UniformHypergraph k W}
    (hF₁ : H₁.IsOneFactor F₁) (hF₂ : H₁.IsOneFactor F₂) (hdisjF : Disjoint F₁.edges F₂.edges)
    (hG₁ : H₂.IsOneFactor G₁) (hG₂ : H₂.IsOneFactor G₂) (hdisjG : Disjoint G₁.edges G₂.edges)
    (hiso : (F₁.union F₂).IsIso (G₁.union G₂)) :
    pairOverlapNum F₁ F₂ = pairOverlapNum G₁ G₂ := by
  rcases isIso_iff.mp hiso with ⟨φ⟩
  rw [pairOverlapNum_def, pairOverlapNum_def]
  refine card_bij (fun B _ ↦ B.map φ.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro B hB
    rcases (mem_repeatedPairs_iff_two_le_codegree_union hF₁ hF₂ hdisjF).mp hB with ⟨hcard, hco⟩
    exact (mem_repeatedPairs_iff_two_le_codegree_union hG₁ hG₂ hdisjG).mpr
      ⟨by simpa using hcard, by rw [φ.codegree_map]; exact hco⟩
  · intro B₁ _ B₂ _ hEq
    exact map_injective φ.toEquiv.toEmbedding hEq
  · intro C hC
    rcases (mem_repeatedPairs_iff_two_le_codegree_union hG₁ hG₂ hdisjG).mp hC with ⟨hcard, hco⟩
    have hmap : (C.map φ.symm.toEquiv.toEmbedding).map φ.toEquiv.toEmbedding = C := by
      ext w; simp
    refine ⟨C.map φ.symm.toEquiv.toEmbedding,
      (mem_repeatedPairs_iff_two_le_codegree_union hF₁ hF₂ hdisjF).mpr ⟨by simpa using hcard, ?_⟩,
      hmap⟩
    rw [← φ.codegree_map, hmap]; exact hco

end PairOverlap

/-! ### Davies–Maenhaut–Mitchell U1F pair-overlap theorem -/

section UniformOneFactorizationOverlap

variable {V : Type*}

private lemma codegree_complete_three_of_card_two [Fintype V] [DecidableEq V]
    {B : Finset V} (hB : #B = 2) :
    #((complete 3 V).edges.filter (B ⊆ ·)) = Fintype.card V - 2 := by
  have hbij : #(univ \ B) = #((complete 3 V).edges.filter (B ⊆ ·)) := by
    refine card_bij (fun v _ ↦ insert v B) ?_ ?_ ?_
    · intro v hv
      have hvnot : v ∉ B := (mem_sdiff.mp hv).2
      refine mem_filter.mpr ⟨mem_edges_complete.mpr ?_, subset_insert v B⟩
      rw [card_insert_of_notMem hvnot, hB]
    · intro v₁ hv₁ v₂ hv₂ hEq
      have hv₁not : v₁ ∉ B := (mem_sdiff.mp hv₁).2
      have hmem : v₁ ∈ insert v₂ B := hEq ▸ mem_insert_self v₁ B
      exact (mem_insert.mp hmem).resolve_right hv₁not
    · intro e he
      rcases mem_filter.mp he with ⟨heC, hBe⟩
      have hcard : #(e \ B) = 1 := by
        rw [card_sdiff_of_subset hBe, mem_edges_complete.mp heC, hB]
      rcases card_eq_one.mp hcard with ⟨v, hv⟩
      have hve : v ∈ e \ B := hv ▸ mem_singleton_self v
      refine ⟨v, mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hve).2⟩, ?_⟩
      rw [← union_singleton, ← hv, Finset.union_comm, sdiff_union_of_subset hBe]
  rw [← hbij, card_sdiff_of_subset (subset_univ B), card_univ, hB]

private lemma card_coveredPairs_of_isOneFactor_three [Fintype V] [DecidableEq V]
    {F : UniformHypergraph 3 V} (hF : (complete 3 V).IsOneFactor F) :
    #(F.edges.biUnion (·.powersetCard 2)) = Fintype.card V := by
  have hpw : (F.edges : Set (Finset V)).PairwiseDisjoint (·.powersetCard 2) := by
    intro e₁ he₁ e₂ he₂ hne
    refine disjoint_left.mpr fun B hB₁ hB₂ ↦ ?_
    rcases mem_powersetCard.mp hB₁ with ⟨hBe₁, hcard⟩
    rcases mem_powersetCard.mp hB₂ with ⟨hBe₂, _⟩
    rcases card_pos.mp (by omega : 0 < #B) with ⟨v, hv⟩
    exact disjoint_left.mp (hF.disjoint_of_ne he₁ he₂ hne) (hBe₁ hv) (hBe₂ hv)
  rw [card_biUnion hpw]
  have hterm : ∀ e ∈ F.edges, #(e.powersetCard 2) = 3 := fun e he ↦ by
    rw [card_powersetCard, F.edge_card e he]; decide
  rw [sum_congr rfl hterm, sum_const, smul_eq_mul, mul_comm, hF.mul_card_edges]

private lemma sum_pairOverlapNum_erase_eq [Fintype V] [DecidableEq V]
    {ℱ : Finset (UniformHypergraph 3 V)}
    (h1f : (complete 3 V).IsOneFactorization ℱ)
    {F₁ : UniformHypergraph 3 V} (hF₁ : F₁ ∈ ℱ) :
    ∑ F₂ ∈ ℱ.erase F₁, pairOverlapNum F₁ F₂ = Fintype.card V * (Fintype.card V - 3) := by
  classical
  have h1f' := isOneFactorization_iff.mp h1f
  have hF₁_of : (complete 3 V).IsOneFactor F₁ := h1f'.1 F₁ hF₁
  let P₁ : Finset (Finset V) := F₁.edges.biUnion (·.powersetCard 2)
  have hterm : ∀ F₂ ∈ ℱ.erase F₁,
      pairOverlapNum F₁ F₂ = ∑ B ∈ P₁, if ∃ e₂ ∈ F₂.edges, B ⊆ e₂ then 1 else 0 := by
    intro F₂ _
    rw [pairOverlapNum_def, ← sum_filter, ← card_eq_sum_ones]
    congr 1; ext B
    simp only [mem_repeatedPairs_iff, mem_filter, P₁, mem_biUnion, mem_powersetCard]
    constructor
    · rintro ⟨hcard, ⟨e₁, he₁, hB₁⟩, h₂⟩
      exact ⟨⟨e₁, he₁, hB₁, hcard⟩, h₂⟩
    · rintro ⟨⟨e₁, he₁, hB₁, hcard⟩, h₂⟩
      exact ⟨hcard, ⟨e₁, he₁, hB₁⟩, h₂⟩
  rw [sum_congr rfl hterm, sum_comm]
  have hBsum : ∀ B ∈ P₁,
      (∑ F₂ ∈ ℱ.erase F₁, if ∃ e₂ ∈ F₂.edges, B ⊆ e₂ then 1 else 0) = Fintype.card V - 3 := by
    intro B hB
    rcases mem_biUnion.mp hB with ⟨e₁, he₁, hBe₁_card⟩
    rcases mem_powersetCard.mp hBe₁_card with ⟨hBe₁, hBcard⟩
    have hBne : B.Nonempty := card_pos.mp (by omega)
    rw [← sum_filter, ← card_eq_sum_ones]
    let EB : Finset (Finset V) := ((complete 3 V).edges.filter (B ⊆ ·)).erase e₁
    have he₁_mem : e₁ ∈ (complete 3 V).edges.filter (B ⊆ ·) :=
      mem_filter.mpr ⟨hF₁_of.edges_subset he₁, hBe₁⟩
    have hcard_EB : #EB = Fintype.card V - 3 := by
      rw [card_erase_of_mem he₁_mem, codegree_complete_three_of_card_two hBcard]
      omega
    rw [← hcard_EB]
    symm
    refine card_bij (fun e he ↦ (h1f.existsUnique_mem e
        (mem_filter.mp (mem_of_mem_erase he)).1).choose) ?_ ?_ ?_
    · intro e he
      rcases mem_erase.mp he with ⟨hne_e₁, he_filt⟩
      rcases mem_filter.mp he_filt with ⟨heC, hBe⟩
      have hspec := (h1f.existsUnique_mem e heC).choose_spec.1
      refine mem_filter.mpr ⟨mem_erase.mpr ⟨?_, hspec.1⟩, ⟨e, hspec.2, hBe⟩⟩
      intro hEq
      have heF₁ : e ∈ F₁.edges := hEq ▸ hspec.2
      rcases hBne with ⟨v, hv⟩
      exact disjoint_left.mp (hF₁_of.disjoint_of_ne heF₁ he₁ hne_e₁) (hBe hv) (hBe₁ hv)
    · intro e ha e' ha' hEq
      rcases mem_filter.mp (mem_of_mem_erase ha) with ⟨heC, hBe⟩
      rcases mem_filter.mp (mem_of_mem_erase ha') with ⟨heC', hBe'⟩
      have hspec := (h1f.existsUnique_mem e heC).choose_spec.1
      have hspec' := (h1f.existsUnique_mem e' heC').choose_spec.1
      have he'_mem : e' ∈ ((h1f.existsUnique_mem e heC).choose).edges := hEq ▸ hspec'.2
      have hF_of := h1f'.1 _ hspec.1
      rcases hBne with ⟨v, hv⟩
      by_contra hne
      exact disjoint_left.mp (hF_of.disjoint_of_ne hspec.2 he'_mem hne) (hBe hv) (hBe' hv)
    · intro F₂ hF₂
      rcases mem_filter.mp hF₂ with ⟨hF₂_er, ⟨e₂, he₂, hBe₂⟩⟩
      rcases mem_erase.mp hF₂_er with ⟨hne_F, hF₂_mem⟩
      have he₂C : e₂ ∈ (complete 3 V).edges := (h1f'.1 F₂ hF₂_mem).edges_subset he₂
      have he₂_ne : e₂ ≠ e₁ := fun hEq ↦
        disjoint_left.mp (h1f.disjoint_edges hF₂_mem hF₁ hne_F) he₂ (hEq ▸ he₁)
      refine ⟨e₂, mem_erase.mpr ⟨he₂_ne, mem_filter.mpr ⟨he₂C, hBe₂⟩⟩, ?_⟩
      exact ((h1f.existsUnique_mem e₂ he₂C).choose_spec.2 F₂ ⟨hF₂_mem, he₂⟩).symm
  rw [sum_congr rfl hBsum, sum_const, smul_eq_mul, card_coveredPairs_of_isOneFactor_three hF₁_of]

/-- **Davies–Maenhaut–Mitchell U1F Pair-Overlap Theorem**: in any uniform `1`-factorization `ℱ` of
`complete 3 V` on `n ≥ 6` vertices, every pair of distinct `1`-factors `F₁, F₂ ∈ ℱ` satisfies
`pairOverlapNum F₁ F₂ = 2`. -/
theorem pairOverlapNum_eq_two_of_isUniformOneFactorization [Fintype V] [DecidableEq V]
    {ℱ : Finset (UniformHypergraph 3 V)} (hn : 6 ≤ Fintype.card V)
    (hU : (complete 3 V).IsUniformOneFactorization ℱ)
    {F₁ F₂ : UniformHypergraph 3 V} (hF₁ : F₁ ∈ ℱ) (hF₂ : F₂ ∈ ℱ) (hne : F₁ ≠ F₂) :
    pairOverlapNum F₁ F₂ = 2 := by
  have hU' := isUniformOneFactorization_iff_pairwise_isIso.mp hU
  have h1f := hU'.1
  have h1f' := isOneFactorization_iff.mp h1f
  set n := Fintype.card V with hn_def
  set ov := pairOverlapNum F₁ F₂
  have hconst : ∀ F ∈ ℱ.erase F₁, pairOverlapNum F₁ F = ov := by
    intro F hF
    rcases mem_erase.mp hF with ⟨hneF, hF_mem⟩
    exact pairOverlapNum_eq_of_union_iso (h1f'.1 F₁ hF₁) (h1f'.1 F hF_mem)
      (h1f.disjoint_edges hF₁ hF_mem hneF.symm)
      (h1f'.1 F₁ hF₁) (h1f'.1 F₂ hF₂) (h1f.disjoint_edges hF₁ hF₂ hne)
      (hU'.2 F₁ hF₁ F hF_mem hneF.symm F₁ hF₁ F₂ hF₂ hne)
  have hsum : #(ℱ.erase F₁) * ov = n * (n - 3) := by
    calc #(ℱ.erase F₁) * ov
        = ∑ _F ∈ ℱ.erase F₁, ov := by rw [sum_const, smul_eq_mul]
      _ = ∑ F ∈ ℱ.erase F₁, pairOverlapNum F₁ F := (sum_congr rfl hconst).symm
      _ = n * (n - 3) := sum_pairOverlapNum_erase_eq h1f hF₁
  have hcardF : #ℱ = (n - 1) * (n - 2) / 2 :=
    h1f.card_eq_of_complete_three (by omega)
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hn
  have h2dvd : 2 ∣ (n - 1) * (n - 2) := by
    rw [show n - 2 = (n - 1) - 1 by omega]
    exact even_iff_two_dvd.mp (Nat.even_mul_pred_self (n - 1))
  have h2card : 2 * #ℱ = (n - 1) * (n - 2) := by
    rw [hcardF, Nat.mul_div_cancel' h2dvd]
  have h1le : 1 ≤ #ℱ := card_pos.mpr ⟨F₁, hF₁⟩
  have h2er : 2 * #(ℱ.erase F₁) = n * (n - 3) := by
    have her : #(ℱ.erase F₁) + 1 = #ℱ := by
      rw [card_erase_of_mem hF₁, Nat.sub_add_cancel h1le]
    have hmul : 2 * #(ℱ.erase F₁) + 2 = n * (n - 3) + 2 := by
      calc 2 * #(ℱ.erase F₁) + 2 = 2 * (#(ℱ.erase F₁) + 1) := by ring
        _ = 2 * #ℱ := by rw [her]
        _ = (n - 1) * (n - 2) := h2card
        _ = (m + 5) * (m + 4) := by rw [hm]; simp
        _ = (m + 6) * (m + 3) + 2 := by ring
        _ = n * (n - 3) + 2 := by rw [hm]; simp
    omega
  have hmul_ov : (n * (n - 3)) * ov = (n * (n - 3)) * 2 := by
    calc (n * (n - 3)) * ov
        = (2 * #(ℱ.erase F₁)) * ov := by rw [h2er]
      _ = 2 * (#(ℱ.erase F₁) * ov) := by ring
      _ = 2 * (n * (n - 3)) := by rw [hsum]
      _ = (n * (n - 3)) * 2 := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega) (by omega)) hmul_ov

/-- Contrapositive obstruction to `IsUniformOneFactorization`: if `ℱ` contains two distinct
hypergraphs with `pairOverlapNum F₁ F₂ ≠ 2` on `n ≥ 6` vertices, then `ℱ` is not a uniform
`1`-factorization of `complete 3 V`. -/
theorem not_isUniformOneFactorization_of_pairOverlapNum_ne_two [Fintype V] [DecidableEq V]
    {ℱ : Finset (UniformHypergraph 3 V)} (hn : 6 ≤ Fintype.card V)
    {F₁ F₂ : UniformHypergraph 3 V} (hF₁ : F₁ ∈ ℱ) (hF₂ : F₂ ∈ ℱ) (hne : F₁ ≠ F₂)
    (hno : pairOverlapNum F₁ F₂ ≠ 2) :
    ¬ (complete 3 V).IsUniformOneFactorization ℱ :=
  fun hU ↦ hno (pairOverlapNum_eq_two_of_isUniformOneFactorization hn hU hF₁ hF₂ hne)

end UniformOneFactorizationOverlap

/-! ### Indexed block-intersection infrastructure for `1`-factors of $K_{3m}^3$ -/

section BlockIntersection

variable {V : Type*}

private lemma exists_indexed_edges_of_isOneFactor [Fintype V] {m : ℕ}
    (hn : Fintype.card V = 3 * m) {F : UniformHypergraph 3 V}
    (hF : (complete 3 V).IsOneFactor F) :
    ∃ A : Fin m → Finset V,
      (∀ i, A i ∈ F.edges) ∧
      (∀ i, #(A i) = 3) ∧
      Function.Injective A ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      (∀ e ∈ F.edges, ∃ i, A i = e) ∧
      (∀ v : V, ∃ i, v ∈ A i) := by
  have hcard : #F.edges = m := by
    have hmul := hF.mul_card_edges
    omega
  let eF : Fin m ≃ {e : Finset V // e ∈ F.edges} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])).symm
  let A : Fin m → Finset V := fun i ↦ (eF i).val
  have hmem : ∀ i, A i ∈ F.edges := fun i ↦ (eF i).property
  have hinj : Function.Injective A := Subtype.val_injective.comp eF.injective
  refine ⟨A, hmem, fun i ↦ F.edge_card _ (hmem i), hinj,
    fun i j hij ↦ hF.disjoint_of_ne (hmem i) (hmem j) (fun h ↦ hij (hinj h)),
    fun e he ↦ ⟨eF.symm ⟨e, he⟩, by simp [A]⟩, fun v ↦ ?_⟩
  rcases (isOneFactor_iff.mp hF).2 v with ⟨e, ⟨he, hve⟩, _⟩
  exact ⟨eF.symm ⟨e, he⟩, by simpa [A] using hve⟩

private lemma sum_card_inter_partition [DecidableEq V] {m : ℕ}
    {A : Fin m → Finset V} (hdisj : ∀ i j, i ≠ j → Disjoint (A i) (A j))
    (hcov : ∀ v : V, ∃ i, v ∈ A i) (S : Finset V) :
    ∑ i : Fin m, #(S ∩ A i) = #S := by
  have hbi : univ.biUnion (fun i : Fin m ↦ S ∩ A i) = S := by
    ext v
    simp only [mem_biUnion, mem_univ, true_and, mem_inter]
    exact ⟨fun ⟨_, hvS, _⟩ ↦ hvS, fun hvS ↦ let ⟨i, hi⟩ := hcov v; ⟨i, hvS, hi⟩⟩
  have hpw : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint (fun i ↦ S ∩ A i) :=
    fun i _ j _ hij ↦ (hdisj i j hij).mono inter_subset_right inter_subset_right
  rw [← card_biUnion hpw, hbi]

private lemma card_inter_le_two_of_disjoint [DecidableEq V]
    {F₁ F₂ : UniformHypergraph 3 V} (hdisj : Disjoint F₁.edges F₂.edges)
    {e₁ e₂ : Finset V} (he₁ : e₁ ∈ F₁.edges) (he₂ : e₂ ∈ F₂.edges) :
    #(e₁ ∩ e₂) ≤ 2 := by
  by_contra hgt
  have h3 : 3 ≤ #(e₁ ∩ e₂) := by omega
  have hEq₁ : e₁ ∩ e₂ = e₁ := eq_of_subset_of_card_le inter_subset_left
    (by rw [F₁.edge_card e₁ he₁]; exact h3)
  have hEq₂ : e₁ ∩ e₂ = e₂ := eq_of_subset_of_card_le inter_subset_right
    (by rw [F₂.edge_card e₂ he₂]; exact h3)
  exact disjoint_left.mp hdisj he₁ (hEq₁.symm.trans hEq₂ ▸ he₂)

private lemma pairOverlapNum_eq_sum_inter_eq_two [DecidableEq V]
    {H F₁ F₂ : UniformHypergraph 3 V}
    (hF₁ : H.IsOneFactor F₁) (hF₂ : H.IsOneFactor F₂)
    (hdisj : Disjoint F₁.edges F₂.edges) :
    pairOverlapNum F₁ F₂ =
      ∑ e₁ ∈ F₁.edges, ∑ e₂ ∈ F₂.edges, if #(e₁ ∩ e₂) = 2 then 1 else 0 := by
  have hbi : repeatedPairs F₁ F₂ =
      (F₁.edges ×ˢ F₂.edges).biUnion (fun p ↦ (p.1 ∩ p.2).powersetCard 2) := by
    ext B
    simp only [mem_repeatedPairs_iff, mem_biUnion, mem_product, mem_powersetCard,
      subset_inter_iff, Prod.exists]
    constructor
    · rintro ⟨hcard, ⟨e₁, he₁, hB₁⟩, ⟨e₂, he₂, hB₂⟩⟩
      exact ⟨e₁, e₂, ⟨he₁, he₂⟩, ⟨hB₁, hB₂⟩, hcard⟩
    · rintro ⟨e₁, e₂, ⟨he₁, he₂⟩, ⟨hB₁, hB₂⟩, hcard⟩
      exact ⟨hcard, ⟨e₁, he₁, hB₁⟩, ⟨e₂, he₂, hB₂⟩⟩
  have hpw : ((F₁.edges ×ˢ F₂.edges : Finset _) : Set (Finset V × Finset V)).PairwiseDisjoint
      (fun p ↦ (p.1 ∩ p.2).powersetCard 2) := by
    intro p hp q hq hne
    rcases mem_product.mp (mem_coe.mp hp) with ⟨hp₁, hp₂⟩
    rcases mem_product.mp (mem_coe.mp hq) with ⟨hq₁, hq₂⟩
    refine disjoint_left.mpr fun B hBp hBq ↦ ?_
    rcases mem_powersetCard.mp hBp with ⟨hBsub_p, hcard⟩
    rcases mem_powersetCard.mp hBq with ⟨hBsub_q, _⟩
    rcases card_pos.mp (by omega : 0 < #B) with ⟨v, hv⟩
    have hv_p := mem_inter.mp (hBsub_p hv)
    have hv_q := mem_inter.mp (hBsub_q hv)
    have h1 : p.1 = q.1 := by
      by_contra hne₁
      exact disjoint_left.mp (hF₁.disjoint_of_ne hp₁ hq₁ hne₁) hv_p.1 hv_q.1
    have h2 : p.2 = q.2 := by
      by_contra hne₂
      exact disjoint_left.mp (hF₂.disjoint_of_ne hp₂ hq₂ hne₂) hv_p.2 hv_q.2
    exact hne (Prod.ext h1 h2)
  rw [pairOverlapNum_def, hbi, card_biUnion hpw, sum_product]
  refine sum_congr rfl fun e₁ he₁ ↦ sum_congr rfl fun e₂ he₂ ↦ ?_
  rw [card_powersetCard]
  dsimp only
  have hle : #(e₁ ∩ e₂) ≤ 2 := card_inter_le_two_of_disjoint hdisj he₁ he₂
  rcases Nat.le_succ_iff.mp hle with h1 | h2
  · rcases Nat.le_succ_iff.mp h1 with h0 | h1'
    · rw [Nat.le_zero.mp h0]; rfl
    · rw [h1']; rfl
  · rw [h2]; rfl

end BlockIntersection

/-! ### Canonical $K_6^3$ classification -/

section CanonicalSix

variable {V : Type*}

/-- The first canonical `1`-factor `{{0, 1, 2}, {3, 4, 5}}` of `complete 3 (Fin 6)`. -/
def canonicalSixFactorOne : UniformHypergraph 3 (Fin 6) :=
  ⟨{{0, 1, 2}, {3, 4, 5}}, fun e he ↦ by revert e he; decide⟩

/-- The hyperedge finset of `canonicalSixFactorOne` is `{{0, 1, 2}, {3, 4, 5}}`. -/
@[simp, grind =] lemma edges_canonicalSixFactorOne :
    canonicalSixFactorOne.edges = {{0, 1, 2}, {3, 4, 5}} := by rfl

/-- The second canonical `1`-factor `{{0, 1, 3}, {2, 4, 5}}` of `complete 3 (Fin 6)`. -/
def canonicalSixFactorTwo : UniformHypergraph 3 (Fin 6) :=
  ⟨{{0, 1, 3}, {2, 4, 5}}, fun e he ↦ by revert e he; decide⟩

/-- The hyperedge finset of `canonicalSixFactorTwo` is `{{0, 1, 3}, {2, 4, 5}}`. -/
@[simp, grind =] lemma edges_canonicalSixFactorTwo :
    canonicalSixFactorTwo.edges = {{0, 1, 3}, {2, 4, 5}} := by rfl

private lemma canonicalSix_union_isConnected :
    (canonicalSixFactorOne.union canonicalSixFactorTwo).IsConnected := by
  let U := canonicalSixFactorOne.union canonicalSixFactorTwo
  have reach (a b : Fin 6) (e : Finset (Fin 6))
      (h : e ∈ canonicalSixFactorOne.edges ∨ e ∈ canonicalSixFactorTwo.edges)
      (hm : a ∈ e ∧ b ∈ e) : U.toHypergraph.VertReachable a b :=
    Hypergraph.VertReachable.of_mem_edgeSet
      (coe_mem_toHypergraph_edgeSet.mpr (mem_union_edges_iff.mpr h))
      (mem_coe.mpr hm.1) (mem_coe.mpr hm.2)
  have h03 := reach 0 3 {0, 1, 3} (Or.inr (by decide)) (by decide)
  have h0x : ∀ x : Fin 6, U.toHypergraph.VertReachable 0 x := fun x ↦ by
    fin_cases x
    exacts [Hypergraph.VertReachable.refl (by simp),
      reach 0 1 {0, 1, 2} (Or.inl (by decide)) (by decide),
      reach 0 2 {0, 1, 2} (Or.inl (by decide)) (by decide), h03,
      h03.trans (reach 3 4 {3, 4, 5} (Or.inl (by decide)) (by decide)),
      h03.trans (reach 3 5 {3, 4, 5} (Or.inl (by decide)) (by decide))]
  exact isConnected_iff.mpr ((Hypergraph.isConnected_def _).mpr
    ⟨⟨0, by simp⟩, fun u _ v _ ↦ (h0x u).symm.trans (h0x v)⟩)

private lemma pairOverlapNum_canonicalSix :
    pairOverlapNum canonicalSixFactorOne canonicalSixFactorTwo = 2 := by
  rw [pairOverlapNum_def, repeatedPairs_def, edges_canonicalSixFactorOne,
    edges_canonicalSixFactorTwo]
  decide

/-- **Canonical $K_6^3$ classification**: any two edge-disjoint `1`-factors `F₁, F₂` of
`complete 3 V` on `6` vertices have `pairOverlapNum F₁ F₂ = 2`, connected union `F₁.union F₂`, and
union isomorphic to `canonicalSixFactorOne.union canonicalSixFactorTwo`. -/
theorem isConnected_union_and_isIso_canonicalSix_of_card_eq_six [Fintype V] [DecidableEq V]
    (hn : Fintype.card V = 6) {F₁ F₂ : UniformHypergraph 3 V}
    (hF₁ : (complete 3 V).IsOneFactor F₁) (hF₂ : (complete 3 V).IsOneFactor F₂)
    (hdisj : Disjoint F₁.edges F₂.edges) :
    pairOverlapNum F₁ F₂ = 2 ∧ (F₁.union F₂).IsConnected ∧
      (F₁.union F₂).IsIso (canonicalSixFactorOne.union canonicalSixFactorTwo) := by
  rcases exists_indexed_edges_of_isOneFactor (m := 2) (by omega) hF₁ with
    ⟨A, hAmem, hAcard, hAinj, hAdisj, hAcovE, hAcovV⟩
  rcases exists_indexed_edges_of_isOneFactor (m := 2) (by omega) hF₂ with
    ⟨B₀, hB₀mem, hB₀card, hB₀inj, hB₀disj, hB₀covE, hB₀covV⟩
  have hsum0 : #(A 0 ∩ B₀ 0) + #(A 0 ∩ B₀ 1) = 3 := by
    have h := sum_card_inter_partition hB₀disj hB₀covV (A 0)
    rw [Fin.sum_univ_two, hAcard 0] at h; exact h
  have hle00 : #(A 0 ∩ B₀ 0) ≤ 2 := card_inter_le_two_of_disjoint hdisj (hAmem 0) (hB₀mem 0)
  have hle01 : #(A 0 ∩ B₀ 1) ≤ 2 := card_inter_le_two_of_disjoint hdisj (hAmem 0) (hB₀mem 1)
  let σB : Equiv.Perm (Fin 2) := if #(A 0 ∩ B₀ 0) = 2 then Equiv.refl _ else Equiv.swap 0 1
  let B : Fin 2 → Finset V := B₀ ∘ σB
  have hBmem : ∀ j, B j ∈ F₂.edges := fun j ↦ hB₀mem (σB j)
  have hBcard : ∀ j, #(B j) = 3 := fun j ↦ hB₀card (σB j)
  have hBinj : Function.Injective B := hB₀inj.comp σB.injective
  have hBdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := fun j₁ j₂ hj ↦
    hB₀disj (σB j₁) (σB j₂) (fun h ↦ hj (σB.injective h))
  have hBcovE : ∀ e ∈ F₂.edges, ∃ j, B j = e := fun e he ↦
    let ⟨j, hj⟩ := hB₀covE e he; ⟨σB.symm j, by simp [B, hj]⟩
  have hBcovV : ∀ v : V, ∃ j, v ∈ B j := fun v ↦
    let ⟨j, hj⟩ := hB₀covV v; ⟨σB.symm j, by simpa [B] using hj⟩
  have hM00 : #(A 0 ∩ B 0) = 2 := by
    by_cases h2 : #(A 0 ∩ B₀ 0) = 2
    · simp [B, σB, h2]
    · have : #(A 0 ∩ B₀ 1) = 2 := by omega
      simpa [B, σB, h2] using this
  have hrow0 : #(A 0 ∩ B 0) + #(A 0 ∩ B 1) = 3 := by
    simpa [Fin.sum_univ_two, hAcard 0] using sum_card_inter_partition hBdisj hBcovV (A 0)
  have hrow1 : #(A 1 ∩ B 0) + #(A 1 ∩ B 1) = 3 := by
    simpa [Fin.sum_univ_two, hAcard 1] using sum_card_inter_partition hBdisj hBcovV (A 1)
  have hcol0 : #(A 0 ∩ B 0) + #(A 1 ∩ B 0) = 3 := by
    have h := sum_card_inter_partition hAdisj hAcovV (B 0)
    simpa [Fin.sum_univ_two, hBcard 0, inter_comm] using h
  have hM01 : #(A 0 ∩ B 1) = 1 := by omega
  have hM10 : #(A 1 ∩ B 0) = 1 := by omega
  have hM11 : #(A 1 ∩ B 1) = 2 := by omega
  rcases card_eq_two.mp hM00 with ⟨v₀, v₁, hv01, h00⟩
  rcases card_eq_one.mp hM01 with ⟨v₂, h01⟩
  rcases card_eq_one.mp hM10 with ⟨v₃, h10⟩
  rcases card_eq_two.mp hM11 with ⟨v₄, v₅, hv45, h11⟩
  let f : Fin 6 → V := ![v₀, v₁, v₂, v₃, v₄, v₅]
  let row : Fin 6 → Fin 2 := ![0, 0, 0, 1, 1, 1]
  let col : Fin 6 → Fin 2 := ![0, 0, 1, 0, 1, 1]
  have hf_mem : ∀ t : Fin 6, f t ∈ A (row t) ∧ f t ∈ B (col t) := fun t ↦ by
    fin_cases t
    · exact mem_inter.mp (h00 ▸ by simp [f])
    · exact mem_inter.mp (h00 ▸ by simp [f])
    · exact mem_inter.mp (h01 ▸ by simp [f])
    · exact mem_inter.mp (h10 ▸ by simp [f])
    · exact mem_inter.mp (h11 ▸ by simp [f])
    · exact mem_inter.mp (h11 ▸ by simp [f])
  have hfinj : Function.Injective f := by
    intro s t hst
    have hr : row s = row t := by
      by_contra hne
      exact disjoint_left.mp (hAdisj _ _ hne) (hf_mem s).1 (hst ▸ (hf_mem t).1)
    have hc : col s = col t := by
      by_contra hne
      exact disjoint_left.mp (hBdisj _ _ hne) (hf_mem s).2 (hst ▸ (hf_mem t).2)
    fin_cases s <;> fin_cases t <;>
      first | rfl | exact absurd hr (by decide) | exact absurd hc (by decide) |
        exact absurd hst hv01 | exact absurd hst.symm hv01 |
        exact absurd hst hv45 | exact absurd hst.symm hv45
  let φ : Fin 6 ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hn]⟩)
  have hmap_edge : ∀ (s : Finset (Fin 6)) (E : Finset V), #s = 3 → #E = 3 →
      (∀ t ∈ s, f t ∈ E) → s.map φ.toEmbedding = E := fun s E hs hE hsub ↦
    eq_of_subset_of_card_le (fun v hv ↦ by
      rcases mem_map.mp hv with ⟨t, ht, rfl⟩; exact hsub t ht) (by rw [card_map, hs, hE])
  have hA0_eq : ({0, 1, 2} : Finset (Fin 6)).map φ.toEmbedding = A 0 :=
    hmap_edge _ _ (by decide) (hAcard 0) (fun t ht ↦ by
      have : row t = 0 := by revert t ht; decide
      exact this ▸ (hf_mem t).1)
  have hA1_eq : ({3, 4, 5} : Finset (Fin 6)).map φ.toEmbedding = A 1 :=
    hmap_edge _ _ (by decide) (hAcard 1) (fun t ht ↦ by
      have : row t = 1 := by revert t ht; decide
      exact this ▸ (hf_mem t).1)
  have hB0_eq : ({0, 1, 3} : Finset (Fin 6)).map φ.toEmbedding = B 0 :=
    hmap_edge _ _ (by decide) (hBcard 0) (fun t ht ↦ by
      have : col t = 0 := by revert t ht; decide
      exact this ▸ (hf_mem t).2)
  have hB1_eq : ({2, 4, 5} : Finset (Fin 6)).map φ.toEmbedding = B 1 :=
    hmap_edge _ _ (by decide) (hBcard 1) (fun t ht ↦ by
      have : col t = 1 := by revert t ht; decide
      exact this ▸ (hf_mem t).2)
  have hF₁_eq : canonicalSixFactorOne.mapEquiv φ = F₁ := by
    ext e
    rw [edges_mapEquiv, edges_canonicalSixFactorOne, mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      change s.map φ.toEmbedding ∈ F₁.edges
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact hA0_eq.symm ▸ hAmem 0
      · exact hA1_eq.symm ▸ hAmem 1
    · intro he
      rcases hAcovE e he with ⟨i, rfl⟩
      fin_cases i
      · exact ⟨{0, 1, 2}, mem_insert_self _ _, hA0_eq⟩
      · exact ⟨{3, 4, 5}, mem_insert_of_mem (mem_singleton_self _), hA1_eq⟩
  have hF₂_eq : canonicalSixFactorTwo.mapEquiv φ = F₂ := by
    ext e
    rw [edges_mapEquiv, edges_canonicalSixFactorTwo, mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      change s.map φ.toEmbedding ∈ F₂.edges
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl
      · exact hB0_eq.symm ▸ hBmem 0
      · exact hB1_eq.symm ▸ hBmem 1
    · intro he
      rcases hBcovE e he with ⟨j, rfl⟩
      fin_cases j
      · exact ⟨{0, 1, 3}, mem_insert_self _ _, hB0_eq⟩
      · exact ⟨{2, 4, 5}, mem_insert_of_mem (mem_singleton_self _), hB1_eq⟩
  have hU_eq : (canonicalSixFactorOne.union canonicalSixFactorTwo).mapEquiv φ = F₁.union F₂ := by
    rw [mapEquiv_union, hF₁_eq, hF₂_eq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← hF₁_eq, ← hF₂_eq, pairOverlapNum_mapEquiv, pairOverlapNum_canonicalSix]
  · rw [← hU_eq, isConnected_mapEquiv_iff]; exact canonicalSix_union_isConnected
  · exact isIso_iff.mpr
      ⟨(hU_eq ▸ (canonicalSixFactorOne.union canonicalSixFactorTwo).isoMapEquiv φ).symm⟩

/-- Every `1`-factorization of `complete 3 V` on `6` vertices is automatically a uniform-connected
`1`-factorization ($\mathrm{UC1F}$). -/
theorem isUniformConnectedOneFactorization_of_card_eq_six [Fintype V] [DecidableEq V]
    (hn : Fintype.card V = 6) {ℱ : Finset (UniformHypergraph 3 V)}
    (h1f : (complete 3 V).IsOneFactorization ℱ) :
    (complete 3 V).IsUniformConnectedOneFactorization ℱ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconnK : (complete 3 V).IsConnected :=
    isConnected_complete (Or.inr ⟨by decide, by omega⟩)
  rw [isUniformConnectedOneFactorization_iff_of_isConnected hconnK,
    isUniformOneFactorization_iff_pairwise_isIso, isConnectedOneFactorization_iff]
  have h1f' := isOneFactorization_iff.mp h1f
  have hclass := fun F₁ hF₁ F₂ hF₂ hne ↦
    isConnected_union_and_isIso_canonicalSix_of_card_eq_six hn
      (h1f'.1 F₁ hF₁) (h1f'.1 F₂ hF₂) (h1f.disjoint_edges hF₁ hF₂ hne)
  exact ⟨⟨h1f, fun F₁ hF₁ F₂ hF₂ hne F₁' hF₁' F₂' hF₂' hne' ↦
      (hclass F₁ hF₁ F₂ hF₂ hne).2.2.trans (hclass F₁' hF₁' F₂' hF₂' hne').2.2.symm⟩,
    ⟨h1f, fun F₁ hF₁ F₂ hF₂ hne ↦ (hclass F₁ hF₁ F₂ hF₂ hne).2.1⟩⟩

end CanonicalSix

/-! ### Canonical $K_9^3$ overlap-2 classification -/

section CanonicalNine

variable {V : Type*}

/-- The first canonical `1`-factor `{{0, 1, 2}, {3, 4, 5}, {6, 7, 8}}` of `complete 3 (Fin 9)`. -/
def canonicalNineFactorOne : UniformHypergraph 3 (Fin 9) :=
  ⟨{{0, 1, 2}, {3, 4, 5}, {6, 7, 8}}, fun e he ↦ by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide⟩

/-- The hyperedge finset of `canonicalNineFactorOne` is `{{0, 1, 2}, {3, 4, 5}, {6, 7, 8}}`. -/
@[simp, grind =] lemma edges_canonicalNineFactorOne :
    canonicalNineFactorOne.edges = {{0, 1, 2}, {3, 4, 5}, {6, 7, 8}} := by rfl

/-- The second canonical `1`-factor `{{0, 1, 6}, {3, 4, 7}, {2, 5, 8}}` of `complete 3 (Fin 9)`. -/
def canonicalNineFactorTwo : UniformHypergraph 3 (Fin 9) :=
  ⟨{{0, 1, 6}, {3, 4, 7}, {2, 5, 8}}, fun e he ↦ by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide⟩

/-- The hyperedge finset of `canonicalNineFactorTwo` is `{{0, 1, 6}, {3, 4, 7}, {2, 5, 8}}`. -/
@[simp, grind =] lemma edges_canonicalNineFactorTwo :
    canonicalNineFactorTwo.edges = {{0, 1, 6}, {3, 4, 7}, {2, 5, 8}} := by rfl

private lemma canonicalNine_union_isConnected :
    (canonicalNineFactorOne.union canonicalNineFactorTwo).IsConnected := by
  let U := canonicalNineFactorOne.union canonicalNineFactorTwo
  have reach (a b : Fin 9) (e : Finset (Fin 9))
      (h : e ∈ canonicalNineFactorOne.edges ∨ e ∈ canonicalNineFactorTwo.edges)
      (hm : a ∈ e ∧ b ∈ e) : U.toHypergraph.VertReachable a b :=
    Hypergraph.VertReachable.of_mem_edgeSet
      (coe_mem_toHypergraph_edgeSet.mpr (mem_union_edges_iff.mpr h))
      (mem_coe.mpr hm.1) (mem_coe.mpr hm.2)
  have h02 := reach 0 2 {0, 1, 2} (Or.inl (by decide)) (by decide)
  have h06 := reach 0 6 {0, 1, 6} (Or.inr (by decide)) (by decide)
  have h07 := h06.trans (reach 6 7 {6, 7, 8} (Or.inl (by decide)) (by decide))
  have h0x : ∀ x : Fin 9, U.toHypergraph.VertReachable 0 x := fun x ↦ by
    fin_cases x
    exacts [Hypergraph.VertReachable.refl (by simp),
      reach 0 1 {0, 1, 2} (Or.inl (by decide)) (by decide), h02,
      h07.trans (reach 7 3 {3, 4, 7} (Or.inr (by decide)) (by decide)),
      h07.trans (reach 7 4 {3, 4, 7} (Or.inr (by decide)) (by decide)),
      h02.trans (reach 2 5 {2, 5, 8} (Or.inr (by decide)) (by decide)), h06, h07,
      h06.trans (reach 6 8 {6, 7, 8} (Or.inl (by decide)) (by decide))]
  exact isConnected_iff.mpr ((Hypergraph.isConnected_def _).mpr
    ⟨⟨0, by simp⟩, fun u _ v _ ↦ (h0x u).symm.trans (h0x v)⟩)

private lemma exists_perm_fin3 {a b : Fin 3} (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin 3), σ 0 = a ∧ σ 1 = b := by
  have hc : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by revert a b hab; decide
  rcases hc with ⟨c, hca, hcb⟩
  let g : Fin 3 → Fin 3 := ![a, b, c]
  have hginj : Function.Injective g := by
    intro x y hxy
    fin_cases x <;> fin_cases y <;>
      first | rfl | exact absurd hxy hab | exact absurd hxy.symm hab |
        exact absurd hxy hca | exact absurd hxy.symm hca |
        exact absurd hxy hcb | exact absurd hxy.symm hcb
  exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hginj), rfl, rfl⟩

/-- **Canonical $K_9^3$ overlap-$2$ classification**: any two edge-disjoint `1`-factors `F₁, F₂` of
`complete 3 V` on `9` vertices with `pairOverlapNum F₁ F₂ = 2` have connected union `F₁.union F₂`
isomorphic to `canonicalNineFactorOne.union canonicalNineFactorTwo`. -/
theorem isConnected_union_and_isIso_canonicalNine_of_card_eq_nine [Fintype V] [DecidableEq V]
    (hn : Fintype.card V = 9) {F₁ F₂ : UniformHypergraph 3 V}
    (hF₁ : (complete 3 V).IsOneFactor F₁) (hF₂ : (complete 3 V).IsOneFactor F₂)
    (hdisj : Disjoint F₁.edges F₂.edges) (hov : pairOverlapNum F₁ F₂ = 2) :
    (F₁.union F₂).IsConnected ∧
      (F₁.union F₂).IsIso (canonicalNineFactorOne.union canonicalNineFactorTwo) := by
  rcases exists_indexed_edges_of_isOneFactor (m := 3) (by omega) hF₁ with
    ⟨A₀, hA₀mem, hA₀card, hA₀inj, hA₀disj, hA₀covE, hA₀covV⟩
  rcases exists_indexed_edges_of_isOneFactor (m := 3) (by omega) hF₂ with
    ⟨B₀, hB₀mem, hB₀card, hB₀inj, hB₀disj, hB₀covE, hB₀covV⟩
  have hF₁_img : univ.image A₀ = F₁.edges := by
    ext e; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ hA₀mem i, hA₀covE e⟩
  have hF₂_img : univ.image B₀ = F₂.edges := by
    ext e; simp only [mem_image, mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ hB₀mem j, hB₀covE e⟩
  let S : Finset (Fin 3 × Fin 3) := univ.filter (fun p ↦ #(A₀ p.1 ∩ B₀ p.2) = 2)
  have hcardS : #S = 2 := by
    have hsum := pairOverlapNum_eq_sum_inter_eq_two hF₁ hF₂ hdisj
    rw [hov, ← hF₁_img, ← hF₂_img, sum_image (fun i _ j _ h ↦ hA₀inj h)] at hsum
    simp_rw [sum_image (fun i _ j _ h ↦ hB₀inj h)] at hsum
    rw [← sum_product', univ_product_univ] at hsum
    rw [card_eq_sum_ones, sum_filter]
    exact hsum.symm
  rcases card_eq_two.mp hcardS with ⟨p, q, hpq, hS_eq⟩
  have hpS : p ∈ S := hS_eq ▸ mem_insert_self p {q}
  have hqS : q ∈ S := hS_eq ▸ mem_insert_of_mem (mem_singleton_self q)
  have hp2 : #(A₀ p.1 ∩ B₀ p.2) = 2 := (mem_filter.mp hpS).2
  have hq2 : #(A₀ q.1 ∩ B₀ q.2) = 2 := (mem_filter.mp hqS).2
  have hrow_ne : p.1 ≠ q.1 := by
    intro hEq
    have hcol_ne : p.2 ≠ q.2 := fun hEq2 ↦ hpq (Prod.ext hEq hEq2)
    have hsum := sum_card_inter_partition hB₀disj hB₀covV (A₀ p.1)
    have hle : #(A₀ p.1 ∩ B₀ p.2) + #(A₀ p.1 ∩ B₀ q.2) ≤
        ∑ j : Fin 3, #(A₀ p.1 ∩ B₀ j) := by
      have hsub : ({p.2, q.2} : Finset (Fin 3)) ⊆ univ := subset_univ _
      simpa [sum_pair hcol_ne] using sum_le_sum_of_subset (f := fun j ↦ #(A₀ p.1 ∩ B₀ j)) hsub
    rw [hsum, hA₀card p.1, hp2, hEq, hq2] at hle; omega
  have hcol_ne : p.2 ≠ q.2 := by
    intro hEq
    have hsum := sum_card_inter_partition hA₀disj hA₀covV (B₀ p.2)
    have hle : #(B₀ p.2 ∩ A₀ p.1) + #(B₀ p.2 ∩ A₀ q.1) ≤
        ∑ i : Fin 3, #(B₀ p.2 ∩ A₀ i) := by
      have hsub : ({p.1, q.1} : Finset (Fin 3)) ⊆ univ := subset_univ _
      simpa [sum_pair hrow_ne] using sum_le_sum_of_subset (f := fun i ↦ #(B₀ p.2 ∩ A₀ i)) hsub
    rw [hsum, hB₀card p.2, inter_comm, hp2, inter_comm, hEq, hq2] at hle; omega
  rcases exists_perm_fin3 hrow_ne with ⟨σA, hσA0, hσA1⟩
  rcases exists_perm_fin3 hcol_ne with ⟨σB, hσB0, hσB1⟩
  let A : Fin 3 → Finset V := A₀ ∘ σA
  let B : Fin 3 → Finset V := B₀ ∘ σB
  have hAmem : ∀ i, A i ∈ F₁.edges := fun i ↦ hA₀mem (σA i)
  have hAcard : ∀ i, #(A i) = 3 := fun i ↦ hA₀card (σA i)
  have hAdisj : ∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (A i₁) (A i₂) := fun i₁ i₂ hi ↦
    hA₀disj (σA i₁) (σA i₂) (fun h ↦ hi (σA.injective h))
  have hAcovE : ∀ e ∈ F₁.edges, ∃ i, A i = e := fun e he ↦
    let ⟨i, hi⟩ := hA₀covE e he; ⟨σA.symm i, by simp [A, hi]⟩
  have hAcovV : ∀ v : V, ∃ i, v ∈ A i := fun v ↦
    let ⟨i, hi⟩ := hA₀covV v; ⟨σA.symm i, by simpa [A] using hi⟩
  have hBmem : ∀ j, B j ∈ F₂.edges := fun j ↦ hB₀mem (σB j)
  have hBcard : ∀ j, #(B j) = 3 := fun j ↦ hB₀card (σB j)
  have hBdisj : ∀ j₁ j₂, j₁ ≠ j₂ → Disjoint (B j₁) (B j₂) := fun j₁ j₂ hj ↦
    hB₀disj (σB j₁) (σB j₂) (fun h ↦ hj (σB.injective h))
  have hBcovE : ∀ e ∈ F₂.edges, ∃ j, B j = e := fun e he ↦
    let ⟨j, hj⟩ := hB₀covE e he; ⟨σB.symm j, by simp [B, hj]⟩
  have hBcovV : ∀ v : V, ∃ j, v ∈ B j := fun v ↦
    let ⟨j, hj⟩ := hB₀covV v; ⟨σB.symm j, by simpa [B] using hj⟩
  have hM00 : #(A 0 ∩ B 0) = 2 := by simpa [A, B, hσA0, hσB0] using hp2
  have hM11 : #(A 1 ∩ B 1) = 2 := by simpa [A, B, hσA1, hσB1] using hq2
  have hMle1 : ∀ i j : Fin 3, (i, j) ≠ (0, 0) → (i, j) ≠ (1, 1) → #(A i ∩ B j) ≤ 1 := by
    intro i j hne0 hne1
    have hle2 : #(A i ∩ B j) ≤ 2 := card_inter_le_two_of_disjoint hdisj (hAmem i) (hBmem j)
    have hne2 : #(A i ∩ B j) ≠ 2 := by
      intro hEq2
      have hmemS : (σA i, σB j) ∈ S := mem_filter.mpr ⟨mem_univ _, hEq2⟩
      rw [hS_eq, mem_insert, mem_singleton] at hmemS
      rcases hmemS with hEqp | hEqq
      · exact hne0 (Prod.ext (σA.injective ((congrArg Prod.fst hEqp).trans hσA0.symm))
          (σB.injective ((congrArg Prod.snd hEqp).trans hσB0.symm)))
      · exact hne1 (Prod.ext (σA.injective ((congrArg Prod.fst hEqq).trans hσA1.symm))
          (σB.injective ((congrArg Prod.snd hEqq).trans hσB1.symm)))
    omega
  have hrow : ∀ i : Fin 3, #(A i ∩ B 0) + #(A i ∩ B 1) + #(A i ∩ B 2) = 3 := fun i ↦ by
    simpa [Fin.sum_univ_three, hAcard i] using sum_card_inter_partition hBdisj hBcovV (A i)
  have hcol : ∀ j : Fin 3, #(A 0 ∩ B j) + #(A 1 ∩ B j) + #(A 2 ∩ B j) = 3 := fun j ↦ by
    have h := sum_card_inter_partition hAdisj hAcovV (B j)
    simpa [Fin.sum_univ_three, hBcard j, inter_comm] using h
  have hM20_le := hMle1 2 0 (by decide) (by decide)
  have hM21_le := hMle1 2 1 (by decide) (by decide)
  have hM22_le := hMle1 2 2 (by decide) (by decide)
  have hrow0 := hrow 0; have hrow1 := hrow 1; have hrow2 := hrow 2
  have hcol0 := hcol 0; have hcol1 := hcol 1
  have hM20 : #(A 2 ∩ B 0) = 1 := by omega
  have hM21 : #(A 2 ∩ B 1) = 1 := by omega
  have hM22 : #(A 2 ∩ B 2) = 1 := by omega
  have hM02 : #(A 0 ∩ B 2) = 1 := by omega
  have hM12 : #(A 1 ∩ B 2) = 1 := by omega
  rcases card_eq_two.mp hM00 with ⟨v₀, v₁, hv01, h00⟩
  rcases card_eq_one.mp hM02 with ⟨v₂, h02⟩
  rcases card_eq_two.mp hM11 with ⟨v₃, v₄, hv34, h11⟩
  rcases card_eq_one.mp hM12 with ⟨v₅, h12⟩
  rcases card_eq_one.mp hM20 with ⟨v₆, h20⟩
  rcases card_eq_one.mp hM21 with ⟨v₇, h21⟩
  rcases card_eq_one.mp hM22 with ⟨v₈, h22⟩
  let f : Fin 9 → V := ![v₀, v₁, v₂, v₃, v₄, v₅, v₆, v₇, v₈]
  let row : Fin 9 → Fin 3 := ![0, 0, 0, 1, 1, 1, 2, 2, 2]
  let col : Fin 9 → Fin 3 := ![0, 0, 2, 1, 1, 2, 0, 1, 2]
  have hf_mem : ∀ t : Fin 9, f t ∈ A (row t) ∧ f t ∈ B (col t) := fun t ↦ by
    fin_cases t
    · exact mem_inter.mp (h00 ▸ by simp [f])
    · exact mem_inter.mp (h00 ▸ by simp [f])
    · exact mem_inter.mp (h02 ▸ by simp [f])
    · exact mem_inter.mp (h11 ▸ by simp [f])
    · exact mem_inter.mp (h11 ▸ by simp [f])
    · exact mem_inter.mp (h12 ▸ by simp [f])
    · exact mem_inter.mp (h20 ▸ by simp [f])
    · exact mem_inter.mp (h21 ▸ by simp [f])
    · exact mem_inter.mp (h22 ▸ by simp [f])
  have hfinj : Function.Injective f := by
    intro s t hst
    have hr : row s = row t := by
      by_contra hne
      exact disjoint_left.mp (hAdisj _ _ hne) (hf_mem s).1 (hst ▸ (hf_mem t).1)
    have hc : col s = col t := by
      by_contra hne
      exact disjoint_left.mp (hBdisj _ _ hne) (hf_mem s).2 (hst ▸ (hf_mem t).2)
    fin_cases s <;> fin_cases t <;>
      first | rfl | exact absurd hr (by decide) | exact absurd hc (by decide) |
        exact absurd hst hv01 | exact absurd hst.symm hv01 |
        exact absurd hst hv34 | exact absurd hst.symm hv34
  let φ : Fin 9 ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, by simp [hn]⟩)
  have hmap_edge : ∀ (s : Finset (Fin 9)) (E : Finset V), #s = 3 → #E = 3 →
      (∀ t ∈ s, f t ∈ E) → s.map φ.toEmbedding = E := fun s E hs hE hsub ↦
    eq_of_subset_of_card_le (fun v hv ↦ by
      rcases mem_map.mp hv with ⟨t, ht, rfl⟩; exact hsub t ht) (by rw [card_map, hs, hE])
  have hA0_eq : ({0, 1, 2} : Finset (Fin 9)).map φ.toEmbedding = A 0 :=
    hmap_edge _ _ (by decide) (hAcard 0) (fun t ht ↦ by
      have : row t = 0 := by revert t ht; decide
      exact this ▸ (hf_mem t).1)
  have hA1_eq : ({3, 4, 5} : Finset (Fin 9)).map φ.toEmbedding = A 1 :=
    hmap_edge _ _ (by decide) (hAcard 1) (fun t ht ↦ by
      have : row t = 1 := by revert t ht; decide
      exact this ▸ (hf_mem t).1)
  have hA2_eq : ({6, 7, 8} : Finset (Fin 9)).map φ.toEmbedding = A 2 :=
    hmap_edge _ _ (by decide) (hAcard 2) (fun t ht ↦ by
      have : row t = 2 := by revert t ht; decide
      exact this ▸ (hf_mem t).1)
  have hB0_eq : ({0, 1, 6} : Finset (Fin 9)).map φ.toEmbedding = B 0 :=
    hmap_edge _ _ (by decide) (hBcard 0) (fun t ht ↦ by
      have : col t = 0 := by revert t ht; decide
      exact this ▸ (hf_mem t).2)
  have hB1_eq : ({3, 4, 7} : Finset (Fin 9)).map φ.toEmbedding = B 1 :=
    hmap_edge _ _ (by decide) (hBcard 1) (fun t ht ↦ by
      have : col t = 1 := by revert t ht; decide
      exact this ▸ (hf_mem t).2)
  have hB2_eq : ({2, 5, 8} : Finset (Fin 9)).map φ.toEmbedding = B 2 :=
    hmap_edge _ _ (by decide) (hBcard 2) (fun t ht ↦ by
      have : col t = 2 := by revert t ht; decide
      exact this ▸ (hf_mem t).2)
  have hF₁_eq : canonicalNineFactorOne.mapEquiv φ = F₁ := by
    ext e
    rw [edges_mapEquiv, edges_canonicalNineFactorOne, mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      change s.map φ.toEmbedding ∈ F₁.edges
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact hA0_eq.symm ▸ hAmem 0
      · exact hA1_eq.symm ▸ hAmem 1
      · exact hA2_eq.symm ▸ hAmem 2
    · intro he
      rcases hAcovE e he with ⟨i, rfl⟩
      fin_cases i
      · exact ⟨{0, 1, 2}, mem_insert_self _ _, hA0_eq⟩
      · exact ⟨{3, 4, 5}, mem_insert_of_mem (mem_insert_self _ _), hA1_eq⟩
      · exact ⟨{6, 7, 8}, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hA2_eq⟩
  have hF₂_eq : canonicalNineFactorTwo.mapEquiv φ = F₂ := by
    ext e
    rw [edges_mapEquiv, edges_canonicalNineFactorTwo, mem_map]
    constructor
    · rintro ⟨s, hs, rfl⟩
      change s.map φ.toEmbedding ∈ F₂.edges
      simp only [mem_insert, mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact hB0_eq.symm ▸ hBmem 0
      · exact hB1_eq.symm ▸ hBmem 1
      · exact hB2_eq.symm ▸ hBmem 2
    · intro he
      rcases hBcovE e he with ⟨j, rfl⟩
      fin_cases j
      · exact ⟨{0, 1, 6}, mem_insert_self _ _, hB0_eq⟩
      · exact ⟨{3, 4, 7}, mem_insert_of_mem (mem_insert_self _ _), hB1_eq⟩
      · exact ⟨{2, 5, 8}, mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _)), hB2_eq⟩
  have hU_eq : (canonicalNineFactorOne.union canonicalNineFactorTwo).mapEquiv φ = F₁.union F₂ := by
    rw [mapEquiv_union, hF₁_eq, hF₂_eq]
  refine ⟨?_, ?_⟩
  · rw [← hU_eq, isConnected_mapEquiv_iff]; exact canonicalNine_union_isConnected
  · exact isIso_iff.mpr
      ⟨(hU_eq ▸ (canonicalNineFactorOne.union canonicalNineFactorTwo).isoMapEquiv φ).symm⟩

/-- Every `1`-factorization of `complete 3 V` on `9` vertices in which all pairs of distinct factors
have `pairOverlapNum F₁ F₂ = 2` is a uniform-connected `1`-factorization ($\mathrm{UC1F}$). -/
theorem isUniformConnectedOneFactorization_of_card_eq_nine [Fintype V] [DecidableEq V]
    (hn : Fintype.card V = 9) {ℱ : Finset (UniformHypergraph 3 V)}
    (h1f : (complete 3 V).IsOneFactorization ℱ)
    (hov : ∀ F₁ ∈ ℱ, ∀ F₂ ∈ ℱ, F₁ ≠ F₂ → pairOverlapNum F₁ F₂ = 2) :
    (complete 3 V).IsUniformConnectedOneFactorization ℱ := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hconnK : (complete 3 V).IsConnected :=
    isConnected_complete (Or.inr ⟨by decide, by omega⟩)
  rw [isUniformConnectedOneFactorization_iff_of_isConnected hconnK,
    isUniformOneFactorization_iff_pairwise_isIso, isConnectedOneFactorization_iff]
  have h1f' := isOneFactorization_iff.mp h1f
  have hclass := fun F₁ hF₁ F₂ hF₂ hne ↦
    isConnected_union_and_isIso_canonicalNine_of_card_eq_nine hn
      (h1f'.1 F₁ hF₁) (h1f'.1 F₂ hF₂) (h1f.disjoint_edges hF₁ hF₂ hne) (hov F₁ hF₁ F₂ hF₂ hne)
  exact ⟨⟨h1f, fun F₁ hF₁ F₂ hF₂ hne F₁' hF₁' F₂' hF₂' hne' ↦
      (hclass F₁ hF₁ F₂ hF₂ hne).2.trans (hclass F₁' hF₁' F₂' hF₂' hne').2.symm⟩,
    ⟨h1f, fun F₁ hF₁ F₂ hF₂ hne ↦ (hclass F₁ hF₁ F₂ hF₂ hne).1⟩⟩

end CanonicalNine

/-! ### Non-vacuity and sharpness witnesses on `Fin 9` -/

section Witnesses

private def overlapThreeFactorFin9 : UniformHypergraph 3 (Fin 9) :=
  ⟨{{0, 1, 6}, {3, 4, 2}, {7, 8, 5}}, fun e he ↦ by
    simp only [mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> decide⟩

/-- Non-vacuity and sharpness witnesses on `Fin 9`:
1. `canonicalNineFactorOne` and `canonicalNineFactorTwo` are edge-disjoint `1`-factors of
   `complete 3 (Fin 9)` with `pairOverlapNum = 2` and connected union;
2. `overlapThreeFactorFin9` (`{{0, 1, 6}, {3, 4, 2}, {7, 8, 5}}`) is an edge-disjoint `1`-factor of
   `complete 3 (Fin 9)` with `pairOverlapNum = 3 ≠ 2` against `canonicalNineFactorOne`, whose union
   is not isomorphic to the canonical overlap-`2` union and which cannot coexist with
   `canonicalNineFactorOne` in any uniform `1`-factorization of `complete 3 (Fin 9)`. -/
theorem exists_pairOverlap_witnesses_fin_nine :
    ((complete 3 (Fin 9)).IsOneFactor canonicalNineFactorOne ∧
      (complete 3 (Fin 9)).IsOneFactor canonicalNineFactorTwo ∧
      Disjoint canonicalNineFactorOne.edges canonicalNineFactorTwo.edges ∧
      pairOverlapNum canonicalNineFactorOne canonicalNineFactorTwo = 2 ∧
      (canonicalNineFactorOne.union canonicalNineFactorTwo).IsConnected) ∧
    (∃ F₃ : UniformHypergraph 3 (Fin 9),
      (complete 3 (Fin 9)).IsOneFactor F₃ ∧
      Disjoint canonicalNineFactorOne.edges F₃.edges ∧
      pairOverlapNum canonicalNineFactorOne F₃ = 3 ∧
      ¬ (canonicalNineFactorOne.union F₃).IsIso
          (canonicalNineFactorOne.union canonicalNineFactorTwo) ∧
      ∀ ℱ : Finset (UniformHypergraph 3 (Fin 9)),
        canonicalNineFactorOne ∈ ℱ → F₃ ∈ ℱ →
        ¬ (complete 3 (Fin 9)).IsUniformOneFactorization ℱ) := by
  have h1f_one : (complete 3 (Fin 9)).IsOneFactor canonicalNineFactorOne :=
    isOneFactor_iff_degree.mpr
      ⟨fun e he ↦ mem_edges_complete.mpr (canonicalNineFactorOne.edge_card e he),
      fun v ↦ by rw [degree_def, incEdges_def, edges_canonicalNineFactorOne]; revert v; decide⟩
  have h1f_two : (complete 3 (Fin 9)).IsOneFactor canonicalNineFactorTwo :=
    isOneFactor_iff_degree.mpr
      ⟨fun e he ↦ mem_edges_complete.mpr (canonicalNineFactorTwo.edge_card e he),
      fun v ↦ by rw [degree_def, incEdges_def, edges_canonicalNineFactorTwo]; revert v; decide⟩
  have h1f_three : (complete 3 (Fin 9)).IsOneFactor overlapThreeFactorFin9 :=
    isOneFactor_iff_degree.mpr
      ⟨fun e he ↦ mem_edges_complete.mpr (overlapThreeFactorFin9.edge_card e he),
      fun v ↦ by rw [degree_def, incEdges_def]; revert v; decide⟩
  have hdisj12 : Disjoint canonicalNineFactorOne.edges canonicalNineFactorTwo.edges :=
    disjoint_left.mpr fun e h₁ h₂ ↦ by
      simp only [edges_canonicalNineFactorOne, edges_canonicalNineFactorTwo,
        mem_insert, mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with h | h | h <;> exact absurd h (by decide)
  have hdisj13 : Disjoint canonicalNineFactorOne.edges overlapThreeFactorFin9.edges :=
    disjoint_left.mpr fun e h₁ h₂ ↦ by
      simp only [edges_canonicalNineFactorOne, overlapThreeFactorFin9,
        mem_insert, mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl <;> rcases h₂ with h | h | h <;> exact absurd h (by decide)
  have hov12 : pairOverlapNum canonicalNineFactorOne canonicalNineFactorTwo = 2 := by
    rw [pairOverlapNum_def, repeatedPairs_def, edges_canonicalNineFactorOne,
      edges_canonicalNineFactorTwo]
    decide
  have hov13 : pairOverlapNum canonicalNineFactorOne overlapThreeFactorFin9 = 3 := by
    rw [pairOverlapNum_def, repeatedPairs_def, edges_canonicalNineFactorOne]
    decide
  have hne13 : canonicalNineFactorOne ≠ overlapThreeFactorFin9 := fun hEq ↦
    disjoint_left.mp hdisj13 (by decide : ({0, 1, 2} : Finset (Fin 9)) ∈ _)
      (hEq ▸ (by decide : ({0, 1, 2} : Finset (Fin 9)) ∈ _))
  refine ⟨⟨h1f_one, h1f_two, hdisj12, hov12, canonicalNine_union_isConnected⟩,
    ⟨overlapThreeFactorFin9, h1f_three, hdisj13, hov13, fun hiso ↦ ?_,
      fun ℱ h₁ h₃ ↦ not_isUniformOneFactorization_of_pairOverlapNum_ne_two
        (by decide : 6 ≤ Fintype.card (Fin 9)) h₁ h₃ hne13 (by omega)⟩⟩
  have hEq := pairOverlapNum_eq_of_union_iso h1f_one h1f_three hdisj13
    h1f_one h1f_two hdisj12 hiso
  omega

end Witnesses

end TauCeti.UniformHypergraph
