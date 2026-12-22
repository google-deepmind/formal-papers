module

public import PaperLib.Combinatorics.Hypergraph.TuranDensity

/-!
# Finite Uniform Hypergraphs: Subtype Restriction, Hypergraph Join, Matchings, and Rainbow Matchings

This module extends `TauCeti.UniformHypergraph` (`TauCeti.Combinatorics.Hypergraph.Basic`,
`PaperLib.Combinatorics.Hypergraph.Uniform`, and
`PaperLib.Combinatorics.Hypergraph.TuranDensity`) with:

1. **Subtype restriction and hypergraph join (`restrict`, `join`)**:
   restriction to a finite vertex subset (`restrict`), the join `G.join H` on `U ⊕ V`, exact
   edge-count formulas (`card_edges_join_complete_add`, `card_edges_join_complete`), isomorphism
   congruence (`Iso.joinCongr`, `join_congr`), and `isIso_join_complete_iff`.
2. **Disjoint unions, `F`-matching number, and rainbow matchings**:
   `disjointCopies`, `sigmaUnion`, embedding characterizations (`embeds_disjointCopies_iff`,
   `embeds_disjointCopies_iff_subsets`, `embeds_sigmaUnion_iff`), `matchingNumber` and its sharp
   join bound `matchingNumber_join_complete_le`, and rainbow matchings (`HasRainbowMatching`,
   `HasHeteroRainbowMatching`).
3. **Non-vacuity and separation witnesses**:
   explicit witnesses (`singleEdgeFin4`, `shiftedPairFin4`, `starTwoFin3`,
   `exists_nontrivial_join_matching_rainbow_witnesses`) on `Fin 3`, `Fin 4`, and
   `complete 2 (Fin 2)`.

## Main declarations

- `TauCeti.UniformHypergraph.restrict`, `join`, `card_edges_join_complete_add`,
  `card_edges_join_complete`, `Iso.joinCongr`, `join_congr`, `isIso_join_complete_iff`
- `TauCeti.UniformHypergraph.disjointCopies`, `card_edges_disjointCopies`,
  `embeds_disjointCopies_iff`, `embeds_disjointCopies_iff_subsets`, `sigmaUnion`,
  `card_edges_sigmaUnion`, `embeds_sigmaUnion_iff`
- `TauCeti.UniformHypergraph.matchingNumber`, `bddAbove_matchingNumber_set`,
  `matchingNumber_lt_iff_not_embeds_disjointCopies`, `le_matchingNumber_iff_embeds_disjointCopies`,
  `matchingNumber_eq_zero_iff`, `matchingNumber_join_complete_le`,
  `not_embeds_disjointCopies_succ_join_complete`
- `TauCeti.UniformHypergraph.HasRainbowMatching`, `HasHeteroRainbowMatching`,
  `hasRainbowMatching_const_iff_embeds_disjointCopies`,
  `hasHeteroRainbowMatching_const_iff_embeds_sigmaUnion`
- `TauCeti.UniformHypergraph.singleEdgeFin4`, `shiftedPairFin4`, `starTwoFin3`,
  `exists_nontrivial_join_matching_rainbow_witnesses`

## References

* Jianfeng Hou, Heng Li, Xizhi Liu, Long-Tu Yuan, Yixiao Zhang, *A step towards a general
  density Corr\'{a}di--Hajnal Theorem*, arXiv:2302.09849 (2023) (source licensed under CC BY
  4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

/-! ### Subtype restriction and hypergraph join -/

section RestrictAndJoin

variable {r : ℕ} {U V U₁ U₂ V₁ V₂ : Type*}

private lemma subtype_map_eq_self {V : Type*} [DecidableEq V] {S e : Finset V} (heS : e ⊆ S) :
    (e.subtype (· ∈ S)).map (Function.Embedding.subtype _) = e := by
  ext x
  simp only [mem_map, mem_subtype, Function.Embedding.coe_subtype, Subtype.exists,
    exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨heS hx, hx⟩⟩

/-- Restriction of an `r`-uniform hypergraph `H` on `V` to a finite subset `S : Finset V`, carried
on the vertex subtype `↥S`. -/
def restrict [DecidableEq V] (H : UniformHypergraph r V) (S : Finset V) :
    UniformHypergraph r ↥S where
  edges := (H.induce S).edges.image (Finset.subtype (· ∈ S))
  edge_card _ he := by
    rcases mem_image.mp he with ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfS⟩
    rw [← card_map (Function.Embedding.subtype _), subtype_map_eq_self hfS]
    exact H.edge_card f hfH

/-- Definitional unfolding of `H.restrict S`. -/
lemma restrict_def [DecidableEq V] (H : UniformHypergraph r V) (S : Finset V) :
    H.restrict S = ⟨(H.induce S).edges.image (Finset.subtype (· ∈ S)), fun _ he ↦ by
      rcases mem_image.mp he with ⟨f, hf, rfl⟩
      rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfS⟩
      rw [← card_map (Function.Embedding.subtype _), subtype_map_eq_self hfS]
      exact H.edge_card f hfH⟩ := by rfl

/-- Membership characterization for edges of `H.restrict S`. -/
@[simp, grind =] lemma mem_edges_restrict_iff [DecidableEq V] {H : UniformHypergraph r V}
    {S : Finset V} {e : Finset ↥S} :
    e ∈ (H.restrict S).edges ↔ e.map (Function.Embedding.subtype _) ∈ H.edges := by
  rw [restrict_def, mem_image]
  refine ⟨?_, fun he ↦ ?_⟩
  · rintro ⟨f, hf, rfl⟩
    rcases mem_induce_edges_iff.mp hf with ⟨hfH, hfS⟩
    rwa [subtype_map_eq_self hfS]
  · refine ⟨e.map (Function.Embedding.subtype _), mem_induce_edges_iff.mpr ⟨he, fun x hx ↦ ?_⟩, ?_⟩
    · rcases mem_map.mp hx with ⟨y, _, rfl⟩; exact y.property
    · ext ⟨x, hx⟩
      simp only [mem_subtype, mem_map, Function.Embedding.coe_subtype, Subtype.exists,
        exists_and_right, exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hx, h⟩⟩

/-- Restricting `H` to `S` preserves the edge count of `H.induce S`. -/
@[simp, grind =] lemma card_edges_restrict [DecidableEq V] (H : UniformHypergraph r V)
    (S : Finset V) : #(H.restrict S).edges = #(H.induce S).edges := by
  rw [restrict_def]
  refine card_image_of_injOn fun e₁ he₁ e₂ he₂ hEq ↦ ?_
  rw [← subtype_map_eq_self (mem_induce_edges_iff.mp he₁).2,
    ← subtype_map_eq_self (mem_induce_edges_iff.mp he₂).2, hEq]

/-- The canonical embedding `Subtype.val : ↥S → V` is an induced embedding of `H.restrict S` into
`H`. -/
theorem isInducedEmbed_restrict [DecidableEq V] (H : UniformHypergraph r V) (S : Finset V) :
    (H.restrict S).IsInducedEmbed H Subtype.val :=
  isInducedEmbed_iff.mpr ⟨Subtype.val_injective, fun e _ ↦ by
    rw [mem_edges_restrict_iff, map_eq_image]; rfl⟩

/-- The canonical embedding `Subtype.val : ↥S → V` embeds `H.restrict S` into `H`. -/
theorem restrict_embeds [DecidableEq V] (H : UniformHypergraph r V) (S : Finset V) :
    (H.restrict S).Embeds H :=
  (H.isInducedEmbed_restrict S).isEmbed.embeds

/-- The **hypergraph join** `G.join H` of two `r`-uniform hypergraphs `G` on `U` and `H` on `V`,
carried on `U ⊕ V`: an `r`-element subset `e ⊆ U ⊕ V` is an edge iff it lies in `Sum.inl` as an edge
of `G`, lies in `Sum.inr` as an edge of `H`, or meets both `Sum.inl` and `Sum.inr` nonemptily. -/
def join [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : UniformHypergraph r U) (H : UniformHypergraph r V) : UniformHypergraph r (U ⊕ V) where
  edges := ((univ : Finset (U ⊕ V)).powersetCard r).filter fun e ↦
    (∃ e₁ ∈ G.edges, e₁.map Function.Embedding.inl = e) ∨
    (∃ e₂ ∈ H.edges, e₂.map Function.Embedding.inr = e) ∨
    ((∃ u : U, Sum.inl u ∈ e) ∧ (∃ v : V, Sum.inr v ∈ e))
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `G.join H`. -/
lemma join_def [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (G : UniformHypergraph r U) (H : UniformHypergraph r V) :
    G.join H = ⟨((univ : Finset (U ⊕ V)).powersetCard r).filter fun e ↦
      (∃ e₁ ∈ G.edges, e₁.map Function.Embedding.inl = e) ∨
      (∃ e₂ ∈ H.edges, e₂.map Function.Embedding.inr = e) ∨
      ((∃ u : U, Sum.inl u ∈ e) ∧ (∃ v : V, Sum.inr v ∈ e)),
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for edges of `G.join H`. -/
@[simp, grind =] lemma mem_edges_join_iff [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {G : UniformHypergraph r U} {H : UniformHypergraph r V} {e : Finset (U ⊕ V)} :
    e ∈ (G.join H).edges ↔ #e = r ∧
      ((∃ e₁ ∈ G.edges, e₁.map Function.Embedding.inl = e) ∨
       (∃ e₂ ∈ H.edges, e₂.map Function.Embedding.inr = e) ∨
       ((∃ u : U, Sum.inl u ∈ e) ∧ (∃ v : V, Sum.inr v ∈ e))) := by
  rw [join_def, mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨_, hcard⟩, h⟩ ↦ ⟨hcard, h⟩, fun ⟨hcard, h⟩ ↦ ⟨⟨subset_univ _, hcard⟩, h⟩⟩

/-- Preimage membership characterization for edges of `G.join H`. -/
lemma mem_edges_join_iff_preimage [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {G : UniformHypergraph r U} {H : UniformHypergraph r V} {e : Finset (U ⊕ V)} :
    e ∈ (G.join H).edges ↔ #e = r ∧
      (((∀ x ∈ e, ∃ u : U, x = Sum.inl u) ∧
          e.preimage Sum.inl Sum.inl_injective.injOn ∈ G.edges) ∨
       ((∀ x ∈ e, ∃ v : V, x = Sum.inr v) ∧
          e.preimage Sum.inr Sum.inr_injective.injOn ∈ H.edges) ∨
       ((∃ u : U, Sum.inl u ∈ e) ∧ (∃ v : V, Sum.inr v ∈ e))) := by
  rw [mem_edges_join_iff]; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro (⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩ | hcross)
    · exact Or.inl ⟨fun x hx ↦ let ⟨u, _, h⟩ := mem_map.mp hx; ⟨u, h.symm⟩,
        by convert he₁ using 1; ext; simp⟩
    · exact Or.inr (Or.inl ⟨fun x hx ↦ let ⟨v, _, h⟩ := mem_map.mp hx; ⟨v, h.symm⟩,
        by convert he₂ using 1; ext; simp⟩)
    · exact Or.inr (Or.inr hcross)
  · rintro (⟨hl, hG⟩ | ⟨hr', hH⟩ | hcross)
    · refine Or.inl ⟨e.preimage Sum.inl Sum.inl_injective.injOn, hG, ?_⟩
      ext x; simp only [mem_map, mem_preimage, Function.Embedding.inl_apply]
      exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ hu, fun hx ↦ let ⟨u, h⟩ := hl x hx; ⟨u, h ▸ hx, h.symm⟩⟩
    · refine Or.inr (Or.inl ⟨e.preimage Sum.inr Sum.inr_injective.injOn, hH, ?_⟩)
      ext x; simp only [mem_map, mem_preimage, Function.Embedding.inr_apply]
      exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ hv, fun hx ↦ let ⟨v, h⟩ := hr' x hx; ⟨v, h ▸ hx, h.symm⟩⟩
    · exact Or.inr (Or.inr hcross)

/-- Any `r`-element subset meeting both `Sum.inl` and `Sum.inr` is an edge of `G.join H`. -/
lemma mem_edges_join_of_inl_of_inr [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    {G : UniformHypergraph r U} {H : UniformHypergraph r V} {e : Finset (U ⊕ V)}
    (her : #e = r) (hu : ∃ u : U, Sum.inl u ∈ e) (hv : ∃ v : V, Sum.inr v ∈ e) :
    e ∈ (G.join H).edges :=
  mem_edges_join_iff.mpr ⟨her, Or.inr (Or.inr ⟨hu, hv⟩)⟩

/-- For `1 ≤ r`, an `r`-subset embedded purely in `Sum.inl` is an edge of `G.join H` iff it is an
edge of `G`. -/
lemma inl_map_mem_edges_join_iff [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (hr : 1 ≤ r) {G : UniformHypergraph r U} {H : UniformHypergraph r V} {e₁ : Finset U} :
    e₁.map Function.Embedding.inl ∈ (G.join H).edges ↔ e₁ ∈ G.edges := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_edges_join_iff.mpr
    ⟨by simp [G.edge_card e₁ h], Or.inl ⟨e₁, h, rfl⟩⟩⟩
  rcases mem_edges_join_iff.mp h with ⟨hcard, ⟨e₁', he₁', hEq⟩ | ⟨e₂, _, hEq⟩ | ⟨_, ⟨v, hv⟩⟩⟩
  · exact ((Finset.mapEmbedding Function.Embedding.inl).injective hEq) ▸ he₁'
  · rcases card_pos.mp (by omega : 0 < #(e₁.map Function.Embedding.inl)) with ⟨x, hx⟩
    rcases mem_map.mp hx with ⟨u, _, rfl⟩; rcases mem_map.mp (hEq ▸ hx) with ⟨_, _, hv⟩
    exact absurd hv Sum.inr_ne_inl
  · rcases mem_map.mp hv with ⟨_, _, hu⟩; exact absurd hu Sum.inl_ne_inr

/-- For `1 ≤ r`, an `r`-subset embedded purely in `Sum.inr` is an edge of `G.join H` iff it is an
edge of `H`. -/
lemma inr_map_mem_edges_join_iff [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (hr : 1 ≤ r) {G : UniformHypergraph r U} {H : UniformHypergraph r V} {e₂ : Finset V} :
    e₂.map Function.Embedding.inr ∈ (G.join H).edges ↔ e₂ ∈ H.edges := by
  refine ⟨fun h ↦ ?_, fun h ↦ mem_edges_join_iff.mpr
    ⟨by simp [H.edge_card e₂ h], Or.inr (Or.inl ⟨e₂, h, rfl⟩)⟩⟩
  rcases mem_edges_join_iff.mp h with ⟨hcard, ⟨e₁, _, hEq⟩ | ⟨e₂', he₂', hEq⟩ | ⟨⟨u, hu⟩, _⟩⟩
  · rcases card_pos.mp (by omega : 0 < #(e₂.map Function.Embedding.inr)) with ⟨x, hx⟩
    rcases mem_map.mp hx with ⟨v, _, rfl⟩; rcases mem_map.mp (hEq ▸ hx) with ⟨_, _, hu⟩
    exact absurd hu Sum.inl_ne_inr
  · exact ((Finset.mapEmbedding Function.Embedding.inr).injective hEq) ▸ he₂'
  · rcases mem_map.mp hu with ⟨_, _, hv⟩; exact absurd hv Sum.inr_ne_inl

private lemma join_complete_not_mem_iff [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (hr : 1 ≤ r) (H : UniformHypergraph r V) {e : Finset (U ⊕ V)} (her : #e = r) :
    e ∉ ((complete r U).join H).edges ↔
      (∀ u : U, Sum.inl u ∉ e) ∧ e.preimage Sum.inr Sum.inr_injective.injOn ∉ H.edges := by
  refine ⟨fun heJ ↦ ?_, fun ⟨hno_inl, hno_H⟩ heJ ↦ ?_⟩
  · have hno_inl : ∀ u : U, Sum.inl u ∉ e := fun u hu ↦ by
      by_cases hv : ∃ v : V, Sum.inr v ∈ e
      · exact heJ (mem_edges_join_of_inl_of_inr her ⟨u, hu⟩ hv)
      · have hl : ∀ x ∈ e, ∃ u' : U, x = Sum.inl u' := fun x hx ↦ by
          cases x with | inl u' => exact ⟨u', rfl⟩ | inr v => exact absurd hx fun hm ↦ hv ⟨v, hm⟩
        have himg :
            (e.preimage Sum.inl Sum.inl_injective.injOn).map Function.Embedding.inl = e := by
          ext x; simp only [mem_map, mem_preimage, Function.Embedding.inl_apply]
          exact ⟨fun ⟨u', hu', h⟩ ↦ h ▸ hu', fun hx ↦ let ⟨u', h⟩ := hl x hx; ⟨u', h ▸ hx, h.symm⟩⟩
        have hpre : e.preimage Sum.inl Sum.inl_injective.injOn ∈ (complete r U).edges := by
          rw [mem_edges_complete, ← card_map Function.Embedding.inl, himg, her]
        exact heJ (mem_edges_join_iff_preimage.mpr ⟨her, Or.inl ⟨hl, hpre⟩⟩)
    refine ⟨hno_inl, fun hH ↦ heJ (mem_edges_join_iff_preimage.mpr
      ⟨her, Or.inr (Or.inl ⟨fun x hx ↦ ?_, hH⟩)⟩)⟩
    cases x with | inl u => exact absurd hx (hno_inl u) | inr v => exact ⟨v, rfl⟩
  · rcases mem_edges_join_iff_preimage.mp heJ with ⟨_, ⟨hl, _⟩ | ⟨_, hH⟩ | ⟨⟨u, hu⟩, _⟩⟩
    · rcases card_pos.mp (by omega : 0 < #e) with ⟨x, hx⟩
      rcases hl x hx with ⟨u, rfl⟩; exact hno_inl u hx
    · exact hno_H hH
    · exact hno_inl u hu

/-- Additive edge-count identity for joining a complete `r`-graph (`1 ≤ r`) with `H`:
`#((complete r U).join H).edges + |V|.choose r = (|U| + |V|).choose r + #H.edges`. -/
theorem card_edges_join_complete_add [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (hr : 1 ≤ r) (H : UniformHypergraph r V) :
    #((complete r U).join H).edges + (Fintype.card V).choose r =
      (Fintype.card U + Fintype.card V).choose r + #H.edges := by
  let S : Finset (Finset (U ⊕ V)) := (univ : Finset (U ⊕ V)).powersetCard r
  have hJsub : ((complete r U).join H).edges ⊆ S := fun e he ↦
    mem_powersetCard.mpr ⟨subset_univ e, ((complete r U).join H).edge_card e he⟩
  have hpart : #((complete r U).join H).edges + #(S \ ((complete r U).join H).edges) =
      (Fintype.card U + Fintype.card V).choose r := by
    rw [add_comm #((complete r U).join H).edges, card_sdiff_add_card_eq_card hJsub]
    simp [S, card_powersetCard, Fintype.card_sum]
  have hmap_inr : ∀ {e : Finset (U ⊕ V)}, (∀ u : U, Sum.inl u ∉ e) →
      (e.preimage Sum.inr Sum.inr_injective.injOn).map Function.Embedding.inr = e := by
    intro e hno; ext x; simp only [mem_map, mem_preimage, Function.Embedding.inr_apply]
    exact ⟨fun ⟨v, hv, h⟩ ↦ h ▸ hv,
      fun hx ↦ by cases x with | inl u => exact absurd hx (hno u) | inr v => exact ⟨v, hx, rfl⟩⟩
  have hcomp :
      #(S \ ((complete r U).join H).edges) = #((univ : Finset V).powersetCard r \ H.edges) := by
    refine card_bij (fun e _ ↦ e.preimage Sum.inr Sum.inr_injective.injOn) ?_ ?_ ?_
    · intro e he
      rcases mem_sdiff.mp he with ⟨heS, heJ⟩
      have her : #e = r := (mem_powersetCard.mp heS).2
      rcases (join_complete_not_mem_iff hr H her).mp heJ with ⟨hno_inl, hno_H⟩
      refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, hno_H⟩
      rw [← card_map Function.Embedding.inr, hmap_inr hno_inl, her]
    · intro e₁ he₁ e₂ he₂ hEq
      have h1 := ((join_complete_not_mem_iff hr H
        (mem_powersetCard.mp (mem_sdiff.mp he₁).1).2).mp (mem_sdiff.mp he₁).2).1
      have h2 := ((join_complete_not_mem_iff hr H
        (mem_powersetCard.mp (mem_sdiff.mp he₂).1).2).mp (mem_sdiff.mp he₂).2).1
      rw [← hmap_inr h1, ← hmap_inr h2, hEq]
    · intro f hf
      rcases mem_sdiff.mp hf with ⟨hfS, hfH⟩
      refine ⟨f.map Function.Embedding.inr, mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
        by simpa using (mem_powersetCard.mp hfS).2⟩, by rwa [inr_map_mem_edges_join_iff hr]⟩,
        by ext v; simp⟩
  have hVcard :
      #((univ : Finset V).powersetCard r \ H.edges) + #H.edges = (Fintype.card V).choose r := by
    rw [card_sdiff_add_card_eq_card H.edges_subset_powersetCard, card_powersetCard, card_univ]
  rw [hcomp] at hpart; omega

/-- Exact edge-count formula for joining a complete `r`-graph (`1 ≤ r`) with `H`:
`#((complete r U).join H).edges = (|U| + |V|).choose r - |V|.choose r + #H.edges`. -/
theorem card_edges_join_complete [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
    (hr : 1 ≤ r) (H : UniformHypergraph r V) :
    #((complete r U).join H).edges =
      (Fintype.card U + Fintype.card V).choose r - (Fintype.card V).choose r + #H.edges := by
  have hle : (Fintype.card V).choose r ≤ (Fintype.card U + Fintype.card V).choose r :=
    Nat.choose_le_choose r (Nat.le_add_left _ _)
  have hadd := card_edges_join_complete_add (U := U) hr H
  omega

private lemma join_map_mem_edges [Fintype U₁] [Fintype V₁] [DecidableEq U₁] [DecidableEq V₁]
    [Fintype U₂] [Fintype V₂] [DecidableEq U₂] [DecidableEq V₂]
    {G₁ : UniformHypergraph r U₁} {G₂ : UniformHypergraph r U₂}
    {H₁ : UniformHypergraph r V₁} {H₂ : UniformHypergraph r V₂}
    (φ : G₁.Iso G₂) (ψ : H₁.Iso H₂) {e : Finset (U₁ ⊕ V₁)} (he : e ∈ (G₁.join H₁).edges) :
    e.map (Equiv.sumCongr φ.toEquiv ψ.toEquiv).toEmbedding ∈ (G₂.join H₂).edges := by
  rcases mem_edges_join_iff.mp he with ⟨her, h⟩
  refine mem_edges_join_iff.mpr ⟨by simpa using her, ?_⟩
  rcases h with ⟨e₁, he₁, rfl⟩ | ⟨e₂, he₂, rfl⟩ | ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
  · refine Or.inl ⟨e₁.map φ.toEquiv.toEmbedding, φ.map_mem_edges_iff.mpr he₁, ?_⟩
    rw [Finset.map_map, Finset.map_map]
    exact congrArg (e₁.map ·) (Function.Embedding.ext fun _ ↦ rfl)
  · refine Or.inr (Or.inl ⟨e₂.map ψ.toEquiv.toEmbedding, ψ.map_mem_edges_iff.mpr he₂, ?_⟩)
    rw [Finset.map_map, Finset.map_map]
    exact congrArg (e₂.map ·) (Function.Embedding.ext fun _ ↦ rfl)
  · exact Or.inr (Or.inr ⟨⟨φ.toEquiv u, mem_map.mpr ⟨Sum.inl u, hu, rfl⟩⟩,
      ⟨ψ.toEquiv v, mem_map.mpr ⟨Sum.inr v, hv, rfl⟩⟩⟩)

/-- Bundled isomorphism congruence for hypergraph joins: `φ : G₁.Iso G₂` and `ψ : H₁.Iso H₂`
induce an isomorphism `(G₁.join H₁).Iso (G₂.join H₂)`. -/
def Iso.joinCongr [Fintype U₁] [Fintype V₁] [DecidableEq U₁] [DecidableEq V₁]
    [Fintype U₂] [Fintype V₂] [DecidableEq U₂] [DecidableEq V₂]
    {G₁ : UniformHypergraph r U₁} {G₂ : UniformHypergraph r U₂}
    {H₁ : UniformHypergraph r V₁} {H₂ : UniformHypergraph r V₂}
    (φ : G₁.Iso G₂) (ψ : H₁.Iso H₂) : (G₁.join H₁).Iso (G₂.join H₂) where
  toEquiv := Equiv.sumCongr φ.toEquiv ψ.toEquiv
  mem_edges_iff e _ := by
    refine ⟨join_map_mem_edges φ ψ, fun h ↦ ?_⟩
    have hback := join_map_mem_edges φ.symm ψ.symm h
    have hcomp :
        (e.map (Equiv.sumCongr φ.toEquiv ψ.toEquiv).toEmbedding).map
          (Equiv.sumCongr φ.symm.toEquiv ψ.symm.toEquiv).toEmbedding = e := by
      rw [Finset.map_map]
      have hid : (Equiv.sumCongr φ.toEquiv ψ.toEquiv).toEmbedding.trans
          (Equiv.sumCongr φ.symm.toEquiv ψ.symm.toEquiv).toEmbedding =
          Function.Embedding.refl _ := by
        ext x
        rw [Function.Embedding.trans_apply, Iso.symm_toEquiv, Iso.symm_toEquiv,
          ← Equiv.sumCongr_symm, Equiv.coe_toEmbedding, Equiv.coe_toEmbedding,
          Equiv.symm_apply_apply, Function.Embedding.refl_apply]
      rw [hid, Finset.map_refl]
    rwa [hcomp] at hback

/-- Hypergraph join respects hypergraph isomorphism in both arguments. -/
theorem join_congr [Fintype U₁] [Fintype V₁] [DecidableEq U₁] [DecidableEq V₁]
    [Fintype U₂] [Fintype V₂] [DecidableEq U₂] [DecidableEq V₂]
    {G₁ : UniformHypergraph r U₁} {G₂ : UniformHypergraph r U₂}
    {H₁ : UniformHypergraph r V₁} {H₂ : UniformHypergraph r V₂}
    (hG : G₁.IsIso G₂) (hH : H₁.IsIso H₂) : (G₁.join H₁).IsIso (G₂.join H₂) := by
  rcases isIso_iff.mp hG with ⟨φ⟩; rcases isIso_iff.mp hH with ⟨ψ⟩
  exact isIso_iff.mpr ⟨φ.joinCongr ψ⟩

/-- Structural characterization of `H.IsIso ((complete r (Fin t)).join G)` (`1 ≤ r`):
`H` on `V` is isomorphic to `K_t^{(r)} ⋊ G` (for `G` on `Fin m`, which entails `|V| = t + m`) iff
there exists a `t`-subset `L ⊆ V` such that every `r`-subset of `V` meeting `L` nonemptily is an
edge of `H` and `H.restrict Lᶜ` is isomorphic to `G`. -/
theorem isIso_join_complete_iff [Fintype V] [DecidableEq V] {r t m : ℕ} (hr : 1 ≤ r)
    (H : UniformHypergraph r V) (G : UniformHypergraph r (Fin m)) :
    H.IsIso ((complete r (Fin t)).join G) ↔
      ∃ L : Finset V, #L = t ∧
        (∀ e : Finset V, #e = r → (L ∩ e).Nonempty → e ∈ H.edges) ∧
        (H.restrict (Lᶜ : Finset V)).IsIso G := by
  rw [isIso_iff]
  constructor
  · rintro ⟨φ⟩
    let L : Finset V := (univ : Finset (Fin t)).map
      (Function.Embedding.inl.trans φ.toEquiv.symm.toEmbedding)
    have hLmem : ∀ v : V, v ∈ L ↔ ∃ i : Fin t, φ.toEquiv v = Sum.inl i := fun v ↦ by
      simp only [L, mem_map, mem_univ, Function.Embedding.trans_apply,
        Function.Embedding.inl_apply, Equiv.coe_toEmbedding, true_and]
      exact ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi, φ.toEquiv.apply_symm_apply]⟩,
        fun ⟨i, hi⟩ ↦ ⟨i, by rw [← hi, φ.toEquiv.symm_apply_apply]⟩⟩
    refine ⟨L, by simp [L], fun e her ⟨v, hv⟩ ↦ ?_, isIso_iff.mpr ?_⟩
    · rcases mem_inter.mp hv with ⟨hvL, hve⟩
      rcases (hLmem v).mp hvL with ⟨i, hi⟩
      rw [φ.mem_edges_iff her]
      by_cases hcross : ∃ w ∈ e, w ∉ L
      · rcases hcross with ⟨w, hwe, hwL⟩
        cases hφw : φ.toEquiv w with
        | inl i' => exact absurd ((hLmem w).mpr ⟨i', hφw⟩) hwL
        | inr j =>
            exact mem_edges_join_of_inl_of_inr (by simp [her])
              ⟨i, mem_map.mpr ⟨v, hve, by simpa using hi⟩⟩
              ⟨j, mem_map.mpr ⟨w, hwe, by simpa using hφw⟩⟩
      · push Not at hcross
        let e₁ : Finset (Fin t) := (e.map φ.toEquiv.toEmbedding).preimage Sum.inl
          Sum.inl_injective.injOn
        have he₁_map : e₁.map Function.Embedding.inl = e.map φ.toEquiv.toEmbedding := by
          ext y
          simp only [e₁, mem_map, mem_preimage, Function.Embedding.inl_apply, Equiv.coe_toEmbedding]
          refine ⟨fun ⟨_, ⟨x, hx, hxi⟩, hy⟩ ↦ ⟨x, hx, hxi.trans hy⟩, ?_⟩
          rintro ⟨x, hx, rfl⟩
          rcases (hLmem x).mp (hcross x hx) with ⟨i', hi'⟩
          exact ⟨i', ⟨x, hx, by simpa using hi'⟩, by simpa using hi'.symm⟩
        exact mem_edges_join_iff.mpr ⟨by simp [her], Or.inl ⟨e₁, mem_edges_complete.mpr
          (by rw [← card_map Function.Embedding.inl, he₁_map, card_map, her]), he₁_map⟩⟩
    · have hLc_mem : ∀ v : V, v ∈ (Lᶜ : Finset V) ↔ ∃ j : Fin m, φ.toEquiv v = Sum.inr j :=
        fun v ↦ by rw [mem_compl, hLmem]; cases φ.toEquiv v <;> simp
      let ψFun : ↥(Lᶜ : Finset V) → Fin m := fun v ↦ match hφv : φ.toEquiv v.val with
        | Sum.inl i => absurd ((hLmem v.val).mpr ⟨i, hφv⟩) (mem_compl.mp v.property)
        | Sum.inr j => j
      have hψFun : ∀ v : ↥(Lᶜ : Finset V), Sum.inr (ψFun v) = φ.toEquiv v.val := fun v ↦ by
        dsimp only [ψFun]; split <;> rename_i hφv
        · exact absurd ((hLmem v.val).mpr ⟨_, hφv⟩) (mem_compl.mp v.property)
        · exact hφv.symm
      let ψ : ↥(Lᶜ : Finset V) ≃ Fin m :=
        { toFun := ψFun
          invFun := fun j ↦ ⟨φ.toEquiv.symm (Sum.inr j), (hLc_mem _).mpr ⟨j, by simp⟩⟩
          left_inv := fun v ↦ Subtype.ext <| by
            change φ.toEquiv.symm (Sum.inr (ψFun v)) = v.val
            rw [hψFun v]; exact φ.toEquiv.symm_apply_apply v.val
          right_inv := fun j ↦ Sum.inr.inj <| by
            rw [hψFun]; exact φ.toEquiv.apply_symm_apply (Sum.inr j) }
      refine ⟨⟨ψ, fun e her ↦ ?_⟩⟩
      rw [mem_edges_restrict_iff, φ.mem_edges_iff (by simpa using her)]
      have hmap : (e.map (Function.Embedding.subtype _)).map φ.toEquiv.toEmbedding =
          (e.map ψ.toEmbedding).map Function.Embedding.inr := by
        rw [Finset.map_map, Finset.map_map]
        exact congrArg (e.map ·) (Function.Embedding.ext fun v ↦ (hψFun v).symm)
      rw [hmap, inr_map_mem_edges_join_iff hr]
  · rintro ⟨L, hLcard, hLedges, hiso⟩
    rcases isIso_iff.mp hiso with ⟨ψ⟩
    let α : ↥L ≃ Fin t := L.equivFinOfCardEq hLcard
    let φFun : V → Fin t ⊕ Fin m := fun v ↦
      if hv : v ∈ L then Sum.inl (α ⟨v, hv⟩) else Sum.inr (ψ.toEquiv ⟨v, mem_compl.mpr hv⟩)
    have hφ_pos {v : V} (hv : v ∈ L) : φFun v = Sum.inl (α ⟨v, hv⟩) := by simp [φFun, hv]
    have hφ_neg {v : V} (hv : v ∉ L) : φFun v = Sum.inr (ψ.toEquiv ⟨v, mem_compl.mpr hv⟩) := by
      simp [φFun, hv]
    let φ : V ≃ Fin t ⊕ Fin m :=
      { toFun := φFun
        invFun := Sum.elim (fun i ↦ (α.symm i).val) (fun j ↦ (ψ.toEquiv.symm j).val)
        left_inv := fun v ↦ by
          by_cases hv : v ∈ L
          · rw [hφ_pos hv]; exact congrArg Subtype.val (α.symm_apply_apply ⟨v, hv⟩)
          · rw [hφ_neg hv]; exact congrArg Subtype.val (ψ.toEquiv.symm_apply_apply _)
        right_inv := fun x ↦ by
          cases x with
          | inl i =>
              change φFun (α.symm i).val = Sum.inl i
              rw [hφ_pos (α.symm i).property]; exact congrArg Sum.inl (α.apply_symm_apply i)
          | inr j =>
              change φFun (ψ.toEquiv.symm j).val = Sum.inr j
              rw [hφ_neg (mem_compl.mp (ψ.toEquiv.symm j).property)]
              exact congrArg Sum.inr (ψ.toEquiv.apply_symm_apply j) }
    refine ⟨⟨φ, fun e her ↦ ?_⟩⟩
    by_cases hinter : (L ∩ e).Nonempty
    · have heH : e ∈ H.edges := hLedges e her hinter
      refine ⟨fun _ ↦ ?_, fun _ ↦ heH⟩
      rcases hinter with ⟨v, hv⟩; rcases mem_inter.mp hv with ⟨hvL, hve⟩
      by_cases hsub : e ⊆ L
      · let e₁ : Finset (Fin t) := (e.subtype (· ∈ L)).map α.toEmbedding
        have he₁_map : e₁.map Function.Embedding.inl = e.map φ.toEmbedding := by
          rw [← subtype_map_eq_self hsub, Finset.map_map, Finset.map_map]
          exact congrArg ((e.subtype (· ∈ L)).map ·)
            (Function.Embedding.ext fun y ↦ (hφ_pos y.property).symm)
        exact mem_edges_join_iff.mpr ⟨by simp [her], Or.inl ⟨e₁, mem_edges_complete.mpr
          (by rw [← card_map Function.Embedding.inl, he₁_map, card_map, her]), he₁_map⟩⟩
      · rcases not_subset.mp hsub with ⟨w, hwe, hwL⟩
        exact mem_edges_join_of_inl_of_inr (by simp [her])
          ⟨α ⟨v, hvL⟩, mem_map.mpr ⟨v, hve, hφ_pos hvL⟩⟩
          ⟨ψ.toEquiv ⟨w, mem_compl.mpr hwL⟩, mem_map.mpr ⟨w, hwe, hφ_neg hwL⟩⟩
    · have heLc : e ⊆ (Lᶜ : Finset V) := fun v hve ↦
        mem_compl.mpr fun hvL ↦ hinter ⟨v, mem_inter.mpr ⟨hvL, hve⟩⟩
      let e' : Finset ↥(Lᶜ : Finset V) := e.subtype (· ∈ (Lᶜ : Finset V))
      have he'_map : e'.map (Function.Embedding.subtype _) = e := subtype_map_eq_self heLc
      have he'_card : #e' = r := by rw [← card_map (Function.Embedding.subtype _), he'_map, her]
      have hφ_map :
          e.map φ.toEmbedding = (e'.map ψ.toEquiv.toEmbedding).map Function.Embedding.inr := by
        rw [← he'_map, Finset.map_map, Finset.map_map]
        exact congrArg (e'.map ·) (Function.Embedding.ext fun v ↦ hφ_neg (mem_compl.mp v.property))
      rw [hφ_map, inr_map_mem_edges_join_iff hr, ← ψ.mem_edges_iff he'_card,
        mem_edges_restrict_iff, he'_map]

end RestrictAndJoin

/-! ### Disjoint unions, matching number, and rainbow matchings -/

section MatchingAndRainbow

variable {r : ℕ} {U V W : Type*}

/-- The vertex-disjoint union `k · F` of `k` copies of an `r`-uniform hypergraph `F` on `W`,
realized on `Fin k × W`. -/
noncomputable def disjointCopies (k : ℕ) (F : UniformHypergraph r W) :
    UniformHypergraph r (Fin k × W) where
  edges := @Finset.biUnion (Fin k) (Finset (Fin k × W))
    (by classical exact inferInstance) univ fun i ↦
      F.edges.map (Finset.mapEmbedding ⟨fun w ↦ (i, w),
        fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩).toEmbedding
  edge_card _ he := by
    classical
    rcases mem_biUnion.mp he with ⟨i, _, hi⟩
    rcases mem_map.mp hi with ⟨e₀, he₀, rfl⟩
    simpa using F.edge_card e₀ he₀

/-- Definitional unfolding of `disjointCopies k F`. -/
lemma disjointCopies_def (k : ℕ) (F : UniformHypergraph r W) :
    (disjointCopies k F).edges = @Finset.biUnion (Fin k) (Finset (Fin k × W))
      (by classical exact inferInstance) univ fun i ↦
        F.edges.map (Finset.mapEmbedding ⟨fun w ↦ (i, w),
          fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩).toEmbedding := by rfl

/-- Membership characterization for edges of `disjointCopies k F`. -/
@[simp, grind =] lemma mem_edges_disjointCopies_iff {k : ℕ} {F : UniformHypergraph r W}
    {e : Finset (Fin k × W)} :
    e ∈ (disjointCopies k F).edges ↔
      ∃ i : Fin k, ∃ e₀ ∈ F.edges,
        e₀.map ⟨fun w ↦ (i, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ = e := by
  classical
  rw [disjointCopies_def, mem_biUnion]; simp only [mem_univ, true_and, mem_map]; rfl

/-- When `1 ≤ r`, `disjointCopies k F` has `k * #F.edges` edges. -/
theorem card_edges_disjointCopies (hr : 1 ≤ r) (k : ℕ) (F : UniformHypergraph r W) :
    #(disjointCopies k F).edges = k * #F.edges := by
  classical
  rw [disjointCopies_def]
  have hdisj : Set.PairwiseDisjoint ((univ : Finset (Fin k)) : Set (Fin k)) fun i ↦
      F.edges.map (Finset.mapEmbedding ⟨fun w ↦ (i, w),
        fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩).toEmbedding := by
    intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases mem_map.mp he₁ with ⟨e₁, he₁F, rfl⟩; rcases mem_map.mp he₂ with ⟨e₂, _, hEq⟩
    rcases card_pos.mp (by rw [F.edge_card e₁ he₁F]; omega : 0 < #e₁) with ⟨w, hw⟩
    have hEq' : e₂.map ⟨fun w ↦ (j, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ =
        e₁.map ⟨fun w ↦ (i, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩ := hEq
    rcases mem_map.mp (hEq' ▸ mem_map.mpr ⟨w, hw, rfl⟩) with ⟨_, _, hpair⟩
    exact hij (Prod.ext_iff.mp hpair).1.symm
  rw [card_biUnion hdisj]
  calc ∑ i : Fin k, #(F.edges.map (Finset.mapEmbedding ⟨fun w ↦ (i, w),
        fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩).toEmbedding)
      = ∑ _i : Fin k, #F.edges := sum_congr rfl fun _ _ ↦ card_map _
    _ = k * #F.edges := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]

private lemma isEmbed_of_active_agree [DecidableEq V] [DecidableEq W]
    {F : UniformHypergraph r W} {H : UniformHypergraph r V} {g g' : W → V}
    (hg : F.IsEmbed H g) (hg'inj : Function.Injective g')
    (hagree : ∀ w ∈ F.activeVertices, g' w = g w) : F.IsEmbed H g' := by
  rcases isEmbed_iff.mp hg with ⟨_, hghom⟩
  refine isEmbed_iff.mpr ⟨hg'inj, isHom_iff.mpr fun e he ↦ ?_⟩
  rw [image_congr fun w hw ↦ hagree w (mem_activeVertices_iff.mpr ⟨e, he, hw⟩)]
  exact (isHom_iff.mp hghom) e he

private lemma exists_emb_range_eq_of_embeds_induce [Fintype W] [DecidableEq V]
    {F : UniformHypergraph r W} {H : UniformHypergraph r V} {S : Finset V}
    (hS : #S = Fintype.card W) (hemb : F.Embeds (H.induce S)) :
    ∃ f : W ↪ V, Set.range f ⊆ (S : Set V) ∧ F.IsEmbed H f := by
  classical
  rcases embeds_iff.mp hemb with ⟨g, hg⟩; rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
  let A : Finset W := F.activeVertices
  have hAgS : A.image g ⊆ S := fun v hv ↦ by
    rcases mem_image.mp hv with ⟨w, hwA, rfl⟩
    rcases mem_activeVertices_iff.mp hwA with ⟨e, he, hwe⟩
    exact (mem_induce_edges_iff.mp ((isHom_iff.mp hghom) e he)).2 (mem_image_of_mem g hwe)
  have hcard_rem : #(S \ A.image g) = #(Aᶜ : Finset W) := by
    rw [card_sdiff_of_subset hAgS, card_image_of_injective _ hginj, hS, card_compl]
  let ψ : ↥(Aᶜ : Finset W) ≃ ↥(S \ A.image g) :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe (Aᶜ : Finset W))).trans
      (Fintype.equivFinOfCardEq ((Fintype.card_coe (S \ A.image g)).trans hcard_rem)).symm
  let f : W → V := fun w ↦ if hw : w ∈ A then g w else (ψ ⟨w, mem_compl.mpr hw⟩).val
  have hfinj : Function.Injective f := fun w₁ w₂ hEq ↦ by
    dsimp only [f] at hEq
    by_cases hw₁ : w₁ ∈ A <;> by_cases hw₂ : w₂ ∈ A <;> simp only [hw₁, hw₂, ↓reduceDIte] at hEq
    · exact hginj hEq
    · exact absurd (hEq ▸ mem_image_of_mem g hw₁) (mem_sdiff.mp
        (ψ ⟨w₂, mem_compl.mpr hw₂⟩).property).2
    · exact absurd (hEq.symm ▸ mem_image_of_mem g hw₂)
        (mem_sdiff.mp (ψ ⟨w₁, mem_compl.mpr hw₁⟩).property).2
    · exact congrArg Subtype.val (ψ.injective (Subtype.ext hEq))
  refine ⟨⟨f, hfinj⟩, fun _ ⟨w, hw⟩ ↦ ?_, isEmbed_of_active_agree
    (isEmbed_iff.mpr ⟨hginj, hghom.mono_right fun _ h ↦ (mem_induce_edges_iff.mp h).1⟩)
    hfinj fun w hw ↦ by have hwA : w ∈ A := hw; simp [f, hwA]⟩
  subst hw; dsimp only [Function.Embedding.coeFn_mk, f]
  by_cases hw : w ∈ A <;> simp only [hw, ↓reduceDIte]
  · exact hAgS (mem_image_of_mem g hw)
  · exact (mem_sdiff.mp (ψ ⟨w, mem_compl.mpr hw⟩).property).1

private lemma pairwise_disjoint_isEmbed_iff_subsets {ι : Type*} [Fintype W] [DecidableEq V]
    {F : UniformHypergraph r W} {H : ι → UniformHypergraph r V} :
    (∃ f : ι → W ↪ V,
        Pairwise (fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) ∧
        ∀ i, F.IsEmbed (H i) (f i)) ↔
      ∃ S : ι → Finset V,
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        ∀ i, #(S i) = Fintype.card W ∧ F.Embeds ((H i).induce (S i)) := by
  refine ⟨fun ⟨f, hdisj, hf⟩ ↦ ⟨fun i ↦ univ.image (f i), fun i j hij ↦ Finset.disjoint_left.mpr ?_,
    fun i ↦ ⟨by rw [card_image_of_injective _ (f i).injective, card_univ], embeds_iff.mpr
      ⟨f i, isEmbed_iff.mpr ⟨(f i).injective, isHom_iff.mpr fun e he ↦ mem_induce_edges_iff.mpr
        ⟨(isHom_iff.mp (isEmbed_iff.mp (hf i)).2) e he, image_subset_image (subset_univ e)⟩⟩⟩⟩⟩,
    fun ⟨S, hdisj, hS⟩ ↦ ?_⟩
  · intro _ hv₁ hv₂
    rcases mem_image.mp hv₁ with ⟨w₁, _, rfl⟩; rcases mem_image.mp hv₂ with ⟨w₂, _, hw₂⟩
    exact Set.disjoint_left.mp (hdisj hij) ⟨w₁, rfl⟩ ⟨w₂, hw₂⟩
  · choose f hfrange hfemb using fun i ↦ exists_emb_range_eq_of_embeds_induce (hS i).1 (hS i).2
    exact ⟨f, fun i j hij ↦
      (Finset.disjoint_coe.mpr (hdisj hij)).mono (hfrange i) (hfrange j), hfemb⟩

/-- Embedding `disjointCopies k F` into `H` is equivalent to having `k` pairwise-disjoint
embeddings `f : Fin k → W ↪ V` of `F` into `H`. -/
theorem embeds_disjointCopies_iff [DecidableEq V] {k : ℕ} {F : UniformHypergraph r W}
    {H : UniformHypergraph r V} :
    (disjointCopies k F).Embeds H ↔
      ∃ f : Fin k → W ↪ V,
        Pairwise (fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) ∧
        ∀ i, F.IsEmbed H (f i) := by
  classical
  constructor
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨g, hg⟩
    rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
    let f : Fin k → W ↪ V := fun i ↦ ⟨fun w ↦ g (i, w), fun _ _ h ↦ (Prod.ext_iff.mp (hginj h)).2⟩
    refine ⟨f, fun i j hij ↦ Set.disjoint_left.mpr fun _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦
      hij (Prod.ext_iff.mp (hginj (hw₁.trans hw₂.symm))).1, fun i ↦ ?_⟩
    refine isEmbed_iff.mpr ⟨(f i).injective, isHom_iff.mpr fun e he ↦ ?_⟩
    have himg : e.image (f i) =
        (e.map ⟨fun w ↦ (i, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩).image g := by
      rw [map_eq_image, image_image]; rfl
    rw [himg]; exact (isHom_iff.mp hghom) _ (mem_edges_disjointCopies_iff.mpr ⟨i, e, he, rfl⟩)
  · rintro ⟨f, hdisj, hf⟩
    let g : Fin k × W → V := fun x ↦ f x.1 x.2
    have hginj : Function.Injective g := fun ⟨i₁, w₁⟩ ⟨i₂, w₂⟩ hEq ↦ by
      by_cases hij : i₁ = i₂
      · subst hij; exact congrArg (i₁, ·) ((f i₁).injective hEq)
      · exact absurd (Set.disjoint_left.mp (hdisj hij) ⟨w₁, rfl⟩ ⟨w₂, hEq.symm⟩) False.elim
    refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rcases mem_edges_disjointCopies_iff.mp he with ⟨i, e₀, he₀, rfl⟩
    have himg :
        (e₀.map ⟨fun w ↦ (i, w), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩).image g = e₀.image (f i) := by
      rw [map_eq_image, image_image]; rfl
    rw [himg]; exact (isHom_iff.mp (isEmbed_iff.mp (hf i)).2) e₀ he₀

/-- On a finite pattern vertex type `W`, embedding `disjointCopies k F` into `H` is equivalent to
the existence of `k` pairwise-disjoint `|W|`-subsets `S i ⊆ V` each inducing a copy of `F`. -/
theorem embeds_disjointCopies_iff_subsets [Fintype W] [DecidableEq V] {k : ℕ}
    {F : UniformHypergraph r W} {H : UniformHypergraph r V} :
    (disjointCopies k F).Embeds H ↔
      ∃ S : Fin k → Finset V,
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        ∀ i, #(S i) = Fintype.card W ∧ F.Embeds (H.induce (S i)) :=
  embeds_disjointCopies_iff.trans pairwise_disjoint_isEmbed_iff_subsets

/-- The heterogeneous vertex-disjoint union `⨆ i, F i` of a family of `r`-uniform hypergraphs
`F i` on `W i`, realized on `Σ i, W i`. -/
def sigmaUnion {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*} [∀ i, DecidableEq (W i)]
    (F : ∀ i, UniformHypergraph r (W i)) : UniformHypergraph r (Σ i, W i) where
  edges := (univ : Finset ι).biUnion fun i ↦
    (F i).edges.map (Finset.mapEmbedding ⟨Sigma.mk i, sigma_mk_injective⟩).toEmbedding
  edge_card _ he := by
    rcases mem_biUnion.mp he with ⟨i, _, hi⟩; rcases mem_map.mp hi with ⟨e₀, he₀, rfl⟩
    simpa using (F i).edge_card e₀ he₀

/-- Definitional unfolding of `sigmaUnion F`. -/
lemma sigmaUnion_def {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*}
    [∀ i, DecidableEq (W i)] (F : ∀ i, UniformHypergraph r (W i)) :
    (sigmaUnion F).edges = (univ : Finset ι).biUnion fun i ↦
      (F i).edges.map (Finset.mapEmbedding ⟨Sigma.mk i, sigma_mk_injective⟩).toEmbedding := by rfl

/-- Membership characterization for edges of `sigmaUnion F`. -/
@[simp, grind =] lemma mem_edges_sigmaUnion_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → Type*} [∀ i, DecidableEq (W i)] {F : ∀ i, UniformHypergraph r (W i)}
    {e : Finset (Σ i, W i)} :
    e ∈ (sigmaUnion F).edges ↔
      ∃ i : ι, ∃ e₀ ∈ (F i).edges, e₀.map ⟨Sigma.mk i, sigma_mk_injective⟩ = e := by
  rw [sigmaUnion_def, mem_biUnion]; simp only [mem_univ, true_and, mem_map]; rfl

/-- When `1 ≤ r`, `sigmaUnion F` has `∑ i, #(F i).edges` edges. -/
theorem card_edges_sigmaUnion {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*}
    [∀ i, DecidableEq (W i)] (hr : 1 ≤ r) (F : ∀ i, UniformHypergraph r (W i)) :
    #(sigmaUnion F).edges = ∑ i : ι, #(F i).edges := by
  rw [sigmaUnion_def]
  have hdisj : Set.PairwiseDisjoint ((univ : Finset ι) : Set ι) fun i ↦
      (F i).edges.map (Finset.mapEmbedding ⟨Sigma.mk i, sigma_mk_injective⟩).toEmbedding := by
    intro i _ j _ hij; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e he₁ he₂
    rcases mem_map.mp he₁ with ⟨e₁, he₁F, rfl⟩; rcases mem_map.mp he₂ with ⟨e₂, _, hEq⟩
    rcases card_pos.mp (by rw [(F i).edge_card e₁ he₁F]; omega : 0 < #e₁) with ⟨w, hw⟩
    have hEq' : e₂.map ⟨Sigma.mk j, sigma_mk_injective⟩ =
        e₁.map ⟨Sigma.mk i, sigma_mk_injective⟩ := hEq
    rcases mem_map.mp (hEq' ▸ mem_map.mpr ⟨w, hw, rfl⟩) with ⟨_, _, hsig⟩
    exact hij (congrArg Sigma.fst hsig.symm)
  rw [card_biUnion hdisj]; exact sum_congr rfl fun _ _ ↦ card_map _

/-- Embedding `sigmaUnion F` into `H` is equivalent to having pairwise-disjoint embeddings
`f : (i : ι) → W i ↪ V` of each `F i` into `H`. -/
theorem embeds_sigmaUnion_iff {ι : Type*} [Fintype ι] [DecidableEq ι] {W : ι → Type*}
    [∀ i, DecidableEq (W i)] [DecidableEq V]
    {F : ∀ i, UniformHypergraph r (W i)} {H : UniformHypergraph r V} :
    (sigmaUnion F).Embeds H ↔
      ∃ f : (i : ι) → W i ↪ V,
        Pairwise (fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) ∧
        ∀ i, (F i).IsEmbed H (f i) := by
  constructor
  · intro hemb
    rcases embeds_iff.mp hemb with ⟨g, hg⟩
    rcases isEmbed_iff.mp hg with ⟨hginj, hghom⟩
    let f : (i : ι) → W i ↪ V := fun i ↦
      ⟨fun w ↦ g ⟨i, w⟩, fun _ _ h ↦ eq_of_heq (Sigma.ext_iff.mp (hginj h)).2⟩
    refine ⟨f, fun i j hij ↦ Set.disjoint_left.mpr fun _ ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ ↦
      hij (congrArg Sigma.fst (hginj (hw₁.trans hw₂.symm))), fun i ↦ ?_⟩
    refine isEmbed_iff.mpr ⟨(f i).injective, isHom_iff.mpr fun e he ↦ ?_⟩
    have himg : e.image (f i) = (e.map ⟨Sigma.mk i, sigma_mk_injective⟩).image g := by
      rw [map_eq_image, image_image]; rfl
    rw [himg]; exact (isHom_iff.mp hghom) _ (mem_edges_sigmaUnion_iff.mpr ⟨i, e, he, rfl⟩)
  · rintro ⟨f, hdisj, hf⟩
    let g : (Σ i, W i) → V := fun x ↦ f x.1 x.2
    have hginj : Function.Injective g := fun ⟨i₁, w₁⟩ ⟨i₂, w₂⟩ hEq ↦ by
      by_cases hij : i₁ = i₂
      · subst hij; exact Sigma.ext rfl (heq_of_eq ((f i₁).injective hEq))
      · exact absurd (Set.disjoint_left.mp (hdisj hij) ⟨w₁, rfl⟩ ⟨w₂, hEq.symm⟩) False.elim
    refine embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rcases mem_edges_sigmaUnion_iff.mp he with ⟨i, e₀, he₀, rfl⟩
    have himg : (e₀.map ⟨Sigma.mk i, sigma_mk_injective⟩).image g = e₀.image (f i) := by
      rw [map_eq_image, image_image]; rfl
    rw [himg]; exact (isHom_iff.mp (isEmbed_iff.mp (hf i)).2) e₀ he₀

/-- The **`F`-matching number** `ν(F, H)` of an `r`-uniform hypergraph `H` relative to `F`: the
supremum of `k : ℕ` such that `disjointCopies k F` embeds into `H`. -/
noncomputable def matchingNumber [DecidableEq V]
    (F : UniformHypergraph r W) (H : UniformHypergraph r V) : ℕ :=
  sSup {k : ℕ | (disjointCopies k F).Embeds H}

/-- Definitional unfolding of `F.matchingNumber H`. -/
lemma matchingNumber_def [DecidableEq V]
    (F : UniformHypergraph r W) (H : UniformHypergraph r V) :
    F.matchingNumber H = sSup {k : ℕ | (disjointCopies k F).Embeds H} := by rfl

/-- When `W` is nonempty and `W, V` are finite, `{k : ℕ | (disjointCopies k F).Embeds H}` is
bounded above by `Fintype.card V`. -/
lemma bddAbove_matchingNumber_set [Finite W] [Nonempty W] [Finite V] [DecidableEq V]
    (F : UniformHypergraph r W) (H : UniformHypergraph r V) :
    BddAbove {k : ℕ | (disjointCopies k F).Embeds H} := by
  have hW : Fintype W := Fintype.ofFinite W
  have hV : Fintype V := Fintype.ofFinite V
  refine ⟨Fintype.card V, fun k hk ↦ ?_⟩
  rcases embeds_iff.mp hk with ⟨f, hf⟩
  have hcard : Fintype.card (Fin k × W) ≤ Fintype.card V :=
    Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1
  rw [Fintype.card_prod, Fintype.card_fin] at hcard
  exact le_trans (Nat.le_mul_of_pos_right k Fintype.card_pos) hcard

private lemma embeds_disjointCopies_zero [DecidableEq V] (F : UniformHypergraph r W)
    (H : UniformHypergraph r V) : (disjointCopies 0 F).Embeds H :=
  embeds_iff.mpr ⟨fun x ↦ Fin.elim0 x.1, isEmbed_iff.mpr ⟨fun x ↦ Fin.elim0 x.1,
    isHom_iff.mpr fun _ he ↦ let ⟨i, _⟩ := mem_edges_disjointCopies_iff.mp he; Fin.elim0 i⟩⟩

private lemma embeds_disjointCopies_mono [DecidableEq V] {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {F : UniformHypergraph r W} {H : UniformHypergraph r V}
    (h : (disjointCopies k₂ F).Embeds H) : (disjointCopies k₁ F).Embeds H := by
  rcases embeds_disjointCopies_iff.mp h with ⟨f, hdisj, hf⟩
  exact embeds_disjointCopies_iff.mpr ⟨fun i ↦ f (Fin.castLE hle i),
    fun _ _ hij ↦ hdisj (fun hEq ↦ hij (Fin.castLE_injective hle hEq)), fun _ ↦ hf _⟩

/-- When `W` is nonempty, `k ≤ F.matchingNumber H ↔ (disjointCopies k F).Embeds H`. -/
theorem le_matchingNumber_iff_embeds_disjointCopies [Finite W] [Nonempty W] [Finite V]
    [DecidableEq V] {F : UniformHypergraph r W} {H : UniformHypergraph r V} {k : ℕ} :
    k ≤ F.matchingNumber H ↔ (disjointCopies k F).Embeds H :=
  have hbdd := bddAbove_matchingNumber_set F H
  ⟨fun hle ↦ embeds_disjointCopies_mono hle (Nat.sSup_mem ⟨0, embeds_disjointCopies_zero F H⟩ hbdd),
    le_csSup hbdd⟩

/-- When `W` is nonempty, `F.matchingNumber H < k ↔ ¬ (disjointCopies k F).Embeds H`. -/
theorem matchingNumber_lt_iff_not_embeds_disjointCopies [Finite W] [Nonempty W] [Finite V]
    [DecidableEq V] {F : UniformHypergraph r W} {H : UniformHypergraph r V} {k : ℕ} :
    F.matchingNumber H < k ↔ ¬ (disjointCopies k F).Embeds H := by
  rw [← not_le, le_matchingNumber_iff_embeds_disjointCopies]

private lemma embeds_disjointCopies_one_iff [DecidableEq V] {F : UniformHypergraph r W}
    {H : UniformHypergraph r V} : (disjointCopies 1 F).Embeds H ↔ F.Embeds H := by
  rw [embeds_disjointCopies_iff]
  exact ⟨fun ⟨f, _, hf⟩ ↦ embeds_iff.mpr ⟨f 0, hf 0⟩, fun hemb ↦
    let ⟨f, hf⟩ := embeds_iff.mp hemb
    ⟨fun _ ↦ ⟨f, (isEmbed_iff.mp hf).1⟩, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
      fun _ ↦ hf⟩⟩

/-- When `W` is nonempty, `F.matchingNumber H = 0 ↔ ¬ F.Embeds H`. -/
theorem matchingNumber_eq_zero_iff [Finite W] [Nonempty W] [Finite V] [DecidableEq V]
    {F : UniformHypergraph r W} {H : UniformHypergraph r V} :
    F.matchingNumber H = 0 ↔ ¬ F.Embeds H := by
  rw [← Nat.lt_one_iff, matchingNumber_lt_iff_not_embeds_disjointCopies,
    embeds_disjointCopies_one_iff]

/-- If `1 ≤ r`, `W` is nonempty, and `F` does not embed into `G`, then
`F.matchingNumber ((complete r U).join G) ≤ Fintype.card U`. -/
theorem matchingNumber_join_complete_le [Finite W] [Nonempty W] [Fintype U] [Fintype V]
    [DecidableEq U] [DecidableEq V] (hr : 1 ≤ r) {F : UniformHypergraph r W}
    {G : UniformHypergraph r V} (hG : ¬ F.Embeds G) :
    F.matchingNumber ((complete r U).join G) ≤ Fintype.card U := by
  by_contra! hlt
  rcases embeds_disjointCopies_iff.mp (le_matchingNumber_iff_embeds_disjointCopies.mp hlt) with
    ⟨f, hdisj, hf⟩
  have hnot_all : ¬ ∀ i : Fin (Fintype.card U + 1), ∃ w : W, ∃ u : U, f i w = Sum.inl u := by
    intro hall; choose w u hwu using hall
    have hu_inj : Function.Injective u := fun i₁ i₂ hEq ↦ by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj hne) ⟨w i₁, rfl⟩
        ⟨w i₂, (hwu i₂).trans (hEq ▸ (hwu i₁).symm)⟩
    have hcard := Fintype.card_le_of_injective u hu_inj; rw [Fintype.card_fin] at hcard; omega
  push Not at hnot_all; rcases hnot_all with ⟨i, hi⟩
  have hi_inr : ∀ w : W, ∃ v : V, f i w = Sum.inr v := fun w ↦ by
    cases hfiw : f i w with | inl u => exact absurd hfiw (hi w u) | inr v => exact ⟨v, rfl⟩
  choose g hg using hi_inr
  have hginj : Function.Injective g := fun w₁ w₂ hEq ↦
    (f i).injective ((hg w₁).trans (hEq ▸ (hg w₂).symm))
  refine hG (embeds_iff.mpr ⟨g, isEmbed_iff.mpr ⟨hginj, isHom_iff.mpr fun e he ↦ ?_⟩⟩)
  have hmap : (e.image g).map Function.Embedding.inr = e.image (f i) := by
    rw [map_eq_image, image_image]; exact image_congr fun w _ ↦ (hg w).symm
  rw [← inr_map_mem_edges_join_iff (U := U) (G := complete r U) hr, hmap]
  exact (isHom_iff.mp (isEmbed_iff.mp (hf i)).2) e he

/-- Corollary of `matchingNumber_join_complete_le`: if `1 ≤ r`, `W` is nonempty, and `¬ F.Embeds G`,
then `disjointCopies (|U| + 1) F` does not embed into `(complete r U).join G`. -/
theorem not_embeds_disjointCopies_succ_join_complete [Finite W] [Nonempty W] [Fintype U]
    [Fintype V] [DecidableEq U] [DecidableEq V] (hr : 1 ≤ r) {F : UniformHypergraph r W}
    {G : UniformHypergraph r V} (hG : ¬ F.Embeds G) :
    ¬ (disjointCopies (Fintype.card U + 1) F).Embeds ((complete r U).join G) :=
  matchingNumber_lt_iff_not_embeds_disjointCopies.mp
    (Nat.lt_succ_of_le (matchingNumber_join_complete_le hr hG))

/-- A family `H : ι → UniformHypergraph r V` on a shared vertex type `V` **has a rainbow
`F`-matching** if there exist pairwise vertex-disjoint embeddings `f i : W ↪ V` of `F` into
`H i`. -/
def HasRainbowMatching {ι : Type*} [DecidableEq V] (F : UniformHypergraph r W)
    (H : ι → UniformHypergraph r V) : Prop :=
  ∃ f : ι → W ↪ V,
    Pairwise (fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) ∧
    ∀ i, F.IsEmbed (H i) (f i)

/-- Definitional unfolding of `HasRainbowMatching F H`. -/
lemma hasRainbowMatching_def {ι : Type*} [DecidableEq V] (F : UniformHypergraph r W)
    (H : ι → UniformHypergraph r V) :
    HasRainbowMatching F H =
      (∃ f : ι → W ↪ V,
        Pairwise (fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) ∧
        ∀ i, F.IsEmbed (H i) (f i)) := by rfl

/-- Characterization of `HasRainbowMatching F H`. -/
@[simp, grind =] lemma hasRainbowMatching_iff {ι : Type*} [DecidableEq V]
    {F : UniformHypergraph r W} {H : ι → UniformHypergraph r V} :
    HasRainbowMatching F H ↔
      ∃ f : ι → W ↪ V,
        Pairwise (fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) ∧
        ∀ i, F.IsEmbed (H i) (f i) := Iff.rfl

/-- Subset characterization of `HasRainbowMatching F H` when `W` is finite: existence of pairwise
disjoint `|W|`-subsets `S i ⊆ V` such that `F.Embeds ((H i).induce (S i))`. -/
theorem hasRainbowMatching_iff_subsets {ι : Type*} [Fintype W] [DecidableEq V]
    {F : UniformHypergraph r W} {H : ι → UniformHypergraph r V} :
    HasRainbowMatching F H ↔
      ∃ S : ι → Finset V,
        Pairwise (fun i j ↦ Disjoint (S i) (S j)) ∧
        ∀ i, #(S i) = Fintype.card W ∧ F.Embeds ((H i).induce (S i)) :=
  hasRainbowMatching_iff.trans pairwise_disjoint_isEmbed_iff_subsets

/-- Constant-family rainbow `F`-matching on `Fin k` is equivalent to embedding `disjointCopies k F`.
-/
theorem hasRainbowMatching_const_iff_embeds_disjointCopies [DecidableEq V] {k : ℕ}
    {F : UniformHypergraph r W} {G : UniformHypergraph r V} :
    HasRainbowMatching F (fun _ : Fin k ↦ G) ↔ (disjointCopies k F).Embeds G := by
  rw [hasRainbowMatching_iff, embeds_disjointCopies_iff]

/-- A family `H : ι → UniformHypergraph r V` **has a heterogeneous rainbow `F`-matching** for
`F : ∀ i, UniformHypergraph r (W i)` if there exist pairwise vertex-disjoint embeddings
`f i : W i ↪ V` of `F i` into `H i`. -/
def HasHeteroRainbowMatching {ι : Type*} {W : ι → Type*} [DecidableEq V]
    (F : ∀ i, UniformHypergraph r (W i)) (H : ι → UniformHypergraph r V) : Prop :=
  ∃ f : (i : ι) → W i ↪ V,
    Pairwise (fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) ∧
    ∀ i, (F i).IsEmbed (H i) (f i)

/-- Definitional unfolding of `HasHeteroRainbowMatching F H`. -/
lemma hasHeteroRainbowMatching_def {ι : Type*} {W : ι → Type*} [DecidableEq V]
    (F : ∀ i, UniformHypergraph r (W i)) (H : ι → UniformHypergraph r V) :
    HasHeteroRainbowMatching F H =
      (∃ f : (i : ι) → W i ↪ V,
        Pairwise (fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) ∧
        ∀ i, (F i).IsEmbed (H i) (f i)) := by rfl

/-- Characterization of `HasHeteroRainbowMatching F H`. -/
@[simp, grind =] lemma hasHeteroRainbowMatching_iff {ι : Type*} {W : ι → Type*} [DecidableEq V]
    {F : ∀ i, UniformHypergraph r (W i)} {H : ι → UniformHypergraph r V} :
    HasHeteroRainbowMatching F H ↔
      ∃ f : (i : ι) → W i ↪ V,
        Pairwise (fun i j ↦ Disjoint (Set.range (f i)) (Set.range (f j))) ∧
        ∀ i, (F i).IsEmbed (H i) (f i) := Iff.rfl

/-- Constant-family heterogeneous rainbow matching is equivalent to embedding `sigmaUnion F`. -/
theorem hasHeteroRainbowMatching_const_iff_embeds_sigmaUnion {ι : Type*} [Fintype ι] [DecidableEq ι]
    {W : ι → Type*} [∀ i, DecidableEq (W i)] [DecidableEq V]
    {F : ∀ i, UniformHypergraph r (W i)} {G : UniformHypergraph r V} :
    HasHeteroRainbowMatching F (fun _ : ι ↦ G) ↔ (sigmaUnion F).Embeds G := by
  rw [hasHeteroRainbowMatching_iff, embeds_sigmaUnion_iff]

end MatchingAndRainbow

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- The single-edge `2`-uniform hypergraph `{{0, 1}}` on `Fin 4`. -/
def singleEdgeFin4 : UniformHypergraph 2 (Fin 4) :=
  ⟨{{0, 1}}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩

/-- The hyperedges of `singleEdgeFin4` are `{{0, 1}}`. -/
@[simp, grind =] lemma edges_singleEdgeFin4 : singleEdgeFin4.edges = {{0, 1}} := by rfl

/-- The single-edge `2`-uniform hypergraph `{{2, 3}}` on `Fin 4`. -/
def shiftedPairFin4 : UniformHypergraph 2 (Fin 4) :=
  ⟨{{2, 3}}, fun e he ↦ by rw [mem_singleton.mp he]; decide⟩

/-- The hyperedges of `shiftedPairFin4` are `{{2, 3}}`. -/
@[simp, grind =] lemma edges_shiftedPairFin4 : shiftedPairFin4.edges = {{2, 3}} := by rfl

/-- The `2`-edge star `{{0, 1}, {0, 2}}` on `Fin 3`. -/
def starTwoFin3 : UniformHypergraph 2 (Fin 3) :=
  ⟨{{0, 1}, {0, 2}}, fun e he ↦ by
    rcases mem_insert.mp he with rfl | h
    · decide
    · rw [mem_singleton.mp h]; decide⟩

/-- The hyperedges of `starTwoFin3` are `{{0, 1}, {0, 2}}`. -/
@[simp, grind =] lemma edges_starTwoFin3 : starTwoFin3.edges = {{0, 1}, {0, 2}} := by rfl

private lemma fin2_edge_eq_pair {e : Finset (Fin 2)} (he : e ∈ (complete 2 (Fin 2)).edges) :
    e = {0, 1} :=
  eq_of_subset_of_card_le (fun x _ ↦ by fin_cases x <;> simp)
    (by rw [mem_edges_complete.mp he]; decide)

/-- Non-vacuity and separation witnesses for `join`, `matchingNumber`, and `HasRainbowMatching`
on nontrivial carriers (`Fin 3`, `Fin 4`, `complete 2 (Fin 2)`). -/
theorem exists_nontrivial_join_matching_rainbow_witnesses :
    #((complete 2 (Fin 2)).join (empty 2 (Fin 2))).edges = 5 ∧
      ¬ ((complete 2 (Fin 2)).join (empty 2 (Fin 2))).IsIso (complete 2 (Fin 4)) ∧
      (complete 2 (Fin 2)).matchingNumber (complete 2 (Fin 4)) = 2 ∧
      (complete 2 (Fin 2)).matchingNumber ((complete 2 (Fin 1)).join (empty 2 (Fin 3))) = 1 ∧
      HasRainbowMatching (complete 2 (Fin 2)) ![singleEdgeFin4, shiftedPairFin4] ∧
      ¬ HasRainbowMatching (complete 2 (Fin 2)) ![singleEdgeFin4, singleEdgeFin4] := by
  have hjoin5 : #((complete 2 (Fin 2)).join (empty 2 (Fin 2))).edges = 5 := by
    rw [card_edges_join_complete (by omega) (empty 2 (Fin 2)), edges_empty, card_empty]
    simp [Nat.choose]
  let f₀ : Fin 2 ↪ Fin 4 := ⟨fun i ↦ if i = 0 then 0 else 1, by decide⟩
  let f₁ : Fin 2 ↪ Fin 4 := ⟨fun i ↦ if i = 0 then 2 else 3, by decide⟩
  have h01 : Disjoint (Set.range f₀) (Set.range f₁) :=
    Set.disjoint_left.mpr fun v ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      have hab : f₀ a = f₁ b := ha.trans hb.symm
      fin_cases a <;> fin_cases b <;>
        dsimp only [Function.Embedding.coeFn_mk, f₀, f₁] at hab <;> revert hab <;> decide
  have hdisj01 : Pairwise fun i j : Fin 2 ↦ Disjoint (Set.range (![f₀, f₁] i))
      (Set.range (![f₀, f₁] j)) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | exact h01 | exact h01.symm
  refine ⟨hjoin5, fun hiso ↦ ?_, le_antisymm ?_ ?_, le_antisymm ?_ ?_, ?_, ?_⟩
  · rcases isIso_iff.mp hiso with ⟨φ⟩
    have hcard := φ.card_edges_eq; rw [hjoin5, card_edges_complete] at hcard
    simp [Nat.choose] at hcard
  · rw [← Nat.lt_succ_iff, matchingNumber_lt_iff_not_embeds_disjointCopies]
    intro hemb; rcases embeds_iff.mp hemb with ⟨f, hf⟩
    have hcard := Fintype.card_le_of_injective f (isEmbed_iff.mp hf).1; simp at hcard
  · rw [le_matchingNumber_iff_embeds_disjointCopies, embeds_disjointCopies_iff]
    refine ⟨(![f₀, f₁] : Fin 2 → Fin 2 ↪ Fin 4), hdisj01, fun i ↦ ?_⟩
    fin_cases i <;> exact isEmbed_iff.mpr ⟨Function.Embedding.injective _,
      isHom_complete_right_of_injective (Function.Embedding.injective _)⟩
  · simpa using matchingNumber_join_complete_le (U := Fin 1) (F := complete 2 (Fin 2))
      (G := empty 2 (Fin 3)) (by omega) fun hemb ↦ by
        rcases embeds_iff.mp hemb with ⟨f, hf⟩
        have himg := (isHom_iff.mp (isEmbed_iff.mp hf).2) {0, 1}
          (by rw [mem_edges_complete]; decide)
        rw [edges_empty] at himg; exact notMem_empty _ himg
  · rw [le_matchingNumber_iff_embeds_disjointCopies, embeds_disjointCopies_one_iff]
    let f : Fin 2 → Fin 1 ⊕ Fin 3 := fun i ↦ if i = 0 then Sum.inl 0 else Sum.inr 0
    have hfinj : Function.Injective f := by decide
    refine embeds_iff.mpr ⟨f, isEmbed_iff.mpr ⟨hfinj, isHom_iff.mpr fun e he ↦ ?_⟩⟩
    rw [fin2_edge_eq_pair he]
    exact mem_edges_join_of_inl_of_inr (by rw [card_image_of_injective _ hfinj]; decide)
      ⟨0, mem_image_of_mem f (by decide : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)))⟩
      ⟨0, mem_image_of_mem f (by decide : (1 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)))⟩
  · rw [hasRainbowMatching_iff]
    refine ⟨(![f₀, f₁] : Fin 2 → Fin 2 ↪ Fin 4), hdisj01, fun i ↦ ?_⟩
    fin_cases i
    · refine isEmbed_iff.mpr ⟨f₀.injective, isHom_iff.mpr fun e he ↦ ?_⟩
      rw [fin2_edge_eq_pair he]; change ({0, 1} : Finset (Fin 2)).image f₀ ∈ singleEdgeFin4.edges
      rw [edges_singleEdgeFin4, mem_singleton]; ext x; fin_cases x <;> simp [f₀]
    · refine isEmbed_iff.mpr ⟨f₁.injective, isHom_iff.mpr fun e he ↦ ?_⟩
      rw [fin2_edge_eq_pair he]; change ({0, 1} : Finset (Fin 2)).image f₁ ∈ shiftedPairFin4.edges
      rw [edges_shiftedPairFin4, mem_singleton]; ext x; fin_cases x <;> simp [f₁]
  · rw [hasRainbowMatching_iff]; rintro ⟨f, hdisj, hf⟩
    have himg0 : ({0, 1} : Finset (Fin 2)).image (f 0) ∈ singleEdgeFin4.edges :=
      (isHom_iff.mp (isEmbed_iff.mp (hf 0)).2) _ (by rw [mem_edges_complete]; decide)
    have himg1 : ({0, 1} : Finset (Fin 2)).image (f 1) ∈ singleEdgeFin4.edges :=
      (isHom_iff.mp (isEmbed_iff.mp (hf 1)).2) _ (by rw [mem_edges_complete]; decide)
    rw [edges_singleEdgeFin4, mem_singleton] at himg0 himg1
    have h0 : ∀ i : Fin 2, ({0, 1} : Finset (Fin 2)).image (f i) = {0, 1} →
        (0 : Fin 4) ∈ Set.range (f i) := fun i hi ↦ by
      rcases mem_image.mp (hi ▸ (by decide : (0 : Fin 4) ∈ ({0, 1} : Finset (Fin 4)))) with
        ⟨w, _, hw⟩
      exact ⟨w, hw⟩
    exact Set.disjoint_left.mp (hdisj (by decide : (0 : Fin 2) ≠ 1)) (h0 0 himg0) (h0 1 himg1)

end Witnesses

end TauCeti.UniformHypergraph
