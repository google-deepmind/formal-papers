module

public import PaperLib.Combinatorics.SimpleGraph.UnlabeledAsymptotics

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Vertex Decks, Deck Overlap, and the Reconstruction Conjecture

Reusable graph-reconstruction infrastructure built on `SimpleGraph.UnlabeledGraph`:

1. **Vertex-deleted cards and decks (`def:sg_vertex_deck`, `prop:sg_vertex_deck_basic`)**:
   `SimpleGraph.vertexCard`, `SimpleGraph.unlabeledGraphOf`, `SimpleGraph.unlabeledCard`,
   `SimpleGraph.vertexDeck`, card counts, isomorphism characterizations, and deck invariance.
2. **Deck overlap and maximum overlap (`def:sg_deck_overlap`, `prop:sg_deck_overlap`)**:
   `SimpleGraph.deckOverlap`, `SimpleGraph.maxDeckOverlap`, `SimpleGraph.ReconstructionConjecture`,
   symmetry, upper bound `b(G, H) ≤ |V|`, isomorphism invariance, matching-to-overlap lower bound
   via `Multiset.le_inter`, attainability of `maxDeckOverlap n` for `2 ≤ n`, and equivalence
   between `ReconstructionConjecture` and `∀ n ≥ 3, maxDeckOverlap n ≤ n - 1`.
3. **Degree multisets and small-order witnesses (`def:sg_degree_multiset`,
   `prop:sg_vertex_deck_witnesses`)**: `SimpleGraph.degreeMultiset`,
   `SimpleGraph.SameDegreeSequence`, isomorphism invariance, exact small-order values
   `maxDeckOverlap 0 = 0`, `maxDeckOverlap 1 = 0`, `maxDeckOverlap 2 = 2`, `maxDeckOverlap 3 = 2`,
   and the `n = 2` sharpness witness for `n ≥ 3` in the Reconstruction Conjecture.

## Main declarations

* `SimpleGraph.vertexCard`, `SimpleGraph.unlabeledGraphOf`, `SimpleGraph.unlabeledCard`,
  `SimpleGraph.vertexDeck`, `SimpleGraph.card_vertexDeck`, `SimpleGraph.unlabeledCard_eq_iff`,
  `SimpleGraph.Iso.vertexDeck_eq`
* `SimpleGraph.deckOverlap`, `SimpleGraph.deckOverlap_comm`, `SimpleGraph.deckOverlap_le_card`,
  `SimpleGraph.deckOverlap_congr`, `SimpleGraph.le_deckOverlap_of_injOn`
* `SimpleGraph.maxDeckOverlap`, `SimpleGraph.maxDeckOverlap_le`,
  `SimpleGraph.le_maxDeckOverlap_of_not_iso`,
  `SimpleGraph.exists_not_iso_deckOverlap_eq_maxDeckOverlap`
* `SimpleGraph.ReconstructionConjecture`,
  `SimpleGraph.reconstructionConjecture_iff_forall_maxDeckOverlap_le`
* `SimpleGraph.degreeMultiset`, `SimpleGraph.SameDegreeSequence`,
  `SimpleGraph.Iso.degreeMultiset_eq`, `SimpleGraph.Iso.sameDegreeSequence`
* `SimpleGraph.maxDeckOverlap_zero`, `SimpleGraph.maxDeckOverlap_one`,
  `SimpleGraph.maxDeckOverlap_two`, `SimpleGraph.maxDeckOverlap_three`

## References

* Sergey Ivanov, *Nonisomorphic Graphs Can Share an Arbitrarily Large Fraction of Their
  Vertex-Deleted Cards*, arXiv:2608.11930 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### Vertex-Deleted Cards and Decks -/

section CardsAndDecks

variable {V W : Type*}

/-- The vertex-deleted card `G - v`, defined as the subgraph of `G` induced on `{w : V | w ≠ v}`.
-/
def vertexCard (G : SimpleGraph V) (v : V) : SimpleGraph {w : V // w ≠ v} :=
  G.induce {w : V | w ≠ v}

/-- Definitional unfolding lemma for `SimpleGraph.vertexCard`. -/
theorem vertexCard_def (G : SimpleGraph V) (v : V) :
    G.vertexCard v = G.induce {w : V | w ≠ v} := rfl

@[simp, grind =]
theorem vertexCard_adj (G : SimpleGraph V) (v : V) (x y : {w : V // w ≠ v}) :
    (G.vertexCard v).Adj x y ↔ G.Adj x.val y.val := Iff.rfl

/-- An isomorphism `G ≃g H` restricts to a card isomorphism `G - v ≃g H - e v`. -/
def Iso.vertexCard {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (v : V) :
    G.vertexCard v ≃g H.vertexCard (e v) where
  toFun x := ⟨e x.val, fun h ↦ x.property (e.injective h)⟩
  invFun y := ⟨e.symm y.val, fun h ↦ y.property (by simpa using congrArg e h)⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv y := Subtype.ext (e.apply_symm_apply y.val)
  map_rel_iff' := by
    intro x y
    exact e.map_rel_iff

/-- Cardinality of `{w : V // w ≠ v}` equals `Fintype.card V - 1`. -/
lemma card_subtype_ne_eq [Fintype V] (v : V) [Fintype {w : V // w ≠ v}] :
    Fintype.card {w : V // w ≠ v} = Fintype.card V - 1 := by
  classical
  have hc : Fintype.card {w : V // w ≠ v} = Fintype.card {w : V // ¬ (w = v)} :=
    Fintype.card_congr (Equiv.refl _)
  rw [hc, Fintype.card_subtype_compl]
  have h1 : Fintype.card {w : V // w = v} = 1 := Fintype.card_unique
  rw [h1]

/-- The isomorphism class in `UnlabeledGraph (Fintype.card V)` represented by a finite graph `G`.
-/
noncomputable def unlabeledGraphOf [Fintype V] (G : SimpleGraph V) :
    UnlabeledGraph (Fintype.card V) :=
  Quotient.mk (isoSetoid (Fin (Fintype.card V))) (G.overFin rfl)

/-- Definitional unfolding lemma for `SimpleGraph.unlabeledGraphOf`. -/
theorem unlabeledGraphOf_def [Fintype V] (G : SimpleGraph V) :
    unlabeledGraphOf G = Quotient.mk (isoSetoid (Fin (Fintype.card V))) (G.overFin rfl) := rfl

private lemma cast_unlabeledGraph_eq {m n : ℕ} (h : m = n) (G : SimpleGraph (Fin n)) :
    (h ▸ Quotient.mk (isoSetoid (Fin n)) G : UnlabeledGraph m) =
      Quotient.mk (isoSetoid (Fin m)) (G.comap (Fin.cast h)) := by
  subst h
  apply Quotient.sound
  exact (isoSetoid_iff G (G.comap (Fin.cast rfl))).mpr
    ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := by intro x y; simp }⟩

/-- Two finite graphs on types of equal cardinality have the same `UnlabeledGraph` class iff they
are isomorphic. -/
theorem unlabeledGraphOf_eq_iff [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (hc : Fintype.card V = Fintype.card W) :
    (unlabeledGraphOf G : UnlabeledGraph (Fintype.card V)) =
      hc ▸ (unlabeledGraphOf H : UnlabeledGraph (Fintype.card W)) ↔ Nonempty (G ≃g H) := by
  rw [unlabeledGraphOf_def, unlabeledGraphOf_def, cast_unlabeledGraph_eq hc, Quotient.eq,
    isoSetoid_iff]
  have eH : H.overFin rfl ≃g (H.overFin rfl).comap (Fin.cast hc) :=
    { toEquiv := (finCongr hc).symm
      map_rel_iff' := by intro x y; simp }
  constructor
  · rintro ⟨e⟩
    exact ⟨(G.overFinIso rfl).trans (e.trans (eH.symm.trans (H.overFinIso rfl).symm))⟩
  · rintro ⟨e⟩
    exact ⟨(G.overFinIso rfl).symm.trans (e.trans ((H.overFinIso rfl).trans eH))⟩

/-- Same-vertex-type specialization of `SimpleGraph.unlabeledGraphOf_eq_iff`. -/
@[simp, grind =]
theorem unlabeledGraphOf_eq_iff_same [Fintype V] (G H : SimpleGraph V) :
    unlabeledGraphOf G = unlabeledGraphOf H ↔ Nonempty (G ≃g H) :=
  unlabeledGraphOf_eq_iff (G := G) (H := H) rfl

/-- The unlabeled card `[G - v]` in `UnlabeledGraph (Fintype.card V - 1)`. -/
noncomputable def unlabeledCard [Fintype V] (G : SimpleGraph V) (v : V) :
    UnlabeledGraph (Fintype.card V - 1) := by
  classical
  exact Quotient.mk (isoSetoid (Fin (Fintype.card V - 1)))
    ((G.vertexCard v).overFin (card_subtype_ne_eq v))

/-- Any bijection `e : Fin (Fintype.card V - 1) ≃ {w : V // w ≠ v}` computes `G.unlabeledCard v`
as the isomorphism class of `(G.vertexCard v).comap e`. -/
theorem unlabeledCard_eq_mk_comap [Fintype V] (G : SimpleGraph V) (v : V)
    (e : Fin (Fintype.card V - 1) ≃ {w : V // w ≠ v}) :
    G.unlabeledCard v =
      Quotient.mk (isoSetoid (Fin (Fintype.card V - 1))) ((G.vertexCard v).comap e) := by
  classical
  dsimp [unlabeledCard]
  apply Quotient.sound
  have h1 : (G.vertexCard v).overFin (card_subtype_ne_eq v) ≃g G.vertexCard v :=
    ((G.vertexCard v).overFinIso _).symm
  have h2 : G.vertexCard v ≃g (G.vertexCard v).comap e :=
    { toEquiv := e.symm
      map_rel_iff' := by intro x y; simp }
  exact ⟨h1.trans h2⟩

private lemma exists_equiv_fin_card_sub_one [Fintype V] (v : V) :
    Nonempty (Fin (Fintype.card V - 1) ≃ {w : V // w ≠ v}) := by
  classical
  exact ⟨(Fintype.equivFinOfCardEq (card_subtype_ne_eq v)).symm⟩

/-- Two vertex-deleted cards `G - v` and `H - w` yield the same unlabeled card iff they are
isomorphic. -/
@[simp, grind =]
theorem unlabeledCard_eq_iff [Fintype V] (G H : SimpleGraph V) (v w : V) :
    G.unlabeledCard v = H.unlabeledCard w ↔ Nonempty (G.vertexCard v ≃g H.vertexCard w) := by
  obtain ⟨eG⟩ := exists_equiv_fin_card_sub_one v
  obtain ⟨eH⟩ := exists_equiv_fin_card_sub_one w
  rw [unlabeledCard_eq_mk_comap G v eG, unlabeledCard_eq_mk_comap H w eH,
    Quotient.eq, isoSetoid_iff]
  have isoG : (G.vertexCard v).comap eG ≃g G.vertexCard v :=
    { toEquiv := eG, map_rel_iff' := by intro x y; simp }
  have isoH : (H.vertexCard w).comap eH ≃g H.vertexCard w :=
    { toEquiv := eH, map_rel_iff' := by intro x y; simp }
  constructor
  · rintro ⟨e⟩
    exact ⟨isoG.symm.trans (e.trans isoH)⟩
  · rintro ⟨e⟩
    exact ⟨isoG.trans (e.trans isoH.symm)⟩

/-- Cross-type characterization of card isomorphism via `unlabeledCard`. -/
theorem unlabeledCard_eq_iff_of_card [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) (hc : Fintype.card V = Fintype.card W) (v : V) (w : W) :
    (G.unlabeledCard v : UnlabeledGraph (Fintype.card V - 1)) =
      (congrArg (· - 1) hc) ▸ (H.unlabeledCard w : UnlabeledGraph (Fintype.card W - 1)) ↔
      Nonempty (G.vertexCard v ≃g H.vertexCard w) := by
  obtain ⟨eG⟩ := exists_equiv_fin_card_sub_one v
  obtain ⟨eH⟩ := exists_equiv_fin_card_sub_one w
  rw [unlabeledCard_eq_mk_comap G v eG, unlabeledCard_eq_mk_comap H w eH,
    cast_unlabeledGraph_eq (congrArg (· - 1) hc), Quotient.eq, isoSetoid_iff]
  have isoG : (G.vertexCard v).comap eG ≃g G.vertexCard v :=
    { toEquiv := eG, map_rel_iff' := by intro x y; simp }
  have isoH : (H.vertexCard w).comap eH ≃g H.vertexCard w :=
    { toEquiv := eH, map_rel_iff' := by intro x y; simp }
  have eCast : (H.vertexCard w).comap eH ≃g
      ((H.vertexCard w).comap eH).comap (Fin.cast (congrArg (· - 1) hc)) :=
    { toEquiv := (finCongr (congrArg (· - 1) hc)).symm
      map_rel_iff' := by intro x y; simp }
  constructor
  · rintro ⟨e⟩
    exact ⟨isoG.symm.trans (e.trans (eCast.symm.trans isoH))⟩
  · rintro ⟨e⟩
    exact ⟨isoG.trans (e.trans (isoH.symm.trans eCast))⟩

/-- An isomorphism `e : G ≃g H` preserves unlabeled cards at `v` and `e v`. -/
theorem Iso.unlabeledCard_eq [Fintype V] {G H : SimpleGraph V} (e : G ≃g H) (v : V) :
    G.unlabeledCard v = H.unlabeledCard (e v) :=
  (unlabeledCard_eq_iff G H v (e v)).mpr ⟨e.vertexCard v⟩

/-- The vertex deck `D(G)` of a finite simple graph `G`: the multiset of unlabeled vertex-deleted
cards `{G.unlabeledCard v : v ∈ V}`. -/
noncomputable def vertexDeck [Fintype V] (G : SimpleGraph V) :
    Multiset (UnlabeledGraph (Fintype.card V - 1)) :=
  (Finset.univ : Finset V).val.map G.unlabeledCard

/-- Definitional unfolding lemma for `SimpleGraph.vertexDeck`. -/
theorem vertexDeck_def [Fintype V] (G : SimpleGraph V) :
    G.vertexDeck = (Finset.univ : Finset V).val.map G.unlabeledCard := rfl

/-- The cardinality of the vertex deck `G.vertexDeck` equals `Fintype.card V`. -/
@[simp, grind =]
theorem card_vertexDeck [Fintype V] (G : SimpleGraph V) :
    G.vertexDeck.card = Fintype.card V := by
  rw [vertexDeck_def, Multiset.card_map, ← Finset.card_def, Finset.card_univ]

private lemma univ_val_map_equiv [Fintype V] [Fintype W] (e : V ≃ W) :
    (Finset.univ : Finset V).val.map (e : V → W) = (Finset.univ : Finset W).val := by
  classical
  rw [← Finset.image_val_of_injOn (f := (e : V → W)) (fun x _ y _ h ↦ e.injective h)]
  congr 1
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm w, e.apply_symm_apply w⟩⟩

/-- Isomorphic graphs on the same finite vertex type have identical vertex decks. -/
theorem Iso.vertexDeck_eq [Fintype V] {G H : SimpleGraph V} (e : G ≃g H) :
    G.vertexDeck = H.vertexDeck := by
  rw [vertexDeck_def, vertexDeck_def]
  conv_rhs => rw [← univ_val_map_equiv e.toEquiv, Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ ↦ e.unlabeledCard_eq v

private lemma eq_cast_multiset_of_map_cast {m n : ℕ} (h : m = n)
    (A : Multiset (UnlabeledGraph m)) (B : Multiset (UnlabeledGraph n))
    (hAB : A = B.map (fun C ↦ (h ▸ C : UnlabeledGraph m))) :
    A = h ▸ B := by
  cases h
  simpa using hAB

/-- Isomorphic graphs across possibly distinct finite vertex types have equal vertex decks after
transporting along the cardinality equality. -/
theorem Iso.vertexDeck_eq_of_equiv [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) :
    (G.vertexDeck : Multiset (UnlabeledGraph (Fintype.card V - 1))) =
      (congrArg (· - 1) (Fintype.card_congr e.toEquiv)) ▸
        (H.vertexDeck : Multiset (UnlabeledGraph (Fintype.card W - 1))) := by
  have hc : Fintype.card V = Fintype.card W := Fintype.card_congr e.toEquiv
  refine eq_cast_multiset_of_map_cast (congrArg (· - 1) hc) G.vertexDeck H.vertexDeck ?_
  rw [vertexDeck_def, vertexDeck_def, ← univ_val_map_equiv e.toEquiv,
    Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun v _ ↦ ?_
  exact (unlabeledCard_eq_iff_of_card G H hc v (e v)).mpr ⟨e.vertexCard v⟩

end CardsAndDecks

/-! ### Deck Overlap, Maximum Overlap, and the Reconstruction Conjecture -/

section OverlapAndReconstruction

variable {V W : Type*}

/-- The common-card overlap `b(G, H) = |D(G) ∩ D(H)|` between two simple graphs on the same
finite vertex type `V`, where intersection respects card multiplicity. -/
noncomputable def deckOverlap [Fintype V] (G H : SimpleGraph V) : ℕ :=
  (G.vertexDeck ∩ H.vertexDeck).card

/-- Definitional unfolding lemma for `SimpleGraph.deckOverlap`. -/
theorem deckOverlap_def [Fintype V] (G H : SimpleGraph V) :
    G.deckOverlap H = (G.vertexDeck ∩ H.vertexDeck).card := rfl

/-- Deck overlap is symmetric: `b(G, H) = b(H, G)`. -/
theorem deckOverlap_comm [Fintype V] (G H : SimpleGraph V) :
    G.deckOverlap H = H.deckOverlap G := by
  rw [deckOverlap_def, deckOverlap_def, Multiset.inter_comm]

/-- Deck overlap is bounded above by the number of vertices: `b(G, H) ≤ |V|`. -/
theorem deckOverlap_le_card [Fintype V] (G H : SimpleGraph V) :
    G.deckOverlap H ≤ Fintype.card V := by
  rw [deckOverlap_def]
  calc (G.vertexDeck ∩ H.vertexDeck).card ≤ G.vertexDeck.card :=
        Multiset.card_le_card Multiset.inter_le_left
    _ = Fintype.card V := G.card_vertexDeck

/-- A graph has full overlap `|V|` with itself. -/
@[simp]
theorem deckOverlap_self [Fintype V] (G : SimpleGraph V) :
    G.deckOverlap G = Fintype.card V := by
  rw [deckOverlap_def, le_antisymm Multiset.inter_le_left (Multiset.le_inter le_rfl le_rfl),
    card_vertexDeck]

private lemma cast_multiset_card_inter {m n : ℕ} (h : m = n)
    (s t : Multiset (UnlabeledGraph n)) :
    ((h ▸ s : Multiset (UnlabeledGraph m)) ∩ (h ▸ t : Multiset (UnlabeledGraph m))).card =
      (s ∩ t).card := by
  cases h
  rfl

/-- Deck overlap is invariant under graph isomorphisms (even across distinct vertex types of equal
cardinality). -/
theorem deckOverlap_congr [Fintype V] [Fintype W] {G₁ G₂ : SimpleGraph V}
    {H₁ H₂ : SimpleGraph W} (e₁ : G₁ ≃g H₁) (e₂ : G₂ ≃g H₂) :
    G₁.deckOverlap G₂ = H₁.deckOverlap H₂ := by
  have h1 := Iso.vertexDeck_eq_of_equiv e₁
  have h2 := Iso.vertexDeck_eq_of_equiv e₂
  have hcard : Fintype.card V - 1 = Fintype.card W - 1 :=
    congrArg (· - 1) (Fintype.card_congr e₁.toEquiv)
  have h1' : (G₁.vertexDeck : Multiset (UnlabeledGraph (Fintype.card V - 1))) =
      hcard ▸ (H₁.vertexDeck : Multiset (UnlabeledGraph (Fintype.card W - 1))) := h1
  have h2' : (G₂.vertexDeck : Multiset (UnlabeledGraph (Fintype.card V - 1))) =
      hcard ▸ (H₂.vertexDeck : Multiset (UnlabeledGraph (Fintype.card W - 1))) := h2
  rw [deckOverlap_def, deckOverlap_def, h1', h2']
  exact cast_multiset_card_inter hcard H₁.vertexDeck H₂.vertexDeck

/-- Matching-to-overlap lower bound: if `S : Finset V` admits a map `ι : V → V` injective on `S`
such that `G - v ≃g H - ι v` for every `v ∈ S`, then `|S| ≤ b(G, H)`. -/
theorem le_deckOverlap_of_injOn [Fintype V] {G H : SimpleGraph V} {S : Finset V} {ι : V → V}
    (hι : Set.InjOn ι S) (hiso : ∀ v ∈ S, Nonempty (G.vertexCard v ≃g H.vertexCard (ι v))) :
    S.card ≤ G.deckOverlap H := by
  classical
  let M : Multiset (UnlabeledGraph (Fintype.card V - 1)) := S.val.map G.unlabeledCard
  have hMG : M ≤ G.vertexDeck := by
    rw [vertexDeck_def]
    exact Multiset.map_le_map (Finset.val_le_iff_val_subset.mpr (Finset.subset_univ S))
  have hMH : M ≤ H.vertexDeck := by
    have hM_eq : M = S.val.map (fun v ↦ H.unlabeledCard (ι v)) := by
      refine Multiset.map_congr rfl fun v hv ↦ ?_
      exact (unlabeledCard_eq_iff G H v (ι v)).mpr (hiso v (Finset.mem_def.mpr hv))
    have hsub : (S.image ι).val ≤ (Finset.univ : Finset V).val :=
      Finset.val_le_iff_val_subset.mpr (Finset.subset_univ _)
    have hmap :
        S.val.map (fun v ↦ H.unlabeledCard (ι v)) = (S.image ι).val.map H.unlabeledCard := by
      rw [Finset.image_val_of_injOn hι, Multiset.map_map]
      rfl
    rw [hM_eq, hmap, vertexDeck_def]
    exact Multiset.map_le_map hsub
  have hle : M ≤ G.vertexDeck ∩ H.vertexDeck := Multiset.le_inter hMG hMH
  calc S.card = M.card := by simp [M]
    _ ≤ (G.vertexDeck ∩ H.vertexDeck).card := Multiset.card_le_card hle
    _ = G.deckOverlap H := (deckOverlap_def G H).symm

/-- Cross-type matching-to-overlap lower bound along a vertex bijection `eVW : V ≃ W`. -/
theorem le_deckOverlap_of_injOn_equiv [Fintype V] {G : SimpleGraph V}
    {H : SimpleGraph W} (eVW : V ≃ W) {S : Finset V} {ι : V → W} (hι : Set.InjOn ι S)
    (hiso : ∀ v ∈ S, Nonempty (G.vertexCard v ≃g H.vertexCard (ι v))) :
    S.card ≤ G.deckOverlap (H.comap eVW) := by
  refine le_deckOverlap_of_injOn (ι := fun v ↦ eVW.symm (ι v))
    (fun x hx y hy hxy ↦ hι hx hy (eVW.symm.injective hxy)) fun v hv ↦ ?_
  obtain ⟨φ⟩ := hiso v hv
  let ψ : H.vertexCard (ι v) ≃g (H.comap eVW).vertexCard (eVW.symm (ι v)) :=
    { toFun := fun x ↦ ⟨eVW.symm x.val, fun h ↦ x.property (by simpa using congrArg eVW h)⟩
      invFun := fun y ↦ ⟨eVW y.val, fun h ↦ y.property (by simpa using congrArg eVW.symm h)⟩
      left_inv := fun x ↦ Subtype.ext (eVW.apply_symm_apply x.val)
      right_inv := fun y ↦ Subtype.ext (eVW.symm_apply_apply y.val)
      map_rel_iff' := by intro x y; simp }
  exact ⟨φ.trans ψ⟩

/-- The maximum deck overlap `B(n)` among all pairs of nonisomorphic simple graphs on `Fin n`
(equal to `0` when `n ≤ 1`, since all graphs on at most `1` vertex are isomorphic). -/
noncomputable def maxDeckOverlap (n : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ G H : SimpleGraph (Fin n), IsEmpty (G ≃g H) ∧ G.deckOverlap H = k}

/-- Definitional unfolding lemma for `SimpleGraph.maxDeckOverlap`. -/
theorem maxDeckOverlap_def (n : ℕ) :
    maxDeckOverlap n =
      sSup {k : ℕ | ∃ G H : SimpleGraph (Fin n), IsEmpty (G ≃g H) ∧ G.deckOverlap H = k} :=
  rfl

private lemma deckOverlap_set_bddAbove (n : ℕ) :
    BddAbove {k : ℕ | ∃ G H : SimpleGraph (Fin n), IsEmpty (G ≃g H) ∧ G.deckOverlap H = k} :=
  ⟨n, fun _ ⟨G, H, _, hk⟩ ↦ hk ▸ (G.deckOverlap_le_card H).trans_eq (Fintype.card_fin n)⟩

/-- Upper bound `B(n) ≤ n`. -/
theorem maxDeckOverlap_le (n : ℕ) : maxDeckOverlap n ≤ n := by
  by_cases hne :
      {k : ℕ | ∃ G H : SimpleGraph (Fin n), IsEmpty (G ≃g H) ∧ G.deckOverlap H = k}.Nonempty
  · exact csSup_le hne fun _ ⟨G, H, _, hk⟩ ↦
      hk ▸ (G.deckOverlap_le_card H).trans_eq (Fintype.card_fin n)
  · rw [maxDeckOverlap_def, Set.not_nonempty_iff_eq_empty.mp hne, sSup_empty]
    exact Nat.zero_le n

/-- Any pair of nonisomorphic simple graphs on `Fin n` satisfies `b(G, H) ≤ B(n)`. -/
theorem le_maxDeckOverlap_of_not_iso {n : ℕ} {G H : SimpleGraph (Fin n)} (hne : IsEmpty (G ≃g H)) :
    G.deckOverlap H ≤ maxDeckOverlap n :=
  le_csSup (deckOverlap_set_bddAbove n) ⟨G, H, hne, rfl⟩

/-- Transported form of `le_maxDeckOverlap_of_not_iso` for arbitrary finite vertex types of
cardinality `n`. -/
theorem le_maxDeckOverlap_of_not_iso_of_card [Fintype V] {n : ℕ} (hc : Fintype.card V = n)
    {G H : SimpleGraph V} (hne : IsEmpty (G ≃g H)) :
    G.deckOverlap H ≤ maxDeckOverlap n := by
  have hne' : IsEmpty (G.overFin hc ≃g H.overFin hc) :=
    ⟨fun e ↦ hne.false ((G.overFinIso hc).trans (e.trans (H.overFinIso hc).symm))⟩
  rw [deckOverlap_congr (G.overFinIso hc) (H.overFinIso hc)]
  exact le_maxDeckOverlap_of_not_iso hne'

/-- For every `n ≥ 2`, the supremum `maxDeckOverlap n` is attained by a pair of nonisomorphic
simple graphs on `Fin n`. -/
theorem exists_not_iso_deckOverlap_eq_maxDeckOverlap {n : ℕ} (hn : 2 ≤ n) :
    ∃ G H : SimpleGraph (Fin n), IsEmpty (G ≃g H) ∧ G.deckOverlap H = maxDeckOverlap n := by
  have hbot_top : IsEmpty ((⊥ : SimpleGraph (Fin n)) ≃g (⊤ : SimpleGraph (Fin n))) := by
    refine ⟨fun e ↦ ?_⟩
    let v0 : Fin n := ⟨0, by omega⟩
    let v1 : Fin n := ⟨1, by omega⟩
    have h01 : v0 ≠ v1 := by
      intro h
      have hv := congrArg Fin.val h
      simp [v0, v1] at hv
    have hadj : (⊤ : SimpleGraph (Fin n)).Adj (e v0) (e v1) := by simp [e.injective.ne h01]
    exact e.map_rel_iff.mp hadj
  have hne :
      {k : ℕ | ∃ G H : SimpleGraph (Fin n), IsEmpty (G ≃g H) ∧ G.deckOverlap H = k}.Nonempty :=
    ⟨_, ⊥, ⊤, hbot_top, rfl⟩
  exact Nat.sSup_mem hne (deckOverlap_set_bddAbove n)

/-- **Kelly–Ulam Vertex Reconstruction Conjecture**: every finite simple graph on at least three
vertices is determined up to isomorphism by its vertex deck. Equivalently, any two graphs on the
same finite vertex set of size at least `3` with identical vertex decks are isomorphic.

Literature: P. J. Kelly (1957), *A congruence theorem for trees*, Pacific J. Math. 7(1), 961–968;
S. M. Ulam (1960), *A Collection of Mathematical Problems*, Interscience, p. 29. -/
def ReconstructionConjecture : Prop :=
  ∀ (n : ℕ) (G H : SimpleGraph (Fin n)), 3 ≤ n → G.vertexDeck = H.vertexDeck → Nonempty (G ≃g H)

/-- Definitional unfolding lemma for `SimpleGraph.ReconstructionConjecture`. -/
theorem reconstructionConjecture_def :
    ReconstructionConjecture =
      (∀ (n : ℕ) (G H : SimpleGraph (Fin n)),
        3 ≤ n → G.vertexDeck = H.vertexDeck → Nonempty (G ≃g H)) := rfl

private lemma vertexDeck_overFin_eq_of_eq {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hc : Fintype.card V = Fintype.card V) (hdeck : G.vertexDeck = H.vertexDeck) :
    (G.overFin hc).vertexDeck = (H.overFin hc).vertexDeck := by
  have he1 := Iso.vertexDeck_eq_of_equiv (G.overFinIso hc).symm
  have he2 := Iso.vertexDeck_eq_of_equiv (H.overFinIso hc).symm
  have hc1 : Fintype.card (Fin (Fintype.card V)) - 1 = Fintype.card V - 1 :=
    congrArg (· - 1) (Fintype.card_congr (G.overFinIso hc).symm.toEquiv)
  have hcast : ∀ (x y : Multiset (UnlabeledGraph (Fintype.card V - 1))),
      x = y → (hc1 ▸ x : Multiset (UnlabeledGraph (Fintype.card (Fin (Fintype.card V)) - 1))) =
        (hc1 ▸ y : Multiset (UnlabeledGraph (Fintype.card (Fin (Fintype.card V)) - 1))) := by
    intro x y hxy
    rw [hxy]
  rw [he1, he2]
  exact hcast G.vertexDeck H.vertexDeck hdeck

/-- Equivalence characterizing `SimpleGraph.ReconstructionConjecture` over arbitrary finite vertex
types of cardinality at least `3`. -/
theorem reconstructionConjecture_iff_forall_fintype :
    ReconstructionConjecture ↔
      ∀ {V : Type} [Fintype V] (G H : SimpleGraph V),
        3 ≤ Fintype.card V → G.vertexDeck = H.vertexDeck → Nonempty (G ≃g H) := by
  constructor
  · intro hrc V _ G H hcard hdeck
    let hc : Fintype.card V = Fintype.card V := rfl
    have hfin : (G.overFin hc).vertexDeck = (H.overFin hc).vertexDeck :=
      vertexDeck_overFin_eq_of_eq hc hdeck
    obtain ⟨e⟩ := hrc (Fintype.card V) (G.overFin hc) (H.overFin hc) hcard hfin
    exact ⟨(G.overFinIso hc).trans (e.trans (H.overFinIso hc).symm)⟩
  · intro h n G H hn hdeck
    exact h G H (by simpa using hn) hdeck

private lemma deckOverlap_eq_card_iff_vertexDeck_eq [Fintype V] (G H : SimpleGraph V) :
    G.deckOverlap H = Fintype.card V ↔ G.vertexDeck = H.vertexDeck := by
  constructor
  · intro h
    have hle1 : G.vertexDeck ∩ H.vertexDeck ≤ G.vertexDeck := Multiset.inter_le_left
    have hle2 : G.vertexDeck ∩ H.vertexDeck ≤ H.vertexDeck := Multiset.inter_le_right
    have heq1 : G.vertexDeck ∩ H.vertexDeck = G.vertexDeck :=
      Multiset.eq_of_le_of_card_le hle1 (by rw [← deckOverlap_def, h, card_vertexDeck])
    have heq2 : G.vertexDeck ∩ H.vertexDeck = H.vertexDeck :=
      Multiset.eq_of_le_of_card_le hle2 (by rw [← deckOverlap_def, h, card_vertexDeck])
    exact heq1.symm.trans heq2
  · intro h
    rw [deckOverlap_def, h, le_antisymm Multiset.inter_le_left (Multiset.le_inter le_rfl le_rfl),
      card_vertexDeck]

/-- The Reconstruction Conjecture holds if and only if `B(n) ≤ n - 1` for every `n ≥ 3`. -/
theorem reconstructionConjecture_iff_forall_maxDeckOverlap_le :
    ReconstructionConjecture ↔ ∀ n : ℕ, 3 ≤ n → maxDeckOverlap n ≤ n - 1 := by
  constructor
  · intro hrc n hn
    obtain ⟨G, H, hne, hcard⟩ := exists_not_iso_deckOverlap_eq_maxDeckOverlap (by omega : 2 ≤ n)
    have hlt : G.deckOverlap H < n := by
      have hle : G.deckOverlap H ≤ n :=
        (G.deckOverlap_le_card H).trans_eq (Fintype.card_fin n)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hdeck : G.vertexDeck = H.vertexDeck :=
        (deckOverlap_eq_card_iff_vertexDeck_eq G H).mp (heq.trans (Fintype.card_fin n).symm)
      obtain ⟨e⟩ := hrc n G H hn hdeck
      exact hne.false e
    omega
  · intro hbound n G H hn hdeck
    by_contra hnot
    have hne : IsEmpty (G ≃g H) := ⟨fun e ↦ hnot ⟨e⟩⟩
    have hcov : G.deckOverlap H = n :=
      ((deckOverlap_eq_card_iff_vertexDeck_eq G H).mpr hdeck).trans (Fintype.card_fin n)
    have hle : n ≤ maxDeckOverlap n := hcov.symm.trans_le (le_maxDeckOverlap_of_not_iso hne)
    have hupp := hbound n hn
    omega

end OverlapAndReconstruction

/-! ### Degree Multisets and Equal Degree Sequences -/

section DegreeMultiset

variable {V W : Type*}

/-- The degree multiset `degSeq(G)` of a finite simple graph `G`, defined as the multiset of
neighborhood cardinalities `{(G.neighborSet v).ncard : v ∈ V}`. -/
noncomputable def degreeMultiset [Fintype V] (G : SimpleGraph V) : Multiset ℕ :=
  (Finset.univ : Finset V).val.map (fun v ↦ (G.neighborSet v).ncard)

/-- Definitional unfolding lemma for `SimpleGraph.degreeMultiset`. -/
theorem degreeMultiset_def [Fintype V] (G : SimpleGraph V) :
    G.degreeMultiset = (Finset.univ : Finset V).val.map (fun v ↦ (G.neighborSet v).ncard) := rfl

/-- When `DecidableRel G.Adj` is available, `G.degreeMultiset` equals the multiset of `G.degree v`.
-/
theorem degreeMultiset_eq_map_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.degreeMultiset = (Finset.univ : Finset V).val.map (fun v ↦ G.degree v) := by
  rw [degreeMultiset_def]
  exact Multiset.map_congr rfl fun v _ ↦ G.ncard_neighborSet v

/-- The cardinality of `G.degreeMultiset` equals `Fintype.card V`. -/
@[simp, grind =]
theorem card_degreeMultiset [Fintype V] (G : SimpleGraph V) :
    G.degreeMultiset.card = Fintype.card V := by
  rw [degreeMultiset_def, Multiset.card_map, ← Finset.card_def, Finset.card_univ]

/-- Two finite simple graphs `G` and `H` (possibly on distinct vertex types) have the same degree
sequence if their degree multisets are equal. -/
def SameDegreeSequence [Fintype V] [Fintype W] (G : SimpleGraph V) (H : SimpleGraph W) : Prop :=
  G.degreeMultiset = H.degreeMultiset

/-- Definitional unfolding lemma for `SimpleGraph.SameDegreeSequence`. -/
theorem sameDegreeSequence_def [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    SameDegreeSequence G H = (G.degreeMultiset = H.degreeMultiset) := rfl

/-- Equivalence characterization of `SimpleGraph.SameDegreeSequence`. -/
@[simp, grind =]
theorem sameDegreeSequence_iff [Fintype V] [Fintype W] (G : SimpleGraph V)
    (H : SimpleGraph W) :
    SameDegreeSequence G H ↔ G.degreeMultiset = H.degreeMultiset := Iff.rfl

/-- Symmetry of `SimpleGraph.SameDegreeSequence`. -/
theorem sameDegreeSequence_symm [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (h : SameDegreeSequence G H) : SameDegreeSequence H G := h.symm

/-- Transitivity of `SimpleGraph.SameDegreeSequence`. -/
theorem sameDegreeSequence_trans {U : Type*} [Fintype V] [Fintype W] [Fintype U]
    {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
    (h1 : SameDegreeSequence G H) (h2 : SameDegreeSequence H K) : SameDegreeSequence G K :=
  h1.trans h2

/-- Isomorphic finite simple graphs have equal degree multisets. -/
theorem Iso.degreeMultiset_eq [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : G.degreeMultiset = H.degreeMultiset := by
  classical
  rw [degreeMultiset_eq_map_degree G, degreeMultiset_eq_map_degree H]
  rw [← univ_val_map_equiv e.toEquiv, Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ ↦ (e.degree_eq v).symm

/-- Isomorphic finite simple graphs have the same degree sequence. -/
theorem Iso.sameDegreeSequence [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : SameDegreeSequence G H :=
  e.degreeMultiset_eq

/-- If there is a bijection `e : V ≃ W` preserving neighbor-set cardinalities pointwise, then `G`
and `H` have the same degree sequence. -/
theorem sameDegreeSequence_of_equiv_ncard [Fintype V] [Fintype W] {G : SimpleGraph V}
    {H : SimpleGraph W} (e : V ≃ W)
    (hdeg : ∀ v : V, (G.neighborSet v).ncard = (H.neighborSet (e v)).ncard) :
    SameDegreeSequence G H := by
  rw [sameDegreeSequence_def, degreeMultiset_def, degreeMultiset_def]
  rw [← univ_val_map_equiv e, Multiset.map_map]
  exact Multiset.map_congr rfl fun v _ ↦ hdeg v

end DegreeMultiset

/-! ### Small-Order and Non-Vacuity Witnesses -/

section Witnesses

private lemma maxDeckOverlap_eq_zero_of_subsingleton {n : ℕ} (hn : n ≤ 1) :
    maxDeckOverlap n = 0 := by
  have hsub : Subsingleton (SimpleGraph (Fin n)) := by
    constructor
    intro G H
    ext u v
    have huv : u = v := by omega
    subst huv
    simp
  have hempty :
      {k : ℕ | ∃ G H : SimpleGraph (Fin n), IsEmpty (G ≃g H) ∧ G.deckOverlap H = k} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro G H hne
    exact False.elim (hne.false (Subsingleton.elim G H ▸ Iso.refl))
  rw [maxDeckOverlap_def, hempty, sSup_empty]
  rfl

/-- On `0` vertices, all graphs are isomorphic, so `maxDeckOverlap 0 = 0`. -/
@[simp]
theorem maxDeckOverlap_zero : maxDeckOverlap 0 = 0 :=
  maxDeckOverlap_eq_zero_of_subsingleton (by omega)

/-- On `1` vertex, all graphs are isomorphic, so `maxDeckOverlap 1 = 0`. -/
@[simp]
theorem maxDeckOverlap_one : maxDeckOverlap 1 = 0 :=
  maxDeckOverlap_eq_zero_of_subsingleton (by omega)

/-- On `2` vertices, `⊥` and `⊤` are nonisomorphic and share both `1`-vertex cards, so
`maxDeckOverlap 2 = 2` (showing `3 ≤ n` is sharp in `ReconstructionConjecture`). -/
theorem maxDeckOverlap_two : maxDeckOverlap 2 = 2 := by
  have hle : maxDeckOverlap 2 ≤ 2 := maxDeckOverlap_le 2
  have hbot_top : IsEmpty ((⊥ : SimpleGraph (Fin 2)) ≃g (⊤ : SimpleGraph (Fin 2))) := by
    refine ⟨fun e ↦ ?_⟩
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj (e 0) (e 1) := by
      simp [e.injective.ne (by decide : (0 : Fin 2) ≠ 1)]
    exact (e.map_rel_iff.mp hadj)
  have hge : 2 ≤ (⊥ : SimpleGraph (Fin 2)).deckOverlap (⊤ : SimpleGraph (Fin 2)) := by
    simpa using le_deckOverlap_of_injOn (G := (⊥ : SimpleGraph (Fin 2)))
      (H := (⊤ : SimpleGraph (Fin 2))) (S := Finset.univ) (ι := id)
      (fun _ _ _ _ h ↦ h) fun v _ ↦ ⟨{
        toFun := fun x ↦ ⟨x.val, x.property⟩
        invFun := fun y ↦ ⟨y.val, y.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          intro x y
          have hx := x.property
          have hy := y.property
          have hxy : x.val = y.val := by omega
          simp [Subtype.ext hxy] }⟩
  have h2 := le_maxDeckOverlap_of_not_iso hbot_top
  omega

private def edge01Fin3 : SimpleGraph (Fin 3) :=
  SimpleGraph.fromRel (fun a b ↦ a = 0 ∧ b = 1)

private lemma edge01Fin3_adj (a b : Fin 3) :
    edge01Fin3.Adj a b ↔ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by
  constructor
  · rintro ⟨hne, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨by decide, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨by decide, Or.inr ⟨rfl, rfl⟩⟩

private lemma sum_edgeSet_ncard_vertexCard {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ∑ v : Fin n, (G.vertexCard v).edgeSet.ncard = (n - 2) * G.edgeFinset.card := by
  classical
  have hcard_eq : ∀ v : Fin n,
      (G.vertexCard v).edgeSet.ncard = Fintype.card (G.vertexCard v).edgeSet := fun v ↦ by
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  simp_rw [hcard_eq]
  let P := {p : Sym2 (Fin n) × Fin n // p.1 ∈ G.edgeFinset ∧ p.2 ∉ p.1}
  have lhs_eq : ∑ v : Fin n, Fintype.card (G.vertexCard v).edgeSet = Fintype.card P := by
    let Q := Σ v : Fin n, (G.vertexCard v).edgeSet
    have hQ : Fintype.card Q = ∑ v : Fin n, Fintype.card (G.vertexCard v).edgeSet := by
      rw [Fintype.card_sigma]
    rw [← hQ]
    refine Fintype.card_congr
      { toFun := fun ⟨v, e, he⟩ ↦
          ⟨(e.map Subtype.val, v), by
            rw [mem_edgeFinset]
            induction e using Sym2.ind with
            | _ x y => exact he,
            by
              induction e using Sym2.ind with
              | _ x y =>
                simp only [Sym2.map_mk, Sym2.mem_iff, not_or]
                exact ⟨x.property.symm, y.property.symm⟩⟩
        invFun := fun ⟨⟨e, v⟩, heG, hv⟩ ↦
          ⟨v, e.attachWith fun u hu ↦ fun huv ↦ hv (huv ▸ hu), by
            rw [mem_edgeFinset] at heG
            induction e using Sym2.ind with
            | _ x y => exact heG⟩
        left_inv := fun ⟨v, e, he⟩ ↦ by
          refine Sigma.ext rfl (heq_of_eq (Subtype.ext ?_))
          induction e using Sym2.ind with
          | _ x y => rfl
        right_inv := fun ⟨⟨e, v⟩, heG, hv⟩ ↦ by
          refine Subtype.ext (Prod.ext ?_ rfl)
          induction e using Sym2.ind with
          | _ x y => rfl }
  have rhs_eq : (n - 2) * G.edgeFinset.card = Fintype.card P := by
    let R := Σ e : G.edgeFinset, {v : Fin n // v ∉ (e : Sym2 (Fin n))}
    have hR : Fintype.card R = (n - 2) * G.edgeFinset.card := by
      rw [Fintype.card_sigma, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      rw [← Finset.sum_coe_sort G.edgeFinset]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      have hsub : Fintype.card {v : Fin n // v ∉ (e : Sym2 (Fin n))} =
          n - (e : Sym2 (Fin n)).toFinset.card := by
        have hcomp := Fintype.card_subtype_compl (fun v : Fin n ↦ v ∈ (e : Sym2 (Fin n)))
        have h1 : Fintype.card {v : Fin n // v ∈ (e : Sym2 (Fin n))} =
            (e : Sym2 (Fin n)).toFinset.card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun ⟨v, hv⟩ ↦ ⟨v, Sym2.mem_toFinset.mpr hv⟩
              invFun := fun ⟨v, hv⟩ ↦ ⟨v, Sym2.mem_toFinset.mp hv⟩
              left_inv := fun _ ↦ rfl
              right_inv := fun _ ↦ rfl }
        simp [Fintype.card_fin, h1, hcomp]
      rw [hsub, G.card_toFinset_mem_edgeFinset e]
    rw [← hR]
    refine Fintype.card_congr
      { toFun := fun ⟨⟨e, he⟩, ⟨v, hv⟩⟩ ↦ ⟨(e, v), he, hv⟩
        invFun := fun ⟨⟨e, v⟩, he, hv⟩ ↦ ⟨⟨e, he⟩, ⟨v, hv⟩⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  exact lhs_eq.trans rhs_eq.symm

private lemma edgeSet_ncard_eq_of_iso {U₁ U₂ : Type}
    {A : SimpleGraph U₁} {B : SimpleGraph U₂} (φ : A ≃g B) :
    A.edgeSet.ncard = B.edgeSet.ncard := by
  change Nat.card A.edgeSet = Nat.card B.edgeSet
  refine Nat.card_congr
    { toFun := fun ⟨e, he⟩ ↦ ⟨e.map φ, by
        induction e using Sym2.ind with
        | _ x y => exact φ.map_rel_iff.mpr he⟩
      invFun := fun ⟨e, he⟩ ↦ ⟨e.map φ.symm, by
        induction e using Sym2.ind with
        | _ x y => exact φ.symm.map_rel_iff.mpr he⟩
      left_inv := fun ⟨e, he⟩ ↦ by
        refine Subtype.ext ?_
        induction e using Sym2.ind with
        | _ x y => simp
      right_inv := fun ⟨e, he⟩ ↦ by
        refine Subtype.ext ?_
        induction e using Sym2.ind with
        | _ x y => simp }

private lemma card_edgeFinset_eq_of_vertexDeck_eq {n : ℕ} (hn : 3 ≤ n)
    {G H : SimpleGraph (Fin n)} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (hdeck : G.vertexDeck = H.vertexDeck) :
    G.edgeFinset.card = H.edgeFinset.card := by
  classical
  let cardEdges : UnlabeledGraph (Fintype.card (Fin n) - 1) → ℕ :=
    Quotient.lift (fun K ↦ K.edgeSet.ncard) fun K₁ K₂ h ↦ by
      obtain ⟨e⟩ := (isoSetoid_iff K₁ K₂).mp h
      exact edgeSet_ncard_eq_of_iso e
  have hmap_sum : (G.vertexDeck.map cardEdges).sum = (H.vertexDeck.map cardEdges).sum := by
    rw [hdeck]
  have hsum_val : ∀ K : SimpleGraph (Fin n),
      (K.vertexDeck.map cardEdges).sum = ∑ v : Fin n, (K.vertexCard v).edgeSet.ncard := by
    intro K
    rw [vertexDeck_def, Multiset.map_map, ← Finset.sum_eq_multiset_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    change cardEdges (K.unlabeledCard v) = (K.vertexCard v).edgeSet.ncard
    obtain ⟨e⟩ := exists_equiv_fin_card_sub_one v
    rw [unlabeledCard_eq_mk_comap K v e]
    dsimp [cardEdges]
    let iso : (K.vertexCard v).comap e ≃g K.vertexCard v :=
      { toEquiv := e, map_rel_iff' := by intro x y; simp }
    exact edgeSet_ncard_eq_of_iso iso
  rw [hsum_val G, hsum_val H, sum_edgeSet_ncard_vertexCard G,
    sum_edgeSet_ncard_vertexCard H] at hmap_sum
  have hn2 : 0 < n - 2 := by omega
  exact Nat.eq_of_mul_eq_mul_left hn2 hmap_sum

private lemma mem_three_pairs_of_not_isDiag {e : Sym2 (Fin 3)} (he : ¬ e.IsDiag) :
    e ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := by
  induction e using Sym2.ind with
  | _ x y =>
    have hxy : x ≠ y := by simpa using he
    fin_cases x <;> fin_cases y <;> simp_all [Sym2.eq_swap]

private lemma edgeFinset_subset_three_pairs (K : SimpleGraph (Fin 3)) [DecidableRel K.Adj] :
    K.edgeFinset ⊆ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := fun _ he ↦
  mem_three_pairs_of_not_isDiag (K.not_isDiag_of_mem_edgeFinset (Finset.mem_coe.mpr he))

private lemma edgeFinset_fin3_iso_edge01 {K : SimpleGraph (Fin 3)} [DecidableRel K.Adj]
    (hcard : K.edgeFinset.card = 1) : Nonempty (K ≃g edge01Fin3) := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.mp hcard
  have hmem : e ∈ ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) :=
    edgeFinset_subset_three_pairs K (by rw [he]; exact Finset.mem_singleton_self e)
  have hedge : ∀ u v : Fin 3, K.Adj u v ↔ s(u, v) = e := fun u v ↦ by
    rw [← mem_edgeSet, ← mem_edgeFinset, he, Finset.mem_singleton]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl
  · refine ⟨{ toEquiv := Equiv.refl _, map_rel_iff' := ?_ }⟩
    intro u v
    rw [Equiv.refl_apply, Equiv.refl_apply, hedge, edge01Fin3_adj]
    fin_cases u <;> fin_cases v <;> decide
  · refine ⟨{ toEquiv := Equiv.swap 1 2, map_rel_iff' := ?_ }⟩
    intro u v
    rw [hedge, edge01Fin3_adj]
    fin_cases u <;> fin_cases v <;> decide
  · refine ⟨{ toEquiv := Equiv.swap 0 2, map_rel_iff' := ?_ }⟩
    intro u v
    rw [hedge, edge01Fin3_adj]
    fin_cases u <;> fin_cases v <;> decide

private lemma card_edgeFinset_add_compl_fin3 (K : SimpleGraph (Fin 3)) [DecidableRel K.Adj] :
    K.edgeFinset.card + Kᶜ.edgeFinset.card = 3 := by
  classical
  have hdisj : Disjoint K.edgeFinset Kᶜ.edgeFinset := by
    rw [disjoint_edgeFinset]
    exact disjoint_compl_right
  have hunion : K.edgeFinset ∪ Kᶜ.edgeFinset =
      ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) := by
    refine Finset.eq_of_subset_of_card_le
      (Finset.union_subset (edgeFinset_subset_three_pairs K) (edgeFinset_subset_three_pairs Kᶜ)) ?_
    have hsub : ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))) ⊆
        K.edgeFinset ∪ Kᶜ.edgeFinset := fun e he ↦ by
      have hnd : ¬ e.IsDiag := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        rcases he with rfl | rfl | rfl <;> decide
      by_cases hmem : e ∈ K.edgeSet
      · exact Finset.mem_union_left _ (mem_edgeFinset.mpr hmem)
      · refine Finset.mem_union_right _ (mem_edgeFinset.mpr ?_)
        induction e using Sym2.ind with
        | _ u v =>
          have huv : u ≠ v := by simpa using hnd
          exact ⟨huv, fun hadj ↦ hmem hadj⟩
    exact Finset.card_le_card hsub
  have h3 : ({s(0, 1), s(0, 2), s(1, 2)} : Finset (Sym2 (Fin 3))).card = 3 := by decide
  rw [← Finset.card_union_of_disjoint hdisj, hunion, h3]

/-- On `3` vertices, `⊥` and the single-edge graph share `2` cards while Kelly's edge-count
reconstruction lemma forces any `3`-vertex pair sharing all `3` cards to have equal edge counts
and hence be isomorphic; thus `maxDeckOverlap 3 = 2`. -/
theorem maxDeckOverlap_three : maxDeckOverlap 3 = 2 := by
  classical
  have hle : maxDeckOverlap 3 ≤ 2 := by
    refine csSup_le ?_ fun k ⟨G, H, hne, hk⟩ ↦ ?_
    · refine ⟨(⊥ : SimpleGraph (Fin 3)).deckOverlap ⊤, ⊥, ⊤, ⟨fun e ↦ ?_⟩, rfl⟩
      have hadj : (⊤ : SimpleGraph (Fin 3)).Adj (e 0) (e 1) := by
        simp [e.injective.ne (by decide : (0 : Fin 3) ≠ 1)]
      exact e.map_rel_iff.mp hadj
    · have h3 : G.deckOverlap H ≤ 3 :=
        (G.deckOverlap_le_card H).trans_eq (Fintype.card_fin 3)
      by_contra hgt
      have hdeck : G.vertexDeck = H.vertexDeck := by
        rw [← deckOverlap_eq_card_iff_vertexDeck_eq, Fintype.card_fin]
        omega
      have hedges : G.edgeFinset.card = H.edgeFinset.card :=
        card_edgeFinset_eq_of_vertexDeck_eq (by omega) hdeck
      have hcard_edges_iso : ∀ A B : SimpleGraph (Fin 3), ∀ [DecidableRel A.Adj]
          [DecidableRel B.Adj], A.edgeFinset.card = B.edgeFinset.card → Nonempty (A ≃g B) := by
        intro A B _ _ hAB
        have hsumA := card_edgeFinset_add_compl_fin3 A
        have hsumB := card_edgeFinset_add_compl_fin3 B
        have hA_le : A.edgeFinset.card ≤ 3 := by omega
        interval_cases hcardA : A.edgeFinset.card
        · have hA0 : A = ⊥ := edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp hcardA)
          have hB0 : B = ⊥ :=
            edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp (by omega : B.edgeFinset.card = 0))
          rw [hA0, hB0]; exact ⟨Iso.refl⟩
        · obtain ⟨eA⟩ := edgeFinset_fin3_iso_edge01 hcardA
          obtain ⟨eB⟩ := edgeFinset_fin3_iso_edge01 (by omega : B.edgeFinset.card = 1)
          exact ⟨eA.trans eB.symm⟩
        · obtain ⟨eA⟩ := edgeFinset_fin3_iso_edge01 (by omega : Aᶜ.edgeFinset.card = 1)
          obtain ⟨eB⟩ := edgeFinset_fin3_iso_edge01 (by omega : Bᶜ.edgeFinset.card = 1)
          have hcompl : Aᶜ ≃g Bᶜ := eA.trans eB.symm
          refine ⟨{ toEquiv := hcompl.toEquiv, map_rel_iff' := ?_ }⟩
          intro u v
          by_cases huv : u = v
          · subst huv; simp
          · have hc := @RelIso.map_rel_iff _ _ _ _ hcompl u v
            simp only [compl_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq, huv, not_false_eq_true,
              true_and] at hc
            tauto
        · have hA3 : Aᶜ = ⊥ := edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp (by omega))
          have hB3 : Bᶜ = ⊥ := edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp (by omega))
          have hAtop : A = ⊤ := by simpa using congrArg Compl.compl hA3
          have hBtop : B = ⊤ := by simpa using congrArg Compl.compl hB3
          rw [hAtop, hBtop]; exact ⟨Iso.refl⟩
      obtain ⟨e⟩ := hcard_edges_iso G H hedges
      exact hne.false e
  have hne01 : IsEmpty ((⊥ : SimpleGraph (Fin 3)) ≃g edge01Fin3) := by
    refine ⟨fun e ↦ ?_⟩
    have h01 : edge01Fin3.Adj 0 1 := (edge01Fin3_adj 0 1).mpr (Or.inl ⟨rfl, rfl⟩)
    exact (e.symm.map_rel_iff.mpr h01)
  have hge2 : 2 ≤ (⊥ : SimpleGraph (Fin 3)).deckOverlap edge01Fin3 := by
    have hcardS : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
    rw [← hcardS]
    refine le_deckOverlap_of_injOn (G := (⊥ : SimpleGraph (Fin 3))) (H := edge01Fin3)
      (S := {0, 1}) (ι := id) (fun _ _ _ _ h ↦ h) fun v hv ↦ ?_
    refine ⟨{
      toFun := fun x ↦ ⟨x.val, x.property⟩
      invFun := fun y ↦ ⟨y.val, y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro x y
        simp only [vertexCard_adj, bot_adj, edge01Fin3_adj]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        have hx := x.property
        have hy := y.property
        rcases hv with rfl | rfl <;> constructor <;> intro h <;> simp_all }⟩
  have h2 := le_maxDeckOverlap_of_not_iso hne01
  omega

end Witnesses

end SimpleGraph
