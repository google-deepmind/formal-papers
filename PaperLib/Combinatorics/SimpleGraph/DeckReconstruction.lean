/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.Domination.Contraction
public import PaperLib.Combinatorics.SimpleGraph.VertexDeck
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-!
# Common Cards, Recognizability, Component Bounds, and Myrvold's Connectivity Theorem

This module develops cross-universe common-card and recognizability infrastructure on top of the
canonical `SimpleGraph.UnlabeledGraph`, `SimpleGraph.unlabeledCard`, `SimpleGraph.vertexDeck`,
and `SimpleGraph.deckOverlap` API in `PaperLib.Combinatorics.SimpleGraph.VertexDeck`, together
with card-degree/component invariants and Myrvold's connectivity theorem:
1. **Common cards, recognizability, and reconstructibility**: `SimpleGraph.HasCommonCards`,
   `SimpleGraph.IsRecognizableFromCards`, `SimpleGraph.IsReconstructible`, and the exact
   equivalence between vertex-deck multiset intersection / `deckOverlap` and paired
   vertex-deleted isomorphisms (`SimpleGraph.card_inter_vertexDeck_ge_iff_hasCommonCards`,
   `SimpleGraph.le_deckOverlap_iff_hasCommonCards`).
2. **Card-degree-edge invariants**: edge deletion counts under `SimpleGraph.deleteVertex`, the
   degree-edge balance equation for isomorphic cards
   (`degree_add_card_edgeFinset_eq_of_deleteVertex`), and connected-component counts under vertex
   deletion.
3. **Connected-graph component bounds**: a finite connected graph `G` on `n` vertices has at most
   `n / (k + 1)` cards containing a connected component of size `k < n / 2` (and at most `2`
   when `2 * k = n` and `1 ≤ k`).
4. **Myrvold's connectivity theorem**: a connected graph and a disconnected graph on `n` vertices
   share at most `n / 2 + 1` common cards, so connectivity is recognizable from any `n / 2 + 2`
   cards (`SimpleGraph.not_hasCommonCards_of_connected_not_connected`,
   `SimpleGraph.connected_isRecognizableFromCards`).

## Main declarations

* `SimpleGraph.HasCommonCards`, `SimpleGraph.hasCommonCards_def`,
  `SimpleGraph.hasCommonCards_iff`, `SimpleGraph.HasCommonCards.symm`,
  `SimpleGraph.HasCommonCards.mono`, `SimpleGraph.HasCommonCards.le_card_left`,
  `SimpleGraph.HasCommonCards.le_card_right`, `SimpleGraph.HasCommonCards.card_vert_eq`,
  `SimpleGraph.card_inter_vertexDeck_ge_iff_hasCommonCards`,
  `SimpleGraph.le_deckOverlap_iff_hasCommonCards`, `SimpleGraph.IsRecognizableFromCards`,
  `SimpleGraph.isRecognizableFromCards_def`, `SimpleGraph.IsRecognizableFromCards.mono`,
  `SimpleGraph.IsReconstructible`, `SimpleGraph.isReconstructible_def`,
  `SimpleGraph.isReconstructible_iff`
* `SimpleGraph.card_edgeFinset_deleteVertex_add_degree`,
  `SimpleGraph.degree_add_card_edgeFinset_eq_of_deleteVertex`,
  `SimpleGraph.degree_eq_of_deleteVertex_iso`,
  `SimpleGraph.Iso.connectedComponent_toSimpleGraph_iso`, `SimpleGraph.deleteVertexHom`,
  `SimpleGraph.card_connectedComponent_le_deleteVertex_add_one`,
  `SimpleGraph.card_connectedComponent_le_deleteVertex_of_exists_adj`,
  `SimpleGraph.card_connectedComponent_deleteVertex_eq_of_adj_reachable`,
  `SimpleGraph.card_connectedComponent_deleteVertex_add_one_of_degree_zero`
* `SimpleGraph.card_deleteVertex_component_card_eq_le`,
  `SimpleGraph.card_deleteVertex_component_iso_le`,
  `SimpleGraph.card_deleteVertex_component_card_eq_half_le_two`
* `SimpleGraph.not_hasCommonCards_of_connected_not_connected`,
  `SimpleGraph.connected_isRecognizableFromCards`
* Concrete witnesses: `SimpleGraph.hasCommonCards_top_fin3_pathGraph3`,
  `SimpleGraph.not_isReconstructible_of_not_iso_le_deckOverlap`,
  `SimpleGraph.not_isReconstructible_top_fin2`,
  `SimpleGraph.exists_not_isReconstructible_fin_two`

## References

* Gabriëlle Zwaneveld, *Recognizing Trees From Incomplete Decks*, arXiv:2311.16665 (2023)
  (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Common Cards, Recognizability, and Vertex-Deck Equivalence -/

section DeckAndCommonCards

/-- Graphs `G` and `H` share at least `k` **common cards** if there exist `k`-element subsets
`S ⊆ V(G)`, `T ⊆ V(H)` and a bijection `φ : S ≃ T` matching isomorphic vertex-deleted cards. -/
@[expose]
def HasCommonCards {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) : Prop :=
  ∃ (S : Finset V) (T : Finset W) (φ : S ≃ T),
    S.card = k ∧ ∀ v : S, Nonempty (G.deleteVertex v.val ≃g H.deleteVertex (φ v).val)

/-- Definitional unfolding of `SimpleGraph.HasCommonCards`. -/
theorem hasCommonCards_def {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    G.HasCommonCards H k =
      ∃ (S : Finset V) (T : Finset W) (φ : S ≃ T),
        S.card = k ∧ ∀ v : S, Nonempty (G.deleteVertex v.val ≃g H.deleteVertex (φ v).val) := rfl

/-- Equivalence characterization of `SimpleGraph.HasCommonCards`. -/
theorem hasCommonCards_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    G.HasCommonCards H k ↔
      ∃ (S : Finset V) (T : Finset W) (φ : S ≃ T),
        S.card = k ∧ ∀ v : S, Nonempty (G.deleteVertex v.val ≃g H.deleteVertex (φ v).val) := Iff.rfl

/-- Symmetry of `HasCommonCards`. -/
theorem HasCommonCards.symm {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (h : G.HasCommonCards H k) : H.HasCommonCards G k := by
  obtain ⟨S, T, φ, hcard, hiso⟩ := h
  refine ⟨T, S, φ.symm, (Fintype.card_coe T ▸ Fintype.card_coe S ▸
    (Fintype.card_congr φ).symm).trans hcard, fun w ↦ ?_⟩
  obtain ⟨e⟩ := hiso (φ.symm w)
  have hw : (φ (φ.symm w)).val = w.val := congrArg Subtype.val (φ.apply_symm_apply w)
  rw [← hw]
  exact ⟨e.symm⟩

/-- Downward monotonicity of `HasCommonCards` in the number of cards `k`. -/
theorem HasCommonCards.mono {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : G.HasCommonCards H k₂) : G.HasCommonCards H k₁ := by
  classical
  obtain ⟨S, T, φ, hcard, hiso⟩ := h
  obtain ⟨S', hS'S, hS'card⟩ := Finset.exists_subset_card_eq (hcard ▸ hk)
  let T' : Finset W := T.filter fun w ↦ ∃ (v : S), v.val ∈ S' ∧ (φ v).val = w
  have hbij : ∀ v : S', ∃ hw : (φ ⟨v.val, hS'S v.property⟩).val ∈ T', True := fun v ↦
    ⟨Finset.mem_filter.mpr ⟨(φ ⟨v.val, hS'S v.property⟩).property, ⟨⟨v.val, hS'S v.property⟩,
        v.property, rfl⟩⟩, trivial⟩
  let f : S' → T' := fun v ↦ ⟨(φ ⟨v.val, hS'S v.property⟩).val, (hbij v).choose⟩
  have hf_inj : Function.Injective f := fun v₁ v₂ heq ↦ by
    have h1 : (φ ⟨v₁.val, hS'S v₁.property⟩).val = (φ ⟨v₂.val, hS'S v₂.property⟩).val :=
      congrArg (Subtype.val : ↥T' → W) heq
    have h2 : (⟨v₁.val, hS'S v₁.property⟩ : S) = ⟨v₂.val, hS'S v₂.property⟩ :=
        φ.injective (Subtype.ext h1)
    exact Subtype.ext (congrArg (Subtype.val : ↥S → V) h2)
  have hf_surj : Function.Surjective f := fun ⟨w, hw⟩ ↦ by
    obtain ⟨_, ⟨v, hvS', rfl⟩⟩ := Finset.mem_filter.mp hw
    exact ⟨⟨v.val, hvS'⟩, Subtype.ext rfl⟩
  refine ⟨S', T', Equiv.ofBijective f ⟨hf_inj, hf_surj⟩, hS'card, fun v ↦ ?_⟩
  change Nonempty (G.deleteVertex v.val ≃g H.deleteVertex (f v).val)
  exact hiso ⟨v.val, hS'S v.property⟩

/-- Upper bound on `k` from vertex cardinality. -/
theorem HasCommonCards.le_card_left {V W : Type*} [Fintype V]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (h : G.HasCommonCards H k) :
    k ≤ Fintype.card V := by
  obtain ⟨S, _, _, rfl, _⟩ := h
  exact Finset.card_le_univ S

/-- Upper bound on `k` from right vertex cardinality. -/
theorem HasCommonCards.le_card_right {V W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ} (h : G.HasCommonCards H k) :
    k ≤ Fintype.card W :=
  h.symm.le_card_left

private lemma map_finset_val_eq_univ_map {α β : Type*} (S : Finset α) (f : α → β) :
    S.val.map f = (Finset.univ : Finset S).val.map (fun x : S ↦ f x.val) := by
  classical
  have huniv :
      ((Finset.univ : Finset S).map ⟨Subtype.val, Subtype.val_injective⟩ : Finset α) = S := by
    ext x; simp
  conv_lhs => rw [← huniv]
  change ((Finset.univ : Finset S).val.map Subtype.val).map f = _
  rw [Multiset.map_map]
  rfl

private lemma unlabeledCard_eq_cast_iff {V W : Type*} [Fintype V] [Fintype W]
    (hcard : Fintype.card V = Fintype.card W) (G : SimpleGraph V) (H : SimpleGraph W)
    (v : V) (w : W) :
    (G.unlabeledCard v : UnlabeledGraph (Fintype.card V - 1)) =
      ((congrArg (· - 1) hcard) ▸ (H.unlabeledCard w : UnlabeledGraph (Fintype.card W - 1))) ↔
        Nonempty (G.deleteVertex v ≃g H.deleteVertex w) :=
  unlabeledCard_eq_iff_of_card G H hcard v w

private lemma exists_pairing_of_le_vertexDeck {V W : Type*} [Fintype V] [Fintype W]
    (hcard : Fintype.card V = Fintype.card W) (G : SimpleGraph V) (H : SimpleGraph W)
    (M : Multiset (UnlabeledGraph (Fintype.card V - 1)))
    (hMG : M ≤ G.vertexDeck)
    (hMH : M ≤ H.vertexDeck.map
      (fun C ↦ (congrArg (· - 1) hcard ▸ C : UnlabeledGraph (Fintype.card V - 1)))) :
    ∃ (S : Finset V) (T : Finset W) (φ : S ≃ T),
      S.val.map G.unlabeledCard = M ∧
      ∀ v : S, Nonempty (G.deleteVertex v.val ≃g H.deleteVertex (φ v).val) := by
  classical
  let castH : W → UnlabeledGraph (Fintype.card V - 1) :=
    fun w ↦ congrArg (· - 1) hcard ▸ (H.unlabeledCard w : UnlabeledGraph (Fintype.card W - 1))
  induction M using Multiset.induction_on with
  | empty =>
    exact ⟨∅, ∅, Equiv.equivOfIsEmpty ↥(∅ : Finset V) ↥(∅ : Finset W), rfl,
      fun v ↦ (Finset.notMem_empty _ v.property).elim⟩
  | @cons x M ih =>
    have hMG' : M ≤ G.vertexDeck := le_trans (Multiset.le_cons_self M x) hMG
    have hMH' : M ≤ H.vertexDeck.map
        (fun C ↦ (congrArg (· - 1) hcard ▸ C : UnlabeledGraph (Fintype.card V - 1))) :=
      le_trans (Multiset.le_cons_self M x) hMH
    have hMH_cast : Multiset.cons x M ≤ Finset.univ.val.map castH := by
      simpa [vertexDeck_def, Multiset.map_map, castH, Function.comp_def] using hMH
    obtain ⟨S, T, φ, hSM, hiso⟩ := ih hMG' hMH'
    have hcountG : M.count x + 1 ≤ (Finset.univ.filter fun v ↦ G.unlabeledCard v = x).card := by
      have h1 := Multiset.count_le_of_le x hMG
      simp only [Multiset.count_cons_self, vertexDeck_def, Multiset.count_map] at h1
      simpa only [Finset.card_def, Finset.filter_val, eq_comm] using h1
    have hcountH : M.count x + 1 ≤ (Finset.univ.filter fun w ↦ castH w = x).card := by
      have h1 := Multiset.count_le_of_le x hMH_cast
      simp only [Multiset.count_cons_self, Multiset.count_map] at h1
      simpa only [Finset.card_def, Finset.filter_val, eq_comm] using h1
    have hS_cnt : (S.filter fun v ↦ G.unlabeledCard v = x).card = M.count x := by
      have h := congrArg (Multiset.count x) hSM
      simp only [Multiset.count_map] at h
      simpa only [Finset.card_def, Finset.filter_val, eq_comm] using h
    have hST : T.val.map castH = S.val.map G.unlabeledCard := by
      rw [map_finset_val_eq_univ_map S G.unlabeledCard, map_finset_val_eq_univ_map T castH,
        ← Finset.map_univ_equiv φ]
      change ((Finset.univ.val.map φ).map fun w : T ↦ castH w.val) = _
      rw [Multiset.map_map]
      exact (Multiset.map_congr rfl fun v _ ↦
        (unlabeledCard_eq_cast_iff hcard G H v.val (φ v).val).mpr (hiso v)).symm
    have hT_cnt : (T.filter fun w ↦ castH w = x).card = M.count x := by
      have h := congrArg (Multiset.count x) (hST.trans hSM)
      simp only [Multiset.count_map] at h
      simpa only [Finset.card_def, Finset.filter_val, eq_comm] using h
    have hv0_ex : ∃ v₀ ∈ Finset.univ.filter (fun v ↦ G.unlabeledCard v = x), v₀ ∉ S := by
      by_contra hsub
      push Not at hsub
      have hsub' : Finset.univ.filter (fun v ↦ G.unlabeledCard v = x) ⊆
          S.filter (fun v ↦ G.unlabeledCard v = x) := fun v hv ↦
        Finset.mem_filter.mpr ⟨hsub v hv, (Finset.mem_filter.mp hv).2⟩
      have hle := Finset.card_le_card hsub'
      omega
    have hw0_ex : ∃ w₀ ∈ Finset.univ.filter (fun w ↦ castH w = x), w₀ ∉ T := by
      by_contra hsub
      push Not at hsub
      have hsub' : Finset.univ.filter (fun w ↦ castH w = x) ⊆
          T.filter (fun w ↦ castH w = x) := fun w hw ↦
        Finset.mem_filter.mpr ⟨hsub w hw, (Finset.mem_filter.mp hw).2⟩
      have hle := Finset.card_le_card hsub'
      omega
    obtain ⟨v₀, hv₀_mem, hv₀_not⟩ := hv0_ex
    obtain ⟨w₀, hw₀_mem, hw₀_not⟩ := hw0_ex
    have hv₀_cls : G.unlabeledCard v₀ = x := (Finset.mem_filter.mp hv₀_mem).2
    have hw₀_cls : castH w₀ = x := (Finset.mem_filter.mp hw₀_mem).2
    let S' : Finset V := insert v₀ S
    let T' : Finset W := insert w₀ T
    let f : S' → T' := fun ⟨v, hv⟩ ↦
      if hv0 : v = v₀ then ⟨w₀, Finset.mem_insert_self w₀ T⟩
      else ⟨(φ ⟨v, (Finset.mem_insert.mp hv).resolve_left hv0⟩).val,
        Finset.mem_insert_of_mem (φ ⟨v, _⟩).property⟩
    let g : T' → S' := fun ⟨w, hw⟩ ↦
      if hw0 : w = w₀ then ⟨v₀, Finset.mem_insert_self v₀ S⟩
      else ⟨(φ.symm ⟨w, (Finset.mem_insert.mp hw).resolve_left hw0⟩).val,
        Finset.mem_insert_of_mem (φ.symm ⟨w, _⟩).property⟩
    let φ' : S' ≃ T' :=
      { toFun := f
        invFun := g
        left_inv := fun ⟨v, hv⟩ ↦ by
          by_cases hv0 : v = v₀
          · subst hv0; simp [f, g]
          · have hvS : v ∈ S := (Finset.mem_insert.mp hv).resolve_left hv0
            have hne : (φ ⟨v, hvS⟩).val ≠ w₀ := fun h ↦ hw₀_not (h ▸ (φ ⟨v, hvS⟩).property)
            simp [f, g, hv0, hne]
        right_inv := fun ⟨w, hw⟩ ↦ by
          by_cases hw0 : w = w₀
          · subst hw0; simp [f, g]
          · have hwT : w ∈ T := (Finset.mem_insert.mp hw).resolve_left hw0
            have hne : (φ.symm ⟨w, hwT⟩).val ≠ v₀ :=
                fun h ↦ hv₀_not (h ▸ (φ.symm ⟨w, hwT⟩).property)
            simp [f, g, hw0, hne] }
    refine ⟨S', T', φ', ?_, fun ⟨v, hv⟩ ↦ ?_⟩
    · rw [Finset.insert_val_of_notMem hv₀_not, Multiset.map_cons, hv₀_cls, hSM]
    · by_cases hv0 : v = v₀
      · have hfx : (φ' ⟨v, hv⟩).val = w₀ := by
          change (f ⟨v, hv⟩).val = w₀
          simp [f, hv0]
        rw [hfx]
        change Nonempty (G.deleteVertex v ≃g H.deleteVertex w₀)
        rw [hv0]
        exact (unlabeledCard_eq_cast_iff hcard G H v₀ w₀).mp (hv₀_cls.trans hw₀_cls.symm)
      · have hvS : v ∈ S := (Finset.mem_insert.mp hv).resolve_left hv0
        have hfx : (φ' ⟨v, hv⟩).val = (φ ⟨v, hvS⟩).val := by simp [φ', f, hv0]
        rw [hfx]
        exact hiso ⟨v, hvS⟩

/-- Equivalence between `HasCommonCards` and the multiset intersection cardinality of
`SimpleGraph.vertexDeck`. -/
theorem card_inter_vertexDeck_ge_iff_hasCommonCards {V W : Type*} [Fintype V] [Fintype W]
    (hcard : Fintype.card V = Fintype.card W) (G : SimpleGraph V) (H : SimpleGraph W) (k : ℕ) :
    k ≤ (G.vertexDeck ∩ (H.vertexDeck.map fun C ↦
      (congrArg (· - 1) hcard ▸ C : UnlabeledGraph (Fintype.card V - 1)))).card ↔
      G.HasCommonCards H k := by
  classical
  constructor
  · intro hk
    obtain ⟨S, T, φ, hSM, hiso⟩ :=
      exists_pairing_of_le_vertexDeck hcard G H
        (G.vertexDeck ∩ (H.vertexDeck.map fun C ↦
          (congrArg (· - 1) hcard ▸ C : UnlabeledGraph (Fintype.card V - 1))))
        Multiset.inter_le_left Multiset.inter_le_right
    have hScard : S.card =
        (G.vertexDeck ∩ (H.vertexDeck.map fun C ↦
          (congrArg (· - 1) hcard ▸ C : UnlabeledGraph (Fintype.card V - 1)))).card := by
      simpa using congrArg Multiset.card hSM
    exact HasCommonCards.mono hk ⟨S, T, φ, hScard, hiso⟩
  · intro ⟨S, T, φ, hScard, hiso⟩
    let castH : W → UnlabeledGraph (Fintype.card V - 1) :=
      fun w ↦ congrArg (· - 1) hcard ▸ (H.unlabeledCard w : UnlabeledGraph (Fintype.card W - 1))
    have hSM : S.val.map G.unlabeledCard ≤ G.vertexDeck :=
      Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ S))
    have hTM : T.val.map castH ≤ H.vertexDeck.map
        (fun C ↦ (congrArg (· - 1) hcard ▸ C : UnlabeledGraph (Fintype.card V - 1))) := by
      simp only [vertexDeck_def, Multiset.map_map, castH, Function.comp_def]
      exact Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ T))
    have hST : S.val.map G.unlabeledCard = T.val.map castH := by
      rw [map_finset_val_eq_univ_map S G.unlabeledCard, map_finset_val_eq_univ_map T castH,
        ← Finset.map_univ_equiv φ]
      change _ = ((Finset.univ.val.map φ).map fun w : T ↦ castH w.val)
      rw [Multiset.map_map]
      exact Multiset.map_congr rfl fun v _ ↦
        (unlabeledCard_eq_cast_iff hcard G H v.val (φ v).val).mpr (hiso v)
    calc k = S.card := hScard.symm
      _ = (S.val.map G.unlabeledCard).card := by simp
      _ ≤ (G.vertexDeck ∩ (H.vertexDeck.map fun C ↦
          (congrArg (· - 1) hcard ▸ C : UnlabeledGraph (Fintype.card V - 1)))).card :=
          Multiset.card_le_card (Multiset.le_inter hSM (hST ▸ hTM))

/-- Specialization of `card_inter_vertexDeck_ge_iff_hasCommonCards` to `SimpleGraph.deckOverlap`
when both graphs share the same vertex type `V`. -/
theorem le_deckOverlap_iff_hasCommonCards {V : Type*} [Fintype V]
    (G H : SimpleGraph V) (k : ℕ) :
    k ≤ G.deckOverlap H ↔ G.HasCommonCards H k := by
  have h := card_inter_vertexDeck_ge_iff_hasCommonCards rfl G H k
  simpa [deckOverlap_def, Multiset.map_id'] using h

/-- If `G.HasCommonCards H k` with `1 ≤ k`, then `G` and `H` have the same number of vertices. -/
theorem HasCommonCards.card_vert_eq {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
    (hk : 1 ≤ k) (h : G.HasCommonCards H k) :
    Fintype.card V = Fintype.card W := by
  classical
  obtain ⟨S, T, φ, hScard, hiso⟩ := h
  have hSpos : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨v, hv⟩ := hSpos
  obtain ⟨e⟩ := hiso ⟨v, hv⟩
  have hcard_del : Fintype.card {x : V // x ≠ v} = Fintype.card {y : W // y ≠ (φ ⟨v, hv⟩).val} :=
    Fintype.card_congr e.toEquiv
  have hV : Fintype.card {x : V // x ≠ v} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  have hW : Fintype.card {y : W // y ≠ (φ ⟨v, hv⟩).val} = Fintype.card W - 1 := by
    rw [Fintype.card_subtype_compl]; simp
  have hvpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have hwpos : 0 < Fintype.card W := Fintype.card_pos_iff.mpr ⟨(φ ⟨v, hv⟩).val⟩
  omega

/-- A graph property `P` is **recognizable from `k` cards** on `n`-vertex graphs if any two
`n`-vertex graphs sharing `k` common cards satisfy `P G ↔ P H`. -/
@[expose]
def IsRecognizableFromCards.{u}
    (P : ∀ {V : Type u} [Fintype V], SimpleGraph V → Prop) (n k : ℕ) : Prop :=
  ∀ {V W : Type u} [Fintype V] [Fintype W],
    Fintype.card V = n → Fintype.card W = n →
    ∀ (G : SimpleGraph V) (H : SimpleGraph W), G.HasCommonCards H k → (P G ↔ P H)

/-- Definitional unfolding of `SimpleGraph.IsRecognizableFromCards`. -/
theorem isRecognizableFromCards_def.{u}
    (P : ∀ {V : Type u} [Fintype V], SimpleGraph V → Prop) (n k : ℕ) :
    IsRecognizableFromCards P n k =
      (∀ {V W : Type u} [Fintype V] [Fintype W],
        Fintype.card V = n → Fintype.card W = n →
        ∀ (G : SimpleGraph V) (H : SimpleGraph W), G.HasCommonCards H k → (P G ↔ P H)) := rfl

/-- Upward monotonicity of card recognizability in the number of cards `k`. -/
theorem IsRecognizableFromCards.mono.{u}
    {P : ∀ {V : Type u} [Fintype V], SimpleGraph V → Prop} {n k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) (h : IsRecognizableFromCards P n k₁) :
    IsRecognizableFromCards P n k₂ :=
  fun hV hW G H hc ↦ h hV hW G H (hc.mono hk)

/-- A finite simple graph `G` is **reconstructible** if every finite simple graph `H` on the same
number of vertices sharing all `Fintype.card V` cards with `G` (equivalently having the same deck)
is isomorphic to `G`. -/
@[expose]
def IsReconstructible.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ {W : Type u} [Fintype W], Fintype.card W = Fintype.card V →
    ∀ H : SimpleGraph W, G.HasCommonCards H (Fintype.card V) → Nonempty (G ≃g H)

/-- Definitional unfolding of `SimpleGraph.IsReconstructible`. -/
theorem isReconstructible_def.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G.IsReconstructible =
      (∀ {W : Type u} [Fintype W], Fintype.card W = Fintype.card V →
        ∀ H : SimpleGraph W, G.HasCommonCards H (Fintype.card V) → Nonempty (G ≃g H)) := rfl

/-- Equivalence characterization of `SimpleGraph.IsReconstructible`. -/
theorem isReconstructible_iff.{u} {V : Type u} [Fintype V] (G : SimpleGraph V) :
    G.IsReconstructible ↔
      ∀ {W : Type u} [Fintype W], Fintype.card W = Fintype.card V →
        ∀ H : SimpleGraph W, G.HasCommonCards H (Fintype.card V) → Nonempty (G ≃g H) := Iff.rfl

end DeckAndCommonCards

/-! ### 2. Edge-Degree and Component Invariants under Vertex Deletion -/

section EdgeDegreeAndComponents

private def deleteVertexEquivInduceCompl {V : Type*} (G : SimpleGraph V) (v : V) :
    G.deleteVertex v ≃g G.induce ({v}ᶜ : Set V) where
  toFun x := ⟨x.val, x.property⟩
  invFun y := ⟨y.val, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- Deleting a vertex `v` removes exactly `G.degree v` edges from `G.edgeFinset`. -/
theorem card_edgeFinset_deleteVertex_add_degree {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.deleteVertex v).edgeFinset.card + G.degree v = G.edgeFinset.card := by
  classical
  have h0 : (G.deleteVertex v).edgeFinset.card = (G.induce ({v}ᶜ : Set V)).edgeFinset.card :=
    (deleteVertexEquivInduceCompl G v).card_edgeFinset_eq
  have h1 : (G.induce ({v}ᶜ : Set V)).edgeFinset.card =
      (G.deleteIncidenceSet v).edgeFinset.card := by
    convert G.card_edgeFinset_induce_compl_singleton v using 1
  have h2 : (G.deleteIncidenceSet v).edgeFinset.card = G.edgeFinset.card - G.degree v :=
    G.card_edgeFinset_deleteIncidenceSet v
  have hle : G.degree v ≤ G.edgeFinset.card := by
    rw [← G.card_incidenceFinset_eq_degree]
    exact Finset.card_le_card (G.incidenceFinset_subset v)
  omega

/-- Edge-degree balance for any two isomorphic vertex-deleted cards:
`G.degree v + H.edgeFinset.card = H.degree w + G.edgeFinset.card`. -/
theorem degree_add_card_edgeFinset_eq_of_deleteVertex {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] {v : V} {w : W}
    (hiso : Nonempty (G.deleteVertex v ≃g H.deleteVertex w)) :
    G.degree v + H.edgeFinset.card = H.degree w + G.edgeFinset.card := by
  classical
  obtain ⟨e⟩ := hiso
  have he : (G.deleteVertex v).edgeFinset.card = (H.deleteVertex w).edgeFinset.card :=
    e.card_edgeFinset_eq
  have hG := card_edgeFinset_deleteVertex_add_degree G v
  have hH := card_edgeFinset_deleteVertex_add_degree H w
  omega

/-- When `G` and `H` have the same number of edges, matched common cards have equal missing-vertex
degrees. -/
theorem degree_eq_of_deleteVertex_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel G.Adj] [DecidableRel H.Adj] (hedge : G.edgeFinset.card = H.edgeFinset.card)
    {v : V} {w : W} (hiso : Nonempty (G.deleteVertex v ≃g H.deleteVertex w)) :
    G.degree v = H.degree w := by
  have h := degree_add_card_edgeFinset_eq_of_deleteVertex hiso
  omega

/-- Isomorphic graphs have matching connected components (size and induced subgraph). -/
theorem Iso.connectedComponent_toSimpleGraph_iso {V W : Type*}
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) (c : G.ConnectedComponent) :
    Nonempty (c.toSimpleGraph ≃g (e.connectedComponentEquiv c).toSimpleGraph) := by
  refine ⟨⟨c.isoEquivSupp e, ?_⟩⟩
  intro a b
  exact e.map_adj_iff

/-- Deletion inclusion homomorphism `G.deleteVertex v →g G`. -/
@[expose]
def deleteVertexHom {V : Type*} (G : SimpleGraph V) (v : V) :
    G.deleteVertex v →g G where
  toFun x := x.val
  map_rel' h := h

/-- General bound on connected component count under vertex deletion:
`ω(G) ≤ ω(G - v) + 1`. -/
theorem card_connectedComponent_le_deleteVertex_add_one {V : Type*} [Finite V]
    (G : SimpleGraph V) (v : V) :
    Nat.card G.ConnectedComponent ≤ Nat.card (G.deleteVertex v).ConnectedComponent + 1 := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have : Fintype (G.deleteVertex v).ConnectedComponent := Fintype.ofFinite _
  let f : Option (G.deleteVertex v).ConnectedComponent → G.ConnectedComponent := fun o ↦
    match o with
    | none => G.connectedComponentMk v
    | some c => c.map (deleteVertexHom G v)
  have hsurj : Function.Surjective f := fun c ↦ by
    induction c using ConnectedComponent.ind with
    | h x =>
      by_cases hx : x = v
      · subst hx; exact ⟨none, rfl⟩
      · exact ⟨some ((G.deleteVertex v).connectedComponentMk ⟨x, hx⟩), rfl⟩
  have hle := Fintype.card_le_of_surjective f hsurj
  simpa [Nat.card_eq_fintype_card] using hle

/-- If `v` has positive degree, `ω(G) ≤ ω(G - v)`. -/
theorem card_connectedComponent_le_deleteVertex_of_exists_adj {V : Type*} [Finite V]
    (G : SimpleGraph V) {v : V} (hadj : ∃ u, G.Adj v u) :
    Nat.card G.ConnectedComponent ≤ Nat.card (G.deleteVertex v).ConnectedComponent := by
  classical
  have : Fintype G.ConnectedComponent := Fintype.ofFinite _
  have : Fintype (G.deleteVertex v).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨u, huv⟩ := hadj
  have huv_ne : u ≠ v := (G.ne_of_adj huv).symm
  let f : (G.deleteVertex v).ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.map (deleteVertexHom G v)
  have hsurj : Function.Surjective f := fun c ↦ by
    induction c using ConnectedComponent.ind with
    | h x =>
      by_cases hx : x = v
      · subst hx
        exact ⟨(G.deleteVertex x).connectedComponentMk ⟨u, huv_ne⟩,
          ConnectedComponent.sound huv.reachable.symm⟩
      · exact ⟨(G.deleteVertex v).connectedComponentMk ⟨x, hx⟩, rfl⟩
  simpa [Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective f hsurj

private lemma walk_lift_deleteVertex_pts {V : Type*} {G : SimpleGraph V} {v x y : V}
    (hx : x ≠ v) (hy : y ≠ v) (p : G.Walk x y) (hv : v ∉ p.support) :
    (G.deleteVertex v).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons a b c hadj q ih =>
    have hb : b ≠ v := fun h ↦ hv (List.mem_cons_of_mem _ (h ▸ q.start_mem_support))
    have hvq : v ∉ q.support := fun h ↦ hv (List.mem_cons_of_mem _ h)
    have hadj' : (G.deleteVertex v).Adj ⟨a, hx⟩ ⟨b, hb⟩ := hadj
    exact hadj'.reachable.trans (ih hb hy hvq)

private lemma walk_lift_deleteVertex {V : Type*} {G : SimpleGraph V} {v x y : V}
    (p : G.Walk x y) (hv : v ∉ p.support) :
    ∃ (hx : x ≠ v) (hy : y ≠ v), (G.deleteVertex v).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
  have hx : x ≠ v := fun h ↦ hv (h ▸ p.start_mem_support)
  have hy : y ≠ v := fun h ↦ hv (h ▸ p.end_mem_support)
  exact ⟨hx, hy, walk_lift_deleteVertex_pts hx hy p hv⟩

private lemma walk_split_around_vertex {V : Type*} {G : SimpleGraph V} {v x y : V}
    (p : G.Walk x y) (hp : p.IsPath) (hx : x ≠ v) (hy : y ≠ v) (hv : v ∈ p.support) :
    ∃ a b : {z : V // z ≠ v},
      G.Adj v a.val ∧ G.Adj v b.val ∧
      (G.deleteVertex v).Reachable ⟨x, hx⟩ a ∧
      (G.deleteVertex v).Reachable ⟨y, hy⟩ b := by
  classical
  let p₁ : G.Walk x v := p.takeUntil v hv
  let p₂ : G.Walk v y := p.dropUntil v hv
  have hp₁ : p₁.IsPath := hp.takeUntil hv
  have hp₂ : p₂.IsPath := hp.dropUntil hv
  cases h1 : p₁.reverse with
  | nil => exact (hx rfl).elim
  | @cons _ a _ hadj₁ q₁ =>
    cases h2 : p₂ with
    | nil => exact (hy rfl).elim
    | @cons _ b _ hadj₂ q₂ =>
      have ha_ne : a ≠ v := (G.ne_of_adj hadj₁).symm
      have hb_ne : b ≠ v := (G.ne_of_adj hadj₂).symm
      have hv_q₁ : v ∉ q₁.support := by
        have hp₁_rev : p₁.reverse.IsPath := hp₁.reverse
        rw [h1] at hp₁_rev
        have hnd := hp₁_rev.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hv_q₂ : v ∉ q₂.support := by
        rw [h2] at hp₂
        have hnd := hp₂.support_nodup
        rw [Walk.support_cons, List.nodup_cons] at hnd
        exact hnd.1
      have hax : (G.deleteVertex v).Reachable ⟨a, ha_ne⟩ ⟨x, hx⟩ :=
        walk_lift_deleteVertex_pts ha_ne hx q₁ (by simpa using hv_q₁)
      have hby : (G.deleteVertex v).Reachable ⟨b, hb_ne⟩ ⟨y, hy⟩ :=
        walk_lift_deleteVertex_pts hb_ne hy q₂ hv_q₂
      exact ⟨⟨a, ha_ne⟩, ⟨b, hb_ne⟩, hadj₁, hadj₂, hax.symm, hby.symm⟩

/-- If every pair of neighbors of `v` in `G` is connected in `G - v` (and `v` has at least one
neighbor), then `ω(G - v) = ω(G)`. -/
theorem card_connectedComponent_deleteVertex_eq_of_adj_reachable {V : Type*}
    (G : SimpleGraph V) {v : V} (hadj : ∃ u, G.Adj v u)
    (hreach : ∀ a b : {z : V // z ≠ v}, G.Adj v a.val → G.Adj v b.val →
      (G.deleteVertex v).Reachable a b) :
    Nat.card (G.deleteVertex v).ConnectedComponent = Nat.card G.ConnectedComponent := by
  classical
  obtain ⟨u, huv⟩ := hadj
  have huv_ne : u ≠ v := (G.ne_of_adj huv).symm
  let f : (G.deleteVertex v).ConnectedComponent → G.ConnectedComponent :=
    ConnectedComponent.map (deleteVertexHom G v)
  have hsurj : Function.Surjective f := fun c ↦ by
    induction c using ConnectedComponent.ind with
    | h x =>
      by_cases hx : x = v
      · subst hx
        exact ⟨(G.deleteVertex x).connectedComponentMk ⟨u, huv_ne⟩,
          ConnectedComponent.sound huv.reachable.symm⟩
      · exact ⟨(G.deleteVertex v).connectedComponentMk ⟨x, hx⟩, rfl⟩
  have hinj : Function.Injective f := fun c₁ c₂ heq ↦ by
    induction c₁ using ConnectedComponent.ind with
    | h x =>
      induction c₂ using ConnectedComponent.ind with
      | h y =>
        rw [ConnectedComponent.eq]
        have hxy : G.Reachable x.val y.val := ConnectedComponent.eq.mp heq
        obtain ⟨q⟩ := hxy
        let p := q.toPath.val
        have hp : p.IsPath := q.toPath.property
        by_cases hv : v ∈ p.support
        · obtain ⟨a, b, ha, hb, hxa, hyb⟩ := walk_split_around_vertex p hp x.property y.property hv
          exact hxa.trans ((hreach a b ha hb).trans hyb.symm)
        · exact walk_lift_deleteVertex_pts x.property y.property p hv
  exact Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)

/-- Deleting an isolated vertex reduces the number of connected components by exactly `1`. -/
theorem card_connectedComponent_deleteVertex_add_one_of_degree_zero {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {v : V} (hdeg : G.degree v = 0) :
    Nat.card (G.deleteVertex v).ConnectedComponent + 1 = Nat.card G.ConnectedComponent := by
  classical
  have hno : ∀ u, ¬ G.Adj v u := fun u hu ↦ by
    have : u ∈ G.neighborFinset v := (G.mem_neighborFinset v u).mpr hu
    have hcard : 0 < (G.neighborFinset v).card := Finset.card_pos.mpr ⟨u, this⟩
    rw [G.card_neighborFinset_eq_degree, hdeg] at hcard
    omega
  let f : Option (G.deleteVertex v).ConnectedComponent → G.ConnectedComponent := fun o ↦
    match o with
    | none => G.connectedComponentMk v
    | some c => c.map (deleteVertexHom G v)
  have hsurj : Function.Surjective f := fun c ↦ by
    induction c using ConnectedComponent.ind with
    | h x =>
      by_cases hx : x = v
      · subst hx; exact ⟨none, rfl⟩
      · exact ⟨some ((G.deleteVertex v).connectedComponentMk ⟨x, hx⟩), rfl⟩
  have hinj : Function.Injective f := fun o₁ o₂ heq ↦ by
    have hcomp_v : ∀ x, G.Reachable x v → x = v := fun x ⟨p⟩ ↦ by
      cases hr : p.reverse with
      | nil => rfl
      | cons hadj _ => exact (hno _ hadj).elim
    rcases o₁ with _ | c₁ <;> rcases o₂ with _ | c₂
    · rfl
    · induction c₂ using ConnectedComponent.ind with
      | h y =>
        have : G.Reachable y.val v := (ConnectedComponent.eq.mp heq).symm
        exact (y.property (hcomp_v y.val this)).elim
    · induction c₁ using ConnectedComponent.ind with
      | h x =>
        have : G.Reachable x.val v := ConnectedComponent.eq.mp heq
        exact (x.property (hcomp_v x.val this)).elim
    · induction c₁ using ConnectedComponent.ind with
      | h x =>
        induction c₂ using ConnectedComponent.ind with
        | h y =>
          congr 1
          rw [ConnectedComponent.eq]
          obtain ⟨q⟩ := ConnectedComponent.eq.mp heq
          let p := q.toPath.val
          have hp : p.IsPath := q.toPath.property
          by_cases hv : v ∈ p.support
          · obtain ⟨a, _, ha, _, _, _⟩ := walk_split_around_vertex p hp x.property y.property hv
            exact (hno a.val ha).elim
          · exact walk_lift_deleteVertex_pts x.property y.property p hv
  have hbij := Nat.card_congr (Equiv.ofBijective f ⟨hinj, hsurj⟩)
  simpa using hbij

end EdgeDegreeAndComponents

/-! ### 3. Connected-Graph Component Bounds -/

section ConnectedComponentBounds

private lemma walk_avoids_component_of_path_to_cut_aux {V : Type*} {G : SimpleGraph V} {v : V}
    (c : (G.deleteVertex v).ConnectedComponent)
    {z w : V} (hw : w = v) (hz : z ∉ (Subtype.val '' c.supp)) (p : G.Walk z w) (hp : p.IsPath) :
    ∀ u ∈ p.support, u ∉ (Subtype.val '' c.supp) := by
  induction p with
  | nil =>
    intro u hu
    rw [Walk.support_nil, List.mem_singleton] at hu
    rw [hu]
    exact hz
  | @cons a b _ hadj q ih =>
    intro u hu
    have hq_path : q.IsPath := hp.of_cons
    have ha_ne : a ≠ v := by
      intro hav
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1 (hav ▸ hw ▸ q.end_mem_support)
    by_cases hb : b ∈ (Subtype.val '' c.supp)
    · exfalso
      obtain ⟨⟨b', hb'_ne⟩, hb'_mem, rfl⟩ := hb
      have hadj' : (G.deleteVertex v).Adj ⟨a, ha_ne⟩ ⟨b', hb'_ne⟩ := hadj
      have ha_mem : ⟨a, ha_ne⟩ ∈ c.supp := c.mem_supp_of_adj_mem_supp hb'_mem hadj'.symm
      exact hz ⟨⟨a, ha_ne⟩, ha_mem, rfl⟩
    · rcases List.mem_cons.mp hu with rfl | huq
      · exact hz
      · exact ih hw hb hq_path u huq

private lemma walk_avoids_component_of_path_to_cut {V : Type*} {G : SimpleGraph V} {v : V}
    (c : (G.deleteVertex v).ConnectedComponent)
    {z : V} (hz : z ∉ (Subtype.val '' c.supp)) (p : G.Walk z v) (hp : p.IsPath) :
    ∀ u ∈ p.support, u ∉ (Subtype.val '' c.supp) :=
  walk_avoids_component_of_path_to_cut_aux c rfl hz p hp

private lemma exists_adj_of_connected_component_del {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {v : V} (c : (G.deleteVertex v).ConnectedComponent) :
    ∃ y : {x : V // x ≠ v}, y ∈ c.supp ∧ G.Adj v y.val := by
  classical
  obtain ⟨⟨u, hu⟩, hu_mem⟩ := c.nonempty_supp
  obtain ⟨q₀⟩ := hG.preconnected v u
  let p := q₀.toPath.val
  have hp : p.IsPath := q₀.toPath.property
  cases h : p with
  | nil => exact (hu rfl).elim
  | @cons _ w _ hadj q =>
    have hw_ne : w ≠ v := (G.ne_of_adj hadj).symm
    have hv_not : v ∉ q.support := by
      rw [h] at hp
      have hnd := hp.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      exact hnd.1
    have hwu : (G.deleteVertex v).Reachable ⟨w, hw_ne⟩ ⟨u, hu⟩ :=
      walk_lift_deleteVertex_pts hw_ne hu q hv_not
    have hw_mem : ⟨w, hw_ne⟩ ∈ c.supp := by
      rw [ConnectedComponent.mem_supp_iff] at hu_mem ⊢
      exact (ConnectedComponent.eq.mpr hwu).trans hu_mem
    exact ⟨⟨w, hw_ne⟩, hw_mem, hadj⟩

private lemma reachable_in_deleteVertex_from_outside_comp {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {v : V} (c : (G.deleteVertex v).ConnectedComponent)
    {w : V} (hw : w ∈ Subtype.val '' c.supp)
    {z : V} (hz : z ∉ Subtype.val '' c.supp) :
    ∃ hv hz', (G.deleteVertex w).Reachable ⟨z, hz'⟩ ⟨v, hv⟩ := by
  classical
  have hv_not : v ∉ Subtype.val '' c.supp := fun ⟨⟨x, hx⟩, _, hxeq⟩ ↦ hx hxeq
  have hvw : v ≠ w := fun h ↦ hv_not (h ▸ hw)
  have hzw : z ≠ w := fun h ↦ hz (h ▸ hw)
  obtain ⟨q₀⟩ := hG.preconnected z v
  let p := q₀.toPath.val
  have hp : p.IsPath := q₀.toPath.property
  have hno := walk_avoids_component_of_path_to_cut c hz p hp w
  have hw_not_supp : w ∉ p.support := fun hmem ↦ hno hmem hw
  exact ⟨hvw, hzw, walk_lift_deleteVertex_pts hzw hvw p hw_not_supp⟩

private lemma walk_lift_delComp_to_delU {V : Type*} {G : SimpleGraph V} {v u : V}
    (c : (G.deleteVertex v).ConnectedComponent) (hu_not : u ∉ Subtype.val '' c.supp)
    {a b : {x : V // x ≠ v}} (ha : a.val ≠ u) (hb : b.val ≠ u)
    (r : (G.deleteVertex v).Walk a b) (hr : ∀ z ∈ r.support, z ∈ c.supp) :
    (G.deleteVertex u).Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
  induction r with
  | nil => exact Reachable.refl _
  | @cons x y z hadj s ih =>
    have hy : y.val ≠ u := fun h ↦
      hu_not ⟨y, hr y (List.mem_cons_of_mem _ s.start_mem_support), h⟩
    have hrs : ∀ w ∈ s.support, w ∈ c.supp := fun w hw ↦ hr w (List.mem_cons_of_mem _ hw)
    have hadj' : (G.deleteVertex u).Adj ⟨x.val, ha⟩ ⟨y.val, hy⟩ := hadj
    exact hadj'.reachable.trans (ih hy hb hrs)

private lemma reachable_in_deleteVertex_comp_to_cut {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {v : V} (c : (G.deleteVertex v).ConnectedComponent)
    {u : V} (hu_ne : u ≠ v) (hu_not : u ∉ Subtype.val '' c.supp)
    {y : {x : V // x ≠ v}} (hy : y ∈ c.supp) :
    (G.deleteVertex u).Reachable ⟨y.val, fun h ↦ hu_not ⟨y, hy, h⟩⟩ ⟨v, hu_ne.symm⟩ := by
  classical
  obtain ⟨y₀, hy₀_mem, hvy₀⟩ := exists_adj_of_connected_component_del hG c
  obtain ⟨q⟩ := c.reachable_of_mem_supp hy hy₀_mem
  have hsupp_mem : ∀ z ∈ q.support, z ∈ c.supp := fun z hz ↦ by
    have hq_reach : (G.deleteVertex v).Reachable y z := (q.takeUntil z hz).reachable
    rw [ConnectedComponent.mem_supp_iff] at hy ⊢
    exact (ConnectedComponent.eq.mpr hq_reach).symm.trans hy
  have hy_ne : y.val ≠ u := fun h ↦ hu_not ⟨y, hy, h⟩
  have hy₀_ne : y₀.val ≠ u := fun h ↦ hu_not ⟨y₀, hy₀_mem, h⟩
  have hvy₀' : (G.deleteVertex u).Adj ⟨y₀.val, hy₀_ne⟩ ⟨v, hu_ne.symm⟩ := hvy₀.symm
  exact (walk_lift_delComp_to_delU c hu_not hy_ne hy₀_ne q hsupp_mem).trans hvy₀'.reachable

private noncomputable def delCompFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (c : (G.deleteVertex v).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter fun x ↦ ∃ h : x ≠ v, ⟨x, h⟩ ∈ c.supp

private lemma mem_delCompFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (c : (G.deleteVertex v).ConnectedComponent) {x : V} :
    x ∈ delCompFinset c ↔ ∃ h : x ≠ v, ⟨x, h⟩ ∈ c.supp := by
  classical
  simp [delCompFinset]

private lemma notMem_delCompFinset_self {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (c : (G.deleteVertex v).ConnectedComponent) :
    v ∉ delCompFinset c := by
  rw [mem_delCompFinset]
  rintro ⟨h, _⟩
  exact h rfl

private lemma mem_delCompFinset_iff_mem_image {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (c : (G.deleteVertex v).ConnectedComponent) {x : V} :
    x ∈ delCompFinset c ↔ x ∈ Subtype.val '' c.supp := by
  rw [mem_delCompFinset]
  exact ⟨fun ⟨h, hm⟩ ↦ ⟨⟨x, h⟩, hm, rfl⟩, fun ⟨⟨y, hy⟩, hm, hyx⟩ ↦ ⟨hyx ▸ hy, hyx ▸ hm⟩⟩

private lemma card_delCompFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {v : V}
    (c : (G.deleteVertex v).ConnectedComponent) :
    (delCompFinset c).card = c.supp.ncard := by
  classical
  rw [← Set.ncard_coe_finset]
  have heq : (delCompFinset c : Set V) = Subtype.val '' c.supp := by
    ext x
    simp [mem_delCompFinset_iff_mem_image]
  rw [heq, Set.ncard_image_of_injective _ Subtype.val_injective]

private lemma bigComp_card_of_mem_delCompFinset {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {v : V} (c : (G.deleteVertex v).ConnectedComponent)
    {w : V} (hw : w ∈ delCompFinset c) :
    ∃ (hv : v ≠ w),
      Fintype.card V - c.supp.ncard ≤
        ((G.deleteVertex w).connectedComponentMk ⟨v, hv⟩).supp.ncard := by
  classical
  have hv : v ≠ w := fun h ↦ notMem_delCompFinset_self c (h ▸ hw)
  refine ⟨hv, ?_⟩
  let bigComp := (G.deleteVertex w).connectedComponentMk ⟨v, hv⟩
  have hw_img : w ∈ Subtype.val '' c.supp := (mem_delCompFinset_iff_mem_image c).mp hw
  have hmap : ∀ z ∈ Finset.univ \ delCompFinset c, ∃ hz : z ≠ w, ⟨z, hz⟩ ∈ bigComp.supp :=
    fun z hz ↦ by
      have hz_not : z ∉ Subtype.val '' c.supp := fun hmem ↦
        (Finset.mem_sdiff.mp hz).2 ((mem_delCompFinset_iff_mem_image c).mpr hmem)
      obtain ⟨_, hz', hreach⟩ := reachable_in_deleteVertex_from_outside_comp hG c hw_img hz_not
      exact ⟨hz', ConnectedComponent.eq.mpr hreach⟩
  have hle : (Finset.univ \ delCompFinset c).card ≤ bigComp.supp.toFinset.card := by
    let incl : {x : V // x ≠ w} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    have hsub : Finset.univ \ delCompFinset c ⊆ bigComp.supp.toFinset.map incl := fun z hz ↦ by
      obtain ⟨hz', hmem⟩ := hmap z hz
      exact Finset.mem_map.mpr ⟨⟨z, hz'⟩, Set.mem_toFinset.mpr hmem, rfl⟩
    calc (Finset.univ \ delCompFinset c).card
        ≤ (bigComp.supp.toFinset.map incl).card := Finset.card_le_card hsub
      _ = bigComp.supp.toFinset.card := Finset.card_map incl
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, card_delCompFinset,
    ← Set.ncard_coe_finset bigComp.supp.toFinset] at hle
  simpa using hle

private lemma card_other_comp_le_of_bigComp {V : Type*} [Fintype V] {G : SimpleGraph V} {w : V}
    (bigComp c' : (G.deleteVertex w).ConnectedComponent) (hne : c' ≠ bigComp) :
    c'.supp.ncard + bigComp.supp.ncard ≤ Fintype.card V - 1 := by
  classical
  have hdisj : Disjoint c'.supp.toFinset bigComp.supp.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hx₁ hx₂
    exact hne (hx₁.symm.trans hx₂)
  have hsum : (c'.supp.toFinset ∪ bigComp.supp.toFinset).card ≤ Fintype.card {x : V // x ≠ w} :=
    Finset.card_le_univ _
  rw [Finset.card_union_of_disjoint hdisj, ← Set.ncard_coe_finset c'.supp.toFinset,
    ← Set.ncard_coe_finset bigComp.supp.toFinset] at hsum
  simpa [Fintype.card_subtype_compl] using hsum

private lemma not_exists_comp_ncard_eq_in_supp {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) {v : V} (c : (G.deleteVertex v).ConnectedComponent)
    {k : ℕ} (hk : c.supp.ncard = k) (hkn : 2 * k < Fintype.card V)
    {w : V} (hw : w ∈ delCompFinset c) :
    ¬ ∃ c' : (G.deleteVertex w).ConnectedComponent, c'.supp.ncard = k := by
  rintro ⟨c', hc'⟩
  obtain ⟨hv, hbig⟩ := bigComp_card_of_mem_delCompFinset hG c hw
  let bigComp := (G.deleteVertex w).connectedComponentMk ⟨v, hv⟩
  change Fintype.card V - c.supp.ncard ≤ bigComp.supp.ncard at hbig
  by_cases hcb : c' = bigComp
  · subst hcb
    omega
  · have hsum := card_other_comp_le_of_bigComp bigComp c' hcb
    omega

/-- **Myrvold component-cardinality card bound**: if `G` is a finite connected
graph on `n` vertices and `1 ≤ k` with `2 * k < n`, then at most `n / (k + 1)` vertices `v` yield
a card `G.deleteVertex v` containing a connected component of cardinality `k`. -/
theorem card_deleteVertex_component_card_eq_le {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < Fintype.card V) :
    {v : V | ∃ c : (G.deleteVertex v).ConnectedComponent, c.supp.ncard = k}.ncard ≤
      Fintype.card V / (k + 1) := by
  classical
  let T : Finset V := Finset.univ.filter fun v : V ↦
    ∃ c : (G.deleteVertex v).ConnectedComponent, c.supp.ncard = k
  have hT_ncard : {v : V | ∃ c : (G.deleteVertex v).ConnectedComponent, c.supp.ncard = k}.ncard =
      T.card := by
    rw [← Set.ncard_coe_finset T]
    congr 1
    ext v
    simp [T]
  rw [hT_ncard]
  let compOf : ∀ v ∈ T, (G.deleteVertex v).ConnectedComponent := fun v hv ↦
    (Finset.mem_filter.mp hv).2.choose
  have compOf_card : ∀ v (hv : v ∈ T), (compOf v hv).supp.ncard = k := fun v hv ↦
    (Finset.mem_filter.mp hv).2.choose_spec
  let block : V → Finset V := fun v ↦
    if hv : v ∈ T then insert v (delCompFinset (compOf v hv)) else ∅
  have hblock_card : ∀ v ∈ T, (block v).card = k + 1 := fun v hv ↦ by
    dsimp [block]
    simp only [hv, dite_true]
    rw [Finset.card_insert_of_notMem (notMem_delCompFinset_self _), card_delCompFinset,
      compOf_card v hv]
  have hdisj : Set.PairwiseDisjoint (T : Set V) block := fun u hu v hv huv ↦ by
    change Disjoint (block u) (block v)
    rw [Finset.disjoint_left]
    intro x hxu hxv
    have hu' : u ∈ T := hu
    have hv' : v ∈ T := hv
    simp only [block, hu', hv', dite_true, Finset.mem_insert] at hxu hxv
    have hu_not_v : u ∉ delCompFinset (compOf v hv') := fun hum ↦
      not_exists_comp_ncard_eq_in_supp hG (compOf v hv') (compOf_card v hv') hkn hum
        ⟨compOf u hu', compOf_card u hu'⟩
    have hv_not_u : v ∉ delCompFinset (compOf u hu') := fun hvm ↦
      not_exists_comp_ncard_eq_in_supp hG (compOf u hu') (compOf_card u hu') hkn hvm
        ⟨compOf v hv', compOf_card v hv'⟩
    rcases hxu with rfl | hxu <;> rcases hxv with hxv | hxv
    · exact huv hxv
    · exact hu_not_v hxv
    · exact hv_not_u (hxv ▸ hxu)
    · have hv_ne_u : v ≠ u := huv.symm
      obtain ⟨hx_ne_v, hx_mem_v⟩ := (mem_delCompFinset (compOf v hv')).mp hxv
      have hu_not_img : u ∉ Subtype.val '' (compOf v hv').supp := fun hm ↦
        hu_not_v ((mem_delCompFinset_iff_mem_image _).mpr hm)
      have hreach_xv : (G.deleteVertex u).Reachable
          ⟨x, fun h ↦ hu_not_img ⟨⟨x, hx_ne_v⟩, hx_mem_v, h⟩⟩ ⟨v, hv_ne_u⟩ :=
        reachable_in_deleteVertex_comp_to_cut hG (compOf v hv') hv_ne_u.symm hu_not_img hx_mem_v
      obtain ⟨hx_ne_u, hx_mem_u⟩ := (mem_delCompFinset (compOf u hu')).mp hxu
      have hcomp_eq : (G.deleteVertex u).connectedComponentMk ⟨v, hv_ne_u⟩ = compOf u hu' := by
        rw [← (ConnectedComponent.mem_supp_iff (compOf u hu') ⟨x, hx_ne_u⟩).mp hx_mem_u]
        exact ConnectedComponent.sound (by simpa using hreach_xv.symm)
      exact hv_not_u ((mem_delCompFinset _).mpr ⟨hv_ne_u, by
        rw [ConnectedComponent.mem_supp_iff, hcomp_eq]⟩)
  have hle : T.card * (k + 1) ≤ Fintype.card V := by
    calc T.card * (k + 1) = ∑ v ∈ T, (block v).card := by
          rw [Finset.sum_congr rfl hblock_card, Finset.sum_const, smul_eq_mul]
      _ = (T.biUnion block).card := (Finset.card_biUnion hdisj).symm
      _ ≤ Fintype.card V := Finset.card_le_univ _
  exact Nat.le_div_iff_mul_le (by omega) |>.mpr hle

/-- **Myrvold isomorphic-component card bound**: if `G` and `H` are finite connected graphs
with `2 * |V(H)| < |V(G)|`, then at most `|V(G)| / (|V(H)| + 1)` cards of `G` contain a connected
component isomorphic to `H`. -/
theorem card_deleteVertex_component_iso_le {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : H.Connected)
    (hkn : 2 * Fintype.card W < Fintype.card V) :
    {v : V | ∃ c : (G.deleteVertex v).ConnectedComponent, Nonempty (c.toSimpleGraph ≃g H)}.ncard ≤
      Fintype.card V / (Fintype.card W + 1) := by
  have h1 : 1 ≤ Fintype.card W := Fintype.card_pos_iff.mpr hH.nonempty
  have hsub : {v : V | ∃ c : (G.deleteVertex v).ConnectedComponent,
      Nonempty (c.toSimpleGraph ≃g H)} ⊆
      {v : V | ∃ c : (G.deleteVertex v).ConnectedComponent, c.supp.ncard = Fintype.card W} := by
    rintro v ⟨c, ⟨e⟩⟩
    refine ⟨c, ?_⟩
    rw [← Nat.card_coe_set_eq c.supp]
    exact (Nat.card_congr e.toEquiv).trans Nat.card_eq_fintype_card
  exact (Set.ncard_le_ncard hsub).trans (card_deleteVertex_component_card_eq_le hG h1 hkn)

/-- Half-size component bound: if `G` is connected on `2 * k` vertices (`k ≥ 1`), then at most `2`
cards of `G` contain a connected component of cardinality `k`. -/
theorem card_deleteVertex_component_card_eq_half_le_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : G.Connected) {k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k = Fintype.card V) :
    {v : V | ∃ c : (G.deleteVertex v).ConnectedComponent, c.supp.ncard = k}.ncard ≤ 2 := by
  classical
  let T : Finset V := Finset.univ.filter fun v : V ↦
    ∃ c : (G.deleteVertex v).ConnectedComponent, c.supp.ncard = k
  have hT_ncard : {v : V | ∃ c : (G.deleteVertex v).ConnectedComponent, c.supp.ncard = k}.ncard =
      T.card := by
    rw [← Set.ncard_coe_finset T]
    congr 1
    ext v
    simp [T]
  rw [hT_ncard]
  by_cases hT : T.Nonempty
  · obtain ⟨v, hvT⟩ := hT
    obtain ⟨c, hc⟩ := (Finset.mem_filter.mp hvT).2
    obtain ⟨y₀, hy₀_mem, hvy₀⟩ := exists_adj_of_connected_component_del hG c
    have hsub : T ⊆ {v, y₀.val} := fun w hwT ↦ by
      by_contra hnot
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      obtain ⟨hw_ne_v, hw_ne_y0⟩ := hnot
      obtain ⟨c', hc'⟩ := (Finset.mem_filter.mp hwT).2
      have hv_not : v ∉ delCompFinset c := notMem_delCompFinset_self c
      by_cases hw_in : w ∈ delCompFinset c
      · obtain ⟨hv_w, _⟩ := bigComp_card_of_mem_delCompFinset hG c hw_in
        let bigComp := (G.deleteVertex w).connectedComponentMk ⟨v, hv_w⟩
        have hy0_w : y₀.val ≠ w := fun h ↦ hw_ne_y0 h.symm
        have hy0_big : ⟨y₀.val, hy0_w⟩ ∈ bigComp.supp :=
          bigComp.mem_supp_of_adj_mem_supp ConnectedComponent.connectedComponentMk_mem hvy₀
        let S' : Finset V := insert y₀.val (Finset.univ \ delCompFinset c)
        have hy0_not : y₀.val ∉ Finset.univ \ delCompFinset c := fun hmem ↦
          (Finset.mem_sdiff.mp hmem).2 ((mem_delCompFinset _).mpr ⟨y₀.property, hy₀_mem⟩)
        have hS'_card : S'.card = k + 1 := by
          rw [Finset.card_insert_of_notMem hy0_not,
            Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, card_delCompFinset, hc]
          omega
        let incl : {x : V // x ≠ w} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hsub_map : S' ⊆ bigComp.supp.toFinset.map incl := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with rfl | hz_sdiff
          · exact Finset.mem_map.mpr ⟨⟨y₀.val, hy0_w⟩, Set.mem_toFinset.mpr hy0_big, rfl⟩
          · have hz_not : z ∉ Subtype.val '' c.supp := fun hmem ↦
              (Finset.mem_sdiff.mp hz_sdiff).2 ((mem_delCompFinset_iff_mem_image c).mpr hmem)
            have hw_img : w ∈ Subtype.val '' c.supp :=
              (mem_delCompFinset_iff_mem_image c).mp hw_in
            obtain ⟨_, hz', hreach⟩ :=
              reachable_in_deleteVertex_from_outside_comp hG c hw_img hz_not
            exact Finset.mem_map.mpr ⟨⟨z, hz'⟩,
              Set.mem_toFinset.mpr (ConnectedComponent.eq.mpr hreach), rfl⟩
        have hbig2 : k + 1 ≤ bigComp.supp.ncard := by
          calc k + 1 = S'.card := hS'_card.symm
            _ ≤ (bigComp.supp.toFinset.map incl).card := Finset.card_le_card hsub_map
            _ = bigComp.supp.ncard := by
              rw [Finset.card_map, ← Set.ncard_coe_finset bigComp.supp.toFinset]; simp
        by_cases hc'_eq : c' = bigComp
        · subst hc'_eq; omega
        · have hsum := card_other_comp_le_of_bigComp bigComp c' hc'_eq
          omega
      · have hw_img_not : w ∉ Subtype.val '' c.supp := fun hm ↦
          hw_in ((mem_delCompFinset_iff_mem_image c).mpr hm)
        have hvw : v ≠ w := fun h ↦ hw_ne_v h.symm
        let bigComp := (G.deleteVertex w).connectedComponentMk ⟨v, hvw⟩
        let S' : Finset V := insert v (delCompFinset c)
        have hS'_card : S'.card = k + 1 := by
          rw [Finset.card_insert_of_notMem hv_not, card_delCompFinset, hc]
        let incl : {x : V // x ≠ w} ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
        have hsub_map : S' ⊆ bigComp.supp.toFinset.map incl := fun z hz ↦ by
          rcases Finset.mem_insert.mp hz with hzv | hz_mem
          · rw [hzv]
            exact Finset.mem_map.mpr
              ⟨⟨v, hvw⟩, Set.mem_toFinset.mpr ConnectedComponent.connectedComponentMk_mem, rfl⟩
          · obtain ⟨_, hz_c⟩ := (mem_delCompFinset c).mp hz_mem
            have hzw : z ≠ w := fun h ↦ hw_in (h ▸ hz_mem)
            have hreach :=
              reachable_in_deleteVertex_comp_to_cut hG c (fun h ↦ hw_ne_v h) hw_img_not hz_c
            exact Finset.mem_map.mpr ⟨⟨z, hzw⟩,
              Set.mem_toFinset.mpr (ConnectedComponent.eq.mpr hreach), rfl⟩
        have hbig2 : k + 1 ≤ bigComp.supp.ncard := by
          calc k + 1 = S'.card := hS'_card.symm
            _ ≤ (bigComp.supp.toFinset.map incl).card := Finset.card_le_card hsub_map
            _ = bigComp.supp.ncard := by
              rw [Finset.card_map, ← Set.ncard_coe_finset bigComp.supp.toFinset]; simp
        by_cases hc'_eq : c' = bigComp
        · subst hc'_eq; omega
        · have hsum := card_other_comp_le_of_bigComp bigComp c' hc'_eq
          omega
    calc T.card ≤ ({v, y₀.val} : Finset V).card := Finset.card_le_card hsub
      _ ≤ 2 := Finset.card_le_two
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    simp [hT]

end ConnectedComponentBounds

/-! ### 4. Myrvold's Connectivity Theorem -/

section MyrvoldConnectivity

private lemma add_div_le_half_add_one {n k : ℕ} (hk : 1 ≤ k) (hkn : 2 * k < n) :
    k + n / (k + 1) ≤ n / 2 + 1 := by
  by_cases hk1 : k = 1
  · subst hk1; omega
  · have hk2 : 2 ≤ k := by omega
    have hkm : k ≤ n / 2 := by omega
    have hn : n ≤ 2 * (n / 2) + 1 := by omega
    have hlt : n < (n / 2 + 2 - k) * (k + 1) := by
      have hquad : 0 ≤ (k - 2) * (n / 2 - k) := Nat.zero_le _
      zify [hk2, hkm, show k ≤ n / 2 + 2 by omega] at hn hquad ⊢
      nlinarith
    have hdiv : n / (k + 1) < n / 2 + 2 - k := Nat.div_lt_iff_lt_mul (by omega) |>.mpr hlt
    omega

/-- **Myrvold's Connectivity Theorem (1989)**: a connected graph and a disconnected graph on `n`
vertices share at most `n / 2 + 1` common cards (so they cannot share `n / 2 + 2` common cards). -/
theorem not_hasCommonCards_of_connected_not_connected {V W : Type*} [Fintype V] [Fintype W]
    (hV : Fintype.card V = Fintype.card W)
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : G.Connected) (hH : ¬ H.Connected) :
    ¬ G.HasCommonCards H (Fintype.card V / 2 + 2) := by
  classical
  intro hcommon
  have hneW : Nonempty W := Fintype.card_pos_iff.mp (hV ▸ Fintype.card_pos_iff.mpr hG.nonempty)
  have : Nonempty H.ConnectedComponent := nonempty_connectedComponent_iff.mpr hneW
  have : Fintype H.ConnectedComponent := Fintype.ofFinite _
  obtain ⟨c₀, _, hc₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset H.ConnectedComponent)
      (fun c ↦ c.supp.ncard) Finset.univ_nonempty
  let k : ℕ := c₀.supp.ncard
  have hk_pos : 1 ≤ k := by
    dsimp only [k]
    rw [← Nat.card_coe_set_eq c₀.supp, Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr c₀.connected_toSimpleGraph.nonempty
  have hnot_pre : ¬ H.Preconnected := fun hp ↦ hH ⟨hp⟩
  have hnt_comp : ∃ c₁ : H.ConnectedComponent, c₁ ≠ c₀ := by
    by_contra hno
    push Not at hno
    apply hnot_pre
    intro x y
    exact ConnectedComponent.exact ((hno (H.connectedComponentMk x)).trans
      (hno (H.connectedComponentMk y)).symm)
  obtain ⟨c₁, hc₁⟩ := hnt_comp
  have hk_le_c₁ : k ≤ c₁.supp.ncard := hc₀_min c₁ (Finset.mem_univ c₁)
  have hsum_c0c1 : k + c₁.supp.ncard ≤ Fintype.card W := by
    have hdisj : Disjoint c₀.supp.toFinset c₁.supp.toFinset := by
      rw [Finset.disjoint_left]
      intro w hw₀ hw₁
      rw [Set.mem_toFinset, ConnectedComponent.mem_supp_iff] at hw₀ hw₁
      exact hc₁ (hw₁.symm.trans hw₀)
    have hsub := Finset.card_le_univ (c₀.supp.toFinset ∪ c₁.supp.toFinset)
    rw [Finset.card_union_of_disjoint hdisj, ← Set.ncard_coe_finset c₀.supp.toFinset,
      ← Set.ncard_coe_finset c₁.supp.toFinset] at hsub
    simpa [k] using hsub
  have h2k_le : 2 * k ≤ Fintype.card V := by omega
  obtain ⟨S, T, φ, hScard, hiso⟩ := hcommon
  have hTcard : T.card = Fintype.card V / 2 + 2 := by
    rw [← Fintype.card_coe T, ← Fintype.card_congr φ, Fintype.card_coe S, hScard]
  have h_preserve_k : ∀ {v : V} (hv : v ∈ S),
      (∃ cH : (H.deleteVertex (φ ⟨v, hv⟩).val).ConnectedComponent, cH.supp.ncard = k) →
      (∃ cG : (G.deleteVertex v).ConnectedComponent, cG.supp.ncard = k) := by
    intro v hv ⟨cH, hcH⟩
    obtain ⟨e⟩ := hiso ⟨v, hv⟩
    refine ⟨e.symm.connectedComponentEquiv cH, ?_⟩
    rw [ConnectedComponent.ncard_supp]
    have h1 := Nat.card_congr (cH.isoEquivSupp e.symm)
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq] at h1
    exact h1.symm.trans hcH
  have hcomp_outside : ∀ {w : W} {c : H.ConnectedComponent}, w ∉ c.supp →
      ∃ cH : (H.deleteVertex w).ConnectedComponent, cH.supp.ncard = c.supp.ncard := by
    intro w c hw
    obtain ⟨u, hu⟩ := c.nonempty_supp
    have hu_ne : u ≠ w := fun h ↦ hw (h ▸ hu)
    let cH := (H.deleteVertex w).connectedComponentMk ⟨u, hu_ne⟩
    refine ⟨cH, ?_⟩
    have hbij : cH.supp.toFinset.map ⟨Subtype.val, Subtype.val_injective⟩ = c.supp.toFinset := by
      ext x
      simp only [Finset.mem_map, Set.mem_toFinset, ConnectedComponent.mem_supp_iff,
        Function.Embedding.coeFn_mk, cH]
      constructor
      · rintro ⟨⟨x', hx'⟩, hx_eq, rfl⟩
        have hreach : (H.deleteVertex w).Reachable ⟨x', hx'⟩ ⟨u, hu_ne⟩ :=
          ConnectedComponent.eq.mp hx_eq
        have hreachH : H.Reachable x' u := hreach.map (deleteVertexHom H w)
        exact (ConnectedComponent.eq.mpr hreachH).trans
          ((ConnectedComponent.mem_supp_iff c u).mp hu)
      · intro hxc
        have hx_ne : x ≠ w := fun h ↦ hw (h ▸ (ConnectedComponent.mem_supp_iff c x).mpr hxc)
        have hreachH : H.Reachable x u :=
          ConnectedComponent.eq.mp (hxc.trans ((ConnectedComponent.mem_supp_iff c u).mp hu).symm)
        obtain ⟨p⟩ := hreachH
        have hw_not_supp : w ∉ p.support := fun hwp ↦ by
          have hwx : H.Reachable w u := (p.dropUntil w hwp).reachable
          have hwc : w ∈ c.supp := by
            rw [ConnectedComponent.mem_supp_iff]
            exact (ConnectedComponent.eq.mpr hwx).trans
              ((ConnectedComponent.mem_supp_iff c u).mp hu)
          exact hw hwc
        exact ⟨⟨x, hx_ne⟩,
          ConnectedComponent.eq.mpr (walk_lift_deleteVertex_pts hx_ne hu_ne p hw_not_supp), rfl⟩
    rw [show cH.supp.ncard = cH.supp.toFinset.card from by
      rw [← Set.ncard_coe_finset cH.supp.toFinset]; simp]
    rw [← Finset.card_map ⟨Subtype.val, Subtype.val_injective⟩, hbij,
      ← Set.ncard_coe_finset c.supp.toFinset]
    simp
  rcases Nat.lt_or_eq_of_le h2k_le with h2k_lt | h2k_eq
  · have hbound := card_deleteVertex_component_card_eq_le hG hk_pos h2k_lt
    let S_good := S.filter fun v ↦
      ∃ cG : (G.deleteVertex v).ConnectedComponent, cG.supp.ncard = k
    have hSgood_le : S_good.card ≤ Fintype.card V / (k + 1) := by
      rw [← Set.ncard_coe_finset S_good]
      refine (Set.ncard_le_ncard ?_).trans hbound
      intro v hv
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
    have hT_split : (T \ c₀.supp.toFinset).card ≤ S_good.card := by
      let f : ↥(T \ c₀.supp.toFinset) → S_good := fun w ↦ by
        have hwT : w.val ∈ T := (Finset.mem_sdiff.mp w.property).1
        have hw_not : w.val ∉ c₀.supp := fun hm ↦
          (Finset.mem_sdiff.mp w.property).2 (Set.mem_toFinset.mpr hm)
        let v_sub : S := φ.symm ⟨w.val, hwT⟩
        have hv_eq : (φ v_sub).val = w.val := congrArg Subtype.val (φ.apply_symm_apply _)
        refine ⟨v_sub.val, Finset.mem_filter.mpr ⟨v_sub.property, ?_⟩⟩
        obtain ⟨cH, hcH⟩ := hcomp_outside hw_not
        exact h_preserve_k v_sub.property (hv_eq ▸ ⟨cH, hcH⟩)
      have hf_inj : Function.Injective f := fun w₁ w₂ heq ↦ by
        have hv : (φ.symm ⟨w₁.val, (Finset.mem_sdiff.mp w₁.property).1⟩).val =
            (φ.symm ⟨w₂.val, (Finset.mem_sdiff.mp w₂.property).1⟩).val :=
          congrArg (Subtype.val : ↥S_good → V) heq
        have hsub : φ.symm ⟨w₁.val, (Finset.mem_sdiff.mp w₁.property).1⟩ =
            φ.symm ⟨w₂.val, (Finset.mem_sdiff.mp w₂.property).1⟩ := Subtype.ext hv
        have heq_T := congrArg (Subtype.val : ↥T → W) (φ.symm.injective hsub)
        exact Subtype.ext heq_T
      have hle := Fintype.card_le_of_injective f hf_inj
      simp only [Fintype.card_coe] at hle
      exact hle
    have hT_inter : (T ∩ c₀.supp.toFinset).card ≤ k := by
      calc (T ∩ c₀.supp.toFinset).card ≤ c₀.supp.toFinset.card :=
            Finset.card_le_card Finset.inter_subset_right
        _ = k := by rw [← Set.ncard_coe_finset c₀.supp.toFinset]; simp [k]
    have hadd_div : k + Fintype.card V / (k + 1) ≤ Fintype.card V / 2 + 1 :=
      add_div_le_half_add_one hk_pos h2k_lt
    have hT_sum := Finset.card_sdiff_add_card_inter T c₀.supp.toFinset
    omega
  · have hbound := card_deleteVertex_component_card_eq_half_le_two hG hk_pos h2k_eq
    have hc₁_card : c₁.supp.ncard = k := by omega
    have hS_le : S.card ≤ 2 := by
      rw [← Set.ncard_coe_finset S]
      refine (Set.ncard_le_ncard ?_).trans hbound
      intro v hv
      have hvS : v ∈ S := Finset.mem_coe.mp hv
      let w := (φ ⟨v, hvS⟩).val
      by_cases hw0 : w ∈ c₀.supp
      · have hw1 : w ∉ c₁.supp := fun hw1 ↦ by
          rw [ConnectedComponent.mem_supp_iff] at hw0 hw1
          exact hc₁ (hw1.symm.trans hw0)
        obtain ⟨cH, hcH⟩ := hcomp_outside hw1
        exact h_preserve_k hvS ⟨cH, hcH.trans hc₁_card⟩
      · obtain ⟨cH, hcH⟩ := hcomp_outside hw0
        exact h_preserve_k hvS ⟨cH, hcH⟩
    have hle_V : Fintype.card V / 2 + 2 ≤ Fintype.card V := by
      rw [← hScard]
      exact Finset.card_le_univ S
    omega

/-- Graph connectivity is recognizable from any `n / 2 + 2` cards. -/
theorem connected_isRecognizableFromCards.{u} (n : ℕ) :
    IsRecognizableFromCards.{u} (fun {V} [Fintype V] (G : SimpleGraph V) ↦ G.Connected) n
      (n / 2 + 2) := by
  intro V W _ _ hVn hWn G H hc
  constructor
  · intro hG
    by_contra hH
    exact not_hasCommonCards_of_connected_not_connected (hVn.trans hWn.symm) hG hH (hVn ▸ hc)
  · intro hH
    by_contra hG
    exact not_hasCommonCards_of_connected_not_connected (hWn.trans hVn.symm) hH hG (hWn ▸ hc.symm)

end MyrvoldConnectivity

/-! ### 5. Concrete Witnesses -/

section Witnesses

/-- Concrete witness: `K₃` and `P₃` on `Fin 3` share `1` common card (`K₂`). -/
theorem hasCommonCards_top_fin3_pathGraph3 :
    (⊤ : SimpleGraph (Fin 3)).HasCommonCards (pathGraph 3) 1 := by
  let φ : ({0} : Finset (Fin 3)) ≃ ({0} : Finset (Fin 3)) :=
    { toFun := fun _ ↦ ⟨0, by decide⟩
      invFun := fun _ ↦ ⟨0, by decide⟩
      left_inv := fun x ↦ Subtype.ext (by
        have := Finset.mem_singleton.mp x.property
        exact this.symm)
      right_inv := fun y ↦ Subtype.ext (by
        have := Finset.mem_singleton.mp y.property
        exact this.symm) }
  refine ⟨{0}, {0}, φ, rfl, fun ⟨x, hx⟩ ↦ ⟨?_⟩⟩
  have hx0 : x = 0 := Finset.mem_singleton.mp hx
  subst hx0
  change (⊤ : SimpleGraph (Fin 3)).deleteVertex 0 ≃g (pathGraph 3).deleteVertex 0
  refine ⟨Equiv.refl _, ?_⟩
  intro ⟨a, ha⟩ ⟨b, hb⟩
  fin_cases a <;> (try exact (ha rfl).elim) <;>
    fin_cases b <;> (try exact (hb rfl).elim) <;>
    simp [deleteVertex_adj, pathGraph_adj]

/-- Any graph `G` sharing full `deckOverlap` (`Fintype.card V ≤ G.deckOverlap H`) with a
non-isomorphic graph `H` on the same vertex type is not reconstructible. -/
theorem not_isReconstructible_of_not_iso_le_deckOverlap {V : Type*} [Fintype V]
    {G H : SimpleGraph V} (hne : IsEmpty (G ≃g H)) (hov : Fintype.card V ≤ G.deckOverlap H) :
    ¬ G.IsReconstructible := by
  intro hrec
  obtain ⟨e⟩ := hrec rfl H ((le_deckOverlap_iff_hasCommonCards G H _).mp hov)
  exact hne.false e

/-- Sharpness of the `3 ≤ n` threshold for vertex reconstructibility: `K₂` (`⊤`) and `2 K₁` (`⊥`)
on `Fin 2` share both single-vertex cards (`K₁`) without being isomorphic. -/
theorem not_isReconstructible_top_fin2 :
    ¬ (⊤ : SimpleGraph (Fin 2)).IsReconstructible := by
  have hne : IsEmpty ((⊤ : SimpleGraph (Fin 2)) ≃g (⊥ : SimpleGraph (Fin 2))) := ⟨fun e ↦ by
    have hadj : (⊤ : SimpleGraph (Fin 2)).Adj 0 1 := by decide
    exact (bot_adj _ _).mp (e.map_adj_iff.mpr hadj)⟩
  have hov : Fintype.card (Fin 2) ≤
      (⊤ : SimpleGraph (Fin 2)).deckOverlap (⊥ : SimpleGraph (Fin 2)) := by
    simpa using le_deckOverlap_of_injOn (G := (⊤ : SimpleGraph (Fin 2)))
      (H := (⊥ : SimpleGraph (Fin 2))) (S := Finset.univ) (ι := id)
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
  exact not_isReconstructible_of_not_iso_le_deckOverlap hne hov

/-- Existential `n = 2` non-reconstructibility derived directly from `maxDeckOverlap_two`. -/
theorem exists_not_isReconstructible_fin_two :
    ∃ G : SimpleGraph (Fin 2), ¬ G.IsReconstructible := by
  obtain ⟨G, H, hne, hov⟩ := exists_not_iso_deckOverlap_eq_maxDeckOverlap (n := 2) le_rfl
  rw [maxDeckOverlap_two] at hov
  exact ⟨G, not_isReconstructible_of_not_iso_le_deckOverlap hne (by simp [hov])⟩

end Witnesses

end SimpleGraph
