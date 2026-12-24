/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Hasse

import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Star Isolation in Finite Connected Graphs

This module proves the Boyer--Goddard star-isolation theorem for finite connected simple graphs
(Boyer and Goddard 2024, *Discrete Appl. Math.* **356**, 110--116): every connected finite simple
graph `G` on at least `3` vertices contains a star with center `c` and at least `2` leaves `L`
(not necessarily induced) such that deleting `insert c (L : Set V)` from `G` leaves at most one
nontrivial connected component.

1. **Nontrivial connected components (`SimpleGraph.ConnectedComponent.IsNontrivial`)**:
   Defined as `C.supp.Nontrivial`, which holds in both finite and infinite graphs precisely when
   `C.supp` contains an edge of `G`, and coincides with `2 ≤ Nat.card C.supp` (and
   `1 < Nat.card C.supp`) whenever `C.supp` is finite.
2. **Large stars and Boyer--Goddard star isolation**:
   - `SimpleGraph.Connected.exists_largeStar`: every connected finite graph on at least `3`
     vertices contains a star `(c, L)` with `2 ≤ L.card`.
   - `SimpleGraph.Connected.exists_largeStar_delete_at_most_one_nontrivial_component`:
     maximizing `(S.card, edgeFlag, L.card)` over pairs of a large star `(c, L)` and a connected
     component `S` of `G.induce (insert c (L : Set V))ᶜ` yields a large star leaving at most one
     nontrivial connected component.
   - `SimpleGraph.Connected.exists_largeStar_sdiff_at_most_one_nontrivial_component` and
     `SimpleGraph.Connected.exists_largeStar_deleteVerts_at_most_one_nontrivial_component`:
     `Fintype.card` / `{x | x ∉ insert c L}` and `SimpleGraph.Subgraph.deleteVerts` companions.
3. **Concrete positive and sharpness witnesses**:
   - On `pathGraph 5`, deleting `(1, {0, 2})` leaves the single nontrivial component `{3, 4}`, while
     deleting `(2, {1, 3})` leaves only isolated vertices `{0}` and `{4}`.
   - On `⊤ : SimpleGraph (Fin 2)`, no `2`-leaf star exists, demonstrating sharpness of
     `3 ≤ Nat.card V`.

## Main declarations

- `SimpleGraph.ConnectedComponent.IsNontrivial`,
  `SimpleGraph.ConnectedComponent.isNontrivial_def`,
  `SimpleGraph.ConnectedComponent.isNontrivial_iff`,
  `SimpleGraph.ConnectedComponent.isNontrivial_iff_nontrivial`,
  `SimpleGraph.ConnectedComponent.isNontrivial_iff_not_subsingleton`,
  `SimpleGraph.ConnectedComponent.isNontrivial_iff_one_lt_encard`,
  `SimpleGraph.ConnectedComponent.isNontrivial_iff_two_le_encard`,
  `SimpleGraph.ConnectedComponent.isNontrivial_iff_exists_adj`,
  `SimpleGraph.ConnectedComponent.IsNontrivial.exists_adj_of_mem`,
  `SimpleGraph.ConnectedComponent.isNontrivial_iff_one_lt_ncard`,
  `SimpleGraph.ConnectedComponent.isNontrivial_iff_two_le_ncard`,
  `SimpleGraph.ConnectedComponent.isNontrivial_iff_two_le_fintype_card`,
  `SimpleGraph.ConnectedComponent.two_le_ncard_supp_iff_exists_adj`,
  `SimpleGraph.Iso.isNontrivial_iff`
- `SimpleGraph.Connected.exists_largeStar`,
  `SimpleGraph.Connected.exists_largeStar_delete_at_most_one_nontrivial_component`,
  `SimpleGraph.Connected.exists_largeStar_sdiff_at_most_one_nontrivial_component`,
  `SimpleGraph.Connected.exists_largeStar_deleteVerts_at_most_one_nontrivial_component`
- `SimpleGraph.pathGraph_five_star_witness_one`,
  `SimpleGraph.pathGraph_five_star_witness_zero`,
  `SimpleGraph.not_exists_largeStar_top_fin_two`

## References

* Geoffrey Boyer and Wayne Goddard, *Disjoint isolating sets and graphs with maximum isolation
  number*, Discrete Applied Mathematics **356** (2024), 110--116,
  doi:10.1016/j.dam.2024.05.022 (Lemma 13 in arXiv:2401.03933v2).
* Yair Caro and Adriana Hansberg, *Partial domination - the isolation number of a graph*,
  Filomat **31** (2017), 3925--3944, doi:10.2298/FIL1712925C (isolation-number background).
* Jiangxu Kong, *Linear bounds for rich-neighbor edge-colorings*, arXiv:2610.21036v1 (2026),
  Lemma 2.3 (restatement of the Boyer--Goddard lemma; source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Nontrivial Connected Components -/

namespace ConnectedComponent

section Nontrivial

variable {V : Type*} {G : SimpleGraph V}

/-- A connected component `C` of `G` is *nontrivial* if its vertex support `C.supp` has at least
two distinct vertices. -/
def IsNontrivial (C : G.ConnectedComponent) : Prop :=
  C.supp.Nontrivial

/-- Definitional expansion of `SimpleGraph.ConnectedComponent.IsNontrivial`. -/
theorem isNontrivial_def (C : G.ConnectedComponent) : C.IsNontrivial = C.supp.Nontrivial := by
  rfl

/-- Characterization of `SimpleGraph.ConnectedComponent.IsNontrivial`. -/
@[simp, grind =]
theorem isNontrivial_iff (C : G.ConnectedComponent) : C.IsNontrivial ↔ C.supp.Nontrivial := by
  rfl

/-- A connected component is nontrivial iff its vertex subtype satisfies `Nontrivial`. -/
theorem isNontrivial_iff_nontrivial (C : G.ConnectedComponent) :
    C.IsNontrivial ↔ Nontrivial C.supp :=
  Set.nontrivial_coe_sort.symm

/-- A connected component is nontrivial iff its vertex subtype is not a subsingleton. -/
theorem isNontrivial_iff_not_subsingleton (C : G.ConnectedComponent) :
    C.IsNontrivial ↔ ¬ Subsingleton C.supp := by
  rw [isNontrivial_iff_nontrivial, not_subsingleton_iff_nontrivial]

/-- A connected component is nontrivial iff its vertex support has `encard` greater than `1`. -/
theorem isNontrivial_iff_one_lt_encard (C : G.ConnectedComponent) :
    C.IsNontrivial ↔ 1 < C.supp.encard :=
  Set.one_lt_encard_iff_nontrivial.symm

/-- A connected component is nontrivial iff its vertex support has `encard` at least `2`. -/
theorem isNontrivial_iff_two_le_encard (C : G.ConnectedComponent) :
    C.IsNontrivial ↔ 2 ≤ C.supp.encard := by
  rw [isNontrivial_iff_one_lt_encard]
  exact ⟨fun h ↦ Order.add_one_le_of_lt h, fun h ↦ lt_of_lt_of_le (by decide) h⟩

/-- Every vertex in a nontrivial connected component has an adjacent vertex in that component. -/
theorem IsNontrivial.exists_adj_of_mem {C : G.ConnectedComponent} (hC : C.IsNontrivial)
    {u : V} (hu : u ∈ C.supp) : ∃ v ∈ C.supp, G.Adj u v := by
  have : Nontrivial C.supp := (isNontrivial_iff_nontrivial C).mp hC
  obtain ⟨⟨v, hv⟩, hne⟩ := C.connected_toSimpleGraph.preconnected.exists_adj_of_nontrivial ⟨u, hu⟩
  exact ⟨v, hv, hne⟩

/-- A connected component is nontrivial iff it contains at least one edge of `G`. -/
theorem isNontrivial_iff_exists_adj (C : G.ConnectedComponent) :
    C.IsNontrivial ↔ ∃ u v : V, u ∈ C.supp ∧ v ∈ C.supp ∧ G.Adj u v := by
  constructor
  · intro hC
    obtain ⟨u, hu⟩ := C.nonempty_supp
    obtain ⟨v, hv, huv⟩ := hC.exists_adj_of_mem hu
    exact ⟨u, v, hu, hv, huv⟩
  · rintro ⟨u, v, hu, hv, huv⟩
    exact ⟨u, hu, v, hv, G.ne_of_adj huv⟩

/-- A finite connected component is nontrivial iff `1 < Nat.card C.supp`. -/
theorem isNontrivial_iff_one_lt_ncard (C : G.ConnectedComponent) [Finite C.supp] :
    C.IsNontrivial ↔ 1 < Nat.card C.supp := by
  have := Fintype.ofFinite C.supp
  rw [isNontrivial_iff_nontrivial, Nat.card_eq_fintype_card, Fintype.one_lt_card_iff_nontrivial]

/-- A finite connected component is nontrivial iff `2 ≤ Nat.card C.supp`. -/
theorem isNontrivial_iff_two_le_ncard (C : G.ConnectedComponent) [Finite C.supp] :
    C.IsNontrivial ↔ 2 ≤ Nat.card C.supp :=
  isNontrivial_iff_one_lt_ncard C

/-- A finite connected component is nontrivial iff `2 ≤ Fintype.card C.supp`. -/
theorem isNontrivial_iff_two_le_fintype_card (C : G.ConnectedComponent) [Fintype C.supp] :
    C.IsNontrivial ↔ 2 ≤ Fintype.card C.supp := by
  rw [isNontrivial_iff_two_le_ncard, Nat.card_eq_fintype_card]

/-- A finite connected component has at least two vertices iff it contains an edge of `G`. -/
theorem two_le_ncard_supp_iff_exists_adj (C : G.ConnectedComponent) [Finite C.supp] :
    2 ≤ Nat.card C.supp ↔ ∃ u v : V, u ∈ C.supp ∧ v ∈ C.supp ∧ G.Adj u v := by
  rw [← isNontrivial_iff_two_le_ncard, isNontrivial_iff_exists_adj]

end Nontrivial

end ConnectedComponent

/-- Graph isomorphisms preserve and reflect `SimpleGraph.ConnectedComponent.IsNontrivial`. -/
theorem Iso.isNontrivial_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (C : G.ConnectedComponent) :
    (e.connectedComponentEquiv C).IsNontrivial ↔ C.IsNontrivial := by
  rw [ConnectedComponent.isNontrivial_iff_nontrivial,
    ConnectedComponent.isNontrivial_iff_nontrivial]
  exact (ConnectedComponent.isoEquivSupp e C).symm.nontrivial_congr

/-! ### 2. Large Stars and Boyer--Goddard Star Isolation -/

section StarIsolation

private lemma exists_adj_across_of_connected {V : Type*} {G : SimpleGraph V}
    (hG : G.Connected) {T : Set V} (hT : T.Nonempty) (hTc : ∃ w : V, w ∉ T) :
    ∃ x ∉ T, ∃ y ∈ T, G.Adj x y := by
  obtain ⟨y₀, hy₀⟩ := hT
  obtain ⟨w₀, hw₀⟩ := hTc
  obtain ⟨p⟩ := hG.preconnected w₀ y₀
  have aux : ∀ {a b : V} (q : G.Walk a b), a ∉ T → b ∈ T → ∃ x ∉ T, ∃ y ∈ T, G.Adj x y := by
    intro a b q ha hb
    induction q with
    | nil => exact (ha hb).elim
    | @cons a m b hadj q ih =>
      by_cases hm : m ∈ T
      · exact ⟨a, ha, m, hm, hadj⟩
      · exact ih hm hb
  exact aux p hw₀ hy₀

private lemma exists_largeStar_fintype {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ (c : V) (L : Finset V), (∀ x ∈ L, G.Adj c x) ∧ 2 ≤ L.card := by
  classical
  obtain ⟨u⟩ := hG.nonempty
  by_cases hu : 2 ≤ (G.neighborFinset u).card
  · exact ⟨u, G.neighborFinset u, fun x hx ↦ (G.mem_neighborFinset u x).mp hx, hu⟩
  · have hlt : (insert u (G.neighborFinset u)).card < Fintype.card V := by
      have hle := Finset.card_insert_le u (G.neighborFinset u)
      omega
    have hne_univ : insert u (G.neighborFinset u) ≠ Finset.univ := by
      intro hEq
      rw [hEq, Finset.card_univ] at hlt
      exact (lt_irrefl _ hlt).elim
    obtain ⟨w, _, hw_notMem⟩ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, hne_univ⟩ |> fun h ↦ Finset.exists_of_ssubset h
    have hw_ne : u ≠ w := by
      intro hEq
      subst hEq
      exact hw_notMem (Finset.mem_insert_self u _)
    have hnw : ¬ G.Adj u w := fun hadj ↦
      hw_notMem (Finset.mem_insert_of_mem ((G.mem_neighborFinset u w).mpr hadj))
    obtain ⟨p, hp⟩ := hG.preconnected.exists_isPath u w
    cases p with
    | nil => exact (hw_ne rfl).elim
    | @cons _ v₁ _ h₁ q =>
      cases q with
      | nil => exact (hnw h₁).elim
      | @cons _ v₂ _ h₂ r =>
        have huv₂ : u ≠ v₂ := by
          have hnodup : (u :: v₁ :: r.support).Nodup := by
            simpa [Walk.support_cons] using hp.support_nodup
          have hu_notMem : u ∉ v₁ :: r.support := (List.nodup_cons.mp hnodup).1
          intro hEq
          apply hu_notMem
          rw [hEq]
          exact List.mem_cons_of_mem v₁ (Walk.start_mem_support r)
        refine ⟨v₁, {u, v₂}, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact h₁.symm
          · exact h₂
        · rw [Finset.card_pair huv₂]

/-- Every connected finite simple graph on at least `3` vertices contains a star with center `c`
and leaf finset `L` of cardinality at least `2`. -/
theorem Connected.exists_largeStar {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Nat.card V) :
    ∃ (c : V) (L : Finset V), (∀ x ∈ L, G.Adj c x) ∧ 2 ≤ L.card := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  exact exists_largeStar_fintype hG hcard

private def IsCompSubset {V : Type*} (G : SimpleGraph V) (R : Set V) (S : Finset V) : Prop :=
  S.Nonempty ∧ (S : Set V) ⊆ R ∧ (G.induce (S : Set V)).Preconnected ∧
    ∀ u ∈ S, ∀ v ∈ R, G.Adj u v → v ∈ S

private noncomputable def compFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Set V}
    (K : (G.induce R).ConnectedComponent) : Finset V := by
  classical
  exact Finset.univ.filter (fun v ↦ ∃ hv : v ∈ R, (⟨v, hv⟩ : R) ∈ K.supp)

private lemma mem_compFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Set V}
    (K : (G.induce R).ConnectedComponent) {v : V} :
    v ∈ compFinset K ↔ ∃ hv : v ∈ R, (⟨v, hv⟩ : R) ∈ K.supp := by
  classical
  simp [compFinset]

private lemma coe_compFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Set V}
    (K : (G.induce R).ConnectedComponent) :
    (compFinset K : Set V) = Subtype.val '' K.supp := by
  ext v
  simp [mem_compFinset]

private lemma compFinset_isCompSubset {V : Type*} [Fintype V] {G : SimpleGraph V} {R : Set V}
    (K : (G.induce R).ConnectedComponent) :
    IsCompSubset G R (compFinset K) := by
  have hS_ne : (compFinset K).Nonempty := by
    obtain ⟨⟨v, hv⟩, hKv⟩ := K.nonempty_supp
    exact ⟨v, (mem_compFinset K).mpr ⟨hv, hKv⟩⟩
  have hS_sub : (compFinset K : Set V) ⊆ R := by
    intro v hv
    exact ((mem_compFinset K).mp hv).1
  have hS_pre : (G.induce (compFinset K : Set V)).Preconnected := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨huR, hKu⟩ := (mem_compFinset K).mp hu
    obtain ⟨hvR, hKv⟩ := (mem_compFinset K).mp hv
    obtain ⟨p⟩ := K.connected_toSimpleGraph.preconnected ⟨⟨u, huR⟩, hKu⟩ ⟨⟨v, hvR⟩, hKv⟩
    exact ⟨p.map
      { toFun := fun x ↦ (⟨x.val.val, (mem_compFinset K).mpr ⟨x.val.property,
        x.property⟩⟩ : (compFinset K : Set V))
        map_rel' := fun h ↦ h }⟩
  have hS_closed : ∀ u ∈ compFinset K, ∀ v ∈ R, G.Adj u v → v ∈ compFinset K := by
    intro u hu v hv huv
    obtain ⟨huR, hKu⟩ := (mem_compFinset K).mp hu
    exact (mem_compFinset K).mpr ⟨hv, K.mem_supp_of_adj_mem_supp hKu huv⟩
  exact ⟨hS_ne, hS_sub, hS_pre, hS_closed⟩

private lemma exists_component_of_isCompSubset {V : Type*} {G : SimpleGraph V} {R : Set V}
    {S : Finset V} (hS : IsCompSubset G R S) :
    ∃ K : (G.induce R).ConnectedComponent, (S : Set V) = Subtype.val '' K.supp := by
  obtain ⟨⟨u₀, hu₀⟩, hSR, hpre, hclosed⟩ := hS
  have hu₀R : u₀ ∈ R := hSR hu₀
  refine ⟨(G.induce R).connectedComponentMk ⟨u₀, hu₀R⟩, ?_⟩
  ext v
  simp only [Set.mem_image, SetLike.mem_coe, ConnectedComponent.mem_supp_iff,
    ConnectedComponent.eq, Subtype.exists, exists_and_right, exists_eq_right]
  constructor
  · intro hv
    refine ⟨hSR hv, ?_⟩
    obtain ⟨p⟩ := hpre ⟨v, hv⟩ ⟨u₀, hu₀⟩
    exact ⟨p.map { toFun := fun x ↦ (⟨x.val, hSR x.property⟩ : R), map_rel' := fun h ↦ h }⟩
  · rintro ⟨hvR, hreach⟩
    obtain ⟨p⟩ := hreach.symm
    have hmem : ∀ {a b : R} (q : (G.induce R).Walk a b), a.val ∈ S → b.val ∈ S := by
      intro a b q ha
      induction q with
      | nil => exact ha
      | @cons x y z hxy q ih => exact ih (hclosed x.val ha y.val y.property hxy)
    exact hmem p hu₀

private lemma isCompSubset_nontrivial_iff {V : Type*} {G : SimpleGraph V} {R : Set V}
    {S : Finset V} (K : (G.induce R).ConnectedComponent)
    (hKS : (S : Set V) = Subtype.val '' K.supp) :
    K.IsNontrivial ↔ (S : Set V).Nontrivial := by
  rw [ConnectedComponent.isNontrivial_iff, hKS]
  exact (Set.image_nontrivial Subtype.val_injective).symm

private lemma exists_adj_of_isCompSubset_nontrivial {V : Type*} {G : SimpleGraph V} {R : Set V}
    {S : Finset V} (hS : IsCompSubset G R S) (hSn : (S : Set V).Nontrivial) {y : V}
    (hy : y ∈ S) : ∃ z ∈ S, G.Adj y z := by
  obtain ⟨w, hw, hwy⟩ := hSn.exists_ne y
  obtain ⟨p⟩ := hS.2.2.1 ⟨y, hy⟩ ⟨w, hw⟩
  have hne : (⟨y, hy⟩ : (S : Set V)) ≠ ⟨w, hw⟩ := fun h ↦ hwy (congrArg Subtype.val h).symm
  have hnotNil : ¬ p.Nil := p.not_nil_of_ne hne
  exact ⟨(p.snd).val, (p.snd).property, p.adj_snd hnotNil⟩

private lemma lex_score_lt_fst {a₁ a₂ b₁ b₂ d₁ d₂ N : ℕ}
    (ha : a₁ < a₂) (hb₁ : b₁ ≤ 1) (hd₁ : d₁ < N) :
    (a₁ * 2 + b₁) * N + d₁ < (a₂ * 2 + b₂) * N + d₂ := by
  have hle : a₁ * 2 + b₁ + 1 ≤ a₂ * 2 + b₂ := by omega
  have hmul : (a₁ * 2 + b₁ + 1) * N ≤ (a₂ * 2 + b₂) * N := Nat.mul_le_mul_right N hle
  rw [add_mul, one_mul] at hmul
  omega

private lemma lex_score_lt_snd {a b₁ b₂ d₁ d₂ N : ℕ}
    (hb : b₁ < b₂) (hd₁ : d₁ < N) :
    (a * 2 + b₁) * N + d₁ < (a * 2 + b₂) * N + d₂ := by
  have hle : a * 2 + b₁ + 1 ≤ a * 2 + b₂ := by omega
  have hmul : (a * 2 + b₁ + 1) * N ≤ (a * 2 + b₂) * N := Nat.mul_le_mul_right N hle
  rw [add_mul, one_mul] at hmul
  omega

private lemma exists_largeStar_delete_fintype {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ (c : V) (L : Finset V),
      (∀ x ∈ L, G.Adj c x) ∧ 2 ≤ L.card ∧
        ∀ C₁ C₂ : (G.induce ((insert c (L : Set V))ᶜ)).ConnectedComponent,
          C₁.IsNontrivial → C₂.IsNontrivial → C₁ = C₂ := by
  classical
  by_contra hnone
  push Not at hnone
  let IsValid : V × Finset V × Finset V → Prop := fun p ↦
    (∀ x ∈ p.2.1, G.Adj p.1 x) ∧ 2 ≤ p.2.1.card ∧
      IsCompSubset G (insert p.1 (p.2.1 : Set V))ᶜ p.2.2
  let validSet : Finset (V × Finset V × Finset V) :=
    Finset.univ.filter IsValid
  have hvalid_nonempty : validSet.Nonempty := by
    obtain ⟨c₀, L₀, hcL₀, hcardL₀⟩ := exists_largeStar_fintype hG hcard
    obtain ⟨C₁, _, _, _, _⟩ := hnone c₀ L₀ hcL₀ hcardL₀
    exact ⟨(c₀, L₀, compFinset C₁),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcL₀, hcardL₀, compFinset_isCompSubset C₁⟩⟩
  let score : V × Finset V × Finset V → ℕ := fun p ↦
    (p.2.2.card * 2 + (if ∃ u ∈ p.2.2, G.Adj p.1 u then 1 else 0)) * (Fintype.card V + 1) +
      p.2.1.card
  obtain ⟨⟨c, L, S⟩, hmem, hmax⟩ := Finset.exists_max_image validSet score hvalid_nonempty
  obtain ⟨hcL, hLcard, hS⟩ := (Finset.mem_filter.mp hmem).2
  have hL_not_adj_outside : ∀ w : V, G.Adj c w → w ∉ S → w ∈ L := by
    intro w hcw hwS
    by_contra hwL
    let L' : Finset V := insert w L
    have hcL' : ∀ x ∈ L', G.Adj c x := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxL
      · exact hcw
      · exact hcL x hxL
    have hL'card : 2 ≤ L'.card := le_trans hLcard (Finset.card_le_card (Finset.subset_insert w L))
    have hS' : IsCompSubset G (insert c (L' : Set V))ᶜ S := by
      refine ⟨hS.1, ?_, hS.2.2.1, ?_⟩
      · intro u hu hmem'
        simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_insert, L'] at hmem'
        rcases hmem' with huc | huw | huL
        · exact hS.2.1 hu (by rw [huc]; exact Set.mem_insert c _)
        · exact hwS (by rw [← huw]; exact hu)
        · exact hS.2.1 hu (Set.mem_insert_of_mem c huL)
      · intro u hu v hv huv
        apply hS.2.2.2 u hu v _ huv
        intro hmem'
        apply hv
        simp only [Set.mem_insert_iff, Finset.mem_coe, Finset.mem_insert, L'] at hmem' ⊢
        rcases hmem' with hvc | hvL
        · exact Or.inl hvc
        · exact Or.inr (Or.inr hvL)
    have hmem' : (c, L', S) ∈ validSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcL', hL'card, hS'⟩
    have hle := hmax (c, L', S) hmem'
    have hL'_gt : L.card < L'.card := by
      rw [Finset.card_insert_of_notMem hwL]
      omega
    dsimp only [score] at hle
    omega
  obtain ⟨K₁, hK₁S⟩ := exists_component_of_isCompSubset hS
  obtain ⟨C₁, C₂, hC₁, hC₂, hCne⟩ := hnone c L hcL hLcard
  have hK₂ : ∃ K₂ : (G.induce (insert c (L : Set V))ᶜ).ConnectedComponent,
      K₂ ≠ K₁ ∧ K₂.IsNontrivial := by
    by_cases h1 : C₁ = K₁
    · exact ⟨C₂, h1 ▸ hCne.symm, hC₂⟩
    · exact ⟨C₁, h1, hC₁⟩
  obtain ⟨K₂, hK₂ne, hK₂nontriv⟩ := hK₂
  let T : Finset V := compFinset K₂
  have hT : IsCompSubset G (insert c (L : Set V))ᶜ T := compFinset_isCompSubset K₂
  have hK₂T : (T : Set V) = Subtype.val '' K₂.supp := coe_compFinset K₂
  have hTnontriv : (T : Set V).Nontrivial := (isCompSubset_nontrivial_iff K₂ hK₂T).mp hK₂nontriv
  have hdisjST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro v hvS hvT
    have hvS' : v ∈ Subtype.val '' K₁.supp := by
      rw [← hK₁S]
      exact hvS
    have hvT' : v ∈ Subtype.val '' K₂.supp := by
      rw [← hK₂T]
      exact hvT
    obtain ⟨⟨a, haR⟩, haK₁, ha_eq⟩ := hvS'
    obtain ⟨⟨b, hbR⟩, hbK₂, hb_eq⟩ := hvT'
    have hsub : (⟨a, haR⟩ : ((insert c (L : Set V))ᶜ : Set V)) = ⟨b, hbR⟩ :=
      Subtype.ext (ha_eq.trans hb_eq.symm)
    exact hK₂ne (ConnectedComponent.eq_of_common_vertex hbK₂ (hsub ▸ haK₁))
  have hc_not_T : c ∉ T := fun hcT ↦ hT.2.1 hcT (Set.mem_insert c _)
  obtain ⟨x, hx_not_T, y, hyT, hxy⟩ :=
    exists_adj_across_of_connected hG (Finset.coe_nonempty.mpr hT.1) ⟨c, hc_not_T⟩
  have hx_in_star : x ∈ insert c (L : Set V) := by
    by_contra hx_compl
    exact hx_not_T (hT.2.2.2 y hyT x hx_compl hxy.symm)
  have hx_ne_c : x ≠ c := by
    intro hxc
    have hcy : G.Adj c y := hxc ▸ hxy
    have hy_not_S : y ∉ S := Finset.disjoint_right.mp hdisjST hyT
    have hy_in_L : y ∈ L := hL_not_adj_outside y hcy hy_not_S
    exact hT.2.1 hyT (Set.mem_insert_of_mem c hy_in_L)
  have hxL : x ∈ L := by
    rcases Set.mem_insert_iff.mp hx_in_star with rfl | hxL
    · exact (hx_ne_c rfl).elim
    · exact hxL
  obtain ⟨z, hzT, hyz⟩ := exists_adj_of_isCompSubset_nontrivial hT hTnontriv hyT
  have hxz : x ≠ z := fun hEq ↦ hx_not_T (hEq ▸ hzT)
  have hy_star_adj : ∀ w ∈ ({x, z} : Finset V), G.Adj y w := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hxy.symm
    · exact hyz
  have hy_star_card : 2 ≤ ({x, z} : Finset V).card := by
    rw [Finset.card_pair hxz]
  have hno_edge_to_rest : ∀ u ∈ S, ∀ v ∈ insert c L, v ≠ x → ¬ G.Adj u v := by
    intro u huS v hv_star hvx huv
    let R' : Set V := (insert y (({x, z} : Finset V) : Set V))ᶜ
    have hnotR' : ∀ w : V, w ∈ R' ↔ w ≠ y ∧ w ≠ x ∧ w ≠ z := by
      intro w
      simp [R']
    have hc_in_R' : c ∈ R' := by
      rw [hnotR']
      refine ⟨fun hcy ↦ hc_not_T (hcy ▸ hyT), hx_ne_c.symm, ?_⟩
      intro hcz
      exact hT.2.1 (hcz ▸ hzT) (Set.mem_insert c _)
    have hv_in_R' : v ∈ R' := by
      rw [hnotR']
      have hv_star' : v ∈ insert c (L : Set V) := by
        simpa [Finset.mem_insert, Set.mem_insert_iff] using hv_star
      refine ⟨fun hvy ↦ hT.2.1 (hvy ▸ hyT) hv_star', hvx, ?_⟩
      intro hvz
      exact hT.2.1 (hvz ▸ hzT) hv_star'
    have hS_in_R' : ∀ s ∈ S, s ∈ R' := by
      intro s hsS
      rw [hnotR']
      refine ⟨?_, ?_, ?_⟩
      · intro hsy
        exact Finset.disjoint_left.mp hdisjST hsS (hsy ▸ hyT)
      · intro hsx
        exact hS.2.1 hsS (Set.mem_insert_of_mem c (hsx ▸ hxL))
      · intro hsz
        exact Finset.disjoint_left.mp hdisjST hsS (hsz ▸ hzT)
    let K' : (G.induce R').ConnectedComponent :=
      (G.induce R').connectedComponentMk ⟨c, hc_in_R'⟩
    let S' : Finset V := compFinset K'
    have hS'_comp : IsCompSubset G R' S' := compFinset_isCompSubset K'
    have hcv_reach : (G.induce R').Reachable ⟨c, hc_in_R'⟩ ⟨v, hv_in_R'⟩ := by
      rcases Finset.mem_insert.mp hv_star with rfl | hvL
      · exact Reachable.refl _
      · exact Adj.reachable (hcL v hvL)
    have hvu_reach : (G.induce R').Reachable ⟨v, hv_in_R'⟩ ⟨u, hS_in_R' u huS⟩ :=
      Adj.reachable huv.symm
    have hS_sub_S' : insert c S ⊆ S' := by
      intro s hs
      refine (mem_compFinset K').mpr ?_
      rcases Finset.mem_insert.mp hs with rfl | hsS
      · exact ⟨hc_in_R', rfl⟩
      · refine ⟨hS_in_R' s hsS, ?_⟩
        obtain ⟨p⟩ := hS.2.2.1 ⟨u, huS⟩ ⟨s, hsS⟩
        have hus_reach : (G.induce R').Reachable ⟨u, hS_in_R' u huS⟩ ⟨s, hS_in_R' s hsS⟩ :=
          ⟨p.map { toFun := fun q ↦ (⟨q.val, hS_in_R' q.val q.property⟩ : R'), map_rel' :=
            fun h ↦ h }⟩
        exact ConnectedComponent.eq.mpr ((hcv_reach.trans hvu_reach).trans hus_reach).symm
    have hc_not_S : c ∉ S := fun hcS ↦ hS.2.1 hcS (Set.mem_insert c _)
    have hcard_lt : S.card < S'.card := by
      calc
        S.card < (insert c S).card := by
          rw [Finset.card_insert_of_notMem hc_not_S]
          omega
        _ ≤ S'.card := Finset.card_le_card hS_sub_S'
    have hmem' : (y, {x, z}, S') ∈ validSet :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy_star_adj, hy_star_card, hS'_comp⟩
    have hle := hmax (y, {x, z}, S') hmem'
    have hLcard_bound : L.card < Fintype.card V + 1 :=
      Nat.lt_succ_of_le (Finset.card_le_univ L)
    have hflag_le : (if ∃ u ∈ S, G.Adj c u then 1 else 0) ≤ 1 := by split_ifs <;> omega
    dsimp only [score] at hle
    exact (lt_of_le_of_lt hle (lex_score_lt_fst hcard_lt hflag_le hLcard_bound)).false
  have hc_not_adj_S : ¬ ∃ u ∈ S, G.Adj c u := by
    rintro ⟨u, huS, hcu⟩
    exact hno_edge_to_rest u huS c (Finset.mem_insert_self c L) hx_ne_c.symm hcu.symm
  have hc_not_S : c ∉ S := fun hcS ↦ hS.2.1 hcS (Set.mem_insert c _)
  obtain ⟨v_out, hv_not_S, u₀, hu₀S, hv_adj⟩ :=
    exists_adj_across_of_connected hG (Finset.coe_nonempty.mpr hS.1) ⟨c, hc_not_S⟩
  have hv_in_star : v_out ∈ insert c L := by
    by_contra hv_compl
    have hv_compl' : v_out ∈ (insert c (L : Set V))ᶜ := by
      simpa [Finset.mem_insert] using hv_compl
    exact hv_not_S (hS.2.2.2 u₀ hu₀S v_out hv_compl' hv_adj.symm)
  have hv_eq_x : v_out = x := by
    by_contra hvx
    exact hno_edge_to_rest u₀ hu₀S v_out hv_in_star hvx hv_adj.symm
  have hx_adj_S : ∃ u ∈ S, G.Adj x u := ⟨u₀, hu₀S, hv_eq_x ▸ hv_adj⟩
  let L'' : Finset V := Finset.univ.filter (fun w ↦ G.Adj x w ∧ w ∉ S)
  have hxL'' : ∀ w ∈ L'', G.Adj x w := fun w hw ↦ (Finset.mem_filter.mp hw).2.1
  have hc_mem_L'' : c ∈ L'' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ c, (hcL x hxL).symm, hc_not_S⟩
  have hy_mem_L'' : y ∈ L'' :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ y, hxy, Finset.disjoint_right.mp hdisjST hyT⟩
  have hcy : c ≠ y := fun hEq ↦ hc_not_T (hEq ▸ hyT)
  have hL''card : 2 ≤ L''.card := by
    rw [← Finset.card_pair hcy]
    refine Finset.card_le_card ?_
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hc_mem_L''
    · exact hy_mem_L''
  have hS_new : IsCompSubset G (insert x (L'' : Set V))ᶜ S := by
    refine ⟨hS.1, ?_, hS.2.2.1, ?_⟩
    · intro w hwS hmem'
      rcases Set.mem_insert_iff.mp hmem' with rfl | hwL''
      · exact hS.2.1 hwS (Set.mem_insert_of_mem c hxL)
      · exact (Finset.mem_filter.mp hwL'').2.2 hwS
    · intro u huS v hv_compl huv
      apply hS.2.2.2 u huS v _ huv
      intro hv_star
      have hvx : v ≠ x := fun hEq ↦ hv_compl (by rw [hEq]; exact Set.mem_insert x _)
      have hv_star' : v ∈ insert c L := by
        simpa [Finset.mem_insert, Set.mem_insert_iff] using hv_star
      exact hno_edge_to_rest u huS v hv_star' hvx huv
  have hmem'' : (x, L'', S) ∈ validSet :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxL'', hL''card, hS_new⟩
  have hle := hmax (x, L'', S) hmem''
  have hLcard_bound : L.card < Fintype.card V + 1 :=
    Nat.lt_succ_of_le (Finset.card_le_univ L)
  dsimp only [score] at hle
  rw [ite_eq_right_iff.mpr (fun h ↦ (hc_not_adj_S h).elim),
    ite_eq_left_iff.mpr (fun h ↦ (h hx_adj_S).elim)] at hle
  exact (lt_of_le_of_lt hle (lex_score_lt_snd (Nat.zero_lt_one) hLcard_bound)).false

/-- **Boyer--Goddard star-isolation theorem**: every connected finite simple graph `G` on at least
`3` vertices contains a star `(c, L)` with `2 ≤ L.card` such that deleting `insert c (L : Set V)`
from `G` leaves at most one nontrivial connected component. -/
theorem Connected.exists_largeStar_delete_at_most_one_nontrivial_component
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Nat.card V) :
    ∃ (c : V) (L : Finset V),
      (∀ x ∈ L, G.Adj c x) ∧ 2 ≤ L.card ∧
        ∀ C₁ C₂ : (G.induce ((insert c (L : Set V))ᶜ)).ConnectedComponent,
          C₁.IsNontrivial → C₂.IsNontrivial → C₁ = C₂ := by
  have := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at hcard
  exact exists_largeStar_delete_fintype hG hcard

/-- Companion `Fintype` / `Finset` formulation of Boyer--Goddard star isolation using
`3 ≤ Fintype.card V` and the complement `{x : V | x ∉ insert c L}`. -/
theorem Connected.exists_largeStar_sdiff_at_most_one_nontrivial_component
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ (c : V) (L : Finset V),
      (∀ x ∈ L, G.Adj c x) ∧ 2 ≤ L.card ∧ L.Nonempty ∧
        ∀ C₁ C₂ : (G.induce {x : V | x ∉ insert c L}).ConnectedComponent,
          C₁.IsNontrivial → C₂.IsNontrivial → C₁ = C₂ := by
  have hcard' : 3 ≤ Nat.card V := by rwa [Nat.card_eq_fintype_card]
  obtain ⟨c, L, hcL, hLcard, huniq⟩ :=
    hG.exists_largeStar_delete_at_most_one_nontrivial_component hcard'
  refine ⟨c, L, hcL, hLcard, Finset.card_pos.mp (by omega), ?_⟩
  have hset : ({x : V | x ∉ insert c L} : Set V) = (insert c (L : Set V))ᶜ := by
    ext x
    simp [Finset.mem_insert, Set.mem_insert_iff]
  intro C₁ C₂ hC₁ hC₂
  let e : G.induce {x : V | x ∉ insert c L} ≃g G.induce (insert c (L : Set V))ᶜ :=
    { toFun := fun v ↦ ⟨v.val, hset ▸ v.property⟩
      invFun := fun v ↦ ⟨v.val, hset.symm ▸ v.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have h1 : (e.connectedComponentEquiv C₁).IsNontrivial := (Iso.isNontrivial_iff e C₁).mpr hC₁
  have h2 : (e.connectedComponentEquiv C₂).IsNontrivial := (Iso.isNontrivial_iff e C₂).mpr hC₂
  exact e.connectedComponentEquiv.injective (huniq _ _ h1 h2)

/-- Companion `SimpleGraph.Subgraph.deleteVerts` formulation of Boyer--Goddard star isolation. -/
theorem Connected.exists_largeStar_deleteVerts_at_most_one_nontrivial_component
    {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (hcard : 3 ≤ Nat.card V) :
    ∃ (c : V) (L : Finset V),
      (∀ x ∈ L, G.Adj c x) ∧ 2 ≤ L.card ∧
        ∀ C₁ C₂ : ((⊤ : G.Subgraph).deleteVerts (insert c (L : Set V))).coe.ConnectedComponent,
          C₁.IsNontrivial → C₂.IsNontrivial → C₁ = C₂ := by
  obtain ⟨c, L, hcL, hLcard, huniq⟩ :=
    hG.exists_largeStar_delete_at_most_one_nontrivial_component hcard
  refine ⟨c, L, hcL, hLcard, ?_⟩
  let e : ((⊤ : G.Subgraph).deleteVerts (insert c (L : Set V))).coe ≃g
      G.induce (insert c (L : Set V))ᶜ :=
    { toFun := fun v ↦ ⟨v.val, v.property.2⟩
      invFun := fun v ↦ ⟨v.val, ⟨Set.mem_univ v.val, v.property⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro a b
        exact ⟨fun h ↦ ⟨a.property, b.property, h⟩, fun h ↦ h.2.2⟩ }
  intro C₁ C₂ hC₁ hC₂
  have h1 : (e.connectedComponentEquiv C₁).IsNontrivial := (Iso.isNontrivial_iff e C₁).mpr hC₁
  have h2 : (e.connectedComponentEquiv C₂).IsNontrivial := (Iso.isNontrivial_iff e C₂).mpr hC₂
  exact e.connectedComponentEquiv.injective (huniq _ _ h1 h2)

end StarIsolation

/-! ### 3. Concrete Positive and Sharpness Witnesses -/

section Witnesses

/-- Positive witness on `pathGraph 5`: deleting the `2`-leaf star `(1, {0, 2})` leaves a unique
nontrivial connected component (namely `{3, 4}`). -/
theorem pathGraph_five_star_witness_one :
    (pathGraph 5).Connected ∧ 3 ≤ Nat.card (Fin 5) ∧
      (∀ x ∈ ({0, 2} : Finset (Fin 5)), (pathGraph 5).Adj 1 x) ∧
      2 ≤ ({0, 2} : Finset (Fin 5)).card ∧
      (∃! C : ((pathGraph 5).induce ((insert (1 : Fin 5)
          (({0, 2} : Finset (Fin 5)) : Set (Fin 5)))ᶜ)).ConnectedComponent,
        C.IsNontrivial) := by
  refine ⟨connected_pathGraph.mpr (by decide), by simp, ?_, by decide, ?_⟩
  · intro x hx
    fin_cases x <;> simp [pathGraph_adj] at hx ⊢
  · let R : Set (Fin 5) := (insert (1 : Fin 5) (({0, 2} : Finset (Fin 5)) : Set (Fin 5)))ᶜ
    let H := (pathGraph 5).induce R
    have h3 : (3 : Fin 5) ∈ R := by simp [R]
    have h4 : (4 : Fin 5) ∈ R := by simp [R]
    have hadj34 : H.Adj ⟨3, h3⟩ ⟨4, h4⟩ := by simp [H, pathGraph_adj]
    let C₀ : H.ConnectedComponent := H.connectedComponentMk ⟨3, h3⟩
    refine ⟨C₀, ?_, ?_⟩
    · dsimp only
      rw [ConnectedComponent.isNontrivial_iff_exists_adj]
      refine ⟨⟨3, h3⟩, ⟨4, h4⟩, rfl, ?_, hadj34⟩
      exact ConnectedComponent.eq.mpr hadj34.symm.reachable
    · intro C hC
      obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, huC, _, huv⟩ :=
        (ConnectedComponent.isNontrivial_iff_exists_adj C).mp hC
      have hu34 : u = 3 ∨ u = 4 := by
        revert hu
        fin_cases u <;> simp
      rcases hu34 with rfl | rfl
      · exact ((ConnectedComponent.mem_supp_iff C ⟨3, hu⟩).mp huC).symm
      · have hmk4 : H.connectedComponentMk ⟨4, hu⟩ = C₀ :=
          ConnectedComponent.eq.mpr hadj34.symm.reachable
        exact ((ConnectedComponent.mem_supp_iff C ⟨4, hu⟩).mp huC).symm.trans hmk4

/-- Positive witness on `pathGraph 5`: deleting the central `2`-leaf star `(2, {1, 3})` leaves
zero nontrivial connected components (only isolated vertices `{0}` and `{4}`). -/
theorem pathGraph_five_star_witness_zero :
    (∀ x ∈ ({1, 3} : Finset (Fin 5)), (pathGraph 5).Adj 2 x) ∧
      2 ≤ ({1, 3} : Finset (Fin 5)).card ∧
      ∀ C : ((pathGraph 5).induce ((insert (2 : Fin 5)
          (({1, 3} : Finset (Fin 5)) : Set (Fin 5)))ᶜ)).ConnectedComponent,
        ¬ C.IsNontrivial := by
  refine ⟨?_, by decide, ?_⟩
  · intro x hx
    fin_cases x <;> simp [pathGraph_adj] at hx ⊢
  · intro C hC
    obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, _, _, huv⟩ :=
      (ConnectedComponent.isNontrivial_iff_exists_adj C).mp hC
    have hu04 : u = 0 ∨ u = 4 := by
      revert hu
      fin_cases u <;> simp
    have hv04 : v = 0 ∨ v = 4 := by
      revert hv
      fin_cases v <;> simp
    rcases hu04 with rfl | rfl <;> rcases hv04 with rfl | rfl <;> simp [pathGraph_adj] at huv

/-- Sharpness witness on `⊤ : SimpleGraph (Fin 2)`: the complete graph on `2` vertices is
connected, has `Nat.card (Fin 2) = 2`, and contains no `2`-leaf star, so the hypothesis
`3 ≤ Nat.card V` is best possible. -/
theorem not_exists_largeStar_top_fin_two :
    (⊤ : SimpleGraph (Fin 2)).Connected ∧ Nat.card (Fin 2) = 2 ∧
      ¬ ∃ (c : Fin 2) (L : Finset (Fin 2)),
        (∀ x ∈ L, (⊤ : SimpleGraph (Fin 2)).Adj c x) ∧ 2 ≤ L.card := by
  refine ⟨connected_top, by simp, ?_⟩
  rintro ⟨c, L, hcL, hLcard⟩
  have hsub : L ⊆ ({c}ᶜ : Finset (Fin 2)) := by
    intro x hx
    simp only [Finset.mem_compl, Finset.mem_singleton]
    exact (hcL x hx).ne'
  have hle : L.card ≤ ({c}ᶜ : Finset (Fin 2)).card := Finset.card_le_card hsub
  have hcompl : ({c}ᶜ : Finset (Fin 2)).card = 1 := by
    fin_cases c <;> decide
  omega

end Witnesses

end SimpleGraph
