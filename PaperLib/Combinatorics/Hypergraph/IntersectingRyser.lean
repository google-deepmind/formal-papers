module

public import PaperLib.Combinatorics.Hypergraph.IntersectingFourPartite

import Mathlib.Data.Set.Card.Arithmetic

/-!
# The Intersecting Ryser Conjecture and Low-Rank Bounds (`r ≤ 4`)

This module formulates the intersecting special case of Ryser's conjecture
(`Hypergraph.IntersectingRyserConjectureFor` and `Hypergraph.IntersectingRyserConjecture`) over
finite `r`-partite `r`-uniform hypergraphs, together with their universe-polymorphic `V(H).Finite`
equivalences and elimination lemmas. Under standard Lean axioms, it refutes the vacuous `r = 1`
case (`Hypergraph.not_intersectingRyserConjectureFor_one`), deduces `r = 2` from König's theorem,
proves the `r = 3` intersecting bound `τ(H) ≤ 2`
(`Hypergraph.IsPartite.vertexCoverNum_le_two_of_intersecting`), and packages Gyárfás's `r = 4`
theorem as `Hypergraph.intersectingRyserConjectureFor_four`.

## Main declarations

- `Hypergraph.IntersectingRyserConjectureFor`, `Hypergraph.IntersectingRyserConjecture`:
  canonical `Prop` definitions for the intersecting Ryser conjecture (`τ(H) ≤ r - 1` whenever
  `H` is `r`-partite and `E(H).Intersecting`), with `_def`, `_iff_fin`, universe-polymorphic
  `_iff.{u}`, and `.vertexCoverNum_le.{u}` elimination API.
- `Hypergraph.not_intersectingRyserConjectureFor_one`: refutation at `r = 1` via a single-edge
  `1`-partite hypergraph.
- `Hypergraph.intersectingRyserConjectureFor_two`,
  `Hypergraph.IsPartite.vertexCoverNum_le_two_of_intersecting`,
  `Hypergraph.IsPartite.vertexCoverNum_le_two_of_matchingNum_le_one`,
  `Hypergraph.ryserConjectureFor_three_of_matchingNum_le_one`,
  `Hypergraph.intersectingRyserConjectureFor_three`,
  `Hypergraph.intersectingRyserConjectureFor_four`: unconditional bounds for `r = 2, 3, 4`.

## References

* Patrick White, *Tuza's Ryser-conjecture claim for four-partite hypergraphs with matching
  number two*, arXiv:2609.14281 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Hypergraph

section IntersectingConjecture

/-- **Intersecting Ryser conjecture for uniformity `r`**: every finite `r`-partite `r`-uniform
intersecting hypergraph `H` satisfies `τ(H) ≤ r - 1`. -/
@[expose] def IntersectingRyserConjectureFor (r : ℕ) : Prop :=
  ∀ (n : ℕ) (H : Hypergraph (Fin n)),
    H.IsPartite r → E(H).Intersecting → H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞)

/-- Definitional unfolding of `Hypergraph.IntersectingRyserConjectureFor`. -/
lemma intersectingRyserConjectureFor_def (r : ℕ) :
    IntersectingRyserConjectureFor r =
      ∀ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsPartite r → E(H).Intersecting → H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) := rfl

/-- Finite `Fin n` characterization of `Hypergraph.IntersectingRyserConjectureFor`. -/
@[simp, grind =]
lemma intersectingRyserConjectureFor_iff_fin (r : ℕ) :
    IntersectingRyserConjectureFor r ↔
      ∀ (n : ℕ) (H : Hypergraph (Fin n)),
        H.IsPartite r → E(H).Intersecting → H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) := Iff.rfl

private noncomputable def isoTransportFin {V : Type*} {H : Hypergraph V} (hV : V(H).Finite) :
    H.Iso (H.transportToUniv hV.equivFin) :=
  H.transportToUnivIso hV.equivFin

private def isoULift.{u} {n : ℕ} (H : Hypergraph (Fin n)) :
    H.Iso (H.image ULift.up.{u}) where
  toEquiv :=
    { toFun := fun x ↦ ⟨ULift.up x.val, Set.mem_image_of_mem ULift.up x.property⟩
      invFun := fun y ↦ ⟨y.val.down, by
        obtain ⟨x, hx, hxy⟩ := y.property; exact (congrArg ULift.down hxy) ▸ hx⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_edgeSet' := by
    ext f
    simp only [Set.mem_image, image_edgeSet]
    have himg : ∀ e ∈ E(H), Hypergraph.mapSet
        ({ toFun := fun x : V(H) ↦ ⟨ULift.up x.val, Set.mem_image_of_mem ULift.up x.property⟩
           invFun := fun y ↦ ⟨y.val.down, by
             obtain ⟨x, hx, hxy⟩ := y.property; exact (congrArg ULift.down hxy) ▸ hx⟩
           left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
          V(H) ≃ V(H.image ULift.up.{u})) e = ULift.up '' e := fun e he ↦ by
      ext y
      simp only [mem_mapSet_iff, Set.mem_image, Equiv.coe_fn_mk, Subtype.exists]
      exact ⟨fun ⟨x, _, hx, hxy⟩ ↦ ⟨x, hx, hxy⟩,
        fun ⟨x, hx, hxy⟩ ↦ ⟨x, H.mem_vertexSet_of_mem_edgeSet he hx, hx, hxy⟩⟩
    exact ⟨fun ⟨e, he, hf⟩ ↦ ⟨e, he, (himg e he).symm.trans hf⟩,
      fun ⟨e, he, hf⟩ ↦ ⟨e, he, (himg e he).trans hf⟩⟩

private lemma iso_intersecting_imp {A B : Type*} {G : Hypergraph A} {H : Hypergraph B}
    (φ : G.Iso H) (hG : E(G).Intersecting) : E(H).Intersecting := by
  intro f₁ hf₁ f₂ hf₂ hdisj
  obtain ⟨v, hv₁, hv₂⟩ :=
    hG.exists_mem_set (φ.symm_mapSet_mem_edgeSet hf₁) (φ.symm_mapSet_mem_edgeSet hf₂)
  obtain ⟨hvV, hvf₁⟩ := φ.symm.mem_mapSet_iff.mp hv₁
  obtain ⟨_, hvf₂⟩ := φ.symm.mem_mapSet_iff.mp hv₂
  exact Set.disjoint_left.mp hdisj hvf₁ hvf₂

private lemma iso_intersecting_iff {A B : Type*} {G : Hypergraph A} {H : Hypergraph B}
    (φ : G.Iso H) : E(G).Intersecting ↔ E(H).Intersecting :=
  ⟨iso_intersecting_imp φ, iso_intersecting_imp φ.symm⟩

/-- Universe-polymorphic characterization of `Hypergraph.IntersectingRyserConjectureFor` over
all hypergraphs with finite vertex set `V(H)`. -/
theorem intersectingRyserConjectureFor_iff.{u} {r : ℕ} :
    IntersectingRyserConjectureFor r ↔
      ∀ (V : Type u) (H : Hypergraph V), V(H).Finite → H.IsPartite r →
        E(H).Intersecting → H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) := by
  refine ⟨fun h V H hV hp hinter ↦ ?_, fun h n H hp hinter ↦ ?_⟩
  · let φ := isoTransportFin hV
    have h' := h _ (H.transportToUniv hV.equivFin) (φ.isPartite_iff.mp hp)
      ((iso_intersecting_iff φ).mp hinter)
    rwa [← φ.vertexCoverNum_eq] at h'
  · let φ := isoULift.{u} H
    have hVfin : V(H.image ULift.up.{u}).Finite := (Set.toFinite _).image ULift.up
    have h' := h (ULift.{u} (Fin n)) (H.image ULift.up.{u}) hVfin (φ.isPartite_iff.mp hp)
      ((iso_intersecting_iff φ).mp hinter)
    rwa [← φ.vertexCoverNum_eq] at h'

/-- Universe-polymorphic elimination of `Hypergraph.IntersectingRyserConjectureFor`. -/
theorem IntersectingRyserConjectureFor.vertexCoverNum_le.{u} {r : ℕ}
    (h : IntersectingRyserConjectureFor r) {V : Type u} {H : Hypergraph V}
    (hV : V(H).Finite) (hp : H.IsPartite r) (hinter : E(H).Intersecting) :
    H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) :=
  intersectingRyserConjectureFor_iff.{u}.mp h V H hV hp hinter

/-- **Intersecting Ryser conjecture**: for every `r ≥ 2`,
`Hypergraph.IntersectingRyserConjectureFor r` holds (open for `r ≥ 6`). -/
@[expose] def IntersectingRyserConjecture : Prop :=
  ∀ r : ℕ, 2 ≤ r → IntersectingRyserConjectureFor r

/-- Definitional unfolding of `Hypergraph.IntersectingRyserConjecture`. -/
lemma intersectingRyserConjecture_def :
    IntersectingRyserConjecture = ∀ r : ℕ, 2 ≤ r → IntersectingRyserConjectureFor r := rfl

/-- Finite `Fin n` characterization of `Hypergraph.IntersectingRyserConjecture`. -/
@[simp, grind =]
lemma intersectingRyserConjecture_iff_fin :
    IntersectingRyserConjecture ↔ ∀ r : ℕ, 2 ≤ r → IntersectingRyserConjectureFor r := Iff.rfl

/-- Universe-polymorphic characterization of `Hypergraph.IntersectingRyserConjecture`. -/
theorem intersectingRyserConjecture_iff.{u} :
    IntersectingRyserConjecture ↔
      ∀ r : ℕ, 2 ≤ r → ∀ (V : Type u) (H : Hypergraph V),
        V(H).Finite → H.IsPartite r → E(H).Intersecting →
          H.vertexCoverNum ≤ ((r - 1 : ℕ) : ℕ∞) :=
  forall₂_congr fun _ _ ↦ intersectingRyserConjectureFor_iff.{u}

end IntersectingConjecture

section LowRankBounds

private def singleEdgeFinTwo : Hypergraph (Fin 2) where
  vertexSet := Set.univ
  edgeSet := {{0}}
  subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _

private lemma isPartite_singleEdgeFinTwo_one : singleEdgeFinTwo.IsPartite 1 := by
  refine ⟨fun _ ↦ Set.univ, fun i j hij ↦ absurd (Subsingleton.elim i j) hij,
    Set.iUnion_const (Set.univ : Set (Fin 2)), ?_⟩
  rintro e he _
  rw [show e = {0} from he]
  exact ⟨0, ⟨by simp, Set.mem_univ _⟩, fun _ hw ↦ hw.1⟩

/-- Refutation of the vacuous `r = 1` intersecting Ryser bound via a single-edge `1`-uniform
hypergraph on `Fin 2`. -/
theorem not_intersectingRyserConjectureFor_one : ¬ IntersectingRyserConjectureFor 1 := by
  intro h
  have hinter : E(singleEdgeFinTwo).Intersecting := by
    intro e₁ he₁ e₂ he₂
    rw [show e₁ = {0} from he₁, show e₂ = {0} from he₂]
    simp
  have hbound := h 2 singleEdgeFinTwo isPartite_singleEdgeFinTwo_one hinter
  have hvc1 : 1 ≤ singleEdgeFinTwo.vertexCoverNum := by
    refine le_sInf fun _ ⟨T, hT, hm⟩ ↦ hm ▸ ?_
    rw [Set.one_le_encard_iff_nonempty]
    obtain ⟨x, _, hxT⟩ := hT {0} rfl
    exact ⟨x, hxT⟩
  exact absurd (by simpa using hvc1.trans hbound : (1 : ℕ∞) ≤ 0) (by decide)

/-- The `r = 2` intersecting Ryser bound follows immediately from König's theorem. -/
theorem intersectingRyserConjectureFor_two : IntersectingRyserConjectureFor 2 := by
  intro n H hp hinter
  have hle : H.vertexCoverNum ≤ H.matchingNum :=
    (hp.vertexCoverNum_eq_matchingNum_of_two (Set.toFinite _)).le
  exact hle.trans (by simpa using matchingNum_le_one_of_intersecting hinter)

/-- **Intersecting `3`-partite Ryser bound (`τ ≤ 2`).** Every intersecting `3`-partite
`3`-uniform hypergraph with finite vertex set has vertex-cover number at most `2`. -/
theorem IsPartite.vertexCoverNum_le_two_of_intersecting {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hp : H.IsPartite 3) (hinter : E(H).Intersecting) :
    H.vertexCoverNum ≤ 2 := by
  classical
  obtain ⟨P, hP⟩ := isPartite_iff_exists_isPartiteWith.mp hp
  let B := H.twoPartProj P 0 1
  by_cases hB : B.matchingNum ≤ 2
  · exact (hP.vertexCoverNum_le_twoPartProj_matchingNum hV (by decide : (0 : Fin 3) ≠ 1)).trans hB
  · have hlt : (2 : ℕ∞) < B.matchingNum := lt_of_not_ge hB
    have hfin : B.matchingNum < ⊤ := matchingNum_lt_top (hP.twoPartProj_vertexSet_finite hV 0 1)
    obtain ⟨M, hM, hMcard⟩ := exists_finset_matching_encard_eq_matchingNum hfin
    have hM3 : 3 ≤ M.card := by
      rw [← hMcard] at hlt
      exact Nat.cast_lt.mp hlt
    have hM3' : 3 ≤ Fintype.card M := by simpa using hM3
    let eM := Fintype.equivFin M
    let b : Fin 3 → Set V := fun t ↦ (eM.symm (Fin.castLE hM3' t)).val
    have hb_mem : ∀ t : Fin 3, b t ∈ E(B) := fun t ↦
      hM.1 (Finset.mem_coe.mpr (eM.symm (Fin.castLE hM3' t)).property)
    have hb_disj : ∀ {s t : Fin 3}, s ≠ t → Disjoint (b s) (b t) := fun {s t} hst ↦ by
      have hne : b s ≠ b t := fun heq ↦ by
        have hsub : eM.symm (Fin.castLE hM3' s) = eM.symm (Fin.castLE hM3' t) := Subtype.ext heq
        exact hst (Fin.ext (by
          simpa [Fin.castLE] using congrArg Fin.val (eM.symm.injective hsub)))
      exact hM.2 (eM.symm (Fin.castLE hM3' s)).property (eM.symm (Fin.castLE hM3' t)).property hne
    choose f hf hfb using fun t ↦ mem_twoPartProj_edgeSet_iff.mp (hb_mem t)
    have hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0) := fun s t heq ↦ by
      by_contra hst
      have hs0 : hP.partVertex (hf s) 0 ∈ b s :=
        hfb s ▸ ⟨hP.partVertex_mem_edge (hf s) 0, Or.inl (hP.partVertex_mem_part (hf s) 0)⟩
      have ht0 : hP.partVertex (hf t) 0 ∈ b t :=
        hfb t ▸ ⟨hP.partVertex_mem_edge (hf t) 0, Or.inl (hP.partVertex_mem_part (hf t) 0)⟩
      dsimp only at heq
      exact Set.disjoint_left.mp (hb_disj hst) hs0 (heq ▸ ht0)
    have hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1) := fun s t heq ↦ by
      by_contra hst
      have hs1 : hP.partVertex (hf s) 1 ∈ b s :=
        hfb s ▸ ⟨hP.partVertex_mem_edge (hf s) 1, Or.inr (hP.partVertex_mem_part (hf s) 1)⟩
      have ht1 : hP.partVertex (hf t) 1 ∈ b t :=
        hfb t ▸ ⟨hP.partVertex_mem_edge (hf t) 1, Or.inr (hP.partVertex_mem_part (hf t) 1)⟩
      dsimp only at heq
      exact Set.disjoint_left.mp (hb_disj hst) hs1 (heq ▸ ht1)
    let c : V := hP.partVertex (hf 0) 2
    have hc : ∀ t : Fin 3, hP.partVertex (hf t) 2 = c := fun t ↦ by
      by_cases ht0 : t = 0
      · subst ht0; rfl
      · obtain ⟨v, hvt, hv0⟩ := hinter.exists_mem_set (hf t) (hf 0)
        have hvV : v ∈ ⋃ i, P i := hP.iUnion_eq ▸ H.mem_vertexSet_of_mem_edgeSet (hf t) hvt
        obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hvV
        fin_cases i
        · exact absurd (hx₀ ((hP.partVertex_eq_of_mem (hf t) hvt hvi).trans
            (hP.partVertex_eq_of_mem (hf 0) hv0 hvi).symm)) ht0
        · exact absurd (hx₁ ((hP.partVertex_eq_of_mem (hf t) hvt hvi).trans
            (hP.partVertex_eq_of_mem (hf 0) hv0 hvi).symm)) ht0
        · exact (hP.partVertex_eq_of_mem (hf t) hvt hvi).trans
            (hP.partVertex_eq_of_mem (hf 0) hv0 hvi).symm
    have hcov : H.IsVertexCover {c} := by
      rw [isVertexCover_iff]
      intro g hg
      let S₀ := Finset.univ.filter fun t : Fin 3 ↦ hP.partVertex (hf t) 0 = hP.partVertex hg 0
      let S₁ := Finset.univ.filter fun t : Fin 3 ↦ hP.partVertex (hf t) 1 = hP.partVertex hg 1
      have hS₀ : S₀.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦ by
        simp only [S₀, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
        exact hx₀ (hs.trans ht.symm)
      have hS₁ : S₁.card ≤ 1 := Finset.card_le_one.mpr fun s hs t ht ↦ by
        simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hs ht
        exact hx₁ (hs.trans ht.symm)
      have hScard : 0 < (Finset.univ \ (S₀ ∪ S₁)).card := by
        have hsub : (S₀ ∪ S₁).card ≤ 2 :=
          (Finset.card_union_le S₀ S₁).trans (Nat.add_le_add hS₀ hS₁)
        have hcompl : (Finset.univ \ (S₀ ∪ S₁)).card = 3 - (S₀ ∪ S₁).card := by
          simp [Finset.card_sdiff]
        omega
      obtain ⟨t, ht⟩ := Finset.card_pos.mp hScard
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, S₀, S₁,
        Finset.mem_filter, true_and, not_or] at ht
      obtain ⟨v, hvg, hvf⟩ := hinter.exists_mem_set hg (hf t)
      have hvV : v ∈ ⋃ i, P i := hP.iUnion_eq ▸ H.mem_vertexSet_of_mem_edgeSet (hf t) hvf
      obtain ⟨i, hvi⟩ := Set.mem_iUnion.mp hvV
      fin_cases i
      · exact absurd ((hP.partVertex_eq_of_mem (hf t) hvf hvi).trans
          (hP.partVertex_eq_of_mem hg hvg hvi).symm) ht.1
      · exact absurd ((hP.partVertex_eq_of_mem (hf t) hvf hvi).trans
          (hP.partVertex_eq_of_mem hg hvg hvi).symm) ht.2
      · have hvc : v = c := (hP.partVertex_eq_of_mem (hf t) hvf hvi).symm.trans (hc t)
        exact ⟨c, hvc ▸ hvg, rfl⟩
    calc H.vertexCoverNum ≤ ({c} : Set V).encard := hcov.vertexCoverNum_le_encard
      _ = 1 := Set.encard_singleton c
      _ ≤ (2 : ℕ∞) := by decide

/-- Every `3`-partite `3`-uniform hypergraph with finite vertex set and `ν(H) ≤ 1` satisfies
`τ(H) ≤ 2`. -/
theorem IsPartite.vertexCoverNum_le_two_of_matchingNum_le_one {V : Type*} {H : Hypergraph V}
    (hV : V(H).Finite) (hp : H.IsPartite 3) (hν : H.matchingNum ≤ 1) :
    H.vertexCoverNum ≤ 2 :=
  hp.vertexCoverNum_le_two_of_intersecting hV
    ((hp.hasNonemptyEdges (by omega)).intersecting_iff_matchingNum_le_one.mpr hν)

/-- Ryser's bound `τ(H) ≤ 2 * ν(H)` holds for every finite `3`-partite `3`-uniform hypergraph
with `ν(H) ≤ 1`. -/
theorem ryserConjectureFor_three_of_matchingNum_le_one (n : ℕ) (H : Hypergraph (Fin n))
    (hp : H.IsPartite 3) (hν : H.matchingNum ≤ 1) :
    H.vertexCoverNum ≤ 2 * H.matchingNum := by
  rcases eq_or_ne H.matchingNum 0 with h0 | hne0
  · have hemp : E(H) = ∅ := by
      by_contra hne
      have hpos :=
        H.matchingNum_pos_iff_edgeSet_nonempty.mpr (Set.ne_empty_iff_nonempty.mp hne)
      rw [h0] at hpos
      simp at hpos
    have hcov0 : H.IsVertexCover ∅ := by simp [isVertexCover_iff, hemp]
    have hvc0 : H.vertexCoverNum = 0 :=
      nonpos_iff_eq_zero.mp (by simpa using hcov0.vertexCoverNum_le_encard)
    rw [h0, hvc0]
    simp
  · have h1 : H.matchingNum = 1 :=
      le_antisymm hν (Order.add_one_le_of_lt (pos_iff_ne_zero.mpr hne0))
    rw [h1, mul_one]
    exact hp.vertexCoverNum_le_two_of_matchingNum_le_one (Set.toFinite _) hν

/-- The `r = 3` intersecting Ryser bound `IntersectingRyserConjectureFor 3`. -/
theorem intersectingRyserConjectureFor_three : IntersectingRyserConjectureFor 3 :=
  fun _ _ hp hinter ↦ hp.vertexCoverNum_le_two_of_intersecting (Set.toFinite _) hinter

/-- Gyárfás's `r = 4` theorem establishes `IntersectingRyserConjectureFor 4`. -/
theorem intersectingRyserConjectureFor_four : IntersectingRyserConjectureFor 4 :=
  fun _ _ hp hinter ↦ hp.vertexCoverNum_le_three_of_intersecting (Set.toFinite _) hinter

end LowRankBounds

end Hypergraph
