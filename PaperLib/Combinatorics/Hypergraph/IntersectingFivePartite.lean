module

public import PaperLib.Combinatorics.Hypergraph.IntersectingRyser
public import PaperLib.Combinatorics.Hypergraph.FivePartiteStars

/-!
# Tuza's Intersecting `5`-Partite Ryser Theorem (`τ ≤ 4`)

This module proves Tuza's theorem for intersecting `5`-partite `5`-uniform hypergraphs: every
`5`-partite `5`-uniform intersecting hypergraph `H` with finite vertex set satisfies `τ(H) ≤ 4`
(`Hypergraph.IsPartite.vertexCoverNum_le_four_of_intersecting`). Equivalently,
`Hypergraph.IntersectingRyserConjectureFor 5` holds unconditionally under standard Lean axioms
(`Hypergraph.intersectingRyserConjectureFor_five`).

Combining `PaperLib.Combinatorics.Hypergraph.FivePartiteProjection` and
`PaperLib.Combinatorics.Hypergraph.FivePartiteStars` (which settle the monochromatic `5-0` star
and `4-1` split cases), the present module handles the remaining `3-2` split case
(`vertexCoverNum_le_four_of_three_two_split`) and assembles the full proof via the two-part
projection onto parts `0` and `1`:
- if `ν(B) ≤ 4`, König's theorem gives `τ(H) ≤ 4`;
- if `ν(B) ≥ 5`, `5` base-disjoint edges either yield a `5-0` star, a `4-1` split, or a
  coordinate of image size at most `2` splitting `3-2` on `Fin 5`.

## Main declarations

- `Hypergraph.IsPartite.vertexCoverNum_le_four_of_intersecting`: `τ(H) ≤ 4` for every
  intersecting `5`-partite hypergraph with finite vertex set.
- `Hypergraph.IsPartite.vertexCoverNum_le_four_of_matchingNum_le_one`: `τ(H) ≤ 4` whenever
  `V(H).Finite`, `H.IsPartite 5`, and `H.matchingNum ≤ 1`.
- `Hypergraph.ryserConjectureFor_five_of_matchingNum_le_one`: `τ(H) ≤ 4 * ν(H)` for finite
  `5`-partite hypergraphs with `ν(H) ≤ 1`.
- `Hypergraph.intersectingRyserConjectureFor_five`: `IntersectingRyserConjectureFor 5`.

## References

* Patrick White, *Tuza's Ryser-conjecture claim for four-partite hypergraphs with matching
  number two*, arXiv:2609.14281 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Hypergraph

section TuzaFivePartite

variable {V : Type*}

private lemma vertexCoverNum_le_four_of_finset {H : Hypergraph V} {T : Finset V}
    (hT : H.IsVertexCover (T : Set V)) (hcard : T.card ≤ 4) :
    H.vertexCoverNum ≤ 4 :=
  hT.vertexCoverNum_le_encard.trans
    ((Set.encard_coe_eq_coe_finsetCard T).symm ▸ Nat.cast_le.mpr hcard)

private lemma card_insert4_le [DecidableEq V] (a b c d : V) :
    ({a, b, c, d} : Finset V).card ≤ 4 :=
  (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
    ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)

private lemma card_univ_sdiff_fin5 (S : Finset (Fin 5)) :
    (Finset.univ \ S).card + S.card = 5 := by
  rw [Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]

private lemma not_isVertexCover_witness {H : Hypergraph V} {T : Finset V}
    (hT : ¬ H.IsVertexCover (T : Set V)) : ∃ g ∈ E(H), ∀ v ∈ T, v ∉ g := by
  rw [isVertexCover_iff] at hT
  push Not at hT
  obtain ⟨g, hg, hdisj⟩ := hT
  exact ⟨g, hg, fun v hv hvg ↦
    Set.disjoint_left.mp (Set.disjoint_iff_inter_eq_empty.mpr hdisj) hvg (Finset.mem_coe.mpr hv)⟩

private lemma three_two_coord_ne {α : Type*} [DecidableEq α]
    (C₁ : Finset (Fin 5)) (hC1 : C₁.card = 3)
    {u₃ u₄ : Fin 5} (hu_ne : u₃ ≠ u₄) (hu3 : u₃ ∉ C₁) (hu4 : u₄ ∉ C₁)
    (u v : Fin 5 → α)
    (huv3 : ∀ t ∈ C₁, u t = u u₃ ∨ v t = v u₃)
    (huv4 : ∀ t ∈ C₁, u t = u u₄ ∨ v t = v u₄)
    (hu_le3 : ∀ y : α, (fiveTupleFiber u y).card ≤ 3)
    (hv_le3 : ∀ z : α, (fiveTupleFiber v z).card ≤ 3) :
    u u₃ ≠ u u₄ := by
  intro hueq
  let A' := C₁.filter fun t ↦ u t = u u₃
  let B' := C₁.filter fun t ↦ ¬ u t = u u₃
  have hAB' : A'.card + B'.card = 3 := by
    rw [Finset.card_filter_add_card_filter_not (p := fun t ↦ u t = u u₃), hC1]
  have hdisjA : Disjoint ({u₃, u₄} : Finset (Fin 5)) A' :=
    Finset.disjoint_left.mpr fun t ht htA ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact hu3 (Finset.mem_filter.mp htA).1
    · exact hu4 (Finset.mem_filter.mp htA).1
  by_cases hA2 : 2 ≤ A'.card
  · have hsub : {u₃, u₄} ∪ A' ⊆ fiveTupleFiber u (u u₃) := fun t ht ↦ by
      rcases Finset.mem_union.mp ht with ht2 | htA
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht2
        rcases ht2 with rfl | rfl
        · exact mem_fiveTupleFiber_iff.mpr rfl
        · exact mem_fiveTupleFiber_iff.mpr hueq.symm
      · exact mem_fiveTupleFiber_iff.mpr (Finset.mem_filter.mp htA).2
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisjA, Finset.card_pair hu_ne] at h4
    have hle3 := hu_le3 (u u₃)
    omega
  · have hB2 : 2 ≤ B'.card := by omega
    have hdisjB : Disjoint ({u₃, u₄} : Finset (Fin 5)) B' :=
      Finset.disjoint_left.mpr fun t ht htB ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact hu3 (Finset.mem_filter.mp htB).1
        · exact hu4 (Finset.mem_filter.mp htB).1
    obtain ⟨t₀, ht₀⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
    have ht₀' := Finset.mem_filter.mp ht₀
    have hvt₀3 : v t₀ = v u₃ := (huv3 t₀ ht₀'.1).resolve_left ht₀'.2
    have hvt₀4 : v t₀ = v u₄ := (huv4 t₀ ht₀'.1).resolve_left (fun h ↦ ht₀'.2 (h.trans hueq.symm))
    have hsub : {u₃, u₄} ∪ B' ⊆ fiveTupleFiber v (v u₃) := fun t ht ↦ by
      rcases Finset.mem_union.mp ht with ht2 | htB
      · simp only [Finset.mem_insert, Finset.mem_singleton] at ht2
        rcases ht2 with rfl | rfl
        · exact mem_fiveTupleFiber_iff.mpr rfl
        · exact mem_fiveTupleFiber_iff.mpr (hvt₀4.symm.trans hvt₀3)
      · have ht' := Finset.mem_filter.mp htB
        exact mem_fiveTupleFiber_iff.mpr ((huv3 t ht'.1).resolve_left ht'.2)
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisjB, Finset.card_pair hu_ne] at h4
    have hle3 := hv_le3 (v u₃)
    omega

private lemma three_two_cover_of_witnesses
    {H : Hypergraph V} {P : Fin 5 → Set V}
    (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {f : Fin 5 → Set V} (hf : ∀ t : Fin 5, f t ∈ E(H))
    (hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0))
    (hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1))
    {s₂ s₃ s₄ : Fin 5} {cStar c' : V}
    (hs₂₃ : s₂ ≠ s₃) (hs₂₄ : s₂ ≠ s₄)
    (hcs₂ : hP.partVertex (hf s₂) 2 = cStar)
    (hcs₃ : hP.partVertex (hf s₃) 2 = c') (hcs₄ : hP.partVertex (hf s₄) 2 = c')
    (hds_ne : hP.partVertex (hf s₃) 3 ≠ hP.partVertex (hf s₄) 3)
    (hes_ne : hP.partVertex (hf s₃) 4 ≠ hP.partVertex (hf s₄) 4)
    {A : Finset (Fin 5)} (hAeq : A.card = 2)
    (hs₂A : s₂ ∉ A) (hs₃A : s₃ ∉ A) (hs₄A : s₄ ∉ A)
    (hU : ∀ t : Fin 5, t ∈ A ∨ t = s₂ ∨ t = s₃ ∨ t = s₄)
    (hAc : ∀ a ∈ A, hP.partVertex (hf a) 2 = cStar)
    (hAd : ∀ a ∈ A, hP.partVertex (hf a) 3 = hP.partVertex (hf s₃) 3)
    (hAe : ∀ a ∈ A, hP.partVertex (hf a) 4 = hP.partVertex (hf s₄) 4)
    (hds₂ : hP.partVertex (hf s₂) 3 = hP.partVertex (hf s₄) 3)
    (hes₂ : hP.partVertex (hf s₂) 4 = hP.partVertex (hf s₃) 4) :
    H.vertexCoverNum ≤ 4 := by
  classical
  let c : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 2
  let d : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 3
  let e : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 4
  let T₁ : Finset V := {cStar, c', d s₃, e s₄}
  let T₂ : Finset V := {cStar, c', d s₃, d s₄}
  let T₃ : Finset V := {cStar, c', e s₃, e s₄}
  by_cases hT₁ : H.IsVertexCover (T₁ : Set V)
  · exact vertexCoverNum_le_four_of_finset hT₁ (card_insert4_le _ _ _ _)
  by_cases hT₂ : H.IsVertexCover (T₂ : Set V)
  · exact vertexCoverNum_le_four_of_finset hT₂ (card_insert4_le _ _ _ _)
  by_cases hT₃ : H.IsVertexCover (T₃ : Set V)
  · exact vertexCoverNum_le_four_of_finset hT₃ (card_insert4_le _ _ _ _)
  obtain ⟨g₁, hg₁, hg₁_miss⟩ := not_isVertexCover_witness hT₁
  obtain ⟨g₂, hg₂, hg₂_miss⟩ := not_isVertexCover_witness hT₂
  obtain ⟨g₃, hg₃, hg₃_miss⟩ := not_isVertexCover_witness hT₃
  have hc_dich : ∀ t : Fin 5, c t = cStar ∨ c t = c' := fun t ↦ by
    rcases hU t with htA | rfl | rfl | rfl
    · exact Or.inl (hAc t htA)
    · exact Or.inl hcs₂
    · exact Or.inr hcs₃
    · exact Or.inr hcs₄
  have hd_dich : ∀ t : Fin 5, d t = d s₃ ∨ d t = d s₄ := fun t ↦ by
    rcases hU t with htA | rfl | rfl | rfl
    · exact Or.inl (hAd t htA)
    · exact Or.inr hds₂
    · exact Or.inl rfl
    · exact Or.inr rfl
  have he_dich : ∀ t : Fin 5, e t = e s₃ ∨ e t = e s₄ := fun t ↦ by
    rcases hU t with htA | rfl | rfl | rfl
    · exact Or.inr (hAe t htA)
    · exact Or.inl hes₂
    · exact Or.inl rfl
    · exact Or.inr rfl
  obtain ⟨⟨a₀, ha₀A, ha₀⟩, ⟨a₁, ha₁A, ha₁⟩⟩ :=
    (hP.card_le_two_of_miss_tail_five hinter hf hx₀ hx₁ hg₁ (S := A) fun a ha ↦
      ⟨fun h ↦ hg₁_miss cStar (by simp [T₁])
          ((hAc a ha).symm.trans h ▸ hP.partVertex_mem_edge hg₁ 2),
       fun h ↦ hg₁_miss (d s₃) (by simp [T₁])
          (by dsimp [d]; rw [← hAd a ha, h]; exact hP.partVertex_mem_edge hg₁ 3),
       fun h ↦ hg₁_miss (e s₄) (by simp [T₁])
          (by dsimp [e]; rw [← hAe a ha, h]; exact hP.partVertex_mem_edge hg₁ 4)⟩).2
      (by omega)
  have heq₁ : Finset.univ.filter (fun t : Fin 5 ↦
      c t = hP.partVertex hg₁ 2 ∨ d t = hP.partVertex hg₁ 3 ∨
      e t = hP.partVertex hg₁ 4) = {s₂, s₃, s₄} := by
    refine Finset.eq_of_subset_of_card_le (fun t ht ↦ ?_) ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases hU t with htA | rfl | rfl | rfl
      · exfalso
        rcases ht with hc' | hd' | he'
        · exact hg₁_miss cStar (by simp [T₁])
            ((hAc t htA).symm.trans hc' ▸ hP.partVertex_mem_edge hg₁ 2)
        · exact hg₁_miss (d s₃) (by simp [T₁])
            (by dsimp [d] at hd' ⊢; rw [← hAd t htA, hd']; exact hP.partVertex_mem_edge hg₁ 3)
        · exact hg₁_miss (e s₄) (by simp [T₁])
            (by dsimp [e] at he' ⊢; rw [← hAe t htA, he']; exact hP.partVertex_mem_edge hg₁ 4)
      · simp
      · simp
      · simp
    · exact ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_insert_le _ _).trans (by simp)) 1)).trans
          (hP.three_le_card_tail_hits_five hinter hf hx₀ hx₁ hg₁)
  have hg₁_3 : hP.partVertex hg₁ 3 = d s₄ := by
    have hs4 : s₄ ∈ Finset.univ.filter fun t : Fin 5 ↦
        c t = hP.partVertex hg₁ 2 ∨ d t = hP.partVertex hg₁ 3 ∨
        e t = hP.partVertex hg₁ 4 := heq₁ ▸ by simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs4
    rcases hs4 with h | h | h
    · exact absurd (by dsimp [c] at h; rw [← hcs₄, h]; exact hP.partVertex_mem_edge hg₁ 2)
        (hg₁_miss c' (by simp [T₁]))
    · exact h.symm
    · exact absurd (by dsimp [e] at h ⊢; rw [h]; exact hP.partVertex_mem_edge hg₁ 4)
        (hg₁_miss (e s₄) (by simp [T₁]))
  have hg₁_4 : hP.partVertex hg₁ 4 = e s₃ := by
    have hs3 : s₃ ∈ Finset.univ.filter fun t : Fin 5 ↦
        c t = hP.partVertex hg₁ 2 ∨ d t = hP.partVertex hg₁ 3 ∨
        e t = hP.partVertex hg₁ 4 := heq₁ ▸ by simp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs3
    rcases hs3 with h | h | h
    · exact absurd (by dsimp [c] at h; rw [← hcs₃, h]; exact hP.partVertex_mem_edge hg₁ 2)
        (hg₁_miss c' (by simp [T₁]))
    · exact absurd (by dsimp [d] at h ⊢; rw [h]; exact hP.partVertex_mem_edge hg₁ 3)
        (hg₁_miss (d s₃) (by simp [T₁]))
    · exact h.symm
  have hg₂_4 : hP.partVertex hg₂ 4 = e s₄ := by
    have h3 := hP.three_le_card_tail_hits_five hinter hf hx₀ hx₁ hg₂
    have hsub : (Finset.univ.filter fun t : Fin 5 ↦
        c t = hP.partVertex hg₂ 2 ∨ d t = hP.partVertex hg₂ 3 ∨
        e t = hP.partVertex hg₂ 4) ⊆ fiveTupleFiber e (hP.partVertex hg₂ 4) := fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with hc' | hd' | he'
      · rcases hc_dich t with h | h
        · exact absurd (h ▸ hc'.symm ▸ hP.partVertex_mem_edge hg₂ 2)
            (hg₂_miss cStar (by simp [T₂]))
        · exact absurd (h ▸ hc'.symm ▸ hP.partVertex_mem_edge hg₂ 2)
            (hg₂_miss c' (by simp [T₂]))
      · rcases hd_dich t with h | h
        · exact absurd (h ▸ hd'.symm ▸ hP.partVertex_mem_edge hg₂ 3)
            (hg₂_miss (d s₃) (by simp [T₂]))
        · exact absurd (h ▸ hd'.symm ▸ hP.partVertex_mem_edge hg₂ 3)
            (hg₂_miss (d s₄) (by simp [T₂]))
      · exact mem_fiveTupleFiber_iff.mpr he'
    by_contra hne
    have hsub23 : fiveTupleFiber e (hP.partVertex hg₂ 4) ⊆ {s₂, s₃} := fun t ht ↦ by
      have het : e t = hP.partVertex hg₂ 4 := mem_fiveTupleFiber_iff.mp ht
      dsimp only [e] at het
      rcases hU t with htA | rfl | rfl | rfl
      · exact absurd (het.symm.trans (hAe t htA)) hne
      · simp
      · simp
      · exact absurd het.symm hne
    have hcard := (h3.trans (Finset.card_le_card hsub)).trans
      ((Finset.card_le_card hsub23).trans (Finset.card_insert_le _ _))
    simp at hcard
  obtain ⟨⟨u₂₀, hu₂₀_mem, hu₂₀⟩, ⟨u₂₁, hu₂₁_mem, hu₂₁⟩⟩ :=
    (hP.card_le_two_of_miss_tail_five hinter hf hx₀ hx₁ hg₂ (S := {s₂, s₃}) fun b hb ↦ by
      refine ⟨?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hb with hb2 | hb3
        · rw [hb2]
          exact fun h ↦ hg₂_miss cStar (by simp [T₂])
            (hcs₂ ▸ h ▸ hP.partVertex_mem_edge hg₂ 2)
        · rw [Finset.mem_singleton.mp hb3]
          exact fun h ↦ hg₂_miss c' (by simp [T₂])
            (hcs₃ ▸ h ▸ hP.partVertex_mem_edge hg₂ 2)
      · rcases Finset.mem_insert.mp hb with hb2 | hb3
        · rw [hb2]
          exact fun h ↦ hg₂_miss (d s₄) (by simp [T₂])
            (by dsimp [d]; rw [← hds₂, h]; exact hP.partVertex_mem_edge hg₂ 3)
        · rw [Finset.mem_singleton.mp hb3]
          exact fun h ↦ hg₂_miss (d s₃) (by simp [T₂])
            (by dsimp [d]; rw [h]; exact hP.partVertex_mem_edge hg₂ 3)
      · rw [hg₂_4]
        rcases Finset.mem_insert.mp hb with hb2 | hb3
        · rw [hb2]
          dsimp only [e]
          rw [hes₂]
          exact hes_ne
        · rw [Finset.mem_singleton.mp hb3]
          exact hes_ne).2 (by rw [Finset.card_pair hs₂₃])
  have hg₃_3 : hP.partVertex hg₃ 3 = d s₃ := by
    have h3 := hP.three_le_card_tail_hits_five hinter hf hx₀ hx₁ hg₃
    have hsub : (Finset.univ.filter fun t : Fin 5 ↦
        c t = hP.partVertex hg₃ 2 ∨ d t = hP.partVertex hg₃ 3 ∨
        e t = hP.partVertex hg₃ 4) ⊆ fiveTupleFiber d (hP.partVertex hg₃ 3) := fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with hc' | hd' | he'
      · rcases hc_dich t with h | h
        · exact absurd (h ▸ hc'.symm ▸ hP.partVertex_mem_edge hg₃ 2)
            (hg₃_miss cStar (by simp [T₃]))
        · exact absurd (h ▸ hc'.symm ▸ hP.partVertex_mem_edge hg₃ 2)
            (hg₃_miss c' (by simp [T₃]))
      · exact mem_fiveTupleFiber_iff.mpr hd'
      · rcases he_dich t with h | h
        · exact absurd (h ▸ he'.symm ▸ hP.partVertex_mem_edge hg₃ 4)
            (hg₃_miss (e s₃) (by simp [T₃]))
        · exact absurd (h ▸ he'.symm ▸ hP.partVertex_mem_edge hg₃ 4)
            (hg₃_miss (e s₄) (by simp [T₃]))
    by_contra hne
    have hsub24 : fiveTupleFiber d (hP.partVertex hg₃ 3) ⊆ {s₂, s₄} := fun t ht ↦ by
      have hdt : d t = hP.partVertex hg₃ 3 := mem_fiveTupleFiber_iff.mp ht
      dsimp only [d] at hdt
      rcases hU t with htA | rfl | rfl | rfl
      · exact absurd (hdt.symm.trans (hAd t htA)) hne
      · simp
      · exact absurd hdt.symm hne
      · simp
    have hcard := (h3.trans (Finset.card_le_card hsub)).trans
      ((Finset.card_le_card hsub24).trans (Finset.card_insert_le _ _))
    simp at hcard
  obtain ⟨⟨u₃₀, hu₃₀_mem, hu₃₀⟩, ⟨u₃₁, hu₃₁_mem, hu₃₁⟩⟩ :=
    (hP.card_le_two_of_miss_tail_five hinter hf hx₀ hx₁ hg₃ (S := {s₂, s₄}) fun b hb ↦ by
      refine ⟨?_, ?_, ?_⟩
      · rcases Finset.mem_insert.mp hb with hb2 | hb4
        · rw [hb2]
          exact fun h ↦ hg₃_miss cStar (by simp [T₃])
            (hcs₂ ▸ h ▸ hP.partVertex_mem_edge hg₃ 2)
        · rw [Finset.mem_singleton.mp hb4]
          exact fun h ↦ hg₃_miss c' (by simp [T₃])
            (hcs₄ ▸ h ▸ hP.partVertex_mem_edge hg₃ 2)
      · rw [hg₃_3]
        rcases Finset.mem_insert.mp hb with hb2 | hb4
        · rw [hb2]
          dsimp only [d]
          rw [hds₂]
          exact hds_ne.symm
        · rw [Finset.mem_singleton.mp hb4]
          exact hds_ne.symm
      · rcases Finset.mem_insert.mp hb with hb2 | hb4
        · rw [hb2]
          exact fun h ↦ hg₃_miss (e s₃) (by simp [T₃])
            (by dsimp [e]; rw [← hes₂, h]; exact hP.partVertex_mem_edge hg₃ 4)
        · rw [Finset.mem_singleton.mp hb4]
          exact fun h ↦ hg₃_miss (e s₄) (by simp [T₃])
            (by dsimp [e]; rw [h]; exact hP.partVertex_mem_edge hg₃ 4)).2
      (by rw [Finset.card_pair hs₂₄])
  have hnotA_23 : ∀ u ∈ ({s₂, s₃} : Finset (Fin 5)), u ∉ A := fun u hu huA ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu3
    · exact hs₂A huA
    · rw [Finset.mem_singleton.mp hu3] at huA; exact hs₃A huA
  have hnotA_24 : ∀ u ∈ ({s₂, s₄} : Finset (Fin 5)), u ∉ A := fun u hu huA ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu4
    · exact hs₂A huA
    · rw [Finset.mem_singleton.mp hu4] at huA; exact hs₄A huA
  have hc12 : hP.partVertex hg₁ 2 = hP.partVertex hg₂ 2 := by
    obtain ⟨i, hi⟩ := hP.exists_partVertex_eq_of_inter hinter hg₁ hg₂
    fin_cases i
    · exact absurd ((hx₀ (ha₀.symm.trans (hi.trans hu₂₀))) ▸ ha₀A) (hnotA_23 u₂₀ hu₂₀_mem)
    · exact absurd ((hx₁ (ha₁.symm.trans (hi.trans hu₂₁))) ▸ ha₁A) (hnotA_23 u₂₁ hu₂₁_mem)
    · exact hi
    · exact absurd ((hg₁_3.symm.trans hi) ▸ hP.partVertex_mem_edge hg₂ 3)
        (hg₂_miss (d s₄) (by simp [T₂]))
    · exact absurd (hg₁_4.symm.trans (hi.trans hg₂_4)) hes_ne
  have hc13 : hP.partVertex hg₁ 2 = hP.partVertex hg₃ 2 := by
    obtain ⟨i, hi⟩ := hP.exists_partVertex_eq_of_inter hinter hg₁ hg₃
    fin_cases i
    · exact absurd ((hx₀ (ha₀.symm.trans (hi.trans hu₃₀))) ▸ ha₀A) (hnotA_24 u₃₀ hu₃₀_mem)
    · exact absurd ((hx₁ (ha₁.symm.trans (hi.trans hu₃₁))) ▸ ha₁A) (hnotA_24 u₃₁ hu₃₁_mem)
    · exact hi
    · exact absurd (hg₁_3.symm.trans (hi.trans hg₃_3)) hds_ne.symm
    · exact absurd ((hg₁_4.symm.trans hi) ▸ hP.partVertex_mem_edge hg₃ 4)
        (hg₃_miss (e s₃) (by simp [T₃]))
  let cTwo := hP.partVertex hg₁ 2
  refine vertexCoverNum_le_four_of_finset (T := {cStar, cTwo, d s₃, e s₄}) ?_
    (card_insert4_le _ _ _ _)
  by_contra hcov
  obtain ⟨g, hg, hg_miss⟩ := not_isVertexCover_witness hcov
  obtain ⟨⟨a₀', ha₀'A, ha₀'⟩, ⟨a₁', ha₁'A, ha₁'⟩⟩ :=
    (hP.card_le_two_of_miss_tail_five hinter hf hx₀ hx₁ hg (S := A) fun a ha ↦
      ⟨fun h ↦ hg_miss cStar (by simp)
          ((hAc a ha).symm.trans h ▸ hP.partVertex_mem_edge hg 2),
       fun h ↦ hg_miss (d s₃) (by simp)
          (by dsimp [d]; rw [← hAd a ha, h]; exact hP.partVertex_mem_edge hg 3),
       fun h ↦ hg_miss (e s₄) (by simp)
          (by dsimp [e]; rw [← hAe a ha, h]; exact hP.partVertex_mem_edge hg 4)⟩).2
      (by omega)
  have hnot_d4 : hP.partVertex hg 3 ≠ d s₄ := fun hd4 ↦
    hP.inter_fin5_contradiction hinter hg hg₂
      (fun h ↦ hnotA_23 u₂₀ hu₂₀_mem ((hx₀ (ha₀'.symm.trans (h.trans hu₂₀))) ▸ ha₀'A))
      (fun h ↦ hnotA_23 u₂₁ hu₂₁_mem ((hx₁ (ha₁'.symm.trans (h.trans hu₂₁))) ▸ ha₁'A))
      (fun h ↦ hg_miss cTwo (by simp)
        (by dsimp [cTwo]; rw [hc12, ← h]; exact hP.partVertex_mem_edge hg 2))
      (fun h ↦ hg₂_miss (d s₄) (by simp [T₂])
        (by dsimp only [d] at hd4 ⊢; rw [← hd4, h]; exact hP.partVertex_mem_edge hg₂ 3))
      (fun h ↦ hg_miss (e s₄) (by simp)
        (by rw [← hg₂_4, ← h]; exact hP.partVertex_mem_edge hg 4))
  have hnot_e3 : hP.partVertex hg 4 ≠ e s₃ := fun he3 ↦
    hP.inter_fin5_contradiction hinter hg hg₃
      (fun h ↦ hnotA_24 u₃₀ hu₃₀_mem ((hx₀ (ha₀'.symm.trans (h.trans hu₃₀))) ▸ ha₀'A))
      (fun h ↦ hnotA_24 u₃₁ hu₃₁_mem ((hx₁ (ha₁'.symm.trans (h.trans hu₃₁))) ▸ ha₁'A))
      (fun h ↦ hg_miss cTwo (by simp)
        (by dsimp [cTwo]; rw [hc13, ← h]; exact hP.partVertex_mem_edge hg 2))
      (fun h ↦ hg_miss (d s₃) (by simp)
        (by rw [← hg₃_3, ← h]; exact hP.partVertex_mem_edge hg 3))
      (fun h ↦ hg₃_miss (e s₃) (by simp [T₃])
        (by dsimp only [e] at he3 ⊢; rw [← he3, h]; exact hP.partVertex_mem_edge hg₃ 4))
  exact hP.inter_fin5_contradiction hinter hg (hf s₂)
    (fun h ↦ hs₂A ((hx₀ (ha₀'.symm.trans h)) ▸ ha₀'A))
    (fun h ↦ hs₂A ((hx₁ (ha₁'.symm.trans h)) ▸ ha₁'A))
    (fun h ↦ hg_miss cStar (by simp) (hcs₂ ▸ h ▸ hP.partVertex_mem_edge hg 2))
    (fun h ↦ hnot_d4 (by dsimp [d]; rw [← hds₂, h]))
    (fun h ↦ hnot_e3 (by dsimp [e]; rw [← hes₂, h]))

private lemma vertexCoverNum_le_four_of_three_two_split [DecidableEq V]
    {H : Hypergraph V} {P : Fin 5 → Set V}
    (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {f : Fin 5 → Set V} (hf : ∀ t : Fin 5, f t ∈ E(H))
    (hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0))
    (hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1))
    {cStar c' : V} (hne_c : c' ≠ cStar)
    (hc_dich : ∀ t : Fin 5,
      hP.partVertex (hf t) 2 = cStar ∨ hP.partVertex (hf t) 2 = c')
    (hC1_card : (fiveTupleFiber (fun t ↦ hP.partVertex (hf t) 2) cStar).card = 3)
    (hC2_card : (fiveTupleFiber (fun t ↦ hP.partVertex (hf t) 2) c').card = 2)
    (hd_le3 : ∀ y : V, (fiveTupleFiber (fun t ↦ hP.partVertex (hf t) 3) y).card ≤ 3)
    (he_le3 : ∀ z : V, (fiveTupleFiber (fun t ↦ hP.partVertex (hf t) 4) z).card ≤ 3) :
    H.vertexCoverNum ≤ 4 := by
  let c : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 2
  let d : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 3
  let e : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 4
  let C₁ := fiveTupleFiber c cStar
  let C₂ := fiveTupleFiber c c'
  obtain ⟨u₃, u₄, hu_ne, hC₂_eq⟩ := Finset.card_eq_two.mp hC2_card
  have hu₃C₂ : u₃ ∈ C₂ := by dsimp only [C₂, c]; rw [hC₂_eq]; simp
  have hu₄C₂ : u₄ ∈ C₂ := by dsimp only [C₂, c]; rw [hC₂_eq]; simp
  have hcu₃ : c u₃ = c' := (mem_fiveTupleFiber_iff (u := c) (y := c') (t := u₃)).mp hu₃C₂
  have hcu₄ : c u₄ = c' := (mem_fiveTupleFiber_iff (u := c) (y := c') (t := u₄)).mp hu₄C₂
  have hu3C1 : u₃ ∉ C₁ := fun h ↦
    hne_c (hcu₃.symm.trans ((mem_fiveTupleFiber_iff (u := c) (y := cStar) (t := u₃)).mp h))
  have hu4C1 : u₄ ∉ C₁ := fun h ↦
    hne_c (hcu₄.symm.trans ((mem_fiveTupleFiber_iff (u := c) (y := cStar) (t := u₄)).mp h))
  have hdu_ne : d u₃ ≠ d u₄ :=
    three_two_coord_ne C₁ hC1_card hu_ne hu3C1 hu4C1 d e
      (fun t ht ↦ (hP.pairwise_tail_eq_five hinter hf hx₀ hx₁ t u₃).resolve_left (by
        have hct := (mem_fiveTupleFiber_iff (u := c) (y := cStar) (t := t)).mp ht
        dsimp [c] at hct hcu₃
        rw [hct, hcu₃]
        exact hne_c.symm))
      (fun t ht ↦ (hP.pairwise_tail_eq_five hinter hf hx₀ hx₁ t u₄).resolve_left (by
        have hct := (mem_fiveTupleFiber_iff (u := c) (y := cStar) (t := t)).mp ht
        dsimp [c] at hct hcu₄
        rw [hct, hcu₄]
        exact hne_c.symm))
      hd_le3 he_le3
  have heu_ne : e u₃ ≠ e u₄ :=
    three_two_coord_ne C₁ hC1_card hu_ne hu3C1 hu4C1 e d
      (fun t ht ↦ ((hP.pairwise_tail_eq_five hinter hf hx₀ hx₁ t u₃).resolve_left (by
        have hct := (mem_fiveTupleFiber_iff (u := c) (y := cStar) (t := t)).mp ht
        dsimp [c] at hct hcu₃
        rw [hct, hcu₃]
        exact hne_c.symm)).symm)
      (fun t ht ↦ ((hP.pairwise_tail_eq_five hinter hf hx₀ hx₁ t u₄).resolve_left (by
        have hct := (mem_fiveTupleFiber_iff (u := c) (y := cStar) (t := t)).mp ht
        dsimp [c] at hct hcu₄
        rw [hct, hcu₄]
        exact hne_c.symm)).symm)
      he_le3 hd_le3
  let A₀ := C₁.filter fun t ↦ d t = d u₃ ∧ e t = e u₄
  let B₀ := C₁.filter fun t ↦ d t = d u₄ ∧ e t = e u₃
  have hdisjA₀B₀ : Disjoint A₀ B₀ := Finset.disjoint_left.mpr fun t htA htB ↦
    hdu_ne ((Finset.mem_filter.mp htA).2.1.symm.trans (Finset.mem_filter.mp htB).2.1)
  have hA₀B₀_eq : A₀ ∪ B₀ = C₁ := by
    refine Finset.Subset.antisymm (Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)) fun t htC ↦ ?_
    have hct : c t = cStar := (mem_fiveTupleFiber_iff (u := c) (y := cStar) (t := t)).mp htC
    have h3 := (hP.pairwise_tail_eq_five hinter hf hx₀ hx₁ t u₃).resolve_left (by
      dsimp [c] at hct hcu₃; rw [hct, hcu₃]; exact hne_c.symm)
    have h4 := (hP.pairwise_tail_eq_five hinter hf hx₀ hx₁ t u₄).resolve_left (by
      dsimp [c] at hct hcu₄; rw [hct, hcu₄]; exact hne_c.symm)
    rcases h3 with hd3 | he3 <;> rcases h4 with hd4 | he4
    · exact absurd (hd3.symm.trans hd4) hdu_ne
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨htC, hd3, he4⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨htC, hd4, he3⟩)
    · exact absurd (he3.symm.trans he4) heu_ne
  have hsum3 : A₀.card + B₀.card = 3 := by
    rw [← Finset.card_union_of_disjoint hdisjA₀B₀, hA₀B₀_eq, hC1_card]
  have hA₀_le2 : A₀.card ≤ 2 := by
    by_contra! hA3
    have hdisj : Disjoint ({u₃} : Finset (Fin 5)) A₀ := Finset.disjoint_left.mpr fun t ht1 htA ↦ by
      rw [Finset.mem_singleton.mp ht1] at htA; exact hu3C1 (Finset.mem_filter.mp htA).1
    have hsub : {u₃} ∪ A₀ ⊆ fiveTupleFiber d (d u₃) := fun t ht ↦ by
      rcases Finset.mem_union.mp ht with ht1 | htA
      · exact (mem_fiveTupleFiber_iff (u := d) (y := d u₃) (t := t)).mpr
          (congrArg d (Finset.mem_singleton.mp ht1))
      · exact (mem_fiveTupleFiber_iff (u := d) (y := d u₃) (t := t)).mpr
          (Finset.mem_filter.mp htA).2.1
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton] at h4
    dsimp only [d] at h4
    have hle3 := hd_le3 (d u₃)
    dsimp only [d] at hle3
    omega
  have hB₀_le2 : B₀.card ≤ 2 := by
    by_contra! hB3
    have hdisj : Disjoint ({u₄} : Finset (Fin 5)) B₀ := Finset.disjoint_left.mpr fun t ht1 htB ↦ by
      rw [Finset.mem_singleton.mp ht1] at htB; exact hu4C1 (Finset.mem_filter.mp htB).1
    have hsub : {u₄} ∪ B₀ ⊆ fiveTupleFiber d (d u₄) := fun t ht ↦ by
      rcases Finset.mem_union.mp ht with ht1 | htB
      · exact (mem_fiveTupleFiber_iff (u := d) (y := d u₄) (t := t)).mpr
          (congrArg d (Finset.mem_singleton.mp ht1))
      · exact (mem_fiveTupleFiber_iff (u := d) (y := d u₄) (t := t)).mpr
          (Finset.mem_filter.mp htB).2.1
    have h4 := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton] at h4
    dsimp only [d] at h4
    have hle3 := hd_le3 (d u₄)
    dsimp only [d] at hle3
    omega
  obtain ⟨s₃, s₄, hs_ne, hcs₃, hcs₄, hds_ne, hes_ne, A, B, hAeq, hBeq, hdisjAB, hAB_eq,
      hAd, hAe, hBd, hBe⟩ :
      ∃ s₃ s₄ : Fin 5, s₃ ≠ s₄ ∧ c s₃ = c' ∧ c s₄ = c' ∧ d s₃ ≠ d s₄ ∧ e s₃ ≠ e s₄ ∧
        ∃ A B : Finset (Fin 5), A.card = 2 ∧ B.card = 1 ∧ Disjoint A B ∧ A ∪ B = C₁ ∧
          (∀ t ∈ A, d t = d s₃) ∧ (∀ t ∈ A, e t = e s₄) ∧
          (∀ t ∈ B, d t = d s₄) ∧ (∀ t ∈ B, e t = e s₃) := by
    by_cases hA2 : A₀.card = 2
    · exact ⟨u₃, u₄, hu_ne, hcu₃, hcu₄, hdu_ne, heu_ne, A₀, B₀, hA2, by omega,
        hdisjA₀B₀, hA₀B₀_eq, fun _ ht ↦ (Finset.mem_filter.mp ht).2.1,
        fun _ ht ↦ (Finset.mem_filter.mp ht).2.2,
        fun _ ht ↦ (Finset.mem_filter.mp ht).2.1,
        fun _ ht ↦ (Finset.mem_filter.mp ht).2.2⟩
    · exact ⟨u₄, u₃, hu_ne.symm, hcu₄, hcu₃, hdu_ne.symm, heu_ne.symm, B₀, A₀, by omega, by omega,
        hdisjA₀B₀.symm, Finset.union_comm A₀ B₀ ▸ hA₀B₀_eq,
        fun _ ht ↦ (Finset.mem_filter.mp ht).2.1,
        fun _ ht ↦ (Finset.mem_filter.mp ht).2.2,
        fun _ ht ↦ (Finset.mem_filter.mp ht).2.1,
        fun _ ht ↦ (Finset.mem_filter.mp ht).2.2⟩
  obtain ⟨s₂, hs₂B⟩ := Finset.card_eq_one.mp hBeq
  have hs₂B_mem : s₂ ∈ B := hs₂B ▸ Finset.mem_singleton_self s₂
  have hs₂C₁ : s₂ ∈ C₁ := hAB_eq ▸ Finset.mem_union_right _ hs₂B_mem
  have hcs₂ : c s₂ = cStar := (mem_fiveTupleFiber_iff (u := c) (y := cStar) (t := s₂)).mp hs₂C₁
  have hs₂₃ : s₂ ≠ s₃ := fun h ↦ hne_c (hcs₃.symm.trans (h ▸ hcs₂))
  have hs₂₄ : s₂ ≠ s₄ := fun h ↦ hne_c (hcs₄.symm.trans (h ▸ hcs₂))
  have hs₃A : s₃ ∉ A := fun h ↦ by
    have hmem : s₃ ∈ C₁ := hAB_eq ▸ Finset.mem_union_left _ h
    exact hne_c (hcs₃.symm.trans ((mem_fiveTupleFiber_iff (u := c) (y := cStar) (t := s₃)).mp hmem))
  have hs₄A : s₄ ∉ A := fun h ↦ by
    have hmem : s₄ ∈ C₁ := hAB_eq ▸ Finset.mem_union_left _ h
    exact hne_c (hcs₄.symm.trans ((mem_fiveTupleFiber_iff (u := c) (y := cStar) (t := s₄)).mp hmem))
  have heqC₂ : {s₃, s₄} = C₂ :=
    Finset.eq_of_subset_of_card_le (fun u hu ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hu3 | hu4
      · rw [hu3]; exact (mem_fiveTupleFiber_iff (u := c) (y := c') (t := s₃)).mpr hcs₃
      · rw [hu4]; exact (mem_fiveTupleFiber_iff (u := c) (y := c') (t := s₄)).mpr hcs₄)
      (by rw [Finset.card_pair hs_ne, hC2_card])
  have hU : ∀ t : Fin 5, t ∈ A ∨ t = s₂ ∨ t = s₃ ∨ t = s₄ := fun t ↦ by
    rcases hc_dich t with hct | hct
    · have htC₁ : t ∈ C₁ := (mem_fiveTupleFiber_iff (u := c) (y := cStar) (t := t)).mpr hct
      rcases Finset.mem_union.mp (hAB_eq ▸ htC₁) with htA | htB
      · exact Or.inl htA
      · exact Or.inr (Or.inl (Finset.mem_singleton.mp (hs₂B ▸ htB)))
    · have htC₂' : t ∈ C₂ := (mem_fiveTupleFiber_iff (u := c) (y := c') (t := t)).mpr hct
      have htC₂ : t ∈ ({s₃, s₄} : Finset (Fin 5)) := heqC₂ ▸ htC₂'
      simp only [Finset.mem_insert, Finset.mem_singleton] at htC₂
      exact Or.inr (Or.inr htC₂)
  exact three_two_cover_of_witnesses hP hinter hf hx₀ hx₁ hs₂₃ hs₂₄
    hcs₂ hcs₃ hcs₄ hds_ne hes_ne hAeq (Finset.disjoint_right.mp hdisjAB hs₂B_mem) hs₃A hs₄A hU
    (fun a ha ↦ by
      have hmem : a ∈ C₁ := hAB_eq ▸ Finset.mem_union_left _ ha
      exact (mem_fiveTupleFiber_iff (u := c) (y := cStar) (t := a)).mp hmem)
    hAd hAe (hBd s₂ hs₂B_mem) (hBe s₂ hs₂B_mem)

/-- **Tuza's intersecting `5`-partite theorem (`τ ≤ 4`).** Every intersecting `5`-partite
`5`-uniform hypergraph with finite vertex set has vertex-cover number at most `4`. -/
theorem IsPartite.vertexCoverNum_le_four_of_intersecting {H : Hypergraph V} (hV : V(H).Finite)
    (hp : H.IsPartite 5) (hinter : E(H).Intersecting) : H.vertexCoverNum ≤ 4 := by
  classical
  obtain ⟨P, hP⟩ := isPartite_iff_exists_isPartiteWith.mp hp
  let B := H.twoPartProj P 0 1
  by_cases hB : B.matchingNum ≤ 4
  · exact (hP.vertexCoverNum_le_twoPartProj_matchingNum hV (by decide : (0 : Fin 5) ≠ 1)).trans hB
  · have hlt : (4 : ℕ∞) < B.matchingNum := lt_of_not_ge hB
    have hfin : B.matchingNum < ⊤ := matchingNum_lt_top (hP.twoPartProj_vertexSet_finite hV 0 1)
    obtain ⟨M, hM, hMcard⟩ := exists_finset_matching_encard_eq_matchingNum hfin
    have hM5 : 5 ≤ M.card := by rw [← hMcard] at hlt; exact Nat.cast_lt.mp hlt
    have hM5' : 5 ≤ Fintype.card M := by simpa using hM5
    let eM := Fintype.equivFin M
    let b : Fin 5 → Set V := fun t ↦ (eM.symm (Fin.castLE hM5' t)).val
    have hb_mem : ∀ t : Fin 5, b t ∈ E(B) := fun t ↦
      hM.1 (Finset.mem_coe.mpr (eM.symm (Fin.castLE hM5' t)).property)
    have hb_disj : ∀ {s t : Fin 5}, s ≠ t → Disjoint (b s) (b t) := fun {s t} hst ↦ by
      have hne : b s ≠ b t := fun heq ↦ hst (Fin.ext (by
        simpa [Fin.castLE] using congrArg Fin.val (eM.symm.injective (Subtype.ext heq))))
      exact hM.2 (eM.symm (Fin.castLE hM5' s)).property (eM.symm (Fin.castLE hM5' t)).property hne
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
    let u2 : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 2
    let u3 : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 3
    let u4 : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 4
    have hconst : ∀ (k : Fin 5), (hk : k = 2 ∨ k = 3 ∨ k = 4) →
        (∃ z : V, ∀ t : Fin 5, hP.partVertex (hf t) k = z) → H.vertexCoverNum ≤ 4 := by
      rintro k hk ⟨z, hz⟩
      have hk0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl <;> decide
      have hk1 : k ≠ 1 := by rcases hk with rfl | rfl | rfl <;> decide
      have hx₀' :
          Function.Injective (fun t ↦ (hP.perm (Equiv.swap 2 k)).partVertex (hf t) 0) :=
        fun s t h ↦ hx₀ (by
          dsimp only at h
          rw [hP.partVertex_perm_swap_of_ne (a := 2) (b := k) (by decide) hk0.symm (hf s),
            hP.partVertex_perm_swap_of_ne (a := 2) (b := k) (by decide) hk0.symm (hf t)] at h
          exact h)
      have hx₁' :
          Function.Injective (fun t ↦ (hP.perm (Equiv.swap 2 k)).partVertex (hf t) 1) :=
        fun s t h ↦ hx₁ (by
          dsimp only at h
          rw [hP.partVertex_perm_swap_of_ne (a := 2) (b := k) (by decide) hk1.symm (hf s),
            hP.partVertex_perm_swap_of_ne (a := 2) (b := k) (by decide) hk1.symm (hf t)] at h
          exact h)
      have hc' : ∀ t : Fin 5, (hP.perm (Equiv.swap 2 k)).partVertex (hf t) 2 = z := fun t ↦ by
        rw [hP.partVertex_perm, Equiv.swap_apply_left]; exact hz t
      exact (hP.perm (Equiv.swap 2 k)).vertexCoverNum_le_four_of_const_coord
        hinter hf hx₀' hx₁' hc'
    by_cases hconst2 : ∃ z : V, ∀ t : Fin 5, u2 t = z
    · exact hconst 2 (Or.inl rfl) hconst2
    by_cases hconst3 : ∃ z : V, ∀ t : Fin 5, u3 t = z
    · exact hconst 3 (Or.inr (Or.inl rfl)) hconst3
    by_cases hconst4 : ∃ z : V, ∀ t : Fin 5, u4 t = z
    · exact hconst 4 (Or.inr (Or.inr rfl)) hconst4
    have hfour : ∀ (k : Fin 5), (hk : k = 2 ∨ k = 3 ∨ k = 4) →
        (∃ z : V, 4 ≤ (fiveTupleFiber (fun t ↦ hP.partVertex (hf t) k) z).card) →
        H.vertexCoverNum ≤ 4 := by
      rintro k hk ⟨z, hz4⟩
      have hk0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl <;> decide
      have hk1 : k ≠ 1 := by rcases hk with rfl | rfl | rfl <;> decide
      have hnotc : ¬ ∀ t : Fin 5, hP.partVertex (hf t) k = z := fun h ↦ by
        rcases hk with rfl | rfl | rfl
        · exact hconst2 ⟨z, h⟩
        · exact hconst3 ⟨z, h⟩
        · exact hconst4 ⟨z, h⟩
      let fk := fiveTupleFiber (fun t ↦ hP.partVertex (hf t) k) z
      have hz4' : 4 ≤ fk.card := hz4
      have hcomp := card_univ_sdiff_fin5 fk
      obtain ⟨s₄, hs₄⟩ : ∃ s₄ : Fin 5, hP.partVertex (hf s₄) k ≠ z := by
        push Not at hnotc
        exact hnotc
      have hs₄_mem : s₄ ∈ Finset.univ \ fk := Finset.mem_sdiff.mpr ⟨Finset.mem_univ s₄, by
        intro hmem
        exact hs₄ ((mem_fiveTupleFiber_iff (u := fun t ↦ hP.partVertex (hf t) k) (y := z)
          (t := s₄)).mp hmem)⟩
      have hs₄_eq : Finset.univ \ fk = {s₄} := by
        have hpos := Finset.card_pos.mpr ⟨s₄, hs₄_mem⟩
        obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (by omega : (Finset.univ \ fk).card = 1)
        exact (Finset.mem_singleton.mp (hu ▸ hs₄_mem)) ▸ hu
      have hother : ∀ t : Fin 5, t ≠ s₄ → hP.partVertex (hf t) k = z := fun t hts ↦ by
        by_contra hne
        have htmem : t ∈ Finset.univ \ fk := Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, by
          intro hmem
          exact hne ((mem_fiveTupleFiber_iff (u := fun t ↦ hP.partVertex (hf t) k) (y := z)
            (t := t)).mp hmem)⟩
        rw [hs₄_eq, Finset.mem_singleton] at htmem
        exact hts htmem
      have hx₀' :
          Function.Injective (fun t ↦ (hP.perm (Equiv.swap 2 k)).partVertex (hf t) 0) :=
        fun s t h ↦ hx₀ (by
          dsimp only at h
          rw [hP.partVertex_perm_swap_of_ne (a := 2) (b := k) (by decide) hk0.symm (hf s),
            hP.partVertex_perm_swap_of_ne (a := 2) (b := k) (by decide) hk0.symm (hf t)] at h
          exact h)
      have hx₁' :
          Function.Injective (fun t ↦ (hP.perm (Equiv.swap 2 k)).partVertex (hf t) 1) :=
        fun s t h ↦ hx₁ (by
          dsimp only at h
          rw [hP.partVertex_perm_swap_of_ne (a := 2) (b := k) (by decide) hk1.symm (hf s),
            hP.partVertex_perm_swap_of_ne (a := 2) (b := k) (by decide) hk1.symm (hf t)] at h
          exact h)
      have hc_s4' :
          (hP.perm (Equiv.swap 2 k)).partVertex (hf s₄) 2 = hP.partVertex (hf s₄) k := by
        rw [hP.partVertex_perm, Equiv.swap_apply_left]
      have hc_oth' : ∀ t : Fin 5, t ≠ s₄ →
          (hP.perm (Equiv.swap 2 k)).partVertex (hf t) 2 = z := fun t hts ↦ by
        rw [hP.partVertex_perm, Equiv.swap_apply_left]; exact hother t hts
      exact (hP.perm (Equiv.swap 2 k)).vertexCoverNum_le_four_of_four_one_split
        hinter hf hx₀' hx₁' hs₄ hc_s4' hc_oth'
    by_cases hfib2 : ∃ z : V, 4 ≤ (fiveTupleFiber u2 z).card
    · exact hfour 2 (Or.inl rfl) hfib2
    by_cases hfib3 : ∃ z : V, 4 ≤ (fiveTupleFiber u3 z).card
    · exact hfour 3 (Or.inr (Or.inl rfl)) hfib3
    by_cases hfib4 : ∃ z : V, 4 ≤ (fiveTupleFiber u4 z).card
    · exact hfour 4 (Or.inr (Or.inr rfl)) hfib4
    push Not at hfib2 hfib3 hfib4
    have h32 : ∀ (k : Fin 5), (hk : k = 2 ∨ k = 3 ∨ k = 4) →
        (Finset.univ.image (fun t ↦ hP.partVertex (hf t) k)).card ≤ 2 →
        (∀ y : V, (fiveTupleFiber (fun t ↦ hP.partVertex (hf t) k) y).card ≤ 3) →
        H.vertexCoverNum ≤ 4 := by
      intro k hk him_le2 hfib_le3
      have hk0 : k ≠ 0 := by rcases hk with rfl | rfl | rfl <;> decide
      have hk1 : k ≠ 1 := by rcases hk with rfl | rfl | rfl <;> decide
      let u : Fin 5 → V := fun t ↦ hP.partVertex (hf t) k
      have hpos : 0 < (Finset.univ.image u).card :=
        Finset.card_pos.mpr ⟨u 0, Finset.mem_image_of_mem u (Finset.mem_univ 0)⟩
      have hne1 : (Finset.univ.image u).card ≠ 1 := fun h1 ↦ by
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1
        have huniv : ∀ t : Fin 5, u t = z := fun t ↦
          Finset.mem_singleton.mp (hz ▸ Finset.mem_image_of_mem u (Finset.mem_univ t))
        rcases hk with rfl | rfl | rfl
        · exact hconst2 ⟨z, huniv⟩
        · exact hconst3 ⟨z, huniv⟩
        · exact hconst4 ⟨z, huniv⟩
      have him_u : (Finset.univ.image u).card ≤ 2 := him_le2
      obtain ⟨z₁, z₂, hne_z, him_eq⟩ :=
        Finset.card_eq_two.mp (by omega : (Finset.univ.image u).card = 2)
      have hu_dich : ∀ t : Fin 5, u t = z₁ ∨ u t = z₂ := fun t ↦ by
        simpa using (him_eq ▸ Finset.mem_image_of_mem u (Finset.mem_univ t) :
          u t ∈ ({z₁, z₂} : Finset V))
      have hdisj : Disjoint (fiveTupleFiber u z₁) (fiveTupleFiber u z₂) :=
        pairwiseDisjoint_fiveTupleFiber u {z₁, z₂} (by simp) (by simp) hne_z
      have huniv : fiveTupleFiber u z₁ ∪ fiveTupleFiber u z₂ = Finset.univ := by
        ext t
        simp only [Finset.mem_union, mem_fiveTupleFiber_iff, Finset.mem_univ, iff_true]
        exact hu_dich t
      have hsum5 : (fiveTupleFiber u z₁).card + (fiveTupleFiber u z₂).card = 5 := by
        rw [← Finset.card_union_of_disjoint hdisj, huniv, Finset.card_univ, Fintype.card_fin]
      have hz1_le3 : (fiveTupleFiber u z₁).card ≤ 3 := hfib_le3 z₁
      have hz2_le3 : (fiveTupleFiber u z₂).card ≤ 3 := hfib_le3 z₂
      have hx₀' :
          Function.Injective (fun t ↦ (hP.perm (Equiv.swap 2 k)).partVertex (hf t) 0) :=
        fun s t h ↦ hx₀ (by
          dsimp only at h
          rw [hP.partVertex_perm_swap_of_ne (a := 2) (b := k) (by decide) hk0.symm (hf s),
            hP.partVertex_perm_swap_of_ne (a := 2) (b := k) (by decide) hk0.symm (hf t)] at h
          exact h)
      have hx₁' :
          Function.Injective (fun t ↦ (hP.perm (Equiv.swap 2 k)).partVertex (hf t) 1) :=
        fun s t h ↦ hx₁ (by
          dsimp only at h
          rw [hP.partVertex_perm_swap_of_ne (a := 2) (b := k) (by decide) hk1.symm (hf s),
            hP.partVertex_perm_swap_of_ne (a := 2) (b := k) (by decide) hk1.symm (hf t)] at h
          exact h)
      have hperm_2 : ∀ t : Fin 5, (hP.perm (Equiv.swap 2 k)).partVertex (hf t) 2 = u t := fun t ↦ by
        rw [hP.partVertex_perm, Equiv.swap_apply_left]
      have hperm_le3 : ∀ i : Fin 5, i = 3 ∨ i = 4 → ∀ y : V,
          (fiveTupleFiber (fun t ↦ (hP.perm (Equiv.swap 2 k)).partVertex (hf t) i) y).card ≤ 3 := by
        intro i hi y
        rcases hk with rfl | rfl | rfl <;> rcases hi with rfl | rfl <;>
          simp only [hP.partVertex_perm]
        · exact Nat.le_of_lt_succ (hfib3 y)
        · exact Nat.le_of_lt_succ (hfib4 y)
        · exact Nat.le_of_lt_succ (hfib2 y)
        · exact Nat.le_of_lt_succ (hfib4 y)
        · exact Nat.le_of_lt_succ (hfib3 y)
        · exact Nat.le_of_lt_succ (hfib2 y)
      have hfib_eq : ∀ z : V,
          fiveTupleFiber (fun t ↦ (hP.perm (Equiv.swap 2 k)).partVertex (hf t) 2) z =
            fiveTupleFiber u z := fun z ↦ by
        ext t
        simp [mem_fiveTupleFiber_iff, hperm_2 t]
      by_cases h13 : (fiveTupleFiber u z₁).card = 3
      · exact vertexCoverNum_le_four_of_three_two_split (hP.perm (Equiv.swap 2 k)) hinter hf hx₀'
          hx₁' hne_z.symm (fun t ↦ by simp only [hperm_2]; exact hu_dich t)
          (by rw [hfib_eq]; exact h13) (by rw [hfib_eq]; omega)
          (hperm_le3 3 (Or.inl rfl)) (hperm_le3 4 (Or.inr rfl))
      · have h23 : (fiveTupleFiber u z₂).card = 3 := by omega
        exact vertexCoverNum_le_four_of_three_two_split (hP.perm (Equiv.swap 2 k)) hinter hf hx₀'
          hx₁' hne_z (fun t ↦ by simp only [hperm_2]; exact (hu_dich t).symm)
          (by rw [hfib_eq]; exact h23) (by rw [hfib_eq]; omega)
          (hperm_le3 3 (Or.inl rfl)) (hperm_le3 4 (Or.inr rfl))
    rcases exists_image_card_le_two_of_pairwise u2 u3 u4
        (hP.pairwise_tail_eq_five hinter hf hx₀ hx₁) with h2 | h3 | h4
    · exact h32 2 (Or.inl rfl) h2 fun y ↦ Nat.le_of_lt_succ (hfib2 y)
    · exact h32 3 (Or.inr (Or.inl rfl)) h3 fun y ↦ Nat.le_of_lt_succ (hfib3 y)
    · exact h32 4 (Or.inr (Or.inr rfl)) h4 fun y ↦ Nat.le_of_lt_succ (hfib4 y)

/-- Every `5`-partite `5`-uniform hypergraph with finite vertex set and `ν(H) ≤ 1` satisfies
`τ(H) ≤ 4`. -/
theorem IsPartite.vertexCoverNum_le_four_of_matchingNum_le_one {H : Hypergraph V}
    (hV : V(H).Finite) (hp : H.IsPartite 5) (hν : H.matchingNum ≤ 1) :
    H.vertexCoverNum ≤ 4 :=
  hp.vertexCoverNum_le_four_of_intersecting hV
    ((hp.hasNonemptyEdges (by omega)).intersecting_iff_matchingNum_le_one.mpr hν)

/-- Ryser's bound `τ(H) ≤ 4 * ν(H)` holds for every finite `5`-partite `5`-uniform hypergraph
with `ν(H) ≤ 1`. -/
theorem ryserConjectureFor_five_of_matchingNum_le_one (n : ℕ) (H : Hypergraph (Fin n))
    (hp : H.IsPartite 5) (hν : H.matchingNum ≤ 1) :
    H.vertexCoverNum ≤ 4 * H.matchingNum := by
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
    exact hp.vertexCoverNum_le_four_of_matchingNum_le_one (Set.toFinite _) hν

/-- **Tuza's `r = 5` intersecting Ryser bound**: `IntersectingRyserConjectureFor 5` holds
unconditionally under standard Lean axioms. -/
theorem intersectingRyserConjectureFor_five : IntersectingRyserConjectureFor 5 :=
  fun _ _ hp hinter ↦ hp.vertexCoverNum_le_four_of_intersecting (Set.toFinite _) hinter

end TuzaFivePartite

end Hypergraph
