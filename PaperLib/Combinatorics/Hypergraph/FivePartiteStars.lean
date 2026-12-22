module

public import PaperLib.Combinatorics.Hypergraph.FivePartiteProjection

/-!
# Star and Almost-Star Cover Bounds for Intersecting `5`-Partite Hypergraphs

This module proves the monochromatic (`5-0` star) and almost-monochromatic (`4-1` split) cover
cases for intersecting `5`-partite `5`-uniform hypergraphs in which `5` hyperedges have pairwise
disjoint projections onto parts `0` and `1`:
- `Hypergraph.IsPartiteWith.vertexCoverNum_le_four_of_const_coord` handles the case where all `5`
  hyperedges agree on part `2` (`τ(H) ≤ 4`);
- `Hypergraph.IsPartiteWith.vertexCoverNum_le_four_of_four_one_split` handles the `4-1` split where
  `4` hyperedges share a vertex in part `2` and the remaining hyperedge takes a distinct vertex in
  part `2` (`τ(H) ≤ 4`).

All results are proved under standard Lean axioms.

## Main declarations

- `Hypergraph.IsPartiteWith.vertexCoverNum_le_four_of_const_coord`: `τ(H) ≤ 4` when `5`
  base-disjoint hyperedges of an intersecting `5`-partite hypergraph agree on part `2`.
- `Hypergraph.IsPartiteWith.vertexCoverNum_le_four_of_four_one_split`: `τ(H) ≤ 4` when `5`
  base-disjoint hyperedges of an intersecting `5`-partite hypergraph split `4` vs `1` on part `2`.

## References

* Patrick White, *Tuza's Ryser-conjecture claim for four-partite hypergraphs with matching
  number two*, arXiv:2609.14281 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace Hypergraph

section StarAndAlmostStar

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

/-- If `H` is intersecting `5`-partite and `5` base-disjoint hyperedges `f t` share a common
vertex `cStar` in part `2`, then `τ(H) ≤ 4`. -/
theorem IsPartiteWith.vertexCoverNum_le_four_of_const_coord {H : Hypergraph V} {P : Fin 5 → Set V}
    (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {f : Fin 5 → Set V} (hf : ∀ t : Fin 5, f t ∈ E(H))
    (hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0))
    (hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1))
    {cStar : V} (hc : ∀ t : Fin 5, hP.partVertex (hf t) 2 = cStar) :
    H.vertexCoverNum ≤ 4 := by
  classical
  let d : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 3
  let e : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 4
  let D₂ := fiveTupleMulti d 2
  let E₂ := fiveTupleMulti e 2
  let D₃ := fiveTupleMulti d 3
  let E₃ := fiveTupleMulti e 3
  by_cases hsmall : D₂.card ≤ 1 ∨ E₂.card ≤ 1
  · refine vertexCoverNum_le_four_of_finset (T := insert cStar (D₂ ∪ E₂)) (fun g hg ↦ ?_) ?_
    · by_cases hcg : cStar ∈ g
      · exact ⟨cStar, hcg, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
      · have hsum : 3 ≤ (fiveTupleFiber d (hP.partVertex hg 3)).card +
            (fiveTupleFiber e (hP.partVertex hg 4)).card :=
          hP.three_le_add_fiveTupleFiber_card_five hinter hf hx₀ hx₁ hg fun t heq ↦
            hcg ((hc t).symm.trans heq ▸ hP.partVertex_mem_edge hg 2)
        by_cases hd2 : 2 ≤ (fiveTupleFiber d (hP.partVertex hg 3)).card
        · obtain ⟨t, ht⟩ :=
            Finset.card_pos.mp (by omega : 0 < (fiveTupleFiber d (hP.partVertex hg 3)).card)
          have hmem : hP.partVertex hg 3 ∈ D₂ := mem_fiveTupleMulti_iff.mpr
            ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ t, mem_fiveTupleFiber_iff.mp ht⟩, hd2⟩
          exact ⟨hP.partVertex hg 3, hP.partVertex_mem_edge hg 3,
            Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _ hmem))⟩
        · have he2 : 2 ≤ (fiveTupleFiber e (hP.partVertex hg 4)).card := by omega
          obtain ⟨t, ht⟩ :=
            Finset.card_pos.mp (by omega : 0 < (fiveTupleFiber e (hP.partVertex hg 4)).card)
          have hmem : hP.partVertex hg 4 ∈ E₂ := mem_fiveTupleMulti_iff.mpr
            ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ t, mem_fiveTupleFiber_iff.mp ht⟩, he2⟩
          exact ⟨hP.partVertex hg 4, hP.partVertex_mem_edge hg 4,
            Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem))⟩
    · have hD₂ : D₂.card * 2 ≤ 5 := card_fiveTupleMulti_mul_le_five d 2
      have hE₂ : E₂.card * 2 ≤ 5 := card_fiveTupleMulti_mul_le_five e 2
      exact (Finset.card_insert_le _ _).trans
        ((Nat.add_le_add_right (Finset.card_union_le D₂ E₂) 1).trans (by omega))
  · push Not at hsmall
    by_cases hE₃ : E₃ = ∅
    · have him_d : (Finset.univ.image d).card ≤ 3 :=
        card_image_le_three_of_two_le_fiveTupleMulti_two d hsmall.1
      refine vertexCoverNum_le_four_of_finset (T := insert cStar (Finset.univ.image d))
        (fun g hg ↦ ?_) ((Finset.card_insert_le _ _).trans (by omega))
      by_cases hcg : cStar ∈ g
      · exact ⟨cStar, hcg, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
      · have hsum : 3 ≤ (fiveTupleFiber d (hP.partVertex hg 3)).card +
            (fiveTupleFiber e (hP.partVertex hg 4)).card :=
          hP.three_le_add_fiveTupleFiber_card_five hinter hf hx₀ hx₁ hg fun t heq ↦
            hcg ((hc t).symm.trans heq ▸ hP.partVertex_mem_edge hg 2)
        have he_le2 : (fiveTupleFiber e (hP.partVertex hg 4)).card ≤ 2 := by
          by_contra! he3
          obtain ⟨t, ht⟩ :=
            Finset.card_pos.mp (by omega : 0 < (fiveTupleFiber e (hP.partVertex hg 4)).card)
          have hmem : hP.partVertex hg 4 ∈ E₃ := mem_fiveTupleMulti_iff.mpr
            ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ t, mem_fiveTupleFiber_iff.mp ht⟩, he3⟩
          rw [hE₃] at hmem
          exact Finset.notMem_empty _ hmem
        obtain ⟨t, ht⟩ :=
          Finset.card_pos.mp (by omega : 0 < (fiveTupleFiber d (hP.partVertex hg 3)).card)
        exact ⟨hP.partVertex hg 3, hP.partVertex_mem_edge hg 3, Finset.mem_coe.mpr
          (Finset.mem_insert_of_mem
            (Finset.mem_image.mpr ⟨t, Finset.mem_univ t, mem_fiveTupleFiber_iff.mp ht⟩))⟩
    · obtain ⟨z₀, hz₀⟩ := Finset.ne_empty_iff_nonempty.mp hE₃
      have him_e : (Finset.univ.image e).card ≤ 2 :=
        image_card_le_two_of_fiveTupleMulti_two_three e hsmall.2 hz₀
      have hD₃ : D₃.card * 3 ≤ 5 := card_fiveTupleMulti_mul_le_five d 3
      refine vertexCoverNum_le_four_of_finset
        (T := insert cStar (Finset.univ.image e ∪ D₃)) (fun g hg ↦ ?_) ?_
      · by_cases hcg : cStar ∈ g
        · exact ⟨cStar, hcg, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩
        · by_cases heg : hP.partVertex hg 4 ∈ Finset.univ.image e
          · exact ⟨hP.partVertex hg 4, hP.partVertex_mem_edge hg 4,
              Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_left _ heg))⟩
          · have h3 := hP.three_le_card_tail_hits_five hinter hf hx₀ hx₁ hg
            have hsub : (Finset.univ.filter fun t : Fin 5 ↦
                hP.partVertex (hf t) 2 = hP.partVertex hg 2 ∨
                d t = hP.partVertex hg 3 ∨ e t = hP.partVertex hg 4) ⊆
                fiveTupleFiber d (hP.partVertex hg 3) := fun t ht ↦ by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
              rcases ht with hc' | hd' | he'
              · exact absurd ((hc t).symm.trans hc' ▸ hP.partVertex_mem_edge hg 2) hcg
              · exact mem_fiveTupleFiber_iff.mpr hd'
              · exact absurd (he' ▸ Finset.mem_image_of_mem e (Finset.mem_univ t)) heg
            have hd3 : 3 ≤ (fiveTupleFiber d (hP.partVertex hg 3)).card :=
              h3.trans (Finset.card_le_card hsub)
            obtain ⟨t, ht⟩ :=
              Finset.card_pos.mp (by omega : 0 < (fiveTupleFiber d (hP.partVertex hg 3)).card)
            have hmem : hP.partVertex hg 3 ∈ D₃ := mem_fiveTupleMulti_iff.mpr
              ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ t, mem_fiveTupleFiber_iff.mp ht⟩, hd3⟩
            exact ⟨hP.partVertex hg 3, hP.partVertex_mem_edge hg 3,
              Finset.mem_coe.mpr (Finset.mem_insert_of_mem (Finset.mem_union_right _ hmem))⟩
      · exact (Finset.card_insert_le _ _).trans
          ((Nat.add_le_add_right (Finset.card_union_le _ _) 1).trans (by omega))

private lemma four_one_cover_of_witnesses [DecidableEq V]
    {H : Hypergraph V} {P : Fin 5 → Set V}
    (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {f : Fin 5 → Set V} (hf : ∀ t : Fin 5, f t ∈ E(H))
    (hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0))
    (hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1))
    {s₄ : Fin 5} {cStar c' z zStar : V} (hzne : z ≠ zStar)
    (hc_s₄ : hP.partVertex (hf s₄) 2 = c')
    (hc_other : ∀ t : Fin 5, t ≠ s₄ → hP.partVertex (hf t) 2 = cStar)
    (hes₄ : hP.partVertex (hf s₄) 4 = zStar)
    {A B : Finset (Fin 5)} (hAeq : A.card = 2) (hBeq : B.card = 2)
    (hdisjAB : Disjoint A B) (hs₄A : s₄ ∉ A) (hs₄B : s₄ ∉ B)
    (hU : ∀ t : Fin 5, t = s₄ ∨ t ∈ A ∨ t ∈ B)
    (heA : ∀ a ∈ A, hP.partVertex (hf a) 4 = z)
    (heB : ∀ b ∈ B, hP.partVertex (hf b) 4 = zStar)
    (hdA : ∀ a ∈ A, hP.partVertex (hf a) 3 = hP.partVertex (hf s₄) 3)
    (hdB : ∀ b ∈ B, hP.partVertex (hf b) 3 ≠ hP.partVertex (hf s₄) 3)
    (hd_le2 : (Finset.univ.image (fun t ↦ hP.partVertex (hf t) 3)).card ≤ 2) :
    H.vertexCoverNum ≤ 4 := by
  let c : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 2
  let d : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 3
  let e : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 4
  let T₁ : Finset V := {cStar, c', z, zStar}
  by_cases hT₁ : H.IsVertexCover (T₁ : Set V)
  · exact vertexCoverNum_le_four_of_finset hT₁ (card_insert4_le _ _ _ _)
  let T₂ : Finset V := {cStar, c'} ∪ Finset.univ.image d
  by_cases hT₂ : H.IsVertexCover (T₂ : Set V)
  · exact vertexCoverNum_le_four_of_finset hT₂ ((Finset.card_union_le _ _).trans
      (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp)) hd_le2))
  obtain ⟨gB, hgB, hgB_miss⟩ := not_isVertexCover_witness hT₁
  obtain ⟨gC, hgC, hgC_miss⟩ := not_isVertexCover_witness hT₂
  have hc_mem : ∀ t : Fin 5, c t = cStar ∨ c t = c' := fun t ↦
    if ht : t = s₄ then Or.inr (ht ▸ hc_s₄) else Or.inl (hc_other t ht)
  have he_dich : ∀ t : Fin 5, e t = z ∨ e t = zStar := fun t ↦ by
    rcases hU t with rfl | htA | htB
    · exact Or.inr hes₄
    · exact Or.inl (heA t htA)
    · exact Or.inr (heB t htB)
  have hgB_3 : hP.partVertex hgB 3 = d s₄ := by
    have h3 := hP.three_le_card_tail_hits_five hinter hf hx₀ hx₁ hgB
    have hsub : (Finset.univ.filter fun t : Fin 5 ↦
        c t = hP.partVertex hgB 2 ∨ d t = hP.partVertex hgB 3 ∨
        e t = hP.partVertex hgB 4) ⊆ fiveTupleFiber d (hP.partVertex hgB 3) := fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with hc' | hd' | he'
      · rcases hc_mem t with h | h
        · exact absurd (h ▸ hc'.symm ▸ hP.partVertex_mem_edge hgB 2)
            (hgB_miss cStar (by simp [T₁]))
        · exact absurd (h ▸ hc'.symm ▸ hP.partVertex_mem_edge hgB 2) (hgB_miss c' (by simp [T₁]))
      · exact mem_fiveTupleFiber_iff.mpr hd'
      · rcases he_dich t with h | h
        · exact absurd (h ▸ he'.symm ▸ hP.partVertex_mem_edge hgB 4) (hgB_miss z (by simp [T₁]))
        · exact absurd (h ▸ he'.symm ▸ hP.partVertex_mem_edge hgB 4)
            (hgB_miss zStar (by simp [T₁]))
    by_contra hne
    have hsubB : fiveTupleFiber d (hP.partVertex hgB 3) ⊆ B := fun t ht ↦ by
      have hdt : d t = hP.partVertex hgB 3 := mem_fiveTupleFiber_iff.mp ht
      rcases hU t with rfl | htA | htB
      · exact absurd hdt.symm hne
      · exact absurd ((hdA t htA).symm.trans hdt) (Ne.symm hne)
      · exact htB
    have hcard := (h3.trans (Finset.card_le_card hsub)).trans (Finset.card_le_card hsubB)
    omega
  obtain ⟨⟨b₀, hb₀B, hb₀⟩, ⟨b₁, hb₁B, hb₁⟩⟩ :=
    (hP.card_le_two_of_miss_tail_five hinter hf hx₀ hx₁ hgB (S := B) fun b hb ↦ by
      have hbs : b ≠ s₄ := fun h ↦ hs₄B (h ▸ hb)
      refine ⟨?_, ?_, ?_⟩
      · exact fun heq ↦ hgB_miss cStar (by simp [T₁])
          ((hc_other b hbs).symm.trans heq ▸ hP.partVertex_mem_edge hgB 2)
      · rw [hgB_3]; exact hdB b hb
      · exact fun heq ↦ hgB_miss zStar (by simp [T₁])
          ((heB b hb).symm.trans heq ▸ hP.partVertex_mem_edge hgB 4)).2 (by omega)
  have hgC_4 : hP.partVertex hgC 4 = zStar := by
    have h3 := hP.three_le_card_tail_hits_five hinter hf hx₀ hx₁ hgC
    have hsub : (Finset.univ.filter fun t : Fin 5 ↦
        c t = hP.partVertex hgC 2 ∨ d t = hP.partVertex hgC 3 ∨
        e t = hP.partVertex hgC 4) ⊆ fiveTupleFiber e (hP.partVertex hgC 4) := fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with hc' | hd' | he'
      · rcases hc_mem t with h | h
        · exact absurd (h ▸ hc'.symm ▸ hP.partVertex_mem_edge hgC 2)
            (hgC_miss cStar (by simp [T₂]))
        · exact absurd (h ▸ hc'.symm ▸ hP.partVertex_mem_edge hgC 2) (hgC_miss c' (by simp [T₂]))
      · exact absurd (hd' ▸ hP.partVertex_mem_edge hgC 3) (hgC_miss (d t) (by simp [T₂]))
      · exact mem_fiveTupleFiber_iff.mpr he'
    by_contra hne
    have hsubA : fiveTupleFiber e (hP.partVertex hgC 4) ⊆ A := fun t ht ↦ by
      have het : e t = hP.partVertex hgC 4 := mem_fiveTupleFiber_iff.mp ht
      rcases hU t with rfl | htA | htB
      · exact absurd (het.symm.trans hes₄) hne
      · exact htA
      · exact absurd (het.symm.trans (heB t htB)) hne
    have hcard := (h3.trans (Finset.card_le_card hsub)).trans (Finset.card_le_card hsubA)
    omega
  obtain ⟨⟨a₀, ha₀A, ha₀⟩, ⟨a₁, ha₁A, ha₁⟩⟩ :=
    (hP.card_le_two_of_miss_tail_five hinter hf hx₀ hx₁ hgC (S := A) fun a ha ↦ by
      have has : a ≠ s₄ := fun h ↦ hs₄A (h ▸ ha)
      refine ⟨?_, ?_, ?_⟩
      · exact fun heq ↦ hgC_miss cStar (by simp [T₂])
          ((hc_other a has).symm.trans heq ▸ hP.partVertex_mem_edge hgC 2)
      · exact fun heq ↦ hgC_miss (d a) (by simp [T₂])
          (by dsimp [d]; rw [heq]; exact hP.partVertex_mem_edge hgC 3)
      · rw [hgC_4, show hP.partVertex (hf a) 4 = z from heA a ha]; exact hzne).2 (by omega)
  have hcTwo : hP.partVertex hgB 2 = hP.partVertex hgC 2 := by
    obtain ⟨i, hi⟩ := hP.exists_partVertex_eq_of_inter hinter hgB hgC
    fin_cases i
    · have h0 := hx₀ (hb₀.symm.trans (hi.trans ha₀))
      rw [h0] at hb₀B
      exact absurd hb₀B (Finset.disjoint_left.mp hdisjAB ha₀A)
    · have h1 := hx₁ (hb₁.symm.trans (hi.trans ha₁))
      rw [h1] at hb₁B
      exact absurd hb₁B (Finset.disjoint_left.mp hdisjAB ha₁A)
    · exact hi
    · exact absurd ((hgB_3.symm.trans hi) ▸ hP.partVertex_mem_edge hgC 3)
        (hgC_miss (d s₄) (by simp [T₂]))
    · exact absurd ((hi.trans hgC_4) ▸ hP.partVertex_mem_edge hgB 4)
        (hgB_miss zStar (by simp [T₁]))
  let cTwo : V := hP.partVertex hgB 2
  refine vertexCoverNum_le_four_of_finset (T := {cStar, c', cTwo, d s₄}) ?_
    (card_insert4_le _ _ _ _)
  by_contra hcov
  obtain ⟨g, hg, hg_miss⟩ := not_isVertexCover_witness hcov
  by_cases hg4z : hP.partVertex hg 4 = z
  · have hfs4 : hP.partVertex hg 0 = hP.partVertex (hf s₄) 0 ∨
        hP.partVertex hg 1 = hP.partVertex (hf s₄) 1 :=
      hP.hit_base_of_inter_five hinter hg (hf s₄)
        (fun h ↦ hg_miss c' (by simp) (hc_s₄ ▸ h ▸ hP.partVertex_mem_edge hg 2))
        (fun h ↦ hg_miss (d s₄) (by simp)
          (by dsimp [d]; rw [← h]; exact hP.partVertex_mem_edge hg 3))
        (fun h ↦ hzne (hg4z.symm.trans (h.trans hes₄)))
    have hgB_hit : hP.partVertex hg 0 = hP.partVertex (hf b₀) 0 ∨
        hP.partVertex hg 1 = hP.partVertex (hf b₁) 1 := by
      have hb := hP.hit_base_of_inter_five hinter hg hgB
        (fun h ↦ hg_miss cTwo (by simp)
          (by dsimp [cTwo]; rw [← h]; exact hP.partVertex_mem_edge hg 2))
        (fun h ↦ hg_miss (d s₄) (by simp) (hgB_3 ▸ h ▸ hP.partVertex_mem_edge hg 3))
        (fun h ↦ hgB_miss z (by simp [T₁]) (hg4z ▸ h ▸ hP.partVertex_mem_edge hgB 4))
      rwa [hb₀, hb₁] at hb
    have hsplit : (hP.partVertex hg 0 = hP.partVertex (hf s₄) 0 ∧
          hP.partVertex hg 1 = hP.partVertex (hf b₁) 1) ∨
        (hP.partVertex hg 1 = hP.partVertex (hf s₄) 1 ∧
          hP.partVertex hg 0 = hP.partVertex (hf b₀) 0) := by
      rcases hfs4 with h0 | h1 <;> rcases hgB_hit with h0' | h1'
      · exact absurd (hx₀ (h0.symm.trans h0')) (fun h ↦ hs₄B (h ▸ hb₀B))
      · exact Or.inl ⟨h0, h1'⟩
      · exact Or.inr ⟨h1, h0'⟩
      · exact absurd (hx₁ (h1.symm.trans h1')) (fun h ↦ hs₄B (h ▸ hb₁B))
    have hmissC01 : hP.partVertex hg 0 ≠ hP.partVertex hgC 0 ∧
        hP.partVertex hg 1 ≠ hP.partVertex hgC 1 := by
      rw [ha₀, ha₁]
      rcases hsplit with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · exact ⟨fun h ↦ hs₄A (hx₀ (h0.symm.trans h) ▸ ha₀A),
          fun h ↦ Finset.disjoint_left.mp hdisjAB ha₁A (hx₁ (h1.symm.trans h) ▸ hb₁B)⟩
      · exact ⟨fun h ↦ Finset.disjoint_left.mp hdisjAB ha₀A (hx₀ (h0.symm.trans h) ▸ hb₀B),
          fun h ↦ hs₄A (hx₁ (h1.symm.trans h) ▸ ha₁A)⟩
    have hb'ex : ∃ b' ∈ B, hP.partVertex hg 0 ≠ hP.partVertex (hf b') 0 ∧
        hP.partVertex hg 1 ≠ hP.partVertex (hf b') 1 := by
      rcases hsplit with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · obtain ⟨b', hb'⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hb₁B, hBeq]; omega : 0 < (B.erase b₁).card)
        have hb'B : b' ∈ B := Finset.mem_of_mem_erase hb'
        have hb's : b' ≠ s₄ := fun h ↦ hs₄B (h ▸ hb'B)
        exact ⟨b', hb'B, fun h ↦ hb's (hx₀ (h0.symm.trans h)).symm,
          fun h ↦ (Finset.mem_erase.mp hb').1 (hx₁ (h1.symm.trans h)).symm⟩
      · obtain ⟨b', hb'⟩ := Finset.card_pos.mp
          (by rw [Finset.card_erase_of_mem hb₀B, hBeq]; omega : 0 < (B.erase b₀).card)
        have hb'B : b' ∈ B := Finset.mem_of_mem_erase hb'
        have hb's : b' ≠ s₄ := fun h ↦ hs₄B (h ▸ hb'B)
        exact ⟨b', hb'B, fun h ↦ (Finset.mem_erase.mp hb').1 (hx₀ (h0.symm.trans h)).symm,
          fun h ↦ hb's (hx₁ (h1.symm.trans h)).symm⟩
    obtain ⟨b', hb'B, hb'0, hb'1⟩ := hb'ex
    have hb's : b' ≠ s₄ := fun h ↦ hs₄B (h ▸ hb'B)
    have hgd : hP.partVertex hg 3 ∈ Finset.univ.image d := by
      obtain ⟨i, hi⟩ := hP.exists_partVertex_eq_of_inter hinter hg (hf b')
      fin_cases i
      · exact absurd hi hb'0
      · exact absurd hi hb'1
      · exact absurd ((hc_other b' hb's) ▸ hi ▸ hP.partVertex_mem_edge hg 2)
          (hg_miss cStar (by simp))
      · exact Finset.mem_image.mpr ⟨b', Finset.mem_univ b', hi.symm⟩
      · exact absurd (hg4z.symm.trans (hi.trans (heB b' hb'B))) hzne
    exact hP.inter_fin5_contradiction hinter hg hgC hmissC01.1 hmissC01.2
      (fun h ↦ hg_miss cTwo (by simp)
        (by dsimp [cTwo]; rw [hcTwo, ← h]; exact hP.partVertex_mem_edge hg 2))
      (fun h ↦ hgC_miss (hP.partVertex hg 3) (Finset.mem_union_right _ hgd)
        (h ▸ hP.partVertex_mem_edge hgC 3))
      (fun h ↦ hzne (hg4z.symm.trans (h.trans hgC_4)))
  · by_cases hg4zs : hP.partVertex hg 4 = zStar
    · obtain ⟨⟨s₀, hs₀A, hs₀⟩, ⟨s₁, hs₁A, hs₁⟩⟩ :=
        (hP.card_le_two_of_miss_tail_five hinter hf hx₀ hx₁ hg (S := A) fun a ha ↦ by
          have has : a ≠ s₄ := fun h ↦ hs₄A (h ▸ ha)
          refine ⟨?_, ?_, ?_⟩
          · exact fun h ↦ hg_miss cStar (by simp)
              ((hc_other a has).symm.trans h ▸ hP.partVertex_mem_edge hg 2)
          · exact fun h ↦ hg_miss (d s₄) (by simp)
              (by dsimp [d]; rw [← hdA a ha, h]; exact hP.partVertex_mem_edge hg 3)
          · rw [hg4zs, show hP.partVertex (hf a) 4 = z from heA a ha]; exact hzne).2 (by omega)
      exact hP.inter_fin5_contradiction hinter hg hgB
        (fun h ↦ (Finset.disjoint_left.mp hdisjAB ((hx₀ (hs₀.symm.trans (h.trans hb₀))) ▸ hs₀A))
          hb₀B)
        (fun h ↦ (Finset.disjoint_left.mp hdisjAB ((hx₁ (hs₁.symm.trans (h.trans hb₁))) ▸ hs₁A))
          hb₁B)
        (fun h ↦ hg_miss cTwo (by simp)
          (by dsimp [cTwo]; rw [← h]; exact hP.partVertex_mem_edge hg 2))
        (fun h ↦ hg_miss (d s₄) (by simp) (hgB_3 ▸ h ▸ hP.partVertex_mem_edge hg 3))
        (fun h ↦ hgB_miss zStar (by simp [T₁]) (hg4zs ▸ h ▸ hP.partVertex_mem_edge hgB 4))
    · have hle2 := (hP.card_le_two_of_miss_tail_five hinter hf hx₀ hx₁ hg (S := insert s₄ A)
        fun t ht ↦ by
          rcases Finset.mem_insert.mp ht with hts | htA
          · rw [hts]
            exact ⟨fun h ↦ hg_miss c' (by simp) (hc_s₄ ▸ h ▸ hP.partVertex_mem_edge hg 2),
              fun h ↦ hg_miss (d s₄) (by simp)
                (by dsimp [d]; rw [h]; exact hP.partVertex_mem_edge hg 3),
              fun h ↦ hg4zs (hes₄ ▸ h.symm)⟩
          · have hts : t ≠ s₄ := fun h ↦ hs₄A (h ▸ htA)
            exact ⟨fun h ↦ hg_miss cStar (by simp)
                ((hc_other t hts).symm.trans h ▸ hP.partVertex_mem_edge hg 2),
              fun h ↦ hg_miss (d s₄) (by simp)
                (by dsimp [d]; rw [← hdA t htA, h]; exact hP.partVertex_mem_edge hg 3),
              fun h ↦ hg4z ((heA t htA) ▸ h.symm)⟩).1
      rw [Finset.card_insert_of_notMem hs₄A, hAeq] at hle2
      omega

private lemma vertexCoverNum_le_four_of_four_one_image_le_two [DecidableEq V]
    {H : Hypergraph V} {P : Fin 5 → Set V}
    (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {f : Fin 5 → Set V} (hf : ∀ t : Fin 5, f t ∈ E(H))
    (hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0))
    (hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1))
    {s₄ : Fin 5} {cStar c' : V} (hne_c : c' ≠ cStar)
    (hc_s₄ : hP.partVertex (hf s₄) 2 = c')
    (hc_other : ∀ t : Fin 5, t ≠ s₄ → hP.partVertex (hf t) 2 = cStar)
    (hd_le2 : (Finset.univ.image (fun t ↦ hP.partVertex (hf t) 3)).card ≤ 2) :
    H.vertexCoverNum ≤ 4 := by
  let c : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 2
  let d : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 3
  let e : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 4
  have hc_mem : ∀ t : Fin 5, c t = cStar ∨ c t = c' := fun t ↦
    if ht : t = s₄ then Or.inr (ht ▸ hc_s₄) else Or.inl (hc_other t ht)
  let E₃ := fiveTupleMulti e 3
  by_cases hE₃ : E₃ = ∅
  · refine vertexCoverNum_le_four_of_finset (T := {cStar, c'} ∪ Finset.univ.image d) ?_
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp)) hd_le2))
    by_contra hcov
    obtain ⟨g, hg, hmiss'⟩ := not_isVertexCover_witness hcov
    have h3 := hP.three_le_card_tail_hits_five hinter hf hx₀ hx₁ hg
    have hsub : (Finset.univ.filter fun t : Fin 5 ↦
        c t = hP.partVertex hg 2 ∨ d t = hP.partVertex hg 3 ∨
        e t = hP.partVertex hg 4) ⊆ fiveTupleFiber e (hP.partVertex hg 4) := fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with hc' | hd' | he'
      · rcases hc_mem t with h | h
        · exact absurd (h ▸ hc'.symm ▸ hP.partVertex_mem_edge hg 2) (hmiss' cStar (by simp))
        · exact absurd (h ▸ hc'.symm ▸ hP.partVertex_mem_edge hg 2) (hmiss' c' (by simp))
      · exact absurd (hd' ▸ hP.partVertex_mem_edge hg 3) (hmiss' (d t) (by simp))
      · exact mem_fiveTupleFiber_iff.mpr he'
    have he3 : 3 ≤ (fiveTupleFiber e (hP.partVertex hg 4)).card :=
      h3.trans (Finset.card_le_card hsub)
    obtain ⟨t, ht⟩ :=
      Finset.card_pos.mp (by omega : 0 < (fiveTupleFiber e (hP.partVertex hg 4)).card)
    have hmem : hP.partVertex hg 4 ∈ E₃ := mem_fiveTupleMulti_iff.mpr
      ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ t, mem_fiveTupleFiber_iff.mp ht⟩, he3⟩
    rw [hE₃] at hmem
    exact Finset.notMem_empty _ hmem
  obtain ⟨zStar, hzStar⟩ := Finset.ne_empty_iff_nonempty.mp hE₃
  have hz3 : 3 ≤ (fiveTupleFiber e zStar).card := (mem_fiveTupleMulti_iff.mp hzStar).2
  by_cases hgood : ∀ z : V, z ≠ zStar →
      ((Finset.univ.erase s₄).filter fun t ↦ e t = z).card ≤ 1
  · refine vertexCoverNum_le_four_of_finset (T := {cStar, zStar} ∪ Finset.univ.image d) ?_
      ((Finset.card_union_le _ _).trans
        (Nat.add_le_add ((Finset.card_insert_le _ _).trans (by simp)) hd_le2))
    by_contra hcov
    obtain ⟨g, hg, hmiss'⟩ := not_isVertexCover_witness hcov
    have h3 := hP.three_le_card_tail_hits_five hinter hf hx₀ hx₁ hg
    have hg4 : hP.partVertex hg 4 ≠ zStar := fun heq ↦
      hmiss' zStar (by simp) (heq ▸ hP.partVertex_mem_edge hg 4)
    let S := (Finset.univ.erase s₄).filter fun t ↦ e t = hP.partVertex hg 4
    have hsub : (Finset.univ.filter fun t : Fin 5 ↦
        c t = hP.partVertex hg 2 ∨ d t = hP.partVertex hg 3 ∨
        e t = hP.partVertex hg 4) ⊆ insert s₄ S := fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with hc' | hd' | he'
      · by_cases hts : t = s₄
        · simp [hts]
        · exact absurd ((hc_other t hts).symm.trans hc' ▸ hP.partVertex_mem_edge hg 2)
            (hmiss' cStar (by simp))
      · exact absurd (hd' ▸ hP.partVertex_mem_edge hg 3) (hmiss' (d t) (by simp))
      · by_cases hts : t = s₄
        · simp [hts]
        · exact Finset.mem_insert_of_mem
            (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hts, Finset.mem_univ t⟩, he'⟩)
    have hle2 := (Finset.card_insert_le s₄ S).trans (Nat.add_le_add_right (hgood _ hg4) 1)
    have hbad := h3.trans ((Finset.card_le_card hsub).trans hle2)
    omega
  push Not at hgood
  obtain ⟨z, hzne, hz2⟩ := hgood
  let A := (Finset.univ.erase s₄).filter fun t ↦ e t = z
  have hA2 : 2 ≤ A.card := hz2
  have hdisjAF : Disjoint A (fiveTupleFiber e zStar) := Finset.disjoint_left.mpr fun t htA htF ↦
    hzne ((Finset.mem_filter.mp htA).2.symm.trans (mem_fiveTupleFiber_iff.mp htF))
  have hle5 : (A ∪ fiveTupleFiber e zStar).card ≤ 5 :=
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 5)
  rw [Finset.card_union_of_disjoint hdisjAF] at hle5
  have hAeq : A.card = 2 := by omega
  have hFeq : (fiveTupleFiber e zStar).card = 3 := by omega
  have hUeq : A ∪ fiveTupleFiber e zStar = Finset.univ := by
    refine Finset.eq_univ_of_card _ ?_
    rw [Finset.card_union_of_disjoint hdisjAF, Fintype.card_fin]
    omega
  have hs₄A : s₄ ∉ A := fun h ↦ (Finset.mem_erase.mp (Finset.mem_filter.mp h).1).1 rfl
  have hs₄F : s₄ ∈ fiveTupleFiber e zStar :=
    (Finset.mem_union.mp (hUeq ▸ Finset.mem_univ s₄)).resolve_left hs₄A
  have hes₄ : e s₄ = zStar := mem_fiveTupleFiber_iff.mp hs₄F
  let B := (fiveTupleFiber e zStar).erase s₄
  have hBeq : B.card = 2 := by rw [Finset.card_erase_of_mem hs₄F, hFeq]
  have hs₄B : s₄ ∉ B := Finset.notMem_erase s₄ _
  have hdisjAB : Disjoint A B := Finset.disjoint_of_subset_right (Finset.erase_subset s₄ _) hdisjAF
  have hU : ∀ t : Fin 5, t = s₄ ∨ t ∈ A ∨ t ∈ B := fun t ↦ by
    rcases Finset.mem_union.mp (hUeq ▸ Finset.mem_univ t) with htA | htF
    · exact Or.inr (Or.inl htA)
    · by_cases hts : t = s₄
      · exact Or.inl hts
      · exact Or.inr (Or.inr (Finset.mem_erase.mpr ⟨hts, htF⟩))
  have hdA : ∀ a ∈ A, d a = d s₄ := fun a ha ↦ by
    have hne : a ≠ s₄ := (Finset.mem_erase.mp (Finset.mem_filter.mp ha).1).1
    have hcneq : c a ≠ c s₄ := by dsimp [c]; rw [hc_other a hne, hc_s₄]; exact hne_c.symm
    have heneq : e a ≠ e s₄ := by rw [(Finset.mem_filter.mp ha).2, hes₄]; exact hzne
    exact ((hP.pairwise_tail_eq_five hinter hf hx₀ hx₁ a s₄).resolve_left hcneq).resolve_right
      heneq
  by_cases hBd : ∃ b₀ ∈ B, d b₀ = d s₄
  · obtain ⟨b₀, hb₀B, hdb₀⟩ := hBd
    let S := insert s₄ (insert b₀ A)
    have hb₀s₄ : b₀ ≠ s₄ := fun h ↦ hs₄B (h ▸ hb₀B)
    have hScard : S.card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [hb₀s₄.symm, hs₄A]),
        Finset.card_insert_of_notMem (Finset.disjoint_right.mp hdisjAB hb₀B), hAeq]
    have hSd : ∀ t ∈ S, d t = d s₄ := fun t ht ↦ by
      simp only [S, Finset.mem_insert] at ht
      rcases ht with rfl | rfl | htA
      · rfl
      · exact hdb₀
      · exact hdA t htA
    have hcomp := card_univ_sdiff_fin5 S
    refine vertexCoverNum_le_four_of_finset (T := {cStar, d s₄, z, zStar}) ?_
      (card_insert4_le _ _ _ _)
    by_contra hcov
    obtain ⟨g, hg, hmiss'⟩ := not_isVertexCover_witness hcov
    have h3 : 3 ≤ (Finset.univ.filter fun t : Fin 5 ↦
        c t = hP.partVertex hg 2 ∨ d t = hP.partVertex hg 3 ∨
        e t = hP.partVertex hg 4).card := hP.three_le_card_tail_hits_five hinter hf hx₀ hx₁ hg
    have hsub : (Finset.univ.filter fun t : Fin 5 ↦
        c t = hP.partVertex hg 2 ∨ d t = hP.partVertex hg 3 ∨
        e t = hP.partVertex hg 4) ⊆ insert s₄ (Finset.univ \ S) := fun t ht ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      rcases ht with hc' | hd' | he'
      · by_cases hts : t = s₄
        · simp [hts]
        · exact absurd ((hc_other t hts).symm.trans hc' ▸ hP.partVertex_mem_edge hg 2)
            (hmiss' cStar (by simp))
      · refine Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨Finset.mem_univ t, fun htS ↦ ?_⟩)
        exact hmiss' (d s₄) (by simp) ((hSd t htS).symm.trans hd' ▸ hP.partVertex_mem_edge hg 3)
      · rcases hU t with rfl | htA | htB
        · exact absurd (hes₄.symm.trans he' ▸ hP.partVertex_mem_edge hg 4)
            (hmiss' zStar (by simp))
        · exact absurd ((Finset.mem_filter.mp htA).2.symm.trans he' ▸
            hP.partVertex_mem_edge hg 4) (hmiss' z (by simp))
        · exact absurd ((mem_fiveTupleFiber_iff.mp (Finset.mem_of_mem_erase htB)).symm.trans he' ▸
            hP.partVertex_mem_edge hg 4) (hmiss' zStar (by simp))
    have hle2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega
  push Not at hBd
  exact four_one_cover_of_witnesses hP hinter hf hx₀ hx₁ hzne hc_s₄ hc_other hes₄
    hAeq hBeq hdisjAB hs₄A hs₄B hU (fun a ha ↦ (Finset.mem_filter.mp ha).2)
    (fun b hb ↦ by
      have hmem : b ∈ fiveTupleFiber e zStar := Finset.mem_of_mem_erase hb
      exact (mem_fiveTupleFiber_iff (u := e) (y := zStar) (t := b)).mp hmem) hdA hBd hd_le2

/-- If `H` is intersecting `5`-partite and `5` base-disjoint hyperedges split `4-1` on part `2`
(`cStar` at all `t ≠ s₄` and `c' ≠ cStar` at `s₄`), then `τ(H) ≤ 4`. -/
theorem IsPartiteWith.vertexCoverNum_le_four_of_four_one_split {H : Hypergraph V}
    {P : Fin 5 → Set V} (hP : H.IsPartiteWith P) (hinter : E(H).Intersecting)
    {f : Fin 5 → Set V} (hf : ∀ t : Fin 5, f t ∈ E(H))
    (hx₀ : Function.Injective (fun t ↦ hP.partVertex (hf t) 0))
    (hx₁ : Function.Injective (fun t ↦ hP.partVertex (hf t) 1))
    {s₄ : Fin 5} {cStar c' : V} (hne_c : c' ≠ cStar)
    (hc_s₄ : hP.partVertex (hf s₄) 2 = c')
    (hc_other : ∀ t : Fin 5, t ≠ s₄ → hP.partVertex (hf t) 2 = cStar) :
    H.vertexCoverNum ≤ 4 := by
  classical
  let c : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 2
  let d : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 3
  let e : Fin 5 → V := fun t ↦ hP.partVertex (hf t) 4
  let D₂ := fiveTupleMulti d 2
  let E₂ := fiveTupleMulti e 2
  by_cases hsum : D₂.card + E₂.card ≤ 2
  · refine vertexCoverNum_le_four_of_finset (T := {cStar, c'} ∪ (D₂ ∪ E₂)) (fun g hg ↦ ?_)
      ((Finset.card_union_le _ _).trans (Nat.add_le_add
        ((Finset.card_insert_le _ _).trans (by simp)) ((Finset.card_union_le _ _).trans hsum)))
    by_cases hc1 : cStar ∈ g
    · exact ⟨cStar, hc1, by simp⟩
    by_cases hc2 : c' ∈ g
    · exact ⟨c', hc2, by simp⟩
    have hsum3 : 3 ≤ (fiveTupleFiber d (hP.partVertex hg 3)).card +
        (fiveTupleFiber e (hP.partVertex hg 4)).card :=
      hP.three_le_add_fiveTupleFiber_card_five hinter hf hx₀ hx₁ hg fun t heq ↦ by
        by_cases hts : t = s₄
        · exact hc2 (by rw [hts] at heq; rw [← hc_s₄, heq]; exact hP.partVertex_mem_edge hg 2)
        · exact hc1 ((hc_other t hts).symm.trans heq ▸ hP.partVertex_mem_edge hg 2)
    by_cases hd2 : 2 ≤ (fiveTupleFiber d (hP.partVertex hg 3)).card
    · obtain ⟨t, ht⟩ :=
        Finset.card_pos.mp (by omega : 0 < (fiveTupleFiber d (hP.partVertex hg 3)).card)
      have hmem : hP.partVertex hg 3 ∈ D₂ := mem_fiveTupleMulti_iff.mpr
        ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ t, mem_fiveTupleFiber_iff.mp ht⟩, hd2⟩
      exact ⟨hP.partVertex hg 3, hP.partVertex_mem_edge hg 3,
        Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_union_left _ hmem))⟩
    · have he2 : 2 ≤ (fiveTupleFiber e (hP.partVertex hg 4)).card := by omega
      obtain ⟨t, ht⟩ :=
        Finset.card_pos.mp (by omega : 0 < (fiveTupleFiber e (hP.partVertex hg 4)).card)
      have hmem : hP.partVertex hg 4 ∈ E₂ := mem_fiveTupleMulti_iff.mpr
        ⟨Finset.mem_image.mpr ⟨t, Finset.mem_univ t, mem_fiveTupleFiber_iff.mp ht⟩, he2⟩
      exact ⟨hP.partVertex hg 4, hP.partVertex_mem_edge hg 4,
        Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_union_right _ hmem))⟩
  have hD₂ : D₂.card * 2 ≤ 5 := card_fiveTupleMulti_mul_le_five d 2
  have hE₂ : E₂.card * 2 ≤ 5 := card_fiveTupleMulti_mul_le_five e 2
  have haux : ∀ (u v : Fin 5 → V), (∀ s t : Fin 5, s ≠ s₄ → t = s₄ → u s ≠ u t → v s = v t) →
      (fiveTupleMulti u 2).card = 2 →
      (Finset.univ.image u).card ≤ 2 ∨ (Finset.univ.image v).card ≤ 2 := by
    intro u v huv hU2
    by_cases hu2 : (Finset.univ.image u).card ≤ 2
    · exact Or.inl hu2
    · right
      have hfib_le2 : (fiveTupleFiber u (u s₄)).card ≤ 2 := by
        by_contra! hu3
        exact hu2 (image_card_le_two_of_fiveTupleMulti_two_three u (by omega)
          (mem_fiveTupleMulti_iff.mpr ⟨Finset.mem_image_of_mem u (Finset.mem_univ s₄), hu3⟩))
      have hsub : insert s₄ (Finset.univ \ fiveTupleFiber u (u s₄)) ⊆
          fiveTupleFiber v (v s₄) := fun t ht ↦ by
        rcases Finset.mem_insert.mp ht with rfl | htd
        · simp
        · have hune : u t ≠ u s₄ := fun heq ↦ (Finset.mem_sdiff.mp htd).2 (by simp [heq])
          simp [huv t s₄ (fun h ↦ hune (congrArg u h)) rfl hune]
      have hcomp := card_univ_sdiff_fin5 (fiveTupleFiber u (u s₄))
      have hcard :=
        Finset.card_insert_of_notMem (by simp : s₄ ∉ Finset.univ \ fiveTupleFiber u (u s₄))
      have hle := Finset.card_le_card hsub
      have h4 : 4 ≤ (fiveTupleFiber v (v s₄)).card := by omega
      exact image_card_le_two_of_four_le_fiveTupleFiber v h4
  have him_le2 : (Finset.univ.image d).card ≤ 2 ∨ (Finset.univ.image e).card ≤ 2 := by
    rcases (by omega : D₂.card = 2 ∨ E₂.card = 2) with hD | hE
    · exact haux d e (fun s t hs ht hune ↦ by
        rw [ht] at hune ⊢
        exact ((hP.pairwise_tail_eq_five hinter hf hx₀ hx₁ s s₄).resolve_left
          (by rw [hc_other s hs, hc_s₄]; exact hne_c.symm)).resolve_left hune) hD
    · exact (haux e d (fun s t hs ht hune ↦ by
        rw [ht] at hune ⊢
        exact ((hP.pairwise_tail_eq_five hinter hf hx₀ hx₁ s s₄).resolve_left
          (by rw [hc_other s hs, hc_s₄]; exact hne_c.symm)).resolve_right hune) hE).symm
  rcases him_le2 with hd2 | he2
  · exact vertexCoverNum_le_four_of_four_one_image_le_two hP hinter hf hx₀ hx₁
      hne_c hc_s₄ hc_other hd2
  · have hx₀' : Function.Injective (fun t ↦ (hP.perm (Equiv.swap 3 4)).partVertex (hf t) 0) :=
      fun s t h ↦ hx₀ (by
        dsimp only at h
        rw [hP.partVertex_perm_swap_of_ne (a := 3) (b := 4) (by decide) (by decide) (hf s),
          hP.partVertex_perm_swap_of_ne (a := 3) (b := 4) (by decide) (by decide) (hf t)] at h
        exact h)
    have hx₁' : Function.Injective (fun t ↦ (hP.perm (Equiv.swap 3 4)).partVertex (hf t) 1) :=
      fun s t h ↦ hx₁ (by
        dsimp only at h
        rw [hP.partVertex_perm_swap_of_ne (a := 3) (b := 4) (by decide) (by decide) (hf s),
          hP.partVertex_perm_swap_of_ne (a := 3) (b := 4) (by decide) (by decide) (hf t)] at h
        exact h)
    have hc_s₄' : (hP.perm (Equiv.swap 3 4)).partVertex (hf s₄) 2 = c' := by
      rw [hP.partVertex_perm_swap_of_ne (a := 3) (b := 4) (by decide) (by decide) (hf s₄)]
      exact hc_s₄
    have hc_other' : ∀ t : Fin 5, t ≠ s₄ →
        (hP.perm (Equiv.swap 3 4)).partVertex (hf t) 2 = cStar := fun t hts ↦ by
      rw [hP.partVertex_perm_swap_of_ne (a := 3) (b := 4) (by decide) (by decide) (hf t)]
      exact hc_other t hts
    have hd2' : (Finset.univ.image
        (fun t ↦ (hP.perm (Equiv.swap 3 4)).partVertex (hf t) 3)).card ≤ 2 := by
      simpa only [hP.partVertex_perm, Equiv.swap_apply_left] using he2
    exact vertexCoverNum_le_four_of_four_one_image_le_two (hP.perm (Equiv.swap 3 4))
      hinter hf hx₀' hx₁' hne_c hc_s₄' hc_other' hd2'

end StarAndAlmostStar

end Hypergraph
