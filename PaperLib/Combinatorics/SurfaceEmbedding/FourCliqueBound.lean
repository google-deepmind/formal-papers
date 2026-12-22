/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

import TauCeti.Combinatorics.SimpleGraph.Connectivity.VertexConnectivity

/-!
# Four-Clique Bound for $K_5$-Minor-Free and Wagner-Planar Graphs

This module proves that every finite $K_5$-minor-free simple graph on $n \ge 3$ vertices (and in
particular every finite Wagner-planar simple graph on $n \ge 3$ vertices) contains at most $n - 3$
cliques of size $4$ (`card_fourClique_le_sub_three_of_isWagnerPlanar`).

## Main declarations

* `SimpleGraph.card_fourClique_le_sub_three_of_not_isMinor_completeGraph_fin5`
* `SimpleGraph.card_fourClique_le_sub_three_of_isWagnerPlanar`

## References

* Meike Weiß, Alice C. Niemeyer, *Strong Embeddings of 3-Connected Cubic Planar Graphs on
  Surfaces of non-negative Euler Characteristic*, arXiv:2407.17972 (2024) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

universe u

namespace SimpleGraph

private lemma not_isMinor_completeGraph_fin5_of_isVertexConnected_four
    {W : Type u} [Fintype W] {K : SimpleGraph W}
    (h5 : 5 ≤ Fintype.card W) (h4 : K.IsVertexConnected 4)
    {Q : Finset W} (hQ4 : Q.card = 4) (hQc : K.IsClique (Q : Set W)) :
    IsMinor (completeGraph (Fin 5)) K := by
  classical
  obtain ⟨z, _, hzQ⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := Q) (t := Finset.univ) (by rw [Finset.card_univ, hQ4]; omega)
  let U : Set W := (Q : Set W)ᶜ; let KQ := K.induce U
  let C : Set W := {w : W | ∃ hw : w ∈ U, KQ.Reachable ⟨z, hzQ⟩ ⟨w, hw⟩}
  have hzC : z ∈ C := ⟨hzQ, Reachable.refl _⟩
  have hC_conn : (K.induce C).Connected := by
    have hreachC : ∀ {a b : U} (p : KQ.Walk a b) (ha : a.val ∈ C),
        (K.induce C).Reachable ⟨a.val, ha⟩ ⟨b.val, b.property, ha.2.trans ⟨p⟩⟩ := by
      intro a b p
      induction p with
      | nil => intro ha; exact Reachable.refl _
      | @cons u v w huv q ih =>
        intro ha; have hv : v.val ∈ C := ⟨v.property, ha.2.trans (Adj.reachable huv)⟩
        exact (Adj.reachable (show (K.induce C).Adj ⟨u.val, ha⟩ ⟨v.val, hv⟩ from huv)).trans (ih hv)
    refine (connected_iff _).mpr ⟨fun ⟨a, haC⟩ ⟨b, hbC⟩ ↦ ?_, ⟨⟨z, hzC⟩⟩⟩
    obtain ⟨pa⟩ := haC.2; obtain ⟨pb⟩ := hbC.2
    exact (hreachC pa hzC).symm.trans (hreachC pb hzC)
  have hC_edge : ∀ q ∈ Q, ∃ x ∈ C, K.Adj x q := by
    intro q hq; let S : Set W := (Q.erase q : Set W); let Sc : Set W := Sᶜ
    have hS_lt : S.encard < (4 : ℕ∞) := by
      rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_erase_of_mem hq, hQ4]; decide
    have hzS : z ∈ Sc := fun h ↦ hzQ (Finset.mem_of_mem_erase h)
    obtain ⟨p⟩ := (isVertexConnected_iff.mp h4).2 hS_lt ⟨z, hzS⟩ ⟨q, Finset.notMem_erase q Q⟩
    have hfind : ∀ {a b : Sc} (p : (K.induce Sc).Walk a b), a.val ∈ C → b.val = q →
        ∃ x ∈ C, K.Adj x q := by
      intro a b p haC hb
      induction p with
      | nil => exact (haC.1 (hb ▸ hq)).elim
      | @cons u v w huv q' ih =>
        by_cases hvQ : v.val ∈ Q
        · have hvq : v.val = q := by
            by_contra hne; exact v.property (Finset.mem_erase.mpr ⟨hne, hvQ⟩)
          exact ⟨u.val, haC, hvq ▸ huv⟩
        · exact ih ⟨hvQ, haC.2.trans (Adj.reachable
            (show KQ.Adj ⟨u.val, haC.1⟩ ⟨v.val, hvQ⟩ from huv))⟩ hb
    exact hfind p hzC rfl
  let eQ : Fin 4 ≃ Q := (Finset.equivFinOfCardEq hQ4).symm
  let B : Fin 5 → Set W := Fin.lastCases C (fun i ↦ {(eQ i).val})
  have hBcast : ∀ i : Fin 4, B i.castSucc = {(eQ i).val} := fun i ↦ by simp [B]
  have hBlast : B (Fin.last 4) = C := by dsimp only [B]; exact Fin.lastCases_last
  refine ⟨B, fun i ↦ ?_, fun i ↦ ?_, fun i j hij ↦ ?_, fun {i j} hij ↦ ?_⟩
  · induction i using Fin.lastCases with | last => exact ⟨z, hzC⟩ | cast i => simp [hBcast]
  · induction i using Fin.lastCases with
    | last => exact hC_conn
    | cast i => rw [hBcast, connected_iff]; exact ⟨Preconnected.of_subsingleton, ⟨⟨(eQ i).val,
        rfl⟩⟩⟩
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j =>
        rw [hBlast, hBcast, Set.disjoint_right]; rintro x hx hxC
        rw [Set.mem_singleton_iff] at hx; exact hxC.1 (hx ▸ (eQ j).property)
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        rw [hBlast, hBcast, Set.disjoint_left]; rintro x hx hxC
        rw [Set.mem_singleton_iff] at hx; exact hxC.1 (hx ▸ (eQ i).property)
      | cast j =>
        rw [hBcast, hBcast, Set.disjoint_singleton]
        exact Subtype.coe_ne_coe.mpr (eQ.injective.ne fun h ↦ hij (congrArg Fin.castSucc h))
  · induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact (hij rfl).elim
      | cast j =>
        obtain ⟨x, hxC, hxq⟩ := hC_edge (eQ j).val (eQ j).property
        exact ⟨x, hBlast ▸ hxC, (eQ j).val, by rw [hBcast]; rfl, hxq⟩
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        obtain ⟨x, hxC, hxq⟩ := hC_edge (eQ i).val (eQ i).property
        exact ⟨(eQ i).val, by rw [hBcast]; rfl, x, hBlast ▸ hxC, hxq.symm⟩
      | cast j =>
        have hne : (eQ i).val ≠ (eQ j).val :=
          Subtype.coe_ne_coe.mpr (eQ.injective.ne fun h ↦ hij (congrArg Fin.castSucc h))
        exact ⟨(eQ i).val, by rw [hBcast]; rfl, (eQ j).val, by rw [hBcast]; rfl,
          hQc (eQ i).property (eQ j).property hne⟩

private lemma card_fourClique_le_sub_three_aux.{w} :
    ∀ n : ℕ, ∀ {W : Type w} [Fintype W] [DecidableEq W] {K : SimpleGraph W} [DecidableRel K.Adj],
      Fintype.card W = n → 3 ≤ n → ¬ IsMinor (completeGraph (Fin 5)) K →
      (Finset.univ.filter fun s : Finset W ↦ s.card = 4 ∧ K.IsClique (s : Set W)).card ≤ n - 3 := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ _ K _ hcard h3 hnoK5; classical
    by_cases hn4 : n ≤ 4
    · rcases (show n = 3 ∨ n = 4 by omega) with rfl | rfl
      · have hemp : Finset.univ.filter (fun s : Finset W ↦ s.card = 4 ∧ K.IsClique (s : Set W)) =
            ∅ := Finset.filter_eq_empty_iff.mpr fun s _ ⟨hs, _⟩ ↦ by
          have := s.card_le_univ; rw [hcard] at this; omega
        rw [hemp, Finset.card_empty]
      · have hsub : Finset.univ.filter (fun s : Finset W ↦ s.card = 4 ∧ K.IsClique (s : Set W)) ⊆
            {Finset.univ} := fun s hs ↦ by
          rw [Finset.mem_singleton]
          exact Finset.eq_univ_of_card s ((Finset.mem_filter.mp hs).2.1.trans hcard.symm)
        exact (Finset.card_le_card hsub).trans (by simp)
    · have h5 : 5 ≤ Fintype.card W := by omega
      by_cases h4 : K.IsVertexConnected 4
      · have hemp : Finset.univ.filter (fun s : Finset W ↦ s.card = 4 ∧ K.IsClique (s : Set W)) =
            ∅ := Finset.filter_eq_empty_iff.mpr fun s _ ⟨hs4, hsc⟩ ↦
          hnoK5 (not_isMinor_completeGraph_fin5_of_isVertexConnected_four h5 h4 hs4 hsc)
        rw [hemp, Finset.card_empty]; omega
      · have hcard4 : (4 : ℕ∞) + 1 ≤ ENat.card W := by
          rw [ENat.card_eq_coe_fintype_card]; exact_mod_cast h5
        rw [isVertexConnected_iff] at h4; push Not at h4
        obtain ⟨S, hS_lt, hdisc⟩ := h4 hcard4
        let S' : Finset W := S.toFinset
        have hS_eq : (S' : Set W) = S := Set.coe_toFinset S
        have hS'_card : S'.card ≤ 3 := by
          rw [← hS_eq, Set.encard_coe_eq_coe_finsetCard] at hS_lt
          have hlt4 : S'.card < 4 := by exact_mod_cast hS_lt
          omega
        have hdisc' : ¬ (K.induce (S' : Set W)ᶜ).Preconnected := by rwa [hS_eq]
        rw [SimpleGraph.Preconnected] at hdisc'; push Not at hdisc'
        obtain ⟨⟨u, hu⟩, ⟨v, hv⟩, huv_unreach⟩ := hdisc'
        let X : Finset W := Finset.univ.filter fun w ↦
          ∃ hw : w ∉ S', (K.induce (S' : Set W)ᶜ).Reachable ⟨u, hu⟩ ⟨w, hw⟩
        let Y : Finset W := (Finset.univ \ S') \ X
        have huX : u ∈ X := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu, Reachable.refl _⟩
        have hvY : v ∈ Y := Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hv⟩,
          fun h ↦ huv_unreach (Finset.mem_filter.mp h).2.choose_spec⟩
        have hdisj_XS : Disjoint X S' := Finset.disjoint_left.mpr fun w hw hwS ↦
          (Finset.mem_filter.mp hw).2.choose hwS
        have hdisj_YS : Disjoint Y S' := Finset.disjoint_left.mpr fun w hw hwS ↦
          (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hw).1).2 hwS
        have hdisj_XY : Disjoint X Y := Finset.disjoint_left.mpr fun w hwX hwY ↦
          (Finset.mem_sdiff.mp hwY).2 hwX
        have hno_edge : ∀ x ∈ X, ∀ y ∈ Y, ¬ K.Adj x y := fun x hx y hy hadj ↦ by
          obtain ⟨hxS, hxR⟩ := (Finset.mem_filter.mp hx).2
          have hyS : y ∉ S' := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hy).1).2
          exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hyS,
            hxR.trans (Adj.reachable (show (K.induce (S' : Set W)ᶜ).Adj ⟨x, hxS⟩ ⟨y, hyS⟩ from
              hadj))⟩)
        let A : Finset W := X ∪ S'; let B : Finset W := Y ∪ S'
        have huniv : X ∪ Y ∪ S' = Finset.univ := by
          ext w; simp only [Finset.mem_union, Finset.mem_univ, iff_true, Y, Finset.mem_sdiff]; tauto
        have hsum_card : X.card + Y.card + S'.card = n := by
          rw [← hcard, ← Finset.card_univ, ← huniv,
            Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_XS, hdisj_YS⟩),
            Finset.card_union_of_disjoint hdisj_XY]
        have hA_card : A.card = X.card + S'.card := Finset.card_union_of_disjoint hdisj_XS
        have hB_card : B.card = Y.card + S'.card := Finset.card_union_of_disjoint hdisj_YS
        have hA_lt : A.card < n := by have := Finset.card_pos.mpr ⟨v, hvY⟩; omega
        have hB_lt : B.card < n := by have := Finset.card_pos.mpr ⟨u, huX⟩; omega
        let C4 := Finset.univ.filter fun s : Finset W ↦ s.card = 4 ∧ K.IsClique (s : Set W)
        have hcover : C4 ⊆ C4.filter (· ⊆ A) ∪ C4.filter (· ⊆ B) := fun Q hQ ↦ by
          have hQc : K.IsClique (Q : Set W) := (Finset.mem_filter.mp hQ).2.2
          by_cases hQX : ∃ x ∈ Q, x ∈ X
          · refine Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hQ, fun w hwQ ↦ ?_⟩))
            rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwXY | hwS
            · rcases Finset.mem_union.mp hwXY with hwX | hwY
              · exact Finset.mem_union_left _ hwX
              · obtain ⟨x, hxQ, hxX⟩ := hQX
                exact (hno_edge x hxX w hwY (hQc hxQ hwQ (fun hEq ↦
                  Finset.disjoint_left.mp hdisj_XY hxX (hEq ▸ hwY)))).elim
            · exact Finset.mem_union_right _ hwS
          · refine Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hQ, fun w hwQ ↦ ?_⟩))
            rcases Finset.mem_union.mp (huniv ▸ Finset.mem_univ w) with hwXY | hwS
            · rcases Finset.mem_union.mp hwXY with hwX | hwY
              · exact (hQX ⟨w, hwQ, hwX⟩).elim
              · exact Finset.mem_union_left _ hwY
            · exact Finset.mem_union_right _ hwS
        have hbound_T : ∀ T : Finset W, T.card < n → (C4.filter (· ⊆ T)).card ≤ T.card - 3 := by
          intro T hTlt; by_cases hT3 : T.card ≤ 3
          · have hemp : C4.filter (· ⊆ T) = ∅ := Finset.filter_eq_empty_iff.mpr fun s hs hsub ↦ by
              have h4s : s.card = 4 := (Finset.mem_filter.mp hs).2.1
              have hle := Finset.card_le_card hsub; omega
            rw [hemp, Finset.card_empty]; omega
          · let KT := K.induce (T : Set W)
            let C4T := Finset.univ.filter fun s : Finset (T : Set W) ↦
              s.card = 4 ∧ KT.IsClique (s : Set (T : Set W))
            have hinj : (C4.filter (· ⊆ T)).card ≤ C4T.card := by
              refine Finset.card_le_card_of_injOn (fun s ↦ s.subtype (· ∈ T)) ?_ ?_
              · intro s hs; obtain ⟨hsC, hsT⟩ := Finset.mem_filter.mp hs
                obtain ⟨_, hs4, hsc⟩ := Finset.mem_filter.mp hsC
                refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩)
                · rw [Finset.card_subtype, Finset.filter_eq_self.mpr hsT, hs4]
                · rintro ⟨x, hxT⟩ hx ⟨y, hyT⟩ hy hne
                  exact hsc (Finset.mem_subtype.mp hx) (Finset.mem_subtype.mp hy)
                    (fun hEq ↦ hne (Subtype.ext hEq))
              · intro s₁ hs₁ s₂ hs₂ hEq
                have hs₁T := (Finset.mem_filter.mp hs₁).2
                have hs₂T := (Finset.mem_filter.mp hs₂).2
                ext w; by_cases hw : w ∈ T
                · simpa only [Finset.mem_subtype] using Finset.ext_iff.mp hEq ⟨w, hw⟩
                · exact iff_of_false (fun h ↦ hw (hs₁T h)) (fun h ↦ hw (hs₂T h))
            have hT_noK5 : ¬ IsMinor (completeGraph (Fin 5)) KT := fun h ↦
              hnoK5 (h.trans (IsMinor.of_injective_of_adj Subtype.coe_injective (fun _ _ h ↦ h)))
            exact hinj.trans (ih T.card hTlt (Fintype.card_coe T) (by omega) hT_noK5)
        have hle_sum : C4.card ≤ (C4.filter (· ⊆ A)).card + (C4.filter (· ⊆ B)).card :=
          (Finset.card_le_card hcover).trans (Finset.card_union_le _ _)
        have hA_bd := hbound_T A hA_lt; have hB_bd := hbound_T B hB_lt
        change C4.card ≤ n - 3; omega

/-- Every finite $K_5$-minor-free simple graph on $n \ge 3$ vertices contains at most $n - 3$
cliques of size $4$. -/
theorem card_fourClique_le_sub_three_of_not_isMinor_completeGraph_fin5
    {W : Type u} [Fintype W] [DecidableEq W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hcard : 3 ≤ Fintype.card W) (hnoK5 : ¬ IsMinor (completeGraph (Fin 5)) K) :
    (Finset.univ.filter fun s : Finset W ↦ s.card = 4 ∧ K.IsClique (s : Set W)).card ≤
      Fintype.card W - 3 :=
  card_fourClique_le_sub_three_aux (Fintype.card W) rfl hcard hnoK5

/-- **Wagner-Planar 4-Clique Bound**: every finite Wagner-planar simple graph on $n \ge 3$ vertices
contains at most $n - 3$ cliques of size $4$. -/
theorem card_fourClique_le_sub_three_of_isWagnerPlanar
    {W : Type u} [Fintype W] [DecidableEq W] {K : SimpleGraph W} [DecidableRel K.Adj]
    (hcard : 3 ≤ Fintype.card W) (hplan : K.IsWagnerPlanar) :
    (Finset.univ.filter fun s : Finset W ↦ s.card = 4 ∧ K.IsClique (s : Set W)).card ≤
      Fintype.card W - 3 :=
  card_fourClique_le_sub_three_of_not_isMinor_completeGraph_fin5 hcard
    hplan.not_isMinor_completeGraph_fin5

end SimpleGraph
