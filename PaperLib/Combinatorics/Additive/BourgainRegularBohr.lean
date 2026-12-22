module

public import PaperLib.Combinatorics.Additive.BohrDilationBound

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Bourgain's Regular Dilation Lemma for Bohr Sets

This module proves Bourgain's regular dilation lemma for Bohr specifications on finite abelian
groups via an elementary finite-jump sunrise covering lemma:

1. **Bourgain's regular dilation lemma (`AddChar.BohrSpec.exists_regular_dilate`)**: every Bohr
   specification `B` on a finite abelian group `G` admits a dilation factor `ρ ∈ [1 / 2, 1]` such
   that `B.dilate ρ` is regular.

## Main declarations

- `AddChar.BohrSpec.exists_regular_dilate`

## References

* Michael Jaber, Shachar Lovett, Anthony Ostuni, *Strong Bounds for Skew-Corner-Free Sets*,
  arXiv:2404.07380 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace AddChar

/-! ### Elementary Interval Covering and Finite-Jump Sunrise Lemma -/

private lemma interval_cover_length_ge :
    ∀ (n : ℕ) (L : List (ℝ × ℝ)) (a b : ℝ), L.length ≤ n → a ≤ b →
      (∀ p ∈ L, p.1 ≤ p.2) →
      (∀ x ∈ Set.Ioc a b, ∃ p ∈ L, x ∈ Set.Icc p.1 p.2) →
      b - a ≤ (L.map fun p ↦ p.2 - p.1).sum := by
  intro n
  induction n with
  | zero =>
    intro L a b hlen hab _ hcov
    have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
    subst hL
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · obtain ⟨p, hp, _⟩ := hcov b ⟨hlt, le_rfl⟩
      simp at hp
  | succ n ih =>
    intro L a b hlen hab hvalid hcov
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp only [sub_self]
      exact List.sum_nonneg fun x hx ↦ by
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
        linarith [hvalid p hp]
    let L_left : List (ℝ × ℝ) := L.filter fun p ↦ decide (p.1 ≤ a ∧ a < p.2)
    have hleft_ne : L_left ≠ [] := by
      intro hemp
      have hnone : ∀ p ∈ L, a < p.1 ∨ p.2 ≤ a := by
        intro p hp
        have hnot : p ∉ L_left := by rw [hemp]; simp
        simp only [L_left, List.mem_filter, decide_eq_true_eq, not_and, not_lt] at hnot
        rcases le_or_gt p.1 a with hpa | hap
        · exact Or.inr (hnot hp hpa)
        · exact Or.inl hap
      let S : Finset ℝ := (L.filter fun p ↦ decide (a < p.1)).map Prod.fst |>.toFinset
      by_cases hS : S.Nonempty
      · set m : ℝ := S.min' hS
        have hm_mem : m ∈ S := S.min'_mem hS
        have ham : a < m := by
          simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter,
            decide_eq_true_eq] at hm_mem
          obtain ⟨p, ⟨_, hp1⟩, hpm⟩ := hm_mem
          rw [← hpm]
          exact hp1
        have hmb : a < min m b := lt_min ham hlt
        set x : ℝ := (a + min m b) / 2
        have hx_mem : x ∈ Set.Ioc a b := by
          dsimp only [x]
          exact ⟨by linarith [hmb], by linarith [min_le_right m b]⟩
        obtain ⟨p, hp, hxp1, hxp2⟩ := hcov x hx_mem
        rcases hnone p hp with hp1 | hp2
        · have hp1_mem : p.1 ∈ S := by
            simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
            exact ⟨p, ⟨hp, hp1⟩, rfl⟩
          have hmp : m ≤ p.1 := S.min'_le _ hp1_mem
          have hxm : x < m := by
            dsimp only [x]
            linarith [min_le_left m b, hmb]
          linarith
        · linarith [hx_mem.1]
      · rw [Finset.not_nonempty_iff_eq_empty] at hS
        have hle_a : ∀ p ∈ L, p.2 ≤ a := by
          intro p hp
          rcases hnone p hp with hp1 | hp2
          · have : p.1 ∈ S := by
              simp only [S, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
              exact ⟨p, ⟨hp, hp1⟩, rfl⟩
            rw [hS] at this
            simp at this
          · exact hp2
        obtain ⟨p, hp, _, hbp2⟩ := hcov b ⟨hlt, le_rfl⟩
        linarith [hle_a p hp]
    obtain ⟨p, hp_left⟩ := List.exists_mem_of_ne_nil L_left hleft_ne
    have hp_mem : p ∈ L := (List.mem_filter.mp hp_left).1
    have hp_prop : p.1 ≤ a ∧ a < p.2 := by
      simpa using (List.mem_filter.mp hp_left).2
    by_cases hbp2 : b ≤ p.2
    · have hsingle : p.2 - p.1 ≤ (L.map fun q ↦ q.2 - q.1).sum := by
        have hmem_map : p.2 - p.1 ∈ L.map fun q ↦ q.2 - q.1 :=
          List.mem_map.mpr ⟨p, hp_mem, rfl⟩
        exact List.single_le_sum (fun x hx ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          linarith [hvalid q hq]) (p.2 - p.1) hmem_map
      linarith
    · push Not at hbp2
      let L' : List (ℝ × ℝ) := L.erase p
      have hperm : L.Perm (p :: L') := List.perm_cons_erase hp_mem
      have hlen' : L'.length ≤ n := by
        have := hperm.length_eq
        simp only [List.length_cons] at this
        omega
      have hvalid' : ∀ q ∈ L', q.1 ≤ q.2 :=
        fun q hq ↦ hvalid q (List.mem_of_mem_erase hq)
      have hcov' : ∀ x ∈ Set.Ioc p.2 b, ∃ q ∈ L', x ∈ Set.Icc q.1 q.2 := by
        intro x hx
        obtain ⟨q, hq, hxq⟩ := hcov x ⟨lt_trans hp_prop.2 hx.1, hx.2⟩
        have hne : q ≠ p := by
          rintro rfl
          linarith [hx.1, hxq.2]
        have hq' : q ∈ L' := (List.mem_erase_of_ne hne).mpr hq
        exact ⟨q, hq', hxq⟩
      have hih := ih L' p.2 b hlen' hbp2.le hvalid' hcov'
      have hsum_eq : (L.map fun q ↦ q.2 - q.1).sum =
          (p.2 - p.1) + (L'.map fun q ↦ q.2 - q.1).sum := by
        have := (hperm.map (fun q : ℝ × ℝ ↦ q.2 - q.1)).sum_eq
        simpa using this
      linarith

private lemma sunrise_cover_aux (M : ℝ → ℝ) (T : Finset ℝ) (C : ℝ)
    (hM_mono : Monotone M)
    (hM_const : ∀ x y, x ≤ y → (∀ t ∈ T, ¬ (x < t ∧ t ≤ y)) → M x = M y)
    (hC : 0 < C) :
    ∀ n : ℕ, ∀ a b : ℝ, a ≤ b → #(T.filter fun t ↦ a < t ∧ t ≤ b) ≤ n →
      ∃ L : List (ℝ × ℝ), (∀ p ∈ L, p.1 ≤ p.2) ∧
        (L.map fun p ↦ p.2 - p.1).sum * C ≤ M b - M a ∧
        ∀ ρ ∈ Set.Icc a b, (∃ y ∈ Set.Ioc ρ b, M y - M ρ > C * (y - ρ)) →
          ∃ p ∈ L, ρ ∈ Set.Icc p.1 p.2 := by
  intro n
  induction n with
  | zero =>
    intro a b hab hcard
    have hemp : T.filter (fun t ↦ a < t ∧ t ≤ b) = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    refine ⟨[], by simp, by simp [hM_mono hab], ?_⟩
    rintro ρ hρ ⟨y, hy, hgt⟩
    have hno : ∀ t ∈ T, ¬ (ρ < t ∧ t ≤ y) := by
      intro t ht hty
      have ht_mem : t ∈ T.filter (fun t ↦ a < t ∧ t ≤ b) :=
        mem_filter.mpr ⟨ht, lt_of_le_of_lt hρ.1 hty.1, hty.2.trans hy.2⟩
      rw [hemp] at ht_mem
      simp at ht_mem
    have heq := hM_const ρ y hy.1.le hno
    nlinarith [hy.1]
  | succ n ih =>
    intro a b hab hcard
    set Tab : Finset ℝ := T.filter fun t ↦ a < t ∧ t ≤ b
    by_cases hTab : Tab.Nonempty
    · obtain ⟨v, hv_mem, hv_max⟩ := Tab.exists_max_image (fun t ↦ M t - C * t) hTab
      have hv_T : v ∈ T := (mem_filter.mp hv_mem).1
      have hav : a < v := (mem_filter.mp hv_mem).2.1
      have hvb : v ≤ b := (mem_filter.mp hv_mem).2.2
      have hfactA : ∀ y ∈ Set.Icc v b, M y - C * y ≤ M v - C * v := by
        intro y hy
        set Sy : Finset ℝ := Tab.filter fun t ↦ t ≤ y
        have hv_Sy : v ∈ Sy := mem_filter.mpr ⟨hv_mem, hy.1⟩
        set tstar : ℝ := Sy.max' ⟨v, hv_Sy⟩
        have htstar_Sy : tstar ∈ Sy := Sy.max'_mem ⟨v, hv_Sy⟩
        have htstar_Tab : tstar ∈ Tab := (mem_filter.mp htstar_Sy).1
        have htstar_le_y : tstar ≤ y := (mem_filter.mp htstar_Sy).2
        have hno : ∀ t ∈ T, ¬ (tstar < t ∧ t ≤ y) := by
          intro t ht hty
          have hv_le_tstar : v ≤ tstar := Sy.le_max' v hv_Sy
          have ht_Tab : t ∈ Tab :=
            mem_filter.mpr ⟨ht, lt_of_lt_of_le hav (hv_le_tstar.trans hty.1.le), hty.2.trans hy.2⟩
          have ht_Sy : t ∈ Sy := mem_filter.mpr ⟨ht_Tab, hty.2⟩
          have := Sy.le_max' t ht_Sy
          linarith [hty.1]
        have heq := hM_const tstar y htstar_le_y hno
        have hle_v := hv_max tstar htstar_Tab
        nlinarith [htstar_le_y]
      have hcard_right : #(T.filter fun t ↦ v < t ∧ t ≤ b) ≤ n := by
        have hsub : T.filter (fun t ↦ v < t ∧ t ≤ b) ⊆ Tab.erase v := by
          intro t ht
          simp only [mem_filter, mem_erase, Tab] at ht ⊢
          exact ⟨ne_of_gt ht.2.1, ht.1, lt_trans hav ht.2.1, ht.2.2⟩
        have hle := card_le_card hsub
        rw [card_erase_of_mem hv_mem] at hle
        omega
      obtain ⟨L₂, hL₂_val, hL₂_len, hL₂_cov⟩ := ih v b hvb hcard_right
      set Sleft : Finset ℝ :=
        (insert a (Tab.filter fun t ↦ t < v)).filter fun t ↦ M v - C * v ≤ M t - C * t
      by_cases hSleft : Sleft.Nonempty
      · set ti : ℝ := Sleft.max' hSleft
        have hti_Sleft : ti ∈ Sleft := Sleft.max'_mem hSleft
        have hti_ins : ti ∈ insert a (Tab.filter fun t ↦ t < v) := (mem_filter.mp hti_Sleft).1
        have hti_ge_a : a ≤ ti := by
          rcases mem_insert.mp hti_ins with hti_a | hti_f
          · rw [hti_a]
          · exact ((mem_filter.mp (mem_filter.mp hti_f).1).2.1).le
        have hti_lt_v : ti < v := by
          rcases mem_insert.mp hti_ins with hti_a | hti_f
          · rw [hti_a]; exact hav
          · exact (mem_filter.mp hti_f).2
        have hti_cond : M v - C * v ≤ M ti - C * ti := (mem_filter.mp hti_Sleft).2
        have hcard_left : #(T.filter fun t ↦ a < t ∧ t ≤ ti) ≤ n := by
          have hsub : T.filter (fun t ↦ a < t ∧ t ≤ ti) ⊆ Tab.erase v := by
            intro t ht
            simp only [mem_filter, mem_erase, Tab] at ht ⊢
            exact ⟨ne_of_lt (lt_of_le_of_lt ht.2.2 hti_lt_v), ht.1, ht.2.1,
              ht.2.2.trans (hti_lt_v.le.trans hvb)⟩
          have hle := card_le_card hsub
          rw [card_erase_of_mem hv_mem] at hle
          omega
        obtain ⟨L₁, hL₁_val, hL₁_len, hL₁_cov⟩ := ih a ti hti_ge_a hcard_left
        set u : ℝ := v - (M v - M ti) / C
        have hvu_eq : (v - u) * C = M v - M ti := by
          dsimp [u]
          field_simp
          ring
        have hti_le_u : ti ≤ u := by
          have hC_mul : M v - M ti ≤ (v - ti) * C := by linarith
          have hdiv : (M v - M ti) / C ≤ v - ti := (div_le_iff₀ hC).mpr hC_mul
          dsimp [u]
          linarith
        have hu_le_v : u ≤ v := by
          have hmono := hM_mono hti_lt_v.le
          have hdiv : 0 ≤ (M v - M ti) / C := div_nonneg (by linarith) hC.le
          dsimp [u]
          linarith
        have hno_ti_u : ∀ t ∈ T, ¬ (ti < t ∧ t < u) := by
          intro t ht ⟨ht1, ht2⟩
          have ht_Tab : t ∈ Tab :=
            mem_filter.mpr ⟨ht, lt_of_le_of_lt hti_ge_a ht1, (ht2.trans_le hu_le_v).le.trans hvb⟩
          have ht_not_Sleft : t ∉ Sleft := fun hm ↦ by
            have := Sleft.le_max' t hm
            linarith
          have ht_lt : M t - C * t < M v - C * v := by
            by_contra hge
            push Not at hge
            apply ht_not_Sleft
            exact mem_filter.mpr ⟨mem_insert_of_mem
              (mem_filter.mpr ⟨ht_Tab, ht2.trans_le hu_le_v⟩), hge⟩
          have hMt : M ti ≤ M t := hM_mono ht1.le
          nlinarith
        have hmid_eq : ∀ x ∈ Set.Ico ti u, M x = M ti := by
          intro x hx
          exact (hM_const ti x hx.1 fun t ht ⟨ht1, ht2⟩ ↦
            hno_ti_u t ht ⟨ht1, lt_of_le_of_lt ht2 hx.2⟩).symm
        have hmid_safe : ∀ ρ ∈ Set.Ico ti u, ∀ y ∈ Set.Ioc ρ b, M y - M ρ ≤ C * (y - ρ) := by
          intro ρ hρ y hy
          have hMρ : M ρ = M ti := hmid_eq ρ hρ
          have hρ_gt : M v - C * v < M ρ - C * ρ := by
            rw [hMρ]
            have : C * ρ < C * u := mul_lt_mul_of_pos_left hρ.2 hC
            nlinarith
          by_cases hyv : v ≤ y
          · have hA := hfactA y ⟨hyv, hy.2⟩
            linarith
          · push Not at hyv
            set Sy : Finset ℝ := insert ti (Tab.filter fun t ↦ ti < t ∧ t ≤ y)
            have hti_Sy : ti ∈ Sy := mem_insert_self ti _
            set tstar : ℝ := Sy.max' ⟨ti, hti_Sy⟩
            have htstar_Sy : tstar ∈ Sy := Sy.max'_mem ⟨ti, hti_Sy⟩
            have htstar_le_y : tstar ≤ y := by
              rcases mem_insert.mp htstar_Sy with h | ht_f
              · rw [h]; linarith [hρ.1, hy.1]
              · exact (mem_filter.mp ht_f).2.2
            have hno_y : ∀ t ∈ T, ¬ (tstar < t ∧ t ≤ y) := by
              intro t ht ⟨ht1, ht2⟩
              have hti_le_tstar : ti ≤ tstar := Sy.le_max' ti hti_Sy
              have ht_Tab : t ∈ Tab := mem_filter.mpr
                ⟨ht, lt_of_le_of_lt hti_ge_a (lt_of_le_of_lt hti_le_tstar ht1), hy.2.trans' ht2⟩
              have ht_Sy : t ∈ Sy := mem_insert_of_mem
                (mem_filter.mpr ⟨ht_Tab, lt_of_le_of_lt hti_le_tstar ht1, ht2⟩)
              have := Sy.le_max' t ht_Sy
              linarith
            have heq_y := hM_const tstar y htstar_le_y hno_y
            rcases eq_or_lt_of_le (Sy.le_max' ti hti_Sy) with heq_ti | hlt_ti
            · change ti = tstar at heq_ti
              have heq_M : M y = M ρ := by rw [← heq_y, ← heq_ti, hMρ]
              nlinarith [hy.1]
            · have htstar_Tab : tstar ∈ Tab := by
                rcases mem_insert.mp htstar_Sy with h | ht_f
                · linarith
                · exact (mem_filter.mp ht_f).1
              have htstar_not : tstar ∉ Sleft := fun hm ↦ by
                have := Sleft.le_max' tstar hm
                linarith
              have htstar_lt : M tstar - C * tstar < M v - C * v := by
                by_contra hge
                push Not at hge
                apply htstar_not
                exact mem_filter.mpr ⟨mem_insert_of_mem
                  (mem_filter.mpr ⟨htstar_Tab, htstar_le_y.trans_lt hyv⟩), hge⟩
              nlinarith
        refine ⟨(u, v) :: (L₁ ++ L₂), ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hu_le_v
          · rcases List.mem_append.mp hp' with hp1 | hp2
            · exact hL₁_val p hp1
            · exact hL₂_val p hp2
        · simp only [List.map_cons, List.map_append, List.sum_cons, List.sum_append]
          nlinarith
        · rintro ρ hρ ⟨y, hy, hgt⟩
          by_cases hv_lt : v < ρ
          · obtain ⟨p, hp, hρp⟩ := hL₂_cov ρ ⟨hv_lt.le, hρ.2⟩ ⟨y, hy, hgt⟩
            exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_right _ hp), hρp⟩
          · push Not at hv_lt
            by_cases hu_le : u ≤ ρ
            · exact ⟨(u, v), List.mem_cons_self, hu_le, hv_lt⟩
            · push Not at hu_le
              by_cases hti_le : ti ≤ ρ
              · exact False.elim ((not_lt_of_ge (hmid_safe ρ ⟨hti_le, hu_le⟩ y hy)) hgt)
              · push Not at hti_le
                have hleft_witness : ∃ y' ∈ Set.Ioc ρ ti, M y' - M ρ > C * (y' - ρ) := by
                  by_cases hy_le : y ≤ ti
                  · exact ⟨y, ⟨hy.1, hy_le⟩, hgt⟩
                  · push Not at hy_le
                    have hMy_le : M y - C * y ≤ M ti - C * ti := by
                      by_cases hyv : v ≤ y
                      · exact (hfactA y ⟨hyv, hy.2⟩).trans hti_cond
                      · push Not at hyv
                        set Sy : Finset ℝ := insert ti (Tab.filter fun t ↦ ti < t ∧ t ≤ y)
                        have hti_Sy : ti ∈ Sy := mem_insert_self ti _
                        set tstar : ℝ := Sy.max' ⟨ti, hti_Sy⟩
                        have htstar_Sy : tstar ∈ Sy := Sy.max'_mem ⟨ti, hti_Sy⟩
                        have htstar_le_y : tstar ≤ y := by
                          rcases mem_insert.mp htstar_Sy with h | ht_f
                          · rw [h]; exact hy_le.le
                          · exact (mem_filter.mp ht_f).2.2
                        have hno_y : ∀ t ∈ T, ¬ (tstar < t ∧ t ≤ y) := by
                          intro t ht ⟨ht1, ht2⟩
                          have hti_le_tstar : ti ≤ tstar := Sy.le_max' ti hti_Sy
                          have ht_Tab : t ∈ Tab := mem_filter.mpr
                            ⟨ht, lt_of_le_of_lt hti_ge_a (lt_of_le_of_lt hti_le_tstar ht1),
                              hy.2.trans' ht2⟩
                          have ht_Sy : t ∈ Sy := mem_insert_of_mem
                            (mem_filter.mpr ⟨ht_Tab, lt_of_le_of_lt hti_le_tstar ht1, ht2⟩)
                          have := Sy.le_max' t ht_Sy
                          linarith
                        have heq_y := hM_const tstar y htstar_le_y hno_y
                        rcases eq_or_lt_of_le (Sy.le_max' ti hti_Sy) with heq_ti | hlt_ti
                        · change ti = tstar at heq_ti
                          rw [← heq_y, ← heq_ti]
                          nlinarith [hy_le]
                        · have htstar_Tab : tstar ∈ Tab := by
                            rcases mem_insert.mp htstar_Sy with h | ht_f
                            · linarith
                            · exact (mem_filter.mp ht_f).1
                          have htstar_not : tstar ∉ Sleft := fun hm ↦ by
                            have := Sleft.le_max' tstar hm
                            linarith
                          have htstar_lt : M tstar - C * tstar < M v - C * v := by
                            by_contra hge
                            push Not at hge
                            apply htstar_not
                            exact mem_filter.mpr ⟨mem_insert_of_mem
                              (mem_filter.mpr ⟨htstar_Tab, htstar_le_y.trans_lt hyv⟩), hge⟩
                          nlinarith
                    exact ⟨ti, ⟨hti_le, le_rfl⟩, by linarith⟩
                obtain ⟨p, hp, hρp⟩ := hL₁_cov ρ ⟨hρ.1, hti_le.le⟩ hleft_witness
                exact ⟨p, List.mem_cons_of_mem _ (List.mem_append_left _ hp), hρp⟩
      · have ha_not : a ∉ Sleft := by
          rw [Finset.not_nonempty_iff_eq_empty] at hSleft
          rw [hSleft]
          simp
        have ha_lt : M a - C * a < M v - C * v := by
          by_contra hge
          push Not at hge
          apply ha_not
          exact mem_filter.mpr ⟨mem_insert_self a _, hge⟩
        refine ⟨(a, v) :: L₂, ?_, ?_, ?_⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp'
          · exact hav.le
          · exact hL₂_val p hp'
        · simp only [List.map_cons, List.sum_cons]
          nlinarith
        · rintro ρ hρ ⟨y, hy, hgt⟩
          by_cases hv_lt : v < ρ
          · obtain ⟨p, hp, hρp⟩ := hL₂_cov ρ ⟨hv_lt.le, hρ.2⟩ ⟨y, hy, hgt⟩
            exact ⟨p, List.mem_cons_of_mem _ hp, hρp⟩
          · push Not at hv_lt
            exact ⟨(a, v), List.mem_cons_self, hρ.1, hv_lt⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hTab
      refine ⟨[], by simp, by simp [hM_mono hab], ?_⟩
      rintro ρ hρ ⟨y, hy, hgt⟩
      have hno : ∀ t ∈ T, ¬ (ρ < t ∧ t ≤ y) := by
        intro t ht hty
        have ht_mem : t ∈ Tab :=
          mem_filter.mpr ⟨ht, lt_of_le_of_lt hρ.1 hty.1, hty.2.trans hy.2⟩
        rw [hTab] at ht_mem
        simp at ht_mem
      have heq := hM_const ρ y hy.1.le hno
      nlinarith [hy.1]

private lemma sunrise_cover (M : ℝ → ℝ) (T : Finset ℝ) (C a b : ℝ)
    (hM_mono : Monotone M)
    (hM_const : ∀ x y, x ≤ y → (∀ t ∈ T, ¬ (x < t ∧ t ≤ y)) → M x = M y)
    (hC : 0 < C) (hab : a ≤ b) :
    ∃ L : List (ℝ × ℝ), (∀ p ∈ L, p.1 ≤ p.2) ∧
      (L.map fun p ↦ p.2 - p.1).sum * C ≤ M b - M a ∧
      ∀ ρ ∈ Set.Icc a b, (∃ y ∈ Set.Ioc ρ b, M y - M ρ > C * (y - ρ)) →
        ∃ p ∈ L, ρ ∈ Set.Icc p.1 p.2 :=
  sunrise_cover_aux M T C hM_mono hM_const hC _ a b hab le_rfl

private lemma exp_half_le_one_add {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    Real.exp (u / 2) ≤ 1 + u := by
  have hpos : 0 < 1 - u / 2 := by linarith
  have hneg : 1 - u / 2 ≤ Real.exp (-(u / 2)) := by
    have h := Real.add_one_le_exp (-(u / 2))
    linarith
  rw [Real.exp_neg] at hneg
  have hexp_le : Real.exp (u / 2) ≤ (1 - u / 2)⁻¹ := by
    rw [← inv_inv (Real.exp (u / 2))]
    exact inv_anti₀ hpos hneg
  have hinv_le : (1 - u / 2)⁻¹ ≤ 1 + u := by
    rw [inv_le_iff_one_le_mul₀' hpos]
    have hsq : 0 ≤ u * (1 - u) / 2 := by nlinarith
    linarith
  exact hexp_le.trans hinv_le

namespace BohrSpec

variable {G : Type*} [AddCommGroup G]

/-! ### Bourgain's Regular Dilation Lemma -/

/-- **Bourgain's regular dilation lemma**: every Bohr specification `B` on a finite abelian group
`G` admits a dilation factor `ρ ∈ [1 / 2, 1]` such that `B.dilate ρ` is regular. -/
theorem exists_regular_dilate [Fintype G] (B : BohrSpec G) :
    ∃ ρ ∈ Set.Icc (1 / 2 : ℝ) 1, (B.dilate ρ).IsRegular := by
  classical
  let τ : G → ℝ := fun g ↦
    B.freq.sup' B.freq_nonempty fun ψ ↦
      if B.width ψ = 0 then (if ψ g = 1 then 0 else 2) else ‖ψ g - 1‖ / B.width ψ
  have hτ_zero : τ 0 = 0 := by
    simp [τ]
  have hdil_eq : ∀ {x : ℝ}, 0 ≤ x → x < 2 →
      (B.dilate x).toFinset = Finset.univ.filter fun g : G ↦ τ g ≤ x := by
    intro x hx0 hx2
    ext g
    simp only [mem_toFinset_iff, dilate_freq, dilate_width_of_nonneg B hx0, mem_filter,
      mem_univ, true_and, τ, sup'_le_iff]
    refine forall₂_congr fun ψ _ ↦ ?_
    by_cases hw0 : B.width ψ = 0
    · simp only [hw0, mul_zero, norm_le_zero_iff, sub_eq_zero, ↓reduceIte]
      split_ifs with h1
      · simp [hx0, h1]
      · simp [not_le.mpr hx2, h1]
    · have hwpos : 0 < B.width ψ := lt_of_le_of_ne (B.width_nonneg ψ) (Ne.symm hw0)
      simp only [hw0, ↓reduceIte, div_le_iff₀ hwpos]
  let T : Finset ℝ := Finset.univ.image τ
  let M₁ : ℝ → ℝ := fun x ↦
    Real.log (max 1 (#(Finset.univ.filter fun g : G ↦ τ g ≤ x)) : ℝ)
  let M₂ : ℝ → ℝ := fun u ↦
    -Real.log (max 1 (#(Finset.univ.filter fun g : G ↦ τ g < -u)) : ℝ)
  have hM₁_eq : ∀ {x : ℝ}, 0 ≤ x → x < 2 → M₁ x = Real.log (#(B.dilate x).toFinset : ℝ) := by
    intro x hx0 hx2
    rw [hdil_eq hx0 hx2]
    have hpos : (1 : ℝ) ≤ #(Finset.univ.filter fun g : G ↦ τ g ≤ x) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ 0, by simpa [hτ_zero]⟩⟩
    dsimp [M₁]
    rw [max_eq_right hpos]
  have hM₁_mono : Monotone M₁ := by
    intro x y hxy
    apply Real.log_le_log (by positivity)
    refine max_le_max le_rfl ?_
    exact_mod_cast card_le_card fun g hg ↦ by
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      exact hg.trans hxy
  have hM₁_const : ∀ x y, x ≤ y → (∀ t ∈ T, ¬ (x < t ∧ t ≤ y)) → M₁ x = M₁ y := by
    intro x y hxy hno
    have hfilt : (Finset.univ.filter fun g : G ↦ τ g ≤ x) =
        Finset.univ.filter fun g : G ↦ τ g ≤ y := by
      ext g
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h ↦ h.trans hxy, fun h ↦ ?_⟩
      by_contra hgt
      push Not at hgt
      exact hno (τ g) (mem_image_of_mem _ (mem_univ g)) ⟨hgt, h⟩
    dsimp [M₁]
    rw [hfilt]
  have hM₂_mono : Monotone M₂ := by
    intro u v huv
    rw [neg_le_neg_iff]
    apply Real.log_le_log (by positivity)
    refine max_le_max le_rfl ?_
    exact_mod_cast card_le_card fun g hg ↦ by
      simp only [mem_filter, mem_univ, true_and] at hg ⊢
      linarith
  have hM₂_const : ∀ u v, u ≤ v → (∀ t' ∈ T.image Neg.neg, ¬ (u < t' ∧ t' ≤ v)) →
      M₂ u = M₂ v := by
    intro u v huv hno
    have hfilt : (Finset.univ.filter fun g : G ↦ τ g < -v) =
        Finset.univ.filter fun g : G ↦ τ g < -u := by
      ext g
      simp only [mem_filter, mem_univ, true_and]
      refine ⟨fun h ↦ lt_of_lt_of_le h (neg_le_neg huv), fun h ↦ ?_⟩
      by_contra hge
      push Not at hge
      have hmem : -τ g ∈ T.image Neg.neg := mem_image_of_mem _ (mem_image_of_mem _ (mem_univ g))
      exact hno (-τ g) hmem ⟨by linarith, by linarith⟩
    dsimp [M₂]
    rw [hfilt]
  set r : ℕ := B.rank
  set C : ℝ := 50 * (r : ℝ)
  have hCpos : 0 < C := by
    have : (0 : ℝ) < r := Nat.cast_pos.mpr B.rank_pos
    positivity
  have hhalf_bound : M₁ 1 - M₁ (1 / 2) ≤ 3 * (r : ℝ) * Real.log 2 := by
    rw [hM₁_eq (by norm_num) (by norm_num), hM₁_eq (by norm_num) (by norm_num), dilate_one]
    have h8 := B.card_le_eight_pow_mul_card_dilate_half
    have hlog_le : Real.log (#B.toFinset : ℝ) ≤
        Real.log ((8 : ℝ) ^ r * #(B.dilate (1 / 2)).toFinset) :=
      Real.log_le_log (Nat.cast_pos.mpr B.card_toFinset_pos) h8
    rw [Real.log_mul (by positivity) (Nat.cast_pos.mpr (B.dilate (1 / 2)).card_toFinset_pos).ne',
      Real.log_pow, show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at hlog_le
    linarith
  have hM₂_bound : M₂ (-9 / 16) - M₂ (-1) ≤ 3 * (r : ℝ) * Real.log 2 := by
    have h1_pos : (1 : ℝ) ≤ #(Finset.univ.filter fun g : G ↦ τ g < 1) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ 0, by rw [hτ_zero]; norm_num⟩⟩
    have h9_pos : (1 : ℝ) ≤ #(Finset.univ.filter fun g : G ↦ τ g < 9 / 16) := by
      exact_mod_cast Finset.card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ 0, by rw [hτ_zero]; norm_num⟩⟩
    have hsub1 : (Finset.univ.filter fun g : G ↦ τ g < 1) ⊆ (B.dilate 1).toFinset := by
      rw [hdil_eq (by norm_num) (by norm_num)]
      exact fun g hg ↦ mem_filter.mpr ⟨mem_univ g, (mem_filter.mp hg).2.le⟩
    have hsub2 : (B.dilate (1 / 2)).toFinset ⊆ Finset.univ.filter fun g : G ↦ τ g < 9 / 16 := by
      rw [hdil_eq (by norm_num) (by norm_num)]
      intro g hg
      exact mem_filter.mpr ⟨mem_univ g, lt_of_le_of_lt (mem_filter.mp hg).2 (by norm_num)⟩
    have hle1 : Real.log (max 1 (#(Finset.univ.filter fun g : G ↦ τ g < 1)) : ℝ) ≤ M₁ 1 := by
      rw [max_eq_right h1_pos, hM₁_eq (by norm_num) (by norm_num)]
      exact Real.log_le_log (by positivity) (Nat.cast_le.mpr (card_le_card hsub1))
    have hle2 : M₁ (1 / 2) ≤
        Real.log (max 1 (#(Finset.univ.filter fun g : G ↦ τ g < 9 / 16)) : ℝ) := by
      rw [max_eq_right h9_pos, hM₁_eq (by norm_num) (by norm_num)]
      exact Real.log_le_log (Nat.cast_pos.mpr (B.dilate (1 / 2)).card_toFinset_pos)
        (Nat.cast_le.mpr (card_le_card hsub2))
    dsimp [M₂]
    norm_num at hle1 hle2 ⊢
    linarith
  obtain ⟨L₁, hL₁_val, hL₁_len, hL₁_cov⟩ :=
    sunrise_cover M₁ T C (9 / 16) 1 hM₁_mono hM₁_const hCpos (by norm_num)
  obtain ⟨L₂', hL₂'_val, hL₂'_len, hL₂'_cov⟩ :=
    sunrise_cover M₂ (T.image Neg.neg) C (-1) (-9 / 16) hM₂_mono hM₂_const hCpos (by norm_num)
  let L₂ : List (ℝ × ℝ) := L₂'.map fun p ↦ (-p.2, -p.1)
  let L₀ : List (ℝ × ℝ) := T.toList.map fun t ↦ (t, t)
  let L : List (ℝ × ℝ) := L₀ ++ L₁ ++ L₂
  have hL_val : ∀ p ∈ L, p.1 ≤ p.2 := by
    intro p hp
    rcases List.mem_append.mp hp with hp01 | hp2
    · rcases List.mem_append.mp hp01 with hp0 | hp1
      · obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp0
        exact le_rfl
      · exact hL₁_val p hp1
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp2
      exact neg_le_neg (hL₂'_val q hq)
  have hL₀_sum : (L₀.map fun p ↦ p.2 - p.1).sum = 0 := by
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hp
    ring
  have hL₂_sum : (L₂.map fun p ↦ p.2 - p.1).sum = (L₂'.map fun p ↦ p.2 - p.1).sum := by
    dsimp [L₂]
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun p _ ↦ ?_
    dsimp [Function.comp]
    ring
  have hM₁_9_1 : M₁ 1 - M₁ (9 / 16) ≤ 3 * (r : ℝ) * Real.log 2 := by
    have := hM₁_mono (by norm_num : (1 / 2 : ℝ) ≤ 9 / 16)
    linarith
  have hlog2_lt : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.exp_one_gt_d9]
  have hL_len : (L.map fun p ↦ p.2 - p.1).sum < 7 / 8 - 5 / 8 := by
    have hsum1 : (L₁.map fun p ↦ p.2 - p.1).sum ≤ 3 * Real.log 2 / 50 := by
      have h1 : (L₁.map fun p ↦ p.2 - p.1).sum * C ≤ 3 * (r : ℝ) * Real.log 2 :=
        hL₁_len.trans hM₁_9_1
      have h2 : (L₁.map fun p ↦ p.2 - p.1).sum * (50 * (r : ℝ)) ≤
          (3 * Real.log 2 / 50) * (50 * (r : ℝ)) := by
        calc
          (L₁.map fun p ↦ p.2 - p.1).sum * (50 * (r : ℝ))
            ≤ 3 * (r : ℝ) * Real.log 2 := h1
          _ = (3 * Real.log 2 / 50) * (50 * (r : ℝ)) := by ring
      exact le_of_mul_le_mul_right h2 hCpos
    have hsum2 : (L₂.map fun p ↦ p.2 - p.1).sum ≤ 3 * Real.log 2 / 50 := by
      rw [hL₂_sum]
      have h1 : (L₂'.map fun p ↦ p.2 - p.1).sum * C ≤ 3 * (r : ℝ) * Real.log 2 :=
        hL₂'_len.trans hM₂_bound
      have h2 : (L₂'.map fun p ↦ p.2 - p.1).sum * (50 * (r : ℝ)) ≤
          (3 * Real.log 2 / 50) * (50 * (r : ℝ)) := by
        calc
          (L₂'.map fun p ↦ p.2 - p.1).sum * (50 * (r : ℝ))
            ≤ 3 * (r : ℝ) * Real.log 2 := h1
          _ = (3 * Real.log 2 / 50) * (50 * (r : ℝ)) := by ring
      exact le_of_mul_le_mul_right h2 hCpos
    simp only [L, List.map_append, List.sum_append, hL₀_sum, zero_add]
    linarith
  have hnot_cov : ¬ (∀ ρ ∈ Set.Ioc (5 / 8 : ℝ) (7 / 8), ∃ p ∈ L, ρ ∈ Set.Icc p.1 p.2) := by
    intro hcov
    have := interval_cover_length_ge L.length L (5 / 8) (7 / 8) le_rfl (by norm_num) hL_val hcov
    linarith
  push Not at hnot_cov
  obtain ⟨ρ, hρ_Ioc, hρ_not⟩ := hnot_cov
  have hρ_Icc : ρ ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith [hρ_Ioc.1], by linarith [hρ_Ioc.2]⟩
  refine ⟨ρ, hρ_Icc, ?_⟩
  intro κ hκ0 hκ1
  rcases eq_or_lt_of_le hκ0 with rfl | hκpos
  · simp only [add_zero, sub_zero, dilate_one, mul_zero, zero_mul, one_mul]
    exact ⟨le_rfl, le_rfl⟩
  have hr_eq : (B.dilate ρ).rank = r := rfl
  rw [hr_eq] at hκ1
  have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr B.rank_pos
  have hκ_le : κ ≤ 1 / 100 := by
    have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast B.rank_pos
    exact hκ1.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
  have hρ0 : 0 ≤ ρ := by linarith [hρ_Ioc.1]
  have hρ_not_L₁ : ¬ (∃ p ∈ L₁, ρ ∈ Set.Icc p.1 p.2) := fun ⟨p, hp, hmem⟩ ↦
    hρ_not p (List.mem_append_left _ (List.mem_append_right _ hp)) hmem
  have hρ_not_L₂ : ¬ (∃ p ∈ L₂, ρ ∈ Set.Icc p.1 p.2) := fun ⟨p, hp, hmem⟩ ↦
    hρ_not p (List.mem_append_right _ hp) hmem
  have hρ_not_T : ρ ∉ T := by
    intro hT
    apply hρ_not (ρ, ρ) (List.mem_append_left _ (List.mem_append_left _
      (List.mem_map.mpr ⟨ρ, mem_toList.mpr hT, rfl⟩)))
    exact ⟨le_rfl, le_rfl⟩
  set y : ℝ := ρ * (1 + κ)
  have hy_gt : ρ < y := by nlinarith [hρ_Ioc.1]
  have hy_le : y ≤ 1 := by nlinarith [hρ_Ioc.2]
  have hupper_log : M₁ y - M₁ ρ ≤ C * (y - ρ) := by
    by_contra hgt
    push Not at hgt
    exact hρ_not_L₁ (hL₁_cov ρ ⟨by linarith [hρ_Ioc.1], by linarith [hρ_Ioc.2]⟩
      ⟨y, ⟨hy_gt, hy_le⟩, hgt⟩)
  have hupper_u : 0 ≤ 100 * κ * (r : ℝ) ∧ 100 * κ * (r : ℝ) ≤ 1 := by
    have h : κ * (100 * (r : ℝ)) ≤ 1 := (le_div_iff₀ (mul_pos (by norm_num) hrpos)).mp hκ1
    exact ⟨by positivity, by linarith⟩
  have hupper_diff : C * (y - ρ) ≤ (100 * κ * (r : ℝ)) / 2 := by
    have hy_sub : y - ρ = ρ * κ := by dsimp [y]; ring
    rw [hy_sub]
    have hρ_le_1 : ρ ≤ 1 := by linarith [hρ_Ioc.2]
    calc
      C * (ρ * κ) = 50 * (r : ℝ) * (ρ * κ) := rfl
      _ ≤ 50 * (r : ℝ) * (1 * κ) := by gcongr
      _ = (100 * κ * (r : ℝ)) / 2 := by ring
  have hupper_card : (#((B.dilate ρ).dilate (1 + κ)).toFinset : ℝ) ≤
      (1 + 100 * κ * (B.dilate ρ).rank) * #(B.dilate ρ).toFinset := by
    rw [B.dilate_dilate hρ0 (1 + κ), hr_eq]
    have hcard_pos : (0 : ℝ) < #(B.dilate ρ).toFinset :=
      Nat.cast_pos.mpr (B.dilate ρ).card_toFinset_pos
    have hy_pos : (0 : ℝ) < #(B.dilate y).toFinset :=
      Nat.cast_pos.mpr (B.dilate y).card_toFinset_pos
    have hlog_sub : Real.log (#(B.dilate y).toFinset : ℝ) -
        Real.log (#(B.dilate ρ).toFinset : ℝ) ≤ (100 * κ * (r : ℝ)) / 2 := by
      rw [← hM₁_eq (by linarith [hρ_Ioc.1]) (by linarith [hy_le]),
        ← hM₁_eq hρ0 (by linarith [hρ_Ioc.2])]
      exact hupper_log.trans hupper_diff
    rw [← Real.log_div hy_pos.ne' hcard_pos.ne', Real.log_le_iff_le_exp (div_pos hy_pos hcard_pos)]
      at hlog_sub
    have hexp := hlog_sub.trans (exp_half_le_one_add hupper_u.1 hupper_u.2)
    rwa [div_le_iff₀ hcard_pos] at hexp
  set x : ℝ := ρ * (1 - κ)
  have hx_ge : 9 / 16 ≤ x := by nlinarith [hρ_Ioc.1]
  have hx_lt : x < ρ := by nlinarith [hρ_Ioc.1]
  have hlower_log : M₁ ρ - M₁ x ≤ C * (ρ - x) := by
    by_contra hgt
    push Not at hgt
    have hM₁_ρ : M₁ ρ = -M₂ (-ρ) := by
      have hfilt : (Finset.univ.filter fun g : G ↦ τ g ≤ ρ) =
          Finset.univ.filter fun g : G ↦ τ g < ρ := by
        ext g
        simp only [mem_filter, mem_univ, true_and]
        refine ⟨fun h ↦ lt_of_le_of_ne h fun heq ↦ hρ_not_T ?_, fun h ↦ h.le⟩
        exact heq ▸ mem_image_of_mem _ (mem_univ g)
      dsimp [M₁, M₂]
      rw [neg_neg, neg_neg, hfilt]
    have hM₁_x : -M₂ (-x) ≤ M₁ x := by
      have hsub : (Finset.univ.filter fun g : G ↦ τ g < x) ⊆
          Finset.univ.filter fun g : G ↦ τ g ≤ x := fun g hg ↦
        mem_filter.mpr ⟨mem_univ g, (mem_filter.mp hg).2.le⟩
      dsimp [M₁, M₂]
      rw [neg_neg, neg_neg]
      exact Real.log_le_log (by positivity)
        (max_le_max le_rfl (Nat.cast_le.mpr (card_le_card hsub)))
    have hM₂_gt : M₂ (-x) - M₂ (-ρ) > C * (-x - (-ρ)) := by linarith
    obtain ⟨q, hq, hmem_q⟩ := hL₂'_cov (-ρ) ⟨by linarith [hρ_Ioc.2], by linarith [hρ_Ioc.1]⟩
      ⟨-x, ⟨by linarith, by linarith⟩, hM₂_gt⟩
    apply hρ_not_L₂
    refine ⟨(-q.2, -q.1), List.mem_map.mpr ⟨q, hq, rfl⟩, ?_, ?_⟩ <;> linarith [hmem_q.1, hmem_q.2]
  have hlower_diff : C * (ρ - x) ≤ (100 * κ * (r : ℝ)) / 2 := by
    have hx_sub : ρ - x = ρ * κ := by dsimp [x]; ring
    rw [hx_sub]
    have hρ_le_1 : ρ ≤ 1 := by linarith [hρ_Ioc.2]
    calc
      C * (ρ * κ) = 50 * (r : ℝ) * (ρ * κ) := rfl
      _ ≤ 50 * (r : ℝ) * (1 * κ) := by gcongr
      _ = (100 * κ * (r : ℝ)) / 2 := by ring
  have hlower_card : (1 - 100 * κ * (B.dilate ρ).rank) * #(B.dilate ρ).toFinset ≤
      #((B.dilate ρ).dilate (1 - κ)).toFinset := by
    rw [B.dilate_dilate hρ0 (1 - κ), hr_eq]
    have hcard_pos : (0 : ℝ) < #(B.dilate ρ).toFinset :=
      Nat.cast_pos.mpr (B.dilate ρ).card_toFinset_pos
    have hx_pos : (0 : ℝ) < #(B.dilate x).toFinset :=
      Nat.cast_pos.mpr (B.dilate x).card_toFinset_pos
    have hlog_sub : Real.log (#(B.dilate ρ).toFinset : ℝ) -
        Real.log (#(B.dilate x).toFinset : ℝ) ≤ (100 * κ * (r : ℝ)) / 2 := by
      rw [← hM₁_eq hρ0 (by linarith [hρ_Ioc.2]),
        ← hM₁_eq (by linarith) (by linarith [hρ_Ioc.2])]
      exact hlower_log.trans hlower_diff
    rw [← Real.log_div hcard_pos.ne' hx_pos.ne', Real.log_le_iff_le_exp (div_pos hcard_pos hx_pos)]
      at hlog_sub
    have hdiv_le : (#(B.dilate ρ).toFinset : ℝ) ≤
        Real.exp ((100 * κ * (r : ℝ)) / 2) * #(B.dilate x).toFinset :=
      (div_le_iff₀ hx_pos).mp hlog_sub
    have hexp_mul : Real.exp (-((100 * κ * (r : ℝ)) / 2)) * #(B.dilate ρ).toFinset ≤
        #(B.dilate x).toFinset := by
      have := mul_le_mul_of_nonneg_left hdiv_le (Real.exp_pos (-((100 * κ * (r : ℝ)) / 2))).le
      rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
      exact this
    have hlin_le : 1 - 100 * κ * (r : ℝ) ≤ Real.exp (-((100 * κ * (r : ℝ)) / 2)) := by
      have hadd := Real.add_one_le_exp (-((100 * κ * (r : ℝ)) / 2))
      linarith [show 0 ≤ 100 * κ * (r : ℝ) from by positivity]
    calc
      (1 - 100 * κ * (r : ℝ)) * #(B.dilate ρ).toFinset
        ≤ Real.exp (-((100 * κ * (r : ℝ)) / 2)) * #(B.dilate ρ).toFinset :=
          mul_le_mul_of_nonneg_right hlin_le hcard_pos.le
      _ ≤ #(B.dilate x).toFinset := hexp_mul
  exact ⟨hupper_card, hlower_card⟩

end BohrSpec

end AddChar
