module

public import PaperLib.Combinatorics.Additive.SubproductStabilizer
public import Mathlib.Algebra.Module.Torsion.Basic

import PaperLib.Combinatorics.Additive.EllipticPairSum
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Restricted `k`-Subset Sums in Finite Abelian Groups under Elliptic Bounds

This module proves the finite abelian group `k`-subset-sum theorem underlying Munuera's bound on
elliptic MDS Goppa codes (`PaperLib.AddCommGroup.subsumSet_eq_univ_of_ellipticBound`): if `A` is a
finite abelian group of order `N ≤ q + 1 + Nat.sqrt (4 * q)` with `|A[2]| ≤ 4` (and `|A[2]| ≤ 2`
when `2 ∣ q`), and `S ⊆ A` has cardinality `n > q + 1`, then for every `2 ≤ k ≤ n - 2` satisfying
`k ≤ q - 1` and `n - k ≤ q - 1`, the restricted `k`-fold subset sum `S.val.subsumSet k` covers all
of `A`, except in the single sporadic configuration `q = 4`, `n = 6`, `k = 3`, `N = 9`.

## Main declarations

* `PaperLib.AddCommGroup.subsumSet_eq_univ_of_ellipticBound`: surjectivity of `S.val.subsumSet k`
  onto a finite abelian group satisfying the Hasse–Weil–Serre and `2`-torsion bounds, with the sole
  exception `(q, n, k, N) = (4, 6, 3, 9)`.

## References

* Shu Liu, Liming Ma, Ting-Yi Wu, Chaoping Xing, *A new construction of nonlinear codes via
  algebraic function fields*, arXiv:2208.14569 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

namespace PaperLib.AddCommGroup

section SubsetSumCases

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

private lemma natCard_torsionBy_two_eq_one_or_two_or_four (G : Type*) [AddCommGroup G] [Finite G]
    (ht₂ : Nat.card (AddSubgroup.torsionBy G (2 : ℤ)) ≤ 4) :
    Nat.card (AddSubgroup.torsionBy G (2 : ℤ)) = 1 ∨
      Nat.card (AddSubgroup.torsionBy G (2 : ℤ)) = 2 ∨
      Nat.card (AddSubgroup.torsionBy G (2 : ℤ)) = 4 := by
  obtain ⟨k, hk⟩ := exists_pow_two_natCard_torsionBy_two G
  rw [hk] at ht₂ ⊢
  have hk2 : k ≤ 2 := by
    by_contra hgt
    have h3 : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  interval_cases k <;> simp

private lemma subsumSet_eight_univ_four
    (hN : Fintype.card A = 8)
    (ht₂ : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ 4) :
    (Finset.univ : Finset A).val.subsumSet 4 = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun g₀ ↦ ?_
  have h0_card : 2 ≤ (pairSet (Finset.univ : Finset A) 0).card := by
    have hb := (card_pairSet_bounds (U := (Finset.univ : Finset A)) (c := 0) ht₂).2.1
    rw [Finset.card_univ, hN] at hb; omega
  by_cases hg0 : g₀ = 0
  · subst hg0
    obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp
      (by omega : 1 < (pairSet (Finset.univ : Finset A) 0).card)
    have hdisj := pairSet_pairwiseDisjoint (Finset.univ : Finset A) 0 hp₁ hp₂ hpne
    refine mem_subsumSet_iff_exists_finset.mpr ⟨p₁ ∪ p₂, Finset.subset_univ _, ?_, ?_⟩
    · rw [Finset.card_union_of_disjoint hdisj, (pairSet_spec hp₁).2.1, (pairSet_spec hp₂).2.1]
    · rw [Finset.sum_union hdisj, (pairSet_spec hp₁).2.2, (pairSet_spec hp₂).2.2, add_zero]
  · have hg_card : 2 ≤ (pairSet (Finset.univ : Finset A) g₀).card := by
      have hb := (card_pairSet_bounds (U := (Finset.univ : Finset A)) (c := g₀) ht₂).2.1
      rw [Finset.card_univ, hN] at hb; omega
    rcases natCard_torsionBy_two_eq_one_or_two_or_four A ht₂ with ht1 | ht2 | ht4
    · have h0_3 : 3 ≤ (pairSet (Finset.univ : Finset A) 0).card := by
        have hb := (card_pairSet_bounds (U := (Finset.univ : Finset A)) (c := 0)
          (by omega : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ 2)).2.1
        rw [Finset.card_univ, hN] at hb; omega
      obtain ⟨p', hp'⟩ := Finset.card_pos.mp
        (by omega : 0 < (pairSet (Finset.univ : Finset A) g₀).card)
      have h1 := add_nsmul_mem_subsumSet_of_le_card_pairSet (pairSet_spec hp').1 0 1
        (by rw [(pairSet_spec hp').2.1]; omega)
      rw [(pairSet_spec hp').2.1, (pairSet_spec hp').2.2, one_smul, add_zero] at h1
      exact h1
    · have h0_3 : 3 ≤ (pairSet (Finset.univ : Finset A) 0).card := by
        have hb := (card_pairSet_bounds (U := (Finset.univ : Finset A)) (c := 0)
          (by omega : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ 2)).2.1
        rw [Finset.card_univ, hN] at hb; omega
      obtain ⟨p', hp'⟩ := Finset.card_pos.mp
        (by omega : 0 < (pairSet (Finset.univ : Finset A) g₀).card)
      have h1 := add_nsmul_mem_subsumSet_of_le_card_pairSet (pairSet_spec hp').1 0 1
        (by rw [(pairSet_spec hp').2.1]; omega)
      rw [(pairSet_spec hp').2.1, (pairSet_spec hp').2.2, one_smul, add_zero] at h1
      exact h1
    · obtain ⟨p₁, hp₁⟩ := Finset.card_pos.mp
        (by omega : 0 < (pairSet (Finset.univ : Finset A) 0).card)
      have hp1_spec := pairSet_spec hp₁
      by_cases hex_fg : ∃ x : A, 2 • x = g₀
      · obtain ⟨x₀, hx₀⟩ := hex_fg
        have hfg_card : (Finset.univ.filter fun x : A ↦ 2 • x = g₀).card = 4 :=
          (card_filter_two_nsmul_eq_of_exists hx₀).trans ht4
        have hF0_card : (Finset.univ.filter fun u : A ↦ 2 • u = 0).card = 4 :=
          (card_filter_two_nsmul_eq_of_exists (show 2 • (0 : A) = 0 by simp)).trans ht4
        obtain ⟨q, hq⟩ := Finset.card_pos.mp
          (by omega : 0 < (pairSet (Finset.univ : Finset A) g₀).card)
        have hq_spec := pairSet_spec hq
        have hdisj : Disjoint q p₁ := Finset.disjoint_left.mpr fun z hzq hzp ↦ by
          have hz_not2 := not_two_nsmul_mem_pairSet hp₁ hzp
          have hz_not_fg := not_two_nsmul_mem_pairSet hq hzq
          let F0 := Finset.univ.filter fun u : A ↦ 2 • u = 0
          let Fg := Finset.univ.filter fun u : A ↦ 2 • u = g₀
          have hdisj_F : Disjoint F0 Fg :=
            Finset.disjoint_filter.mpr fun u _ h0 hg ↦ hg0 (h0.symm.trans hg).symm
          have huniv_F : F0 ∪ Fg = Finset.univ := Finset.eq_univ_of_card _
            (by rw [Finset.card_union_of_disjoint hdisj_F, hF0_card, hfg_card, hN])
          rcases Finset.mem_union.mp (huniv_F ▸ Finset.mem_univ z) with h0 | hg
          · exact hz_not2 (Finset.mem_filter.mp h0).2
          · exact hz_not_fg (Finset.mem_filter.mp hg).2
        refine mem_subsumSet_iff_exists_finset.mpr ⟨q ∪ p₁, Finset.subset_univ _, ?_, ?_⟩
        · rw [Finset.card_union_of_disjoint hdisj, hq_spec.2.1, hp1_spec.2.1]
        · rw [Finset.sum_union hdisj, hq_spec.2.2, hp1_spec.2.2, add_zero]
      · push Not at hex_fg
        have hg4 : 4 ≤ (pairSet (Finset.univ : Finset A) g₀).card := by
          have hb :=
            (card_pairSet_bounds (U := (Finset.univ : Finset A)) (c := g₀) ht₂).2.2 hex_fg
          rw [Finset.card_univ, hN] at hb; omega
        have h1 := add_nsmul_mem_subsumSet_of_le_card_pairSet hp1_spec.1 g₀ 1
          (by rw [hp1_spec.2.1]; omega)
        rw [hp1_spec.2.1, hp1_spec.2.2, one_smul, zero_add] at h1
        exact h1

private lemma subsumSet_six_eq_univ_of_card_seventeen {S : Finset A}
    (hN : Fintype.card A = 17) (hS : S.card = 12) :
    S.val.subsumSet 6 = Finset.univ := by
  have ht1 : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) = 1 :=
    natCard_torsionBy_two_eq_one_of_not_two_dvd A (by rw [hN]; decide)
  refine Finset.eq_univ_iff_forall.mpr fun g₀ ↦ ?_
  by_contra hnot
  have hP0_ge3 : 3 ≤ (pairSet S 0).card := by
    have hb := (card_pairSet_bounds (U := S) (c := 0) (le_of_eq ht1)).2.1
    rw [hS, hN] at hb; omega
  obtain ⟨P0_sub, hP0_sub, hP0_card⟩ := Finset.exists_subset_card_eq hP0_ge3
  have hP0_disj : (P0_sub : Set (Finset A)).PairwiseDisjoint (fun p ↦ p) :=
    (pairSet_pairwiseDisjoint S 0).subset fun p hp ↦ hP0_sub hp
  let U0 := P0_sub.biUnion (fun p ↦ p)
  have hU0_card : U0.card = 6 := by
    rw [Finset.card_biUnion hP0_disj, Finset.sum_congr rfl fun p hp ↦
      (pairSet_spec (hP0_sub hp)).2.1, Finset.sum_const, smul_eq_mul, hP0_card]
  have hU0_sum : U0.sum id = 0 := by
    rw [Finset.sum_biUnion hP0_disj, Finset.sum_congr rfl fun p hp ↦
      (pairSet_spec (hP0_sub hp)).2.2, Finset.sum_const, smul_zero]
  have hg0 : g₀ ≠ 0 := by
    rintro rfl
    exact hnot (mem_subsumSet_iff_exists_finset.mpr ⟨U0,
      Finset.biUnion_subset.mpr fun p hp ↦ (pairSet_spec (hP0_sub hp)).1, hU0_card, hU0_sum⟩)
  have hPg_ge3 : 3 ≤ (pairSet S g₀).card := by
    have hb := (card_pairSet_bounds (U := S) (c := g₀) (le_of_eq ht1)).2.1
    rw [hS, hN] at hb; omega
  have hq_sub_U0 : ∀ q ∈ pairSet S g₀, q ⊆ U0 := fun q hq ↦ by
    have hq_spec := pairSet_spec hq
    by_contra hnsub
    obtain ⟨z, hzq, hzU0⟩ := Finset.not_subset.mp hnsub
    have hhit_sub : (P0_sub.filter fun p ↦ ¬ Disjoint p q) ⊆
        (pairSet S 0).filter fun p ↦ ¬ Disjoint p (q.erase z) := fun p hp ↦ by
      obtain ⟨hpP0, hnd⟩ := Finset.mem_filter.mp hp
      refine Finset.mem_filter.mpr ⟨hP0_sub hpP0, Finset.not_disjoint_iff.mpr ?_⟩
      obtain ⟨w, hwp, hwq⟩ := Finset.not_disjoint_iff.mp hnd
      exact ⟨w, hwp, Finset.mem_erase.mpr ⟨fun hwz ↦ hzU0 (Finset.mem_biUnion.mpr
        ⟨p, hpP0, hwz ▸ hwp⟩), hwq⟩⟩
    have hbad_le : (P0_sub.filter fun p ↦ ¬ Disjoint p q).card ≤ 1 := by
      have hle := (Finset.card_le_card hhit_sub).trans (card_filter_not_disjoint_le (U := S)
        (T := q.erase z) 0)
      rw [Finset.card_erase_of_mem hzq, hq_spec.2.1] at hle
      exact hle
    have hpart := Finset.card_filter_add_card_filter_not (s := P0_sub) (fun p ↦ Disjoint p q)
    have hgood_ge2 : 2 ≤ (P0_sub.filter (Disjoint · q)).card := by omega
    obtain ⟨Q', hQ'Q, hQ'card⟩ := Finset.exists_subset_card_eq hgood_ge2
    have hQ'_disj : (Q' : Set (Finset A)).PairwiseDisjoint (fun p ↦ p) :=
      hP0_disj.subset fun p hp ↦ (Finset.mem_filter.mp (hQ'Q hp)).1
    let P_u := Q'.biUnion (fun p ↦ p)
    have hdisj_qP : Disjoint q P_u := Finset.disjoint_left.mpr fun w hwq hwP ↦ by
      obtain ⟨p, hpQ', hwp⟩ := Finset.mem_biUnion.mp hwP
      exact Finset.disjoint_left.mp (Finset.mem_filter.mp (hQ'Q hpQ')).2.symm hwq hwp
    have hP_card : P_u.card = 4 := by
      rw [Finset.card_biUnion hQ'_disj, Finset.sum_congr rfl fun p hp ↦
        (pairSet_spec (hP0_sub (Finset.mem_filter.mp (hQ'Q hp)).1)).2.1,
        Finset.sum_const, smul_eq_mul, hQ'card]
    have hP_sum : P_u.sum id = 0 := by
      rw [Finset.sum_biUnion hQ'_disj, Finset.sum_congr rfl fun p hp ↦
        (pairSet_spec (hP0_sub (Finset.mem_filter.mp (hQ'Q hp)).1)).2.2,
        Finset.sum_const, smul_zero]
    refine hnot (mem_subsumSet_iff_exists_finset.mpr ⟨q ∪ P_u, Finset.union_subset hq_spec.1
      (Finset.biUnion_subset.mpr fun p hp ↦
        (pairSet_spec (hP0_sub (Finset.mem_filter.mp (hQ'Q hp)).1)).1), ?_, ?_⟩)
    · rw [Finset.card_union_of_disjoint hdisj_qP, hq_spec.2.1, hP_card]
    · rw [Finset.sum_union hdisj_qP, hq_spec.2.2, hP_sum, add_zero]
  obtain ⟨Pg_sub, hPg_sub, hPg_card⟩ := Finset.exists_subset_card_eq hPg_ge3
  have hPg_disj : (Pg_sub : Set (Finset A)).PairwiseDisjoint (fun p ↦ p) :=
    (pairSet_pairwiseDisjoint S g₀).subset fun p hp ↦ hPg_sub hp
  let Ug := Pg_sub.biUnion (fun p ↦ p)
  have hUg_card : Ug.card = 6 := by
    rw [Finset.card_biUnion hPg_disj, Finset.sum_congr rfl fun p hp ↦
      (pairSet_spec (hPg_sub hp)).2.1, Finset.sum_const, smul_eq_mul, hPg_card]
  have hUg_sub : Ug ⊆ U0 := Finset.biUnion_subset.mpr fun q hq ↦ hq_sub_U0 q (hPg_sub hq)
  have hUg_eq : Ug = U0 := Finset.eq_of_subset_of_card_le hUg_sub (by rw [hUg_card, hU0_card])
  have hUg_sum : Ug.sum id = 3 • g₀ := by
    rw [Finset.sum_biUnion hPg_disj, Finset.sum_congr rfl fun p hp ↦
      (pairSet_spec (hPg_sub hp)).2.2, Finset.sum_const, hPg_card]
  have h3g0 : 3 • g₀ = 0 := by rw [← hUg_sum, hUg_eq, hU0_sum]
  have hdvd3 : addOrderOf g₀ ∣ 3 := addOrderOf_dvd_of_nsmul_eq_zero h3g0
  have hdvd17 : addOrderOf g₀ ∣ 17 := hN ▸ addOrderOf_dvd_card
  have hord1 : addOrderOf g₀ = 1 := Nat.dvd_one.mp (Nat.dvd_gcd hdvd3 hdvd17)
  have hg_zero : 1 • g₀ = 0 := hord1 ▸ addOrderOf_nsmul_eq_zero g₀
  exact hg0 (by simpa using hg_zero)

private lemma zmod_two_eq_zero_or_one (w : ZMod 2) : w = 0 ∨ w = 1 := by
  fin_cases w
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma subsumSet_five_eq_univ_of_card_fourteen {S : Finset A}
    (hN : Fintype.card A = 14) (hS : S.card = 10) :
    S.val.subsumSet 5 = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun g₀ ↦ ?_
  by_contra hnot
  obtain ⟨H, _, _, π, S₀, S₁, g₁, _, _, hH_card, _, hS_le, hS_sum, hmiss⟩ :=
    exists_coset_decomp_of_two_dvd_card (by rw [hN]; decide) hnot
  have hH7 : Fintype.card H = 7 := by rw [hH_card, hN]
  have ht1 : Nat.card (AddSubgroup.torsionBy H (2 : ℤ)) = 1 :=
    natCard_torsionBy_two_eq_one_of_not_two_dvd H (by rw [hH7]; decide)
  have hS0_le7 : S₀.card ≤ 7 := hH7 ▸ Finset.card_le_univ S₀
  have hsub2 : S₀.val.subsumSet 2 = Finset.univ :=
    subsumSet_two_eq_univ_of_two_mul_gt (le_of_eq ht1) (by omega)
  rcases zmod_two_eq_zero_or_one (π g₁) with h0 | h1
  · have hpi0 : ((0 : ℕ) : ZMod 2) = π g₁ := by simpa using h0.symm
    have hpi2 : ((2 : ℕ) : ZMod 2) = π g₁ := by
      rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, h0]
    by_cases hS0_7 : S₀.card = 7
    · have h5 := hmiss 5 0 (by omega) hpi0
      have h0_ne : (S₁.val.subsumSet 0).Nonempty :=
        ⟨0, mem_subsumSet_iff_exists_finset.mpr ⟨∅, Finset.empty_subset _, rfl, rfl⟩⟩
      rw [show (5 : ℕ) = S₀.card - 2 by omega, subsumSet_sub_eq_univ (by omega) hsub2,
        Finset.card_univ, hH7] at h5
      have hpos := h0_ne.card_pos
      omega
    · have hS0_3 : S₀.val.subsumSet 3 = Finset.univ := by
        by_cases hS0_5 : S₀.card = 5
        · rw [show (3 : ℕ) = S₀.card - 2 by omega]
          exact subsumSet_sub_eq_univ (by omega) hsub2
        · exact subsumSet_three_eq_univ (by omega)
      obtain ⟨T₁, hT₁, hT₁c⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ S₁.card)
      have h1_ne : (S₁.val.subsumSet 2).Nonempty :=
        ⟨T₁.sum id, mem_subsumSet_iff_exists_finset.mpr ⟨T₁, hT₁, hT₁c, rfl⟩⟩
      have h32 := hmiss 3 2 (by omega) hpi2
      rw [hS0_3, Finset.card_univ, hH7] at h32
      have hpos := h1_ne.card_pos
      omega
  · have hpi3 : ((3 : ℕ) : ZMod 2) = π g₁ := by
      rw [show ((3 : ℕ) : ZMod 2) = 1 by decide, h1]
    obtain ⟨T₁, hT₁, hT₁c⟩ := Finset.exists_subset_card_eq (by omega : 3 ≤ S₁.card)
    have h1_ne : (S₁.val.subsumSet 3).Nonempty :=
      ⟨T₁.sum id, mem_subsumSet_iff_exists_finset.mpr ⟨T₁, hT₁, hT₁c, rfl⟩⟩
    have h23 := hmiss 2 3 (by omega) hpi3
    rw [hsub2, Finset.card_univ, hH7] at h23
    have hpos := h1_ne.card_pos
    omega

private lemma subsumSet_eq_univ_of_card_sixteen {S : Finset A} {k : ℕ}
    (hN : Fintype.card A = 16) (hS : 11 ≤ S.card) (hk4 : 4 ≤ k) (h2k : 2 * k ≤ S.card)
    (ht₂ : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ 4) :
    S.val.subsumSet k = Finset.univ := by
  refine Finset.eq_univ_iff_forall.mpr fun g₀ ↦ ?_
  by_contra hnot
  obtain ⟨H, _, _, π, S₀, S₁, g₁, _, _, hH_card, htor_le, hS_le, hS_sum, hmiss⟩ :=
    exists_coset_decomp_of_two_dvd_card (by rw [hN]; decide) hnot
  have hH8 : Fintype.card H = 8 := by rw [hH_card, hN]
  have htH : Nat.card (AddSubgroup.torsionBy H (2 : ℤ)) ≤ 4 := htor_le.trans ht₂
  have hS0_le8 : S₀.card ≤ 8 := hH8 ▸ Finset.card_le_univ S₀
  have hS0_ge6 : 6 ≤ S₀.card := by omega
  have hsub_1_eq : ∀ {T : Finset H}, (T.val.subsumSet 1).card = T.card := fun {T} ↦ by
    have heq : T.val.subsumSet 1 = T := by
      ext x; rw [mem_subsumSet_iff_exists_finset]
      constructor
      · rintro ⟨U, hU, hUc, rfl⟩
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hUc
        rw [hy] at hU ⊢
        simpa using hU (Finset.mem_singleton_self y)
      · intro hx; exact ⟨{x}, Finset.singleton_subset_iff.mpr hx, Finset.card_singleton x, by simp⟩
    rw [heq]
  have hsub_6_2 : ∀ {T : Finset H}, T.card = 6 → 7 ≤ (T.val.subsumSet 2).card := fun {T} hT ↦ by
    have hlt2 : (Finset.univ \ T.val.subsumSet 2).card ≤ 1 := by
      by_contra hge2
      obtain ⟨c₁, hc₁, c₂, hc₂, hcne⟩ := Finset.one_lt_card.mp
        (by omega : 1 < (Finset.univ \ T.val.subsumSet 2).card)
      have hb1 := ((card_pairSet_bounds (U := T) (c := c₁) htH).1 (Finset.mem_sdiff.mp hc₁).2).1
      have hb2 := ((card_pairSet_bounds (U := T) (c := c₂) htH).1 (Finset.mem_sdiff.mp hc₂).2).1
      have hdisj : Disjoint (T.filter fun x ↦ 2 • x = c₁) (T.filter fun x ↦ 2 • x = c₂) :=
        Finset.disjoint_filter.mpr fun x _ hx1 hx2 ↦ hcne (hx1.symm.trans hx2)
      have hleT := Finset.card_le_card (Finset.union_subset
        (Finset.filter_subset (fun x : H ↦ 2 • x = c₁) T)
        (Finset.filter_subset (fun x : H ↦ 2 • x = c₂) T))
      rw [Finset.card_union_of_disjoint hdisj] at hleT
      omega
    have hsub := Finset.card_sdiff_add_card_inter (Finset.univ : Finset H) (T.val.subsumSet 2)
    rw [Finset.univ_inter, Finset.card_univ, hH8] at hsub
    omega
  have hsub_compl : ∀ {T : Finset H} {r : ℕ}, r ≤ T.card →
      (T.val.subsumSet (T.card - r)).card = (T.val.subsumSet r).card := fun {T} {r} hr ↦ by
    rw [subsumSet_sub_eq_image T hr]
    exact Finset.card_image_of_injective _ fun _ _ h ↦ sub_right_inj.mp h
  have hnonempty : ∀ {T : Finset H} {r : ℕ}, r ≤ T.card → 1 ≤ (T.val.subsumSet r).card :=
    fun {T} {r} hr ↦ by
      obtain ⟨U, hUT, hUc⟩ := Finset.exists_subset_card_eq hr
      exact Finset.card_pos.mpr ⟨U.sum id, mem_subsumSet_iff_exists_finset.mpr ⟨U, hUT, hUc, rfl⟩⟩
  have hge_sub1 : ∀ {T : Finset H}, 2 ≤ T.card → T.card - 1 ≤ (T.val.subsumSet 2).card :=
    fun {T} hT ↦ by
      obtain ⟨x, hxT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have himg : (T.erase x).image (x + ·) ⊆ T.val.subsumSet 2 := fun y hy ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
        have hne : x ≠ z := fun h ↦ (Finset.mem_erase.mp hz).1 h.symm
        refine mem_subsumSet_iff_exists_finset.mpr ⟨{x, z}, Finset.insert_subset_iff.mpr
          ⟨hxT, Finset.singleton_subset_iff.mpr (Finset.erase_subset _ _ hz)⟩,
          Finset.card_pair hne, by rw [Finset.sum_pair hne]; rfl⟩
      have hcard := Finset.card_le_card himg
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h),
        Finset.card_erase_of_mem hxT] at hcard
      exact hcard
  have hge_sub2 : ∀ {T : Finset H}, 3 ≤ T.card → T.card - 2 ≤ (T.val.subsumSet 3).card :=
    fun {T} hT ↦ by
      obtain ⟨x, hxT⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
      have hTe : (T.erase x).card = T.card - 1 := Finset.card_erase_of_mem hxT
      obtain ⟨y, hyT⟩ := Finset.card_pos.mp (by omega : 0 < (T.erase x).card)
      have hyT' : y ∈ T := Finset.erase_subset _ _ hyT
      have hxy : x ≠ y := fun h ↦ (Finset.mem_erase.mp hyT).1 h.symm
      have himg : ((T.erase x).erase y).image (x + y + ·) ⊆ T.val.subsumSet 3 := fun w hw ↦ by
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hw
        have hzx : z ≠ x := (Finset.mem_erase.mp (Finset.erase_subset _ _ hz)).1
        have hzy : z ≠ y := (Finset.mem_erase.mp hz).1
        have hzT : z ∈ T := Finset.erase_subset _ _ (Finset.erase_subset _ _ hz)
        refine mem_subsumSet_iff_exists_finset.mpr ⟨{x, y, z}, Finset.insert_subset_iff.mpr
          ⟨hxT, Finset.insert_subset_iff.mpr ⟨hyT', Finset.singleton_subset_iff.mpr hzT⟩⟩, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem (by simp [hxy, hzx.symm]), Finset.card_pair hzy.symm]
        · rw [Finset.sum_insert (by simp [hxy, hzx.symm]), Finset.sum_pair hzy.symm, id_eq, id_eq,
            id_eq, add_assoc]
      have hcard := Finset.card_le_card himg
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ add_left_cancel h),
        Finset.card_erase_of_mem hyT, hTe] at hcard
      omega
  have hsub_8 : ∀ {r : ℕ}, 1 ≤ r → r ≤ 7 → S₀.card = 8 → S₀.val.subsumSet r = Finset.univ :=
    fun {r} hr1 hr7 h8 ↦ by
      have hS0_univ : S₀ = Finset.univ := Finset.eq_univ_of_card _ (by rw [h8, hH8])
      rw [hS0_univ]
      have h2 := subsumSet_two_eq_univ_of_two_mul_gt htH (by rw [Finset.card_univ, hH8]; omega)
      have h3 := subsumSet_three_eq_univ (S := (Finset.univ : Finset H))
        (by rw [Finset.card_univ, hH8]; omega)
      rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · ext x; rw [mem_subsumSet_iff_exists_finset]
        exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨{x}, Finset.subset_univ _,
          Finset.card_singleton x, by simp⟩⟩
      · exact h2
      · exact h3
      · exact subsumSet_eight_univ_four hH8 htH
      · exact (show (5 : ℕ) = (Finset.univ : Finset H).card - 3 by
          rw [Finset.card_univ, hH8]) ▸
            subsumSet_sub_eq_univ (by rw [Finset.card_univ, hH8]; omega) h3
      · exact (show (6 : ℕ) = (Finset.univ : Finset H).card - 2 by
          rw [Finset.card_univ, hH8]) ▸
            subsumSet_sub_eq_univ (by rw [Finset.card_univ, hH8]; omega) h2
      · have h1 : (Finset.univ : Finset H).val.subsumSet 1 = Finset.univ := by
          ext x; rw [mem_subsumSet_iff_exists_finset]
          exact ⟨fun _ ↦ Finset.mem_univ _, fun _ ↦ ⟨{x}, Finset.subset_univ _,
            Finset.card_singleton x, by simp⟩⟩
        exact (show (7 : ℕ) = (Finset.univ : Finset H).card - 1 by
          rw [Finset.card_univ, hH8]) ▸
            subsumSet_sub_eq_univ (by rw [Finset.card_univ, hH8]; omega) h1
  have hS_le16 : S.card ≤ 16 := by rw [← hN]; exact Finset.card_le_univ S
  rcases (show S₀.card = 8 ∨ S₀.card = 7 ∨ S₀.card = 6 by omega) with h8 | h7 | h6
  · rcases zmod_two_eq_zero_or_one (π g₁) with h0 | h1
    · by_cases hk8 : k = 8
      · subst hk8
        have h82 := hmiss 6 2 (by omega) (by rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, h0])
        rw [hsub_8 (by omega) (by omega) h8, Finset.card_univ, hH8] at h82
        have hne1 := hnonempty (T := S₁) (r := 2) (by omega); omega
      · have hk0 := hmiss k 0 (by omega) (by simpa using h0.symm)
        rw [hsub_8 (by omega) (by omega) h8, Finset.card_univ, hH8] at hk0
        have hne1 := hnonempty (T := S₁) (r := 0) (by omega); omega
    · have hk1 := hmiss (k - 1) 1 (by omega) (by simpa using h1.symm)
      rw [hsub_8 (by omega) (by omega) h8, Finset.card_univ, hH8] at hk1
      have hne1 := hnonempty (T := S₁) (r := 1) (by omega); omega
  · have h7_2 := subsumSet_two_eq_univ_of_two_mul_gt htH
      (by omega : Fintype.card H + 4 < 2 * S₀.card)
    have h7_3 := subsumSet_three_eq_univ (by omega : Fintype.card H + 4 ≤ 2 * S₀.card)
    have h7_4 : S₀.val.subsumSet 4 = Finset.univ :=
      (show (4 : ℕ) = S₀.card - 3 by omega) ▸ subsumSet_sub_eq_univ (by omega) h7_3
    have h7_5 : S₀.val.subsumSet 5 = Finset.univ :=
      (show (5 : ℕ) = S₀.card - 2 by omega) ▸ subsumSet_sub_eq_univ (by omega) h7_2
    rcases zmod_two_eq_zero_or_one (π g₁) with h0 | h1
    · by_cases hk5 : k ≤ 5
      · have hk0 := hmiss k 0 (by omega) (by simpa using h0.symm)
        have hS0k : S₀.val.subsumSet k = Finset.univ := by
          rcases (show k = 4 ∨ k = 5 by omega) with rfl | rfl <;> assumption
        rw [hS0k, Finset.card_univ, hH8] at hk0
        have hne1 := hnonempty (T := S₁) (r := 0) (by omega); omega
      · have hk2 := hmiss (k - 2) 2 (by omega) (by rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, h0])
        have hS0k2 : S₀.val.subsumSet (k - 2) = Finset.univ := by
          rcases (show k = 6 ∨ k = 7 by omega) with rfl | rfl
          · exact h7_4
          · exact h7_5
        rw [hS0k2, Finset.card_univ, hH8] at hk2
        have hne1 := hnonempty (T := S₁) (r := 2) (by omega); omega
    · by_cases hk6 : k ≤ 6
      · have hk1 := hmiss (k - 1) 1 (by omega) (by simpa using h1.symm)
        have hS0k1 : S₀.val.subsumSet (k - 1) = Finset.univ := by
          rcases (show k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl | rfl | rfl
          · exact h7_3
          · exact h7_4
          · exact h7_5
        rw [hS0k1, Finset.card_univ, hH8] at hk1
        have hne1 := hnonempty (T := S₁) (r := 1) (by omega); omega
      · have hk_eq7 : k = 7 := by omega
        subst hk_eq7
        have h43 := hmiss 4 3 (by omega) (by rw [show ((3 : ℕ) : ZMod 2) = 1 by decide, h1])
        rw [h7_4, Finset.card_univ, hH8] at h43
        have hne1 := hnonempty (T := S₁) (r := 3) (by omega); omega
  · have h6_2 := hsub_6_2 h6
    have h6_4 : 7 ≤ (S₀.val.subsumSet 4).card := by
      have hc := hsub_compl (T := S₀) (r := 2) (by omega)
      rw [h6, show (6 - 2 : ℕ) = 4 by decide] at hc; omega
    have h6_1 : (S₀.val.subsumSet 1).card = 6 := h6 ▸ hsub_1_eq
    have h6_5 : (S₀.val.subsumSet 5).card = 6 := by
      have hc := hsub_compl (T := S₀) (r := 1) (by omega)
      rw [h6, show (6 - 1 : ℕ) = 5 by decide, h6_1] at hc; omega
    rcases (show k = 4 ∨ k = 5 ∨ k = 6 by omega) with rfl | rfl | rfl
    · rcases zmod_two_eq_zero_or_one (π g₁) with h0 | h1
      · have h22 := hmiss 2 2 (by omega) (by rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, h0])
        have hS1_2 := hge_sub1 (T := S₁) (by omega); omega
      · have h13 := hmiss 1 3 (by omega) (by rw [show ((3 : ℕ) : ZMod 2) = 1 by decide, h1])
        have hS1_3 := hge_sub2 (T := S₁) (by omega); omega
    · rcases zmod_two_eq_zero_or_one (π g₁) with h0 | h1
      · have h14 := hmiss 1 4 (by omega) (by rw [show ((4 : ℕ) : ZMod 2) = 0 by decide, h0])
        have hS1_4 : 4 ≤ (S₁.val.subsumSet 4).card := by
          rcases (show S₁.card = 5 ∨ S₁.card = 6 by omega) with h5 | h6'
          · have hc := hsub_compl (T := S₁) (r := 1) (by omega)
            rw [h5, show (5 - 1 : ℕ) = 4 by decide, hsub_1_eq, h5] at hc; omega
          · have h2' := hsub_6_2 h6'
            have hc := hsub_compl (T := S₁) (r := 2) (by omega)
            rw [h6', show (6 - 2 : ℕ) = 4 by decide] at hc; omega
        omega
      · have h41 := hmiss 4 1 (by omega) (by simpa using h1.symm)
        have hS1_1 : 5 ≤ (S₁.val.subsumSet 1).card := by
          have := hsub_1_eq (T := S₁); omega
        omega
    · have hS1_eq6 : S₁.card = 6 := by omega
      rcases zmod_two_eq_zero_or_one (π g₁) with h0 | h1
      · have h42 := hmiss 4 2 (by omega) (by rw [show ((2 : ℕ) : ZMod 2) = 0 by decide, h0])
        have hS1_2 := hsub_6_2 hS1_eq6; omega
      · have h51 := hmiss 5 1 (by omega) (by simpa using h1.symm)
        have hS1_1 : (S₁.val.subsumSet 1).card = 6 := hS1_eq6 ▸ hsub_1_eq; omega

end SubsetSumCases

section EllipticSubsetSumMain

variable {A : Type*} [AddCommGroup A] [Fintype A] [DecidableEq A]

omit [Fintype A] in
private lemma pair_plus_pairSet_mem (S : Finset A) (c' c : A) (m : ℕ)
    (hc' : 1 ≤ (pairSet S c').card) (hc : 2 + m ≤ (pairSet S c).card) :
    c' + m • c ∈ S.val.subsumSet (2 + 2 * m) := by
  obtain ⟨p', hp'⟩ := Finset.card_pos.mp (by omega : 0 < (pairSet S c').card)
  have hspec := pairSet_spec hp'
  have hmem := add_nsmul_mem_subsumSet_of_le_card_pairSet hspec.1 c m (by rw [hspec.2.1]; exact hc)
  rw [hspec.2.1, hspec.2.2] at hmem
  exact hmem

private lemma three_plus_pairSet_mem (S : Finset A)
    (h2S : Fintype.card A + 4 ≤ 2 * S.card) (g₀ c : A) (m : ℕ)
    (hc : 3 + m ≤ (pairSet S c).card) :
    g₀ ∈ S.val.subsumSet (3 + 2 * m) := by
  have h3 := subsumSet_three_eq_univ h2S
  have hmem3 : g₀ - m • c ∈ S.val.subsumSet 3 := h3.symm ▸ Finset.mem_univ _
  obtain ⟨T, hTS, hTc, hTs⟩ := mem_subsumSet_iff_exists_finset.mp hmem3
  have hmem := add_nsmul_mem_subsumSet_of_le_card_pairSet hTS c m (by rw [hTc]; exact hc)
  rw [hTc, hTs, sub_add_cancel] at hmem
  exact hmem

private lemma natSqrt_eq_of_sq_le_lt {n r : ℕ} (h1 : r * r ≤ n) (h2 : n < (r + 1) ^ 2) :
    Nat.sqrt n = r :=
  le_antisymm (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr h2)) (Nat.le_sqrt.mpr h1)

private lemma natSqrt_four_mul_of_six_le_le_sixteen {q : ℕ} (h6 : 6 ≤ q) (h16 : q ≤ 16) :
    (q = 6 ∧ Nat.sqrt (4 * q) = 4) ∨ (q = 7 ∧ Nat.sqrt (4 * q) = 5) ∨
      (q = 8 ∧ Nat.sqrt (4 * q) = 5) ∨ (q = 9 ∧ Nat.sqrt (4 * q) = 6) ∨
      (q = 10 ∧ Nat.sqrt (4 * q) = 6) ∨ (q = 11 ∧ Nat.sqrt (4 * q) = 6) ∨
      (q = 12 ∧ Nat.sqrt (4 * q) = 6) ∨ (q = 13 ∧ Nat.sqrt (4 * q) = 7) ∨
      (q = 14 ∧ Nat.sqrt (4 * q) = 7) ∨ (q = 15 ∧ Nat.sqrt (4 * q) = 7) ∨
      (q = 16 ∧ Nat.sqrt (4 * q) = 8) := by
  interval_cases q
  · exact Or.inl ⟨rfl, natSqrt_eq_of_sq_le_lt (by decide) (by decide)⟩
  · exact Or.inr (Or.inl ⟨rfl, natSqrt_eq_of_sq_le_lt (by decide) (by decide)⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨rfl, natSqrt_eq_of_sq_le_lt (by decide) (by decide)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, natSqrt_eq_of_sq_le_lt (by decide) (by decide)⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, natSqrt_eq_of_sq_le_lt (by decide) (by decide)⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, natSqrt_eq_of_sq_le_lt (by decide) (by decide)⟩)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, natSqrt_eq_of_sq_le_lt (by decide) (by decide)⟩))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, natSqrt_eq_of_sq_le_lt (by decide) (by decide)⟩)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, natSqrt_eq_of_sq_le_lt (by decide) (by decide)⟩))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
      ⟨rfl, natSqrt_eq_of_sq_le_lt (by decide) (by decide)⟩)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      ⟨rfl, natSqrt_eq_of_sq_le_lt (by decide) (by decide)⟩)))))))))

private lemma q_le_eleven_of_tight {q N : ℕ} (n : ℕ)
    (hn : q + 2 ≤ n) (hN : N ≤ q + 1 + Nat.sqrt (4 * q)) (ht : 3 * n ≤ 2 * N + 2) :
    q ≤ 11 := by
  have hsq : Nat.sqrt (4 * q) * Nat.sqrt (4 * q) ≤ 4 * q := Nat.sqrt_le (4 * q)
  nlinarith

private lemma q_le_sixteen_of_tight {q N : ℕ} (n : ℕ)
    (hn : q + 2 ≤ n) (hN : N ≤ q + 1 + Nat.sqrt (4 * q)) (ht : 3 * n ≤ 2 * N + 4) :
    q ≤ 16 := by
  have hsq : Nat.sqrt (4 * q) * Nat.sqrt (4 * q) ≤ 4 * q := Nat.sqrt_le (4 * q)
  nlinarith

private lemma two_mul_natSqrt_lt_sub_five {q : ℕ} (hq28 : 28 ≤ q) :
    2 * Nat.sqrt (4 * q) < q - 5 := by
  have hsq : Nat.sqrt (4 * q) * Nat.sqrt (4 * q) ≤ 4 * q := Nat.sqrt_le (4 * q)
  zify [show 5 ≤ q by omega]; nlinarith

private lemma two_mul_natSqrt_lt_sub_seven {q : ℕ} (hq30 : 30 ≤ q) :
    2 * Nat.sqrt (4 * q) < q - 7 := by
  have hsq : Nat.sqrt (4 * q) * Nat.sqrt (4 * q) ≤ 4 * q := Nat.sqrt_le (4 * q)
  zify [show 7 ≤ q by omega]; nlinarith

private lemma two_mul_card_pairSet_zero_of_not_zero_mem {S : Finset A}
    (ht1 : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) = 1) (h0S : (0 : A) ∉ S) :
    2 * S.card + 1 - Fintype.card A ≤ 2 * (pairSet S 0).card := by
  have hmain0 := (two_mul_card_pairSet_ge S 0).1
  have hU10 : (S.filter fun x : A ↦ 2 • x = 0).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x hxS hx2
    have hsub1 : Subsingleton (AddSubgroup.torsionBy A (2 : ℤ)) :=
      Finite.card_le_one_iff_subsingleton.mp ht1.le
    have hx0 : x = 0 := congrArg Subtype.val (Subsingleton.elim
      ⟨x, by change (2 : ℤ) • x = 0; rwa [two_zsmul, ← two_nsmul]⟩
      (0 : AddSubgroup.torsionBy A (2 : ℤ)))
    exact h0S (hx0 ▸ hxS)
  have hFc0 : (Finset.univ.filter fun x : A ↦ 2 • x = 0).card = 1 :=
    (card_filter_two_nsmul_eq_of_exists (show 2 • (0 : A) = 0 by simp)).trans ht1
  rw [hU10, hFc0] at hmain0
  omega

private lemma subsumSet_eq_univ_of_ellipticBound_le
    {q k : ℕ}
    (hN : Fintype.card A ≤ q + 1 + Nat.sqrt (4 * q))
    (ht₂ : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ 4)
    (ht₂_even : 2 ∣ q → Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ 2)
    {S : Finset A} (hn : q + 1 < S.card)
    (hk_lo : 2 ≤ k) (h2k : 2 * k ≤ S.card)
    (hk_q : k ≤ q - 1) (hnk_q : S.card - k ≤ q - 1)
    (hne : S.val.subsumSet k ≠ Finset.univ) :
    q = 4 ∧ S.card = 6 ∧ k = 3 ∧ Fintype.card A = 9 := by
  have hS_le_N : S.card ≤ Fintype.card A := Finset.card_le_univ S
  have hq_ge4 : 4 ≤ q := by omega
  rcases (show q = 4 ∨ q = 5 ∨ 6 ≤ q by omega) with rfl | rfl | hq6
  · have ht2 : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ 2 := ht₂_even (by decide)
    have hsqrt4 : Nat.sqrt (4 * 4) = 4 := natSqrt_eq_of_sq_le_lt (by decide) (by decide)
    rw [hsqrt4] at hN
    have hS6 : S.card = 6 := by omega
    have hk3 : k = 3 := by omega
    refine ⟨rfl, hS6, hk3, ?_⟩
    by_contra hN9
    have hN8 : Fintype.card A ≤ 8 := by omega
    rw [hk3] at hne
    exact hne (subsumSet_three_eq_univ (by omega))
  · exfalso
    have hsqrt5 : Nat.sqrt (4 * 5) = 4 := natSqrt_eq_of_sq_le_lt (by decide) (by decide)
    rw [hsqrt5] at hN
    rcases (show S.card = 7 ∨ S.card = 8 by omega) with hS7 | hS8
    · have hk3 : k = 3 := by omega
      rw [hk3] at hne
      exact hne (subsumSet_three_eq_univ (by omega))
    · have hk4 : k = 4 := by omega
      rw [hk4] at hne
      obtain ⟨g₀, hg₀_not⟩ : ∃ g₀ : A, g₀ ∉ S.val.subsumSet 4 := by
        by_contra hall
        exact hne (Finset.eq_univ_iff_forall.mpr fun x ↦ by by_contra hx; exact hall ⟨x, hx⟩)
      rcases (show Fintype.card A = 8 ∨ Fintype.card A = 9 ∨ Fintype.card A = 10 by omega) with
          hN8 | hN9 | hN10
      · have hSu : S = Finset.univ := Finset.eq_univ_of_card _ (by rw [hS8, hN8])
        rw [hSu] at hne
        exact hne (subsumSet_eight_univ_four hN8 ht₂)
      · have ht1 := natCard_torsionBy_two_eq_one_of_not_two_dvd A (by rw [hN9]; decide)
        have hb0 := (card_pairSet_bounds (U := S) (c := 0) (le_of_eq ht1)).2.1
        have hbg := (card_pairSet_bounds (U := S) (c := g₀) (le_of_eq ht1)).2.1
        rw [hS8, hN9] at hb0 hbg
        exact hg₀_not (by simpa using pair_plus_pairSet_mem S g₀ 0 1 (by omega) (by omega))
      · have ht2 : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ 2 :=
          natCard_torsionBy_two_le_two_of_not_four_dvd A (by rw [hN10]; decide)
        rcases natCard_torsionBy_two_eq_one_or_two_or_four A ht₂ with ht1 | ht2' | ht4
        · have hb0 := (card_pairSet_bounds (U := S) (c := 0) (le_of_eq ht1)).2.1
          have hbg := (card_pairSet_bounds (U := S) (c := g₀) (le_of_eq ht1)).2.1
          rw [hS8, hN10] at hb0 hbg
          exact hg₀_not (by simpa using pair_plus_pairSet_mem S g₀ 0 1 (by omega) (by omega))
        · obtain ⟨e, he⟩ := exists_prime_addOrderOf_dvd_card (G := A) 2 (by rw [hN10]; decide)
          have he2 : 2 • e = 0 := by rw [← he]; exact addOrderOf_nsmul_eq_zero e
          have hno_e : ∀ x : A, 2 • x ≠ e := fun x hx ↦ by
            have h4x : 4 • x = 0 := by
              calc 4 • x = 2 • (2 • x) := by rw [← mul_nsmul]
                _ = 0 := by rw [hx, he2]
            have hx2 : 2 • x ≠ 0 := by
              rw [hx]
              intro h0
              rw [h0, addOrderOf_zero] at he
              omega
            have hd4 : addOrderOf x ∣ 4 := addOrderOf_dvd_of_nsmul_eq_zero h4x
            have hnd2 : ¬ addOrderOf x ∣ 2 :=
              fun hd2 ↦ hx2 (addOrderOf_dvd_iff_nsmul_eq_zero.mp hd2)
            have hord4 : addOrderOf x = 4 := by
              have hle4 := Nat.le_of_dvd (by decide) hd4
              rcases (show addOrderOf x = 0 ∨ addOrderOf x = 1 ∨ addOrderOf x = 2 ∨
                  addOrderOf x = 3 ∨ addOrderOf x = 4 by omega) with h0 | h1 | h2 | h3 | h4
              · rw [h0] at hd4; omega
              · rw [h1] at hnd2; exact absurd (by decide) hnd2
              · rw [h2] at hnd2; exact absurd (by decide) hnd2
              · rw [h3] at hd4; omega
              · exact h4
            have hd10 : 4 ∣ 10 := hN10 ▸ hord4 ▸ addOrderOf_dvd_card
            omega
          have hbe := (card_pairSet_bounds (U := S) (c := e) ht2).2.2 hno_e
          have hbge := (card_pairSet_bounds (U := S) (c := g₀ - e) ht2).2.1
          rw [hS8, hN10] at hbe hbge
          exact hg₀_not (by simpa [sub_add_cancel] using
            pair_plus_pairSet_mem S (g₀ - e) e 1 (by omega) (by omega))
        · omega
  · have hsqrt_lt : Nat.sqrt (4 * q) < q - 1 := by
      have hlt : 4 * q < (q - 1) ^ 2 := by
        zify [show 1 ≤ q by omega]
        nlinarith
      exact Nat.sqrt_lt'.mpr hlt
    have h2S_ge : Fintype.card A + 5 ≤ 2 * S.card := by omega
    have h2sqrt_lt : 2 * Nat.sqrt (4 * q) < q + 4 := by
      have hsq : Nat.sqrt (4 * q) * Nat.sqrt (4 * q) ≤ 4 * q := Nat.sqrt_le (4 * q)
      nlinarith
    have h3S_gt : 2 * Fintype.card A < 3 * S.card := by omega
    have h2S_gt_k : Fintype.card A + k < 2 * S.card := by omega
    by_cases hk2 : k = 2
    · subst hk2
      exact absurd (subsumSet_two_eq_univ_of_two_mul_gt ht₂ (by omega)) hne
    by_cases hk3 : k = 3
    · subst hk3
      exact absurd (subsumSet_three_eq_univ (by omega)) hne
    have hk4 : 4 ≤ k := by omega
    exfalso
    obtain ⟨g₀, hnot⟩ : ∃ g₀ : A, g₀ ∉ S.val.subsumSet k := by
      by_contra hall
      exact hne (Finset.eq_univ_iff_forall.mpr fun x ↦ by by_contra hx; exact hall ⟨x, hx⟩)
    set t₂ := Nat.card (AddSubgroup.torsionBy A (2 : ℤ))
    by_cases hsubA : ∃ e : A, 2 • e = 0 ∧ ∀ x : A, 2 • x ≠ e
    · obtain ⟨e, he2, hno_e⟩ := hsubA
      have he0 : e ≠ 0 := by rintro rfl; exact hno_e 0 (by simp)
      have hord_e : addOrderOf e = 2 := addOrderOf_eq_prime he2 he0
      have h2N : 2 ∣ Fintype.card A := hord_e ▸ addOrderOf_dvd_card
      have hbe := (card_pairSet_bounds (U := S) (c := e) ht₂).2.2 hno_e
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have hm2 : 2 ≤ m := by omega
        have hk_eq : m + m = 2 + 2 * (m - 1) := by omega
        have hstep : Fintype.card A + (m + m) + 2 ≤ 2 * S.card := by omega
        have hbge := (card_pairSet_bounds (U := S) (c := g₀ - (m - 1) • e) ht₂).2.1
        have h_c1 : 1 ≤ (pairSet S (g₀ - (m - 1) • e)).card := by omega
        have h_c2 : 2 + (m - 1) ≤ (pairSet S e).card := by omega
        refine hnot ?_
        rw [hk_eq]
        simpa [sub_add_cancel] using pair_plus_pairSet_mem S (g₀ - (m - 1) • e) e (m - 1) h_c1 h_c2
      · have hm1 : 1 ≤ m := by omega
        have hk_eq : 2 * m + 1 = 3 + 2 * (m - 1) := by omega
        by_cases hbig : Fintype.card A + (2 * m + 1) + 3 ≤ 2 * S.card
        · have h_c2 : 3 + (m - 1) ≤ (pairSet S e).card := by omega
          refine hnot ?_
          rw [hk_eq]
          exact three_plus_pairSet_mem S (by omega) g₀ e (m - 1) h_c2
        · have hq_le11 : q ≤ 11 := q_le_eleven_of_tight S.card (by omega) hN (by omega)
          rcases natSqrt_four_mul_of_six_le_le_sixteen hq6 (by omega) with
            ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ |
            ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩
          all_goals rw [hsq] at hN
          · omega
          · omega
          · have hN14 : Fintype.card A = 14 := by omega
            have hS10 : S.card = 10 := by omega
            have hk5 : 2 * m + 1 = 5 := by omega
            exact hne (hk5 ▸ subsumSet_five_eq_univ_of_card_fourteen hN14 hS10)
          · have hN16 : Fintype.card A = 16 := by omega
            exact hne (subsumSet_eq_univ_of_card_sixteen hN16 (by omega) hk4 h2k ht₂)
          all_goals omega
    · push Not at hsubA
      have htor_sub_range :
          AddSubgroup.torsionBy A (2 : ℤ) ≤ (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range := by
        intro x hx
        have hx2 : 2 • x = 0 := by
          have hmx : (2 : ℤ) • x = 0 := hx
          rwa [two_zsmul, ← two_nsmul] at hmx
        exact hsubA x hx2
      have ht_dvd_range : t₂ ∣ Nat.card (nsmulAddMonoidHom (2 : ℕ) : A →+ A).range :=
        AddSubgroup.card_dvd_of_le htor_sub_range
      rw [natCard_nsmul_two_range A] at ht_dvd_range
      have ht2_sq_dvd : t₂ * t₂ ∣ Fintype.card A :=
        (Nat.dvd_div_iff_mul_dvd (natCard_torsionBy_two_dvd_card A)).mp ht_dvd_range
      dsimp only [t₂] at ht2_sq_dvd
      rcases natCard_torsionBy_two_eq_one_or_two_or_four A ht₂ with ht1 | ht2 | ht4
      · have hN_odd : Fintype.card A % 2 = 1 := by
          by_contra hne1
          have h2N : 2 ∣ Fintype.card A := by omega
          obtain ⟨e, he⟩ := exists_prime_addOrderOf_dvd_card (G := A) 2 h2N
          have he2 : 2 • e = 0 := by rw [← he]; exact addOrderOf_nsmul_eq_zero e
          have he0 : e ≠ 0 := fun h ↦ by rw [h, addOrderOf_zero] at he; omega
          let _ := Fintype.ofFinite (AddSubgroup.torsionBy A (2 : ℤ))
          have hlt1 : 1 < Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) := by
            rw [Nat.card_eq_fintype_card, Fintype.one_lt_card_iff]
            exact ⟨0, ⟨e, by change (2 : ℤ) • e = 0; rwa [two_zsmul, ← two_nsmul]⟩,
              fun h ↦ he0 (congrArg Subtype.val h).symm⟩
          omega
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hm2 : 2 ≤ m := by omega
          have hk_eq : m + m = 2 + 2 * (m - 1) := by omega
          by_cases hbig : Fintype.card A + (m + m) + 3 ≤ 2 * S.card
          · have hb0 := (card_pairSet_bounds (U := S) (c := 0) (le_of_eq ht1)).2.1
            have hbg := (card_pairSet_bounds (U := S) (c := g₀) (le_of_eq ht1)).2.1
            have h_c1 : 1 ≤ (pairSet S g₀).card := by omega
            have h_c2 : 2 + (m - 1) ≤ (pairSet S 0).card := by omega
            refine hnot ?_; rw [hk_eq]
            simpa only [smul_zero, add_zero] using pair_plus_pairSet_mem S g₀ 0 (m - 1) h_c1 h_c2
          · have htight : 2 * S.card = Fintype.card A + (m + m) + 1 := by omega
            by_cases h0S : (0 : A) ∈ S
            · have hq_le11 : q ≤ 11 := q_le_eleven_of_tight S.card (by omega) hN (by omega)
              have hm_cases : (m = 2 ∧ (Fintype.card A = 11 ∧ S.card = 8 ∨
                    Fintype.card A = 13 ∧ S.card = 9)) ∨
                  (m = 3 ∧ Fintype.card A = 17 ∧ S.card = 12) := by
                rcases natSqrt_four_mul_of_six_le_le_sixteen hq6 (by omega) with
                  ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ |
                  ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩
                all_goals rw [hsq] at hN; omega
              rcases hm_cases with ⟨rfl, hN_cases⟩ | ⟨rfl, hN17, hS12⟩
              · have hP0_ge2 : 2 ≤ (pairSet S 0).card := by
                  have hb0 := (card_pairSet_bounds (U := S) (c := 0) (le_of_eq ht1)).2.1
                  omega
                obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp
                  (by omega : 1 < (pairSet S 0).card)
                have h2g0 := two_nsmul_eq_zero_of_disjoint_pairSet hp₁ hp₂ hpne (le_of_eq ht1)
                  (show g₀ ∉ S.val.subsumSet 4 by simpa using hnot) (by omega)
                have hg0_zero : g₀ = 0 := by
                  have hfg0 : g₀ ∈ AddSubgroup.torsionBy A (2 : ℤ) := by
                    change (2 : ℤ) • g₀ = 0; rwa [two_zsmul, ← two_nsmul]
                  have hsub1 : Subsingleton (AddSubgroup.torsionBy A (2 : ℤ)) :=
                    Finite.card_le_one_iff_subsingleton.mp ht1.le
                  exact congrArg Subtype.val
                    (Subsingleton.elim ⟨g₀, hfg0⟩ (0 : AddSubgroup.torsionBy A (2 : ℤ)))
                subst hg0_zero
                have hp1_spec := pairSet_spec hp₁
                have hp2_spec := pairSet_spec hp₂
                have hdisj := pairSet_pairwiseDisjoint S 0 hp₁ hp₂ hpne
                refine hnot (mem_subsumSet_iff_exists_finset.mpr ⟨p₁ ∪ p₂,
                  Finset.union_subset hp1_spec.1 hp2_spec.1, ?_, ?_⟩)
                · rw [Finset.card_union_of_disjoint hdisj, hp1_spec.2.1, hp2_spec.2.1]
                · rw [Finset.sum_union hdisj, hp1_spec.2.2, hp2_spec.2.2, add_zero]
              · exact hne (by simpa using subsumSet_six_eq_univ_of_card_seventeen hN17 hS12)
            · have hb0 := two_mul_card_pairSet_zero_of_not_zero_mem ht1 h0S
              have hbg := (card_pairSet_bounds (U := S) (c := g₀) (le_of_eq ht1)).2.1
              have h_c1 : 1 ≤ (pairSet S g₀).card := by omega
              have h_c2 : 2 + (m - 1) ≤ (pairSet S 0).card := by omega
              refine hnot ?_; rw [hk_eq]
              simpa only [smul_zero, add_zero] using pair_plus_pairSet_mem S g₀ 0 (m - 1) h_c1 h_c2
        · have hm1 : 1 ≤ m := by omega
          have hk_eq : 2 * m + 1 = 3 + 2 * (m - 1) := by omega
          have hstep : Fintype.card A + (2 * m + 1) + 2 ≤ 2 * S.card := by omega
          by_cases h0S : (0 : A) ∈ S
          · have hb0 := (card_pairSet_bounds (U := S) (c := 0) (le_of_eq ht1)).2.1
            have hbg := (card_pairSet_bounds (U := S) (c := g₀) (le_of_eq ht1)).2.1
            obtain ⟨q, hq, h0q⟩ :=
              mem_pairSet_avoiding (a := 0) (by omega : 2 ≤ (pairSet S g₀).card)
            have h_c : 2 + (m - 1) ≤ (pairSet S 0).card := by omega
            refine hnot ?_; rw [hk_eq]
            simpa only [zero_add] using mem_subsumSet_of_two_nsmul_mem_pairSet h0S (by simp) hq h0q
              (m - 1) h_c
          · have hb0 := two_mul_card_pairSet_zero_of_not_zero_mem ht1 h0S
            have h_c : 3 + (m - 1) ≤ (pairSet S 0).card := by omega
            refine hnot ?_; rw [hk_eq]
            exact three_plus_pairSet_mem S (by omega) g₀ 0 (m - 1) h_c
      · have h4N : 4 ∣ Fintype.card A := by rwa [ht2] at ht2_sq_dvd
        have hN_even : Fintype.card A % 2 = 0 := by omega
        rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · have hm2 : 2 ≤ m := by omega
          have hk_eq : m + m = 2 + 2 * (m - 1) := by omega
          have hstep : Fintype.card A + (m + m) + 2 ≤ 2 * S.card := by omega
          by_cases hbig : Fintype.card A + (m + m) + 4 ≤ 2 * S.card
          · have hb0 := (card_pairSet_bounds (U := S) (c := 0) (le_of_eq ht2)).2.1
            have hbg := (card_pairSet_bounds (U := S) (c := g₀) (le_of_eq ht2)).2.1
            have h_c1 : 1 ≤ (pairSet S g₀).card := by omega
            have h_c2 : 2 + (m - 1) ≤ (pairSet S 0).card := by omega
            refine hnot ?_; rw [hk_eq]
            simpa only [smul_zero, add_zero] using pair_plus_pairSet_mem S g₀ 0 (m - 1) h_c1 h_c2
          · have htight : 2 * S.card = Fintype.card A + (m + m) + 2 := by omega
            have hmain0 := (two_mul_card_pairSet_ge S 0).1
            have hFc0 : (Finset.univ.filter fun x : A ↦ 2 • x = 0).card = 2 :=
              (card_filter_two_nsmul_eq_of_exists (show 2 • (0 : A) = 0 by simp)).trans ht2
            by_cases hU1_le1 : (S.filter fun x : A ↦ 2 • x = 0).card ≤ 1
            · rw [hFc0] at hmain0
              have hbg := (card_pairSet_bounds (U := S) (c := g₀) (le_of_eq ht2)).2.1
              have h_c1 : 1 ≤ (pairSet S g₀).card := by omega
              have h_c2 : 2 + (m - 1) ≤ (pairSet S 0).card := by omega
              refine hnot ?_; rw [hk_eq]
              simpa only [smul_zero, add_zero] using pair_plus_pairSet_mem S g₀ 0 (m - 1) h_c1 h_c2
            · have hU1_le_Fc : (S.filter fun x : A ↦ 2 • x = 0).card ≤ 2 :=
                le_trans (Finset.card_le_card
                  (Finset.filter_subset_filter _ (Finset.subset_univ S))) hFc0.le
              have hU1_eq2 : (S.filter fun x : A ↦ 2 • x = 0).card = 2 := by omega
              have hA2_sub : (Finset.univ.filter fun x : A ↦ 2 • x = 0) ⊆ S := by
                have heq_flt : (S.filter fun x : A ↦ 2 • x = 0) =
                    Finset.univ.filter fun x : A ↦ 2 • x = 0 :=
                  Finset.eq_of_subset_of_card_le (Finset.filter_subset_filter
                    _ (Finset.subset_univ S)) (by omega)
                rw [← heq_flt]
                exact Finset.filter_subset _ S
              have hq_le16 : q ≤ 16 := q_le_sixteen_of_tight S.card (by omega) hN (by omega)
              have hcases_t2 : (m = 2 ∧ Fintype.card A = 12 ∧ S.card = 9) ∨
                  (Fintype.card A = 16 ∧ 11 ≤ S.card) := by
                rcases natSqrt_four_mul_of_six_le_le_sixteen hq6 hq_le16 with
                  ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ |
                  ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩
                all_goals rw [hsq] at hN; omega
              rcases hcases_t2 with ⟨rfl, hN12, hS9⟩ | ⟨hN16, hS11⟩
              · have hP0_ge2 : 2 ≤ (pairSet S 0).card := by
                  have hb0 := (card_pairSet_bounds (U := S) (c := 0) (le_of_eq ht2)).2.1
                  omega
                obtain ⟨p₁, hp₁, p₂, hp₂, hpne⟩ := Finset.one_lt_card.mp
                  (by omega : 1 < (pairSet S 0).card)
                have h2g0 := two_nsmul_eq_zero_of_disjoint_pairSet hp₁ hp₂ hpne (le_of_eq ht2)
                  (show g₀ ∉ S.val.subsumSet 4 by simpa using hnot) (by omega)
                by_cases hg0 : g₀ = 0
                · subst hg0
                  have hp1_spec := pairSet_spec hp₁
                  have hp2_spec := pairSet_spec hp₂
                  have hdisj := pairSet_pairwiseDisjoint S 0 hp₁ hp₂ hpne
                  refine hnot (mem_subsumSet_iff_exists_finset.mpr ⟨p₁ ∪ p₂,
                    Finset.union_subset hp1_spec.1 hp2_spec.1, ?_, ?_⟩)
                  · rw [Finset.card_union_of_disjoint hdisj, hp1_spec.2.1, hp2_spec.2.1]
                  · rw [Finset.sum_union hdisj, hp1_spec.2.2, hp2_spec.2.2, add_zero]
                · have h0_in : (0 : A) ∈ S :=
                    hA2_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
                  have hg_in : g₀ ∈ S := hA2_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2g0⟩)
                  have hp1_spec := pairSet_spec hp₁
                  have h0_not : (0 : A) ∉ p₁ := fun h ↦ not_two_nsmul_mem_pairSet hp₁ h (by simp)
                  have hg_not : g₀ ∉ p₁ := fun h ↦ not_two_nsmul_mem_pairSet hp₁ h h2g0
                  have hdisj : Disjoint ({0, g₀} : Finset A) p₁ :=
                    Finset.disjoint_left.mpr fun z hz ↦ by
                      rcases Finset.mem_insert.mp hz with rfl | hz'
                      · exact h0_not
                      · rw [Finset.mem_singleton.mp hz']; exact hg_not
                  refine hnot (mem_subsumSet_iff_exists_finset.mpr ⟨{0, g₀} ∪ p₁,
                    Finset.union_subset (Finset.insert_subset_iff.mpr ⟨h0_in,
                      Finset.singleton_subset_iff.mpr hg_in⟩) hp1_spec.1, ?_, ?_⟩)
                  · rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair (Ne.symm hg0),
                      hp1_spec.2.1]
                  · rw [Finset.sum_union hdisj, Finset.sum_pair (Ne.symm hg0), id_eq, id_eq,
                      zero_add, hp1_spec.2.2, add_zero]
              · exact hne (subsumSet_eq_univ_of_card_sixteen hN16 hS11 hk4 h2k ht₂)
        · have hm1 : 1 ≤ m := by omega
          have hk_eq : 2 * m + 1 = 3 + 2 * (m - 1) := by omega
          by_cases hbig5 : Fintype.card A + (2 * m + 1) + 5 ≤ 2 * S.card
          · have hb0 := (card_pairSet_bounds (U := S) (c := 0) (le_of_eq ht2)).2.1
            have h_c : 3 + (m - 1) ≤ (pairSet S 0).card := by omega
            refine hnot ?_; rw [hk_eq]
            exact three_plus_pairSet_mem S (by omega) g₀ 0 (m - 1) h_c
          · by_cases hbig3 : Fintype.card A + (2 * m + 1) + 3 ≤ 2 * S.card
            · by_cases hex_a : ∃ a ∈ S, 2 • a = 0
              · obtain ⟨a, haS, ha2⟩ := hex_a
                have hb0 := (card_pairSet_bounds (U := S) (c := 0) (le_of_eq ht2)).2.1
                have hbg := (card_pairSet_bounds (U := S) (c := g₀ - a) (le_of_eq ht2)).2.1
                obtain ⟨q, hq, haq⟩ := mem_pairSet_avoiding (a := a)
                  (by omega : 2 ≤ (pairSet S (g₀ - a)).card)
                have h_c : 2 + (m - 1) ≤ (pairSet S 0).card := by omega
                refine hnot ?_; rw [hk_eq]
                simpa [add_sub_cancel] using mem_subsumSet_of_two_nsmul_mem_pairSet haS ha2 hq haq
                  (m - 1) h_c
              · push Not at hex_a
                have hmain0 := (two_mul_card_pairSet_ge S 0).1
                have hU10 : (S.filter fun x : A ↦ 2 • x = 0).card = 0 :=
                  Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr hex_a)
                have hFc0 : (Finset.univ.filter fun x : A ↦ 2 • x = 0).card = 2 :=
                  (card_filter_two_nsmul_eq_of_exists (show 2 • (0 : A) = 0 by simp)).trans ht2
                rw [hU10, hFc0] at hmain0
                have h_c : 3 + (m - 1) ≤ (pairSet S 0).card := by omega
                refine hnot ?_; rw [hk_eq]
                exact three_plus_pairSet_mem S (by omega) g₀ 0 (m - 1) h_c
            · have htight : 2 * S.card = Fintype.card A + (2 * m + 1) + 1 := by omega
              have hq_le11 : q ≤ 11 := q_le_eleven_of_tight S.card (by omega) hN (by omega)
              have hN16 : Fintype.card A = 16 ∧ 11 ≤ S.card := by
                rcases natSqrt_four_mul_of_six_le_le_sixteen hq6 (by omega) with
                  ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ |
                  ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩
                all_goals rw [hsq] at hN; omega
              exact hne (subsumSet_eq_univ_of_card_sixteen hN16.1 hN16.2 hk4 h2k ht₂)
      · have h16N : 16 ∣ Fintype.card A := by rwa [ht4] at ht2_sq_dvd
        have hq_odd : ¬ 2 ∣ q := fun h2q ↦ by have hle2 := ht₂_even h2q; omega
        have hN_pos : 0 < Fintype.card A := Fintype.card_pos
        rcases (show Fintype.card A = 16 ∨ 32 ≤ Fintype.card A by
          obtain ⟨d, hd⟩ := h16N
          rcases (show d = 0 ∨ d = 1 ∨ 2 ≤ d by omega) with rfl | rfl | hd2
          · omega
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)) with hN16 | hN32
        · have hq9 : 9 ≤ q := by
            by_contra hq8
            rcases natSqrt_four_mul_of_six_le_le_sixteen hq6 (by omega) with
              ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ |
              ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩ | ⟨rfl, hsq⟩
            all_goals rw [hsq] at hN; omega
          exact hne (subsumSet_eq_univ_of_card_sixteen hN16 (by omega) hk4 h2k ht₂)
        · have hq23 : 23 ≤ q := by
            by_contra hq22
            have hlt : 4 * q < 10 ^ 2 := by omega
            have hsq21 : Nat.sqrt (4 * q) ≤ 9 := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hlt)
            omega
          rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
          · have hm2 : 2 ≤ m := by omega
            have hk_eq : m + m = 2 + 2 * (m - 1) := by omega
            have hstep : Fintype.card A + (m + m) + 6 ≤ 2 * S.card := by
              by_cases hq27 : 27 ≤ q
              · have h2sq : 2 * Nat.sqrt (4 * q) < q - 5 := by
                  by_cases hq28 : 28 ≤ q
                  · exact two_mul_natSqrt_lt_sub_five hq28
                  · have hq27' : q = 27 := by omega
                    subst hq27'
                    have hsq27 : Nat.sqrt (4 * 27) = 10 :=
                      natSqrt_eq_of_sq_le_lt (by decide) (by decide)
                    omega
                omega
              · have hN32' : Fintype.card A = 32 := by
                  have hlt : 4 * q < 11 ^ 2 := by omega
                  have hsq : Nat.sqrt (4 * q) ≤ 10 := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hlt)
                  obtain ⟨d, hd⟩ := h16N
                  have hd2 : d = 2 := by omega
                  omega
                omega
            have hb0 := (card_pairSet_bounds (U := S) (c := 0) (le_of_eq ht4)).2.1
            have hbg := (card_pairSet_bounds (U := S) (c := g₀) (le_of_eq ht4)).2.1
            have h_c1 : 1 ≤ (pairSet S g₀).card := by omega
            have h_c2 : 2 + (m - 1) ≤ (pairSet S 0).card := by omega
            refine hnot ?_; rw [hk_eq]
            simpa only [smul_zero, add_zero] using pair_plus_pairSet_mem S g₀ 0 (m - 1) h_c1 h_c2
          · have hm1 : 1 ≤ m := by omega
            have hk_eq : 2 * m + 1 = 3 + 2 * (m - 1) := by omega
            have hstep : Fintype.card A + (2 * m + 1) + 7 ≤ 2 * S.card := by
              by_cases hq30 : 30 ≤ q
              · have h2sq : 2 * Nat.sqrt (4 * q) < q - 7 := two_mul_natSqrt_lt_sub_seven hq30
                omega
              · have hN32' : Fintype.card A = 32 := by
                  have hlt : 4 * q < 11 ^ 2 := by omega
                  have hsq : Nat.sqrt (4 * q) ≤ 10 := Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr hlt)
                  obtain ⟨d, hd⟩ := h16N
                  have hd2 : d = 2 := by omega
                  omega
                omega
            have hb0 := (card_pairSet_bounds (U := S) (c := 0) (le_of_eq ht4)).2.1
            have h_c : 3 + (m - 1) ≤ (pairSet S 0).card := by omega
            refine hnot ?_; rw [hk_eq]
            exact three_plus_pairSet_mem S (by omega) g₀ 0 (m - 1) h_c

/-- **Finite abelian `k`-subset-sum theorem under elliptic bounds**: if `A` is a finite abelian
group of order `N ≤ q + 1 + Nat.sqrt (4 * q)` with `|A[2]| ≤ 4` (and `|A[2]| ≤ 2` when `2 ∣ q`),
and `S ⊆ A` has size `n > q + 1`, then for `2 ≤ k ≤ n - 2` with `k ≤ q - 1` and `n - k ≤ q - 1`,
`S.val.subsumSet k = Finset.univ` unless `q = 4`, `n = 6`, `k = 3`, and `N = 9`. -/
theorem subsumSet_eq_univ_of_ellipticBound
    {q k : ℕ} (hq : 2 ≤ q)
    (hN : Fintype.card A ≤ q + 1 + Nat.sqrt (4 * q))
    (ht₂ : Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ 4)
    (ht₂_even : 2 ∣ q → Nat.card (AddSubgroup.torsionBy A (2 : ℤ)) ≤ 2)
    {S : Finset A} (hn : q + 1 < S.card)
    (hk_lo : 2 ≤ k) (hk_hi : k ≤ S.card - 2)
    (hk_q : k ≤ q - 1) (hnk_q : S.card - k ≤ q - 1)
    (hne : S.val.subsumSet k ≠ Finset.univ) :
    q = 4 ∧ S.card = 6 ∧ k = 3 ∧ Fintype.card A = 9 := by
  have hq2 := hq
  by_cases h2k : 2 * k ≤ S.card
  · exact subsumSet_eq_univ_of_ellipticBound_le hN ht₂ ht₂_even hn hk_lo h2k hk_q hnk_q hne
  · have hk' : 2 * (S.card - k) ≤ S.card := by omega
    have hk_le_S : k ≤ S.card := Nat.le_trans hk_hi (Nat.sub_le _ _)
    have hne' : S.val.subsumSet (S.card - k) ≠ Finset.univ :=
      (subsumSet_sub_ne_univ_iff hk_le_S).mpr hne
    have hres := subsumSet_eq_univ_of_ellipticBound_le hN ht₂ ht₂_even hn
      (by omega : 2 ≤ S.card - k) hk' hnk_q (by omega : S.card - (S.card - k) ≤ q - 1) hne'
    exact ⟨hres.1, hres.2.1, by omega, hres.2.2.2⟩

end EllipticSubsetSumMain

end PaperLib.AddCommGroup
