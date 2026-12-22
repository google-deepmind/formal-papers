/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity

/-!
# Common Element Lemmas and Iterated Ball-Covering Extractions on Finite Set Families

This module develops density-driven pigeonhole extraction and iterative covering decompositions for
bounded-cardinality finite set families `A : β → Finset α` indexed by a finite set `L : Finset β`.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **One-step common element and metric-entropy extraction**: whenever at least an `ε`-fraction of
   pairs `(i, j) ∈ L ×ˢ L` admit `2r`-close elements across `A i` and `A j` with
   `∀ i ∈ L, #(A i) ≤ C` (`C ≥ 1`), averaging and pigeonhole isolate a subfamily `L₁ ⊆ L` of size
   at least `(ε / C) * #L`, an index `i ∈ L₁`, and a center `x ∈ A i` whose `3r`-ball covers at
   least one `r`-ball from every `A j` (`j ∈ L₁`).
2. **Iterated extraction theorems (at most `C` rounds)**: iterating the one-step extraction yields
   a large subfamily `L' ⊆ L` of size at least `(ε / C) ^ C * #L` together with either a common
   core `I` (`#I ≤ C`, `∀ j ∈ L', I ⊆ A j`) with `A i ∩ A j = I` on at least `(1 - ε) * (#L')^2`
   pairs, or at most `C` centers `Φ` and residuals `R j ⊆ A j` leaving at most `ε * (#L')^2` (and
   strictly fewer when `L'.Nonempty`) `2r`-close pairs across `(R i, R j)`.
3. **Nontrivial witnesses and sharpness**: concrete `[Nontrivial]` finite families verifying
   non-vacuity and tightness of the `3r` radius expansion.

## Main results

* `Finset.exists_mem_subset_card_ge_of_dist_le`: one-step metric-entropy extraction for discrete
  `ℕ`-valued dissimilarities.
* `Finset.exists_mem_subset_card_ge_of_pseudoMetric`: one-step metric-entropy extraction in a
  `PseudoMetricSpace`.
* `Finset.exists_mem_subset_card_ge_of_inter_nonempty`: set-intersection specialization (`r = 0`).
* `Finset.exists_common_core_iterated`: `C`-round iterated common-core extraction.
* `Finset.exists_ball_cover_iterated`: `C`-round iterated `3r`-ball cover extraction for discrete
  `ℕ`-valued dissimilarities.
* `Finset.exists_ball_cover_iterated_pseudoMetric`: `C`-round iterated `3r`-ball cover extraction
  in a `PseudoMetricSpace`.
* `Finset.exists_common_core_iterated_witness`, `Finset.exists_ball_cover_iterated_witness`,
  `Finset.exists_ball_cover_iterated_pseudoMetric_witness`,
  `Finset.ball_cover_radius_three_sharp_witness`: nontrivial realizations and sharpness of the `3r`
  radius.

## References

* N. Alon and J. H. Spencer, *The Probabilistic Method*, 3rd ed., John Wiley & Sons, Hoboken,
  2008, `doi:10.1002/9780470277331`.
* P. Erdős and R. Rado, *Intersection Theorems for Systems of Sets*, Journal of the London
  Mathematical Society 35 (1960), 85–90, `doi:10.1112/jlms/s1-35.1.85`.
* P. Frankl and Z. Füredi, *Forbidding just one intersection*, Journal of Combinatorial Theory,
  Series A 39 (1985), 160–176, `doi:10.1016/0097-3165(85)90035-4`.
* J. Matoušek, *Lectures on Discrete Geometry*, Graduate Texts in Mathematics 212, Springer, New
  York, 2002, `doi:10.1007/978-1-4613-0039-7`.
* Thomas Karam, *On the expressive power of mod-$p$ linear forms on the Boolean cube*,
  arXiv:2309.14229 (2023) (source licensed under CC BY 4.0).

## Tags

set family, common element, pigeonhole, ball cover, sunflower, metric entropy
-/

public section

namespace Finset

section CoreExtraction

private lemma nonempty_of_pos_le_card {β : Type*} {s : Finset β} {c : ℝ}
    (hc : 0 < c) (hcard : c ≤ (#s : ℝ)) : s.Nonempty := by
  rw [← Finset.card_pos]
  exact_mod_cast hc.trans_le hcard

private lemma ratio_pow_card_le {β : Type*} {ε : ℝ} {C t : ℕ} {L : Finset β} {m : ℝ}
    (hC : 1 ≤ C) (hε_pos : 0 < ε) (hε_le : ε ≤ C) (ht : t ≤ C)
    (hcard : (ε / C) ^ t * (#L : ℝ) ≤ m) :
    (ε / C) ^ C * (#L : ℝ) ≤ m := by
  have hCpos : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hpow : (ε / (C : ℝ)) ^ C ≤ (ε / (C : ℝ)) ^ t :=
    pow_le_pow_of_le_one (div_nonneg hε_pos.le hCpos.le) ((div_le_one hCpos).mpr hε_le) ht
  exact (mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)).trans hcard

private lemma ratio_pow_succ_card_le {β : Type*} {ε : ℝ} {C t : ℕ} {L L_t L_next : Finset β}
    (hε_pos : 0 < ε)
    (hL_card : (ε / C) ^ t * (#L : ℝ) ≤ (#L_t : ℝ))
    (hL_next_card : (ε / C) * (#L_t : ℝ) ≤ (#L_next : ℝ)) :
    (ε / C) ^ (t + 1) * (#L : ℝ) ≤ (#L_next : ℝ) := by
  have hratio_nonneg : 0 ≤ ε / (C : ℝ) := div_nonneg hε_pos.le (Nat.cast_nonneg C)
  calc
    (ε / (C : ℝ)) ^ (t + 1) * (#L : ℝ)
        = (ε / (C : ℝ)) * ((ε / (C : ℝ)) ^ t * (#L : ℝ)) := by rw [pow_succ', mul_assoc]
    _ ≤ (ε / (C : ℝ)) * (#L_t : ℝ) := mul_le_mul_of_nonneg_left hL_card hratio_nonneg
    _ ≤ (#L_next : ℝ) := hL_next_card

private lemma exists_mem_subset_card_ge_of_real_dist_le {α β : Type*}
    (d : α → α → ℝ) (hd_self : ∀ x, d x x = 0) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    {L : Finset β} (hL : L.Nonempty) (A : β → Finset α) {C : ℕ} (hC : 1 ≤ C)
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) (hA : ∀ i ∈ L, #(A i) ≤ C)
    (hpairs : ε * (#L : ℝ) ^ 2 ≤
      by classical exact (#((L ×ˢ L).filter fun q ↦
        ∃ x ∈ A q.1, ∃ y ∈ A q.2, d x y ≤ 2 * r) : ℝ)) :
    ∃ L₁ ⊆ L, ∃ i ∈ L₁, ∃ x ∈ A i,
      (ε / C) * (#L : ℝ) ≤ (#L₁ : ℝ) ∧
        ∀ j ∈ L₁, ∃ y ∈ A j, ∀ z, d y z ≤ r → d x z ≤ 3 * r := by
  classical
  -- Step 1: decompose the close-pair count by first coordinate and average over `i ∈ L`.
  let adj : β → Finset β := fun i ↦
    L.filter fun j ↦ ∃ x ∈ A i, ∃ y ∈ A j, d x y ≤ 2 * r
  have hsum :
      ((L ×ˢ L).filter fun q ↦ ∃ x ∈ A q.1, ∃ y ∈ A q.2, d x y ≤ 2 * r).card =
        ∑ i ∈ L, (adj i).card := by
    rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  have hLpos : (0 : ℝ) < (#L : ℝ) := Nat.cast_pos.mpr hL.card_pos
  have hex_i : ∃ i ∈ L, ε * (#L : ℝ) ≤ ((adj i).card : ℝ) :=
    Finset.exists_le_of_sum_le hL <| by
      rw [Finset.sum_const, nsmul_eq_mul, mul_left_comm, ← sq]
      have hp' : ε * (#L : ℝ) ^ 2 ≤ ((∑ i ∈ L, (adj i).card : ℕ) : ℝ) := by
        simpa [hsum] using hpairs
      push_cast at hp'
      exact hp'
  obtain ⟨i₀, hi₀, hi₀_card⟩ := hex_i
  -- Step 2: cover `adj i₀` by `2r`-fibers over `x ∈ A i₀` and pigeonhole a heavy center `x₀`.
  have hadj_nonempty : (adj i₀).Nonempty := nonempty_of_pos_le_card (mul_pos hε hLpos) hi₀_card
  obtain ⟨j₀, hj₀⟩ := hadj_nonempty
  obtain ⟨x₀', hx₀', _⟩ := (Finset.mem_filter.mp hj₀).2
  have hAi₀_ne : (A i₀).Nonempty := ⟨x₀', hx₀'⟩
  have hCpos : (0 : ℝ) < (C : ℝ) := Nat.cast_pos.mpr hC
  have hAi₀_le : (#(A i₀) : ℝ) ≤ (C : ℝ) := Nat.cast_le.mpr (hA i₀ hi₀)
  let fiber : α → Finset β := fun x ↦ L.filter fun j ↦ ∃ y ∈ A j, d x y ≤ 2 * r
  have hadj_sub : adj i₀ ⊆ (A i₀).biUnion fiber := by
    intro j hj
    rcases Finset.mem_filter.mp hj with ⟨hjL, x, hx, y, hy, hxy⟩
    exact Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hjL, y, hy, hxy⟩⟩
  have hcard_le_sum : ((adj i₀).card : ℝ) ≤ ∑ x ∈ A i₀, ((fiber x).card : ℝ) := by
    have hnat : ((adj i₀).card : ℝ) ≤ ((∑ x ∈ A i₀, (fiber x).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr ((Finset.card_le_card hadj_sub).trans Finset.card_biUnion_le)
    push_cast at hnat
    exact hnat
  have hex_x : ∃ x ∈ A i₀, (ε / (C : ℝ)) * (#L : ℝ) ≤ ((fiber x).card : ℝ) :=
    Finset.exists_le_of_sum_le hAi₀_ne <| by
      rw [Finset.sum_const, nsmul_eq_mul]
      have hprod_le : (#(A i₀) : ℝ) * ((ε / (C : ℝ)) * (#L : ℝ)) ≤ ε * (#L : ℝ) := by
        calc
          (#(A i₀) : ℝ) * ((ε / (C : ℝ)) * (#L : ℝ))
              ≤ (C : ℝ) * ((ε / (C : ℝ)) * (#L : ℝ)) :=
                mul_le_mul_of_nonneg_right hAi₀_le (by positivity)
          _ = ε * (#L : ℝ) := by rw [← mul_assoc, mul_div_cancel₀ _ hCpos.ne']
      exact hprod_le.trans (hi₀_card.trans hcard_le_sum)
  -- Step 3: verify `i₀ ∈ fiber x₀` and deduce the `3r`-ball inclusion via the triangle inequality.
  obtain ⟨x₀, hx₀, hx₀_card⟩ := hex_x
  refine ⟨fiber x₀, Finset.filter_subset _ L, i₀, ?_, x₀, hx₀, hx₀_card, fun j hj ↦ ?_⟩
  · refine Finset.mem_filter.mpr ⟨hi₀, x₀, hx₀, ?_⟩
    rw [hd_self x₀]
    positivity
  · obtain ⟨y, hy, hxy⟩ := (Finset.mem_filter.mp hj).2
    exact ⟨y, hy, fun z hyz ↦ (hd_tri x₀ y z).trans (by linarith)⟩

private lemma exists_ball_cover_iterated_real {α β : Type*} [DecidableEq α]
    (d : α → α → ℝ) (hd_self : ∀ x, d x x = 0) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (L : Finset β) (A : β → Finset α) {C : ℕ} (hC : 1 ≤ C)
    {r ε : ℝ} (hr : 0 ≤ r) (hε_pos : 0 < ε) (hε_le : ε ≤ C) (hA : ∀ i ∈ L, #(A i) ≤ C) :
    ∃ L' ⊆ L, ∃ Φ : Finset α, ∃ R : β → Finset α,
      (ε / C) ^ C * (#L : ℝ) ≤ (#L' : ℝ) ∧
      #Φ ≤ C ∧
      (∀ j ∈ L', R j ⊆ A j ∧
        ∀ y ∈ A j \ R j, ∃ ψ ∈ Φ, ∀ z, d y z ≤ r → d ψ z ≤ 3 * r) ∧
      by classical exact
        ((#((L' ×ˢ L').filter fun q ↦ ∃ x ∈ R q.1, ∃ y ∈ R q.2, d x y ≤ 2 * r) : ℝ) ≤
          ε * (#L' : ℝ) ^ 2 ∧
        (L'.Nonempty →
          (#((L' ×ˢ L').filter fun q ↦ ∃ x ∈ R q.1, ∃ y ∈ R q.2, d x y ≤ 2 * r) : ℝ) <
            ε * (#L' : ℝ) ^ 2)) := by
  classical
  -- Induct on the remaining residual-size budget `k = C - t`.
  have step : ∀ (k t : ℕ) (L_t : Finset β) (Φ_t : Finset α) (R_t : β → Finset α),
      L_t ⊆ L →
      t + k = C →
      (ε / C) ^ t * (#L : ℝ) ≤ (#L_t : ℝ) →
      #Φ_t ≤ t →
      (∀ j ∈ L_t, R_t j ⊆ A j ∧ #(R_t j) ≤ k ∧
        ∀ y ∈ A j \ R_t j, ∃ ψ ∈ Φ_t, ∀ z, d y z ≤ r → d ψ z ≤ 3 * r) →
      ∃ L' ⊆ L, ∃ Φ : Finset α, ∃ R : β → Finset α,
        (ε / C) ^ C * (#L : ℝ) ≤ (#L' : ℝ) ∧
        #Φ ≤ C ∧
        (∀ j ∈ L', R j ⊆ A j ∧
          ∀ y ∈ A j \ R j, ∃ ψ ∈ Φ, ∀ z, d y z ≤ r → d ψ z ≤ 3 * r) ∧
        (#((L' ×ˢ L').filter fun q ↦ ∃ x ∈ R q.1, ∃ y ∈ R q.2, d x y ≤ 2 * r) : ℝ) ≤
          ε * (#L' : ℝ) ^ 2 ∧
        (L'.Nonempty →
          (#((L' ×ˢ L').filter fun q ↦ ∃ x ∈ R q.1, ∃ y ∈ R q.2, d x y ≤ 2 * r) : ℝ) <
            ε * (#L' : ℝ) ^ 2) := by
    intro k
    induction k with
    | zero =>
      -- Step 1 (`k = 0`): all residual sets are empty, so no `2r`-close pairs remain.
      intro t L_t Φ_t R_t hL_sub htk hL_card hΦ_card hinv
      have htC : t = C := by omega
      subst htC
      have hemp : (L_t ×ˢ L_t).filter (fun q ↦ ∃ x ∈ R_t q.1, ∃ y ∈ R_t q.2, d x y ≤ 2 * r) =
          ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro q hq
        have hR0 : #(R_t q.1) = 0 :=
          Nat.eq_zero_of_le_zero (hinv q.1 (Finset.mem_product.mp hq).1).2.1
        rw [Finset.card_eq_zero.mp hR0]
        simp
      refine ⟨L_t, hL_sub, Φ_t, R_t, hL_card, hΦ_card,
        fun j hj ↦ ⟨(hinv j hj).1, (hinv j hj).2.2⟩, ?_, ?_⟩
      · rw [hemp, Finset.card_empty, Nat.cast_zero]
        positivity
      · intro hne
        rw [hemp, Finset.card_empty, Nat.cast_zero]
        exact mul_pos hε_pos (sq_pos_of_pos (Nat.cast_pos.mpr hne.card_pos))
    | succ k ih =>
      -- Step 2 (`k + 1`): either stop immediately with `< ε * (#L_t)^2` pairs or extract a center.
      intro t L_t Φ_t R_t hL_sub htk hL_card hΦ_card hinv
      by_cases hstop :
          (#((L_t ×ˢ L_t).filter fun q ↦ ∃ x ∈ R_t q.1, ∃ y ∈ R_t q.2, d x y ≤ 2 * r) : ℝ) <
            ε * (#L_t : ℝ) ^ 2
      · have ht_le : t ≤ C := by omega
        exact ⟨L_t, hL_sub, Φ_t, R_t,
          ratio_pow_card_le hC hε_pos hε_le ht_le hL_card,
          hΦ_card.trans ht_le,
          fun j hj ↦ ⟨(hinv j hj).1, (hinv j hj).2.2⟩, hstop.le, fun _ ↦ hstop⟩
      · have hpairs : ε * (#L_t : ℝ) ^ 2 ≤
            (#((L_t ×ˢ L_t).filter fun q ↦ ∃ x ∈ R_t q.1, ∃ y ∈ R_t q.2, d x y ≤ 2 * r) : ℝ) :=
          not_lt.mp hstop
        by_cases hLt_ne : L_t.Nonempty
        · have hR_le_C : ∀ j ∈ L_t, #(R_t j) ≤ C := fun j hj ↦
            (hinv j hj).2.1.trans (by omega)
          obtain ⟨L_next, hL_next_sub, i₀, _, ψ, _, hL_next_card, hball⟩ :=
            exists_mem_subset_card_ge_of_real_dist_le d hd_self hd_tri hLt_ne R_t hC hr hε_pos
              hR_le_C hpairs
          let R_next : β → Finset α := fun j ↦
            (R_t j).filter fun y ↦ ¬ ∀ z, d y z ≤ r → d ψ z ≤ 3 * r
          refine ih (t + 1) L_next (insert ψ Φ_t) R_next
            (hL_next_sub.trans hL_sub) (by omega)
            (ratio_pow_succ_card_le hε_pos hL_card hL_next_card)
            ((Finset.card_insert_le ψ Φ_t).trans (Nat.succ_le_succ hΦ_card)) ?_
          intro j hj_next
          have hj_t : j ∈ L_t := hL_next_sub hj_next
          obtain ⟨hRA, hR_card, hR_cov⟩ := hinv j hj_t
          have hnext_sub_t : R_next j ⊆ R_t j := Finset.filter_subset _ _
          refine ⟨hnext_sub_t.trans hRA, ?_, ?_⟩
          · obtain ⟨y_j, hy_j, hy_ball⟩ := hball j hj_next
            have hy_not : y_j ∉ R_next j := by
              simp only [R_next, Finset.mem_filter, not_and, not_not]
              exact fun _ ↦ hy_ball
            have hss : R_next j ⊂ R_t j := Finset.ssubset_iff_subset_ne.mpr
              ⟨hnext_sub_t, fun heq ↦ hy_not (heq ▸ hy_j)⟩
            exact Nat.le_of_lt_succ ((Finset.card_lt_card hss).trans_le hR_card)
          · intro y hy_diff
            rw [Finset.mem_sdiff] at hy_diff
            by_cases hy_t : y ∈ R_t j
            · have hy_cov : ∀ z, d y z ≤ r → d ψ z ≤ 3 * r := by
                by_contra hnot
                exact hy_diff.2 (Finset.mem_filter.mpr ⟨hy_t, hnot⟩)
              exact ⟨ψ, Finset.mem_insert_self ψ Φ_t, hy_cov⟩
            · obtain ⟨ψ', hψ', hψ'_cov⟩ := hR_cov y (Finset.mem_sdiff.mpr ⟨hy_diff.1, hy_t⟩)
              exact ⟨ψ', Finset.mem_insert_of_mem hψ', hψ'_cov⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hLt_ne
          subst hLt_ne
          have hpow0 : (ε / (C : ℝ)) ^ C * (#L : ℝ) ≤ 0 := by
            simpa using ratio_pow_card_le hC hε_pos hε_le (by omega : t ≤ C) hL_card
          refine ⟨∅, Finset.empty_subset L, ∅, R_t, by simpa using hpow0, by simp,
            by simp, by simp, fun hne ↦ by simp at hne⟩
  exact step C 0 L ∅ A (Finset.Subset.rfl) (zero_add C) (by simp) (by simp)
    fun j hj ↦ ⟨Finset.Subset.rfl, hA j hj, fun y hy ↦ by simp at hy⟩

private lemma card_inter_eq_ge_of_card_sdiff_inter_lt {α β : Type*} [DecidableEq α]
    (L_t : Finset β) (A : β → Finset α) (I_t : Finset α) {ε : ℝ}
    (hI_sub : ∀ j ∈ L_t, I_t ⊆ A j)
    (hlt : (#((L_t ×ˢ L_t).filter fun q ↦ ((A q.1 \ I_t) ∩ (A q.2 \ I_t)).Nonempty) : ℝ) <
      ε * (#L_t : ℝ) ^ 2) :
    (1 - ε) * (#L_t : ℝ) ^ 2 ≤ (#((L_t ×ˢ L_t).filter fun q ↦ A q.1 ∩ A q.2 = I_t) : ℝ) := by
  classical
  have hdisj : Disjoint
      ((L_t ×ˢ L_t).filter fun q ↦ A q.1 ∩ A q.2 = I_t)
      ((L_t ×ˢ L_t).filter fun q ↦ ((A q.1 \ I_t) ∩ (A q.2 \ I_t)).Nonempty) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    rw [Finset.mem_filter] at hq1 hq2
    obtain ⟨x, hx⟩ := hq2.2
    rw [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_sdiff] at hx
    have hxin : x ∈ A q.1 ∩ A q.2 := Finset.mem_inter.mpr ⟨hx.1.1, hx.2.1⟩
    rw [hq1.2] at hxin
    exact hx.1.2 hxin
  have hunion :
      (L_t ×ˢ L_t).filter (fun q ↦ A q.1 ∩ A q.2 = I_t) ∪
        (L_t ×ˢ L_t).filter (fun q ↦ ((A q.1 \ I_t) ∩ (A q.2 \ I_t)).Nonempty) =
      L_t ×ˢ L_t := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro (⟨hq, _⟩ | ⟨hq, _⟩) <;> exact hq
    · intro hq
      by_cases hne : ((A q.1 \ I_t) ∩ (A q.2 \ I_t)).Nonempty
      · exact Or.inr ⟨hq, hne⟩
      · refine Or.inl ⟨hq, Finset.Subset.antisymm (fun x hx ↦ ?_)
          (Finset.subset_inter (hI_sub q.1 hq.1) (hI_sub q.2 hq.2))⟩
        by_contra hxI
        rw [Finset.mem_inter] at hx
        exact hne ⟨x, Finset.mem_inter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hx.1, hxI⟩, Finset.mem_sdiff.mpr ⟨hx.2, hxI⟩⟩⟩
  have hcard_sum :
      (#((L_t ×ˢ L_t).filter fun q ↦ A q.1 ∩ A q.2 = I_t) : ℝ) +
        (#((L_t ×ˢ L_t).filter fun q ↦ ((A q.1 \ I_t) ∩ (A q.2 \ I_t)).Nonempty) : ℝ) =
      (#L_t : ℝ) ^ 2 := by
    have hnat :
        ((L_t ×ˢ L_t).filter fun q ↦ A q.1 ∩ A q.2 = I_t).card +
          ((L_t ×ˢ L_t).filter fun q ↦ ((A q.1 \ I_t) ∩ (A q.2 \ I_t)).Nonempty).card =
        (L_t ×ˢ L_t).card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hnat' :
        (#((L_t ×ˢ L_t).filter fun q ↦ A q.1 ∩ A q.2 = I_t) : ℝ) +
          (#((L_t ×ˢ L_t).filter fun q ↦ ((A q.1 \ I_t) ∩ (A q.2 \ I_t)).Nonempty) : ℝ) =
        ((L_t ×ˢ L_t).card : ℝ) := by exact_mod_cast hnat
    rw [hnat', Finset.card_product, Nat.cast_mul, sq]
  linarith

end CoreExtraction

section PublicLemmas

private lemma filter_nat_dist_cast_eq {α β : Type*} (d : α → α → ℕ)
    (L : Finset β) (A : β → Finset α) (r : ℕ) :
    ((L ×ˢ L).filter fun q ↦ ∃ x ∈ A q.1, ∃ y ∈ A q.2, d x y ≤ 2 * r) =
      (by classical exact ((L ×ˢ L).filter fun q ↦
        ∃ x ∈ A q.1, ∃ y ∈ A q.2, (d x y : ℝ) ≤ 2 * (r : ℝ))) := by
  classical
  ext q
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hq, x, hx, y, hy, hxy⟩
    refine ⟨hq, x, hx, y, hy, ?_⟩
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using (Nat.cast_le (α := ℝ)).mpr hxy
  · rintro ⟨hq, x, hx, y, hy, hxy⟩
    refine ⟨hq, x, hx, y, hy, ?_⟩
    exact (Nat.cast_le (α := ℝ)).mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hxy)

/-- **Common element lemma (metric-entropy version, discrete `ℕ`-distance)**: given a finite family
`A : β → Finset α` indexed by nonempty `L : Finset β` with `#(A i) ≤ C` (`1 ≤ C`) and at least
`ε * (#L)^2` pairs `(i, j) ∈ L ×ˢ L` admitting `x ∈ A i` and `y ∈ A j` with `d x y ≤ 2 * r`,
there exist `L₁ ⊆ L` of size at least `(ε / C) * #L`, an index `i ∈ L₁`, and an element `x ∈ A i`
such that every `j ∈ L₁` contains some `y ∈ A j` whose `r`-ball is contained in the `3r`-ball
around `x`. -/
theorem exists_mem_subset_card_ge_of_dist_le {α β : Type*}
    (d : α → α → ℕ) (hd_self : ∀ x, d x x = 0) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    {L : Finset β} (hL : L.Nonempty) (A : β → Finset α) {C : ℕ} (hC : 1 ≤ C)
    {r : ℕ} {ε : ℝ} (hε : 0 < ε) (hA : ∀ i ∈ L, #(A i) ≤ C)
    (hpairs : ε * (#L : ℝ) ^ 2 ≤
      (#((L ×ˢ L).filter fun q ↦ ∃ x ∈ A q.1, ∃ y ∈ A q.2, d x y ≤ 2 * r) : ℝ)) :
    ∃ L₁ ⊆ L, ∃ i ∈ L₁, ∃ x ∈ A i,
      (ε / C) * (#L : ℝ) ≤ (#L₁ : ℝ) ∧
        ∀ j ∈ L₁, ∃ y ∈ A j, ∀ z, d y z ≤ r → d x z ≤ 3 * r := by
  classical
  have hpairs' : ε * (#L : ℝ) ^ 2 ≤
      (#((L ×ˢ L).filter fun q ↦
        ∃ x ∈ A q.1, ∃ y ∈ A q.2, (d x y : ℝ) ≤ 2 * (r : ℝ)) : ℝ) := by
    convert hpairs using 2
    exact congrArg Finset.card (filter_nat_dist_cast_eq d L A r).symm
  obtain ⟨L₁, hL₁, i, hi, x, hx, hcard, hball⟩ :=
    exists_mem_subset_card_ge_of_real_dist_le (fun x y ↦ (d x y : ℝ))
      (fun x ↦ by simp [hd_self x])
      (fun x y z ↦ by
        simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr (hd_tri x y z))
      hL A hC (Nat.cast_nonneg r) hε hA hpairs'
  refine ⟨L₁, hL₁, i, hi, x, hx, hcard, fun j hj ↦ ?_⟩
  obtain ⟨y, hy, hyz⟩ := hball j hj
  refine ⟨y, hy, fun z hz ↦ ?_⟩
  have hle : (d x z : ℝ) ≤ 3 * (r : ℝ) := hyz z ((Nat.cast_le (α := ℝ)).mpr hz)
  exact (Nat.cast_le (α := ℝ)).mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hle)

/-- **Common element lemma (metric-entropy version, `PseudoMetricSpace`)**: given a finite family
`A : β → Finset α` indexed by nonempty `L : Finset β` in a pseudometric space with `#(A i) ≤ C`
(`1 ≤ C`) and at least `ε * (#L)^2` pairs `(i, j) ∈ L ×ˢ L` admitting `x ∈ A i`, `y ∈ A j` with
`dist x y ≤ 2 * r` (`0 ≤ r`), there exist `L₁ ⊆ L` of size at least `(ε / C) * #L`, an index
`i ∈ L₁`, and an element `x ∈ A i` such that every `j ∈ L₁` contains `y ∈ A j` with
`Metric.closedBall y r ⊆ Metric.closedBall x (3 * r)`. -/
theorem exists_mem_subset_card_ge_of_pseudoMetric {α β : Type*} [PseudoMetricSpace α]
    {L : Finset β} (hL : L.Nonempty) (A : β → Finset α) {C : ℕ} (hC : 1 ≤ C)
    {r ε : ℝ} (hr : 0 ≤ r) (hε : 0 < ε) (hA : ∀ i ∈ L, #(A i) ≤ C)
    (hpairs : ε * (#L : ℝ) ^ 2 ≤
      by classical exact (#((L ×ˢ L).filter fun q ↦
        ∃ x ∈ A q.1, ∃ y ∈ A q.2, dist x y ≤ 2 * r) : ℝ)) :
    ∃ L₁ ⊆ L, ∃ i ∈ L₁, ∃ x ∈ A i,
      (ε / C) * (#L : ℝ) ≤ (#L₁ : ℝ) ∧
        ∀ j ∈ L₁, ∃ y ∈ A j, Metric.closedBall y r ⊆ Metric.closedBall x (3 * r) := by
  obtain ⟨L₁, hL₁, i, hi, x, hx, hcard, hball⟩ :=
    exists_mem_subset_card_ge_of_real_dist_le dist dist_self dist_triangle hL A hC hr hε hA hpairs
  refine ⟨L₁, hL₁, i, hi, x, hx, hcard, fun j hj ↦ ?_⟩
  obtain ⟨y, hy, hyz⟩ := hball j hj
  refine ⟨y, hy, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_comm] at hz ⊢
  exact hyz z hz

/-- **Common element lemma (set version)**: if `L : Finset β` is nonempty, `A : β → Finset α`
satisfies `#(A i) ≤ C` (`1 ≤ C`) for all `i ∈ L`, and at least `ε * (#L)^2` pairs `(i, j) ∈ L ×ˢ L`
satisfy `(A i ∩ A j).Nonempty`, then there exist `L₁ ⊆ L` of size at least `(ε / C) * #L` and an
element `x : α` belonging to `A j` for every `j ∈ L₁`. -/
theorem exists_mem_subset_card_ge_of_inter_nonempty {α β : Type*} [DecidableEq α]
    {L : Finset β} (hL : L.Nonempty) (A : β → Finset α) {C : ℕ} (hC : 1 ≤ C)
    {ε : ℝ} (hε : 0 < ε) (hA : ∀ i ∈ L, #(A i) ≤ C)
    (hpairs : ε * (#L : ℝ) ^ 2 ≤
      by classical exact (#((L ×ˢ L).filter fun q ↦ (A q.1 ∩ A q.2).Nonempty) : ℝ)) :
    ∃ L₁ ⊆ L, ∃ x : α, (ε / C) * (#L : ℝ) ≤ (#L₁ : ℝ) ∧ ∀ j ∈ L₁, x ∈ A j := by
  classical
  let d : α → α → ℕ := fun x y ↦ if x = y then 0 else 1
  have hd_self : ∀ x, d x x = 0 := fun x ↦ by simp [d]
  have hd_tri : ∀ x y z, d x z ≤ d x y + d y z := fun x y z ↦ by
    dsimp [d]
    split_ifs <;> simp_all
  have hpairs' : ε * (#L : ℝ) ^ 2 ≤
      (#((L ×ˢ L).filter fun q ↦ ∃ x ∈ A q.1, ∃ y ∈ A q.2, d x y ≤ 2 * 0) : ℝ) := by
    convert hpairs using 3
    ext q
    simp only [Finset.mem_filter, mul_zero, Nat.le_zero, d]
    constructor
    · rintro ⟨hq, x, hx, y, hy, hxy⟩
      have heq : x = y := by by_contra hne; simp [hne] at hxy
      subst heq
      exact ⟨hq, x, Finset.mem_inter.mpr ⟨hx, hy⟩⟩
    · rintro ⟨hq, x, hx⟩
      rw [Finset.mem_inter] at hx
      exact ⟨hq, x, hx.1, x, hx.2, by simp⟩
  obtain ⟨L₁, hL₁, _, _, x, _, hcard, hball⟩ :=
    exists_mem_subset_card_ge_of_dist_le d hd_self hd_tri hL A hC (r := 0) hε hA hpairs'
  refine ⟨L₁, hL₁, x, hcard, fun j hj ↦ ?_⟩
  obtain ⟨y, hy, hyz⟩ := hball j hj
  have hyy : d y y ≤ 0 := by simp [hd_self]
  have hxy : d x y ≤ 0 := hyz y hyy
  have heq : x = y := by by_contra hne; simp [d, hne] at hxy
  exact heq ▸ hy

/-- **Iterated common-core extraction (set version)**: iterating the set common-element extraction
at most `C` times produces `L' ⊆ L` with `#L' ≥ (ε / C) ^ C * #L` and a common core `I : Finset α`
(`#I ≤ C`, `∀ j ∈ L', I ⊆ A j`) such that `A i ∩ A j = I` for at least `(1 - ε) * (#L')^2` pairs
`(i, j) ∈ L' ×ˢ L'`. -/
theorem exists_common_core_iterated {α β : Type*} [DecidableEq α]
    (L : Finset β) (A : β → Finset α) {C : ℕ} (hC : 1 ≤ C)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ C) (hA : ∀ i ∈ L, #(A i) ≤ C) :
    ∃ L' ⊆ L, ∃ I : Finset α,
      (ε / C) ^ C * (#L : ℝ) ≤ (#L' : ℝ) ∧
      #I ≤ C ∧
      (∀ j ∈ L', I ⊆ A j) ∧
      (1 - ε) * (#L' : ℝ) ^ 2 ≤ (#((L' ×ˢ L').filter fun q ↦ A q.1 ∩ A q.2 = I) : ℝ) := by
  classical
  have hratio_pos : 0 < ε / (C : ℝ) := div_pos hε_pos (Nat.cast_pos.mpr hC)
  -- Induct on the remaining core-growth budget `k = C - t`.
  have step : ∀ (k t : ℕ) (L_t : Finset β) (I_t : Finset α),
      L_t ⊆ L →
      t + k = C →
      (ε / C) ^ t * (#L : ℝ) ≤ (#L_t : ℝ) →
      #I_t = t →
      (∀ j ∈ L_t, I_t ⊆ A j) →
      ∃ L' ⊆ L, ∃ I : Finset α,
        (ε / C) ^ C * (#L : ℝ) ≤ (#L' : ℝ) ∧
        #I ≤ C ∧
        (∀ j ∈ L', I ⊆ A j) ∧
        (1 - ε) * (#L' : ℝ) ^ 2 ≤ (#((L' ×ˢ L').filter fun q ↦ A q.1 ∩ A q.2 = I) : ℝ) := by
    intro k
    induction k with
    | zero =>
      -- Step 1 (`k = 0`): `#I_t = C ≥ #(A j)`, so `A j = I_t` for every `j ∈ L_t`.
      intro t L_t I_t hL_sub htk hL_card hI_card hI_sub
      have htC : t = C := by omega
      subst htC
      refine ⟨L_t, hL_sub, I_t, hL_card, hI_card.le, hI_sub, ?_⟩
      have heq_all : (L_t ×ˢ L_t).filter (fun q ↦ A q.1 ∩ A q.2 = I_t) = L_t ×ˢ L_t := by
        rw [Finset.filter_eq_self]
        intro q hq
        rw [Finset.mem_product] at hq
        have hA1 : A q.1 = I_t := (Finset.eq_of_subset_of_card_le (hI_sub q.1 hq.1)
          ((hA q.1 (hL_sub hq.1)).trans_eq hI_card.symm)).symm
        have hA2 : A q.2 = I_t := (Finset.eq_of_subset_of_card_le (hI_sub q.2 hq.2)
          ((hA q.2 (hL_sub hq.2)).trans_eq hI_card.symm)).symm
        rw [hA1, hA2, Finset.inter_self]
      rw [heq_all, Finset.card_product, Nat.cast_mul, ← sq]
      nlinarith [sq_nonneg (#L_t : ℝ)]
    | succ k ih =>
      -- Step 2 (`k + 1`): either residual intersections drop below `ε * (#L_t)^2`, or grow `I_t`.
      intro t L_t I_t hL_sub htk hL_card hI_card hI_sub
      let R_t : β → Finset α := fun j ↦ A j \ I_t
      by_cases hstop :
          (#((L_t ×ˢ L_t).filter fun q ↦ (R_t q.1 ∩ R_t q.2).Nonempty) : ℝ) <
            ε * (#L_t : ℝ) ^ 2
      · have ht_le : t ≤ C := by omega
        exact ⟨L_t, hL_sub, I_t,
          ratio_pow_card_le hC hε_pos hε_le ht_le hL_card,
          hI_card.le.trans ht_le, hI_sub,
          card_inter_eq_ge_of_card_sdiff_inter_lt L_t A I_t hI_sub hstop⟩
      · have hpairs : ε * (#L_t : ℝ) ^ 2 ≤
            (#((L_t ×ˢ L_t).filter fun q ↦ (R_t q.1 ∩ R_t q.2).Nonempty) : ℝ) :=
          not_lt.mp hstop
        by_cases hLt_ne : L_t.Nonempty
        · have hR_le_C : ∀ j ∈ L_t, #(R_t j) ≤ C := fun j hj ↦
            (Finset.card_le_card Finset.sdiff_subset).trans (hA j (hL_sub hj))
          obtain ⟨L_next, hL_next_sub, x, hL_next_card, hx_mem⟩ :=
            exists_mem_subset_card_ge_of_inter_nonempty hLt_ne R_t hC hε_pos hR_le_C hpairs
          have hL_next_ne : L_next.Nonempty :=
            nonempty_of_pos_le_card (mul_pos hratio_pos (Nat.cast_pos.mpr hLt_ne.card_pos))
              hL_next_card
          obtain ⟨j₀, hj₀⟩ := hL_next_ne
          have hx_not : x ∉ I_t := (Finset.mem_sdiff.mp (hx_mem j₀ hj₀)).2
          refine ih (t + 1) L_next (insert x I_t) (hL_next_sub.trans hL_sub) (by omega)
            (ratio_pow_succ_card_le hε_pos hL_card hL_next_card)
            (by rw [Finset.card_insert_of_notMem hx_not, hI_card]) ?_
          intro j hj
          exact Finset.insert_subset_iff.mpr
            ⟨(Finset.mem_sdiff.mp (hx_mem j hj)).1, hI_sub j (hL_next_sub hj)⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hLt_ne
          subst hLt_ne
          have hpow0 : (ε / (C : ℝ)) ^ C * (#L : ℝ) ≤ 0 := by
            simpa using ratio_pow_card_le hC hε_pos hε_le (by omega : t ≤ C) hL_card
          refine ⟨∅, Finset.empty_subset L, ∅, by simpa using hpow0, by simp,
            by simp, by simp⟩
  exact step C 0 L ∅ (Finset.Subset.rfl) (zero_add C) (by simp) rfl fun _ _ ↦ Finset.empty_subset _

/-- **Iterated `3r`-ball cover extraction (discrete `ℕ`-distance)**: iterating the metric-entropy
common-element lemma at most `C` times yields `L' ⊆ L` of size at least `(ε / C) ^ C * #L`, a
center set `Φ : Finset α` with `#Φ ≤ C`, and residual subfamilies `R : β → Finset α` (`R j ⊆ A j`)
such that every removed element `y ∈ A j \ R j` has its `r`-ball contained in the `3r`-ball around
some `ψ ∈ Φ`, and at most `ε * (#L')^2` (and strictly fewer whenever `L'.Nonempty`) pairs
`(i, j) ∈ L' ×ˢ L'` admit `2r`-close elements across `R i` and `R j`. -/
theorem exists_ball_cover_iterated {α β : Type*} [DecidableEq α]
    (d : α → α → ℕ) (hd_self : ∀ x, d x x = 0) (hd_tri : ∀ x y z, d x z ≤ d x y + d y z)
    (L : Finset β) (A : β → Finset α) {C : ℕ} (hC : 1 ≤ C)
    {r : ℕ} {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ C) (hA : ∀ i ∈ L, #(A i) ≤ C) :
    ∃ L' ⊆ L, ∃ Φ : Finset α, ∃ R : β → Finset α,
      (ε / C) ^ C * (#L : ℝ) ≤ (#L' : ℝ) ∧
      #Φ ≤ C ∧
      (∀ j ∈ L', R j ⊆ A j ∧
        ∀ y ∈ A j \ R j, ∃ ψ ∈ Φ, ∀ z, d y z ≤ r → d ψ z ≤ 3 * r) ∧
      (#((L' ×ˢ L').filter fun q ↦ ∃ x ∈ R q.1, ∃ y ∈ R q.2, d x y ≤ 2 * r) : ℝ) ≤
        ε * (#L' : ℝ) ^ 2 ∧
      (L'.Nonempty →
        (#((L' ×ˢ L').filter fun q ↦ ∃ x ∈ R q.1, ∃ y ∈ R q.2, d x y ≤ 2 * r) : ℝ) <
          ε * (#L' : ℝ) ^ 2) := by
  classical
  obtain ⟨L', hL', Φ, R, hcard, hΦ, hcov, hle, hlt⟩ :=
    exists_ball_cover_iterated_real (fun x y ↦ (d x y : ℝ)) (fun x ↦ by simp [hd_self x])
      (fun x y z ↦ by
        simpa only [Nat.cast_add] using (Nat.cast_le (α := ℝ)).mpr (hd_tri x y z))
      L A hC (Nat.cast_nonneg r) hε_pos hε_le hA
  refine ⟨L', hL', Φ, R, hcard, hΦ, fun j hj ↦ ?_, ?_, ?_⟩
  · refine ⟨(hcov j hj).1, fun y hy ↦ ?_⟩
    obtain ⟨ψ, hψ, hyz⟩ := (hcov j hj).2 y hy
    refine ⟨ψ, hψ, fun z hz ↦ ?_⟩
    have hle' : (d ψ z : ℝ) ≤ 3 * (r : ℝ) := hyz z ((Nat.cast_le (α := ℝ)).mpr hz)
    exact (Nat.cast_le (α := ℝ)).mp (by simpa only [Nat.cast_mul, Nat.cast_ofNat] using hle')
  · convert hle using 2
    exact congrArg Finset.card (filter_nat_dist_cast_eq d L' R r)
  · intro hne
    convert hlt hne using 2
    exact congrArg Finset.card (filter_nat_dist_cast_eq d L' R r)

/-- **Iterated `3r`-ball cover extraction (`PseudoMetricSpace`)**: `PseudoMetricSpace` analogue of
`Finset.exists_ball_cover_iterated`, extracting `L' ⊆ L`, at most `C` centers `Φ : Finset α`, and
residual subfamilies `R j ⊆ A j` removing points whose closed `r`-balls lie in `3r`-balls around
`Φ`, leaving strictly fewer than `ε * (#L')^2` pairs (`≤` unconditionally) with `2r`-close points
between `R i` and `R j`. -/
theorem exists_ball_cover_iterated_pseudoMetric {α β : Type*} [DecidableEq α]
    [PseudoMetricSpace α] (L : Finset β) (A : β → Finset α) {C : ℕ} (hC : 1 ≤ C)
    {r ε : ℝ} (hr : 0 ≤ r) (hε_pos : 0 < ε) (hε_le : ε ≤ C) (hA : ∀ i ∈ L, #(A i) ≤ C) :
    ∃ L' ⊆ L, ∃ Φ : Finset α, ∃ R : β → Finset α,
      (ε / C) ^ C * (#L : ℝ) ≤ (#L' : ℝ) ∧
      #Φ ≤ C ∧
      (∀ j ∈ L', R j ⊆ A j ∧
        ∀ y ∈ A j \ R j, ∃ ψ ∈ Φ, Metric.closedBall y r ⊆ Metric.closedBall ψ (3 * r)) ∧
      by classical exact
        ((#((L' ×ˢ L').filter fun q ↦ ∃ x ∈ R q.1, ∃ y ∈ R q.2, dist x y ≤ 2 * r) : ℝ) ≤
          ε * (#L' : ℝ) ^ 2 ∧
        (L'.Nonempty →
          (#((L' ×ˢ L').filter fun q ↦ ∃ x ∈ R q.1, ∃ y ∈ R q.2, dist x y ≤ 2 * r) : ℝ) <
            ε * (#L' : ℝ) ^ 2)) := by
  obtain ⟨L', hL', Φ, R, hcard, hΦ, hcov, hle, hlt⟩ :=
    exists_ball_cover_iterated_real dist dist_self dist_triangle L A hC hr hε_pos hε_le hA
  refine ⟨L', hL', Φ, R, hcard, hΦ, fun j hj ↦ ?_, hle, hlt⟩
  refine ⟨(hcov j hj).1, fun y hy ↦ ?_⟩
  obtain ⟨ψ, hψ, hyz⟩ := (hcov j hj).2 y hy
  refine ⟨ψ, hψ, fun z hz ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_comm] at hz ⊢
  exact hyz z hz

end PublicLemmas

/-! ### Nontrivial Witnesses and Sharpness -/

section Witnesses

/-- Nontrivial positive witness for `Finset.exists_common_core_iterated`: on `α = Fin 3` and
`β = Fin 4` (`[Nontrivial]`), the family `{0, 1}, {0, 1}, {0, 2}, {1, 2}` of sets of size `2`
admits a nontrivial common-core extraction at `ε = 1 / 2`. -/
theorem exists_common_core_iterated_witness :
    let L : Finset (Fin 4) := Finset.univ
    let A : Fin 4 → Finset (Fin 3) := ![{0, 1}, {0, 1}, {0, 2}, {1, 2}]
    Nontrivial (Fin 3) ∧ Nontrivial (Fin 4) ∧
      ∃ L' ⊆ L, ∃ I : Finset (Fin 3),
        ((1 / 2 : ℝ) / 2) ^ 2 * (#L : ℝ) ≤ (#L' : ℝ) ∧
        #I ≤ 2 ∧
        (∀ j ∈ L', I ⊆ A j) ∧
        (1 - (1 / 2 : ℝ)) * (#L' : ℝ) ^ 2 ≤
          (#((L' ×ˢ L').filter fun q ↦ A q.1 ∩ A q.2 = I) : ℝ) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  exact exists_common_core_iterated Finset.univ ![{0, 1}, {0, 1}, {0, 2}, {1, 2}]
    (C := 2) (by decide) (ε := 1 / 2) (by norm_num) (by norm_num)
    fun i _ ↦ by fin_cases i <;> decide

/-- Nontrivial positive witness for `Finset.exists_ball_cover_iterated`: on `α = Fin 5` with the
grid metric `d x y = |x - y|` and `β = Fin 3` (`[Nontrivial]`), the family
`{0, 4}, {1, 4}, {0, 3}` of sets of size `2` satisfies the `r = 1` iterated ball-cover extraction
with `ε = 1 / 2`. -/
theorem exists_ball_cover_iterated_witness :
    let d : Fin 5 → Fin 5 → ℕ := fun x y ↦ Int.natAbs ((x : ℤ) - y)
    let L : Finset (Fin 3) := Finset.univ
    let A : Fin 3 → Finset (Fin 5) := ![{0, 4}, {1, 4}, {0, 3}]
    Nontrivial (Fin 5) ∧ Nontrivial (Fin 3) ∧
      ∃ L' ⊆ L, ∃ Φ : Finset (Fin 5), ∃ R : Fin 3 → Finset (Fin 5),
        ((1 / 2 : ℝ) / 2) ^ 2 * (#L : ℝ) ≤ (#L' : ℝ) ∧
        #Φ ≤ 2 ∧
        (∀ j ∈ L', R j ⊆ A j ∧
          ∀ y ∈ A j \ R j, ∃ ψ ∈ Φ, ∀ z, d y z ≤ 1 → d ψ z ≤ 3 * 1) ∧
        (#((L' ×ˢ L').filter fun q ↦ ∃ x ∈ R q.1, ∃ y ∈ R q.2, d x y ≤ 2 * 1) : ℝ) <
          (1 / 2 : ℝ) * (#L' : ℝ) ^ 2 := by
  dsimp only
  have hd_self : ∀ x : Fin 5, Int.natAbs ((x : ℤ) - x) = 0 := fun x ↦ by simp
  have hd_tri : ∀ x y z : Fin 5,
      Int.natAbs ((x : ℤ) - z) ≤ Int.natAbs ((x : ℤ) - y) + Int.natAbs ((y : ℤ) - z) :=
    fun x y z ↦ by
      have h := Int.natAbs_add_le ((x : ℤ) - y) ((y : ℤ) - z)
      rwa [sub_add_sub_cancel] at h
  obtain ⟨L', hL', Φ, R, hcard, hΦ, hcov, _, hlt⟩ :=
    exists_ball_cover_iterated (fun x y : Fin 5 ↦ Int.natAbs ((x : ℤ) - y))
      hd_self hd_tri Finset.univ ![{0, 4}, {1, 4}, {0, 3}]
      (C := 2) (by decide) (r := 1) (ε := 1 / 2) (by norm_num) (by norm_num)
      fun i _ ↦ by fin_cases i <;> decide
  have hne : L'.Nonempty := nonempty_of_pos_le_card (by norm_num) hcard
  exact ⟨inferInstance, inferInstance, L', hL', Φ, R, hcard, hΦ, hcov, by convert hlt hne⟩

/-- Nontrivial positive witness for `Finset.exists_ball_cover_iterated_pseudoMetric`: on `ℝ`
(`PseudoMetricSpace`) with `β = Fin 3`, the family `{0, 4}, {1, 4}, {0, 3}` satisfies the `r = 1`
iterated `PseudoMetricSpace` ball-cover extraction with `ε = 1 / 2`. -/
theorem exists_ball_cover_iterated_pseudoMetric_witness :
    let L : Finset (Fin 3) := Finset.univ
    let A : Fin 3 → Finset ℝ := ![{(0 : ℝ), 4}, {1, 4}, {0, 3}]
    Nontrivial ℝ ∧ Nontrivial (Fin 3) ∧
      ∃ L' ⊆ L, ∃ Φ : Finset ℝ, ∃ R : Fin 3 → Finset ℝ,
        ((1 / 2 : ℝ) / 2) ^ 2 * (#L : ℝ) ≤ (#L' : ℝ) ∧
        #Φ ≤ 2 ∧
        (∀ j ∈ L', R j ⊆ A j ∧
          ∀ y ∈ A j \ R j,
            ∃ ψ ∈ Φ, Metric.closedBall y 1 ⊆ Metric.closedBall ψ (3 * 1)) ∧
        by classical exact
          (#((L' ×ˢ L').filter fun q ↦ ∃ x ∈ R q.1, ∃ y ∈ R q.2, dist x y ≤ 2 * 1) : ℝ) <
            (1 / 2 : ℝ) * (#L' : ℝ) ^ 2 := by
  classical
  dsimp only
  have hA : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      #(![({0, 4} : Finset ℝ), {1, 4}, {0, 3}] i) ≤ 2 := by
    intro i _
    fin_cases i <;> exact Finset.card_le_two
  obtain ⟨L', hL', Φ, R, hcard, hΦ, hcov, _, hlt⟩ :=
    exists_ball_cover_iterated_pseudoMetric (Finset.univ : Finset (Fin 3))
      (![({0, 4} : Finset ℝ), {1, 4}, {0, 3}]) (C := 2) (by decide)
      (r := 1) (ε := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hA
  have hne : L'.Nonempty := nonempty_of_pos_le_card (by norm_num) hcard
  exact ⟨inferInstance, inferInstance, L', hL', Φ, R, hcard, hΦ, hcov, hlt hne⟩

/-- Sharpness witness for the `3r` ball-inclusion radius: on `Fin 4` with `d x y = |x - y|` and
`r = 1`, `x = 0`, `y = 2`, `z = 3` satisfy `d x y ≤ 2 * r` (overlapping `1`-balls) and `d y z ≤ r`,
yet `d x z = 3 > 2 * r`, so `3 * r` cannot be sharpened to `2 * r`. -/
theorem ball_cover_radius_three_sharp_witness :
    let d : Fin 4 → Fin 4 → ℕ := fun x y ↦ Int.natAbs ((x : ℤ) - y)
    Nontrivial (Fin 4) ∧
      ∃ x y z : Fin 4, d x y ≤ 2 * 1 ∧ d y z ≤ 1 ∧ 2 * 1 < d x z := by
  refine ⟨inferInstance, 0, 2, 3, ?_⟩
  decide

end Witnesses

end Finset
