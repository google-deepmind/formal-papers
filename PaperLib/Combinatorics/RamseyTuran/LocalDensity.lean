module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

import PaperLib.Combinatorics.ExtremalGraphTheory.BookGraph
import PaperLib.Combinatorics.RamseyTuran.SubsetEdges
import PaperLib.Combinatorics.RamseyTuran.Symmetrization

/-!
# Triangle-Free Local Density and Liu–Ma Edge Lower Bounds

This module proves two fundamental local-density inequalities for finite triangle-free simple
graphs in which every `m`-vertex subset induces a quadratic number of edges, together with
sharpness guards and tightness witnesses:

1. **Two-Independent-Set Triangle-Free Local Density Lemma**: if `1 ≤ m ≤ |V|` and every
   `m`-element subset of a triangle-free graph `G` induces at least `(2 / 9) * m²` edges, then `G`
   admits disjoint independent sets `A, B` with `0 < |A| + |B|` satisfying
   `|V| ≤ 2m/3 + 5t/8 - 2m²/(9t) ≤ m/3 + 3t/4` (where `t = |A| + |B|`). Consequently,
   `3 * |V| ≤ 4 * m` (equivalently `(3 / 4) * |V| ≤ m`) and `0 < 2m - |V|`.
2. **Liu–Ma Global Edge Lower Bound**: if `1 ≤ m ≤ |V|`, `(2 / 9) * m² ≤ q`, and every
   `m`-element subset of a triangle-free graph `G` induces at least `q` edges, then
   `(|V| * q) / (2m - |V|) ≤ e(G)`, proved by strong induction on `|V|` splitting at minimum
   degree `< |V| - m` vs. `≥ |V| - m`.
3. **Sharpness guards and tightness witnesses**:
   - Sharpness of `1 ≤ m` at `m = 0` on `⊥ : SimpleGraph (Fin 1)`.
   - Simultaneous tightness of both local-density bounds on `cycleGraph 4` (`n = 4, m = 3, q = 2`).
   - Strict-threshold Case-2 tightness on `turanGraph 6 2` (`K_{3, 3}`, `n = 6, m = 5, q = 6`),
     plus a non-tautology witness on `⊥ : SimpleGraph (Fin 4)`.

## Main declarations

- `SimpleGraph.CliqueFree.exists_disjoint_isIndepSet_local_density`: two-independent-set local
  density inequality for triangle-free graphs.
- `SimpleGraph.CliqueFree.three_mul_card_le_four_mul_of_local_density`,
  `SimpleGraph.CliqueFree.three_fourths_card_le_of_local_density`,
  `SimpleGraph.CliqueFree.two_mul_sub_card_pos_of_local_density`: ratio threshold `3|V| ≤ 4m` and
  denominator positivity `0 < 2m - |V|`.
- `SimpleGraph.CliqueFree.card_edgeFinset_ge_mul_div_two_mul_sub`,
  `SimpleGraph.CliqueFree.card_edgeFinset_ge_mul_div_two_mul_sub_nat`: Liu–Ma global edge lower
  bound for real and natural local thresholds `q ≥ (2 / 9) * m²`.
- `SimpleGraph.local_density_sharpness_zero`,
  `SimpleGraph.local_density_tight_cycleGraph_four`,
  `SimpleGraph.local_density_tight_turanGraph_six_two`,
  `SimpleGraph.local_density_non_tautology_bot_fin_four`: sharpness, tightness, and non-tautology
  witnesses.

## References

* Christian Reiher, *K_4-free graphs have sparse halves*, arXiv:2108.07297 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Finset

namespace SimpleGraph

/-! ### 1. Two-Independent-Set Triangle-Free Local Density Lemma -/

section TwoIndepLocalDensity

private lemma exists_subset_pair_card {α : Type*} {S : Finset α} {a b : ℕ}
    (h : a + b ≤ S.card) :
    ∃ X Y : Finset α, X ⊆ S ∧ Y ⊆ S ∧ Disjoint X Y ∧ X.card = a ∧ Y.card = b := by
  classical
  obtain ⟨X, hXS, hXa⟩ := Finset.exists_subset_card_eq (le_trans (Nat.le_add_right a b) h)
  have hb : b ≤ (S \ X).card := by
    rw [Finset.card_sdiff_of_subset hXS, hXa]
    omega
  obtain ⟨Y, hYSX, hYb⟩ := Finset.exists_subset_card_eq hb
  refine ⟨X, Y, hXS, hYSX.trans Finset.sdiff_subset, ?_, hXa, hYb⟩
  exact Finset.disjoint_left.mpr fun v hvX hvY ↦ (Finset.mem_sdiff.mp (hYSX hvY)).2 hvX

private lemma exists_vertex_four_ninths_le_degree {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (he : (2 / 9 : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ)) :
    ∃ x : V, (4 / 9 : ℝ) * (Fintype.card V : ℝ) ≤ (G.degree x : ℝ) := by
  by_contra h
  push Not at h
  have hne : (Finset.univ : Finset V).Nonempty :=
    Finset.card_pos.mp (by rw [Finset.card_univ]; exact Nat.pos_of_ne_zero (by omega))
  have hsum_lt :
      (∑ x : V, (G.degree x : ℝ)) <
        ∑ _x : V, (4 / 9 : ℝ) * (Fintype.card V : ℝ) :=
    Finset.sum_lt_sum_of_nonempty hne (fun x _ ↦ h x)
  have hhand : (∑ x : V, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  rw [hhand, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum_lt
  linarith

private lemma indepNum_gt_and_lt_m {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {m : ℕ} (hG : G.CliqueFree 3) (hm1 : 1 ≤ m)
    (hmn : m ≤ Fintype.card V)
    (hdense : ∀ X : Finset V, X.card = m →
      (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ))
    {A : Finset V} (hA_ind : G.IsIndepSet (A : Set V)) (hA_card : A.card = G.indepNum) :
    (4 / 9 : ℝ) * (Fintype.card V : ℝ) ≤ (A.card : ℝ) ∧ A.card < m := by
  have hG_edges : (2 / 9 : ℝ) * (Fintype.card V : ℝ) ^ 2 ≤ (G.edgeFinset.card : ℝ) :=
    G.real_mul_sq_le_card_edgeFinset_of_forall_card_eq hm1 hmn (by norm_num) hdense
  obtain ⟨x, hx⟩ := exists_vertex_four_ninths_le_degree (hm1.trans hmn) hG_edges
  have hNx_ind : G.IsIndepSet (G.neighborFinset x : Set V) := by
    rw [G.coe_neighborFinset]
    exact G.isIndepSet_neighborSet_of_triangleFree hG x
  have hdeg_le_A : G.degree x ≤ A.card := by
    rw [← G.card_neighborFinset_eq_degree, hA_card]
    exact hNx_ind.card_le_indepNum
  have hA_ge : (4 / 9 : ℝ) * (Fintype.card V : ℝ) ≤ (A.card : ℝ) :=
    hx.trans (Nat.cast_le.mpr hdeg_le_A)
  have hA_lt_m : A.card < m := by
    by_contra hge
    push Not at hge
    obtain ⟨X, hXA, hXm⟩ := Finset.exists_subset_card_eq hge
    have hX_ind : G.IsIndepSet (X : Set V) := hA_ind.mono (Finset.coe_subset.mpr hXA)
    have hX0 := G.card_edgeFinset_induce_eq_zero_of_isIndepSet hX_ind
    have hXd := hdense X hXm
    rw [hX0, Nat.cast_zero] at hXd
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    nlinarith
  exact ⟨hA_ge, hA_lt_m⟩

private lemma second_indep_lower_bounds {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} (hG : G.CliqueFree 3) (hm1 : 1 ≤ m)
    (hmn : m ≤ Fintype.card V)
    (hdense : ∀ X : Finset V, X.card = m →
      (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ))
    {A B : Finset V} (hA_ind : G.IsIndepSet (A : Set V)) (hA_lt_m : A.card < m)
    (hA_ge : (4 / 9 : ℝ) * (Fintype.card V : ℝ) ≤ (A.card : ℝ))
    (hB_sub : B ⊆ Aᶜ) (hB_ind : G.IsIndepSet (B : Set V))
    (hB_card : B.card = (G.induce ((Aᶜ : Finset V) : Set V)).indepNum) :
    (Fintype.card V : ℝ) / 3 ≤ (B.card : ℝ) ∧
      2 * Fintype.card V < A.card + 2 * B.card + m ∧
      12 * (Fintype.card V : ℝ) + 4 * (m : ℝ) <
        21 * ((A.card + B.card : ℕ) : ℝ) := by
  set n := Fintype.card V
  set k' := m - A.card
  have hk'1 : 1 ≤ k' := by omega
  have hAc_card : Aᶜ.card = n - A.card := Finset.card_compl A
  have hk'_le : k' ≤ Aᶜ.card := by omega
  have hdisj : Disjoint A Aᶜ := disjoint_compl_right
  have hAW : ∀ W ∈ Aᶜ.powersetCard k',
      (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤
        ((G.induce ((A ∪ W : Finset V) : Set V)).edgeFinset.card : ℝ) := by
    intro W hW
    obtain ⟨hWsub, hWk'⟩ := Finset.mem_powersetCard.mp hW
    have hAW_card : (A ∪ W).card = m := by
      rw [Finset.card_union_of_disjoint (hdisj.mono_right hWsub), hWk']
      omega
    exact hdense (A ∪ W) hAW_card
  have hA_edges : (G.induce (A : Set V)).edgeFinset.card = 0 :=
    G.card_edgeFinset_induce_eq_zero_of_isIndepSet hA_ind
  have hn_sub_A_pos : (0 : ℝ) < (n : ℝ) - (A.card : ℝ) := by
    have : A.card < n := lt_of_lt_of_le hA_lt_m hmn
    have : (A.card : ℝ) < (n : ℝ) := Nat.cast_lt.mpr this
    linarith
  have hm_sub_A_pos : (0 : ℝ) < (m : ℝ) - (A.card : ℝ) := by
    have : (A.card : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hA_lt_m
    linarith
  have hAc_cast : (Aᶜ.card : ℝ) = (n : ℝ) - (A.card : ℝ) := by
    rw [hAc_card, Nat.cast_sub (le_trans hA_lt_m.le hmn)]
  have hk'_cast : (k' : ℝ) = (m : ℝ) - (A.card : ℝ) := by
    rw [Nat.cast_sub hA_lt_m.le]
  set lam : ℝ := ((m : ℝ) - (A.card : ℝ)) / ((n : ℝ) - (A.card : ℝ))
  have hlam_pos : 0 < lam := div_pos hm_sub_A_pos hn_sub_A_pos
  have havg :
      (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤
        lam * (G.cutEdgeCount A Aᶜ : ℝ) +
          lam ^ 2 * ((G.induce ((Aᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) := by
    rcases eq_or_lt_of_le hk'1 with hk'eq | hk'2
    · have h1 := G.le_card_edgeFinset_induce_add_div_cut_of_forall_powersetCard_one
        hdisj (by omega : 1 ≤ Aᶜ.card) (by simpa [← hk'eq] using hAW)
      rw [hA_edges, Nat.cast_zero, zero_add, hAc_cast] at h1
      have hlam_eq : lam = 1 / ((n : ℝ) - (A.card : ℝ)) := by
        have hk'1_real : (m : ℝ) - (A.card : ℝ) = 1 := by
          rw [← hk'_cast, ← hk'eq]; norm_num
        simp only [lam, hk'1_real]
      have hterm :
          lam * (G.cutEdgeCount A Aᶜ : ℝ) =
            (G.cutEdgeCount A Aᶜ : ℝ) / ((n : ℝ) - (A.card : ℝ)) := by
        rw [hlam_eq, one_div_mul_eq_div]
      have hsq_nonneg :
          0 ≤ lam ^ 2 * ((G.induce ((Aᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) :=
        mul_nonneg (sq_nonneg lam) (Nat.cast_nonneg _)
      linarith
    · have h2 := G.le_card_edgeFinset_induce_add_div_mul_cut_of_forall_powersetCard
        hdisj hk'2 hk'_le hAW
      rw [hA_edges, Nat.cast_zero, zero_add, hAc_cast, hk'_cast] at h2
      have hAc1_pos : (0 : ℝ) < ((n : ℝ) - (A.card : ℝ)) - 1 := by
        have : 2 ≤ Aᶜ.card := le_trans hk'2 hk'_le
        have : (2 : ℝ) ≤ (Aᶜ.card : ℝ) := Nat.cast_le.mpr this
        linarith [hAc_cast]
      have hratio :
          ((m : ℝ) - (A.card : ℝ)) * (((m : ℝ) - (A.card : ℝ)) - 1) /
              (((n : ℝ) - (A.card : ℝ)) * (((n : ℝ) - (A.card : ℝ)) - 1)) ≤ lam ^ 2 := by
        have hden1 : 0 < ((n : ℝ) - (A.card : ℝ)) * (((n : ℝ) - (A.card : ℝ)) - 1) :=
          mul_pos hn_sub_A_pos hAc1_pos
        have hden2 : 0 < ((n : ℝ) - (A.card : ℝ)) ^ 2 := sq_pos_of_pos hn_sub_A_pos
        rw [show lam ^ 2 = ((m : ℝ) - (A.card : ℝ)) ^ 2 / ((n : ℝ) - (A.card : ℝ)) ^ 2 by
          simp only [lam, div_pow]]
        rw [div_le_div_iff₀ hden1 hden2]
        have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
        have hfac :
            ((m : ℝ) - (A.card : ℝ)) ^ 2 *
                (((n : ℝ) - (A.card : ℝ)) * (((n : ℝ) - (A.card : ℝ)) - 1)) -
              ((m : ℝ) - (A.card : ℝ)) * (((m : ℝ) - (A.card : ℝ)) - 1) *
                ((n : ℝ) - (A.card : ℝ)) ^ 2 =
            ((m : ℝ) - (A.card : ℝ)) * ((n : ℝ) - (A.card : ℝ)) * ((n : ℝ) - (m : ℝ)) := by ring
        have hnonneg :
            0 ≤ ((m : ℝ) - (A.card : ℝ)) * ((n : ℝ) - (A.card : ℝ)) * ((n : ℝ) - (m : ℝ)) :=
          mul_nonneg (mul_nonneg hm_sub_A_pos.le hn_sub_A_pos.le) (by linarith)
        linarith
      have hmul := mul_le_mul_of_nonneg_right hratio
        (Nat.cast_nonneg ((G.induce ((Aᶜ : Finset V) : Set V)).edgeFinset.card))
      linarith
  have hcut_le : (G.cutEdgeCount A Aᶜ : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by
    have h := hG.cutEdgeCount_le_mul_indepNum_induce A Aᶜ
    rw [← hB_card] at h
    exact_mod_cast h
  have hAc_edges_le :
      ((G.induce ((Aᶜ : Finset V) : Set V)).edgeFinset.card : ℝ) ≤
        ((n : ℝ) - (A.card : ℝ) - (B.card : ℝ)) * (B.card : ℝ) := by
    have h := hG.card_edgeFinset_induce_le_sub_mul_of_isIndepSet hB_sub hB_ind hB_card.ge
    have hBAc : B.card ≤ Aᶜ.card := Finset.card_le_card hB_sub
    have hcast :
        (((Aᶜ.card - B.card) * B.card : ℕ) : ℝ) =
          ((n : ℝ) - (A.card : ℝ) - (B.card : ℝ)) * (B.card : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_sub hBAc, hAc_cast]
    exact (Nat.cast_le.mpr h).trans_eq hcast
  have hquad :
      (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤
        lam * ((A.card : ℝ) * (B.card : ℝ)) +
          lam ^ 2 * (((n : ℝ) - (A.card : ℝ) - (B.card : ℝ)) * (B.card : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left hcut_le hlam_pos.le
    have h2 := mul_le_mul_of_nonneg_left hAc_edges_le (sq_nonneg lam)
    linarith
  have hlam_eq_m : (A.card : ℝ) + lam * ((n : ℝ) - (A.card : ℝ)) = (m : ℝ) := by
    simp only [lam]
    field_simp [hn_sub_A_pos.ne']
    ring
  have hprod_nonneg :
      0 ≤ (lam * (B.card : ℝ) - (m : ℝ) / 3) * (2 * (m : ℝ) / 3 - lam * (B.card : ℝ)) := by
    have hident :
        lam * ((A.card : ℝ) * (B.card : ℝ)) +
            lam ^ 2 * (((n : ℝ) - (A.card : ℝ) - (B.card : ℝ)) * (B.card : ℝ)) =
          lam * (B.card : ℝ) * ((A.card : ℝ) + lam * ((n : ℝ) - (A.card : ℝ))) -
            (lam * (B.card : ℝ)) ^ 2 := by ring
    rw [hident, hlam_eq_m] at hquad
    nlinarith
  have hlamB_ge : (m : ℝ) / 3 ≤ lam * (B.card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
    have hneg : (lam * (B.card : ℝ) - (m : ℝ) / 3) * (2 * (m : ℝ) / 3 - lam * (B.card : ℝ)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith)
    linarith
  have hB_ge_frac :
      (m : ℝ) * ((n : ℝ) - (A.card : ℝ)) / (3 * ((m : ℝ) - (A.card : ℝ))) ≤ (B.card : ℝ) := by
    rw [div_le_iff₀ (by linarith : (0 : ℝ) < 3 * ((m : ℝ) - (A.card : ℝ)))]
    have hmul := mul_le_mul_of_nonneg_right hlamB_ge hn_sub_A_pos.le
    have hcancel : lam * (B.card : ℝ) * ((n : ℝ) - (A.card : ℝ)) =
        ((m : ℝ) - (A.card : ℝ)) * (B.card : ℝ) := by
      simp only [lam]
      field_simp [hn_sub_A_pos.ne']
    rw [hcancel] at hmul
    linarith
  have hB_ge_n3 : (n : ℝ) / 3 ≤ (B.card : ℝ) := by
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    have hfrac_ge : (n : ℝ) / 3 ≤
        (m : ℝ) * ((n : ℝ) - (A.card : ℝ)) / (3 * ((m : ℝ) - (A.card : ℝ))) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      nlinarith
    exact hfrac_ge.trans hB_ge_frac
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hm1.trans hmn)
  have hA_gt_two_thirds : (2 / 3 : ℝ) * ((n : ℝ) - (A.card : ℝ)) < (A.card : ℝ) := by
    linarith
  have hamgm :
      (4 / 3 : ℝ) * ((n : ℝ) - (A.card : ℝ)) <
        ((m : ℝ) - (A.card : ℝ)) +
          2 * (A.card : ℝ) * ((n : ℝ) - (A.card : ℝ)) / (3 * ((m : ℝ) - (A.card : ℝ))) := by
    have hstep1 :
        4 * ((n : ℝ) - (A.card : ℝ)) ^ 2 / (9 * ((m : ℝ) - (A.card : ℝ))) <
          2 * (A.card : ℝ) * ((n : ℝ) - (A.card : ℝ)) / (3 * ((m : ℝ) - (A.card : ℝ))) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      have hfac :
          2 * (A.card : ℝ) * ((n : ℝ) - (A.card : ℝ)) * (9 * ((m : ℝ) - (A.card : ℝ))) -
            4 * ((n : ℝ) - (A.card : ℝ)) ^ 2 * (3 * ((m : ℝ) - (A.card : ℝ))) =
          6 * ((m : ℝ) - (A.card : ℝ)) * ((n : ℝ) - (A.card : ℝ)) *
            (3 * (A.card : ℝ) - 2 * ((n : ℝ) - (A.card : ℝ))) := by ring
      have hpos :
          0 < 6 * ((m : ℝ) - (A.card : ℝ)) * ((n : ℝ) - (A.card : ℝ)) *
            (3 * (A.card : ℝ) - 2 * ((n : ℝ) - (A.card : ℝ))) :=
        mul_pos (mul_pos (mul_pos (by norm_num) hm_sub_A_pos) hn_sub_A_pos) (by linarith)
      linarith
    have hstep2 :
        (4 / 3 : ℝ) * ((n : ℝ) - (A.card : ℝ)) ≤
          ((m : ℝ) - (A.card : ℝ)) +
            4 * ((n : ℝ) - (A.card : ℝ)) ^ 2 / (9 * ((m : ℝ) - (A.card : ℝ))) := by
      have hsq : 0 ≤ (3 * ((m : ℝ) - (A.card : ℝ)) - 2 * ((n : ℝ) - (A.card : ℝ))) ^ 2 :=
        sq_nonneg _
      have hden : 0 < 9 * ((m : ℝ) - (A.card : ℝ)) := by linarith
      rw [← sub_nonneg]
      have hcomb :
          ((m : ℝ) - (A.card : ℝ)) +
              4 * ((n : ℝ) - (A.card : ℝ)) ^ 2 / (9 * ((m : ℝ) - (A.card : ℝ))) -
            (4 / 3 : ℝ) * ((n : ℝ) - (A.card : ℝ)) =
          (3 * ((m : ℝ) - (A.card : ℝ)) - 2 * ((n : ℝ) - (A.card : ℝ))) ^ 2 /
            (9 * ((m : ℝ) - (A.card : ℝ))) := by
        field_simp [hm_sub_A_pos.ne']
        ring
      rw [hcomb]
      exact div_nonneg hsq hden.le
    linarith
  have hsum_gt_real : 2 * (n : ℝ) < (A.card : ℝ) + 2 * (B.card : ℝ) + (m : ℝ) := by
    have hid :
        (A.card : ℝ) + 2 * ((m : ℝ) * ((n : ℝ) - (A.card : ℝ)) /
            (3 * ((m : ℝ) - (A.card : ℝ)))) + (m : ℝ) =
          2 * (n : ℝ) / 3 + 4 * (A.card : ℝ) / 3 + ((m : ℝ) - (A.card : ℝ)) +
            2 * (A.card : ℝ) * ((n : ℝ) - (A.card : ℝ)) / (3 * ((m : ℝ) - (A.card : ℝ))) := by
      field_simp [hm_sub_A_pos.ne']
      ring
    linarith
  have hsum_gt : 2 * n < A.card + 2 * B.card + m := by
    exact_mod_cast hsum_gt_real
  have h21t : 12 * (n : ℝ) + 4 * (m : ℝ) < 21 * ((A.card + B.card : ℕ) : ℝ) := by
    have hmn_r : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    push_cast
    linarith
  exact ⟨hB_ge_n3, hsum_gt, h21t⟩

private lemma degreeIn_W0_le_via_isolating {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.CliqueFree 3)
    {A B X Y W0 : Finset V}
    (hB_sub : B ⊆ Aᶜ)
    (hB_card : B.card = (G.induce ((Aᶜ : Finset V) : Set V)).indepNum)
    (hX_sub : X ⊆ B) (hY_sub : Y ⊆ B) (hXY : Disjoint X Y)
    {M : (G.induce ((Aᶜ : Finset V) : Set V)).Subgraph}
    (hH_indep :
      ((G.induce ((Aᶜ : Finset V) : Set V)).isolateSet
          (((B.subtype (· ∈ Aᶜ) : Finset ((Aᶜ : Finset V) : Set V)) :
            Set ((Aᶜ : Finset V) : Set V)) \ M.verts)).indepNum =
        (G.induce ((Aᶜ : Finset V) : Set V)).indepNum)
    (hX_unmatched :
      ∀ (x : V) (hx : x ∈ X), (⟨x, hB_sub (hX_sub hx)⟩ : ((Aᶜ : Finset V) : Set V)) ∉ M.verts)
    (hY_unmatched :
      ∀ (y : V) (hy : y ∈ Y), (⟨y, hB_sub (hY_sub hy)⟩ : ((Aᶜ : Finset V) : Set V)) ∉ M.verts)
    (hW0 : W0 = (Finset.univ \ (A ∪ X ∪ Y))) :
    ∀ a ∈ A, G.degreeIn W0 a + X.card + Y.card ≤ B.card := by
  intro a _ha
  let Ac : Set V := ((Aᶜ : Finset V) : Set V)
  let G1 := G.induce Ac
  let B1 : Finset Ac := B.subtype (· ∈ Aᶜ)
  let U : Set Ac := (B1 : Set Ac) \ M.verts
  let H := G1.isolateSet U
  have hW0_sub_Ac : W0 ⊆ Aᶜ := by
    intro v hv
    rw [hW0, Finset.mem_sdiff] at hv
    exact Finset.mem_compl.mpr fun hvA ↦
      hv.2 (Finset.mem_union_left Y (Finset.mem_union_left X hvA))
  let Na : Finset Ac := (G.neighborFinsetIn W0 a).subtype (· ∈ Aᶜ)
  let X1 : Finset Ac := X.subtype (· ∈ Aᶜ)
  let Y1 : Finset Ac := Y.subtype (· ∈ Aᶜ)
  have hNa_card : Na.card = G.degreeIn W0 a := by
    rw [G.degreeIn_def]
    refine Finset.card_bij (fun u _ ↦ u.val)
      (fun u hu ↦ Finset.mem_subtype.mp hu)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, hW0_sub_Ac (G.neighborFinsetIn_subset W0 a hw)⟩,
        Finset.mem_subtype.mpr hw, rfl⟩)
  have hX1_card : X1.card = X.card := by
    refine Finset.card_bij (fun u _ ↦ u.val)
      (fun u hu ↦ Finset.mem_subtype.mp hu)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, hB_sub (hX_sub hw)⟩, Finset.mem_subtype.mpr hw, rfl⟩)
  have hY1_card : Y1.card = Y.card := by
    refine Finset.card_bij (fun u _ ↦ u.val)
      (fun u hu ↦ Finset.mem_subtype.mp hu)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun w hw ↦ ⟨⟨w, hB_sub (hY_sub hw)⟩, Finset.mem_subtype.mpr hw, rfl⟩)
  have hX1_U : ∀ u ∈ X1, u ∈ U := fun u hu ↦ by
    have huX : u.val ∈ X := Finset.mem_subtype.mp hu
    exact ⟨Finset.mem_coe.mpr (Finset.mem_subtype.mpr (hX_sub huX)),
      by simpa using hX_unmatched u.val huX⟩
  have hY1_U : ∀ u ∈ Y1, u ∈ U := fun u hu ↦ by
    have huY : u.val ∈ Y := Finset.mem_subtype.mp hu
    exact ⟨Finset.mem_coe.mpr (Finset.mem_subtype.mpr (hY_sub huY)),
      by simpa using hY_unmatched u.val huY⟩
  have hdisj_Na_X1 : Disjoint Na X1 := Finset.disjoint_left.mpr fun u huNa huX ↦ by
    have huW0 : u.val ∈ W0 := (G.mem_neighborFinsetIn.mp (Finset.mem_subtype.mp huNa)).1
    have huX' : u.val ∈ X := Finset.mem_subtype.mp huX
    rw [hW0, Finset.mem_sdiff] at huW0
    exact huW0.2 (Finset.mem_union_left Y (Finset.mem_union_right A huX'))
  have hdisj_Na_Y1 : Disjoint Na Y1 := Finset.disjoint_left.mpr fun u huNa huY ↦ by
    have huW0 : u.val ∈ W0 := (G.mem_neighborFinsetIn.mp (Finset.mem_subtype.mp huNa)).1
    have huY' : u.val ∈ Y := Finset.mem_subtype.mp huY
    rw [hW0, Finset.mem_sdiff] at huW0
    exact huW0.2 (Finset.mem_union_right (A ∪ X) huY')
  have hdisj_X1_Y1 : Disjoint X1 Y1 := Finset.disjoint_left.mpr fun u huX huY ↦
    Finset.disjoint_left.mp hXY (Finset.mem_subtype.mp huX) (Finset.mem_subtype.mp huY)
  have hI_indep : H.IsIndepSet ((Na ∪ X1 ∪ Y1 : Finset Ac) : Set Ac) := by
    intro u hu v hv huv hadj
    have hu' : u ∈ Na ∨ u ∈ X1 ∨ u ∈ Y1 := by simpa [or_assoc] using hu
    have hv' : v ∈ Na ∨ v ∈ X1 ∨ v ∈ Y1 := by simpa [or_assoc] using hv
    rcases hu' with huNa | huX | huY
    · rcases hv' with hvNa | hvX | hvY
      · have hau : G.Adj a u.val := (G.mem_neighborFinsetIn.mp (Finset.mem_subtype.mp huNa)).2
        have hav : G.Adj a v.val := (G.mem_neighborFinsetIn.mp (Finset.mem_subtype.mp hvNa)).2
        have huvG : G.Adj u.val v.val := G1.isolateSet_le U hadj
        exact G.isIndepSet_neighborSet_of_triangleFree hG a hau hav
          (Subtype.coe_ne_coe.mpr huv) huvG
      · exact (G1.isolateSet_adj.mp hadj).2.1 (hX1_U v hvX)
      · exact (G1.isolateSet_adj.mp hadj).2.1 (hY1_U v hvY)
    · exact (G1.isolateSet_adj.mp hadj).1 (hX1_U u huX)
    · exact (G1.isolateSet_adj.mp hadj).1 (hY1_U u huY)
  have hcard_le : (Na ∪ X1 ∪ Y1).card ≤ H.indepNum := hI_indep.card_le_indepNum
  have hcard_union : (Na ∪ X1 ∪ Y1).card = Na.card + X1.card + Y1.card := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_Na_Y1, hdisj_X1_Y1⟩),
      Finset.card_union_of_disjoint hdisj_Na_X1]
  have h_all : Na.card + X1.card + Y1.card ≤ B.card := by
    rw [← hcard_union, hB_card, ← hH_indep]
    exact hcard_le
  rw [hNa_card, hX1_card, hY1_card] at h_all
  exact h_all

private lemma algebra_two_indep_finish {n m a b : ℝ} (hn_m : m ≤ n) (hb_le_a : b ≤ a)
    (ht_le_n : a + b ≤ n) (ht_pos : 0 < a + b)
    (h21t : 12 * n + 4 * m < 21 * (a + b))
    (hmain : (2 / 9 : ℝ) * m ^ 2 ≤
      (a + 2 * b + m - 2 * n) * a + a * (n - a - b) + (n - a - b) ^ 2) :
    n ≤ 2 * m / 3 + 5 * (a + b) / 8 - 2 * m ^ 2 / (9 * (a + b)) ∧
      2 * m / 3 + 5 * (a + b) / 8 - 2 * m ^ 2 / (9 * (a + b)) ≤ m / 3 + 3 * (a + b) / 4 := by
  set t := a + b
  have hident :
      4 * ((a + 2 * b + m - 2 * n) * a + a * (n - a - b)) =
        t * (t + 2 * m - 2 * n) - (a - b) * (a - b - 2 * m + 2 * n) := by
    simp only [t]; ring
  have hdiff_nonneg : 0 ≤ (a - b) * (a - b - 2 * m + 2 * n) :=
    mul_nonneg (by linarith) (by linarith)
  have ht_bound : (2 / 9 : ℝ) * m ^ 2 ≤ t * (t + 2 * m - 2 * n) / 4 + (n - t) ^ 2 := by
    have : (a + 2 * b + m - 2 * n) * a + a * (n - a - b) ≤ t * (t + 2 * m - 2 * n) / 4 := by
      linarith
    have hnt : n - a - b = n - t := by simp only [t]; ring
    rw [hnt] at hmain
    linarith
  have hsq_factor : (3 * t - 4 * m) ^ 2 ≤ (21 * t - 4 * m - 12 * n) * (9 * t + 4 * m - 12 * n) := by
    nlinarith
  have hfac1_pos : 0 < 21 * t - 4 * m - 12 * n := by linarith
  have hfac2_nonneg : 0 ≤ 9 * t + 4 * m - 12 * n := by
    by_contra hlt
    push Not at hlt
    have hneg : (21 * t - 4 * m - 12 * n) * (9 * t + 4 * m - 12 * n) < 0 :=
      mul_neg_of_pos_of_neg hfac1_pos hlt
    nlinarith [sq_nonneg (3 * t - 4 * m)]
  have hfac1_le : 21 * t - 4 * m - 12 * n ≤ 6 * t := by linarith
  have h6t : (3 * t - 4 * m) ^ 2 ≤ 6 * t * (9 * t + 4 * m - 12 * n) :=
    hsq_factor.trans (mul_le_mul_of_nonneg_right hfac1_le hfac2_nonneg)
  have h72t_pos : 0 < 72 * t := by linarith
  have hmid_eq :
      2 * m / 3 + 5 * t / 8 - 2 * m ^ 2 / (9 * t) =
        m / 3 + 3 * t / 4 - (3 * t - 4 * m) ^ 2 / (72 * t) := by
    field_simp [ht_pos.ne']
    ring
  refine ⟨?_, ?_⟩
  · rw [hmid_eq]
    have hdiv : (3 * t - 4 * m) ^ 2 / (72 * t) ≤ (6 * t * (9 * t + 4 * m - 12 * n)) / (72 * t) :=
      div_le_div_of_nonneg_right h6t h72t_pos.le
    have hsimp : (6 * t * (9 * t + 4 * m - 12 * n)) / (72 * t) = m / 3 + 3 * t / 4 - n := by
      field_simp [ht_pos.ne']
      ring
    linarith
  · rw [hmid_eq]
    have hnonneg : 0 ≤ (3 * t - 4 * m) ^ 2 / (72 * t) :=
      div_nonneg (sq_nonneg _) h72t_pos.le
    linarith

/-- **Two-Independent-Set Triangle-Free Local Density Lemma.** Let `G` be a finite triangle-free
simple graph on `|V|` vertices and `1 ≤ m ≤ |V|` be such that every `m`-element vertex subset
induces at least `(2 / 9) * m²` edges. Then there exist disjoint independent sets `A, B ⊆ V` with
`0 < A.card + B.card` satisfying
`|V| ≤ 2m/3 + 5t/8 - 2m²/(9t) ≤ m/3 + 3t/4` for `t = A.card + B.card`. -/
theorem CliqueFree.exists_disjoint_isIndepSet_local_density {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hG : G.CliqueFree 3) (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card V)
    (hdense : ∀ X : Finset V, X.card = m →
      (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    ∃ A B : Finset V,
      Disjoint A B ∧
      G.IsIndepSet (A : Set V) ∧
      G.IsIndepSet (B : Set V) ∧
      0 < A.card + B.card ∧
      (Fintype.card V : ℝ) ≤
        (2 * (m : ℝ)) / 3 + (5 * ((A.card + B.card : ℕ) : ℝ)) / 8 -
          (2 * (m : ℝ) ^ 2) / (9 * ((A.card + B.card : ℕ) : ℝ)) ∧
      (2 * (m : ℝ)) / 3 + (5 * ((A.card + B.card : ℕ) : ℝ)) / 8 -
          (2 * (m : ℝ) ^ 2) / (9 * ((A.card + B.card : ℕ) : ℝ)) ≤
        (m : ℝ) / 3 + (3 * ((A.card + B.card : ℕ) : ℝ)) / 4 := by
  classical
  set n := Fintype.card V
  obtain ⟨A, hA_nind⟩ := G.exists_isNIndepSet_indepNum
  have hA_ind : G.IsIndepSet (A : Set V) := hA_nind.isIndepSet
  have hA_card : A.card = G.indepNum := hA_nind.card_eq
  obtain ⟨hA_ge, hA_lt_m⟩ := indepNum_gt_and_lt_m hG hm1 hmn hdense hA_ind hA_card
  set Ac : Set V := ((Aᶜ : Finset V) : Set V)
  set G1 := G.induce Ac
  obtain ⟨B1, hB1_nind⟩ := G1.exists_isNIndepSet_indepNum
  let B : Finset V := B1.map ⟨Subtype.val, Subtype.val_injective⟩
  have hB_sub : B ⊆ Aᶜ := fun v hv ↦ by
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hv
    exact u.property
  have hB_card : B.card = G1.indepNum := by
    rw [Finset.card_map, hB1_nind.card_eq]
  have hB_ind : G.IsIndepSet (B : Set V) := by
    intro x hx y hy hne hadj
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hx)
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hy)
    exact hB1_nind.isIndepSet hu hv (fun h ↦ hne (congrArg Subtype.val h)) hadj
  have hdisj_AB : Disjoint A B := disjoint_compl_right.mono_right hB_sub
  obtain ⟨_hB_ge_n3, hsum_gt, h21t⟩ :=
    second_indep_lower_bounds hG hm1 hmn hdense hA_ind hA_lt_m hA_ge hB_sub hB_ind hB_card
  have hB1_eq : (B.subtype (· ∈ Aᶜ) : Finset Ac) = B1 := by
    ext u
    simp only [Finset.mem_subtype, B, Finset.mem_map, Function.Embedding.coeFn_mk]
    exact ⟨fun ⟨v, hv, hEq⟩ ↦ (Subtype.ext hEq) ▸ hv, fun hu ↦ ⟨u, hu, rfl⟩⟩
  obtain ⟨M, hM_max⟩ :=
    exists_isMaxBipartiteMatchingBetween G1 (disjoint_compl_left (a := (B1 : Set Ac)))
  have hH_indep : (G1.isolateSet ((B1 : Set Ac) \ M.verts)).indepNum = G1.indepNum :=
    indepNum_isolateSet_sdiff_verts_eq hB1_nind.isIndepSet hB1_nind.card_eq hM_max
  rw [← hB1_eq] at hH_indep
  let B_unmatched : Finset V := B.filter fun v ↦
    if hv : v ∈ Aᶜ then (⟨v, hv⟩ : Ac) ∉ M.verts else False
  have hB_unmatched_sub : B_unmatched ⊆ B := Finset.filter_subset _ _
  have hM_verts_inter_le : (M.verts ∩ (B1 : Set Ac)).ncard ≤ n - A.card - B.card := by
    rw [hM_max.isBipartiteMatchingBetween.ncard_verts_inter_right]
    have hle := hM_max.isBipartiteMatchingBetween.ncard_edgeSet_le_left
    have hcompl_eq : ((B1 : Set Ac)ᶜ : Set Ac) = ((B1ᶜ : Finset Ac) : Set Ac) :=
      (Finset.coe_compl B1).symm
    rw [hcompl_eq, Set.ncard_coe_finset, Finset.card_compl] at hle
    have hcard_Ac : Fintype.card Ac = n - A.card := by
      rw [show Fintype.card Ac = Aᶜ.card from Fintype.card_coe Aᶜ, Finset.card_compl]
    have hB1_card : B1.card = B.card := (Finset.card_map _).symm
    omega
  have hAB_le : A.card + B.card ≤ n := by
    have := Finset.card_le_univ (A ∪ B)
    rwa [Finset.card_union_of_disjoint hdisj_AB] at this
  have hB_unmatched_card : A.card + 2 * B.card - n ≤ B_unmatched.card := by
    let B_matched : Finset V := B \ B_unmatched
    let Bm1 : Finset Ac := B_matched.subtype (· ∈ Aᶜ)
    have hBm1_set : (Bm1 : Set Ac) = M.verts ∩ (B1 : Set Ac) := by
      ext u
      simp only [Bm1, B_matched, Finset.mem_coe, Finset.mem_subtype, Finset.mem_sdiff,
        Set.mem_inter_iff]
      constructor
      · rintro ⟨huB, huNotU⟩
        have huM : u ∈ M.verts := by
          by_contra hnotM
          exact huNotU (Finset.mem_filter.mpr ⟨huB, by simp [hnotM]⟩)
        have huB1 : u ∈ B1 := by
          rw [← hB1_eq]; exact Finset.mem_subtype.mpr huB
        exact ⟨huM, huB1⟩
      · rintro ⟨huM, huB1⟩
        have huB : u.val ∈ B := Finset.mem_map.mpr ⟨u, huB1, rfl⟩
        refine ⟨huB, fun huU ↦ ?_⟩
        have hspec := (Finset.mem_filter.mp huU).2
        simp [huM] at hspec
    have hBm1_card : B_matched.card = Bm1.card := by
      refine Finset.card_bij (fun v hv ↦ (⟨v, hB_sub (Finset.mem_sdiff.mp hv).1⟩ : Ac)) ?_ ?_ ?_
      · intro v hv; exact Finset.mem_subtype.mpr hv
      · intro _ _ _ _ h; exact congrArg Subtype.val h
      · intro u hu; exact ⟨u.val, Finset.mem_subtype.mp hu, Subtype.eta u u.property⟩
    have hBm_card : B_matched.card = (M.verts ∩ (B1 : Set Ac)).ncard := by
      rw [hBm1_card, ← Set.ncard_coe_finset Bm1, hBm1_set]
    have hsplit : B_matched.card + B_unmatched.card = B.card :=
      Finset.card_sdiff_add_card_eq_card hB_unmatched_sub
    omega
  have hsum_gt' : 2 * n < A.card + 2 * B.card + m := hsum_gt
  have hXY_sum_le : (n - m) + (A.card + 2 * B.card + m - 2 * n) ≤ B_unmatched.card := by omega
  obtain ⟨X, Y, hX_subU, hY_subU, hXY, hX_card, hY_card⟩ := exists_subset_pair_card hXY_sum_le
  have hX_subB : X ⊆ B := hX_subU.trans hB_unmatched_sub
  have hY_subB : Y ⊆ B := hY_subU.trans hB_unmatched_sub
  have hX_unm : ∀ (x : V) (hx : x ∈ X), (⟨x, hB_sub (hX_subB hx)⟩ : Ac) ∉ M.verts :=
    fun x hx ↦ by
      have hspec := (Finset.mem_filter.mp (hX_subU hx)).2
      simpa [hB_sub (hX_subB hx)] using hspec
  have hY_unm : ∀ (y : V) (hy : y ∈ Y), (⟨y, hB_sub (hY_subB hy)⟩ : Ac) ∉ M.verts :=
    fun y hy ↦ by
      have hspec := (Finset.mem_filter.mp (hY_subU hy)).2
      simpa [hB_sub (hY_subB hy)] using hspec
  set W0 : Finset V := Finset.univ \ (A ∪ X ∪ Y)
  have hdisj_AX : Disjoint A X := hdisj_AB.mono_right hX_subB
  have hdisj_AY : Disjoint A Y := hdisj_AB.mono_right hY_subB
  have hdisj_Y_AW0 : Disjoint Y (A ∪ W0) := Finset.disjoint_left.mpr fun v hvY hvAW0 ↦ by
    rcases Finset.mem_union.mp hvAW0 with hvA | hvW0
    · exact Finset.disjoint_left.mp hdisj_AY hvA hvY
    · exact (Finset.mem_sdiff.mp hvW0).2 (Finset.mem_union_right (A ∪ X) hvY)
  have hdisj_A_W0 : Disjoint A W0 := Finset.disjoint_left.mpr fun v hvA hvW0 ↦
    (Finset.mem_sdiff.mp hvW0).2 (Finset.mem_union_left Y (Finset.mem_union_left X hvA))
  have hVX_eq : Finset.univ \ X = Y ∪ (A ∪ W0) := by
    ext v
    simp only [W0, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union]
    constructor
    · intro hvX
      by_cases hvY : v ∈ Y
      · exact Or.inl hvY
      · by_cases hvA : v ∈ A
        · exact Or.inr (Or.inl hvA)
        · exact Or.inr (Or.inr fun h ↦ by rcases h with (h | h) | h <;> contradiction)
    · rintro (hvY | hvA | hvNot)
      · exact Finset.disjoint_right.mp hXY hvY
      · exact Finset.disjoint_left.mp hdisj_AX hvA
      · exact fun hvX ↦ hvNot (Or.inl (Or.inr hvX))
  have hVX_card : (Finset.univ \ X).card = m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ X), Finset.card_univ, hX_card]
    omega
  have hW0_card : W0.card = 2 * (n - A.card - B.card) := by
    have hAXY_card : (A ∪ X ∪ Y).card = A.card + X.card + Y.card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj_AY, hXY⟩),
        Finset.card_union_of_disjoint hdisj_AX]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hAXY_card,
      hX_card, hY_card]
    omega
  have hY_ind : G.IsIndepSet (Y : Set V) := hB_ind.mono (Finset.coe_subset.mpr hY_subB)
  have hVX_decomp :
      (G.induce ((Finset.univ \ X : Finset V) : Set V)).edgeFinset.card =
        G.cutEdgeCount Y (A ∪ W0) + G.cutEdgeCount A W0 +
          (G.induce (W0 : Set V)).edgeFinset.card := by
    rw [hVX_eq, G.card_edgeFinset_induce_union hdisj_Y_AW0,
      G.card_edgeFinset_induce_eq_zero_of_isIndepSet hY_ind, zero_add,
      G.card_edgeFinset_induce_union hdisj_A_W0,
      G.card_edgeFinset_induce_eq_zero_of_isIndepSet hA_ind, zero_add, add_assoc]
  have hcutY_le : G.cutEdgeCount Y (A ∪ W0) ≤ Y.card * A.card := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left]
    calc ∑ y ∈ Y, G.degreeIn (A ∪ W0) y
        ≤ ∑ y ∈ Y, G.degree y := Finset.sum_le_sum fun y _ ↦ by
          rw [← G.degreeIn_univ]
          exact G.degreeIn_mono_set (Finset.subset_univ _) y
      _ ≤ ∑ _y ∈ Y, A.card := Finset.sum_le_sum fun y _ ↦ by
          have hNy_ind : G.IsIndepSet (G.neighborFinset y : Set V) := by
            rw [G.coe_neighborFinset]
            exact G.isIndepSet_neighborSet_of_triangleFree hG y
          rw [← G.card_neighborFinset_eq_degree, hA_card]
          exact hNy_ind.card_le_indepNum
      _ = Y.card * A.card := by rw [Finset.sum_const, smul_eq_mul]
  have hdegW0_le : ∀ a ∈ A, G.degreeIn W0 a ≤ n - A.card - B.card := fun a ha ↦ by
    have h : G.degreeIn W0 a + X.card + Y.card ≤ B.card :=
      degreeIn_W0_le_via_isolating hG hB_sub hB_card
        hX_subB hY_subB hXY hH_indep hX_unm hY_unm rfl a ha
    rw [hX_card, hY_card] at h
    omega
  have hcutA_le : G.cutEdgeCount A W0 ≤ A.card * (n - A.card - B.card) := by
    rw [G.cutEdgeCount_eq_sum_degreeIn_left]
    calc ∑ a ∈ A, G.degreeIn W0 a
        ≤ ∑ _a ∈ A, (n - A.card - B.card) := Finset.sum_le_sum hdegW0_le
      _ = A.card * (n - A.card - B.card) := by rw [Finset.sum_const, smul_eq_mul]
  have hW0_edges :
      ((G.induce (W0 : Set V)).edgeFinset.card : ℝ) ≤
        ((n : ℝ) - (A.card : ℝ) - (B.card : ℝ)) ^ 2 := by
    have hm := hG.card_edgeFinset_induce_le_sq_div_four_real W0
    have hW0_cast : (W0.card : ℝ) = 2 * ((n : ℝ) - (A.card : ℝ) - (B.card : ℝ)) := by
      rw [hW0_card, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega),
        Nat.cast_sub (by omega)]
    rw [hW0_cast] at hm
    linarith
  have hVX_dense := hdense (Finset.univ \ X) hVX_card
  rw [hVX_decomp] at hVX_dense
  push_cast at hVX_dense
  have hY_cast : (Y.card : ℝ) = (A.card : ℝ) + 2 * (B.card : ℝ) + (m : ℝ) - 2 * (n : ℝ) := by
    rw [hY_card, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hcutY_r : (G.cutEdgeCount Y (A ∪ W0) : ℝ) ≤
      ((A.card : ℝ) + 2 * (B.card : ℝ) + (m : ℝ) - 2 * (n : ℝ)) * (A.card : ℝ) := by
    have h : (G.cutEdgeCount Y (A ∪ W0) : ℝ) ≤ (Y.card : ℝ) * (A.card : ℝ) := by
      exact_mod_cast hcutY_le
    rwa [hY_cast] at h
  have hcutA_r : (G.cutEdgeCount A W0 : ℝ) ≤
      (A.card : ℝ) * ((n : ℝ) - (A.card : ℝ) - (B.card : ℝ)) := by
    have h : (G.cutEdgeCount A W0 : ℝ) ≤ (A.card : ℝ) * ((n - A.card - B.card : ℕ) : ℝ) := by
      exact_mod_cast hcutA_le
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h
    exact h
  have hmain :
      (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤
        ((A.card : ℝ) + 2 * (B.card : ℝ) + (m : ℝ) - 2 * (n : ℝ)) * (A.card : ℝ) +
          (A.card : ℝ) * ((n : ℝ) - (A.card : ℝ) - (B.card : ℝ)) +
          ((n : ℝ) - (A.card : ℝ) - (B.card : ℝ)) ^ 2 := by
    linarith
  have hB_le_A : (B.card : ℝ) ≤ (A.card : ℝ) := by
    have h : B.card ≤ A.card := by
      rw [hA_card]
      exact hB_ind.card_le_indepNum
    exact Nat.cast_le.mpr h
  have hAB_pos : 0 < A.card + B.card := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (hm1.trans hmn)
    have hA_pos : (0 : ℝ) < (A.card : ℝ) := by linarith
    have : 0 < A.card := Nat.cast_pos.mp hA_pos
    omega
  have hfin := algebra_two_indep_finish (n := (n : ℝ)) (m := (m : ℝ))
    (a := (A.card : ℝ)) (b := (B.card : ℝ))
    (Nat.cast_le.mpr hmn) hB_le_A (by exact_mod_cast hAB_le)
    (by exact_mod_cast hAB_pos) (by simpa [Nat.cast_add] using h21t) hmain
  refine ⟨A, B, hdisj_AB, hA_ind, hB_ind, hAB_pos, ?_, ?_⟩
  · simpa [Nat.cast_add, n] using hfin.1
  · simpa [Nat.cast_add] using hfin.2

/-- **Ratio threshold from local triangle-free density (natural-number form).** Under the
hypotheses of `CliqueFree.exists_disjoint_isIndepSet_local_density`, `3 * Fintype.card V ≤ 4 * m`.
-/
theorem CliqueFree.three_mul_card_le_four_mul_of_local_density {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hG : G.CliqueFree 3) (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card V)
    (hdense : ∀ X : Finset V, X.card = m →
      (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    3 * Fintype.card V ≤ 4 * m := by
  classical
  obtain ⟨A, B, hdisj, _, _, _, h1, h2⟩ :=
    hG.exists_disjoint_isIndepSet_local_density hm1 hmn hdense
  have hAB_le : A.card + B.card ≤ Fintype.card V := by
    have := Finset.card_le_univ (A ∪ B)
    rwa [Finset.card_union_of_disjoint hdisj] at this
  have hAB_r : ((A.card + B.card : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_le.mpr hAB_le
  have hreal : (3 : ℝ) * (Fintype.card V : ℝ) ≤ (4 : ℝ) * (m : ℝ) := by linarith
  exact_mod_cast hreal

/-- **Ratio threshold from local triangle-free density (real form).** Under the hypotheses of
`CliqueFree.exists_disjoint_isIndepSet_local_density`, `(3 / 4 : ℝ) * Fintype.card V ≤ m`. -/
theorem CliqueFree.three_fourths_card_le_of_local_density {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hG : G.CliqueFree 3) (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card V)
    (hdense : ∀ X : Finset V, X.card = m →
      (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    (3 / 4 : ℝ) * (Fintype.card V : ℝ) ≤ (m : ℝ) := by
  have h := hG.three_mul_card_le_four_mul_of_local_density hm1 hmn hdense
  have hreal : (3 : ℝ) * (Fintype.card V : ℝ) ≤ (4 : ℝ) * (m : ℝ) := by exact_mod_cast h
  linarith

/-- **Positivity of `2 * m - |V|` from local triangle-free density.** Under the hypotheses of
`CliqueFree.exists_disjoint_isIndepSet_local_density`, `0 < 2 * (m : ℝ) - Fintype.card V`. -/
theorem CliqueFree.two_mul_sub_card_pos_of_local_density {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ}
    (hG : G.CliqueFree 3) (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card V)
    (hdense : ∀ X : Finset V, X.card = m →
      (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    (0 : ℝ) < 2 * (m : ℝ) - (Fintype.card V : ℝ) := by
  have h := hG.three_fourths_card_le_of_local_density hm1 hmn hdense
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (hm1.trans hmn)
  linarith

end TwoIndepLocalDensity

/-! ### 2. Liu–Ma Global Edge Lower Bound -/

section LiuMaLocalDensity

private lemma card_edgeFinset_ge_case_min_deg_ge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {q : ℝ}
    (hG : G.CliqueFree 3) (hmlt : m < Fintype.card V)
    (hden : (0 : ℝ) < 2 * (m : ℝ) - (Fintype.card V : ℝ))
    (hdense : ∀ X : Finset V, X.card = m → q ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ))
    (hdeg : ∀ x : V, Fintype.card V - m ≤ G.degree x) :
    ((Fintype.card V : ℝ) * q) / (2 * (m : ℝ) - (Fintype.card V : ℝ)) ≤
      (G.edgeFinset.card : ℝ) := by
  classical
  set n := Fintype.card V
  have hdeg_pos : ∀ x : V, 0 < G.degree x := fun x ↦ by
    have := hdeg x; omega
  have hstep : ∀ x : V,
      (((n : ℝ) - (m : ℝ)) / (G.degree x : ℝ)) *
          (∑ y ∈ G.neighborFinset x, (G.degree y : ℝ)) ≤
        (G.edgeFinset.card : ℝ) - q := by
    intro x
    let Bx : Finset V := G.neighborFinset x
    let Ax : Finset V := Bxᶜ
    have hdisj : Disjoint Ax Bx := disjoint_compl_left
    have hBx_card : Bx.card = G.degree x := G.card_neighborFinset_eq_degree x
    have hAx_card : Ax.card = n - G.degree x := by
      rw [Finset.card_compl, hBx_card]
    have hBx_ind : G.IsIndepSet (Bx : Set V) := by
      rw [G.coe_neighborFinset]
      exact G.isIndepSet_neighborSet_of_triangleFree hG x
    have hBx_edges : (G.induce (Bx : Set V)).edgeFinset.card = 0 :=
      G.card_edgeFinset_induce_eq_zero_of_isIndepSet hBx_ind
    let kx : ℕ := m + G.degree x - n
    have hkx_le : kx ≤ Bx.card := by
      have := hdeg x
      rw [hBx_card]; omega
    have hAR : ∀ R ∈ Bx.powersetCard kx,
        q ≤ ((G.induce ((Ax ∪ R : Finset V) : Set V)).edgeFinset.card : ℝ) := by
      intro R hR
      obtain ⟨hRsub, hRcard⟩ := Finset.mem_powersetCard.mp hR
      have hcard : (Ax ∪ R).card = m := by
        rw [Finset.card_union_of_disjoint (hdisj.mono_right hRsub), hAx_card, hRcard]
        have hdx_le_n : G.degree x ≤ n := by
          rw [← hBx_card]; exact Finset.card_le_univ Bx
        have := hdeg x
        omega
      exact hdense (Ax ∪ R) hcard
    have hkx_cast : (kx : ℝ) = (m : ℝ) + (G.degree x : ℝ) - (n : ℝ) := by
      have := hdeg x
      have hsub : n ≤ m + G.degree x := by omega
      rw [Nat.cast_sub hsub, Nat.cast_add]
    have hq_le :
        q ≤ ((G.induce (Ax : Set V)).edgeFinset.card : ℝ) +
          (((m : ℝ) + (G.degree x : ℝ) - (n : ℝ)) / (G.degree x : ℝ)) *
            (G.cutEdgeCount Ax Bx : ℝ) := by
      rcases eq_or_ne kx 0 with hkx0 | hkx_ne
      · have h0 := hAR ∅ (by simp [hkx0])
        rw [Finset.union_empty] at h0
        have hkx_r : (m : ℝ) + (G.degree x : ℝ) - (n : ℝ) = 0 := by
          rw [← hkx_cast, hkx0, Nat.cast_zero]
        simpa [hkx_r] using h0
      · have hkx1_le : 1 ≤ kx := Nat.pos_of_ne_zero hkx_ne
        rcases eq_or_lt_of_le hkx1_le with hkx1 | hkx2
        · have h1 := G.le_card_edgeFinset_induce_add_div_cut_of_forall_powersetCard_one
            hdisj (by rw [hBx_card]; exact hdeg_pos x) (by simpa [← hkx1] using hAR)
          have hkx_r : (m : ℝ) + (G.degree x : ℝ) - (n : ℝ) = 1 := by
            rw [← hkx_cast, ← hkx1, Nat.cast_one]
          rw [hBx_card] at h1
          rw [hkx_r, one_div_mul_eq_div]
          exact h1
        · have h2 := G.le_card_edgeFinset_induce_add_div_mul_cut_of_forall_powersetCard
            hdisj hkx2 hkx_le hAR
          rw [hBx_edges, Nat.cast_zero, mul_zero, add_zero, hBx_card, hkx_cast] at h2
          exact h2
    have htot :
        (G.edgeFinset.card : ℝ) =
          ((G.induce (Ax : Set V)).edgeFinset.card : ℝ) + (G.cutEdgeCount Ax Bx : ℝ) := by
      have h := G.card_edgeFinset_induce_union hdisj
      have hunion : Ax ∪ Bx = Finset.univ := by rw [Finset.union_comm]; exact Finset.union_compl Bx
      rw [hunion, G.card_edgeFinset_induce_univ, hBx_edges, add_zero] at h
      exact_mod_cast h
    have hcut_eq_sum : (G.cutEdgeCount Ax Bx : ℝ) = ∑ y ∈ Bx, (G.degree y : ℝ) := by
      have hnat : G.cutEdgeCount Ax Bx = ∑ y ∈ Bx, G.degree y := by
        rw [G.cutEdgeCount_eq_sum_degreeIn_right]
        refine Finset.sum_congr rfl fun y hy ↦ ?_
        rw [G.degreeIn_def, ← G.card_neighborFinset_eq_degree]
        congr 1
        ext w
        simp only [mem_neighborFinsetIn, mem_neighborFinset, Ax, Finset.mem_compl]
        refine ⟨fun h ↦ h.2, fun hwy ↦ ⟨fun hwB ↦ ?_, hwy⟩⟩
        exact hBx_ind (Finset.mem_coe.mpr hy) (Finset.mem_coe.mpr hwB) hwy.ne hwy
      exact_mod_cast hnat
    have hdx_pos : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr (hdeg_pos x)
    have hrearr :
        (((n : ℝ) - (m : ℝ)) / (G.degree x : ℝ)) * (G.cutEdgeCount Ax Bx : ℝ) =
          (G.cutEdgeCount Ax Bx : ℝ) -
            (((m : ℝ) + (G.degree x : ℝ) - (n : ℝ)) / (G.degree x : ℝ)) *
              (G.cutEdgeCount Ax Bx : ℝ) := by
      field_simp [hdx_pos.ne']
      ring
    rw [← hcut_eq_sum, hrearr]
    linarith
  have hsum_step :
      ((n : ℝ) - (m : ℝ)) *
          (∑ x : V, (1 / (G.degree x : ℝ)) * ∑ y ∈ G.neighborFinset x, (G.degree y : ℝ)) ≤
        (n : ℝ) * ((G.edgeFinset.card : ℝ) - q) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset V)) (fun x _ ↦ hstep x)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    have hlhs :
        ∑ x : V, (((n : ℝ) - (m : ℝ)) / (G.degree x : ℝ)) *
            ∑ y ∈ G.neighborFinset x, (G.degree y : ℝ) =
          ((n : ℝ) - (m : ℝ)) *
            ∑ x : V, (1 / (G.degree x : ℝ)) * ∑ y ∈ G.neighborFinset x, (G.degree y : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      ring
    rwa [hlhs] at h
  have hdouble :
      2 * (G.edgeFinset.card : ℝ) ≤
        ∑ x : V, (1 / (G.degree x : ℝ)) * ∑ y ∈ G.neighborFinset x, (G.degree y : ℝ) := by
    have hrew1 :
        ∑ x : V, (1 / (G.degree x : ℝ)) * ∑ y ∈ G.neighborFinset x, (G.degree y : ℝ) =
          ∑ x : V, ∑ y : V, (if G.Adj x y then (G.degree y : ℝ) / (G.degree x : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hfilt : Finset.univ.filter (G.Adj x) = G.neighborFinset x := by
        ext y; simp [mem_neighborFinset]
      rw [hfilt]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      ring
    have hrew2 :
        (∑ x : V, ∑ y : V, (if G.Adj x y then (G.degree y : ℝ) / (G.degree x : ℝ) else 0)) =
          ∑ x : V, ∑ y : V, (if G.Adj x y then (G.degree x : ℝ) / (G.degree y : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hxy : G.Adj x y
      · simp [hxy, hxy.symm]
      · have hyx : ¬ G.Adj y x := fun h ↦ hxy h.symm
        simp [hxy, hyx]
    have hsum_ge :
        ∑ x : V, ∑ y : V, (if G.Adj x y then (2 : ℝ) else 0) ≤
          2 * ∑ x : V, ∑ y : V,
            (if G.Adj x y then (G.degree y : ℝ) / (G.degree x : ℝ) else 0) := by
      have htwo :
          2 * ∑ x : V, ∑ y : V,
              (if G.Adj x y then (G.degree y : ℝ) / (G.degree x : ℝ) else 0) =
            ∑ x : V, ∑ y : V,
              if G.Adj x y then
                (G.degree y : ℝ) / (G.degree x : ℝ) + (G.degree x : ℝ) / (G.degree y : ℝ)
              else 0 := by
        rw [two_mul]
        conv_lhs => rhs; rw [hrew2]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun y _ ↦ ?_
        split_ifs <;> ring
      rw [htwo]
      refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
      split_ifs with hxy
      · have hx : (0 : ℝ) < (G.degree x : ℝ) := Nat.cast_pos.mpr (hdeg_pos x)
        have hy : (0 : ℝ) < (G.degree y : ℝ) := Nat.cast_pos.mpr (hdeg_pos y)
        have hsq : 0 ≤ ((G.degree x : ℝ) - (G.degree y : ℝ)) ^ 2 := sq_nonneg _
        have hcomb :
            (G.degree y : ℝ) / (G.degree x : ℝ) + (G.degree x : ℝ) / (G.degree y : ℝ) - 2 =
              ((G.degree x : ℝ) - (G.degree y : ℝ)) ^ 2 /
                ((G.degree x : ℝ) * (G.degree y : ℝ)) := by
          field_simp [hx.ne', hy.ne']
          ring
        have hnonneg :
            0 ≤ (G.degree y : ℝ) / (G.degree x : ℝ) + (G.degree x : ℝ) / (G.degree y : ℝ) - 2 := by
          rw [hcomb]
          exact div_nonneg hsq (mul_pos hx hy).le
        linarith
      · exact le_rfl
    have hcount :
        ∑ x : V, ∑ y : V, (if G.Adj x y then (2 : ℝ) else 0) = 4 * (G.edgeFinset.card : ℝ) := by
      have hinner : ∀ x : V,
          ∑ y : V, (if G.Adj x y then (2 : ℝ) else 0) = 2 * (G.degree x : ℝ) := fun x ↦ by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        have hfilt : Finset.univ.filter (G.Adj x) = G.neighborFinset x := by
          ext y; simp [mem_neighborFinset]
        rw [hfilt, G.card_neighborFinset_eq_degree, mul_comm]
      rw [Finset.sum_congr rfl fun x _ ↦ hinner x, ← Finset.mul_sum]
      have hhand : (∑ x : V, (G.degree x : ℝ)) = 2 * (G.edgeFinset.card : ℝ) := by
        exact_mod_cast G.sum_degrees_eq_twice_card_edges
      rw [hhand]
      ring
    rw [hrew1]
    linarith
  have hnm_nonneg : (0 : ℝ) ≤ (n : ℝ) - (m : ℝ) := by
    have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmlt.le
    linarith
  have hmul := mul_le_mul_of_nonneg_left hdouble hnm_nonneg
  have hfinal : (2 * (m : ℝ) - (n : ℝ)) * (G.edgeFinset.card : ℝ) ≥ (n : ℝ) * q := by
    linarith
  rw [div_le_iff₀ hden]
  linarith

private lemma card_edgeFinset_ge_mul_div_two_mul_sub_aux.{u} :
    ∀ n : ℕ, ∀ {V : Type u} [Fintype V] (_hcard : Fintype.card V = n)
      {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {q : ℝ},
      G.CliqueFree 3 → 1 ≤ m → m ≤ Fintype.card V →
      (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ q →
      (∀ X : Finset V, X.card = m → q ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ)) →
      ((Fintype.card V : ℝ) * q) / (2 * (m : ℝ) - (Fintype.card V : ℝ)) ≤
        (G.edgeFinset.card : ℝ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ hcard G _ m q hG hm1 hmn hq hdense
    classical
    have hdense29 : ∀ X : Finset V, X.card = m →
        (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ) :=
      fun X hX ↦ hq.trans (hdense X hX)
    have h34 := hG.three_mul_card_le_four_mul_of_local_density hm1 hmn hdense29
    have hden : (0 : ℝ) < 2 * (m : ℝ) - (Fintype.card V : ℝ) :=
      hG.two_mul_sub_card_pos_of_local_density hm1 hmn hdense29
    rcases eq_or_lt_of_le hmn with hmeq | hmlt
    · have huniv : (Finset.univ : Finset V).card = m := by rw [Finset.card_univ, ← hmeq]
      have hqG := hdense Finset.univ huniv
      rw [G.card_edgeFinset_induce_univ] at hqG
      have heq_rhs : ((Fintype.card V : ℝ) * q) / (2 * (m : ℝ) - (Fintype.card V : ℝ)) = q := by
        rw [← hmeq]
        have hm_ne : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm1).ne'
        field_simp [hm_ne]
        ring
      rwa [heq_rhs]
    · by_cases hcase : ∃ x : V, G.degree x < Fintype.card V - m
      · obtain ⟨x, hx⟩ := hcase
        set d := G.degree x
        let U : Finset V := Finset.univ.erase x
        let G' := G.induce (U : Set V)
        have hG'_cf : G'.CliqueFree 3 :=
          (G.cliqueFree_induce_iff (U : Set V) 3).mpr hG.cliqueFreeOn
        have hcardU : Fintype.card (U : Set V) = n - 1 := by
          simp [U, hcard]
        have hm3 : 3 ≤ m := by omega
        have hm1' : 1 ≤ m - 1 := by omega
        have hmn' : m - 1 ≤ Fintype.card (U : Set V) := by omega
        have hq' : (2 / 9 : ℝ) * ((m - 1 : ℕ) : ℝ) ^ 2 ≤ q - (d : ℝ) := by
          have hd_nat : 9 * d ≤ 3 * m - 9 := by omega
          have hd_r : (9 : ℝ) * (d : ℝ) ≤ 3 * (m : ℝ) - 9 := by
            have h1 : ((9 * d : ℕ) : ℝ) ≤ ((3 * m - 9 : ℕ) : ℝ) := Nat.cast_le.mpr hd_nat
            rw [Nat.cast_mul, Nat.cast_sub (by omega : 9 ≤ 3 * m), Nat.cast_mul] at h1
            norm_num at h1 ⊢
            linarith
          rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          nlinarith
        have hdense' : ∀ Y : Finset (U : Set V), Y.card = m - 1 →
            q - (d : ℝ) ≤ ((G'.induce (Y : Set (U : Set V))).edgeFinset.card : ℝ) := by
          intro Y hY
          let X0 : Finset V := Y.map ⟨Subtype.val, Subtype.val_injective⟩
          have hx_not_X0 : x ∉ X0 := by
            intro hx0
            obtain ⟨u, _, huEq⟩ := Finset.mem_map.mp hx0
            exact (Finset.mem_erase.mp u.property).1 huEq
          let X : Finset V := insert x X0
          have hX_card : X.card = m := by
            rw [Finset.card_insert_of_notMem hx_not_X0, Finset.card_map, hY]
            omega
          have hX_erase : X.erase x = X0 := Finset.erase_insert hx_not_X0
          have hstep := G.card_edgeFinset_induce_erase (Finset.mem_insert_self x X0)
          rw [hX_erase] at hstep
          have hdeg_le : G.degreeIn X x ≤ d := by
            change G.degreeIn X x ≤ G.degree x
            rw [← G.degreeIn_univ]
            exact G.degreeIn_mono_set (Finset.subset_univ X) x
          have hX0_mem : ∀ z ∈ X0, ∃ hzU : z ∈ U, (⟨z, hzU⟩ : (U : Set V)) ∈ Y := by
            intro z hz
            obtain ⟨u, huY, rfl⟩ := Finset.mem_map.mp hz
            exact ⟨u.property, huY⟩
          have hiso : G'.induce (Y : Set (U : Set V)) ≃g G.induce (X0 : Set V) :=
            { toFun := fun z ↦ ⟨z.val.val, Finset.mem_map.mpr ⟨z.val, z.property, rfl⟩⟩
              invFun := fun z ↦
                ⟨⟨z.val, (hX0_mem z.val z.property).choose⟩, (hX0_mem z.val z.property).choose_spec⟩
              left_inv := fun z ↦ rfl
              right_inv := fun z ↦ rfl
              map_rel_iff' := Iff.rfl }
          have hcard_eq :
              (G'.induce (Y : Set (U : Set V))).edgeFinset.card =
                (G.induce (X0 : Set V)).edgeFinset.card :=
            hiso.card_edgeFinset_eq
          have hqX := hdense X hX_card
          rw [hcard_eq]
          have hstep_r :
              ((G.induce (X : Set V)).edgeFinset.card : ℝ) =
                ((G.induce (X0 : Set V)).edgeFinset.card : ℝ) + (G.degreeIn X x : ℝ) := by
            exact_mod_cast hstep
          have hdeg_r : (G.degreeIn X x : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hdeg_le
          linarith
        have hn_lt : n - 1 < n := by omega
        have hih := ih (n - 1) hn_lt hcardU hG'_cf hm1' hmn' hq' hdense'
        have hG_edges : G.edgeFinset.card = G'.edgeFinset.card + d := by
          have h := G.card_edgeFinset_induce_erase (Finset.mem_univ x)
          rw [G.card_edgeFinset_induce_univ, G.degreeIn_univ] at h
          exact h
        have hden1 : (0 : ℝ) < 2 * (m : ℝ) - (n : ℝ) - 1 := by
          have : (2 * (m : ℝ) - (n : ℝ) - 1) =
              2 * ((m - 1 : ℕ) : ℝ) - (Fintype.card (U : Set V) : ℝ) := by
            rw [hcardU, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_sub (by omega : 1 ≤ n),
              Nat.cast_one]
            ring
          rw [this]
          exact hG'_cf.two_mul_sub_card_pos_of_local_density hm1' hmn'
            (fun Y hY ↦ hq'.trans (hdense' Y hY))
        have hih' :
            (((n : ℝ) - 1) * (q - (d : ℝ))) / (2 * (m : ℝ) - (n : ℝ) - 1) ≤
              (G'.edgeFinset.card : ℝ) := by
          have hsub_n : (Fintype.card (U : Set V) : ℝ) = (n : ℝ) - 1 := by
            rw [hcardU, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          have hsub_m : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          rw [hsub_n, hsub_m] at hih
          have hden_eq : 2 * ((m : ℝ) - 1) - ((n : ℝ) - 1) = 2 * (m : ℝ) - (n : ℝ) - 1 := by ring
          rwa [hden_eq] at hih
        have hden_n : (0 : ℝ) < 2 * (m : ℝ) - (n : ℝ) := by rwa [hcard] at hden
        have hqd : (2 * (m : ℝ) - (n : ℝ)) * (d : ℝ) < q := by
          have h34_r : (3 : ℝ) * (n : ℝ) ≤ (4 : ℝ) * (m : ℝ) := by
            rw [← hcard]; exact_mod_cast h34
          have hmlt_r : (m : ℝ) < (n : ℝ) := by rw [← hcard]; exact_mod_cast hmlt
          have hd_lt : (d : ℝ) < (n : ℝ) - (m : ℝ) := by
            have : d + m < n := by omega
            have h1 : (d : ℝ) + (m : ℝ) < (n : ℝ) := by exact_mod_cast this
            linarith
          have hprod : 0 ≤ (4 * (m : ℝ) - 3 * (n : ℝ)) * (5 * (m : ℝ) - 3 * (n : ℝ)) :=
            mul_nonneg (by linarith) (by linarith)
          have hident :
              (2 * (m : ℝ) - (n : ℝ)) * ((n : ℝ) - (m : ℝ)) =
                (2 * (m : ℝ) ^ 2 - (4 * (m : ℝ) - 3 * (n : ℝ)) * (5 * (m : ℝ) - 3 * (n : ℝ))) /
                  9 := by ring
          nlinarith
        have hG_r : (G.edgeFinset.card : ℝ) = (G'.edgeFinset.card : ℝ) + (d : ℝ) := by
          exact_mod_cast hG_edges
        have hnm_pos : (0 : ℝ) < (n : ℝ) - (m : ℝ) := by
          have : (m : ℝ) < (n : ℝ) := by rw [← hcard]; exact_mod_cast hmlt
          linarith
        have hstep1 :
            (((n : ℝ) - 1) * (q - (d : ℝ))) / (2 * (m : ℝ) - (n : ℝ) - 1) + (d : ℝ) =
              ((n : ℝ) - 1) * q / (2 * (m : ℝ) - (n : ℝ) - 1) -
                2 * ((n : ℝ) - (m : ℝ)) * (d : ℝ) / (2 * (m : ℝ) - (n : ℝ) - 1) := by
          field_simp [hden1.ne']
          ring
        have hstep2 :
            2 * ((n : ℝ) - (m : ℝ)) * (d : ℝ) / (2 * (m : ℝ) - (n : ℝ) - 1) <
              2 * ((n : ℝ) - (m : ℝ)) * q /
                ((2 * (m : ℝ) - (n : ℝ) - 1) * (2 * (m : ℝ) - (n : ℝ))) := by
          rw [div_lt_div_iff₀ hden1 (mul_pos hden1 hden_n)]
          have hpos : 0 < 2 * ((n : ℝ) - (m : ℝ)) * (2 * (m : ℝ) - (n : ℝ) - 1) :=
            mul_pos (mul_pos (by norm_num) hnm_pos) hden1
          have hmul := mul_lt_mul_of_pos_left hqd hpos
          linarith
        have hstep3 :
            ((n : ℝ) - 1) * q / (2 * (m : ℝ) - (n : ℝ) - 1) -
                2 * ((n : ℝ) - (m : ℝ)) * q /
                  ((2 * (m : ℝ) - (n : ℝ) - 1) * (2 * (m : ℝ) - (n : ℝ))) =
              ((n : ℝ) * q) / (2 * (m : ℝ) - (n : ℝ)) := by
          field_simp [hden1.ne', hden_n.ne']
          ring
        rw [hcard, hG_r]
        linarith
      · push Not at hcase
        exact card_edgeFinset_ge_case_min_deg_ge hG hmlt hden hdense hcase

/-- **Liu–Ma Global Edge Lower Bound (real local threshold).** Let `G` be a finite triangle-free
simple graph on `|V|` vertices, `1 ≤ m ≤ |V|`, and `q : ℝ` satisfy `(2 / 9) * m² ≤ q`. If every
`m`-element vertex subset induces at least `q` edges, then
`(|V| * q) / (2 * m - |V|) ≤ G.edgeFinset.card`. -/
theorem CliqueFree.card_edgeFinset_ge_mul_div_two_mul_sub {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m : ℕ} {q : ℝ}
    (hG : G.CliqueFree 3) (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card V)
    (hq : (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ q)
    (hdense : ∀ X : Finset V, X.card = m → q ≤ ((G.induce (X : Set V)).edgeFinset.card : ℝ)) :
    ((Fintype.card V : ℝ) * q) / (2 * (m : ℝ) - (Fintype.card V : ℝ)) ≤
      (G.edgeFinset.card : ℝ) :=
  card_edgeFinset_ge_mul_div_two_mul_sub_aux (Fintype.card V) rfl hG hm1 hmn hq hdense

/-- **Liu–Ma Global Edge Lower Bound (natural-number local threshold).** Specialization of
`CliqueFree.card_edgeFinset_ge_mul_div_two_mul_sub` to `q : ℕ`. -/
theorem CliqueFree.card_edgeFinset_ge_mul_div_two_mul_sub_nat {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {m q : ℕ}
    (hG : G.CliqueFree 3) (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card V)
    (hq : (2 / 9 : ℝ) * (m : ℝ) ^ 2 ≤ (q : ℝ))
    (hdense : ∀ X : Finset V, X.card = m → q ≤ (G.induce (X : Set V)).edgeFinset.card) :
    ((Fintype.card V : ℝ) * (q : ℝ)) / (2 * (m : ℝ) - (Fintype.card V : ℝ)) ≤
      (G.edgeFinset.card : ℝ) :=
  hG.card_edgeFinset_ge_mul_div_two_mul_sub hm1 hmn hq fun X hX ↦ Nat.cast_le.mpr (hdense X hX)

end LiuMaLocalDensity

/-! ### 3. Sharpness Guards and Tightness Witnesses -/

section Witnesses

/-- **Sharpness of `1 ≤ m` at `m = 0` on `⊥ : SimpleGraph (Fin 1)`**: every `0`-subset induces
`0 ≥ (2 / 9) * 0²` edges, yet `(3 / 4 : ℝ) * 1 ≤ 0` fails and no disjoint subsets
`A, B : Finset (Fin 1)` satisfy `(1 : ℝ) ≤ 0 / 3 + 3 * (A.card + B.card) / 4`. -/
theorem local_density_sharpness_zero :
    (⊥ : SimpleGraph (Fin 1)).CliqueFree 3 ∧
    (∀ X : Finset (Fin 1), X.card = 0 →
      (2 / 9 : ℝ) * ((0 : ℕ) : ℝ) ^ 2 ≤
        (((⊥ : SimpleGraph (Fin 1)).induce (X : Set (Fin 1))).edgeFinset.card : ℝ)) ∧
    ¬ ((3 / 4 : ℝ) * (Fintype.card (Fin 1) : ℝ) ≤ ((0 : ℕ) : ℝ)) ∧
    ∀ A B : Finset (Fin 1), Disjoint A B →
      ¬ ((Fintype.card (Fin 1) : ℝ) ≤
          ((0 : ℕ) : ℝ) / 3 + (3 * ((A.card + B.card : ℕ) : ℝ)) / 4) := by
  refine ⟨cliqueFree_bot (by norm_num), fun _ _ ↦ by norm_num, ?_, ?_⟩
  · rw [Fintype.card_fin]
    norm_num
  · intro A B hdisj hle
    have hAB : A.card + B.card ≤ 1 := by
      have := Finset.card_le_univ (A ∪ B)
      rw [Finset.card_union_of_disjoint hdisj, Fintype.card_fin] at this
      exact this
    have hAB_r : (A.card : ℝ) + (B.card : ℝ) ≤ 1 := by exact_mod_cast hAB
    rw [Fintype.card_fin] at hle
    norm_num at hle
    linarith

/-- **Simultaneous tightness witness on `cycleGraph 4` (`n = 4, m = 3, q = 2`)**: `cycleGraph 4`
is triangle-free, every `3`-subset induces at least `2 = (2 / 9) * 3²` edges, `m = 3 = (3 / 4) * 4`,
the disjoint independent sets `A = {0, 2}` and `B = {1, 3}` attain exact equality in both
inequalities of `CliqueFree.exists_disjoint_isIndepSet_local_density`, and
`e(cycleGraph 4) = 4 = (4 * 2) / (2 * 3 - 4)` attains exact equality in
`CliqueFree.card_edgeFinset_ge_mul_div_two_mul_sub`. -/
theorem local_density_tight_cycleGraph_four :
    let G := cycleGraph 4
    let A : Finset (Fin 4) := {0, 2}
    let B : Finset (Fin 4) := {1, 3}
    G.CliqueFree 3 ∧
    (∀ X : Finset (Fin 4), X.card = 3 →
      (2 : ℝ) ≤ ((G.induce (X : Set (Fin 4))).edgeFinset.card : ℝ)) ∧
    Disjoint A B ∧
    G.IsIndepSet (A : Set (Fin 4)) ∧
    G.IsIndepSet (B : Set (Fin 4)) ∧
    (3 / 4 : ℝ) * (Fintype.card (Fin 4) : ℝ) = (3 : ℝ) ∧
    (Fintype.card (Fin 4) : ℝ) =
      (2 * (3 : ℝ)) / 3 + (5 * ((A.card + B.card : ℕ) : ℝ)) / 8 -
        (2 * (3 : ℝ) ^ 2) / (9 * ((A.card + B.card : ℕ) : ℝ)) ∧
    (2 * (3 : ℝ)) / 3 + (5 * ((A.card + B.card : ℕ) : ℝ)) / 8 -
        (2 * (3 : ℝ) ^ 2) / (9 * ((A.card + B.card : ℕ) : ℝ)) =
      (3 : ℝ) / 3 + (3 * ((A.card + B.card : ℕ) : ℝ)) / 4 ∧
    (G.edgeFinset.card : ℝ) =
      ((Fintype.card (Fin 4) : ℝ) * (2 : ℝ)) / (2 * (3 : ℝ) - (Fintype.card (Fin 4) : ℝ)) := by
  let G := cycleGraph 4
  let A : Finset (Fin 4) := {0, 2}
  let B : Finset (Fin 4) := {1, 3}
  have hcf : G.CliqueFree 3 := card_edgeFinset_le_sub_mul_tight_cycleGraph_four.1
  have hdense_nat : ∀ X : Finset (Fin 4), X.card = 3 →
      2 ≤ (G.induce (X : Set (Fin 4))).edgeFinset.card := by
    intro X hX
    have hcomp : Xᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hX]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcomp
    have hX_eq : X = Finset.univ.erase v := by
      ext w
      have h1 : w ∈ X ↔ w ∉ Xᶜ := by simp
      rw [h1, hv, Finset.mem_singleton, Finset.mem_erase]
      simp
    have herase := G.card_edgeFinset_induce_erase (Finset.mem_univ v)
    rw [G.card_edgeFinset_induce_univ, G.degreeIn_univ, ← hX_eq] at herase
    have he4 : G.edgeFinset.card = 4 := card_edgeFinset_le_sub_mul_tight_cycleGraph_four.2.2.2.2
    have hdeg2 : G.degree v = 2 := by fin_cases v <;> decide
    omega
  have hdense : ∀ X : Finset (Fin 4), X.card = 3 →
      (2 : ℝ) ≤ ((G.induce (X : Set (Fin 4))).edgeFinset.card : ℝ) := fun X hX ↦ by
    exact_mod_cast hdense_nat X hX
  have hdisj : Disjoint A B := by decide
  have hA : G.IsIndepSet (A : Set (Fin 4)) := by decide
  have hB : G.IsIndepSet (B : Set (Fin 4)) := by decide
  have hcardAB : A.card + B.card = 4 := by decide
  have he4 : G.edgeFinset.card = 4 := card_edgeFinset_le_sub_mul_tight_cycleGraph_four.2.2.2.2
  refine ⟨hcf, hdense, hdisj, hA, hB, ?_, ?_, ?_, ?_⟩
  · rw [Fintype.card_fin]; norm_num
  · rw [Fintype.card_fin, hcardAB]; norm_num
  · rw [hcardAB]; norm_num
  · rw [Fintype.card_fin, he4]; norm_num

/-- **Strict-threshold Case-2 tightness witness on `turanGraph 6 2` (`K_{3, 3}`, `n = 6, m = 5,
q = 6 > 50 / 9`)**: `turanGraph 6 2` is triangle-free, has minimum degree `3 ≥ 6 - 5`, every
`5`-subset induces `6` edges, and `e(turanGraph 6 2) = 9 = (6 * 6) / (2 * 5 - 6)`. -/
theorem local_density_tight_turanGraph_six_two :
    let G := turanGraph 6 2
    G.CliqueFree 3 ∧
    (2 / 9 : ℝ) * (5 : ℝ) ^ 2 < (6 : ℝ) ∧
    (∀ v : Fin 6, Fintype.card (Fin 6) - 5 ≤ G.degree v) ∧
    (∀ X : Finset (Fin 6), X.card = 5 →
      (6 : ℝ) ≤ ((G.induce (X : Set (Fin 6))).edgeFinset.card : ℝ)) ∧
    (G.edgeFinset.card : ℝ) =
      ((Fintype.card (Fin 6) : ℝ) * (6 : ℝ)) / (2 * (5 : ℝ) - (Fintype.card (Fin 6) : ℝ)) := by
  let G := turanGraph 6 2
  have hcf : G.CliqueFree 3 := turanGraph_cliqueFree (n := 6) (r := 2) (by norm_num)
  have hdeg3 : ∀ v : Fin 6, G.degree v = 3 := by
    intro v; fin_cases v <;> decide
  have he9 : G.edgeFinset.card = 9 := by
    have h := G.sum_degrees_eq_twice_card_edges
    have hsum : ∑ v : Fin 6, G.degree v = 18 := by
      rw [Finset.sum_congr rfl fun v _ ↦ hdeg3 v]
      decide
    omega
  have hdense_nat : ∀ X : Finset (Fin 6), X.card = 5 →
      6 ≤ (G.induce (X : Set (Fin 6))).edgeFinset.card := by
    intro X hX
    have hcomp : Xᶜ.card = 1 := by
      rw [Finset.card_compl, Fintype.card_fin, hX]
    obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hcomp
    have hX_eq : X = Finset.univ.erase v := by
      ext w
      have h1 : w ∈ X ↔ w ∉ Xᶜ := by simp
      rw [h1, hv, Finset.mem_singleton, Finset.mem_erase]
      simp
    have herase := G.card_edgeFinset_induce_erase (Finset.mem_univ v)
    rw [G.card_edgeFinset_induce_univ, G.degreeIn_univ, ← hX_eq, he9, hdeg3 v] at herase
    omega
  refine ⟨hcf, by norm_num, fun v ↦ ?_, fun X hX ↦ ?_, ?_⟩
  · rw [Fintype.card_fin, hdeg3 v]; norm_num
  · exact_mod_cast hdense_nat X hX
  · rw [Fintype.card_fin, he9]; norm_num

/-- **Non-tautology witness on `⊥ : SimpleGraph (Fin 4)`**: at `m = 3, q = 2`, `⊥` fails both the
local `3`-subset edge hypothesis and the global edge lower bound `(4 * 2) / (2 * 3 - 4) ≤ e(⊥)`. -/
theorem local_density_non_tautology_bot_fin_four :
    (⊥ : SimpleGraph (Fin 4)).CliqueFree 3 ∧
    ¬ (∀ X : Finset (Fin 4), X.card = 3 →
      (2 : ℝ) ≤ (((⊥ : SimpleGraph (Fin 4)).induce (X : Set (Fin 4))).edgeFinset.card : ℝ)) ∧
    ¬ (((Fintype.card (Fin 4) : ℝ) * (2 : ℝ)) / (2 * (3 : ℝ) - (Fintype.card (Fin 4) : ℝ)) ≤
      ((⊥ : SimpleGraph (Fin 4)).edgeFinset.card : ℝ)) := by
  refine ⟨cliqueFree_bot (by norm_num), ?_, ?_⟩
  · intro h
    have h3 := h {0, 1, 2} (by decide)
    have he0 : (((⊥ : SimpleGraph (Fin 4)).induce
        (({0, 1, 2} : Finset (Fin 4)) : Set (Fin 4))).edgeFinset.card) = 0 := by decide
    rw [he0] at h3
    norm_num at h3
  · rw [Fintype.card_fin, edgeFinset_bot, Finset.card_empty]
    norm_num

end Witnesses

end SimpleGraph
