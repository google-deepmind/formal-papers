/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.ExtremalGraphTheory.CancellativeZykov

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bollobás's Extremal Theorem for Cancellative 3-Uniform Hypergraphs

This module proves Bollobás's classical Turán-type theorem (1974) for cancellative $3$-uniform
hypergraphs on finite vertex sets:

- `TauCeti.UniformHypergraph.IsCancellative.card_edges_le_balancedTripartiteCount`: every
  cancellative $3$-uniform hypergraph $H$ on a finite vertex set $V$ satisfies
  $|E(H)| \le t_3(|V|) = \lfloor |V|/3 \rfloor \lfloor (|V|+1)/3 \rfloor \lfloor (|V|+2)/3 \rfloor$.
- `TauCeti.UniformHypergraph.IsCancellative.card_edges_eq_balancedTripartiteCount_iff_isIso`:
  for a cancellative $3$-uniform hypergraph $H$ on `Fin n`, $|E(H)| = t_3(n)$ if and only if
  $H$ is isomorphic to the balanced complete tripartite $3$-graph `balancedTripartite3 n`.

The proof reduces via `IsCancellative.exists_saturated_isCompleteTripartite3_of_card_edges_eq` to a
saturated cancellative $3$-graph whose link-equivalence classes form a Steiner triple system of
order $k$, bounds the class-weight polynomial via weight shifting ($k \le 3$) and the $1$-spectral
radius ($k \ge 7$), and deduces uniqueness from backward rigidity.

## Main declarations

- `TauCeti.UniformHypergraph.IsCancellative.card_edges_le_balancedTripartiteCount`
- `TauCeti.UniformHypergraph.IsCancellative.card_edges_eq_balancedTripartiteCount_iff_isIso`

## References

- B. Bollobás, *Three-graphs without two triples whose symmetric difference is contained in a
  third*, Discrete Math. **8** (1974), 21–24.
- P. Keevash and D. Mubayi, *Stability theorems for cancellative hypergraphs*, J. Combin.
  Theory Ser. B **92** (2004), no. 1, 163–175.
* Zhenyu Ni, Lele Liu, Liying Kang, *Spectral Tur\'an Type Problems on Cancellative
  Hypergraphs*, arXiv:2207.03271 (2022) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

section BollobasTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_offDiag_add_sum_sq {α R : Type*} [CommSemiring R]
    (s : Finset α) (f : α → R) :
    (∑ p ∈ s.offDiag, f p.1 * f p.2) + ∑ x ∈ s, f x ^ 2 = (∑ x ∈ s, f x) ^ 2 := by
  classical
  have hpart : s ×ˢ s = s.offDiag ∪ s.image (fun x ↦ (x, x)) := by
    ext ⟨x, y⟩
    simp only [mem_product, mem_union, mem_offDiag, mem_image, Prod.mk.injEq]
    by_cases hxy : x = y <;> simp [hxy]
  have hdisj : Disjoint s.offDiag (s.image fun x ↦ (x, x)) :=
    Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
      rcases mem_image.mp hp2 with ⟨x, _, rfl⟩
      exact (mem_offDiag.mp hp1).2.2 rfl
  calc (∑ p ∈ s.offDiag, f p.1 * f p.2) + ∑ x ∈ s, f x ^ 2
      = (∑ p ∈ s.offDiag, f p.1 * f p.2) +
          ∑ p ∈ s.image (fun x ↦ (x, x)), f p.1 * f p.2 := by
        rw [sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1)]
        congr 1; exact sum_congr rfl fun x _ ↦ sq (f x)
    _ = ∑ p ∈ s ×ˢ s, f p.1 * f p.2 := by rw [← sum_union hdisj, ← hpart]
    _ = (∑ x ∈ s, f x) ^ 2 := by rw [sum_product, ← sum_mul_sum, ← sq]

private lemma steiner_pSpectralRadius_one_le {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W]
    {R' : UniformHypergraph 3 W}
    (hR'_pair : ∀ a b : W, a ≠ b → ∃! c : W, ({a, b, c} : Finset W) ∈ R'.edges) :
    R'.pSpectralRadius 1 ≤ (1 : ℝ) / 9 := by
  classical
  obtain ⟨y, hy_mem, hy_eq⟩ := R'.exists_isMaxOn_polyForm_lpSphereNonneg zero_lt_one
  have heig : R'.IsPEigenvector 1 y :=
    isPEigenvector_iff.mpr ⟨lpSphereNonneg_subset_lpSphere 1 W hy_mem, hy_eq⟩
  let T := univ.filter fun a : W ↦ 0 < y a
  by_cases hT_le : #T < 3
  · have hP0 : R'.polyForm y = 0 := by
      rw [polyForm_def]
      have hsz : ∀ e ∈ R'.edges, ∏ a ∈ e, y a = 0 := fun e he ↦ by
        have hnot : ¬ e ⊆ T := fun hsub ↦ by
          have := (card_le_card hsub).trans_lt hT_le
          have := R'.edge_card e he; omega
        rw [Finset.not_subset] at hnot
        obtain ⟨a₀, ha₀e, ha₀T⟩ := hnot
        have hy0 : y a₀ = 0 := le_antisymm
          (by simp only [T, mem_filter, mem_univ, true_and, not_lt] at ha₀T; exact ha₀T)
          (hy_mem.1 a₀)
        rw [← mul_prod_erase e y ha₀e, hy0, zero_mul]
      rw [sum_congr rfl hsz, sum_const_zero, mul_zero]
    rw [← hy_eq, hP0]; norm_num
  · push Not at hT_le
    have hsum_T : ∑ a ∈ T, y a = 1 := by
      have h1 := hy_mem.2
      simp only [Real.rpow_one] at h1
      rw [← sum_filter_add_sum_filter_not univ (fun a : W ↦ 0 < y a)] at h1
      have h0 : ∑ a ∈ univ.filter (fun a : W ↦ ¬ 0 < y a), y a = 0 :=
        sum_eq_zero fun a ha ↦ le_antisymm
          (by simp only [mem_filter, mem_univ, true_and, not_lt] at ha; exact ha)
          (hy_mem.1 a)
      linarith
    have hT_pos : (0 : ℝ) < (#T : ℝ) := by positivity
    have heig_sum : (#T : ℝ) * R'.pSpectralRadius 1 ≤ (1 / 2 : ℝ) * (1 - 1 / (#T : ℝ)) := by
      have h1 : (#T : ℝ) * R'.pSpectralRadius 1 =
          ∑ a ∈ T, ∑ e ∈ R'.incEdges a, ∏ b ∈ e.erase a, y b := by
        have hterm_a : ∀ a ∈ T, R'.pSpectralRadius 1 =
            ∑ e ∈ R'.incEdges a, ∏ b ∈ e.erase a, y b := fun a ha ↦ by
          have h := R'.eigenequation_of_isPEigenvector_nonneg (by decide) zero_lt_one
            hy_mem.1 heig (mem_filter.mp ha).2
          simpa using h
        rw [sum_congr rfl fun a ha ↦ (hterm_a a ha).symm, sum_const, nsmul_eq_mul]
      have hmap_off : ∑ a ∈ T, ∑ e ∈ R'.incEdges a, ∏ b ∈ e.erase a, y b ≤
          (1 / 2 : ℝ) * ∑ p ∈ T.offDiag, y p.1 * y p.2 := by
        suffices h2 : 2 * ∑ a ∈ T, ∑ e ∈ R'.incEdges a, ∏ b ∈ e.erase a, y b ≤
            ∑ p ∈ T.offDiag, y p.1 * y p.2 by linarith
        have hsub_T : ∑ a ∈ T, ∑ e ∈ R'.incEdges a, ∏ b ∈ e.erase a, y b =
            ∑ a ∈ T, ∑ e ∈ (R'.incEdges a).filter (· ⊆ T), ∏ b ∈ e.erase a, y b := by
          refine sum_congr rfl fun a ha ↦ ?_
          rw [← sum_filter_add_sum_filter_not (R'.incEdges a) (· ⊆ T)]
          have hzero : ∑ e ∈ (R'.incEdges a).filter (fun e ↦ ¬ e ⊆ T),
              ∏ b ∈ e.erase a, y b = 0 :=
            sum_eq_zero fun e he ↦ by
              rcases mem_filter.mp he with ⟨_, hnot⟩
              obtain ⟨b₀, hb₀e, hb₀T⟩ := Finset.not_subset.mp hnot
              have hb₀_ne_a : b₀ ≠ a := fun h ↦ hb₀T (h ▸ ha)
              have hy0 : y b₀ = 0 := le_antisymm
                (by simp only [T, mem_filter, mem_univ, true_and, not_lt] at hb₀T; exact hb₀T)
                (hy_mem.1 b₀)
              rw [← mul_prod_erase (e.erase a) y (mem_erase.mpr ⟨hb₀_ne_a, hb₀e⟩), hy0, zero_mul]
          linarith
        rw [hsub_T, mul_sum]
        have hpair_prod : ∀ a ∈ T, ∀ e ∈ (R'.incEdges a).filter (· ⊆ T),
            2 * ∏ b ∈ e.erase a, y b = ∑ p ∈ (e.erase a).offDiag, y p.1 * y p.2 := by
          intro a _ e he
          rcases mem_incEdges_iff.mp (mem_filter.mp he).1 with ⟨heR, hae⟩
          have hcard2 : #(e.erase a) = 2 := by rw [card_erase_of_mem hae, R'.edge_card e heR]
          obtain ⟨b, c, hbc, her⟩ := card_eq_two.mp hcard2
          rw [her, prod_pair hbc]
          have hsq := sum_offDiag_add_sum_sq ({b, c} : Finset W) y
          rw [sum_pair hbc, sum_pair hbc] at hsq
          have halg : (y b + y c) ^ 2 = 2 * (y b * y c) + (y b ^ 2 + y c ^ 2) := by ring
          linarith
        have hrewrite : ∑ a ∈ T, 2 *
            ∑ e ∈ (R'.incEdges a).filter (· ⊆ T), ∏ b ∈ e.erase a, y b =
            ∑ p ∈ T.biUnion (fun a ↦ ((R'.incEdges a).filter (· ⊆ T)).biUnion
              fun e ↦ (e.erase a).offDiag), y p.1 * y p.2 := by
          rw [sum_biUnion]
          · refine sum_congr rfl fun a ha ↦ ?_
            rw [mul_sum, sum_biUnion]
            · exact sum_congr rfl fun e he ↦ hpair_prod a ha e he
            · intro e₁ he₁ e₂ he₂ hne
              exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
                rcases mem_offDiag.mp hp1 with ⟨hp1_er1, hp2_er1, hp12⟩
                rcases mem_offDiag.mp hp2 with ⟨hp1_er2, hp2_er2, _⟩
                rcases mem_incEdges_iff.mp (mem_filter.mp he₁).1 with ⟨heR1, hae1⟩
                rcases mem_incEdges_iff.mp (mem_filter.mp he₂).1 with ⟨heR2, hae2⟩
                have h1a : p.1 ≠ a := (mem_erase.mp hp1_er1).1
                have h2a : p.2 ≠ a := (mem_erase.mp hp2_er1).1
                have he1_eq : ({p.1, p.2, a} : Finset W) = e₁ :=
                  eq_of_subset_of_card_le (fun z hz ↦ by
                    simp only [mem_insert, mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl
                    exacts [mem_of_mem_erase hp1_er1, mem_of_mem_erase hp2_er1, hae1])
                    (by rw [R'.edge_card e₁ heR1,
                      card_insert_of_notMem (by simp [hp12, h1a]), card_pair h2a])
                have he2_eq : ({p.1, p.2, a} : Finset W) = e₂ :=
                  eq_of_subset_of_card_le (fun z hz ↦ by
                    simp only [mem_insert, mem_singleton] at hz
                    rcases hz with rfl | rfl | rfl
                    exacts [mem_of_mem_erase hp1_er2, mem_of_mem_erase hp2_er2, hae2])
                    (by rw [R'.edge_card e₂ heR2,
                      card_insert_of_notMem (by simp [hp12, h1a]), card_pair h2a])
                exact hne (he1_eq.symm.trans he2_eq)
          · intro a₁ _ a₂ _ hne
            exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
              rcases mem_biUnion.mp hp1 with ⟨e₁, he₁, hp1'⟩
              rcases mem_biUnion.mp hp2 with ⟨e₂, he₂, hp2'⟩
              rcases mem_offDiag.mp hp1' with ⟨hp1_er1, hp2_er1, hp12⟩
              rcases mem_offDiag.mp hp2' with ⟨hp1_er2, hp2_er2, _⟩
              rcases mem_incEdges_iff.mp (mem_filter.mp he₁).1 with ⟨heR1, hae1⟩
              rcases mem_incEdges_iff.mp (mem_filter.mp he₂).1 with ⟨heR2, hae2⟩
              have h1a1 : p.1 ≠ a₁ := (mem_erase.mp hp1_er1).1
              have h2a1 : p.2 ≠ a₁ := (mem_erase.mp hp2_er1).1
              have h1a2 : p.1 ≠ a₂ := (mem_erase.mp hp1_er2).1
              have h2a2 : p.2 ≠ a₂ := (mem_erase.mp hp2_er2).1
              have he1_eq : ({p.1, p.2, a₁} : Finset W) = e₁ :=
                eq_of_subset_of_card_le (fun z hz ↦ by
                  simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl
                  exacts [mem_of_mem_erase hp1_er1, mem_of_mem_erase hp2_er1, hae1])
                  (by rw [R'.edge_card e₁ heR1,
                    card_insert_of_notMem (by simp [hp12, h1a1]), card_pair h2a1])
              have he2_eq : ({p.1, p.2, a₂} : Finset W) = e₂ :=
                eq_of_subset_of_card_le (fun z hz ↦ by
                  simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl | rfl
                  exacts [mem_of_mem_erase hp1_er2, mem_of_mem_erase hp2_er2, hae2])
                  (by rw [R'.edge_card e₂ heR2,
                    card_insert_of_notMem (by simp [hp12, h1a2]), card_pair h2a2])
              obtain ⟨_, _, huniq⟩ := hR'_pair p.1 p.2 hp12
              have ha1_mem : ({p.1, p.2, a₁} : Finset W) ∈ R'.edges := he1_eq.symm ▸ heR1
              have ha2_mem : ({p.1, p.2, a₂} : Finset W) ∈ R'.edges := he2_eq.symm ▸ heR2
              exact hne ((huniq a₁ ha1_mem).trans (huniq a₂ ha2_mem).symm)
        rw [hrewrite]
        refine sum_le_sum_of_subset_of_nonneg (fun p hp ↦ ?_) (fun p _ _ ↦
          mul_nonneg (hy_mem.1 p.1) (hy_mem.1 p.2))
        rcases mem_biUnion.mp hp with ⟨a, _, hp'⟩
        rcases mem_biUnion.mp hp' with ⟨e, he, hp''⟩
        rcases mem_offDiag.mp hp'' with ⟨hp1, hp2, hp12⟩
        have heT := (mem_filter.mp he).2
        exact mem_offDiag.mpr ⟨heT (mem_of_mem_erase hp1), heT (mem_of_mem_erase hp2), hp12⟩
      have hoff_bound : ∑ p ∈ T.offDiag, y p.1 * y p.2 ≤ 1 - 1 / (#T : ℝ) := by
        have hsplit := sum_offDiag_add_sum_sq T y
        rw [hsum_T, one_pow] at hsplit
        let c : ℝ := 1 / (#T : ℝ)
        have hc_mul : (#T : ℝ) * c = 1 := mul_one_div_cancel hT_pos.ne'
        have hnn : (0 : ℝ) ≤ ∑ b ∈ T, (y b - c) ^ 2 := sum_nonneg fun b _ ↦ sq_nonneg _
        have hexp : ∑ b ∈ T, (y b - c) ^ 2 = (∑ b ∈ T, y b ^ 2) - c := by
          have hsq_exp : ∑ b ∈ T, (y b - c) ^ 2 =
              (∑ b ∈ T, y b ^ 2) - 2 * c * (∑ b ∈ T, y b) + (#T : ℝ) * c ^ 2 := by
            rw [sum_congr rfl fun b _ ↦ sub_sq (y b) c, sum_add_distrib, sum_sub_distrib,
              sum_const, nsmul_eq_mul]
            have hlin : ∑ x ∈ T, 2 * y x * c = 2 * c * ∑ x ∈ T, y x := by
              rw [mul_sum]; exact sum_congr rfl fun x _ ↦ by ring
            rw [hlin]
          rw [hsq_exp, hsum_T]
          calc (∑ b ∈ T, y b ^ 2) - 2 * c * 1 + (#T : ℝ) * c ^ 2
              = (∑ b ∈ T, y b ^ 2) - 2 * c + ((#T : ℝ) * c) * c := by ring
            _ = (∑ b ∈ T, y b ^ 2) - c := by rw [hc_mul]; ring
        linarith
      linarith
    have hT3 : (3 : ℝ) ≤ (#T : ℝ) := by exact_mod_cast hT_le
    have hmul_T : (#T : ℝ) ^ 2 * R'.pSpectralRadius 1 ≤ ((#T : ℝ) - 1) / 2 := by
      have h := mul_le_mul_of_nonneg_left heig_sum hT_pos.le
      have hsimp : (#T : ℝ) * ((1 / 2 : ℝ) * (1 - 1 / (#T : ℝ))) = ((#T : ℝ) - 1) / 2 := by
        field_simp [hT_pos.ne']
      linarith
    have h9 : 9 * (#T : ℝ) ^ 2 * R'.pSpectralRadius 1 ≤ (#T : ℝ) ^ 2 := by
      have h9m := mul_le_mul_of_nonneg_left hmul_T (by norm_num : (0 : ℝ) ≤ 9)
      have hid : (#T : ℝ) ^ 2 - 9 * (((#T : ℝ) - 1) / 2) =
          ((2 * (#T : ℝ) - 3) * ((#T : ℝ) - 3)) / 2 := by ring
      have hpos_q : 0 ≤ (2 * (#T : ℝ) - 3) * ((#T : ℝ) - 3) :=
        mul_nonneg (by linarith) (by linarith)
      linarith
    have hsq_pos : 0 < (#T : ℝ) ^ 2 := sq_pos_of_pos hT_pos
    exact (le_div_iff₀ (by norm_num : (0 : ℝ) < 9)).mpr
      (le_of_mul_le_mul_left (by linarith) hsq_pos)

private lemma steiner_weighted_lt_balancedTripartiteCount {W : Type*} [Fintype W] [DecidableEq W]
    {R' : UniformHypergraph 3 W} (hk_gt3 : 3 < Fintype.card W)
    (hR'_pair : ∀ a b : W, a ≠ b → ∃! c : W, ({a, b, c} : Finset W) ∈ R'.edges)
    {u : W → ℕ} (hu_pos : ∀ a : W, 1 ≤ u a) {n : ℕ} (hsum : ∑ a : W, u a = n) :
    ∑ e ∈ R'.edges, ∏ a ∈ e, u a < balancedTripartiteCount n := by
  classical
  set k := Fintype.card W with hk_def
  have hW_ne : Nonempty W := Fintype.card_pos_iff.mp (by omega)
  have hdeg_R' : ∀ a : W, 2 * R'.degree a = k - 1 := by
    intro a
    let P := (univ.erase a ×ˢ R'.incEdges a).filter fun p : W × Finset W ↦ p.1 ∈ p.2
    have hP1 : #P = #(univ.erase a) := by
      refine card_bij (fun p _ ↦ p.1) (fun p hp ↦ (mem_product.mp (mem_filter.mp hp).1).1)
        (fun p₁ hp₁ p₂ hp₂ hEq ↦ ?_) (fun b hb ↦ ?_)
      · rcases mem_filter.mp hp₁ with ⟨hp₁m, hb₁⟩
        rcases mem_filter.mp hp₂ with ⟨hp₂m, hb₂⟩
        rcases mem_product.mp hp₁m with ⟨hb₁_er, he₁⟩
        rcases mem_product.mp hp₂m with ⟨_, he₂⟩
        have hb_eq : p₁.1 = p₂.1 := hEq
        have hab : a ≠ p₁.1 := (mem_erase.mp hb₁_er).1.symm
        obtain ⟨c, _, huniq⟩ := hR'_pair a p₁.1 hab
        have he₁' : p₁.2 = {a, p₁.1, c} := by
          obtain ⟨x, hx_eq⟩ := card_eq_one.mp
            (by rw [card_sdiff_of_subset (fun z hz ↦ by
                  simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl
                  exacts [(mem_incEdges_iff.mp he₁).2, hb₁]),
                R'.edge_card p₁.2 (mem_incEdges_iff.mp he₁).1, card_pair hab] :
              #(p₁.2 \ {a, p₁.1}) = 1)
          rcases mem_sdiff.mp (hx_eq.symm ▸ mem_singleton_self x) with ⟨hx_in, hx_not⟩
          have hax : a ≠ x := fun h ↦ hx_not (by simp [h])
          have hbx : p₁.1 ≠ x := fun h ↦ hx_not (by simp [h])
          have hp1_eq : ({a, p₁.1, x} : Finset W) = p₁.2 :=
            eq_of_subset_of_card_le (fun z hz ↦ by
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              exacts [(mem_incEdges_iff.mp he₁).2, hb₁, hx_in])
              (by rw [R'.edge_card p₁.2 (mem_incEdges_iff.mp he₁).1,
                card_insert_of_notMem (by simp [hab, hax]), card_pair hbx])
          have hx_mem : ({a, p₁.1, x} : Finset W) ∈ R'.edges :=
            hp1_eq.symm ▸ (mem_incEdges_iff.mp he₁).1
          rw [← hp1_eq, huniq x hx_mem]
        have he₂' : p₂.2 = {a, p₁.1, c} := by
          have hb₂' : p₁.1 ∈ p₂.2 := hb_eq ▸ hb₂
          obtain ⟨x, hx_eq⟩ := card_eq_one.mp
            (by rw [card_sdiff_of_subset (fun z hz ↦ by
                  simp only [mem_insert, mem_singleton] at hz
                  rcases hz with rfl | rfl
                  exacts [(mem_incEdges_iff.mp he₂).2, hb₂']),
                R'.edge_card p₂.2 (mem_incEdges_iff.mp he₂).1, card_pair hab] :
              #(p₂.2 \ {a, p₁.1}) = 1)
          rcases mem_sdiff.mp (hx_eq.symm ▸ mem_singleton_self x) with ⟨hx_in, hx_not⟩
          have hax : a ≠ x := fun h ↦ hx_not (by simp [h])
          have hbx : p₁.1 ≠ x := fun h ↦ hx_not (by simp [h])
          have hp2_eq : ({a, p₁.1, x} : Finset W) = p₂.2 :=
            eq_of_subset_of_card_le (fun z hz ↦ by
              simp only [mem_insert, mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              exacts [(mem_incEdges_iff.mp he₂).2, hb₂', hx_in])
              (by rw [R'.edge_card p₂.2 (mem_incEdges_iff.mp he₂).1,
                card_insert_of_notMem (by simp [hab, hax]), card_pair hbx])
          have hx_mem : ({a, p₁.1, x} : Finset W) ∈ R'.edges :=
            hp2_eq.symm ▸ (mem_incEdges_iff.mp he₂).1
          rw [← hp2_eq, huniq x hx_mem]
        exact Prod.ext hb_eq (he₁'.trans he₂'.symm)
      · obtain ⟨c, hc, _⟩ := hR'_pair a b (mem_erase.mp hb).1.symm
        exact ⟨(b, {a, b, c}), mem_filter.mpr ⟨mem_product.mpr
          ⟨hb, mem_incEdges_iff.mpr ⟨hc, by simp⟩⟩, by simp⟩, rfl⟩
    have hP2 : #P = 2 * R'.degree a := by
      rw [degree_def]
      have hfib : P = (R'.incEdges a).biUnion fun e ↦ (e.erase a).image fun b ↦ (b, e) := by
        ext ⟨b, e⟩; simp only [P, mem_filter, mem_product, mem_erase, mem_univ, and_true,
          mem_biUnion, mem_image, Prod.mk.injEq]
        refine ⟨fun ⟨⟨hba, he⟩, hbe⟩ ↦ ⟨e, he, b, ⟨hba, hbe⟩, rfl, rfl⟩,
          fun ⟨e', he', b', ⟨hb'a, hb'e⟩, hb_eq, he_eq⟩ ↦ by
            subst hb_eq; subst he_eq; exact ⟨⟨hb'a, he'⟩, hb'e⟩⟩
      have hdisj : ∀ e₁ ∈ R'.incEdges a, ∀ e₂ ∈ R'.incEdges a, e₁ ≠ e₂ →
          Disjoint ((e₁.erase a).image fun b ↦ (b, e₁))
            ((e₂.erase a).image fun b ↦ (b, e₂)) :=
        fun e₁ _ e₂ _ hne ↦ Finset.disjoint_left.mpr fun p h1 h2 ↦ by
          rcases mem_image.mp h1 with ⟨_, _, rfl⟩
          rcases mem_image.mp h2 with ⟨_, _, hEq⟩
          exact hne (Prod.mk.inj hEq).2.symm
      have hcard_er : ∀ e ∈ R'.incEdges a, #((e.erase a).image fun b ↦ (b, e)) = 2 := fun e he ↦ by
        rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1),
          card_erase_of_mem (mem_incEdges_iff.mp he).2,
          R'.edge_card e (mem_incEdges_iff.mp he).1]
      rw [hfib, card_biUnion hdisj, sum_congr rfl hcard_er, sum_const, smul_eq_mul, mul_comm]
    have her_card : #(univ.erase a) = k - 1 := by rw [card_erase_of_mem (mem_univ a), card_univ]
    omega
  have h3m : 3 * #R'.edges = k * ((k - 1) / 2) := by
    have hsum_deg := R'.sum_degree_eq_mul_card_edges
    have hdeg_val : ∀ a : W, R'.degree a = (k - 1) / 2 := fun a ↦ by have := hdeg_R' a; omega
    rw [sum_congr rfl fun a _ ↦ hdeg_val a, sum_const, card_univ, ← hk_def,
      smul_eq_mul] at hsum_deg
    exact hsum_deg.symm
  have ⟨a₀⟩ := hW_ne
  have hk_ge7 : 7 ≤ k := by
    have h2d0 := hdeg_R' a₀
    rcases (by omega : k = 4 ∨ k = 5 ∨ k = 6 ∨ 7 ≤ k) with h4 | h5 | h6 | hge7
    · omega
    · rw [h5] at h3m; omega
    · omega
    · exact hge7
  have hlam_le : R'.pSpectralRadius 1 ≤ (1 : ℝ) / 9 := steiner_pSpectralRadius_one_le hR'_pair
  let w : W → ℕ := fun a ↦ u a - 1
  let Wsum : ℕ := ∑ a : W, w a
  have hu_eq_w : ∀ a : W, u a = 1 + w a := fun a ↦ by have := hu_pos a; dsimp [w]; omega
  have hW_sum : k + Wsum = n := by
    have h1 : ∑ a : W, u a = k + Wsum := by
      simp_rw [hu_eq_w]
      rw [sum_add_distrib, sum_const, card_univ, ← hk_def, smul_eq_mul, mul_one]
    omega
  have hn_ge7 : 7 ≤ n := by omega
  have hval_nat : ∑ e ∈ R'.edges, ∏ a ∈ e, u a = ∑ e ∈ R'.edges, ∏ a ∈ e, (1 + w a) :=
    sum_congr rfl fun e _ ↦ prod_congr rfl fun a _ ↦ hu_eq_w a
  have hexp_edge : ∀ e ∈ R'.edges,
      2 * ∏ a ∈ e, (1 + w a) =
        2 + 2 * (∑ a ∈ e, w a) + (∑ p ∈ e.offDiag, w p.1 * w p.2) + 2 * ∏ a ∈ e, w a := by
    intro e he
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp (R'.edge_card e he)
    have hsq := sum_offDiag_add_sum_sq ({a, b, c} : Finset W) w
    rw [sum_insert (by simp [hab, hac]), sum_pair hbc,
      sum_insert (by simp [hab, hac]), sum_pair hbc] at hsq
    rw [prod_insert (by simp [hab, hac]), prod_pair hbc,
      sum_insert (by simp [hab, hac]), sum_pair hbc,
      prod_insert (by simp [hab, hac]), prod_pair hbc]
    have halg : 2 * ((1 + w a) * ((1 + w b) * (1 + w c))) + (w a ^ 2 + (w b ^ 2 + w c ^ 2)) =
        2 + 2 * (w a + (w b + w c)) + (w a + (w b + w c)) ^ 2 + 2 * (w a * (w b * w c)) := by ring
    omega
  have hlin_sum : ∑ e ∈ R'.edges, ∑ a ∈ e, w a = ((k - 1) / 2) * Wsum := by
    have hswap : ∑ e ∈ R'.edges, ∑ a ∈ e, w a = ∑ a : W, ∑ e ∈ R'.incEdges a, w a := by
      simp_rw [incEdges_def, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun e _ ↦ ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter]
    rw [hswap]
    simp_rw [sum_const, ← degree_def, smul_eq_mul]
    have hdeg_eq : ∀ a : W, R'.degree a * w a = ((k - 1) / 2) * w a := fun a ↦ by
      have := hdeg_R' a; congr 1; omega
    rw [sum_congr rfl (fun a _ ↦ hdeg_eq a), ← mul_sum]
  have hquad_sum : ∑ e ∈ R'.edges, ∑ p ∈ e.offDiag, w p.1 * w p.2 ≤ Wsum ^ 2 := by
    have hbi : ∑ e ∈ R'.edges, ∑ p ∈ e.offDiag, w p.1 * w p.2 =
        ∑ p ∈ R'.edges.biUnion (fun e ↦ e.offDiag), w p.1 * w p.2 := by
      rw [sum_biUnion]
      intro e₁ he₁ e₂ he₂ hne
      exact Finset.disjoint_left.mpr fun p hp1 hp2 ↦ by
        rcases mem_offDiag.mp hp1 with ⟨hp1_e1, hp2_e1, hp12⟩
        rcases mem_offDiag.mp hp2 with ⟨hp1_e2, hp2_e2, _⟩
        obtain ⟨_, _, huniq⟩ := hR'_pair p.1 p.2 hp12
        obtain ⟨z₁, hz1_eq⟩ := card_eq_one.mp
          (by rw [card_sdiff_of_subset (fun z hz ↦ by
                simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption),
              R'.edge_card e₁ he₁, card_pair hp12] : #(e₁ \ {p.1, p.2}) = 1)
        rcases mem_sdiff.mp (hz1_eq.symm ▸ mem_singleton_self z₁) with ⟨hz1_e, hz1_not⟩
        have h1z1 : p.1 ≠ z₁ := fun h ↦ hz1_not (by simp [h])
        have h2z1 : p.2 ≠ z₁ := fun h ↦ hz1_not (by simp [h])
        have he1_eq : ({p.1, p.2, z₁} : Finset W) = e₁ :=
          eq_of_subset_of_card_le (fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption)
            (by rw [R'.edge_card e₁ he₁,
              card_insert_of_notMem (by simp [hp12, h1z1]), card_pair h2z1])
        obtain ⟨z₂, hz2_eq⟩ := card_eq_one.mp
          (by rw [card_sdiff_of_subset (fun z hz ↦ by
                simp only [mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl <;> assumption),
              R'.edge_card e₂ he₂, card_pair hp12] : #(e₂ \ {p.1, p.2}) = 1)
        rcases mem_sdiff.mp (hz2_eq.symm ▸ mem_singleton_self z₂) with ⟨hz2_e, hz2_not⟩
        have h1z2 : p.1 ≠ z₂ := fun h ↦ hz2_not (by simp [h])
        have h2z2 : p.2 ≠ z₂ := fun h ↦ hz2_not (by simp [h])
        have he2_eq : ({p.1, p.2, z₂} : Finset W) = e₂ :=
          eq_of_subset_of_card_le (fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption)
            (by rw [R'.edge_card e₂ he₂,
              card_insert_of_notMem (by simp [hp12, h1z2]), card_pair h2z2])
        have hz1_mem : ({p.1, p.2, z₁} : Finset W) ∈ R'.edges := he1_eq.symm ▸ he₁
        have hz2_mem : ({p.1, p.2, z₂} : Finset W) ∈ R'.edges := he2_eq.symm ▸ he₂
        have hz12 : z₁ = z₂ := (huniq z₁ hz1_mem).trans (huniq z₂ hz2_mem).symm
        exact hne (he1_eq.symm.trans (hz12 ▸ he2_eq))
    rw [hbi]
    calc ∑ p ∈ R'.edges.biUnion (fun e ↦ e.offDiag), w p.1 * w p.2
        ≤ ∑ p ∈ (univ : Finset W).offDiag, w p.1 * w p.2 :=
          sum_le_sum_of_subset fun p hp ↦ by
            rcases mem_biUnion.mp hp with ⟨_, _, hp'⟩
            rcases mem_offDiag.mp hp' with ⟨_, _, hp12⟩
            exact mem_offDiag.mpr ⟨mem_univ _, mem_univ _, hp12⟩
      _ ≤ ∑ p ∈ (univ : Finset W) ×ˢ (univ : Finset W), w p.1 * w p.2 :=
          sum_le_sum_of_subset fun p _ ↦ mem_product.mpr ⟨mem_univ _, mem_univ _⟩
      _ = Wsum ^ 2 := by rw [sum_product, ← sum_mul_sum, ← sq]
  have hcub_sum : (27 : ℝ) * ∑ e ∈ R'.edges, ∏ a ∈ e, (w a : ℝ) ≤ (Wsum : ℝ) ^ 3 := by
    by_cases hW0 : Wsum = 0
    · have hw0 : ∀ a : W, w a = 0 := fun a ↦ (sum_eq_zero_iff.mp hW0) a (mem_univ a)
      have hzero_cub : ∑ e ∈ R'.edges, ∏ a ∈ e, (w a : ℝ) = 0 :=
        sum_eq_zero fun e he ↦ by
          obtain ⟨a, ha⟩ := card_pos.mp (by rw [R'.edge_card e he]; decide : 0 < #e)
          rw [← mul_prod_erase e _ ha, hw0 a]; simp
      rw [hzero_cub, hW0]; norm_num
    · have hW_pos : (0 : ℝ) < (Wsum : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hW0)
      let z : W → ℝ := fun a ↦ (w a : ℝ) / (Wsum : ℝ)
      have hz_mem : z ∈ lpSphereNonneg 1 W := by
        refine ⟨fun a ↦ div_nonneg (Nat.cast_nonneg _) hW_pos.le, ?_⟩
        simp only [z, Real.rpow_one, div_eq_mul_inv, ← sum_mul]
        have hsum_cast : ∑ a : W, (w a : ℝ) = (Wsum : ℝ) := by dsimp [Wsum]; push_cast; rfl
        rw [hsum_cast, mul_inv_cancel₀ hW_pos.ne']
      have hpoly_le := (polyForm_le_pSpectralRadius zero_lt_one R'
        (lpSphereNonneg_subset_lpSphere 1 W hz_mem)).trans hlam_le
      rw [polyForm_def] at hpoly_le
      have hprod_z : ∀ e ∈ R'.edges,
          ∏ a ∈ e, z a = (∏ a ∈ e, (w a : ℝ)) * ((Wsum : ℝ) ^ 3)⁻¹ := fun e he ↦ by
        dsimp [z]
        simp only [div_eq_mul_inv, prod_mul_distrib, prod_const, R'.edge_card e he, inv_pow]
      rw [sum_congr rfl hprod_z, ← sum_mul] at hpoly_le
      have hmulW : 3 * ∑ e ∈ R'.edges, ∏ a ∈ e, (w a : ℝ) ≤ (1 / 9 : ℝ) * (Wsum : ℝ) ^ 3 := by
        have h := mul_le_mul_of_nonneg_right hpoly_le (pow_nonneg hW_pos.le 3)
        have hcanc : (3 : ℝ) * ((∑ e ∈ R'.edges, ∏ a ∈ e, (w a : ℝ)) * ((Wsum : ℝ) ^ 3)⁻¹) *
            (Wsum : ℝ) ^ 3 = 3 * ∑ e ∈ R'.edges, ∏ a ∈ e, (w a : ℝ) := by
          rw [mul_assoc, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hW_pos.ne'), mul_one]
        linarith
      linarith
  set val := ∑ e ∈ R'.edges, ∏ a ∈ e, u a
  have hval_double : 2 * (val : ℝ) ≤
      (k : ℝ) * ((k : ℝ) - 1) / 3 + ((k : ℝ) - 1) * (Wsum : ℝ) +
        (Wsum : ℝ) ^ 2 + (2 / 27 : ℝ) * (Wsum : ℝ) ^ 3 := by
    have hnat_eq : 2 * val =
        2 * #R'.edges + 2 * (((k - 1) / 2) * Wsum) +
          (∑ e ∈ R'.edges, ∑ p ∈ e.offDiag, w p.1 * w p.2) +
          2 * ∑ e ∈ R'.edges, ∏ a ∈ e, w a := by
      rw [show val = ∑ e ∈ R'.edges, ∏ a ∈ e, (1 + w a) from hval_nat,
        mul_sum, sum_congr rfl hexp_edge, sum_add_distrib, sum_add_distrib,
        sum_add_distrib, sum_const, smul_eq_mul, Nat.mul_comm #R'.edges 2,
        ← mul_sum, hlin_sum, ← mul_sum]
    have hcast_eq : 2 * (val : ℝ) =
        2 * (#R'.edges : ℝ) + 2 * ((((k - 1) / 2 : ℕ) : ℝ) * (Wsum : ℝ)) +
          ((∑ e ∈ R'.edges, ∑ p ∈ e.offDiag, w p.1 * w p.2 : ℕ) : ℝ) +
          2 * ∑ e ∈ R'.edges, ∏ a ∈ e, (w a : ℝ) := by exact_mod_cast hnat_eq
    have h2div : 2 * ((k - 1) / 2) = k - 1 := by have := hdeg_R' a₀; omega
    have h6m_real : 6 * (#R'.edges : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
      have h6 : 6 * #R'.edges = k * (k - 1) :=
        calc 6 * #R'.edges = 2 * (3 * #R'.edges) := by ring
          _ = 2 * (k * ((k - 1) / 2)) := by rw [h3m]
          _ = k * (2 * ((k - 1) / 2)) := by ring
          _ = k * (k - 1) := by rw [h2div]
      have hcast6 : (6 : ℝ) * (#R'.edges : ℝ) = (k : ℝ) * ((k - 1 : ℕ) : ℝ) := by exact_mod_cast h6
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast6
    have h2d_real : 2 * (((k - 1) / 2 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have hcast2 : (2 : ℝ) * (((k - 1) / 2 : ℕ) : ℝ) = ((k - 1 : ℕ) : ℝ) := by
        exact_mod_cast h2div
      rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast2
    rw [← mul_assoc (2 : ℝ), h2d_real] at hcast_eq
    have hquad_real : ((∑ e ∈ R'.edges, ∑ p ∈ e.offDiag, w p.1 * w p.2 : ℕ) : ℝ) ≤
        (Wsum : ℝ) ^ 2 := by exact_mod_cast hquad_sum
    linarith
  have hk_real : (7 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge7
  have hW_nonneg : (0 : ℝ) ≤ (Wsum : ℝ) := Nat.cast_nonneg Wsum
  have hn_eq_real : (n : ℝ) = (k : ℝ) + (Wsum : ℝ) := by exact_mod_cast hW_sum.symm
  have hstrict_cube : 27 * (val : ℝ) < ((n : ℝ) - 1) ^ 3 := by
    have hk_poly : 0 < 2 * ((k : ℝ) - 1) ^ 3 - 9 * (k : ℝ) * ((k : ℝ) - 1) := by
      have hfac : 2 * ((k : ℝ) - 1) ^ 3 - 9 * (k : ℝ) * ((k : ℝ) - 1) =
          ((k : ℝ) - 1) * (2 * ((k : ℝ) - 7) ^ 2 + 15 * ((k : ℝ) - 7) + 9) := by ring
      rw [hfac]
      exact mul_pos (by linarith) (by linarith [sq_nonneg ((k : ℝ) - 7)])
    have hquad_poly : 0 ≤ (6 * ((k : ℝ) - 1) ^ 2 - 27 * ((k : ℝ) - 1)) * (Wsum : ℝ) +
        (6 * ((k : ℝ) - 1) - 27) * (Wsum : ℝ) ^ 2 := by
      refine add_nonneg (mul_nonneg ?_ hW_nonneg) (mul_nonneg (by linarith) (sq_nonneg _))
      rw [show 6 * ((k : ℝ) - 1) ^ 2 - 27 * ((k : ℝ) - 1) =
        ((k : ℝ) - 1) * (6 * (k : ℝ) - 33) by ring]
      exact mul_nonneg (by linarith) (by linarith)
    have hdiff : ((k : ℝ) + (Wsum : ℝ) - 1) ^ 3 -
        27 * ((k : ℝ) * ((k : ℝ) - 1) / 3 + ((k : ℝ) - 1) * (Wsum : ℝ) +
          (Wsum : ℝ) ^ 2 + (2 / 27 : ℝ) * (Wsum : ℝ) ^ 3) / 2 =
        (2 * ((k : ℝ) - 1) ^ 3 - 9 * (k : ℝ) * ((k : ℝ) - 1)) / 2 +
        ((6 * ((k : ℝ) - 1) ^ 2 - 27 * ((k : ℝ) - 1)) * (Wsum : ℝ) +
          (6 * ((k : ℝ) - 1) - 27) * (Wsum : ℝ) ^ 2) / 2 := by ring
    rw [hn_eq_real]; linarith
  have hcube_le_t3 : ((n : ℝ) - 1) ^ 3 ≤ 27 * (balancedTripartiteCount n : ℝ) := by
    have hn_real : (7 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_ge7
    have hlow := (balancedTripartiteCount_real_bounds n).1
    have hgap : ((n : ℝ) ^ 3 - 3 * (n : ℝ) - 2) - ((n : ℝ) - 1) ^ 3 =
        3 * ((n : ℝ) - 7) ^ 2 + 36 * ((n : ℝ) - 7) + 104 := by ring
    linarith [sq_nonneg ((n : ℝ) - 7)]
  have hlt_r : (val : ℝ) < (balancedTripartiteCount n : ℝ) := by linarith
  exact_mod_cast hlt_r

private lemma sat_cancellative_bound {H : UniformHypergraph 3 V} (hcan : H.IsCancellative)
    (hsat : ∀ u v : V, u ≠ v → ¬ H.shadowGraph.Adj u v → H.linkGraph u = H.linkGraph v) :
    #H.edges ≤ balancedTripartiteCount (Fintype.card V) ∧
      (#H.edges = balancedTripartiteCount (Fintype.card V) → H.IsCompleteTripartite3) := by
  classical
  let s : Setoid V := ⟨fun u v ↦ H.linkGraph u = H.linkGraph v,
    ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩⟩
  let Q := Quotient s
  have hclass_indep : ∀ u v : V, H.linkGraph u = H.linkGraph v → ¬ H.shadowGraph.Adj u v := by
    intro u v hlink hadj
    rcases hadj with ⟨huv, e, he, hsub⟩
    obtain ⟨z, hz_eq⟩ := card_eq_one.mp
      (by rw [card_sdiff_of_subset hsub, H.edge_card e he, card_pair huv] : #(e \ {u, v}) = 1)
    rcases mem_sdiff.mp (hz_eq.symm ▸ mem_singleton_self z) with ⟨hze, hz_not⟩
    have huz : u ≠ z := fun h ↦ hz_not (by simp [h])
    have hvz : v ≠ z := fun h ↦ hz_not (by simp [h])
    have he_eq : ({u, v, z} : Finset V) = e :=
      eq_of_subset_of_card_le (fun a ha ↦ by
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        exacts [hsub (by simp), hsub (by simp), hze])
        (by rw [H.edge_card e he, card_insert_of_notMem (by simp [huv, huz]), card_pair hvz])
    have hadj_u : (H.linkGraph u).Adj v z := ⟨hvz, he_eq.symm ▸ he⟩
    have hadj_v : (H.linkGraph v).Adj v z := hlink ▸ hadj_u
    exact H.not_linkGraph_adj_self_left v z hadj_v
  have hedge_congr : ∀ {a₁ a₂ b₁ b₂ c₁ c₂ : V},
      H.linkGraph a₁ = H.linkGraph a₂ → H.linkGraph b₁ = H.linkGraph b₂ →
      H.linkGraph c₁ = H.linkGraph c₂ →
      (({a₁, b₁, c₁} : Finset V) ∈ H.edges ↔ ({a₂, b₂, c₂} : Finset V) ∈ H.edges) := by
    have step1 : ∀ {x₁ x₂ y z : V}, H.linkGraph x₁ = H.linkGraph x₂ →
        (({x₁, y, z} : Finset V) ∈ H.edges ↔ ({x₂, y, z} : Finset V) ∈ H.edges) := by
      intro x₁ x₂ y z hx
      by_cases hyz : y = z
      · subst hyz
        have h1 : #({x₁, y, y} : Finset V) ≤ 2 := by
          have : ({x₁, y, y} : Finset V) = {x₁, y} := by ext w; simp
          rw [this]; exact card_insert_le _ _
        have h2 : #({x₂, y, y} : Finset V) ≤ 2 := by
          have : ({x₂, y, y} : Finset V) = {x₂, y} := by ext w; simp
          rw [this]; exact card_insert_le _ _
        exact ⟨fun h ↦ absurd (H.edge_card _ h) (by omega),
          fun h ↦ absurd (H.edge_card _ h) (by omega)⟩
      · have hiff : (H.linkGraph x₁).Adj y z ↔ (H.linkGraph x₂).Adj y z := by rw [hx]
        simpa [linkGraph_adj, hyz] using hiff
    intro a₁ a₂ b₁ b₂ c₁ c₂ ha hb hc
    have hrot1 : ∀ x y z : V, ({x, y, z} : Finset V) = {y, x, z} :=
      fun x y z ↦ by ext w; simp only [mem_insert, mem_singleton]; tauto
    have hrot2 : ∀ x y z : V, ({x, y, z} : Finset V) = {z, y, x} :=
      fun x y z ↦ by ext w; simp only [mem_insert, mem_singleton]; tauto
    calc ({a₁, b₁, c₁} : Finset V) ∈ H.edges
        ↔ ({a₂, b₁, c₁} : Finset V) ∈ H.edges := step1 ha
      _ ↔ ({b₁, a₂, c₁} : Finset V) ∈ H.edges := by rw [hrot1]
      _ ↔ ({b₂, a₂, c₁} : Finset V) ∈ H.edges := step1 hb
      _ ↔ ({c₁, a₂, b₂} : Finset V) ∈ H.edges := by rw [hrot2]
      _ ↔ ({c₂, a₂, b₂} : Finset V) ∈ H.edges := step1 hc
      _ ↔ ({a₂, b₂, c₂} : Finset V) ∈ H.edges := by rw [hrot2, hrot1]
  let R : UniformHypergraph 3 Q :=
    { edges := (univ.powersetCard 3).filter fun E ↦ (E.image Quotient.out) ∈ H.edges
      edge_card := fun E hE ↦ (mem_powersetCard.mp (mem_filter.mp hE).1).2 }
  have hR_mem_triple : ∀ {q₁ q₂ q₃ : Q}, q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      (({q₁, q₂, q₃} : Finset Q) ∈ R.edges ↔
        ({q₁.out, q₂.out, q₃.out} : Finset V) ∈ H.edges) := by
    intro q₁ q₂ q₃ h12 h13 h23
    simp only [R, mem_filter, mem_powersetCard, subset_univ, true_and, image_insert,
      image_singleton]
    refine ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨?_, h⟩⟩
    rw [card_insert_of_notMem (by simp [h12, h13]), card_pair h23]
  have hR_can : R.IsCancellative := isCancellative_iff.mpr fun A hA B hB C hC hne hsub ↦ by
    have hA' : A.image Quotient.out ∈ H.edges := (mem_filter.mp hA).2
    have hB' : B.image Quotient.out ∈ H.edges := (mem_filter.mp hB).2
    have hC' : C.image Quotient.out ∈ H.edges := (mem_filter.mp hC).2
    refine isCancellative_iff.mp hcan _ hA' _ hB' _ hC'
      (fun hEq ↦ hne (by
        ext q
        have hmem : q.out ∈ A.image Quotient.out ↔ q.out ∈ B.image Quotient.out := by rw [hEq]
        simpa only [mem_image, Quotient.out_inj, exists_eq_right] using hmem))
      (fun x hx ↦ ?_)
    rcases mem_symmDiff.mp hx with ⟨hxA, hxB⟩ | ⟨hxB, hxA⟩
    · rcases mem_image.mp hxA with ⟨q, hqA, rfl⟩
      exact mem_image_of_mem _ (hsub (mem_symmDiff.mpr (Or.inl ⟨hqA,
        fun hqB ↦ hxB (mem_image_of_mem _ hqB)⟩)))
    · rcases mem_image.mp hxB with ⟨q, hqB, rfl⟩
      exact mem_image_of_mem _ (hsub (mem_symmDiff.mpr (Or.inr ⟨hqB,
        fun hqA ↦ hxA (mem_image_of_mem _ hqA)⟩)))
  have hR_pair : ∀ q₁ q₂ : Q, q₁ ≠ q₂ → ∃ q₃ : Q, ({q₁, q₂, q₃} : Finset Q) ∈ R.edges := by
    intro q₁ q₂ h12
    have hlink_ne : H.linkGraph q₁.out ≠ H.linkGraph q₂.out := fun h ↦
      h12 ((Quotient.out_eq q₁).symm.trans
        ((Quotient.sound (show s.r q₁.out q₂.out from h)).trans (Quotient.out_eq q₂)))
    have hout_ne : q₁.out ≠ q₂.out := fun h ↦ hlink_ne (congrArg _ h)
    have hadj : H.shadowGraph.Adj q₁.out q₂.out := by
      by_contra hn; exact hlink_ne (hsat _ _ hout_ne hn)
    rcases hadj with ⟨_, e, he, hsub⟩
    obtain ⟨z, hz_eq⟩ := card_eq_one.mp
      (by rw [card_sdiff_of_subset hsub, H.edge_card e he, card_pair hout_ne] :
        #(e \ {q₁.out, q₂.out}) = 1)
    rcases mem_sdiff.mp (hz_eq.symm ▸ mem_singleton_self z) with ⟨hze, hz_not⟩
    have h1z : q₁.out ≠ z := fun h ↦ hz_not (by simp [h])
    have h2z : q₂.out ≠ z := fun h ↦ hz_not (by simp [h])
    have he_eq : ({q₁.out, q₂.out, z} : Finset V) = e :=
      eq_of_subset_of_card_le (fun a ha ↦ by
        simp only [mem_insert, mem_singleton] at ha
        rcases ha with rfl | rfl | rfl
        exacts [hsub (by simp), hsub (by simp), hze])
        (by rw [H.edge_card e he, card_insert_of_notMem (by simp [hout_ne, h1z]), card_pair h2z])
    let q₃ : Q := Quotient.mk s z
    have hq₃_rel : H.linkGraph z = H.linkGraph q₃.out :=
      Quotient.exact (Quotient.out_eq q₃).symm
    have h13 : q₁ ≠ q₃ := fun h ↦ hclass_indep q₁.out z (h ▸ hq₃_rel.symm)
      ⟨h1z, e, he, fun a ha ↦ by
        simp only [mem_insert, mem_singleton] at ha;
          rcases ha with rfl | rfl <;> [exact hsub (by simp); exact hze]⟩
    have h23 : q₂ ≠ q₃ := fun h ↦ hclass_indep q₂.out z (h ▸ hq₃_rel.symm)
      ⟨h2z, e, he, fun a ha ↦ by
        simp only [mem_insert, mem_singleton] at ha;
          rcases ha with rfl | rfl <;> [exact hsub (by simp); exact hze]⟩
    refine ⟨q₃, (hR_mem_triple h12 h13 h23).mpr ?_⟩
    exact (hedge_congr rfl rfl hq₃_rel).mp (he_eq.symm ▸ he)
  have hR_uniq : ∀ {q₁ q₂ q₃ q₃' : Q}, q₁ ≠ q₂ →
      ({q₁, q₂, q₃} : Finset Q) ∈ R.edges → ({q₁, q₂, q₃'} : Finset Q) ∈ R.edges → q₃ = q₃' := by
    intro q₁ q₂ q₃ q₃' h12 he1 he2
    by_contra h33'
    have h13 : q₁ ≠ q₃ := fun h ↦ by
      have : #({q₁, q₂, q₃} : Finset Q) ≤ 2 := by
        subst h; have h2 : ({q₁, q₂, q₁} : Finset Q) = {q₁, q₂} := by ext x; simp; tauto
        rw [h2]; exact (card_pair h12).le
      have := R.edge_card _ he1; omega
    have h23 : q₂ ≠ q₃ := fun h ↦ by
      have : #({q₁, q₂, q₃} : Finset Q) ≤ 2 := by
        subst h; have h2 : ({q₁, q₂, q₂} : Finset Q) = {q₁, q₂} := by ext x; simp
        rw [h2]; exact (card_pair h12).le
      have := R.edge_card _ he1; omega
    have h13' : q₁ ≠ q₃' := fun h ↦ by
      have : #({q₁, q₂, q₃'} : Finset Q) ≤ 2 := by
        subst h; have h2 : ({q₁, q₂, q₁} : Finset Q) = {q₁, q₂} := by ext x; simp; tauto
        rw [h2]; exact (card_pair h12).le
      have := R.edge_card _ he2; omega
    have h23' : q₂ ≠ q₃' := fun h ↦ by
      have : #({q₁, q₂, q₃'} : Finset Q) ≤ 2 := by
        subst h; have h2 : ({q₁, q₂, q₂} : Finset Q) = {q₁, q₂} := by ext x; simp
        rw [h2]; exact (card_pair h12).le
      have := R.edge_card _ he2; omega
    obtain ⟨q₄, he3⟩ := hR_pair q₃ q₃' h33'
    refine isCancellative_iff.mp hR_can _ he1 _ he2 _ he3 (fun hEq ↦ ?_) (fun x hx ↦ ?_)
    · have : q₃ ∈ ({q₁, q₂, q₃'} : Finset Q) := hEq ▸ by simp
      simp [h13.symm, h23.symm, h33'] at this
    · rw [mem_symmDiff] at hx
      simp only [mem_insert, mem_singleton] at hx ⊢
      rcases hx with ⟨rfl | rfl | rfl, hnot⟩ | ⟨rfl | rfl | rfl, hnot⟩ <;> simp_all
  let F (q : Q) : Finset V := univ.filter fun v : V ↦ Quotient.mk s v = q
  let w : Q → ℕ := fun q ↦ #(F q)
  have hw_pos : ∀ q : Q, 1 ≤ w q := fun q ↦
    card_pos.mpr ⟨q.out, mem_filter.mpr ⟨mem_univ _, Quotient.out_eq q⟩⟩
  have hw_sum : ∑ q : Q, w q = Fintype.card V := by
    have hpart_fib : (univ : Finset V) = univ.biUnion F := by ext v; simp [F]
    have hdisj_fib : ∀ q₁ ∈ (univ : Finset Q), ∀ q₂ ∈ (univ : Finset Q), q₁ ≠ q₂ →
        Disjoint (F q₁) (F q₂) := fun q₁ _ q₂ _ hne ↦
      Finset.disjoint_left.mpr fun v h1 h2 ↦ hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp
        h2).2)
    rw [← card_univ, hpart_fib, card_biUnion hdisj_fib]
  have hH_edges_eq : #H.edges = ∑ E ∈ R.edges, ∏ q ∈ E, w q := by
    have hbij : H.edges = R.edges.biUnion fun E ↦
        (univ.powersetCard 3).filter fun e ↦ e.image (Quotient.mk s) = E := by
      ext e
      simp only [R, mem_biUnion, mem_filter, mem_powersetCard, subset_univ, true_and]
      refine ⟨fun heH ↦ ?_, ?_⟩
      · have he3 : #e = 3 := H.edge_card e heH
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp he3
        have hqab : Quotient.mk s a ≠ Quotient.mk s b := fun h ↦
          hclass_indep a b (Quotient.exact h) ⟨hab, _, heH, fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp⟩
        have hqac : Quotient.mk s a ≠ Quotient.mk s c := fun h ↦
          hclass_indep a c (Quotient.exact h) ⟨hac, _, heH, fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp⟩
        have hqbc : Quotient.mk s b ≠ Quotient.mk s c := fun h ↦
          hclass_indep b c (Quotient.exact h) ⟨hbc, _, heH, fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp⟩
        refine ⟨({a, b, c} : Finset V).image (Quotient.mk s), ⟨?_, ?_⟩, he3, rfl⟩
        · rw [image_insert, image_insert, image_singleton,
            card_insert_of_notMem (by simp [hqab, hqac]), card_pair hqbc]
        · simp only [image_insert, image_singleton]
          exact (hedge_congr (Quotient.exact (Quotient.out_eq (Quotient.mk s a)))
            (Quotient.exact (Quotient.out_eq (Quotient.mk s b)))
            (Quotient.exact (Quotient.out_eq (Quotient.mk s c)))).mpr heH
      · rintro ⟨E, ⟨hE3, hEout⟩, he3, rfl⟩
        obtain ⟨q₁, q₂, q₃, h12, h13, h23, hE_eq⟩ := card_eq_three.mp hE3
        obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp he3
        rw [hE_eq] at hEout
        have himg_eq : ({a, b, c} : Finset V).image (Quotient.mk s) = {q₁, q₂, q₃} := hE_eq ▸ rfl
        have hpick : ∀ q ∈ ({q₁, q₂, q₃} : Finset Q),
            ∃ x ∈ ({a, b, c} : Finset V), Quotient.mk s x = q := fun q hq ↦ by
          have hq' : q ∈ ({a, b, c} : Finset V).image (Quotient.mk s) := himg_eq ▸ hq
          rcases mem_image.mp hq' with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩
        obtain ⟨x₁, hx₁, hqx₁⟩ := hpick q₁ (by simp)
        obtain ⟨x₂, hx₂, hqx₂⟩ := hpick q₂ (by simp)
        obtain ⟨x₃, hx₃, hqx₃⟩ := hpick q₃ (by simp)
        have hx12 : x₁ ≠ x₂ := fun h ↦ h12 (hqx₁.symm.trans (h ▸ hqx₂))
        have hx13 : x₁ ≠ x₃ := fun h ↦ h13 (hqx₁.symm.trans (h ▸ hqx₃))
        have hx23 : x₂ ≠ x₃ := fun h ↦ h23 (hqx₂.symm.trans (h ▸ hqx₃))
        have habc_eq : ({a, b, c} : Finset V) = {x₁, x₂, x₃} :=
          (eq_of_subset_of_card_le (fun z hz ↦ by
            simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl | rfl <;> assumption)
            (by rw [he3, card_insert_of_notMem (by simp [hx12, hx13]), card_pair hx23])).symm
        rw [habc_eq]
        rw [image_insert, image_insert, image_singleton] at hEout
        exact (hedge_congr (Quotient.exact (hqx₁.trans (Quotient.out_eq q₁).symm))
          (Quotient.exact (hqx₂.trans (Quotient.out_eq q₂).symm))
          (Quotient.exact (hqx₃.trans (Quotient.out_eq q₃).symm))).mpr hEout
    have hdisj_E : ∀ E₁ ∈ R.edges, ∀ E₂ ∈ R.edges, E₁ ≠ E₂ →
        Disjoint ((univ.powersetCard 3).filter fun e ↦ e.image (Quotient.mk s) = E₁)
          ((univ.powersetCard 3).filter fun e ↦ e.image (Quotient.mk s) = E₂) :=
      fun E₁ _ E₂ _ hne ↦ Finset.disjoint_left.mpr fun e h1 h2 ↦
        hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hfib_card : ∀ E ∈ R.edges,
        #((univ.powersetCard 3).filter fun e ↦ e.image (Quotient.mk s) = E) = ∏ q ∈ E, w q := by
      intro E hE
      obtain ⟨q₁, q₂, q₃, h12, h13, h23, rfl⟩ := card_eq_three.mp (R.edge_card E hE)
      rw [prod_insert (by simp [h12, h13]), prod_pair h23]
      change #((univ.powersetCard 3).filter fun e ↦ e.image (Quotient.mk s) = {q₁, q₂, q₃}) =
        #(F q₁) * (#(F q₂) * #(F q₃))
      rw [← mul_assoc, ← card_product, ← card_product]
      symm
      refine card_bij (fun t _ ↦ ({t.1.1, t.1.2, t.2} : Finset V)) ?_ ?_ ?_
      · rintro ⟨⟨a, b⟩, c⟩ ht
        rcases mem_product.mp ht with ⟨hab_m, hc_m⟩
        rcases mem_product.mp hab_m with ⟨ha_m, hb_m⟩
        have hqa := (mem_filter.mp ha_m).2
        have hqb := (mem_filter.mp hb_m).2
        have hqc := (mem_filter.mp hc_m).2
        have hab : a ≠ b := fun h ↦ h12 (hqa.symm.trans (h ▸ hqb))
        have hac : a ≠ c := fun h ↦ h13 (hqa.symm.trans (h ▸ hqc))
        have hbc : b ≠ c := fun h ↦ h23 (hqb.symm.trans (h ▸ hqc))
        refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, ?_⟩
        · rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
        · rw [image_insert, image_insert, image_singleton, hqa, hqb, hqc]
      · rintro ⟨⟨a₁, b₁⟩, c₁⟩ ht₁ ⟨⟨a₂, b₂⟩, c₂⟩ ht₂ hEq
        rcases mem_product.mp ht₁ with ⟨hab₁, hc₁⟩; rcases mem_product.mp hab₁ with ⟨ha₁, hb₁⟩
        rcases mem_product.mp ht₂ with ⟨hab₂, hc₂⟩; rcases mem_product.mp hab₂ with ⟨ha₂, hb₂⟩
        have hqa₁ := (mem_filter.mp ha₁).2; have hqb₁ := (mem_filter.mp hb₁).2
        have hqc₁ := (mem_filter.mp hc₁).2
        have hqa₂ := (mem_filter.mp ha₂).2; have hqb₂ := (mem_filter.mp hb₂).2
        have hqc₂ := (mem_filter.mp hc₂).2
        have ha_eq : a₁ = a₂ := by
          have hm : a₁ ∈ ({a₂, b₂, c₂} : Finset V) := hEq ▸ by simp
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          exacts [rfl, absurd (hqa₁.symm.trans hqb₂) h12, absurd (hqa₁.symm.trans hqc₂) h13]
        have hb_eq : b₁ = b₂ := by
          have hm : b₁ ∈ ({a₂, b₂, c₂} : Finset V) := hEq ▸ by simp
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          exacts [absurd (hqb₁.symm.trans hqa₂) h12.symm, rfl, absurd (hqb₁.symm.trans hqc₂) h23]
        have hc_eq : c₁ = c₂ := by
          have hm : c₁ ∈ ({a₂, b₂, c₂} : Finset V) := hEq ▸ by simp
          simp only [mem_insert, mem_singleton] at hm
          rcases hm with rfl | rfl | rfl
          exacts [absurd (hqc₁.symm.trans hqa₂) h13.symm,
            absurd (hqc₁.symm.trans hqb₂) h23.symm, rfl]
        exact Prod.ext (Prod.ext ha_eq hb_eq) hc_eq
      · intro e he
        rcases mem_filter.mp he with ⟨he3, himg⟩
        have he_card : #e = 3 := (mem_powersetCard.mp he3).2
        obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp he_card
        have hpick : ∀ q ∈ ({q₁, q₂, q₃} : Finset Q),
            ∃ v ∈ ({x, y, z} : Finset V), Quotient.mk s v = q := fun q hq ↦ by
          have hq' : q ∈ ({x, y, z} : Finset V).image (Quotient.mk s) := himg ▸ hq
          rcases mem_image.mp hq' with ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
        obtain ⟨a, ha, hqa⟩ := hpick q₁ (by simp)
        obtain ⟨b, hb, hqb⟩ := hpick q₂ (by simp)
        obtain ⟨c, hc, hqc⟩ := hpick q₃ (by simp)
        have hab : a ≠ b := fun h ↦ h12 (hqa.symm.trans (h ▸ hqb))
        have hac : a ≠ c := fun h ↦ h13 (hqa.symm.trans (h ▸ hqc))
        have hbc : b ≠ c := fun h ↦ h23 (hqb.symm.trans (h ▸ hqc))
        have he_eq : ({a, b, c} : Finset V) = {x, y, z} :=
          eq_of_subset_of_card_le (fun v hv ↦ by
            simp only [mem_insert, mem_singleton] at hv;
              rcases hv with rfl | rfl | rfl <;> assumption)
            (by rw [he_card, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc])
        refine ⟨((a, b), c), mem_product.mpr ⟨mem_product.mpr
          ⟨mem_filter.mpr ⟨mem_univ _, hqa⟩, mem_filter.mpr ⟨mem_univ _, hqb⟩⟩,
          mem_filter.mpr ⟨mem_univ _, hqc⟩⟩, he_eq⟩
    rw [hbij, card_biUnion hdisj_E]
    exact sum_congr rfl hfib_card
  -- Weight-shifting + Lagrangian bound on `val u = ∑ E ∈ R.edges, ∏ q ∈ E, u q`
  let val (u : Q → ℕ) : ℕ := ∑ E ∈ R.edges, ∏ q ∈ E, u q
  let supp (u : Q → ℕ) : Finset Q := univ.filter fun q ↦ 0 < u q
  have hval_bound : ∀ k : ℕ, ∀ u : Q → ℕ, #(supp u) = k →
      (∑ q : Q, u q = Fintype.card V) →
      val u ≤ balancedTripartiteCount (Fintype.card V) ∧
        ((∀ q : Q, 1 ≤ u q) → val u = balancedTripartiteCount (Fintype.card V) →
          Fintype.card V < 3 ∨
            ∃ q₁ q₂ q₃ : Q, q₁ ≠ q₂ ∧ q₁ ≠ q₃ ∧ q₂ ≠ q₃ ∧
              R.edges = {({q₁, q₂, q₃} : Finset Q)}) := by
    intro k; induction k using Nat.strong_induction_on with | _ k ih => ?_
    intro u hk hsum
    by_cases hshift : ∃ q₁ ∈ supp u, ∃ q₂ ∈ supp u, q₁ ≠ q₂ ∧
        ∃ q₃ : Q, ({q₁, q₂, q₃} : Finset Q) ∈ R.edges ∧ u q₃ = 0
    · obtain ⟨q₁, hq₁, q₂, hq₂, h12, q₃, he123, hu3⟩ := hshift
      refine ⟨?_, fun hall _ ↦ absurd (hall q₃) (by omega)⟩
      -- Decompose `val u` as `A * u q₁ + B * u q₂ + C`
      have hterm : ∀ E ∈ R.edges, ∏ q ∈ E, u q =
          (if q₁ ∈ E ∧ q₂ ∉ E then u q₁ * ∏ q ∈ E.erase q₁, u q else 0) +
          (if q₂ ∈ E ∧ q₁ ∉ E then u q₂ * ∏ q ∈ E.erase q₂, u q else 0) +
          (if q₁ ∉ E ∧ q₂ ∉ E then ∏ q ∈ E, u q else 0) := by
        intro E hE
        by_cases h1 : q₁ ∈ E <;> by_cases h2 : q₂ ∈ E
        · -- `q₁ ∈ E` and `q₂ ∈ E` implies `q₃ ∈ E`, so product is `0`
          obtain ⟨z, hz_eq⟩ := card_eq_one.mp
            (by rw [card_sdiff_of_subset (fun x hx ↦ by
                  simp only [mem_insert, mem_singleton] at hx;
                    rcases hx with rfl | rfl <;> assumption),
                R.edge_card E hE, card_pair h12] : #(E \ {q₁, q₂}) = 1)
          rcases mem_sdiff.mp (hz_eq.symm ▸ mem_singleton_self z) with ⟨hzE, hz_not⟩
          have h1z : q₁ ≠ z := fun h ↦ hz_not (by simp [h])
          have h2z : q₂ ≠ z := fun h ↦ hz_not (by simp [h])
          have hE_eq : ({q₁, q₂, z} : Finset Q) = E :=
            eq_of_subset_of_card_le (fun x hx ↦ by
              simp only [mem_insert, mem_singleton] at hx
              rcases hx with rfl | rfl | rfl <;> assumption)
              (by rw [R.edge_card E hE, card_insert_of_notMem (by simp [h12, h1z]), card_pair h2z])
          have hz_eq3 : z = q₃ := hR_uniq h12 (hE_eq.symm ▸ hE) he123
          have hq₃E : q₃ ∈ E := hz_eq3 ▸ hzE
          rw [← mul_prod_erase E u hq₃E, hu3, zero_mul]
          simp [h1, h2]
        · simp [h1, h2, mul_prod_erase E u h1]
        · simp [h1, h2, mul_prod_erase E u h2]
        · simp [h1, h2]
      let A := ∑ E ∈ R.edges, if q₁ ∈ E ∧ q₂ ∉ E then ∏ q ∈ E.erase q₁, u q else 0
      let B := ∑ E ∈ R.edges, if q₂ ∈ E ∧ q₁ ∉ E then ∏ q ∈ E.erase q₂, u q else 0
      let C := ∑ E ∈ R.edges, if q₁ ∉ E ∧ q₂ ∉ E then ∏ q ∈ E, u q else 0
      have hval_lin : val u = A * u q₁ + B * u q₂ + C := by
        dsimp [val, A, B, C]
        rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib]
        congr 2
        · rw [sum_mul]; refine sum_congr rfl fun E _ ↦ ?_; split_ifs <;> ring
        · rw [sum_mul]; refine sum_congr rfl fun E _ ↦ ?_; split_ifs <;> ring
      by_cases hBA : B ≤ A
      · let u' : Q → ℕ := Function.update (Function.update u q₁ (u q₁ + u q₂)) q₂ 0
        have hval_u' : val u' = A * (u q₁ + u q₂) + C := by
          dsimp [val, A, C]
          have ht : ∀ E ∈ R.edges, ∏ q ∈ E, u' q =
              (if q₁ ∈ E ∧ q₂ ∉ E then (∏ q ∈ E.erase q₁, u q) * (u q₁ + u q₂) else 0) +
              (if q₁ ∉ E ∧ q₂ ∉ E then ∏ q ∈ E, u q else 0) := by
            intro E _
            by_cases h1 : q₁ ∈ E <;> by_cases h2 : q₂ ∈ E
            · simp only [h1, h2, not_true_eq_false, and_false, ↓reduceIte, add_zero]
              rw [← mul_prod_erase E u' h1]
              have hu1' : u' q₁ = u q₁ + u q₂ := by simp [u', h12]
              have her0 : ∏ q ∈ E.erase q₁, u' q = 0 := by
                have hq₂_er : q₂ ∈ E.erase q₁ := mem_erase.mpr ⟨h12.symm, h2⟩
                rw [← mul_prod_erase (E.erase q₁) u' hq₂_er]
                have hu2' : u' q₂ = 0 := by simp [u']
                rw [hu2', zero_mul]
              rw [hu1', her0, mul_zero]
            · simp only [h1, h2, not_true_eq_false, not_false_eq_true, and_self, ↓reduceIte,
                false_and, add_zero]
              rw [← mul_prod_erase E u' h1]
              have hu1' : u' q₁ = u q₁ + u q₂ := by simp [u', h12]
              have her' : ∏ q ∈ E.erase q₁, u' q = ∏ q ∈ E.erase q₁, u q :=
                prod_congr rfl fun q hq ↦ by
                  have hq1 : q ≠ q₁ := (mem_erase.mp hq).1
                  have hq2 : q ≠ q₂ := fun h ↦ h2 (h ▸ mem_of_mem_erase hq)
                  simp [u', hq1, hq2]
              rw [hu1', her', mul_comm]
            · simp only [h1, h2, not_false_eq_true, not_true_eq_false, and_false, ↓reduceIte,
              add_zero]
              rw [← mul_prod_erase E u' h2]
              have hu2' : u' q₂ = 0 := by simp [u']
              rw [hu2', zero_mul]
            · simp only [h1, h2, not_false_eq_true, and_self, false_and, ↓reduceIte, zero_add]
              exact prod_congr rfl fun q hq ↦ by
                have hq1 : q ≠ q₁ := fun h ↦ h1 (h ▸ hq)
                have hq2 : q ≠ q₂ := fun h ↦ h2 (h ▸ hq)
                simp [u', hq1, hq2]
          rw [sum_congr rfl ht, sum_add_distrib, sum_mul]
          congr 1; refine sum_congr rfl fun E _ ↦ ?_; split_ifs <;> ring
        have hu'_sum : ∑ q : Q, u' q = Fintype.card V := by
          rw [← add_sum_erase univ u' (mem_univ q₂),
            ← add_sum_erase ((univ : Finset Q).erase q₂) u' (mem_erase.mpr ⟨h12, mem_univ q₁⟩)]
          have hu2' : u' q₂ = 0 := by simp [u']
          have hu1' : u' q₁ = u q₁ + u q₂ := by simp [u', h12]
          have hrest : ∑ q ∈ ((univ : Finset Q).erase q₂).erase q₁, u' q =
              ∑ q ∈ ((univ : Finset Q).erase q₂).erase q₁, u q :=
            sum_congr rfl fun q hq ↦ by
              have hq1 : q ≠ q₁ := (mem_erase.mp hq).1
              have hq2 : q ≠ q₂ := (mem_erase.mp (mem_erase.mp hq).2).1
              simp [u', hq1, hq2]
          rw [hu2', hu1', hrest]
          have hsum_orig : u q₂ + (u q₁ + ∑ q ∈ ((univ : Finset Q).erase q₂).erase q₁, u q) =
              ∑ q : Q, u q := by
            rw [add_sum_erase ((univ : Finset Q).erase q₂) u (mem_erase.mpr ⟨h12, mem_univ q₁⟩),
              add_sum_erase univ u (mem_univ q₂)]
          linarith
        have hk' : #(supp u') < k := by
          rw [← hk]
          have hsupp' : supp u' = (supp u).erase q₂ := by
            ext q; simp only [supp, u', mem_filter, mem_univ, true_and, mem_erase,
              Function.update_apply]
            by_cases hq2 : q = q₂
            · subst hq2; simp
            · by_cases hq1 : q = q₁
              · subst hq1; have := (mem_filter.mp hq₁).2; simp [hq2, this]
              · simp [hq2, hq1]
          rw [hsupp']; exact card_erase_lt_of_mem hq₂
        have hval_le : val u ≤ val u' := by
          rw [hval_lin, hval_u', mul_add]
          have hmul := Nat.mul_le_mul_right (u q₂) hBA
          omega
        exact hval_le.trans (ih #(supp u') hk' u' rfl hu'_sum).1
      · push Not at hBA
        let u' : Q → ℕ := Function.update (Function.update u q₂ (u q₁ + u q₂)) q₁ 0
        have hval_u' : val u' = B * (u q₁ + u q₂) + C := by
          dsimp [val, B, C]
          have ht : ∀ E ∈ R.edges, ∏ q ∈ E, u' q =
              (if q₂ ∈ E ∧ q₁ ∉ E then (∏ q ∈ E.erase q₂, u q) * (u q₁ + u q₂) else 0) +
              (if q₁ ∉ E ∧ q₂ ∉ E then ∏ q ∈ E, u q else 0) := by
            intro E hE
            by_cases h1 : q₁ ∈ E <;> by_cases h2 : q₂ ∈ E
            · simp only [h1, h2, not_true_eq_false, and_false, ↓reduceIte, add_zero]
              rw [← mul_prod_erase E u' h1]
              have hu1' : u' q₁ = 0 := by simp [u']
              rw [hu1', zero_mul]
            · simp only [h1, h2, not_true_eq_false, and_false, false_and, ↓reduceIte, add_zero]
              rw [← mul_prod_erase E u' h1]
              have hu1' : u' q₁ = 0 := by simp [u']
              rw [hu1', zero_mul]
            · simp only [h1, h2, not_true_eq_false, not_false_eq_true, and_self, and_false,
                ↓reduceIte, add_zero]
              rw [← mul_prod_erase E u' h2]
              have hu2' : u' q₂ = u q₁ + u q₂ := by simp [u', h12.symm]
              have her' : ∏ q ∈ E.erase q₂, u' q = ∏ q ∈ E.erase q₂, u q :=
                prod_congr rfl fun q hq ↦ by
                  have hq2 : q ≠ q₂ := (mem_erase.mp hq).1
                  have hq1 : q ≠ q₁ := fun h ↦ h1 (h ▸ mem_of_mem_erase hq)
                  simp [u', hq1, hq2]
              rw [hu2', her', mul_comm]
            · simp only [h1, h2, not_false_eq_true, and_self, false_and, ↓reduceIte, zero_add]
              exact prod_congr rfl fun q hq ↦ by
                have hq1 : q ≠ q₁ := fun h ↦ h1 (h ▸ hq)
                have hq2 : q ≠ q₂ := fun h ↦ h2 (h ▸ hq)
                simp [u', hq1, hq2]
          rw [sum_congr rfl ht, sum_add_distrib, sum_mul]
          congr 1; refine sum_congr rfl fun E _ ↦ ?_; split_ifs <;> ring
        have hu'_sum : ∑ q : Q, u' q = Fintype.card V := by
          rw [← add_sum_erase univ u' (mem_univ q₁),
            ← add_sum_erase ((univ : Finset Q).erase q₁) u' (mem_erase.mpr ⟨h12.symm, mem_univ q₂⟩)]
          have hu1' : u' q₁ = 0 := by simp [u']
          have hu2' : u' q₂ = u q₁ + u q₂ := by simp [u', h12.symm]
          have hrest : ∑ q ∈ ((univ : Finset Q).erase q₁).erase q₂, u' q =
              ∑ q ∈ ((univ : Finset Q).erase q₁).erase q₂, u q :=
            sum_congr rfl fun q hq ↦ by
              have hq2 : q ≠ q₂ := (mem_erase.mp hq).1
              have hq1 : q ≠ q₁ := (mem_erase.mp (mem_erase.mp hq).2).1
              simp [u', hq1, hq2]
          rw [hu1', hu2', hrest]
          have hsum_orig : u q₁ + (u q₂ + ∑ q ∈ ((univ : Finset Q).erase q₁).erase q₂, u q) =
              ∑ q : Q, u q := by
            rw [add_sum_erase ((univ : Finset Q).erase q₁) u (mem_erase.mpr ⟨h12.symm,
              mem_univ q₂⟩),
              add_sum_erase univ u (mem_univ q₁)]
          linarith
        have hk' : #(supp u') < k := by
          rw [← hk]
          have hsupp' : supp u' = (supp u).erase q₁ := by
            ext q; simp only [supp, u', mem_filter, mem_univ, true_and, mem_erase,
              Function.update_apply]
            by_cases hq1 : q = q₁
            · subst hq1; simp
            · by_cases hq2 : q = q₂
              · subst hq2; have := (mem_filter.mp hq₂).2; simp [hq1, this]
              · simp [hq1, hq2]
          rw [hsupp']; exact card_erase_lt_of_mem hq₁
        have hval_le : val u ≤ val u' := by
          rw [hval_lin, hval_u', mul_add]
          have hmul := Nat.mul_le_mul_right (u q₁) hBA.le
          omega
        exact hval_le.trans (ih #(supp u') hk' u' rfl hu'_sum).1
    · -- No shift possible: `S = supp u` is closed under third vertices of `R`
      push Not at hshift
      let S := supp u
      have hS_closed : ∀ q₁ ∈ S, ∀ q₂ ∈ S, q₁ ≠ q₂ →
          ∃ q₃ ∈ S, ({q₁, q₂, q₃} : Finset Q) ∈ R.edges := by
        intro q₁ hq₁ q₂ hq₂ h12
        obtain ⟨q₃, he123⟩ := hR_pair q₁ q₂ h12
        have hu3 : 0 < u q₃ := Nat.pos_of_ne_zero (hshift q₁ hq₁ q₂ hq₂ h12 q₃ he123)
        exact ⟨q₃, mem_filter.mpr ⟨mem_univ _, hu3⟩, he123⟩
      have hval_S : val u = ∑ E ∈ R.edges.filter (· ⊆ S), ∏ q ∈ E, u q := by
        dsimp [val]
        rw [← sum_filter_add_sum_filter_not R.edges (· ⊆ S)]
        have hzero : ∑ E ∈ R.edges.filter (fun E ↦ ¬ E ⊆ S), ∏ q ∈ E, u q = 0 :=
          sum_eq_zero fun E hE ↦ by
            have hnot : ¬ E ⊆ S := (mem_filter.mp hE).2
            rw [Finset.not_subset] at hnot
            obtain ⟨q₀, hq₀E, hq₀S⟩ := hnot
            have hu0 : u q₀ = 0 := by
              simp only [S, supp, mem_filter, mem_univ, true_and, not_lt,
                nonpos_iff_eq_zero] at hq₀S
              exact hq₀S
            rw [← mul_prod_erase E u hq₀E, hu0, zero_mul]
        omega
      by_cases hk3 : k < 3
      · have hemp : R.edges.filter (· ⊆ S) = ∅ := by
          ext E; simp only [mem_filter, notMem_empty, iff_false, not_and]
          intro hE hsub
          have := (card_le_card hsub).trans_eq hk
          have := R.edge_card E hE; omega
        have hval0 : val u = 0 := by rw [hval_S, hemp, sum_empty]
        refine ⟨by omega, fun _ heq ↦ Or.inl ?_⟩
        by_contra hn3
        push Not at hn3
        have h1 : 1 ≤ Fintype.card V / 3 := Nat.div_pos hn3 (by decide)
        have h2 : 1 ≤ (Fintype.card V + 1) / 3 := Nat.div_pos (by omega) (by decide)
        have h3 : 1 ≤ (Fintype.card V + 2) / 3 := Nat.div_pos (by omega) (by decide)
        have ht_pos : 1 ≤ balancedTripartiteCount (Fintype.card V) := by
          rw [balancedTripartiteCount_def]; exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
        omega
      · push Not at hk3
        rcases eq_or_lt_of_le hk3 with rfl | hk_gt3
        · -- `k = 3`: `S = {q₁, q₂, q₃}` is a single triple of `R`
          have hkS : #S = 3 := hk
          obtain ⟨q₁, q₂, q₃, h12, h13, h23, hS_eq⟩ := card_eq_three.mp hkS
          obtain ⟨q₃', hq₃'S, he123'⟩ := hS_closed q₁ (hS_eq ▸ by simp) q₂ (hS_eq ▸ by simp) h12
          have hq₃'_eq : q₃' = q₃ := by
            rw [hS_eq] at hq₃'S; simp only [mem_insert, mem_singleton] at hq₃'S
            rcases hq₃'S with hEq | hEq | hEq
            · rw [hEq] at he123'
              have : #({q₁, q₂, q₁} : Finset Q) ≤ 2 := by
                have : ({q₁, q₂, q₁} : Finset Q) = {q₁, q₂} := by ext x; simp; tauto
                rw [this]; exact (card_pair h12).le
              have := R.edge_card _ he123'; omega
            · rw [hEq] at he123'
              have : #({q₁, q₂, q₂} : Finset Q) ≤ 2 := by
                have : ({q₁, q₂, q₂} : Finset Q) = {q₁, q₂} := by ext x; simp
                rw [this]; exact (card_pair h12).le
              have := R.edge_card _ he123'; omega
            · exact hEq
          rw [hq₃'_eq] at he123'
          have hfilt_eq : R.edges.filter (· ⊆ S) = ({{q₁, q₂, q₃}} : Finset (Finset Q)) := by
            ext E; simp only [mem_filter, mem_singleton]
            refine ⟨fun ⟨hE, hsub⟩ ↦ ?_, fun hEq ↦ hEq ▸ ⟨he123', hS_eq ▸ Subset.rfl⟩⟩
            exact (eq_of_subset_of_card_le hsub (by rw [hkS, R.edge_card E hE])).trans hS_eq
          have hsum_3 : u q₁ + u q₂ + u q₃ = Fintype.card V := by
            have hzero_out : ∑ q ∈ univ \ S, u q = 0 := sum_eq_zero fun q hq ↦ by
              have hqS := (mem_sdiff.mp hq).2
              simp only [S, supp, mem_filter, mem_univ, true_and, not_lt, nonpos_iff_eq_zero] at hqS
              exact hqS
            have htot : ∑ q ∈ univ \ S, u q + ∑ q ∈ S, u q = ∑ q : Q, u q :=
              sum_sdiff (subset_univ S)
            rw [hzero_out, zero_add, hS_eq, sum_insert (by simp [h12, h13]), sum_pair h23,
              ← add_assoc] at htot
            exact htot.trans hsum
          have hval_prod : val u = u q₁ * u q₂ * u q₃ := by
            rw [hval_S, hfilt_eq, sum_singleton, prod_insert (by simp [h12, h13]), prod_pair h23,
              mul_assoc]
          refine ⟨?_, fun hall _ ↦ Or.inr ⟨q₁, q₂, q₃, h12, h13, h23, ?_⟩⟩
          · rw [hval_prod]
            exact mul_mul_le_balancedTripartiteCount hsum_3
          · have hS_univ : S = univ := by
              ext q; simp only [S, supp, mem_filter, mem_univ, true_and, iff_true]; exact hall q
            have huniv_eq : (univ : Finset Q) = {q₁, q₂, q₃} := hS_univ.symm.trans hS_eq
            ext E; simp only [mem_singleton]
            refine ⟨fun hE ↦ ?_, fun hEq ↦ hEq ▸ he123'⟩
            exact (eq_of_subset_of_card_le (fun x _ ↦ huniv_eq ▸ mem_univ x)
              (by rw [huniv_eq, card_insert_of_notMem (by simp [h12, h13]), card_pair h23,
                R.edge_card E hE])).trans huniv_eq
        · -- `k > 3`: `R[S]` is a Steiner triple system on `k ≥ 7` vertices, so `val u < t₃(|V|)`
          let R' : UniformHypergraph 3 S :=
            { edges := (univ.powersetCard 3).filter fun e : Finset S ↦
                e.map (Function.Embedding.subtype _) ∈ R.edges
              edge_card := fun e he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2 }
          have hmem_R' : ∀ {e : Finset S},
              e ∈ R'.edges ↔ e.map (Function.Embedding.subtype _) ∈ R.edges := by
            intro e
            simp only [R', mem_filter, mem_powersetCard, subset_univ, true_and]
            exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by simpa using R.edge_card _ h, h⟩⟩
          have hR'_pair : ∀ a b : S, a ≠ b → ∃! c : S, ({a, b, c} : Finset S) ∈ R'.edges := by
            intro a b hab
            have hab' : a.val ≠ b.val := Subtype.coe_ne_coe.mpr hab
            obtain ⟨c₀, hc₀S, he_abc⟩ := hS_closed a.val a.property b.val b.property hab'
            let c : S := ⟨c₀, hc₀S⟩
            have hac : a ≠ c := fun h ↦ by
              have : #({a.val, b.val, c₀} : Finset Q) ≤ 2 := by
                have : a.val = c₀ := congrArg Subtype.val h
                subst this
                have : ({a.val, b.val, a.val} : Finset Q) = {a.val, b.val} := by
                  ext x; simp; tauto
                rw [this]; exact (card_pair hab').le
              have := R.edge_card _ he_abc; omega
            have hbc : b ≠ c := fun h ↦ by
              have : #({a.val, b.val, c₀} : Finset Q) ≤ 2 := by
                have : b.val = c₀ := congrArg Subtype.val h
                subst this
                have : ({a.val, b.val, b.val} : Finset Q) = {a.val, b.val} := by ext x; simp
                rw [this]; exact (card_pair hab').le
              have := R.edge_card _ he_abc; omega
            refine ⟨c, ?_, fun c' hc' ↦ ?_⟩
            · dsimp only
              rw [hmem_R', map_insert, map_insert, map_singleton]
              exact he_abc
            · dsimp only at hc'
              rw [hmem_R', map_insert, map_insert, map_singleton] at hc'
              exact Subtype.ext (hR_uniq hab' hc' he_abc)
          have hu'_sum : ∑ a : S, u a.val = Fintype.card V := by
            have hsum_S : ∑ a : S, u a.val = ∑ q ∈ S, u q := sum_coe_sort S u
            have hsum_out : ∑ q ∈ univ \ S, u q = 0 := sum_eq_zero fun q hq ↦ by
              have hnot : q ∉ S := (mem_sdiff.mp hq).2
              simp only [S, supp, mem_filter, mem_univ, true_and, not_lt] at hnot
              omega
            have huniv_split : ∑ q ∈ univ \ S, u q + ∑ q ∈ S, u q = ∑ q : Q, u q :=
              sum_sdiff (subset_univ S)
            omega
          have hval_R' : val u = ∑ e ∈ R'.edges, ∏ a ∈ e, u a.val := by
            rw [hval_S]
            refine sum_bij
              (fun E hE ↦ E.attach.image fun q ↦ ⟨q.val, (mem_filter.mp hE).2 q.property⟩)
              ?_ ?_ ?_ ?_
            · intro E hE
              rw [hmem_R']
              have hmap :
                  (E.attach.image fun q ↦ (⟨q.val, (mem_filter.mp hE).2 q.property⟩ : S)).map
                    (Function.Embedding.subtype _) = E := by
                ext q; simp only [mem_map, mem_image, mem_attach, true_and, Subtype.exists,
                  Function.Embedding.coe_subtype]
                refine ⟨?_, fun hq ↦ ⟨q, (mem_filter.mp hE).2 hq, ⟨q, hq, rfl⟩, rfl⟩⟩
                rintro ⟨x, _, ⟨y, hy, hEq⟩, rfl⟩; exact (Subtype.mk.inj hEq) ▸ hy
              rw [hmap]; exact (mem_filter.mp hE).1
            · intro E₁ hE₁ E₂ hE₂ hEq
              have h1 :
                  (E₁.attach.image fun q ↦ (⟨q.val, (mem_filter.mp hE₁).2 q.property⟩ : S)).map
                    (Function.Embedding.subtype _) = E₁ := by
                ext q; simp only [mem_map, mem_image, mem_attach, true_and, Subtype.exists,
                  Function.Embedding.coe_subtype]
                refine ⟨?_, fun hq ↦ ⟨q, (mem_filter.mp hE₁).2 hq, ⟨q, hq, rfl⟩, rfl⟩⟩
                rintro ⟨x, _, ⟨y, hy, hEq'⟩, rfl⟩; exact (Subtype.mk.inj hEq') ▸ hy
              have h2 :
                  (E₂.attach.image fun q ↦ (⟨q.val, (mem_filter.mp hE₂).2 q.property⟩ : S)).map
                    (Function.Embedding.subtype _) = E₂ := by
                ext q; simp only [mem_map, mem_image, mem_attach, true_and, Subtype.exists,
                  Function.Embedding.coe_subtype]
                refine ⟨?_, fun hq ↦ ⟨q, (mem_filter.mp hE₂).2 hq, ⟨q, hq, rfl⟩, rfl⟩⟩
                rintro ⟨x, _, ⟨y, hy, hEq'⟩, rfl⟩; exact (Subtype.mk.inj hEq') ▸ hy
              rw [← h1, ← h2, hEq]
            · intro e he
              rw [hmem_R'] at he
              refine ⟨e.map (Function.Embedding.subtype _),
                mem_filter.mpr ⟨he, fun q hq ↦ by
                  rcases mem_map.mp hq with ⟨a, _, rfl⟩; exact a.property⟩, ?_⟩
              ext a
              simp only [mem_image, mem_attach, true_and]
              refine ⟨fun ⟨q, hEq⟩ ↦ ?_,
                fun ha ↦ ⟨⟨a.val, mem_map.mpr ⟨a, ha, rfl⟩⟩, Subtype.ext rfl⟩⟩
              rcases mem_map.mp q.property with ⟨b, hb, hb_eq⟩
              have hab_eq : b = a := Subtype.ext (hb_eq.trans (congrArg Subtype.val hEq))
              exact hab_eq ▸ hb
            · intro E hE
              have hinj : Set.InjOn
                  (fun q : {x // x ∈ E} ↦ (⟨q.val, (mem_filter.mp hE).2 q.property⟩ : S))
                  (E.attach : Finset {x // x ∈ E}) := fun _ _ _ _ h ↦
                Subtype.ext (Subtype.mk.inj h)
              rw [prod_image hinj]
              exact (prod_attach E u).symm
          have hlt_nat : val u < balancedTripartiteCount (Fintype.card V) := by
            rw [hval_R']
            exact steiner_weighted_lt_balancedTripartiteCount
              (by rw [Fintype.card_coe]; exact hk ▸ hk_gt3) hR'_pair
              (fun a ↦ (mem_filter.mp a.property).2) hu'_sum
          exact ⟨hlt_nat.le, fun _ hEq ↦ absurd hEq hlt_nat.ne⟩
  have hsupp_w : #(supp w) = Fintype.card Q := by
    have hw_univ : supp w = univ := by
      ext q; simp only [supp, mem_filter, mem_univ, true_and, iff_true]; exact hw_pos q
    rw [hw_univ, card_univ]
  obtain ⟨hle, hmax⟩ := hval_bound (Fintype.card Q) w hsupp_w hw_sum
  rw [hH_edges_eq]
  refine ⟨hle, fun hEq ↦ ?_⟩
  rcases hmax hw_pos hEq with hn3 | ⟨q₁, q₂, q₃, h12, h13, h23, hR_eq⟩
  · refine isCompleteTripartite3_iff.mpr ⟨univ, ∅, ∅,
      isTripartition_iff.mpr ⟨disjoint_bot_right, disjoint_bot_right, disjoint_bot_left, by simp⟩,
      Finset.ext fun e ↦ ?_⟩
    have hemp : H.edges = ∅ := eq_empty_of_forall_notMem fun f hf ↦ by
      have := (card_le_card (subset_univ f)).trans_eq (card_univ)
      rw [H.edge_card f hf] at this; omega
    simp [hemp, isCrossTriple_iff]
  · have hpart_F : IsTripartition (F q₁) (F q₂) (F q₃) := by
      refine isTripartition_iff.mpr ⟨?_, ?_, ?_, ?_⟩
      · exact Finset.disjoint_left.mpr fun v h1 h2 ↦
          h12 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
      · exact Finset.disjoint_left.mpr fun v h1 h3 ↦
          h13 ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h3).2)
      · exact Finset.disjoint_left.mpr fun v h2 h3 ↦
          h23 ((mem_filter.mp h2).2.symm.trans (mem_filter.mp h3).2)
      · ext v; simp only [F, mem_union, mem_filter, mem_univ, true_and, iff_true]
        let q := Quotient.mk s v
        by_cases hq1 : q = q₁; · exact Or.inl (Or.inl hq1)
        by_cases hq2 : q = q₂; · exact Or.inl (Or.inr hq2)
        by_cases hq3 : q = q₃; · exact Or.inr hq3
        obtain ⟨r, hr⟩ := hR_pair q q₁ hq1
        rw [hR_eq, mem_singleton] at hr
        have hq_in : q ∈ ({q₁, q₂, q₃} : Finset Q) := hr ▸ by simp
        simp only [mem_insert, mem_singleton] at hq_in
        rcases hq_in with h | h | h
        exacts [absurd h hq1, absurd h hq2, absurd h hq3]
    refine isCompleteTripartite3_iff.mpr ⟨F q₁, F q₂, F q₃, hpart_F, Finset.ext fun e ↦ ?_⟩
    have hcross_iff : e ∈ (univ.powersetCard 3).filter (IsCrossTriple (F q₁) (F q₂) (F q₃)) ↔
        e ∈ (univ.powersetCard 3).filter fun f ↦ f.image (Quotient.mk s) = {q₁, q₂, q₃} := by
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and,
        isCrossTriple_iff_exists_mem hpart_F]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, a, ha, b, hb, c, hc, rfl⟩
        have hqa := (mem_filter.mp ha).2; have hqb := (mem_filter.mp hb).2
        have hqc := (mem_filter.mp hc).2
        have hab : a ≠ b := fun h ↦ h12 (hqa.symm.trans (h ▸ hqb))
        have hac : a ≠ c := fun h ↦ h13 (hqa.symm.trans (h ▸ hqc))
        have hbc : b ≠ c := fun h ↦ h23 (hqb.symm.trans (h ▸ hqc))
        refine ⟨?_, ?_⟩
        · rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc]
        · rw [image_insert, image_insert, image_singleton, hqa, hqb, hqc]
      · rintro ⟨he3, himg⟩
        obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp he3
        have hpick : ∀ q ∈ ({q₁, q₂, q₃} : Finset Q),
            ∃ v ∈ ({x, y, z} : Finset V), Quotient.mk s v = q := fun q hq ↦ by
          have hq' : q ∈ ({x, y, z} : Finset V).image (Quotient.mk s) := himg ▸ hq
          rcases mem_image.mp hq' with ⟨v, hv, rfl⟩; exact ⟨v, hv, rfl⟩
        obtain ⟨a, ha, hqa⟩ := hpick q₁ (by simp)
        obtain ⟨b, hb, hqb⟩ := hpick q₂ (by simp)
        obtain ⟨c, hc, hqc⟩ := hpick q₃ (by simp)
        have hab : a ≠ b := fun h ↦ h12 (hqa.symm.trans (h ▸ hqb))
        have hac : a ≠ c := fun h ↦ h13 (hqa.symm.trans (h ▸ hqc))
        have hbc : b ≠ c := fun h ↦ h23 (hqb.symm.trans (h ▸ hqc))
        refine ⟨he3, a, mem_filter.mpr ⟨mem_univ _, hqa⟩, b, mem_filter.mpr ⟨mem_univ _, hqb⟩,
          c, mem_filter.mpr ⟨mem_univ _, hqc⟩, ?_⟩
        exact (eq_of_subset_of_card_le (fun v hv ↦ by
          simp only [mem_insert, mem_singleton] at hv
          rcases hv with rfl | rfl | rfl <;> assumption)
          (by rw [he3, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc])).symm
    rw [hcross_iff]
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
    have hout_eq : ∀ x : V, H.linkGraph (Quotient.mk s x).out = H.linkGraph x :=
      fun x ↦ Quotient.exact (Quotient.out_eq (Quotient.mk s x))
    refine ⟨fun heH ↦ ⟨H.edge_card e heH, ?_⟩, fun ⟨he3, himg⟩ ↦ ?_⟩
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp (H.edge_card e heH)
      have hqab : Quotient.mk s a ≠ Quotient.mk s b := fun h ↦
        hclass_indep a b (Quotient.exact h) ⟨hab, _, heH, fun z hz ↦ by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp⟩
      have hqac : Quotient.mk s a ≠ Quotient.mk s c := fun h ↦
        hclass_indep a c (Quotient.exact h) ⟨hac, _, heH, fun z hz ↦ by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp⟩
      have hqbc : Quotient.mk s b ≠ Quotient.mk s c := fun h ↦
        hclass_indep b c (Quotient.exact h) ⟨hbc, _, heH, fun z hz ↦ by
          simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> simp⟩
      have hmem_R : ({a, b, c} : Finset V).image (Quotient.mk s) ∈ R.edges := by
        rw [image_insert, image_insert, image_singleton, hR_mem_triple hqab hqac hqbc]
        exact (hedge_congr (hout_eq a) (hout_eq b) (hout_eq c)).mpr heH
      rwa [hR_eq, mem_singleton] at hmem_R
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp he3
      rw [image_insert, image_insert, image_singleton] at himg
      have hmem_R : ({Quotient.mk s a, Quotient.mk s b,
        Quotient.mk s c} : Finset Q) ∈ R.edges := by
        rw [hR_eq, mem_singleton]; exact himg
      have hmem_H : ({Quotient.mk s a, Quotient.mk s b,
          Quotient.mk s c} : Finset Q).image Quotient.out ∈ H.edges := (mem_filter.mp hmem_R).2
      rw [image_insert, image_insert, image_singleton] at hmem_H
      exact (hedge_congr (hout_eq a) (hout_eq b) (hout_eq c)).mp hmem_H

/-- **Bollobás's Extremal Theorem (1974)**: every cancellative $3$-uniform hypergraph $H$ on a
finite vertex set $V$ satisfies
$|E(H)| \le t_3(|V|) =$
$\lfloor |V|/3 \rfloor \lfloor (|V|+1)/3 \rfloor \lfloor (|V|+2)/3 \rfloor$. -/
theorem IsCancellative.card_edges_le_balancedTripartiteCount
    {H : UniformHypergraph 3 V} (hcan : H.IsCancellative) :
    #H.edges ≤ balancedTripartiteCount (Fintype.card V) := by
  obtain ⟨H', hcan', hle, hsat, _⟩ := hcan.exists_saturated_isCompleteTripartite3_of_card_edges_eq
  exact hle.trans (sat_cancellative_bound hcan' hsat).1

/-- **Bollobás's Uniqueness Theorem (1974)**: a cancellative $3$-uniform hypergraph $H$ on `Fin n`
attains $|E(H)| = t_3(n)$ if and only if $H$ is isomorphic to the balanced complete tripartite
$3$-graph `balancedTripartite3 n`. -/
theorem IsCancellative.card_edges_eq_balancedTripartiteCount_iff_isIso {n : ℕ}
    {H : UniformHypergraph 3 (Fin n)} (hcan : H.IsCancellative) :
    #H.edges = balancedTripartiteCount n ↔ H.IsIso (balancedTripartite3 n) := by
  refine ⟨fun hEq ↦ ?_, fun hiso ↦ ?_⟩
  · obtain ⟨H', hcan', hle, hsat, hback⟩ :=
      hcan.exists_saturated_isCompleteTripartite3_of_card_edges_eq
    obtain ⟨hbound', hmax'⟩ := sat_cancellative_bound hcan' hsat
    rw [Fintype.card_fin] at hbound' hmax'
    have hEq' : #H'.edges = balancedTripartiteCount n := le_antisymm hbound' (hEq ▸ hle)
    have hcomp : H.IsCompleteTripartite3 :=
      hback (hEq.trans hEq'.symm) (by simpa [Fintype.card_fin] using hEq') (hmax' hEq')
    exact isIso_balancedTripartite3_of_isTripartite3_card_edges_eq hcomp.isTripartite3 hEq
  · rcases isIso_iff.mp hiso with ⟨φ⟩
    rw [φ.card_edges_eq, card_edges_balancedTripartite3]

end BollobasTheorem

end TauCeti.UniformHypergraph
