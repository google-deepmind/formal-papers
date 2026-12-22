/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.GallagerEnsemble

import PaperLib.InformationTheory.Coding.GallagerRank

/-!
# Gallager Ensemble: Unique-Neighbor Expansion and Deterministic Existence

This module establishes unique-neighbor expansion with explicit polynomial failure rate
$O(n^{-((1 - \eta)\ell / 2 - 1)})$ for the $(\ell, r)$-biregular Gallager configuration-model
ensemble whenever $3 \le \ell < r$ and $0 < \eta < 1 - 2 / \ell$, and combines this bound with the
odd-degree rank concentration theorem from `GallagerRank` to prove the deterministic existence of
full-rank, $(r, \ell)$-sparse, $(\delta, \eta \ell)$-code-expanding binary parity-check matrices
for all sufficiently large balanced block lengths. All results are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main results

* `InformationTheory.GallagerEnsemble.exists_delta_prob_uniqueNeighborExpander`: explicit
  polynomial failure probability bound for $(\delta, \eta \ell)$-unique-neighbor expansion in the
  $(\ell, r)$-biregular Gallager ensemble.
* `InformationTheory.GallagerEnsemble.exists_fullRank_sparse_expanding_gallager`: deterministic
  existence of full-rank, $(r, \ell)$-sparse, $(\delta, \eta \ell)$-code-expanding binary
  parity-check matrices for odd $\ell \ge 3$ and all sufficiently large balanced block lengths.

## References

* R. G. Gallager, *Low-density parity-check codes* (1962), IRE Transactions on Information Theory
  8, 21--28, Zbl 0107.11802.
* M. Sipser and D. A. Spielman, *Expander codes* (1996), IEEE Transactions on Information Theory
  42(6), 1710--1722, `doi:10.1109/18.556667`.
* T. Richardson and R. Urbanke, *Modern Coding Theory* (2008), Cambridge University Press,
  Cambridge, Lemma 3.27 and Theorem 8.7, `doi:10.1017/cbo9780511791338`, ISBN 978-0-521-85229-6.
* Benedikt Placke, Grace M. Sommers, Nikolas P. Breuckmann, Tibor Rakovszky, Vedika Khemani,
  *Expansion creates spin-glass order in finite-connectivity models: a rigorous and intuitive
  approach from the theory of LDPC codes*, arXiv:2507.13342 (2025) (source licensed under CC BY
  4.0).

## Tags

Gallager ensemble, LDPC codes, unique-neighbor expander, code expansion, parity-check matrix
-/

public section

open Finset Function
open scoped Matrix Nat

namespace InformationTheory.GallagerEnsemble

/-! ### 1. Unique-Neighbor Expansion Union Bound -/

section ExpansionAndExistence

private lemma floor_mul_le_of_balance {n m ℓ r : ℕ} (h : n * ℓ = m * r) (hr : 0 < r)
    {δ α s : ℝ} (hα : 0 < α) (hδ_le : δ ≤ 1 / (α * (r : ℝ)))
    (hs_nonneg : 0 ≤ s) (hs_le : s ≤ δ * (n : ℝ)) :
    ⌊α * (ℓ : ℝ) * s⌋₊ ≤ m := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hbal : (n : ℝ) * (ℓ : ℝ) = (m : ℝ) * (r : ℝ) := by exact_mod_cast h
  have hαδ : α * (r : ℝ) * δ ≤ 1 := by
    rw [le_div_iff₀ (mul_pos hα hr_pos)] at hδ_le
    linarith
  have hnonneg : 0 ≤ α * (ℓ : ℝ) * s := mul_nonneg (mul_nonneg hα.le (Nat.cast_nonneg ℓ)) hs_nonneg
  have hreal : (⌊α * (ℓ : ℝ) * s⌋₊ : ℝ) ≤ (m : ℝ) := by
    calc (⌊α * (ℓ : ℝ) * s⌋₊ : ℝ) ≤ α * (ℓ : ℝ) * s := Nat.floor_le hnonneg
      _ ≤ α * (ℓ : ℝ) * (δ * (n : ℝ)) := by gcongr
      _ = α * δ * ((n : ℝ) * (ℓ : ℝ)) := by ring
      _ = α * δ * ((m : ℝ) * (r : ℝ)) := by rw [hbal]
      _ = (α * (r : ℝ) * δ) * (m : ℝ) := by ring
      _ ≤ 1 * (m : ℝ) := mul_le_mul_of_nonneg_right hαδ (Nat.cast_nonneg m)
      _ = (m : ℝ) := one_mul _
  exact_mod_cast hreal

private lemma prob_not_uniqueNeighborExpander_le_sum {n m ℓ r : ℕ} (h : n * ℓ = m * r)
    (hℓ : 0 < ℓ) (hr : 0 < r) {δ η α : ℝ} (hδ_pos : 0 < δ) (hα_gt : 1 / 2 < α)
    (h2α : (2 * α - 1) * (ℓ : ℝ) = η * (ℓ : ℝ)) (hδ_le_α : δ ≤ 1 / (α * (r : ℝ))) :
    prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦
        ¬ IsUniqueNeighborExpander h π δ (η * (ℓ : ℝ))) ≤
      ∑ s ∈ Finset.Icc 1 ⌊δ * (n : ℝ)⌋₊,
        (n.choose s : ℝ) * (m.choose ⌊α * (ℓ : ℝ) * (s : ℝ)⌋₊ : ℝ) *
          (((r * ⌊α * (ℓ : ℝ) * (s : ℝ)⌋₊).choose (ℓ * s) : ℝ) /
            ((n * ℓ).choose (ℓ * s) : ℝ)) := by
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr hℓ
  have hα_pos : 0 < α := by linarith
  let ts : ℕ → ℕ := fun s ↦ ⌊α * (ℓ : ℝ) * (s : ℝ)⌋₊
  -- Step 1: Reduce failure of unique-neighbor expansion to neighborhood containment in `T`.
  have hmono : prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦
        ¬ IsUniqueNeighborExpander h π δ (η * (ℓ : ℝ))) ≤
      prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦
        ∃ s ∈ Finset.Icc 1 ⌊δ * (n : ℝ)⌋₊,
          ∃ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ∃ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (ts s),
              rightNeighbors h π S ⊆ T) := by
    refine prob_mono fun π hnot ↦ ?_
    have hnotV : ¬ IsVertexExpander h π δ (α * (ℓ : ℝ)) := fun hve ↦
      hnot (h2α ▸ hve.isUniqueNeighborExpander hℓ hα_gt)
    rw [isVertexExpander_iff] at hnotV
    simp only [hδ_pos, mul_pos hα_pos hℓ_pos, true_and, not_forall, not_le] at hnotV
    obtain ⟨S, hS_le, hN_lt⟩ := hnotV
    have hS_pos : 1 ≤ #S := by
      by_contra h0
      have hS0 : #S = 0 := by omega
      have hlt0 : (#(rightNeighbors h π S) : ℝ) < 0 := by simpa [hS0] using hN_lt
      exact not_lt.mpr (Nat.cast_nonneg _) hlt0
    have hS_fl : #S ≤ ⌊δ * (n : ℝ)⌋₊ := Nat.le_floor hS_le
    have hN_le : #(rightNeighbors h π S) ≤ ts #S := Nat.le_floor hN_lt.le
    have hts_le_m : ts #S ≤ m :=
      floor_mul_le_of_balance h hr hα_pos hδ_le_α (Nat.cast_nonneg #S) hS_le
    obtain ⟨T, hST, hTcard⟩ :=
      Finset.exists_superset_card_eq hN_le (by simpa using hts_le_m)
    exact ⟨#S, Finset.mem_Icc.mpr ⟨hS_pos, hS_fl⟩,
      S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩,
      T, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, hTcard⟩, hST⟩
  -- Step 2: Union bound over subset size `s` and pairs `(S, T)`, using the exact fiber count.
  refine hmono.trans ((prob_exists_le_sum _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_))
  refine (prob_exists_le_sum _ _).trans ?_
  calc ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          prob (fun π ↦ ∃ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (ts s),
            rightNeighbors h π S ⊆ T)
      ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
          ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (ts s),
            prob (fun π ↦ rightNeighbors h π S ⊆ T) :=
        Finset.sum_le_sum fun _ _ ↦ prob_exists_le_sum _ _
    _ = (n.choose s : ℝ) * (m.choose (ts s) : ℝ) *
          (((r * ts s).choose (ℓ * s) : ℝ) / ((n * ℓ).choose (ℓ * s) : ℝ)) := by
        have hinner : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard s,
            ∑ T ∈ (Finset.univ : Finset (Fin m)).powersetCard (ts s),
              prob (fun π ↦ rightNeighbors h π S ⊆ T) =
            (m.choose (ts s) : ℝ) *
              (((r * ts s).choose (ℓ * s) : ℝ) / ((n * ℓ).choose (ℓ * s) : ℝ)) := by
          intro S hS
          have hScard : #S = s := (Finset.mem_powersetCard.mp hS).2
          calc _ = ∑ _T ∈ (Finset.univ : Finset (Fin m)).powersetCard (ts s),
                  (((r * ts s).choose (ℓ * s) : ℝ) / ((n * ℓ).choose (ℓ * s) : ℝ)) :=
                Finset.sum_congr rfl fun T hT ↦ by
                  rw [prob_rightNeighbors_subset h S T, hScard,
                    (Finset.mem_powersetCard.mp hT).2]
            _ = _ := by simp
        rw [Finset.sum_congr rfl hinner]
        simp [mul_assoc]

private lemma expansion_union_term_le {n m ℓ r s : ℕ} (h : n * ℓ = m * r)
    (hℓ : 3 ≤ ℓ) (hr : 0 < r) (hn : 1 ≤ n) (hs1 : 1 ≤ s) {δ α : ℝ}
    (hα_gt : 1 / 2 < α) (hα_lt1 : α < 1) (hδ_le_α : δ ≤ 1 / (α * (r : ℝ)))
    (hs_le : (s : ℝ) ≤ δ * (n : ℝ)) :
    (n.choose s : ℝ) * (m.choose ⌊α * (ℓ : ℝ) * (s : ℝ)⌋₊ : ℝ) *
        (((r * ⌊α * (ℓ : ℝ) * (s : ℝ)⌋₊).choose (ℓ * s) : ℝ) /
          ((n * ℓ).choose (ℓ * s) : ℝ)) ≤
      (Real.exp (1 + α * (ℓ : ℝ)) * (α * (r : ℝ)) ^ ((1 - α) * (ℓ : ℝ)) *
        ((s : ℝ) / (n : ℝ)) ^ ((1 - α) * (ℓ : ℝ) - 1)) ^ s := by
  -- Step 1: Positivity and cardinality bounds `1 ≤ t_s ≤ min m (ℓ * s)`.
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm_pos_nat : 0 < m := Nat.pos_of_mul_pos_right (by rw [← h]; exact Nat.mul_pos hn (by omega))
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos_nat
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs1
  have hα_pos : 0 < α := by linarith
  have hbal : (n : ℝ) * (ℓ : ℝ) = (m : ℝ) * (r : ℝ) := by exact_mod_cast h
  let ts : ℕ := ⌊α * (ℓ : ℝ) * (s : ℝ)⌋₊
  have hαℓ_gt1 : 1 < α * (ℓ : ℝ) := by
    have : (3 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ
    nlinarith
  have hts_ge1 : 1 ≤ ts := Nat.le_floor (by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
    push_cast; nlinarith)
  have hts_pos : (0 : ℝ) < (ts : ℝ) := Nat.cast_pos.mpr hts_ge1
  have hts_le_real : (ts : ℝ) ≤ α * (ℓ : ℝ) * (s : ℝ) := Nat.floor_le (by positivity)
  have hts_le_m : ts ≤ m :=
    floor_mul_le_of_balance h hr hα_pos hδ_le_α (Nat.cast_nonneg s) hs_le
  have hts_le_ℓs : ts ≤ ℓ * s := by
    have : (ts : ℝ) ≤ ((ℓ * s : ℕ) : ℝ) := by push_cast; nlinarith
    exact_mod_cast this
  -- Step 2: Bound the binomial coefficients and the hypergeometric matching ratio.
  have hrat_bd : ((r * ts).choose (ℓ * s) : ℝ) / ((n * ℓ).choose (ℓ * s) : ℝ) ≤
      ((ts : ℝ) / (m : ℝ)) ^ (ℓ * s) := by
    have h1 := choose_div_choose_le_div_pow (a := r * ts) (b := n * ℓ) (k := ℓ * s)
      (by rw [h, mul_comm m r]; exact Nat.mul_le_mul_left r hts_le_m)
      (Nat.mul_pos hn (by omega))
    refine h1.trans_eq ?_
    congr 1; push_cast; rw [hbal]; field_simp [hr_pos.ne', hm_pos.ne']
  have hch_n : (n.choose s : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s :=
    choose_le_exp_mul_div_pow hs1
  have hch_m : (m.choose ts : ℝ) ≤ (Real.exp 1 * (m : ℝ) / (ts : ℝ)) ^ ts :=
    choose_le_exp_mul_div_pow hts_ge1
  have hprod_le : (n.choose s : ℝ) * (m.choose ts : ℝ) *
        (((r * ts).choose (ℓ * s) : ℝ) / ((n * ℓ).choose (ℓ * s) : ℝ)) ≤
      (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
        ((Real.exp 1 * (m : ℝ) / (ts : ℝ)) ^ ts * ((ts : ℝ) / (m : ℝ)) ^ (ℓ * s)) := by
    rw [mul_assoc]
    exact mul_le_mul hch_n (mul_le_mul hch_m hrat_bd (by positivity) (by positivity))
      (by positivity) (by positivity)
  -- Step 3: Simplify `(e * m / t_s)^t_s * (t_s / m)^(ℓ * s)` and lower-bound the exponent.
  have htm_pos : 0 < (ts : ℝ) / (m : ℝ) := div_pos hts_pos hm_pos
  have htm_le1 : (ts : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).mpr (Nat.cast_le.mpr hts_le_m)
  have htm_le_sn : (ts : ℝ) / (m : ℝ) ≤ α * (r : ℝ) * ((s : ℝ) / (n : ℝ)) := by
    rw [div_le_iff₀ hm_pos]
    have h1 : α * (r : ℝ) * ((s : ℝ) / (n : ℝ)) * (m : ℝ) = α * (ℓ : ℝ) * (s : ℝ) := by
      calc α * (r : ℝ) * ((s : ℝ) / (n : ℝ)) * (m : ℝ)
          = α * (s : ℝ) * ((m : ℝ) * (r : ℝ)) / (n : ℝ) := by ring
        _ = α * (s : ℝ) * ((n : ℝ) * (ℓ : ℝ)) / (n : ℝ) := by rw [← hbal]
        _ = α * (ℓ : ℝ) * (s : ℝ) := by field_simp [hn_pos.ne']
    rw [h1]; exact hts_le_real
  have hmid_simp : (Real.exp 1 * (m : ℝ) / (ts : ℝ)) ^ ts * ((ts : ℝ) / (m : ℝ)) ^ (ℓ * s) =
      Real.exp (ts : ℝ) * ((ts : ℝ) / (m : ℝ)) ^ (ℓ * s - ts) := by
    rw [mul_div_assoc, mul_pow, ← Real.exp_natCast_mul, mul_one, mul_assoc]
    congr 1
    have h1 : (m : ℝ) / (ts : ℝ) * ((ts : ℝ) / (m : ℝ)) = 1 := by
      field_simp [hm_pos.ne', hts_pos.ne']
    calc ((m : ℝ) / (ts : ℝ)) ^ ts * ((ts : ℝ) / (m : ℝ)) ^ (ℓ * s)
        = ((m : ℝ) / (ts : ℝ)) ^ ts *
            (((ts : ℝ) / (m : ℝ)) ^ ts * ((ts : ℝ) / (m : ℝ)) ^ (ℓ * s - ts)) := by
          rw [← pow_add, Nat.add_sub_of_le hts_le_ℓs]
      _ = ((m : ℝ) / (ts : ℝ) * ((ts : ℝ) / (m : ℝ))) ^ ts *
            ((ts : ℝ) / (m : ℝ)) ^ (ℓ * s - ts) := by rw [← mul_assoc, ← mul_pow]
      _ = ((ts : ℝ) / (m : ℝ)) ^ (ℓ * s - ts) := by rw [h1, one_pow, one_mul]
  have hexp_le : (1 - α) * (ℓ : ℝ) * (s : ℝ) ≤ ((ℓ * s - ts : ℕ) : ℝ) := by
    rw [Nat.cast_sub hts_le_ℓs, Nat.cast_mul]; linarith
  have hpow_le : ((ts : ℝ) / (m : ℝ)) ^ (ℓ * s - ts) ≤
      (α * (r : ℝ) * ((s : ℝ) / (n : ℝ))) ^ ((1 - α) * (ℓ : ℝ) * (s : ℝ)) := by
    calc ((ts : ℝ) / (m : ℝ)) ^ (ℓ * s - ts)
        = ((ts : ℝ) / (m : ℝ)) ^ (((ℓ * s - ts : ℕ) : ℝ)) := (Real.rpow_natCast _ _).symm
      _ ≤ ((ts : ℝ) / (m : ℝ)) ^ ((1 - α) * (ℓ : ℝ) * (s : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge htm_pos htm_le1 hexp_le
      _ ≤ (α * (r : ℝ) * ((s : ℝ) / (n : ℝ))) ^ ((1 - α) * (ℓ : ℝ) * (s : ℝ)) :=
          Real.rpow_le_rpow htm_pos.le htm_le_sn (by nlinarith)
  -- Step 4: Combine all factors into the exponential-power base raised to `s`.
  refine hprod_le.trans ?_
  rw [hmid_simp]
  have hstep : (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
        (Real.exp (ts : ℝ) * ((ts : ℝ) / (m : ℝ)) ^ (ℓ * s - ts)) ≤
      (Real.exp 1 * (n : ℝ) / (s : ℝ)) ^ s *
        (Real.exp (α * (ℓ : ℝ) * (s : ℝ)) *
          (α * (r : ℝ) * ((s : ℝ) / (n : ℝ))) ^ ((1 - α) * (ℓ : ℝ) * (s : ℝ))) := by
    gcongr
  refine hstep.trans_eq ?_
  have hsn_pos : 0 < (s : ℝ) / (n : ℝ) := div_pos hs_pos hn_pos
  have hαr_pos : 0 < α * (r : ℝ) := mul_pos hα_pos hr_pos
  have hns : ((n : ℝ) / (s : ℝ)) ^ s = ((s : ℝ) / (n : ℝ)) ^ (-(s : ℝ)) := by
    rw [← inv_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hsn_pos.le]
  have h1 : Real.exp (s : ℝ) * Real.exp (α * (ℓ : ℝ) * (s : ℝ)) =
      Real.exp ((s : ℝ) * (1 + α * (ℓ : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  have h2 : ((s : ℝ) / (n : ℝ)) ^ (-(s : ℝ)) *
      ((s : ℝ) / (n : ℝ)) ^ ((1 - α) * (ℓ : ℝ) * (s : ℝ)) =
      ((s : ℝ) / (n : ℝ)) ^ (((1 - α) * (ℓ : ℝ) - 1) * (s : ℝ)) := by
    rw [← Real.rpow_add hsn_pos]; congr 1; ring
  rw [mul_div_assoc, mul_pow, ← Real.exp_natCast_mul, mul_one, hns,
    Real.mul_rpow hαr_pos.le hsn_pos.le, mul_pow, mul_pow, ← Real.exp_natCast_mul,
    ← Real.rpow_natCast ((α * (r : ℝ)) ^ _), ← Real.rpow_natCast (((s : ℝ) / (n : ℝ)) ^ _),
    ← Real.rpow_mul hαr_pos.le, ← Real.rpow_mul hsn_pos.le]
  calc Real.exp (s : ℝ) * ((s : ℝ) / (n : ℝ)) ^ (-(s : ℝ)) *
        (Real.exp (α * (ℓ : ℝ) * (s : ℝ)) *
          ((α * (r : ℝ)) ^ ((1 - α) * (ℓ : ℝ) * (s : ℝ)) *
            ((s : ℝ) / (n : ℝ)) ^ ((1 - α) * (ℓ : ℝ) * (s : ℝ))))
      = (Real.exp (s : ℝ) * Real.exp (α * (ℓ : ℝ) * (s : ℝ))) *
          (α * (r : ℝ)) ^ ((1 - α) * (ℓ : ℝ) * (s : ℝ)) *
          (((s : ℝ) / (n : ℝ)) ^ (-(s : ℝ)) *
            ((s : ℝ) / (n : ℝ)) ^ ((1 - α) * (ℓ : ℝ) * (s : ℝ))) := by ring
    _ = _ := by rw [h1, h2]

/-- **Unique-neighbor expansion in the Gallager ensemble**: for `3 ≤ ℓ < r` and
`0 < η < 1 - 2 / ℓ`, there exist `δ ∈ (0, 1 / (η * r))` and `C > 0` such that a uniform matching
fails `(δ, η * ℓ)`-unique-neighbor expansion with probability at most
`C * n ^ (-(((1 - η) / 2) * ℓ - 1))`. -/
theorem exists_delta_prob_uniqueNeighborExpander {ℓ r : ℕ} (hℓ : 3 ≤ ℓ) (hℓr : ℓ < r)
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 - 2 / (ℓ : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / (η * (r : ℝ)) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ {n m : ℕ} (h : n * ℓ = m * r), 1 ≤ n →
        prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦
          ¬ IsUniqueNeighborExpander h π δ (η * (ℓ : ℝ))) ≤
          C * (n : ℝ) ^ (-(((1 - η) / 2) * (ℓ : ℝ) - 1)) := by
  -- Step 1: Set `α := (1 + η) / 2` and `δ` small enough for the geometric tail bound.
  have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (by omega)
  let α : ℝ := (1 + η) / 2
  have hα_pos : 0 < α := by simp only [α]; linarith
  have hα_gt : 1 / 2 < α := by simp only [α]; linarith
  have h2div : 2 / (ℓ : ℝ) = 2 * (1 / (ℓ : ℝ)) := by ring
  have hα_lt : α < 1 - 1 / (ℓ : ℝ) := by simp only [α]; linarith
  have hα_lt1 : α < 1 := by
    have hinv_pos : 0 < 1 / (ℓ : ℝ) := by positivity
    linarith
  have hη_lt_α : η < α := by
    have htwo_div_pos : 0 < 2 / (ℓ : ℝ) := by positivity
    simp only [α]; linarith
  have h2α : (2 * α - 1) * (ℓ : ℝ) = η * (ℓ : ℝ) := by simp only [α]; ring
  let β : ℝ := ((1 - η) / 2) * (ℓ : ℝ) - 1
  have hβ_eq : β = (1 - α) * (ℓ : ℝ) - 1 := by simp only [β, α]; ring
  have hβ_pos : 0 < β := by
    rw [hβ_eq, sub_pos]
    have h1 : 1 / (ℓ : ℝ) < 1 - α := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 hℓ_pos
    rwa [div_mul_cancel₀ _ hℓ_pos.ne'] at h2
  let C₀ : ℝ := Real.exp (1 + α * (ℓ : ℝ)) * (α * (r : ℝ)) ^ ((1 - α) * (ℓ : ℝ))
  have hC₀_pos : 0 < C₀ :=
    mul_pos (Real.exp_pos _) (Real.rpow_pos_of_pos (mul_pos hα_pos hr_pos) _)
  let δ : ℝ := min (1 / (α * (r : ℝ))) ((1 / (2 * C₀)) ^ (1 / β))
  have hδ_pos : 0 < δ :=
    lt_min (one_div_pos.mpr (mul_pos hα_pos hr_pos)) (Real.rpow_pos_of_pos (by positivity) _)
  have hδ_le_α : δ ≤ 1 / (α * (r : ℝ)) := min_le_left _ _
  have hδ_lt_η : δ < 1 / (η * (r : ℝ)) :=
    lt_of_le_of_lt hδ_le_α (one_div_lt_one_div_of_lt (mul_pos hη0 hr_pos)
      (mul_lt_mul_of_pos_right hη_lt_α hr_pos))
  have hC₀δ : C₀ * δ ^ β ≤ 1 / 2 := by
    have h1 : δ ≤ (1 / (2 * C₀)) ^ (1 / β) := min_le_right _ _
    calc C₀ * δ ^ β ≤ C₀ * (((1 / (2 * C₀)) ^ (1 / β)) ^ β) := by gcongr
      _ = C₀ * (1 / (2 * C₀)) := by
          rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_pos.ne', Real.rpow_one]
      _ = 1 / 2 := by field_simp [hC₀_pos.ne']
  -- Step 2: Apply the union bound, termwise exponential estimate, and geometric tail bound.
  obtain ⟨C, hC_pos, hsum_bd⟩ := sum_pow_le_of_small_ratio hC₀_pos hβ_pos hδ_pos hC₀δ
  refine ⟨δ, hδ_pos, hδ_lt_η, C, hC_pos, fun {n m} h hn ↦ ?_⟩
  have hfail := prob_not_uniqueNeighborExpander_le_sum h (by omega) (by omega) hδ_pos hα_gt h2α
    hδ_le_α
  refine hfail.trans ((Finset.sum_le_sum fun s hs ↦ ?_).trans (hsum_bd n hn))
  obtain ⟨hs1, hsM⟩ := Finset.mem_Icc.mp hs
  have hs_le : (s : ℝ) ≤ δ * (n : ℝ) := (Nat.cast_le.mpr hsM).trans (Nat.floor_le (by positivity))
  simpa only [C₀, hβ_eq] using
    expansion_union_term_le h hℓ (by omega) hn hs1 hα_gt hα_lt1 hδ_le_α hs_le

/-! ### 2. Deterministic Existence of Full-Rank Sparse Code-Expanding Matrices -/

/-- **Combined Deterministic Existence Theorem**: for every odd `ℓ ≥ 3`, `r > ℓ`, and
`0 < η < 1 - 2 / ℓ`, there exist `δ ∈ (0, 1 / (η * r))` and `N₀ : ℕ` such that for every
balanced pair `(n, m)` with `n ≥ N₀` and `n * ℓ = m * r`, there exists a full-rank
`(r, ℓ)`-sparse `(δ, η * ℓ)`-code-expanding binary parity-check matrix
`H : Matrix (Fin m) (Fin n) (ZMod 2)`. -/
theorem exists_fullRank_sparse_expanding_gallager {ℓ r : ℕ} (hℓ_odd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    (hℓr : ℓ < r) {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1 - 2 / (ℓ : ℝ)) :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1 / (η * (r : ℝ)) ∧
      ∃ N₀ : ℕ, ∀ {n m : ℕ}, n * ℓ = m * r → N₀ ≤ n →
        ∃ H : Matrix (Fin m) (Fin n) (ZMod 2),
          H.rank = m ∧
          (∀ c : Fin m, hammingNorm (H c) ≤ r) ∧
          (∀ v : Fin n, hammingNorm (fun c ↦ H c v) ≤ ℓ) ∧
          H.IsCodeExpanding δ (η * (ℓ : ℝ)) := by
  -- Step 1: Obtain odd-degree rank concentration and unique-neighbor expansion thresholds.
  obtain ⟨N₁, hN₁⟩ := eventually_prob_rank_lt_of_odd hℓ_odd hℓ hℓr (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨δ, hδ0, hδ1, C, hC0, hExp⟩ :=
    exists_delta_prob_uniqueNeighborExpander hℓ hℓr hη0 hη1
  let β : ℝ := ((1 - η) / 2) * (ℓ : ℝ) - 1
  have hβ_pos : 0 < β := by
    have hℓ_pos : (0 : ℝ) < (ℓ : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 2 / (ℓ : ℝ) < 1 - η := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 hℓ_pos
    rw [div_mul_cancel₀ _ hℓ_pos.ne'] at h2
    simp only [β]; linarith
  let N₂ : ℕ := max 1 (⌈(2 * C) ^ (1 / β)⌉₊ + 1)
  refine ⟨δ, hδ0, hδ1, max N₁ N₂, fun {n m} h hn ↦ ?_⟩
  have hn1 : N₁ ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : N₂ ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Step 2: Combine rank and expansion failure probabilities via the binary union bound.
  have hP1 : prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ (parityCheckMatrix h π).rank < m) < 1 / 2 :=
    hN₁ h hn1
  have hP2 : prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦
        ¬ IsUniqueNeighborExpander h π δ (η * (ℓ : ℝ))) < 1 / 2 := by
    refine (hExp h (by omega)).trans_lt ?_
    have hgt : (2 * C) ^ (1 / β) < (n : ℝ) := by
      have : ⌈(2 * C) ^ (1 / β)⌉₊ < n := by omega
      exact lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr this)
    have hpow : 2 * C < (n : ℝ) ^ β := by
      have h1 := Real.rpow_lt_rpow (by positivity) hgt hβ_pos
      rwa [← Real.rpow_mul (by positivity), one_div_mul_cancel hβ_pos.ne', Real.rpow_one] at h1
    rw [Real.rpow_neg hn_pos.le, mul_inv_lt_iff₀ (Real.rpow_pos_of_pos hn_pos β)]
    linarith
  have hbad : prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦
        ¬ ((parityCheckMatrix h π).rank = m ∧
          IsUniqueNeighborExpander h π δ (η * (ℓ : ℝ)))) < 1 := by
    have hle : prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦
          ¬ ((parityCheckMatrix h π).rank = m ∧
            IsUniqueNeighborExpander h π δ (η * (ℓ : ℝ)))) ≤
        prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦ (parityCheckMatrix h π).rank < m) +
          prob (fun π : Equiv.Perm (Fin (n * ℓ)) ↦
            ¬ IsUniqueNeighborExpander h π δ (η * (ℓ : ℝ))) := by
      refine (prob_mono fun π hπ ↦ ?_).trans (prob_or_le _ _)
      rw [not_and_or] at hπ
      rcases hπ with hne | hneU
      · have hrank_le : (parityCheckMatrix h π).rank ≤ m := by
          simpa [Fintype.card_fin] using Matrix.rank_le_height (parityCheckMatrix h π)
        exact Or.inl (lt_of_le_of_ne hrank_le hne)
      · exact Or.inr hneU
    linarith
  -- Step 3: Extract a good matching `π` and deduce sparsity and code expansion.
  obtain ⟨π, hrank, hUN⟩ := exists_of_prob_not_lt_one hbad
  exact ⟨parityCheckMatrix h π, hrank,
    hammingNorm_row_parityCheckMatrix_le h π,
    hammingNorm_col_parityCheckMatrix_le h π,
    hUN.isCodeExpanding⟩

end ExpansionAndExistence

end InformationTheory.GallagerEnsemble
