/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.KineticTransport.PolynomialHeatOp
public import Mathlib.Algebra.Polynomial.Splits

import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Sequences

/-!
# Backward-Heat Real-Rootedness for Univariate Polynomials

This module proves that the backward polynomial heat operator $\mathcal{T}_{-s}$ ($s \ge 0$)
preserves real-rootedness (`Polynomial.Splits` over $\mathbb{R}$), via a Lax--Euler product
formula $(\mathrm{I} - \frac{s}{2(m+1)} \partial_X^2)^{m+1} \to \mathcal{T}_{-s}$, Rolle-type
root interlacing for first-order Euler factors, and Cauchy root-bound compactness. It also records
the concrete forward-heat failure witness `not_splits_heatPolyOp_pos_X_sq` and double-root
splitting witness `roots_heatPolyOp_neg_X_sub_C_sq`.

## Main declarations

- `KineticTransport.monic_splits_factorization`
- `KineticTransport.splits_derivative`
- `KineticTransport.exists_roots_tendsto_of_tendsto_monic_splits`
- `KineticTransport.splits_heatPolyOp_neg`
- `KineticTransport.not_splits_heatPolyOp_pos_X_sq`
- `KineticTransport.roots_heatPolyOp_neg_X_sub_C_sq`

## References

* Huang Qian, Chen Yihong, Yong Wen-An, *Discrete-velocity-direction models of BGK-type with
  minimum entropy: I. Basic idea*, arXiv:2206.00572 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace KineticTransport

open Filter Topology Polynomial

private lemma iterate_derivative_eq_zero_of_natDegree_lt {m : ℕ} {P : ℝ[X]}
    (h : P.natDegree < m) : (Polynomial.derivative^[m] P) = 0 := by
  induction m generalizing P with
  | zero => omega
  | succ m ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : P.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero h0, Polynomial.derivative_C]
      clear ih h h0
      induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply', ihm, map_zero]
    · exact ih (by have := Polynomial.natDegree_derivative_lt h0; omega)

private lemma splits_of_strictMono_roots {k : ℕ} {P : ℝ[X]} (hP0 : P ≠ 0)
    (hdeg : P.natDegree ≤ k) {z : Fin k → ℝ} (hz : StrictMono z)
    (hroot : ∀ i : Fin k, P.eval (z i) = 0) : P.Splits := by
  classical
  rw [Polynomial.splits_iff_card_roots]
  refine le_antisymm (Polynomial.card_roots' P) (hdeg.trans ?_)
  have hsub : Finset.image z Finset.univ ⊆ P.roots.toFinset := by
    intro x hx
    rw [Finset.mem_image] at hx
    rcases hx with ⟨i, _, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP0]
    exact hroot i
  calc k = (Finset.image z Finset.univ).card := by
        rw [Finset.card_image_of_injective _ hz.injective, Finset.card_fin]
    _ ≤ P.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ P.roots.card := Multiset.toFinset_card_le _

private lemma prod_sub_sign_pos {k : ℕ} {r : Fin k → ℝ} (hr : StrictMono r) (i : Fin k) :
    0 < (-1 : ℝ) ^ (k - 1 - i.val) * ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
  classical
  have hpart : Finset.univ.erase i =
      (Finset.univ.filter (fun j : Fin k ↦ j < i)) ∪
        (Finset.univ.filter (fun j : Fin k ↦ i < j)) := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
      true_and]
    exact ne_iff_lt_or_gt
  have hdisj : Disjoint (Finset.univ.filter (fun j : Fin k ↦ j < i))
      (Finset.univ.filter (fun j : Fin k ↦ i < j)) := by
    rw [Finset.disjoint_filter]
    intro j _ h1 h2
    exact lt_asymm h1 h2
  rw [hpart, Finset.prod_union hdisj]
  have hpos1 : 0 < ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i), (r i - r j) :=
    Finset.prod_pos fun j hj ↦ sub_pos.mpr (hr (Finset.mem_filter.mp hj).2)
  have hcard : (Finset.univ.filter (fun j : Fin k ↦ i < j)).card = k - 1 - i.val := by
    have hij : Finset.univ.filter (fun j : Fin k ↦ i < j) = Finset.Ioi i := by ext j; simp
    rw [hij, Fin.card_Ioi]
  have hpos2 : 0 < (-1 : ℝ) ^ (k - 1 - i.val) *
      ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), (r i - r j) := by
    rw [← hcard, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    exact Finset.prod_pos fun j hj ↦ by linarith [hr (Finset.mem_filter.mp hj).2]
  calc 0 < (∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ j < i), (r i - r j)) *
        ((-1 : ℝ) ^ (k - 1 - i.val) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin k ↦ i < j), (r i - r j)) :=
        mul_pos hpos1 hpos2
    _ = _ := by ring

private lemma exists_root_Ioo_of_mul_neg {P : ℝ[X]} {a b : ℝ} (hab : a < b)
    (hsign : P.eval a * P.eval b < 0) : ∃ ξ ∈ Set.Ioo a b, P.eval ξ = 0 := by
  have hcont : ContinuousOn (fun x ↦ P.eval x) (Set.Icc a b) := P.continuous.continuousOn
  have ha0 : P.eval a ≠ 0 := fun h ↦ by simp [h] at hsign
  have hb0 : P.eval b ≠ 0 := fun h ↦ by simp [h] at hsign
  rcases lt_or_gt_of_ne ha0 with ha | ha
  · have hb_pos : 0 < P.eval b := by nlinarith
    obtain ⟨ξ, hξ, h0⟩ := intermediate_value_Icc hab.le hcont ⟨ha.le, hb_pos.le⟩
    exact ⟨ξ, ⟨lt_of_le_of_ne hξ.1 (by rintro rfl; exact ha0 h0),
      lt_of_le_of_ne hξ.2 (by rintro rfl; exact hb0 h0)⟩, h0⟩
  · have hb_neg : P.eval b < 0 := by nlinarith
    obtain ⟨ξ, hξ, h0⟩ := intermediate_value_Icc' hab.le hcont ⟨hb_neg.le, ha.le⟩
    exact ⟨ξ, ⟨lt_of_le_of_ne hξ.1 (by rintro rfl; exact ha0 h0),
      lt_of_le_of_ne hξ.2 (by rintro rfl; exact hb0 h0)⟩, h0⟩

private lemma monic_abs_root_le_bound {W : ℝ[X]} (hWm : W.Monic) {x : ℝ}
    (hx : W.eval x = 0) : |x| ≤ 1 + ∑ j ∈ Finset.range W.natDegree, |W.coeff j| := by
  by_contra hlt
  push Not at hlt
  let d := W.natDegree
  have hd1 : 1 ≤ d := by
    by_contra hd0
    rw [Polynomial.eq_one_of_monic_natDegree_zero hWm (by omega)] at hx
    simp at hx
  have hx1 : 1 < |x| := by
    have : 0 ≤ ∑ j ∈ Finset.range d, |W.coeff j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have heval : W.eval x = x ^ d + ∑ j ∈ Finset.range d, W.coeff j * x ^ j := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
    simp [d, hWm.coeff_natDegree]
  have heq : x ^ d = -(∑ j ∈ Finset.range d, W.coeff j * x ^ j) := by linarith
  have habs : |x| ^ d ≤ (∑ j ∈ Finset.range d, |W.coeff j|) * |x| ^ (d - 1) := by
    calc |x| ^ d = |∑ j ∈ Finset.range d, W.coeff j * x ^ j| := by
          rw [← abs_pow, heq, abs_neg]
      _ ≤ ∑ j ∈ Finset.range d, |W.coeff j| * |x| ^ j := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [abs_mul, abs_pow]
      _ ≤ ∑ j ∈ Finset.range d, |W.coeff j| * |x| ^ (d - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hx1.le (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range d, |W.coeff j|) * |x| ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  have hxd : |x| ^ d = |x| * |x| ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hd1]
  have hpow : 0 < |x| ^ (d - 1) := pow_pos (by linarith) _
  nlinarith

private lemma monic_sign_eval_pos_of_gt_bound {W : ℝ[X]} (hWm : W.Monic) (hWd : 1 ≤ W.natDegree)
    {B : ℝ} (hB : 1 + ∑ j ∈ Finset.range W.natDegree, |W.coeff j| < B) :
    0 < W.eval B ∧ 0 < (-1 : ℝ) ^ W.natDegree * W.eval (-B) := by
  let d := W.natDegree
  have hB1 : 1 < B := by
    have : 0 ≤ ∑ j ∈ Finset.range d, |W.coeff j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hB0 : 0 < B := by linarith
  have hsum_pos : ∀ s : ℕ → ℝ, (∀ j, |s j| = 1) →
      |∑ j ∈ Finset.range d, s j * W.coeff j * B ^ j| ≤
        (∑ j ∈ Finset.range d, |W.coeff j|) * B ^ (d - 1) := by
    intro s hs
    calc |∑ j ∈ Finset.range d, s j * W.coeff j * B ^ j|
        ≤ ∑ j ∈ Finset.range d, |W.coeff j| * B ^ j := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun j _ ↦ ?_)
          rw [abs_mul, abs_mul, hs j, one_mul, abs_of_pos (pow_pos hB0 j)]
      _ ≤ ∑ j ∈ Finset.range d, |W.coeff j| * B ^ (d - 1) := by
          refine Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hB1.le (by have := Finset.mem_range.mp hj; omega)) (abs_nonneg _)
      _ = (∑ j ∈ Finset.range d, |W.coeff j|) * B ^ (d - 1) := (Finset.sum_mul _ _ _).symm
  have hBd : B ^ d = B * B ^ (d - 1) := by rw [← pow_succ', Nat.sub_add_cancel hWd]
  have hpow : 0 < B ^ (d - 1) := pow_pos hB0 _
  constructor
  · have heval : W.eval B = B ^ d + ∑ j ∈ Finset.range d, (1 : ℝ) * W.coeff j * B ^ j := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, add_comm]
      simp [d, hWm.coeff_natDegree]
    have hbnd := neg_abs_le (∑ j ∈ Finset.range d, (1 : ℝ) * W.coeff j * B ^ j)
    have h1 := hsum_pos (fun _ ↦ 1) (fun _ ↦ abs_one)
    rw [heval, hBd]
    nlinarith
  · have heval : (-1 : ℝ) ^ d * W.eval (-B) =
        B ^ d + ∑ j ∈ Finset.range d, ((-1 : ℝ) ^ d * (-1 : ℝ) ^ j) * W.coeff j * B ^ j := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, mul_add, Finset.mul_sum, add_comm]
      congr 1
      · rw [hWm.coeff_natDegree, one_mul, neg_eq_neg_one_mul B, mul_pow, ← mul_assoc,
          ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [neg_eq_neg_one_mul B, mul_pow]
        ring
    have hbnd := neg_abs_le
      (∑ j ∈ Finset.range d, ((-1 : ℝ) ^ d * (-1 : ℝ) ^ j) * W.coeff j * B ^ j)
    have h1 := hsum_pos (fun j ↦ (-1 : ℝ) ^ d * (-1 : ℝ) ^ j)
      (fun j ↦ by rw [abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow, mul_one])
    rw [heval, hBd]
    nlinarith

/-- Canonical sorted distinct-root factorization of a monic polynomial splitting over $\mathbb{R}$.
-/
theorem monic_splits_factorization {Q : ℝ[X]} (hQm : Q.Monic) (hQs : Q.Splits) :
    ∃ (k : ℕ) (r : Fin k → ℝ) (m : Fin k → ℕ),
      StrictMono r ∧ (∀ i, 1 ≤ m i) ∧
        (∀ i, m i = Q.roots.count (r i)) ∧ Q = ∏ i : Fin k, (X - C (r i)) ^ (m i) := by
  classical
  let S := Q.roots.toFinset
  let emb : Fin S.card ↪o ℝ := S.orderEmbOfFin rfl
  refine ⟨S.card, emb, fun i ↦ Q.roots.count (emb i), emb.strictMono, ?_, fun _ ↦ rfl, ?_⟩
  · intro i
    have hmem : emb i ∈ S := S.orderEmbOfFin_mem rfl i
    exact Nat.succ_le_of_lt (Multiset.count_pos.mpr (Multiset.mem_toFinset.mp hmem))
  · have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq hQm
      (Polynomial.splits_iff_card_roots.mp hQs)
    conv_lhs => rw [← hprod, Finset.prod_multiset_map_count]
    conv_rhs =>
      rw [← Finset.prod_image (f := fun a ↦ (X - C a) ^ Q.roots.count a)
        (g := emb) (fun _ _ _ _ h ↦ emb.injective h), S.image_orderEmbOfFin_univ rfl]

private noncomputable def logDerivNumer {k : ℕ} (r : Fin k → ℝ) (m : Fin k → ℕ) : ℝ[X] :=
  ∑ a : Fin k, C (m a : ℝ) * ∏ j ∈ Finset.univ.erase a, (X - C (r j))

private lemma derivative_prod_pow_X_sub_C {k : ℕ} (r : Fin k → ℝ) (m : Fin k → ℕ)
    (hm : ∀ i, 1 ≤ m i) :
    Polynomial.derivative (∏ i : Fin k, (X - C (r i)) ^ (m i)) =
      (∏ i : Fin k, (X - C (r i)) ^ (m i - 1)) * logDerivNumer r m := by
  classical
  unfold logDerivNumer
  rw [Polynomial.derivative_prod_finset, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hmi : m i = (m i - 1) + 1 := (Nat.sub_add_cancel (hm i)).symm
  have hder : Polynomial.derivative ((X - C (r i)) ^ (m i)) =
      C (m i : ℝ) * (X - C (r i)) ^ (m i - 1) := by
    conv_lhs => rw [hmi]
    rw [Polynomial.derivative_pow_succ, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, mul_one]
    congr 1
    have hcast : ((m i - 1 : ℕ) : ℝ) + 1 = (m i : ℝ) := by exact_mod_cast hmi.symm
    rw [← hcast, map_add, map_natCast, map_one]
  have herase : (∏ j ∈ Finset.univ.erase i, (X - C (r j)) ^ (m j)) =
      (∏ j ∈ Finset.univ.erase i, (X - C (r j)) ^ (m j - 1)) *
        (∏ j ∈ Finset.univ.erase i, (X - C (r j))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    conv_lhs => rw [← Nat.sub_add_cancel (hm j), pow_succ]
  have hD : (∏ j : Fin k, (X - C (r j)) ^ (m j - 1)) =
      (X - C (r i)) ^ (m i - 1) * ∏ j ∈ Finset.univ.erase i, (X - C (r j)) ^ (m j - 1) :=
    (Finset.mul_prod_erase Finset.univ (fun j ↦ (X - C (r j)) ^ (m j - 1))
      (Finset.mem_univ i)).symm
  rw [hder, herase, hD]
  ring

private lemma natDegree_logDerivNumer_le {k' : ℕ} (r : Fin (k' + 1) → ℝ)
    (m : Fin (k' + 1) → ℕ) : (logDerivNumer r m).natDegree ≤ k' := by
  classical
  unfold logDerivNumer
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun a _ ↦ ?_
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  have hpr : (∏ j ∈ Finset.univ.erase a, (X - C (r j))).natDegree =
      (Finset.univ.erase a).card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ ↦ Polynomial.monic_X_sub_C _]
    simp
  rw [hpr, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
  rfl

private lemma logDerivNumer_sign_pos {k' : ℕ} {r : Fin (k' + 1) → ℝ} (hr : StrictMono r)
    {m : Fin (k' + 1) → ℕ} (hm : ∀ i, 1 ≤ m i) (i : Fin (k' + 1)) :
    0 < (-1 : ℝ) ^ (k' - i.val) * (logDerivNumer r m).eval (r i) := by
  classical
  have hev : (logDerivNumer r m).eval (r i) =
      (m i : ℝ) * ∏ j ∈ Finset.univ.erase i, (r i - r j) := by
    unfold logDerivNumer
    rw [Polynomial.eval_finsetSum, Finset.sum_eq_single i]
    · rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      congr 1
      refine Finset.prod_congr rfl fun j _ ↦ by simp
    · intro a _ hai
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hzero : ∏ j ∈ Finset.univ.erase a, (X - C (r j)).eval (r i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hai.symm, Finset.mem_univ i⟩) (by simp)
      rw [hzero, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hpos := prod_sub_sign_pos hr i
  change 0 < (-1 : ℝ) ^ (k' - i.val) * ∏ j ∈ Finset.univ.erase i, (r i - r j) at hpos
  calc 0 < (m i : ℝ) * ((-1 : ℝ) ^ (k' - i.val) * ∏ j ∈ Finset.univ.erase i, (r i - r j)) :=
        mul_pos (Nat.cast_pos.mpr (hm i)) hpos
    _ = (-1 : ℝ) ^ (k' - i.val) * (logDerivNumer r m).eval (r i) := by rw [hev]; ring

/-- Rolle-type preservation of real-rootedness under differentiation on $\mathbb{R}[X]$. -/
theorem splits_derivative {P : ℝ[X]} (hP : P.Splits) :
    (Polynomial.derivative P).Splits := by
  classical
  by_cases hP0 : P = 0
  · rw [hP0, map_zero]
    exact Polynomial.Splits.zero
  · have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
    let Q := C P.leadingCoeff⁻¹ * P
    have hQm : Q.Monic := by
      rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
        inv_mul_cancel₀ hlead]
    have hQs : Q.Splits := Polynomial.Splits.mul (Polynomial.Splits.C _) hP
    have hPQ : P = C P.leadingCoeff * Q := by
      rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlead, map_one, one_mul]
    rw [hPQ, Polynomial.derivative_C_mul]
    refine Polynomial.Splits.mul (Polynomial.Splits.C _) ?_
    obtain ⟨k, r, m, hr, hm, _, hQeq⟩ := monic_splits_factorization hQm hQs
    rw [hQeq, derivative_prod_pow_X_sub_C r m hm]
    refine Polynomial.Splits.mul
      (Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.pow (Polynomial.Splits.X_sub_C _) _) ?_
    cases k with
    | zero =>
      unfold logDerivNumer
      simp [Polynomial.Splits.zero]
    | succ k' =>
      let V := logDerivNumer r m
      have hV0 : V ≠ 0 := fun h0 ↦ by have := logDerivNumer_sign_pos hr hm 0; simp [V, h0] at this
      have hex : ∀ j : Fin k', ∃ ξ ∈ Set.Ioo (r j.castSucc) (r j.succ), V.eval ξ = 0 := by
        intro j
        apply exists_root_Ioo_of_mul_neg (hr j.castSucc_lt_succ)
        have s1 := logDerivNumer_sign_pos hr hm j.castSucc
        have s2 := logDerivNumer_sign_pos hr hm j.succ
        have hj : k' - j.castSucc.val = (k' - j.succ.val) + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega
        rw [hj, pow_succ] at s1
        nlinarith [mul_pos s1 s2, sq_nonneg ((-1 : ℝ) ^ (k' - j.succ.val))]
      choose ξ hξ_mem hξ_root using hex
      have hξ_mono : StrictMono ξ := fun a b hab ↦
        ((hξ_mem a).2.trans_le
          (hr.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hab)))).trans (hξ_mem b).1
      exact splits_of_strictMono_roots hV0 (natDegree_logDerivNumer_le r m) hξ_mono hξ_root

private lemma strictMono_snoc {n : ℕ} {f : Fin n → ℝ} (hf : StrictMono f) {a : ℝ}
    (ha : ∀ j : Fin n, f j < a) : StrictMono (Fin.snoc f a) := by
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · intro h; exact absurd h (lt_irrefl _)
  · intro h; exact absurd h (not_lt_of_ge (Fin.le_last _))
  · intro _; simpa only [Fin.snoc_castSucc, Fin.snoc_last] using ha i'
  · intro hab; simpa only [Fin.snoc_castSucc] using hf (Fin.castSucc_lt_castSucc_iff.mp hab)

private lemma splits_sub_C_mul_derivative {γ : ℝ} (hγ : γ ≠ 0) {Q : ℝ[X]}
    (hQm : Q.Monic) (hQs : Q.Splits) :
    (Q - C γ * Polynomial.derivative Q).Monic ∧
      (Q - C γ * Polynomial.derivative Q).natDegree = Q.natDegree ∧
      (Q - C γ * Polynomial.derivative Q).Splits := by
  classical
  by_cases hQd0 : Q.natDegree = 0
  · rw [Polynomial.eq_one_of_monic_natDegree_zero hQm hQd0]
    simp [Polynomial.monic_one]
  · have hdeg_lt : (C γ * Polynomial.derivative Q).natDegree < Q.natDegree :=
      (Polynomial.natDegree_C_mul_le _ _).trans_lt (Polynomial.natDegree_derivative_lt hQd0)
    refine ⟨hQm.sub_of_left (Polynomial.degree_lt_degree hdeg_lt),
      Polynomial.natDegree_sub_eq_left_of_natDegree_lt hdeg_lt, ?_⟩
    obtain ⟨k, r, m, hr, hm, _, hQeq⟩ := monic_splits_factorization hQm hQs
    cases k with
    | zero => rw [hQeq] at hQd0; simp at hQd0
    | succ k' =>
      let U : ℝ[X] := ∏ i : Fin (k' + 1), (X - C (r i))
      let V : ℝ[X] := logDerivNumer r m
      let W : ℝ[X] := U - C γ * V
      have hfactor : Q - C γ * Polynomial.derivative Q =
          (∏ i : Fin (k' + 1), (X - C (r i)) ^ (m i - 1)) * W := by
        have hQprod : Q = (∏ i : Fin (k' + 1), (X - C (r i)) ^ (m i - 1)) * U := by
          rw [hQeq, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [← Nat.sub_add_cancel (hm i), pow_succ]
        rw [hQeq, derivative_prod_pow_X_sub_C r m hm, ← hQeq, hQprod]
        dsimp only [W, V]
        ring
      rw [hfactor]
      refine Polynomial.Splits.mul
        (Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.pow (Polynomial.Splits.X_sub_C _) _) ?_
      have hUm : U.Monic := Polynomial.monic_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _
      have hUdeg : U.natDegree = k' + 1 := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ ↦ Polynomial.monic_X_sub_C _]
        simp
      have hCVdeg : (C γ * V).natDegree < U.natDegree := by
        have := (Polynomial.natDegree_C_mul_le γ V).trans (natDegree_logDerivNumer_le r m)
        omega
      have hWm : W.Monic := hUm.sub_of_left (Polynomial.degree_lt_degree hCVdeg)
      have hWdeg : W.natDegree = k' + 1 :=
        hUdeg ▸ Polynomial.natDegree_sub_eq_left_of_natDegree_lt hCVdeg
      have hWeval : ∀ i : Fin (k' + 1), W.eval (r i) = -γ * V.eval (r i) := fun i ↦ by
        have hU0 : U.eval (r i) = 0 := by
          rw [Polynomial.eval_prod]
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
        simp [W, hU0]
      have hex_mid : ∀ j : Fin k', ∃ ξ ∈ Set.Ioo (r j.castSucc) (r j.succ), W.eval ξ = 0 := by
        intro j
        apply exists_root_Ioo_of_mul_neg (hr j.castSucc_lt_succ)
        rw [hWeval j.castSucc, hWeval j.succ]
        have s1 := logDerivNumer_sign_pos hr hm j.castSucc
        have s2 := logDerivNumer_sign_pos hr hm j.succ
        have hj : k' - j.castSucc.val = (k' - j.succ.val) + 1 := by
          simp only [Fin.val_castSucc, Fin.val_succ]
          omega
        rw [hj, pow_succ] at s1
        have hprod_neg : V.eval (r j.castSucc) * V.eval (r j.succ) < 0 := by
          nlinarith [mul_pos s1 s2, sq_nonneg ((-1 : ℝ) ^ (k' - j.succ.val))]
        have hγ2 : 0 < γ ^ 2 := sq_pos_of_ne_zero hγ
        nlinarith
      choose ξ hξ_mem hξ_root using hex_mid
      have hξ_mono : StrictMono ξ := fun a b hab ↦
        lt_of_lt_of_le (hξ_mem a).2
          (hr.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hab))) |>.trans
          (hξ_mem b).1
      let B := max (|r (Fin.last k')| + |r 0| + 1)
        (1 + ∑ j ∈ Finset.range W.natDegree, |W.coeff j| + 1)
      have hWB := monic_sign_eval_pos_of_gt_bound hWm (by omega)
        (by have : 1 + ∑ j ∈ Finset.range W.natDegree, |W.coeff j| + 1 ≤ B := le_max_right _ _
            linarith)
      rcases lt_or_gt_of_ne hγ with hγ_neg | hγ_pos
      · have hBr : -B < r 0 := by
          have : |r (Fin.last k')| + |r 0| + 1 ≤ B := le_max_left _ _
          linarith [neg_abs_le (r 0), abs_nonneg (r (Fin.last k'))]
        have hsign0 : W.eval (-B) * W.eval (r 0) < 0 := by
          have s0 := logDerivNumer_sign_pos hr hm 0
          simp only [Fin.val_zero, Nat.sub_zero] at s0
          have hw0 : 0 < (-1 : ℝ) ^ k' * W.eval (r 0) := by rw [hWeval 0]; nlinarith
          have hwnB : 0 < (-1 : ℝ) ^ (k' + 1) * W.eval (-B) := by
            have h2 := hWB.2
            change 0 < (-1 : ℝ) ^ W.natDegree * W.eval (-B) at h2
            rwa [hWdeg] at h2
          rw [pow_succ] at hwnB
          nlinarith [mul_pos hw0 hwnB, sq_nonneg ((-1 : ℝ) ^ k')]
        obtain ⟨ξ_first, hξ_first_mem, hξ_first_root⟩ := exists_root_Ioo_of_mul_neg hBr hsign0
        have hz_mono : StrictMono (Fin.cons ξ_first ξ) := by
          refine Fin.strictMono_cons.mpr ⟨fun j ↦ ?_, hξ_mono⟩
          exact lt_of_lt_of_le hξ_first_mem.2 (hr.monotone (Fin.zero_le _)) |>.trans
            (hξ_mem j).1
        exact splits_of_strictMono_roots hWm.ne_zero hWdeg.le hz_mono
          (Fin.cases hξ_first_root hξ_root)
      · have hBr : r (Fin.last k') < B := by
          have : |r (Fin.last k')| + |r 0| + 1 ≤ B := le_max_left _ _
          linarith [le_abs_self (r (Fin.last k')), abs_nonneg (r 0)]
        have hWlast : W.eval (r (Fin.last k')) < 0 := by
          rw [hWeval (Fin.last k')]
          have s := logDerivNumer_sign_pos hr hm (Fin.last k')
          simp only [Fin.val_last, Nat.sub_self, pow_zero, one_mul] at s
          nlinarith
        obtain ⟨ξ_last, hξ_last_mem, hξ_last_root⟩ :=
          exists_root_Ioo_of_mul_neg hBr (mul_neg_of_neg_of_pos hWlast hWB.1)
        have hz_mono : StrictMono (Fin.snoc ξ ξ_last) := by
          refine strictMono_snoc hξ_mono fun j ↦ ?_
          exact lt_of_lt_of_le (hξ_mem j).2 (hr.monotone (Fin.le_last _)) |>.trans
            hξ_last_mem.1
        refine splits_of_strictMono_roots hWm.ne_zero hWdeg.le hz_mono fun i ↦ ?_
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · simpa [Fin.snoc_last] using hξ_last_root
        · simpa [Fin.snoc_castSucc] using hξ_root j

private noncomputable def heatEulerStep (α : ℝ) (P : ℝ[X]) : ℝ[X] :=
  P - C α * Polynomial.derivative (Polynomial.derivative P)

private lemma heatEulerStep_iterate_monic_splits {α : ℝ} (hα : 0 < α) (n : ℕ) {Q : ℝ[X]}
    (hQm : Q.Monic) (hQs : Q.Splits) :
    ((heatEulerStep α)^[n] Q).Monic ∧
      ((heatEulerStep α)^[n] Q).natDegree = Q.natDegree ∧
      ((heatEulerStep α)^[n] Q).Splits := by
  induction n generalizing Q with
  | zero => exact ⟨hQm, rfl, hQs⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    let γ := Real.sqrt α
    have hγ : γ ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
    have h1 := splits_sub_C_mul_derivative (neg_ne_zero.mpr hγ) hQm hQs
    have h2 := splits_sub_C_mul_derivative hγ h1.1 h1.2.2
    have heq : (Q - C (-γ) * Polynomial.derivative Q) -
        C γ * Polynomial.derivative (Q - C (-γ) * Polynomial.derivative Q) =
        heatEulerStep α Q := by
      unfold heatEulerStep
      rw [Polynomial.derivative_sub, Polynomial.derivative_C_mul, map_neg]
      calc Q - (-C γ) * Polynomial.derivative Q -
            C γ *
              (Polynomial.derivative Q - (-C γ) * Polynomial.derivative (Polynomial.derivative Q))
          = Q - (C γ * C γ) * Polynomial.derivative (Polynomial.derivative Q) := by ring
        _ = Q - C α * Polynomial.derivative (Polynomial.derivative Q) := by
            rw [← map_mul, Real.mul_self_sqrt hα.le]
    rw [heq] at h2
    obtain ⟨hm', hd', hs'⟩ := ih h2.1 h2.2.2
    exact ⟨hm', hd'.trans (h2.2.1.trans h1.2.1), hs'⟩

private lemma heatEulerStep_iterate_eq_sum (α : ℝ) (n : ℕ) (P : ℝ[X]) :
    (heatEulerStep α)^[n] P =
      ∑ j ∈ Finset.range (n + 1),
        C ((n.choose j : ℝ) * (-α) ^ j) * (Polynomial.derivative^[2 * j] P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold heatEulerStep
    have hder : Polynomial.derivative (Polynomial.derivative
        (∑ j ∈ Finset.range (n + 1),
          C ((n.choose j : ℝ) * (-α) ^ j) * (Polynomial.derivative^[2 * j] P))) =
        ∑ j ∈ Finset.range (n + 1),
          C ((n.choose j : ℝ) * (-α) ^ j) * (Polynomial.derivative^[2 * (j + 1)] P) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.derivative_C_mul, Polynomial.derivative_C_mul, Nat.mul_succ]
      change C _ * (Polynomial.derivative^[2] (Polynomial.derivative^[2 * j] P)) = _
      rw [← Function.iterate_add_apply, Nat.add_comm]
    rw [hder, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    conv_rhs => arg 1; rw [Finset.sum_range_succ]
    conv_lhs => arg 1; rw [Finset.sum_range_succ']
    conv_lhs => arg 2; rw [Finset.sum_range_succ]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one, map_one, one_mul,
      Nat.mul_zero, Function.iterate_zero_apply, Nat.choose_self]
    have hmid : ∑ k ∈ Finset.range n,
        C ((n.choose (k + 1) : ℝ) * (-α) ^ (k + 1)) * (Polynomial.derivative^[2 * (k + 1)] P) -
        ∑ k ∈ Finset.range n,
          C α * (C ((n.choose k : ℝ) * (-α) ^ k) * (Polynomial.derivative^[2 * (k + 1)] P)) =
        ∑ k ∈ Finset.range n,
          C (((n + 1).choose (k + 1) : ℝ) * (-α) ^ (k + 1)) *
            (Polynomial.derivative^[2 * (k + 1)] P) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.cast_add, ← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
      congr 2
      rw [pow_succ]
      ring
    have hlast : -(C α * (C ((-α) ^ n) * (Polynomial.derivative^[2 * (n + 1)] P))) =
        C ((-α) ^ (n + 1)) * (Polynomial.derivative^[2 * (n + 1)] P) := by
      rw [← mul_assoc, ← map_mul, ← neg_mul, ← map_neg, pow_succ]
      congr 2
      ring
    calc (∑ k ∈ Finset.range n,
            C ((n.choose (k + 1) : ℝ) * (-α) ^ (k + 1)) *
              (Polynomial.derivative^[2 * (k + 1)] P) + P) -
          (∑ x ∈ Finset.range n,
              C α * (C ((n.choose x : ℝ) * (-α) ^ x) *
                (Polynomial.derivative^[2 * (x + 1)] P)) +
            C α * (C ((-α) ^ n) * (Polynomial.derivative^[2 * (n + 1)] P)))
        = (∑ k ∈ Finset.range n,
              C ((n.choose (k + 1) : ℝ) * (-α) ^ (k + 1)) *
                (Polynomial.derivative^[2 * (k + 1)] P) -
            ∑ x ∈ Finset.range n,
              C α * (C ((n.choose x : ℝ) * (-α) ^ x) *
                (Polynomial.derivative^[2 * (x + 1)] P))) +
          (-(C α * (C ((-α) ^ n) * (Polynomial.derivative^[2 * (n + 1)] P)))) + P := by abel
      _ = _ := by rw [hmid, hlast]

private lemma tendsto_choose_div_pow (j : ℕ) :
    Tendsto (fun m : ℕ ↦ ((m + 1).choose j : ℝ) / ((m + 1 : ℝ) ^ j))
      atTop (𝓝 (1 / (j.factorial : ℝ))) := by
  have hev : ∀ᶠ m : ℕ in atTop,
      ((m + 1).choose j : ℝ) / ((m + 1 : ℝ) ^ j) =
        (1 / (j.factorial : ℝ)) * ∏ r ∈ Finset.range j, (1 - (r : ℝ) / (m + 1 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop j] with m hm
    have hdesc : (((m + 1).descFactorial j : ℕ) : ℝ) =
        (j.factorial : ℝ) * ((m + 1).choose j : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose (m + 1) j
    have hprod : (((m + 1).descFactorial j : ℕ) : ℝ) =
        ∏ r ∈ Finset.range j, ((m + 1 : ℝ) - (r : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      rw [Finset.mem_range] at hr
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hm0 : (m + 1 : ℝ) ≠ 0 := by positivity
    have hj0 : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
    have hdiv : (∏ r ∈ Finset.range j, (1 - (r : ℝ) / (m + 1 : ℝ))) * (m + 1 : ℝ) ^ j =
        ∏ r ∈ Finset.range j, ((m + 1 : ℝ) - (r : ℝ)) := by
      have hp : (m + 1 : ℝ) ^ j = ∏ _r ∈ Finset.range j, (m + 1 : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hp, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ ↦ by field_simp
    field_simp at hdiv ⊢
    linarith [hdesc, hprod, hdiv]
  rw [tendsto_congr' hev]
  have hprod_lim : Tendsto (fun m : ℕ ↦ ∏ r ∈ Finset.range j, (1 - (r : ℝ) / (m + 1 : ℝ)))
      atTop (𝓝 (∏ _r ∈ Finset.range j, (1 : ℝ))) := by
    refine tendsto_finsetProd _ fun r _ ↦ ?_
    simpa using tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop
        ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds))
  rw [Finset.prod_const_one] at hprod_lim
  simpa using tendsto_const_nhds.mul hprod_lim

/-- Root-continuity compactness for monic real-rooted polynomials: if a sequence of degree-$d$
monic real-rooted polynomials converges coefficient-wise to a degree-$d$ monic polynomial $R$, then
$R$ factors into linear factors whose roots are limits along a subsequence. -/
theorem exists_roots_tendsto_of_tendsto_monic_splits {d : ℕ} {Q : ℕ → ℝ[X]} {R : ℝ[X]}
    (hQm : ∀ n, (Q n).Monic) (hQd : ∀ n, (Q n).natDegree = d) (hQs : ∀ n, (Q n).Splits)
    (hRm : R.Monic) (hRd : R.natDegree = d)
    (hc : ∀ k < d, Tendsto (fun n ↦ (Q n).coeff k) atTop (𝓝 (R.coeff k))) :
    ∃ (w : Fin d → ℝ) (z : ℕ → Fin d → ℝ) (ψ : ℕ → ℕ),
      StrictMono ψ ∧ (∀ n i, (Q (ψ n)).eval (z n i) = 0) ∧
        (∀ i, Tendsto (fun n ↦ z n i) atTop (𝓝 (w i))) ∧
        R = ∏ i : Fin d, (X - C (w i)) := by
  have hrep : ∀ n, ∃ z : Fin d → ℝ,
      Q n = ∏ i : Fin d, (X - C (z i)) ∧ ∀ i, (Q n).eval (z i) = 0 := by
    intro n
    obtain ⟨L, hL⟩ := Quot.exists_rep (Q n).roots
    have hlen : L.length = d := by
      have hcL : (Q n).roots.card = L.length := by rw [← hL]; rfl
      rw [← hcL, Polynomial.splits_iff_card_roots.mp (hQs n), hQd n]
    refine ⟨fun i ↦ L[i.val]'(by omega), ?_, ?_⟩
    · have hprod := Polynomial.prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hQm n)
        (Polynomial.splits_iff_card_roots.mp (hQs n))
      rw [← hprod, ← hL]
      change (L.map (fun a ↦ X - C a)).prod = _
      have hofFn : L.map (fun a ↦ X - C a) =
          List.ofFn (fun i : Fin d ↦ X - C (L[i.val]'(by omega))) := by
        apply List.ext_getElem
        · simp [hlen]
        · intro i _ _; simp
      rw [hofFn, List.prod_ofFn]
    · intro i
      have hmem : L[i.val]'(by omega) ∈ (Q n).roots := by rw [← hL]; exact List.getElem_mem _
      exact (Polynomial.mem_roots (hQm n).ne_zero).mp hmem
  choose z hz_prod hz_root using hrep
  let M : ℝ := 2 + ∑ k ∈ Finset.range d, |R.coeff k|
  have hlim_bnd : Tendsto (fun n ↦ 1 + ∑ k ∈ Finset.range d, |(Q n).coeff k|)
      atTop (𝓝 (1 + ∑ k ∈ Finset.range d, |R.coeff k|)) :=
    tendsto_const_nhds.add
      (tendsto_finsetSum _ fun k hk ↦ (hc k (Finset.mem_range.mp hk)).abs)
  have hltM : 1 + ∑ k ∈ Finset.range d, |R.coeff k| < M := by dsimp [M]; linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hlim_bnd.eventually (gt_mem_nhds hltM))
  let K : Set (Fin d → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (-M) M
  have hK : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hz_mem : ∀ n, z (n + N₀) ∈ K := fun n i _ ↦ by
    have h1 := monic_abs_root_le_bound (hQm (n + N₀)) (hz_root (n + N₀) i)
    rw [hQd (n + N₀)] at h1
    exact abs_le.mp (h1.trans (hN₀ (n + N₀) (by omega)).le)
  obtain ⟨w, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hz_mem
  let ψ : ℕ → ℕ := fun n ↦ φ n + N₀
  have hψ : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ hab) N₀
  have hzi : ∀ i : Fin d, Tendsto (fun n ↦ z (ψ n) i) atTop (𝓝 (w i)) :=
    fun i ↦ (continuous_apply i).continuousAt.tendsto.comp hlim
  refine ⟨w, fun n ↦ z (ψ n), ψ, hψ, fun n i ↦ hz_root (ψ n) i, hzi, ?_⟩
  apply Polynomial.funext
  intro x
  have h1 : Tendsto (fun n ↦ (Q (ψ n)).eval x) atTop (𝓝 (R.eval x)) := by
    have hevQ : ∀ n, (Q (ψ n)).eval x =
        x ^ d + ∑ k ∈ Finset.range d, (Q (ψ n)).coeff k * x ^ k := fun n ↦ by
      rw [Polynomial.eval_eq_sum_range, hQd (ψ n), Finset.sum_range_succ, add_comm,
        ← hQd (ψ n), (hQm (ψ n)).coeff_natDegree, one_mul, hQd (ψ n)]
    have hevR : R.eval x = x ^ d + ∑ k ∈ Finset.range d, R.coeff k * x ^ k := by
      rw [Polynomial.eval_eq_sum_range, hRd, Finset.sum_range_succ, add_comm,
        ← hRd, hRm.coeff_natDegree, one_mul, hRd]
    simp_rw [hevQ, hevR]
    refine tendsto_const_nhds.add (tendsto_finsetSum _ fun k hk ↦ ?_)
    exact ((hc k (Finset.mem_range.mp hk)).comp hψ.tendsto_atTop).mul tendsto_const_nhds
  have h2 : Tendsto (fun n ↦ (Q (ψ n)).eval x) atTop
      (𝓝 ((∏ i : Fin d, (X - C (w i))).eval x)) := by
    have hevP : ∀ n, (Q (ψ n)).eval x = ∏ i : Fin d, (x - z (ψ n) i) := fun n ↦ by
      rw [hz_prod (ψ n), Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    have hevW : (∏ i : Fin d, (X - C (w i))).eval x = ∏ i : Fin d, (x - w i) := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_congr rfl fun i _ ↦ by simp
    simp_rw [hevP, hevW]
    exact tendsto_finsetProd _ fun i _ ↦ tendsto_const_nhds.sub (hzi i)
  exact tendsto_nhds_unique h1 h2

private lemma coeff_heatEulerStep_tendsto (s : ℝ) (Q₀ : ℝ[X]) (k : ℕ) :
    Tendsto
      (fun m : ℕ ↦ ((heatEulerStep (s / (2 * (m + 1 : ℝ))))^[m + 1] Q₀).coeff k)
      atTop (𝓝 ((heatPolyOp (-s) Q₀).coeff k)) := by
  let d := Q₀.natDegree
  have hev : ∀ᶠ m : ℕ in atTop,
      ((heatEulerStep (s / (2 * (m + 1 : ℝ))))^[m + 1] Q₀).coeff k =
        ∑ j ∈ Finset.range (d + 1),
          (((m + 1).choose j : ℝ) / ((m + 1 : ℝ) ^ j)) *
            ((-s / 2) ^ j * (Polynomial.derivative^[2 * j] Q₀).coeff k) := by
    filter_upwards [Filter.eventually_ge_atTop d] with m hm
    rw [heatEulerStep_iterate_eq_sum]
    have hsub : ∑ j ∈ Finset.range (d + 1),
        C (((m + 1).choose j : ℝ) * (-(s / (2 * (m + 1 : ℝ)))) ^ j) *
          (Polynomial.derivative^[2 * j] Q₀) =
        ∑ j ∈ Finset.range (m + 2),
          C (((m + 1).choose j : ℝ) * (-(s / (2 * (m + 1 : ℝ)))) ^ j) *
            (Polynomial.derivative^[2 * j] Q₀) := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hjd
      rw [Finset.mem_range] at hjd
      rw [iterate_derivative_eq_zero_of_natDegree_lt (by omega), mul_zero]
    rw [← hsub, Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.coeff_C_mul]
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    have hpow : (-(s / (2 * (m + 1 : ℝ)))) ^ j = ((-s / 2) ^ j) / ((m + 1 : ℝ) ^ j) := by
      rw [← div_pow]
      congr 1
      field_simp
    rw [hpow]
    ring
  rw [tendsto_congr' hev, heatPolyOp_def, Polynomial.finsetSum_coeff]
  refine tendsto_finsetSum _ fun j _ ↦ ?_
  rw [Polynomial.coeff_C_mul]
  have hlim := (tendsto_choose_div_pow j).mul
    (tendsto_const_nhds (x := (-s / 2) ^ j * (Polynomial.derivative^[2 * j] Q₀).coeff k))
  convert hlim using 2
  ring

/-- Backward-heat preservation of real-rootedness: for $s \ge 0$, if $P \in \mathbb{R}[X]$ splits
over $\mathbb{R}$, then $\mathcal{T}_{-s}(P)$ also splits over $\mathbb{R}$. -/
theorem splits_heatPolyOp_neg {s : ℝ} (hs : 0 ≤ s) {P : ℝ[X]} (hP : P.Splits) :
    (heatPolyOp (-s) P).Splits := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · simpa using hP
  · by_cases hP0 : P = 0
    · rw [hP0, map_zero]
      exact Polynomial.Splits.zero
    · have hlead : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP0
      let Q₀ := C P.leadingCoeff⁻¹ * P
      have hQ0m : Q₀.Monic := by
        rw [Polynomial.Monic.def, Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C,
          inv_mul_cancel₀ hlead]
      have hQ0s : Q₀.Splits := Polynomial.Splits.mul (Polynomial.Splits.C _) hP
      have hPQ : P = C P.leadingCoeff * Q₀ := by
        rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hlead, map_one, one_mul]
      have hlin : heatPolyOp (-s) P = C P.leadingCoeff * heatPolyOp (-s) Q₀ := by
        conv_lhs => rw [hPQ, ← Polynomial.smul_eq_C_mul]
        rw [LinearMap.map_smul, Polynomial.smul_eq_C_mul]
      rw [hlin]
      refine Polynomial.Splits.mul (Polynomial.Splits.C _) ?_
      let Q : ℕ → ℝ[X] := fun m ↦ (heatEulerStep (s / (2 * (m + 1 : ℝ))))^[m + 1] Q₀
      have hQprop : ∀ m, (Q m).Monic ∧ (Q m).natDegree = Q₀.natDegree ∧ (Q m).Splits :=
        fun m ↦ heatEulerStep_iterate_monic_splits (by positivity) (m + 1) hQ0m hQ0s
      obtain ⟨w, _, _, _, _, _, hReq⟩ := exists_roots_tendsto_of_tendsto_monic_splits
        (fun m ↦ (hQprop m).1) (fun m ↦ (hQprop m).2.1) (fun m ↦ (hQprop m).2.2)
        (Monic.heatPolyOp hQ0m (-s)) (natDegree_heatPolyOp (-s) Q₀)
        (fun k _ ↦ coeff_heatEulerStep_tendsto s Q₀ k)
      rw [hReq]
      exact Polynomial.Splits.prod fun i _ ↦ Polynomial.Splits.X_sub_C (w i)

/-- Sharpness of the backward-heat sign: for $s > 0$, $\mathcal{T}_s(X^2) = X^2 + s$ does not split
over $\mathbb{R}$, even though $X^2$ splits over $\mathbb{R}$. -/
theorem not_splits_heatPolyOp_pos_X_sq {s : ℝ} (hs : 0 < s) :
    ¬ (heatPolyOp s (X ^ 2)).Splits := by
  rw [heatPolyOp_X_sq, Polynomial.splits_iff_card_roots]
  have hdeg : (X ^ 2 + C s).natDegree = 2 := by
    rw [Polynomial.natDegree_add_C, Polynomial.natDegree_X_pow]
  rw [hdeg]
  intro hcard
  have hne : (X ^ 2 + C s).roots ≠ 0 := fun h0 ↦ by rw [h0] at hcard; simp at hcard
  obtain ⟨r, hr⟩ := Multiset.exists_mem_of_ne_zero hne
  have hne0 : (X ^ 2 + C s : ℝ[X]) ≠ 0 := fun h0 ↦ by rw [h0] at hdeg; simp at hdeg
  have hev := (Polynomial.mem_roots hne0).mp hr
  rw [Polynomial.IsRoot.def, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_C] at hev
  nlinarith [sq_nonneg r]

/-- Explicit simple-root splitting witness for backward heat on a double root: for $s > 0$ and any
$a \in \mathbb{R}$, $\mathcal{T}_{-s}((X - a)^2)$ has roots $\{a - \sqrt{s},\, a + \sqrt{s}\}$,
which are distinct and hence simple. -/
theorem roots_heatPolyOp_neg_X_sub_C_sq {s : ℝ} (hs : 0 < s) (a : ℝ) :
    (heatPolyOp (-s) ((X - C a) ^ 2)).roots = {a - Real.sqrt s, a + Real.sqrt s} := by
  have hfac : heatPolyOp (-s) ((X - C a) ^ 2) =
      (X - C (a - Real.sqrt s)) * (X - C (a + Real.sqrt s)) := by
    rw [heatPolyOp_neg_X_sub_C_sq, map_sub, map_add]
    have hsq : C (Real.sqrt s) ^ 2 = C s := by rw [← map_pow, Real.sq_sqrt hs.le]
    calc (X - C a) ^ 2 - C s = (X - C a) ^ 2 - C (Real.sqrt s) ^ 2 := by rw [hsq]
      _ = (X - (C a - C (Real.sqrt s))) * (X - (C a + C (Real.sqrt s))) := by ring
  rw [hfac, Polynomial.roots_mul
    (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) (Polynomial.X_sub_C_ne_zero _)),
    Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
  rfl

end KineticTransport
