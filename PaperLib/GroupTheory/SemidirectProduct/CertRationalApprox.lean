/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import PaperLib.GroupTheory.SemidirectProduct.CompanionCert

import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import PaperLib.Algebra.Polynomial.CoeffNorm

/-!
# Rational Approximation Helpers for Companion Certificate Completeness

This module provides the rational-approximation lemmas used in the completeness proof of
`CompanionCert`: existence of valid `LogEntryCert` enclosures near nonzero root evaluations,
existence of valid `InvCert` nonsingularity witnesses for invertible real regulator matrices, and
existence of valid `FactorCert` root-isolation certificates for monic squarefree integer factors.

## Main Results

- `exists_logEntry_near`: builds a valid `LogEntryCert` approximating `log ‖u(z)‖` to arbitrary
  accuracy.
- `exists_invCert`: builds a valid `InvCert` for any nonsingular real matrix `M`.
- `exists_factorCert`: builds a valid `FactorCert` isolating all real and complex roots of a monic
  polynomial factor.

## References

- G. Levitt and V. Metaftsis, *Rank of mapping tori and companion matrices*,
  Enseign. Math. (2) **58** (2012), no. 1–2, 189–203. DOI: `10.4171/LEM/58-1-9`.
-/

public section

namespace PaperLib.FreeByCyclic

open scoped _root_.Polynomial _root_.Matrix

section RationalApproximation

private def qPairOfRat (q : ℚ) : QPair := (q.num, q.den)

private lemma qValid_qPairOfRat (q : ℚ) : qValid (qPairOfRat q) := q.den_pos

private lemma qVal_qPairOfRat (q : ℚ) : qVal (qPairOfRat q) = (q : ℝ) := by
  simp [qPairOfRat, qVal_def, Rat.cast_def]

private lemma exists_qPair_btwn {a b : ℝ} (hab : a < b) :
    ∃ q : QPair, qValid q ∧ a < qVal q ∧ qVal q < b := by
  obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
  exact ⟨qPairOfRat r, qValid_qPairOfRat r, by rwa [qVal_qPairOfRat], by rwa [qVal_qPairOfRat]⟩

private lemma exists_qPair_near (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : QPair, qValid q ∧ |qVal q - x| < ε := by
  obtain ⟨q, hqv, h1, h2⟩ := exists_qPair_btwn (show x - ε < x + ε by linarith)
  exact ⟨q, hqv, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

private lemma exists_cqPair_near (z : ℂ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : CQPair, cqValid c ∧ ‖cqVal c - z‖ < ε := by
  obtain ⟨rx, hrx_v, hrx⟩ := exists_qPair_near z.re (half_pos hε)
  obtain ⟨ry, hry_v, hry⟩ := exists_qPair_near z.im (half_pos hε)
  refine ⟨(rx, ry), ⟨hrx_v, hry_v⟩, ?_⟩
  have hle : ‖cqVal (rx, ry) - z‖ ≤ |(cqVal (rx, ry) - z).re| + |(cqVal (rx, ry) - z).im| :=
    Complex.norm_le_abs_re_add_abs_im _
  have hre : (cqVal (rx, ry) - z).re = qVal rx - z.re := rfl
  have him : (cqVal (rx, ry) - z).im = qVal ry - z.im := rfl
  rw [hre, him] at hle
  linarith

/-- Rational approximation of a valid `LogEntryCert` near a nonzero evaluation point `z`. -/
theorem exists_logEntry_near (u : PolyList) {R : ℕ} (hR : 1 ≤ R) {z : ℂ}
    (hzR : ‖z‖ ≤ (R : ℝ) - 1)
    (hz_ne : Polynomial.eval z ((toPoly u).map (Int.castRingHom ℂ)) ≠ 0)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ (c : CQPair) (δ : QPair),
      cqValid c → qValid δ → 0 < qVal δ → qVal δ ≤ 1 → qVal δ < δ₀ → ‖z - cqVal c‖ < qVal δ →
      ∃ le : LogEntryCert,
        qValid le.2.1.1 ∧ qValid le.2.1.2 ∧
        |qVal le.2.1.1 - Real.log ‖Polynomial.eval z ((toPoly u).map (Int.castRingHom ℂ))‖| < η ∧
        |qVal le.2.1.2 - Real.log ‖Polynomial.eval z ((toPoly u).map (Int.castRingHom ℂ))‖| < η ∧
        ∀ L_entry : ℕ, |qVal le.2.1.1| ≤ (L_entry : ℝ) → |qVal le.2.1.2| ≤ (L_entry : ℝ) →
          LogEntryValid u c δ R L_entry le := by
  set uℂ := (toPoly u).map (Int.castRingHom ℂ)
  set val := ‖Polynomial.eval z uℂ‖
  have hval_pos : 0 < val := norm_pos_iff.mpr hz_ne
  set L_true := Real.log val
  obtain ⟨lLo, hlLo_v, hlLo_gt, hlLo_lt⟩ := exists_qPair_btwn (show L_true - η < L_true by linarith)
  obtain ⟨lHi, hlHi_v, hlHi_gt, hlHi_lt⟩ := exists_qPair_btwn (show L_true < L_true + η by linarith)
  have hexp_lo : Real.exp (qVal lLo) < val := by
    rw [← Real.exp_log hval_pos]
    exact Real.exp_lt_exp.mpr hlLo_lt
  have hexp_hi : val < Real.exp (qVal lHi) := by
    rw [← Real.exp_log hval_pos]
    exact Real.exp_lt_exp.mpr hlHi_gt
  obtain ⟨rLo, hrLo_v, hrLo_gt, hrLo_lt⟩ := exists_qPair_btwn hexp_lo
  obtain ⟨rHi, hrHi_v, hrHi_gt, hrHi_lt⟩ := exists_qPair_btwn hexp_hi
  have hrLo_pos : 0 < qVal rLo := (Real.exp_pos _).trans hrLo_gt
  -- Choose N ≥ 1 large enough for both exponential approximations
  have ht1 : Filter.Tendsto (fun N : ℕ ↦ (1 + (-qVal lLo) / (N : ℝ)) ^ N)
      Filter.atTop (nhds (Real.exp (-qVal lLo))) :=
    Real.tendsto_one_add_div_pow_exp (-qVal lLo)
  have ht2 : Filter.Tendsto (fun N : ℕ ↦ (1 + qVal lHi / (N : ℝ)) ^ N)
      Filter.atTop (nhds (Real.exp (qVal lHi))) :=
    Real.tendsto_one_add_div_pow_exp (qVal lHi)
  have hprod_gt : 1 < qVal rLo * Real.exp (-qVal lLo) := by
    have hmul := mul_lt_mul_of_pos_right hrLo_gt (Real.exp_pos (-qVal lLo))
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop, 1 < qVal rLo * (1 + (-qVal lLo) / (N : ℝ)) ^ N := by
    have h := ht1.const_mul (qVal rLo)
    exact (h.eventually (Ioi_mem_nhds hprod_gt))
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop, qVal rHi < (1 + qVal lHi / (N : ℝ)) ^ N :=
    ht2.eventually (Ioi_mem_nhds hrHi_lt)
  have hev3 : ∀ᶠ N : ℕ in Filter.atTop, 1 ≤ N ∧ |qVal lLo| < (N : ℝ) ∧ |qVal lHi| < (N : ℝ) := by
    refine Filter.eventually_atTop.mpr ⟨max 1 (Nat.floor (max |qVal lLo| |qVal lHi|) + 1), ?_⟩
    intro N hN
    refine ⟨le_trans (le_max_left _ _) hN, ?_, ?_⟩
    · have h1 : (Nat.floor (max |qVal lLo| |qVal lHi|) + 1 : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hN
      have h2 := Nat.lt_floor_add_one (max |qVal lLo| |qVal lHi|)
      linarith [le_max_left |qVal lLo| |qVal lHi|]
    · have h1 : (Nat.floor (max |qVal lLo| |qVal lHi|) + 1 : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast le_trans (le_max_right _ _) hN
      have h2 := Nat.lt_floor_add_one (max |qVal lLo| |qVal lHi|)
      linarith [le_max_right |qVal lLo| |qVal lHi|]
  obtain ⟨N, hN1, hN2, hN_ge1, hN_lo, hN_hi⟩ :=
    (hev1.and (hev2.and hev3)).exists
  -- Choose δ₀ small enough that 2 * Lip * δ < min (val - rLo) (rHi - val)
  set gap := min (val - qVal rLo) (qVal rHi - val)
  have hgap_pos : 0 < gap := lt_min (by linarith) (by linarith)
  set Lip := (polyLipBoundL u R : ℝ)
  set δ₀ := gap / (2 * (Lip + 1))
  have hδ₀_pos : 0 < δ₀ := div_pos hgap_pos (by positivity)
  refine ⟨δ₀, hδ₀_pos, fun c δ hc hδv hδpos hδle1 hδlt hdist ↦ ?_⟩
  refine ⟨((rLo, rHi), (lLo, lHi), N), hlLo_v, hlHi_v,
    abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩, ?_⟩
  intro L_entry hLe_lo hLe_hi
  have hlip_v : qValid (qMul (qNat (polyLipBoundL u R)) δ) := qValid_qMul (qValid_qNat _) hδv
  have hlip_val : qVal (qMul (qNat (polyLipBoundL u R)) δ) = Lip * qVal δ := by
    rw [qVal_qMul, qVal_qNat]
  have hlip_lt : Lip * qVal δ < gap / 2 := by
    have h1 : Lip * qVal δ ≤ (Lip + 1) * qVal δ := by nlinarith
    have h2 : (Lip + 1) * qVal δ < (Lip + 1) * δ₀ := mul_lt_mul_of_pos_left hδlt (by positivity)
    have h3 : (Lip + 1) * δ₀ = gap / 2 := by
      simp only [δ₀]; field_simp [show (Lip + 1) ≠ 0 by positivity]
    linarith
  have hcR : ‖cqVal c‖ ≤ (R : ℝ) := by
    have hsplit : cqVal c = z - (z - cqVal c) := by ring
    calc ‖cqVal c‖ ≤ ‖z‖ + ‖z - cqVal c‖ := by
          conv_lhs => rw [hsplit]
          exact norm_sub_le _ _
      _ ≤ ((R : ℝ) - 1) + 1 := add_le_add hzR (hdist.le.trans hδle1)
      _ = (R : ℝ) := by ring
  have hzR' : ‖z‖ ≤ (R : ℝ) := by linarith
  have hdiff : |‖Polynomial.eval (cqVal c) uℂ‖ - val| ≤ Lip * qVal δ := by
    calc |‖Polynomial.eval (cqVal c) uℂ‖ - val|
        ≤ ‖Polynomial.eval (cqVal c) uℂ - Polynomial.eval z uℂ‖ := abs_norm_sub_norm_le _ _
      _ ≤ Lip * ‖cqVal c - z‖ := norm_eval_sub_le_lip u hR hcR hzR'
      _ = Lip * ‖z - cqVal c‖ := by rw [norm_sub_rev]
      _ ≤ Lip * qVal δ := mul_le_mul_of_nonneg_left hdist.le (Nat.cast_nonneg _)
  have huc_lo : qVal rLo + Lip * qVal δ ≤ ‖Polynomial.eval (cqVal c) uℂ‖ := by
    have hgap1 : gap ≤ val - qVal rLo := min_le_left _ _
    linarith [(abs_le.mp hdiff).1]
  have huc_hi : ‖Polynomial.eval (cqVal c) uℂ‖ ≤ qVal rHi - Lip * qVal δ := by
    have hgap2 : gap ≤ qVal rHi - val := min_le_right _ _
    linarith [(abs_le.mp hdiff).2]
  have hlip_le_rHi : Lip * qVal δ ≤ qVal rHi := by
    have hgap2 : gap ≤ qVal rHi - val := min_le_right _ _
    linarith
  have hev_v : qValid (cqNormSq (polyEvalCQ u c)) := qValid_cqNormSq (cqValid_polyEvalCQ u hc)
  have hev_val : qVal (cqNormSq (polyEvalCQ u c)) = ‖Polynomial.eval (cqVal c) uℂ‖ ^ 2 := by
    rw [qVal_cqNormSq (cqValid_polyEvalCQ u hc), cqVal_polyEvalCQ u hc]
  have h1v : qValid ((1 : ℤ), (1 : ℕ)) := qValid_qInt 1
  have h1val : qVal ((1 : ℤ), (1 : ℕ)) = 1 := by simp [qVal_def]
  have hlo_sub_v : qValid (qSub (1, 1) (qDivN lLo N)) :=
    qValid_qSub h1v (qValid_qDivN hlLo_v hN_ge1)
  have hhi_add_v : qValid (qAdd (1, 1) (qDivN lHi N)) :=
    qValid_qAdd h1v (qValid_qDivN hlHi_v hN_ge1)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_ge1
  have hsub_pos : 0 < 1 - qVal lLo / (N : ℝ) := by
    have : qVal lLo < (N : ℝ) := (le_abs_self _).trans_lt hN_lo
    rw [sub_pos, div_lt_one hN_pos]; exact this
  have hadd_nn : 0 ≤ 1 + qVal lHi / (N : ℝ) := by
    have : -(N : ℝ) < qVal lHi := by linarith [(abs_lt.mp hN_hi).1]
    have hdiv : -(1 : ℝ) < qVal lHi / (N : ℝ) := by
      rw [lt_div_iff₀ hN_pos]; linarith
    linarith
  refine ⟨hrLo_v, (qLt_iff (qValid_qInt 0) hrLo_v).mpr (by simpa [qVal_qInt] using hrLo_pos),
    hrHi_v, hlLo_v, hlHi_v, hN_ge1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine (qLe_iff (qValid_qMul (qValid_qAdd hrLo_v hlip_v) (qValid_qAdd hrLo_v hlip_v))
      hev_v).mpr ?_
    rw [qVal_qMul, qVal_qAdd hrLo_v hlip_v, hlip_val, hev_val]
    have hnn : 0 ≤ qVal rLo + Lip * qVal δ := by positivity
    nlinarith
  · refine (qLe_iff hlip_v hrHi_v).mpr ?_
    rwa [hlip_val]
  · refine (qLe_iff hev_v
      (qValid_qMul (qValid_qSub hrHi_v hlip_v) (qValid_qSub hrHi_v hlip_v))).mpr ?_
    rw [hev_val, qVal_qMul, qVal_qSub hrHi_v hlip_v, hlip_val]
    nlinarith [norm_nonneg (Polynomial.eval (cqVal c) uℂ)]
  · refine (qLt_iff (qValid_qInt 0) hlo_sub_v).mpr ?_
    rw [qVal_qSub h1v (qValid_qDivN hlLo_v hN_ge1), qVal_qDivN, h1val]
    simpa [qVal_qInt] using hsub_pos
  · refine (qLe_iff (qValid_qInt 1) (qValid_qMul hrLo_v (qValid_qPow hlo_sub_v N))).mpr ?_
    rw [qVal_qMul, qVal_qPow, qVal_qSub h1v (qValid_qDivN hlLo_v hN_ge1), qVal_qDivN, h1val]
    have heq : 1 - qVal lLo / (N : ℝ) = 1 + (-qVal lLo) / (N : ℝ) := by ring
    simp only [qVal_qInt, Int.cast_one, heq]
    exact hN1.le
  · refine (qLe_iff (qValid_qInt 0) hhi_add_v).mpr ?_
    rw [qVal_qAdd h1v (qValid_qDivN hlHi_v hN_ge1), qVal_qDivN, h1val]
    simpa [qVal_qInt] using hadd_nn
  · refine (qLe_iff hrHi_v (qValid_qPow hhi_add_v N)).mpr ?_
    rw [qVal_qPow, qVal_qAdd h1v (qValid_qDivN hlHi_v hN_ge1), qVal_qDivN, h1val]
    exact hN2.le
  · refine (qLe_iff (qValid_qAbs hlLo_v) (qValid_qNat L_entry)).mpr ?_
    rwa [qVal_qAbs, qVal_qNat]
  · refine (qLe_iff (qValid_qAbs hlHi_v) (qValid_qNat L_entry)).mpr ?_
    rwa [qVal_qAbs, qVal_qNat]

private lemma foldl_qAdd_valid' {α : Type*} (l : List α) (f : α → QPair) (init : QPair)
    (hinit : qValid init) (hf : ∀ a ∈ l, qValid (f a)) :
    qValid (l.foldl (fun acc a ↦ qAdd acc (f a)) init) := by
  induction l generalizing init with
  | nil => exact hinit
  | cons x xs ih =>
    exact ih (qAdd init (f x)) (qValid_qAdd hinit (hf x (by simp)))
      (fun a ha ↦ hf a (by simp [ha]))

private lemma foldl_qAdd_val' {α : Type*} (l : List α) (f : α → QPair) (init : QPair)
    (hinit : qValid init) (hf : ∀ a ∈ l, qValid (f a)) :
    qVal (l.foldl (fun acc a ↦ qAdd acc (f a)) init) =
      qVal init + (l.map fun a ↦ qVal (f a)).sum := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (qAdd init (f x)) (qValid_qAdd hinit (hf x (by simp)))
      (fun a ha ↦ hf a (by simp [ha])), qVal_qAdd hinit (hf x (by simp))]
    ring

private lemma list_map_range_sum_real' (r : ℕ) (f : ℕ → ℝ) :
    ((List.range r).map f).sum = ∑ k : Fin r, f k.val := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      ih, Fin.sum_univ_castSucc]
    rfl

/-- Existence of a valid `InvCert` for any nonsingular real matrix `M`. -/
theorem exists_invCert {r : ℕ} (M : _root_.Matrix (Fin r) (Fin r) ℝ) (hdet : M.det ≠ 0) :
    ∃ (η : ℝ) (ic : InvCert), 0 < η ∧
      ∀ logBounds : List (List LogEntryCert),
        (∀ i j : Fin r,
          let defLE : LogEntryCert := (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)
          let le := (logBounds.getD i.val []).getD j.val defLE
          qValid le.2.1.1 ∧ qValid le.2.1.2 ∧
            |qVal le.2.1.1 - M i j| < η ∧ |qVal le.2.1.2 - M i j| < η) →
        InvCertValid r logBounds ic := by
  by_cases hr0 : r = 0
  · subst hr0
    refine ⟨1, (([], []), (1, 1)), zero_lt_one, fun _ _ ↦ ?_⟩
    refine ⟨qValid_qInt 1, (qLt_iff (qValid_qInt 0) (qValid_qInt 1)).mpr (by simp [qVal_qInt]),
      rfl, rfl, by simp, by simp, by simp, by simp, by simp⟩
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr0
  let _ : Nonempty (Fin r) := Fin.pos_iff_nonempty.mp hr_pos
  set Minv : _root_.Matrix (Fin r) (Fin r) ℝ := M⁻¹
  have hMinvM : Minv * M = 1 :=
    _root_.Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  set C : ℝ := 1 + ∑ i : Fin r, ∑ k : Fin r, |Minv i k|
  have hC_ge1 : 1 ≤ C := by
    have hnn : 0 ≤ ∑ i : Fin r, ∑ k : Fin r, |Minv i k| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  have hrowC : ∀ i : Fin r, ∑ k : Fin r, |Minv i k| ≤ C := by
    intro i
    have h1 : ∑ k : Fin r, |Minv i k| ≤ ∑ a : Fin r, ∑ k : Fin r, |Minv a k| :=
      Finset.single_le_sum (f := fun a : Fin r ↦ ∑ k : Fin r, |Minv a k|)
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)
    linarith
  have hr_real : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_pos
  obtain ⟨ε_q, hε_v, hε_pos, hε_lt⟩ :=
    exists_qPair_btwn (show (0 : ℝ) < 1 / (4 * (r : ℝ) * C) by positivity)
  set η : ℝ := min (qVal ε_q / 2) (1 / (2 * (r : ℝ) * C))
  have hη_pos : 0 < η := lt_min (half_pos hε_pos) (by positivity)
  have hη_half : (r : ℝ) * η * C ≤ 1 / 2 := by
    have hle : η ≤ 1 / (2 * (r : ℝ) * C) := min_le_right _ _
    have hpos_rC : 0 < (r : ℝ) * C := by positivity
    calc (r : ℝ) * η * C = ((r : ℝ) * C) * η := by ring
      _ ≤ ((r : ℝ) * C) * (1 / (2 * (r : ℝ) * C)) := mul_le_mul_of_nonneg_left hle hpos_rC.le
      _ = 1 / 2 := by field_simp [hpos_rC.ne']
  have hex_Q : ∀ i j : Fin r, ∃ q : ℚ, |(q : ℝ) - M i j| < η := fun i j ↦ by
    obtain ⟨q, h1, h2⟩ := exists_rat_btwn (show M i j - η < M i j + η by linarith)
    exact ⟨q, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  choose Q_rat hQ_near using hex_Q
  let Q_ratM : _root_.Matrix (Fin r) (Fin r) ℚ := _root_.Matrix.of Q_rat
  let Q_real : _root_.Matrix (Fin r) (Fin r) ℝ := fun i j ↦ (Q_ratM i j : ℝ)
  -- Show Q_real.det ≠ 0 (hence Q_ratM.det ≠ 0) by max-norm contradiction
  have hQ_det_ne : Q_real.det ≠ 0 := by
    intro hdet0
    obtain ⟨x, hx_ne, hQx⟩ := _root_.Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
    obtain ⟨i₀, _, hi₀_max⟩ :=
      Finset.exists_max_image Finset.univ (fun i : Fin r ↦ |x i|) Finset.univ_nonempty
    have hxi₀_pos : 0 < |x i₀| := by
      by_contra hle
      have h0 : |x i₀| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
      apply hx_ne; ext j
      exact abs_eq_zero.mp
        (le_antisymm ((hi₀_max j (Finset.mem_univ j)).trans h0.le) (abs_nonneg _))
    have hx_eq : x = Minv *ᵥ ((M - Q_real) *ᵥ x) := by
      rw [_root_.Matrix.sub_mulVec, hQx, sub_zero, _root_.Matrix.mulVec_mulVec, hMinvM,
        _root_.Matrix.one_mulVec]
    have hbound : |x i₀| ≤ ((r : ℝ) * η * C) * |x i₀| := by
      conv_lhs => rw [hx_eq]
      rw [_root_.Matrix.mulVec, dotProduct]
      calc |∑ k : Fin r, Minv i₀ k * ((M - Q_real) *ᵥ x) k|
          ≤ ∑ k : Fin r, |Minv i₀ k| * |((M - Q_real) *ᵥ x) k| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
            exact Finset.sum_congr rfl fun k _ ↦ abs_mul _ _
        _ ≤ ∑ k : Fin r, |Minv i₀ k| * ((r : ℝ) * η * |x i₀|) := by
            refine Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
            rw [_root_.Matrix.mulVec, dotProduct]
            calc |∑ j : Fin r, (M k j - Q_real k j) * x j|
                ≤ ∑ j : Fin r, |M k j - Q_real k j| * |x j| := by
                  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                  exact Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
              _ ≤ ∑ _j : Fin r, η * |x i₀| := by
                  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul ?_ (hi₀_max j (Finset.mem_univ j))
                    (abs_nonneg _) hη_pos.le
                  rw [abs_sub_comm]; exact (hQ_near k j).le
              _ = (r : ℝ) * η * |x i₀| := by simp [Finset.sum_const, mul_assoc]
        _ = (∑ k : Fin r, |Minv i₀ k|) * ((r : ℝ) * η * |x i₀|) := by rw [← Finset.sum_mul]
        _ ≤ C * ((r : ℝ) * η * |x i₀|) :=
            mul_le_mul_of_nonneg_right (hrowC i₀) (by positivity)
        _ = ((r : ℝ) * η * C) * |x i₀| := by ring
    nlinarith
  have hQ_rat_det_ne : Q_ratM.det ≠ 0 := by
    intro h0
    apply hQ_det_ne
    have hmap : Q_real = (Rat.castHom ℝ).mapMatrix Q_ratM := by ext i j; rfl
    rw [hmap, ← RingHom.map_det, h0, map_zero]
  let Qi_rat : _root_.Matrix (Fin r) (Fin r) ℚ := Q_ratM⁻¹
  have hQiQ_rat : Qi_rat * Q_ratM = 1 :=
    _root_.Matrix.nonsing_inv_mul Q_ratM (isUnit_iff_ne_zero.mpr hQ_rat_det_ne)
  have hQQi_rat : Q_ratM * Qi_rat = 1 :=
    _root_.Matrix.mul_nonsing_inv Q_ratM (isUnit_iff_ne_zero.mpr hQ_rat_det_ne)
  let Qi_real : _root_.Matrix (Fin r) (Fin r) ℝ := fun i j ↦ (Qi_rat i j : ℝ)
  have hQiQ_real : Qi_real * Q_real = 1 := by
    have h1 : Qi_real = Qi_rat.map (Rat.castHom ℝ) := by ext i j; rfl
    have h2 : Q_real = Q_ratM.map (Rat.castHom ℝ) := by ext i j; rfl
    rw [h1, h2, ← _root_.Matrix.map_mul, hQiQ_rat, _root_.Matrix.map_one _ (map_zero _) (map_one _)]
  have hQQi_real : Q_real * Qi_real = 1 := by
    have h1 : Qi_real = Qi_rat.map (Rat.castHom ℝ) := by ext i j; rfl
    have h2 : Q_real = Q_ratM.map (Rat.castHom ℝ) := by ext i j; rfl
    rw [h1, h2, ← _root_.Matrix.map_mul, hQQi_rat, _root_.Matrix.map_one _ (map_zero _) (map_one _)]
  -- Bound row ℓ¹ norms of Qi_real by 2 * C using Qi_real = Minv + Minv * (M - Q_real) * Qi_real
  have hQi_eq : Qi_real = Minv + Minv * (M - Q_real) * Qi_real := by
    calc Qi_real = 1 * Qi_real := (one_mul _).symm
      _ = (Minv * M) * Qi_real := by rw [hMinvM]
      _ = Minv * (Q_real + (M - Q_real)) * Qi_real := by rw [add_sub_cancel]
      _ = Minv * Q_real * Qi_real + Minv * (M - Q_real) * Qi_real := by
          rw [mul_add, add_mul]
      _ = Minv * (Q_real * Qi_real) + Minv * (M - Q_real) * Qi_real := by rw [mul_assoc]
      _ = Minv + Minv * (M - Q_real) * Qi_real := by rw [hQQi_real, mul_one]
  obtain ⟨i_max, _, hi_max⟩ :=
    Finset.exists_max_image Finset.univ (fun i : Fin r ↦ ∑ k : Fin r, |Qi_real i k|)
      Finset.univ_nonempty
  set S : ℝ := ∑ k : Fin r, |Qi_real i_max k|
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hS_le : S ≤ C + (1 / 2 : ℝ) * S := by
    have hterm : ∀ k : Fin r,
        |Qi_real i_max k| ≤ |Minv i_max k| +
          ∑ a : Fin r, |Minv i_max a| * ∑ b : Fin r, η * |Qi_real b k| := by
      intro k
      have heq := congrFun (congrFun hQi_eq i_max) k
      rw [_root_.Matrix.add_apply, _root_.Matrix.mul_apply] at heq
      rw [heq]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      have hmul_app : (Minv * (M - Q_real) * Qi_real) i_max k =
          ∑ a : Fin r, Minv i_max a * ∑ b : Fin r, (M a b - Q_real a b) * Qi_real b k := by
        rw [mul_assoc, _root_.Matrix.mul_apply]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [_root_.Matrix.mul_apply]
        simp only [_root_.Matrix.sub_apply]
      rw [← _root_.Matrix.mul_apply, hmul_app]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ ↦ ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (by rw [abs_sub_comm]; exact (hQ_near a b).le) (abs_nonneg _)
    calc S ≤ ∑ k : Fin r, (|Minv i_max k| +
            ∑ a : Fin r, |Minv i_max a| * ∑ b : Fin r, η * |Qi_real b k|) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = (∑ k : Fin r, |Minv i_max k|) +
            ∑ a : Fin r, |Minv i_max a| * ∑ b : Fin r, η * ∑ k : Fin r, |Qi_real b k| := by
          rw [Finset.sum_add_distrib]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          rw [← Finset.mul_sum]
      _ ≤ C + ∑ a : Fin r, |Minv i_max a| * ∑ _b : Fin r, η * S := by
          refine add_le_add (hrowC i_max) (Finset.sum_le_sum fun a _ ↦
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ ↦
              mul_le_mul_of_nonneg_left (hi_max b (Finset.mem_univ b)) hη_pos.le) (abs_nonneg _))
      _ = C + (∑ a : Fin r, |Minv i_max a|) * ((r : ℝ) * η * S) := by
          simp [Finset.sum_const, ← Finset.sum_mul, mul_assoc]
      _ ≤ C + C * ((r : ℝ) * η * S) := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_right (hrowC i_max) (by positivity))
      _ = C + ((r : ℝ) * η * C) * S := by ring
      _ ≤ C + (1 / 2 : ℝ) * S :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hη_half hS_nn)
  have hS_bound : S ≤ 2 * C := by linarith
  -- Encode Q_ratM and Qi_rat as List (List QPair)
  let Ql : List (List QPair) :=
    List.ofFn fun i : Fin r ↦ List.ofFn fun j : Fin r ↦ qPairOfRat (Q_ratM i j)
  let Qil : List (List QPair) :=
    List.ofFn fun i : Fin r ↦ List.ofFn fun j : Fin r ↦ qPairOfRat (Qi_rat i j)
  have hQl_get : ∀ i j : Fin r, (Ql.getD i.val []).getD j.val (0, 1) = qPairOfRat (Q_ratM i j) := by
    intro i j
    simp only [Ql, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt, ↓reduceDIte,
      Option.getD_some]
  have hQil_get : ∀ i j : Fin r, (Qil.getD i.val []).getD j.val (0, 1) =
      qPairOfRat (Qi_rat i j) := by
    intro i j
    simp only [Qil, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.isLt, j.isLt, ↓reduceDIte,
      Option.getD_some]
  refine ⟨η, ((Ql, Qil), ε_q), hη_pos, fun logBounds hlb ↦ ?_⟩
  refine ⟨hε_v, (qLt_iff (qValid_qInt 0) hε_v).mpr (by simpa [qVal_qInt] using hε_pos),
    by simp [Ql], by simp [Qil], ?_, ?_, ?_, ?_, ?_⟩
  · intro row hrow
    rcases List.mem_ofFn.mp hrow with ⟨i, rfl⟩
    refine ⟨by simp, fun x hx ↦ ?_⟩
    rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
    exact qValid_qPairOfRat _
  · intro row hrow
    rcases List.mem_ofFn.mp hrow with ⟨i, rfl⟩
    refine ⟨by simp, fun x hx ↦ ?_⟩
    rcases List.mem_ofFn.mp hx with ⟨j, rfl⟩
    exact qValid_qPairOfRat _
  · intro i hi j hj
    have hi' : i < r := List.mem_range.mp hi
    have hj' : j < r := List.mem_range.mp hj
    let fi : Fin r := ⟨i, hi'⟩
    let fj : Fin r := ⟨j, hj'⟩
    have hval_v : qValid (qMatMulEntry Qil Ql r i j) :=
      foldl_qAdd_valid' _ _ (0, 1) (qValid_qInt 0) fun k hk ↦ by
        have hk' : k < r := List.mem_range.mp hk
        rw [hQil_get fi ⟨k, hk'⟩, hQl_get ⟨k, hk'⟩ fj]
        exact qValid_qMul (qValid_qPairOfRat _) (qValid_qPairOfRat _)
    refine (qEq_iff hval_v (by split_ifs <;> exact qValid_qInt _)).mpr ?_
    rw [qMatMulEntry_def, foldl_qAdd_val' _ _ (0, 1) (qValid_qInt 0) (fun k hk ↦ by
      have hk' : k < r := List.mem_range.mp hk
      rw [hQil_get fi ⟨k, hk'⟩, hQl_get ⟨k, hk'⟩ fj]
      exact qValid_qMul (qValid_qPairOfRat _) (qValid_qPairOfRat _))]
    have h0 : qVal ((0 : ℤ), (1 : ℕ)) = 0 := by simp [qVal_def]
    rw [h0, zero_add, list_map_range_sum_real']
    have hsum : ∑ k : Fin r,
        qVal (qMul ((Qil.getD i []).getD k.val (0, 1)) ((Ql.getD k.val []).getD j (0, 1))) =
        (Qi_real * Q_real) fi fj := by
      rw [_root_.Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hQil_get fi k, hQl_get k fj, qVal_qMul, qVal_qPairOfRat, qVal_qPairOfRat]
    rw [hsum, hQiQ_real, _root_.Matrix.one_apply]
    by_cases hij : i = j
    · subst hij
      simp [fi, fj, qVal_def]
    · have hne : fi ≠ fj := fun h ↦ hij (congrArg Fin.val h)
      simp [hij, hne, qVal_def]
  · intro i hi j hj
    have hi' : i < r := List.mem_range.mp hi
    have hj' : j < r := List.mem_range.mp hj
    let fi : Fin r := ⟨i, hi'⟩
    let fj : Fin r := ⟨j, hj'⟩
    obtain ⟨hlv, hhv, hlo, hhi⟩ := hlb fi fj
    rw [hQl_get fi fj]
    constructor
    · refine (qLe_iff (qValid_qAbs (qValid_qSub hlv (qValid_qPairOfRat _))) hε_v).mpr ?_
      rw [qVal_qAbs, qVal_qSub hlv (qValid_qPairOfRat _), qVal_qPairOfRat]
      have htri : |qVal ((logBounds.getD i []).getD j
          (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)).2.1.1 - (Q_ratM fi fj : ℝ)| ≤
          |qVal ((logBounds.getD i []).getD j
          (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)).2.1.1 - M fi fj| +
          |(Q_ratM fi fj : ℝ) - M fi fj| := by
        have := abs_sub_le
          (qVal ((logBounds.getD i []).getD j (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)).2.1.1)
          (M fi fj) (Q_ratM fi fj : ℝ)
        rwa [abs_sub_comm (M fi fj) (Q_ratM fi fj : ℝ)] at this
      have hη1 : η ≤ qVal ε_q / 2 := min_le_left _ _
      have hqn : |(Q_ratM fi fj : ℝ) - M fi fj| < η := hQ_near fi fj
      linarith
    · refine (qLe_iff (qValid_qAbs (qValid_qSub hhv (qValid_qPairOfRat _))) hε_v).mpr ?_
      rw [qVal_qAbs, qVal_qSub hhv (qValid_qPairOfRat _), qVal_qPairOfRat]
      have htri : |qVal ((logBounds.getD i []).getD j
          (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)).2.1.2 - (Q_ratM fi fj : ℝ)| ≤
          |qVal ((logBounds.getD i []).getD j
          (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)).2.1.2 - M fi fj| +
          |(Q_ratM fi fj : ℝ) - M fi fj| := by
        have := abs_sub_le
          (qVal ((logBounds.getD i []).getD j (((1, 1), (1, 1)), ((0, 1), (0, 1)), 1)).2.1.2)
          (M fi fj) (Q_ratM fi fj : ℝ)
        rwa [abs_sub_comm (M fi fj) (Q_ratM fi fj : ℝ)] at this
      have hη1 : η ≤ qVal ε_q / 2 := min_le_left _ _
      have hqn : |(Q_ratM fi fj : ℝ) - M fi fj| < η := hQ_near fi fj
      linarith
  · intro i hi
    have hi' : i < r := List.mem_range.mp hi
    let fi : Fin r := ⟨i, hi'⟩
    have hrow_v : qValid (qRowL1Norm Qil r i) :=
      foldl_qAdd_valid' _ _ (0, 1) (qValid_qInt 0) fun k hk ↦ by
        rw [hQil_get fi ⟨k, List.mem_range.mp hk⟩]
        exact qValid_qAbs (qValid_qPairOfRat _)
    refine (qLt_iff (qValid_qMul (qValid_qMul (qValid_qNat r) hε_v) hrow_v)
      (qValid_qInt 1)).mpr ?_
    rw [qVal_qMul, qVal_qMul, qVal_qNat, qVal_qInt, qRowL1Norm_def,
      foldl_qAdd_val' _ _ (0, 1) (qValid_qInt 0) (fun k hk ↦ by
        rw [hQil_get fi ⟨k, List.mem_range.mp hk⟩]
        exact qValid_qAbs (qValid_qPairOfRat _))]
    have h0 : qVal ((0 : ℤ), (1 : ℕ)) = 0 := by simp [qVal_def]
    rw [h0, zero_add, list_map_range_sum_real']
    have hsum : ∑ k : Fin r, qVal (qAbs ((Qil.getD i []).getD k.val (0, 1))) =
        ∑ k : Fin r, |Qi_real fi k| := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hQil_get fi k, qVal_qAbs, qVal_qPairOfRat]
    rw [hsum]
    have hleS : ∑ k : Fin r, |Qi_real fi k| ≤ 2 * C :=
      (hi_max fi (Finset.mem_univ fi)).trans hS_bound
    have hprod_lt : (r : ℝ) * qVal ε_q * (2 * C) < 1 / 2 := by
      have hpos_rC : 0 < (r : ℝ) * (2 * C) := by positivity
      calc (r : ℝ) * qVal ε_q * (2 * C) = ((r : ℝ) * (2 * C)) * qVal ε_q := by ring
        _ < ((r : ℝ) * (2 * C)) * (1 / (4 * (r : ℝ) * C)) :=
            mul_lt_mul_of_pos_left hε_lt hpos_rC
        _ = 1 / 2 := by field_simp [hr_real.ne', (show (0 : ℝ) < C by linarith).ne']; norm_num
    have h1 : (r : ℝ) * qVal ε_q * ∑ k : Fin r, |Qi_real fi k| ≤
        (r : ℝ) * qVal ε_q * (2 * C) :=
      mul_le_mul_of_nonneg_left hleS (by positivity)
    push_cast
    linarith

/-- Existence of a valid `FactorCert` isolating all real and complex roots of a monic factor. -/
theorem exists_factorCert {p : Polynomial ℤ} (hp : p.Monic) (hd : 1 ≤ p.natDegree)
    {e : ℕ} (he : 1 ≤ e) {reals : List ℝ} {cx : List ℂ}
    (hcx_im : ∀ w ∈ cx, 0 < w.im)
    (hnodup : (reals.map ((↑) : ℝ → ℂ) ++ cx ++ cx.map star).Nodup)
    (hlen : reals.length + 2 * cx.length = p.natDegree)
    (hre_root : ∀ x ∈ reals, Polynomial.eval (x : ℂ) (p.map (Int.castRingHom ℂ)) = 0)
    (hcx_root : ∀ w ∈ cx, Polynomial.eval w (p.map (Int.castRingHom ℂ)) = 0)
    (hne : 1 ≤ reals.length + cx.length)
    {δ_max : ℝ} (hδ_max : 0 < δ_max) :
    ∃ fc : FactorCert,
      fc.1.1 = ofPoly p ∧
      fc.1.2 = e ∧
      qVal fc.2.1 < δ_max ∧
      fc.2.2.1.length = reals.length ∧
      fc.2.2.2.length = cx.length ∧
      FactorCertValid fc ∧
      (∀ k (hk : k < reals.length) (hk' : k < fc.2.2.1.length),
        ‖(reals[k] : ℂ) - cqVal (cqOfReal (fc.2.2.1[k]'hk'))‖ < qVal fc.2.1) ∧
      (∀ k (hk : k < cx.length) (hk' : k < fc.2.2.2.length),
        ‖cx[k] - cqVal (fc.2.2.2[k]'hk')‖ < qVal fc.2.1) := by
  set pL := ofPoly p
  have hpL_len := ofPoly_monic_length hp
  set d := p.natDegree
  set allR : List ℂ := reals.map ((↑) : ℝ → ℂ) ++ cx ++ cx.map star
  have hallR_len : allR.length = d := by
    simp only [allR, List.length_append, List.length_map]; omega
  -- Positive lower bound on all Im(w) for w ∈ cx and all pairwise distances in allR
  have hex_sep : ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ s < δ_max ∧
      (∀ w ∈ cx, 2 * s ≤ w.im) ∧
      (∀ i : Fin d, ∀ j : Fin d, i.val < j.val →
        4 * s ≤ ‖allR[i.val]'(by omega) - allR[j.val]'(by omega)‖) := by
    let ims : List ℝ := cx.map (fun w ↦ w.im / 2)
    let pairs : List ℝ :=
      (List.finRange d).flatMap fun i ↦
        ((List.finRange d).filter fun j ↦ i.val < j.val).map fun j ↦
          ‖allR[i.val]'(by omega) - allR[j.val]'(by omega)‖ / 4
    let cands : List ℝ := 1 :: (δ_max / 2) :: (ims ++ pairs)
    have hcands_pos : ∀ x ∈ cands, 0 < x := by
      intro x hx
      simp only [cands, List.mem_cons, List.mem_append] at hx
      rcases hx with rfl | rfl | hx | hx
      · exact zero_lt_one
      · exact half_pos hδ_max
      · rcases List.mem_map.mp hx with ⟨w, hw, rfl⟩
        exact half_pos (hcx_im w hw)
      · rcases List.mem_flatMap.mp hx with ⟨i, _, hi⟩
        rcases List.mem_map.mp hi with ⟨j, hj, rfl⟩
        have hlt : i.val < j.val := by simpa using (List.mem_filter.mp hj).2
        have hne_z : allR[i.val]'(by omega) ≠ allR[j.val]'(by omega) := by
          intro heq
          have hinj := (List.nodup_iff_injective_getElem.mp hnodup)
            (a₁ := ⟨i.val, by omega⟩) (a₂ := ⟨j.val, by omega⟩) heq
          simp at hinj
          omega
        exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne_z)) (by norm_num)
    have hex_min : ∀ (l : List ℝ), l ≠ [] → (∀ x ∈ l, 0 < x) →
        ∃ m : ℝ, 0 < m ∧ ∀ x ∈ l, m ≤ x := by
      intro l
      induction l with
      | nil => intro h; exact False.elim (h rfl)
      | cons a as ih =>
        intro _ hall
        cases as with
        | nil => exact ⟨a, hall a (by simp), by simp⟩
        | cons b bs =>
          obtain ⟨m, hm_pos, hm_le⟩ := ih (by simp) fun x hx ↦ hall x (by simp [hx])
          refine ⟨min a m, lt_min (hall a (by simp)) hm_pos, fun x hx ↦ ?_⟩
          rcases List.mem_cons.mp hx with rfl | hmem
          · exact min_le_left _ _
          · exact (min_le_right _ _).trans (hm_le x hmem)
    obtain ⟨s, hs_pos, hs_le⟩ := hex_min cands (by simp [cands]) hcands_pos
    refine ⟨s, hs_pos, hs_le 1 (by simp [cands]),
      lt_of_le_of_lt (hs_le (δ_max / 2) (by simp [cands])) (by linarith), ?_, ?_⟩
    · intro w hw
      have h := hs_le (w.im / 2) (by
        simp only [cands, List.mem_cons, List.mem_append, ims]
        right; right; left; exact List.mem_map.mpr ⟨w, hw, rfl⟩)
      linarith
    · intro i j hlt
      have h := hs_le (‖allR[i.val]'(by omega) - allR[j.val]'(by omega)‖ / 4) (by
        simp only [cands, List.mem_cons, List.mem_append, pairs]
        right; right; right
        refine List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, ?_, rfl⟩⟩
        exact List.mem_filter.mpr ⟨List.mem_finRange j, by simpa using hlt⟩)
      linarith
  obtain ⟨s, hs_pos, hs_le1, hs_lt, hs_im, hs_sep⟩ := hex_sep
  obtain ⟨δ, hδv, hδ_gt, hδ_lt⟩ := exists_qPair_btwn (show (0 : ℝ) < s from hs_pos)
  set R : ℕ := 2 + polyNormInfL pL
  set Lip : ℝ := (polyLipBoundL pL R : ℝ)
  set η_r : ℝ := min (qVal δ / 2) ((qVal δ) ^ d / (Lip + 1))
  have hη_pos : 0 < η_r := lt_min (half_pos hδ_gt) (div_pos (pow_pos hδ_gt d) (by positivity))
  -- Approximate reals and cx within η_r
  have hex_re : ∀ k : Fin reals.length, ∃ q : QPair, qValid q ∧ |qVal q - reals[k.val]| < η_r :=
    fun k ↦ exists_qPair_near reals[k.val] hη_pos
  choose reQ hreQ_v hreQ_near using hex_re
  have hex_cx : ∀ k : Fin cx.length, ∃ c : CQPair, cqValid c ∧ ‖cqVal c - cx[k.val]‖ < η_r :=
    fun k ↦ exists_cqPair_near cx[k.val] hη_pos
  choose cxQ hcxQ_v hcxQ_near using hex_cx
  let reL : List QPair := List.ofFn reQ
  let cxL : List CQPair := List.ofFn cxQ
  let fc : FactorCert := ((pL, e), (δ, reL, cxL))
  have hallC_len : (factorAllCenters fc).length = d := by
    simp only [fc, factorAllCenters_def, reL, cxL, List.length_append, List.length_map,
      List.length_ofFn]
    omega
  -- Every center i < d is within η_r of allR[i]
  have hall_close : ∀ i : Fin d,
      cqValid ((factorAllCenters fc)[i.val]'(by omega)) ∧
      ‖cqVal ((factorAllCenters fc)[i.val]'(by omega)) - allR[i.val]'(by omega)‖ < η_r := by
    intro i
    by_cases h1 : i.val < reals.length
    · have hc_eq : (factorAllCenters fc)[i.val]'(by omega) = cqOfReal (reQ ⟨i.val, h1⟩) := by
        simp only [fc, factorAllCenters_def, reL, cxL]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_map, List.getElem_ofFn]
      have hr_eq : allR[i.val]'(by omega) = (reals[i.val]'h1 : ℂ) := by
        simp only [allR]
        rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
          List.getElem_map]
      rw [hc_eq, hr_eq, cqVal_cqOfReal, ← Complex.ofReal_sub, Complex.norm_real]
      exact ⟨cqValid_cqOfReal (hreQ_v ⟨i.val, h1⟩), hreQ_near ⟨i.val, h1⟩⟩
    · by_cases h2 : i.val < reals.length + cx.length
      · have hk : i.val - reals.length < cx.length := by omega
        have hc_eq : (factorAllCenters fc)[i.val]'(by omega) = cxQ ⟨i.val - reals.length, hk⟩ := by
          simp only [fc, factorAllCenters_def, reL, cxL]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp [List.getElem_ofFn]
        have hr_eq : allR[i.val]'(by omega) = cx[i.val - reals.length]'hk := by
          simp only [allR]
          rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          simp
        rw [hc_eq, hr_eq]
        exact ⟨hcxQ_v ⟨i.val - reals.length, hk⟩, hcxQ_near ⟨i.val - reals.length, hk⟩⟩
      · have hk : i.val - (reals.length + cx.length) < cx.length := by omega
        have hc_eq : (factorAllCenters fc)[i.val]'(by omega) =
            cqConj (cxQ ⟨i.val - (reals.length + cx.length), hk⟩) := by
          simp only [fc, factorAllCenters_def, reL, cxL]
          rw [List.getElem_append_right (by simp; omega)]
          simp [List.getElem_ofFn]
        have hr_eq : allR[i.val]'(by omega) = star (cx[i.val - (reals.length + cx.length)]'hk) := by
          simp only [allR]
          rw [List.getElem_append_right (by simp; omega)]
          simp
        rw [hc_eq, hr_eq, cqVal_cqConj, ← star_sub, norm_star]
        exact ⟨cqValid_cqConj (hcxQ_v ⟨i.val - (reals.length + cx.length), hk⟩),
          hcxQ_near ⟨i.val - (reals.length + cx.length), hk⟩⟩
  have hallR_root : ∀ i : Fin d,
      Polynomial.eval (allR[i.val]'(by omega)) (p.map (Int.castRingHom ℂ)) = 0 := by
    intro i
    have hmem : allR[i.val]'(by omega) ∈ allR := List.getElem_mem _
    simp only [allR, List.mem_append, List.mem_map] at hmem
    rcases hmem with (⟨x, hx, hx_eq⟩ | hw) | ⟨w, hw, hw_eq⟩
    · rw [← hx_eq]; exact hre_root x hx
    · exact hcx_root _ hw
    · have hconj : ∀ (q : Polynomial ℤ) (z : ℂ),
          Polynomial.eval (star z) (q.map (Int.castRingHom ℂ)) =
            star (Polynomial.eval z (q.map (Int.castRingHom ℂ))) := by
        intro q z
        induction q using Polynomial.induction_on' with
        | add q₁ q₂ ih₁ ih₂ =>
          simp only [Polynomial.map_add, Polynomial.eval_add, map_add, Complex.star_def]
            at ih₁ ih₂ ⊢
          rw [ih₁, ih₂]
        | monomial k a =>
          simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Int.coe_castRingHom,
            star_mul', star_pow, Complex.star_def, map_intCast]
      rw [← hw_eq, hconj, hcx_root w hw, star_zero]
  refine ⟨fc, rfl, rfl, hδ_lt.trans hs_lt, by simp [fc, reL], by simp [fc, cxL], ?_, ?_, ?_⟩
  · -- Prove FactorCertValid fc
    have hd_len : pL.length - 1 = d := by rw [hpL_len.1]; omega
    refine ⟨by rw [hpL_len.1]; omega, by rw [hd_len]; exact hpL_len.2, he, hδv,
      (qLt_iff (qValid_qInt 0) hδv).mpr (by simpa [qVal_qInt] using hδ_gt),
      (qLe_iff hδv (qValid_qInt 1)).mpr (by simpa [qVal_qInt] using hδ_lt.le.trans hs_le1),
      ?_, ?_, by simp [fc, reL, cxL, hd_len, hlen], by simp [fc, reL, cxL, hne], ?_, ?_⟩
    · intro x hx
      rcases List.mem_ofFn.mp hx with ⟨k, rfl⟩
      exact hreQ_v k
    · intro w hw
      rcases List.mem_ofFn.mp hw with ⟨k, rfl⟩
      refine ⟨hcxQ_v k, (qLe_iff hδv (hcxQ_v k).2).mpr ?_⟩
      have h1 : |qVal (cxQ k).2 - (cx[k.val]).im| ≤ ‖cqVal (cxQ k) - cx[k.val]‖ := by
        simpa [cqVal_def] using Complex.abs_im_le_norm (cqVal (cxQ k) - cx[k.val])
      have h2 := hcxQ_near k
      have h3 := hs_im cx[k.val] (List.getElem_mem k.isLt)
      have h4 : η_r ≤ qVal δ / 2 := min_le_left _ _
      linarith [(abs_le.mp (h1.trans h2.le)).1]
    · intro i hi j hj hlt
      have hi' : i < d := by rw [hd_len] at hi; exact List.mem_range.mp hi
      have hj' : j < d := by rw [hd_len] at hj; exact List.mem_range.mp hj
      have hgi :
          (factorAllCenters fc).getD i (cqOfInt 0) = (factorAllCenters fc)[i]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      have hgj :
          (factorAllCenters fc).getD j (cqOfInt 0) = (factorAllCenters fc)[j]'(by omega) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
      rw [hgi, hgj]
      have hci := hall_close ⟨i, hi'⟩
      have hcj := hall_close ⟨j, hj'⟩
      refine (qLe_iff (qValid_qMul (qValid_qInt 4) (qValid_qMul hδv hδv))
        (qValid_cqNormSq (cqValid_cqSub hci.1 hcj.1))).mpr ?_
      rw [qVal_qMul, qVal_qMul, qVal_cqNormSq (cqValid_cqSub hci.1 hcj.1),
        cqVal_cqSub hci.1 hcj.1, qVal_qInt]
      norm_num only
      have hsep := hs_sep ⟨i, hi'⟩ ⟨j, hj'⟩ hlt
      have htri : ‖allR[i]'(by omega) - allR[j]'(by omega)‖ ≤
          ‖cqVal ((factorAllCenters fc)[i]'(by omega)) - allR[i]'(by omega)‖ +
          ‖cqVal ((factorAllCenters fc)[i]'(by omega)) -
            cqVal ((factorAllCenters fc)[j]'(by omega))‖ +
          ‖cqVal ((factorAllCenters fc)[j]'(by omega)) - allR[j]'(by omega)‖ := by
        have hsplit : allR[i]'(by omega) - allR[j]'(by omega) =
            -(cqVal ((factorAllCenters fc)[i]'(by omega)) - allR[i]'(by omega)) +
            (cqVal ((factorAllCenters fc)[i]'(by omega)) -
              cqVal ((factorAllCenters fc)[j]'(by omega))) +
            (cqVal ((factorAllCenters fc)[j]'(by omega)) - allR[j]'(by omega)) := by ring
        rw [hsplit]
        calc ‖-(cqVal ((factorAllCenters fc)[i]'(by omega)) - allR[i]'(by omega)) +
              (cqVal ((factorAllCenters fc)[i]'(by omega)) -
                cqVal ((factorAllCenters fc)[j]'(by omega))) +
              (cqVal ((factorAllCenters fc)[j]'(by omega)) - allR[j]'(by omega))‖
            ≤ ‖-(cqVal ((factorAllCenters fc)[i]'(by omega)) - allR[i]'(by omega)) +
              (cqVal ((factorAllCenters fc)[i]'(by omega)) -
                cqVal ((factorAllCenters fc)[j]'(by omega)))‖ +
              ‖cqVal ((factorAllCenters fc)[j]'(by omega)) - allR[j]'(by omega)‖ :=
              norm_add_le _ _
          _ ≤ (‖-(cqVal ((factorAllCenters fc)[i]'(by omega)) - allR[i]'(by omega))‖ +
              ‖cqVal ((factorAllCenters fc)[i]'(by omega)) -
                cqVal ((factorAllCenters fc)[j]'(by omega))‖) +
              ‖cqVal ((factorAllCenters fc)[j]'(by omega)) - allR[j]'(by omega)‖ :=
              add_le_add (norm_add_le _ _) le_rfl
          _ = _ := by rw [norm_neg]
      have hη1 : η_r ≤ qVal δ / 2 := min_le_left _ _
      have hdist_ge : 2 * qVal δ ≤
          ‖cqVal ((factorAllCenters fc)[i]'(by omega)) -
            cqVal ((factorAllCenters fc)[j]'(by omega))‖ := by
        linarith [hci.2, hcj.2]
      nlinarith
    · intro c hc_mem
      rcases List.mem_iff_getElem.mp hc_mem with ⟨i, hi, rfl⟩
      have hi' : i < d := by omega
      have hci := hall_close ⟨i, hi'⟩
      refine (qLt_iff (qValid_cqNormSq (cqValid_polyEvalCQ pL hci.1))
        (qValid_qPow (qValid_qMul hδv hδv) (pL.length - 1))).mpr ?_
      rw [qVal_cqNormSq (cqValid_polyEvalCQ pL hci.1), cqVal_polyEvalCQ pL hci.1,
        qVal_qPow, qVal_qMul, hd_len, show toPoly pL = p from toPoly_ofPoly p]
      have hz_root := hallR_root ⟨i, hi'⟩
      have hz_cauchy : ‖allR[i]'(by omega)‖ ≤ (1 + PaperLib.Polynomial.polyNormInf p : ℝ) :=
        PaperLib.Polynomial.cauchy_root_bound hp hz_root
      have hzR : ‖allR[i]'(by omega)‖ ≤ (R : ℝ) := by
        have hinf : polyNormInfL pL = PaperLib.Polynomial.polyNormInf p := by
          rw [polyNormInfL_eq, show toPoly pL = p from toPoly_ofPoly p]
        simp only [R, hinf]; push_cast; linarith
      have hcR : ‖cqVal ((factorAllCenters fc)[i]'hi)‖ ≤ (R : ℝ) := by
        have h1 : ‖cqVal ((factorAllCenters fc)[i]'hi)‖ ≤
            ‖allR[i]'(by omega)‖ + ‖cqVal ((factorAllCenters fc)[i]'hi) - allR[i]'(by omega)‖ := by
          have hsp : cqVal ((factorAllCenters fc)[i]'hi) =
              allR[i]'(by omega) + (cqVal ((factorAllCenters fc)[i]'hi) - allR[i]'(by omega)) := by
            ring
          conv_lhs => rw [hsp]
          exact norm_add_le _ _
        have hinf : polyNormInfL pL = PaperLib.Polynomial.polyNormInf p := by
          rw [polyNormInfL_eq, show toPoly pL = p from toPoly_ofPoly p]
        have hη1 : η_r ≤ qVal δ / 2 := min_le_left _ _
        simp only [R, hinf]; push_cast; linarith [hci.2]
      have hlip_ev : ‖Polynomial.eval (cqVal ((factorAllCenters fc)[i]'hi))
          (p.map (Int.castRingHom ℂ))‖ < (qVal δ) ^ d := by
        have hsub := norm_eval_sub_le_lip pL (by omega : 1 ≤ R) hcR hzR
        rw [show toPoly pL = p from toPoly_ofPoly p, hz_root, sub_zero] at hsub
        have hη2 : η_r ≤ (qVal δ) ^ d / (Lip + 1) := min_le_right _ _
        have h1 : Lip * ‖cqVal ((factorAllCenters fc)[i]'hi) - allR[i]'(by omega)‖ <
            (Lip + 1) * η_r := by
          have h2 : Lip * ‖cqVal ((factorAllCenters fc)[i]'hi) - allR[i]'(by omega)‖ ≤
              (Lip + 1) * ‖cqVal ((factorAllCenters fc)[i]'hi) - allR[i]'(by omega)‖ := by
            nlinarith [norm_nonneg (cqVal ((factorAllCenters fc)[i]'hi) - allR[i]'(by omega))]
          have h3 : (Lip + 1) * ‖cqVal ((factorAllCenters fc)[i]'hi) - allR[i]'(by omega)‖ <
              (Lip + 1) * η_r := mul_lt_mul_of_pos_left hci.2 (by positivity)
          linarith
        have h4 : (Lip + 1) * η_r ≤ (qVal δ) ^ d := by
          calc (Lip + 1) * η_r ≤ (Lip + 1) * ((qVal δ) ^ d / (Lip + 1)) :=
                mul_le_mul_of_nonneg_left hη2 (by positivity)
            _ = (qVal δ) ^ d := mul_div_cancel₀ _ (by positivity)
        linarith
      have hsq : ((qVal δ) ^ d) ^ 2 = (qVal δ * qVal δ) ^ d := by ring
      rw [← hsq]
      have hnn : 0 ≤ ‖Polynomial.eval (cqVal ((factorAllCenters fc)[i]'hi))
          (p.map (Int.castRingHom ℂ))‖ := norm_nonneg _
      nlinarith [pow_pos hδ_gt d]
  · intro k hk _
    simp only [fc, reL, List.getElem_ofFn, cqVal_cqOfReal]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
    have hη1 : η_r ≤ qVal δ / 2 := min_le_left _ _
    linarith [hreQ_near ⟨k, hk⟩]
  · intro k hk _
    simp only [fc, cxL, List.getElem_ofFn]
    rw [norm_sub_rev]
    have hη1 : η_r ≤ qVal δ / 2 := min_le_left _ _
    linarith [hcxQ_near ⟨k, hk⟩]


end RationalApproximation

end PaperLib.FreeByCyclic
