/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.BacklundZeroCount
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.TuringCert

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaFiniteHeight

/-!
# Verification of the Riemann Hypothesis up to `T = 671`

This module combines the certified Hardy `Z` sign grid and Backlund top-line bounds from
`TuringCert` with `BacklundZeroCount` and `ZetaFiniteHeight.riemannHypothesis_9019` to prove:

* `Complex.zetaZeroCount_671` — `zetaZeroCount 671 = 393`.
* `Complex.zetaZeroVal_re_eq_half_of_abs_im_le_671` — derived from
  `ExplicitPrimeAbundancy.riemannHypothesis_9019`, showing every nontrivial zero with
  `|Im ρ| ≤ 671` lies on the critical line `Re ρ = 1/2`.
* `Complex.fourteen_lt_abs_im_zetaZeroVal` — every nontrivial zero satisfies `14 < |Im ρ|`.
* `Complex.sum_inv_abs_im_zetaZeroVal_le_seven_halves` —
  `∑_{|Im ρ| ≤ 671} 1 / |Im ρ| ≤ 7 / 2`.
-/

open Complex ComplexConjugate Set
open PaperLib.NumberTheory.ExplicitPrimeAbundancy

namespace Complex

/-! ### 1. Certified Backlund Top Line `Re ζ(σ + 671 i) > 0` on `[1/2, 2]` -/

private lemma re_riemannZeta_671_pos_of_grid {a b M mVal σ : ℝ}
    (hab : a ≤ b) (hσ : σ ∈ Icc a b) (hM : 0 ≤ M)
    (hderiv : ∀ x ∈ Icc a b, ‖deriv riemannZeta ((x : ℂ) + (671 : ℂ) * I)‖ ≤ M)
    (hm : M * ((b - a) / 2) ≤ mVal)
    (hmid : mVal < (riemannZeta ((((a + b) / 2 : ℝ) : ℂ) + (671 : ℂ) * I)).re) :
    0 < (riemannZeta ((σ : ℂ) + (671 : ℂ) * I)).re := by
  let g : ℝ → ℂ := fun x => riemannZeta ((x : ℂ) + (671 : ℂ) * I)
  have hg : ∀ x ∈ Icc a b, HasDerivWithinAt g
      (deriv riemannZeta ((x : ℂ) + (671 : ℂ) * I)) (Icc a b) x := by
    intro x _
    have hne1 : (x : ℂ) + (671 : ℂ) * I ≠ 1 := by
      intro h; have := congrArg Complex.im h; simp at this
    have h3 : HasDerivAt (fun z : ℂ => riemannZeta (z + (671 : ℂ) * I))
        (deriv riemannZeta ((x : ℂ) + (671 : ℂ) * I)) (x : ℂ) := by
      simpa [Function.comp_def] using (differentiableAt_riemannZeta hne1).hasDerivAt.comp (x : ℂ)
        ((hasDerivAt_id (x : ℂ)).add_const ((671 : ℂ) * I))
    exact h3.comp_ofReal.hasDerivWithinAt
  have hmid_mem : (a + b) / 2 ∈ Icc a b := ⟨by linarith, by linarith⟩
  have hlip := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hg hderiv
    (convex_Icc a b) hmid_mem hσ
  have hdist : ‖σ - (a + b) / 2‖ ≤ (b - a) / 2 := by
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨by linarith [hσ.1, hσ.2], by linarith [hσ.1, hσ.2]⟩
  have hdiff : |(g σ).re - (g ((a + b) / 2)).re| ≤ mVal := by
    calc |(g σ).re - (g ((a + b) / 2)).re|
        = |(g σ - g ((a + b) / 2)).re| := by rw [sub_re]
      _ ≤ ‖g σ - g ((a + b) / 2)‖ := Complex.abs_re_le_norm _
      _ ≤ M * ‖σ - (a + b) / 2‖ := hlip
      _ ≤ M * ((b - a) / 2) := mul_le_mul_of_nonneg_left hdist hM
      _ ≤ mVal := hm
  have hlo := (abs_le.mp hdiff).1
  linarith

private lemma re_riemannZeta_671_pos :
    ∀ σ ∈ Icc (1 / 2 : ℝ) 2, 0 < (riemannZeta ((σ : ℂ) + (671 : ℂ) * I)).re := by
  intro σ hσ
  by_cases h1 : σ ≤ 1
  · let k : ℕ := min 39 ⌊80 * (σ - 1 / 2)⌋₊
    have hk40 : k < 40 := by omega
    have hk_lo : ((80 + 2 * k : ℕ) : ℝ) / 160 ≤ σ := by
      have hfl : (k : ℝ) ≤ 80 * (σ - 1 / 2) := by
        calc (k : ℝ) ≤ (⌊80 * (σ - 1 / 2)⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
          _ ≤ 80 * (σ - 1 / 2) := Nat.floor_le (by linarith [hσ.1])
      push_cast; linarith
    have hk_hi : σ ≤ ((80 + 2 * k + 2 : ℕ) : ℝ) / 160 := by
      by_cases hle : ⌊80 * (σ - 1 / 2)⌋₊ ≤ 39
      · have hk_eq : k = ⌊80 * (σ - 1 / 2)⌋₊ := Nat.min_eq_right hle
        have hlt : 80 * (σ - 1 / 2) < (k : ℝ) + 1 := by
          rw [hk_eq]; exact Nat.lt_floor_add_one _
        push_cast; linarith
      · have hk_eq : k = 39 := Nat.min_eq_left (by omega)
        rw [hk_eq]; push_cast; linarith
    have hmid_eq : (((80 + 2 * k : ℕ) : ℝ) / 160 + ((80 + 2 * k + 2 : ℕ) : ℝ) / 160) / 2 =
        ((80 + 2 * k + 1 : ℕ) : ℝ) / 160 := by push_cast; ring
    have hmid := top_left_pt k hk40
    have hS : (fpS : ℝ) = 1000000000 := by norm_num [fpS_def]
    rw [hS] at hmid
    refine re_riemannZeta_671_pos_of_grid (a := ((80 + 2 * k : ℕ) : ℝ) / 160)
      (b := ((80 + 2 * k + 2 : ℕ) : ℝ) / 160) (M := 260) (mVal := 1625 / 1000)
      (by push_cast; linarith) ⟨hk_lo, hk_hi⟩ (by norm_num) ?_ (by push_cast; linarith) ?_
    · intro x hx
      refine norm_deriv_riemannZeta_671_left_le ⟨?_, ?_⟩
      · have : (1 / 2 : ℝ) ≤ ((80 + 2 * k : ℕ) : ℝ) / 160 := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [hx.1]
      · have hk39 : (k : ℝ) ≤ 39 := by exact_mod_cast (show k ≤ 39 by omega)
        have : ((80 + 2 * k + 2 : ℕ) : ℝ) / 160 ≤ 1 := by push_cast; linarith
        linarith [hx.2]
    · rw [hmid_eq]
      have hmid' : (1625 / 1000 : ℝ) <
          (riemannZeta (((((80 + 2 * k + 1 : ℕ) : ℝ) / 160 : ℝ) : ℂ) + (671 : ℂ) * I)).re := by
        rw [show (1625000000 : ℝ) / 1000000000 = 1625 / 1000 by norm_num] at hmid
        simpa [Complex.ofReal_div] using hmid
      exact hmid'
  · let k : ℕ := min 31 ⌊32 * (σ - 1)⌋₊
    have hk32 : k < 32 := by omega
    have hk_lo : ((64 + 2 * k : ℕ) : ℝ) / 64 ≤ σ := by
      have hfl : (k : ℝ) ≤ 32 * (σ - 1) := by
        calc (k : ℝ) ≤ (⌊32 * (σ - 1)⌋₊ : ℝ) := by exact_mod_cast Nat.min_le_right _ _
          _ ≤ 32 * (σ - 1) := Nat.floor_le (by linarith)
      push_cast; linarith
    have hk_hi : σ ≤ ((64 + 2 * k + 2 : ℕ) : ℝ) / 64 := by
      by_cases hle : ⌊32 * (σ - 1)⌋₊ ≤ 31
      · have hk_eq : k = ⌊32 * (σ - 1)⌋₊ := Nat.min_eq_right hle
        have hlt : 32 * (σ - 1) < (k : ℝ) + 1 := by
          rw [hk_eq]; exact Nat.lt_floor_add_one _
        push_cast; linarith
      · have hk_eq : k = 31 := Nat.min_eq_left (by omega)
        rw [hk_eq]; push_cast; linarith [hσ.2]
    have hmid_eq : (((64 + 2 * k : ℕ) : ℝ) / 64 + ((64 + 2 * k + 2 : ℕ) : ℝ) / 64) / 2 =
        ((64 + 2 * k + 1 : ℕ) : ℝ) / 64 := by push_cast; ring
    have hmid := top_right_pt k hk32
    have hS : (fpS : ℝ) = 1000000000 := by norm_num [fpS_def]
    rw [hS] at hmid
    refine re_riemannZeta_671_pos_of_grid (a := ((64 + 2 * k : ℕ) : ℝ) / 64)
      (b := ((64 + 2 * k + 2 : ℕ) : ℝ) / 64) (M := 64) (mVal := 1)
      (by push_cast; linarith) ⟨hk_lo, hk_hi⟩ (by norm_num) ?_ (by push_cast; linarith) ?_
    · intro x hx
      refine norm_deriv_riemannZeta_671_right_le ⟨?_, ?_⟩
      · have : (1 : ℝ) ≤ ((64 + 2 * k : ℕ) : ℝ) / 64 := by
          push_cast; linarith [Nat.cast_nonneg (α := ℝ) k]
        linarith [hx.1]
      · have hk31 : (k : ℝ) ≤ 31 := by exact_mod_cast (show k ≤ 31 by omega)
        have : ((64 + 2 * k + 2 : ℕ) : ℝ) / 64 ≤ 2 := by push_cast; linarith
        linarith [hx.2]
    · rw [hmid_eq]
      have hmid' : (1 : ℝ) <
          (riemannZeta (((((64 + 2 * k + 1 : ℕ) : ℝ) / 64 : ℝ) : ℂ) + (671 : ℂ) * I)).re := by
        simpa [Complex.ofReal_div] using hmid
      exact hmid'

/-! ### 2. Main-Term Bound at `T = 671` and Zero Count `N(671) = 393` -/

private lemma expPosSplit_3670_lt : expPosSplit 3670000000 < 39260000000 := by decide

private lemma expPosSplit_3672_gt : 39320000000 < expPosSplit 3672000000 := by decide

private lemma abs_riemannVonMangoldtMain_671_sub_le :
    |riemannVonMangoldtMain 671 - (393 : ℝ)| ≤ 1 / 2 - 2 / 671 := by
  have hS : (fpS : ℝ) = 1000000000 := by norm_num [fpS_def]
  have h2pie_lo : (1707946 / 100000 : ℝ) < 2 * Real.pi * Real.exp 1 := by
    have hp := Real.pi_gt_d20; have he := Real.exp_one_gt_d9; nlinarith
  have h2pie_hi : 2 * Real.pi * Real.exp 1 < (1707948 / 100000 : ℝ) := by
    have hp := Real.pi_lt_d20; have he := Real.exp_one_lt_d9
    nlinarith [Real.pi_pos, Real.exp_pos 1]
  have hq_lo : (3928 / 100 : ℝ) < 671 / (2 * Real.pi * Real.exp 1) := by
    rw [lt_div_iff₀ (by positivity)]; linarith
  have hq_hi : 671 / (2 * Real.pi * Real.exp 1) < (3929 / 100 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  have hlo_err := abs_fpVal_expPosSplit_sub_le (x := 3670000000) (by norm_num [fpS_def])
  have hhi_err := abs_fpVal_expPosSplit_sub_le (x := 3672000000) (by norm_num [fpS_def])
  have hlog_lo : (367 / 100 : ℝ) < Real.log (671 / (2 * Real.pi * Real.exp 1)) := by
    rw [Real.lt_log_iff_exp_lt (by positivity)]
    have hfp : fpVal (expPosSplit 3670000000) < 3926 / 100 := by
      have h1 : (expPosSplit 3670000000 : ℝ) < 39260000000 := by
        exact_mod_cast expPosSplit_3670_lt
      simp only [fpVal_def, hS]; linarith
    have heq : ((3670000000 : ℕ) : ℝ) / (fpS : ℝ) = 367 / 100 := by rw [hS]; norm_num
    rw [heq, hS] at hlo_err
    have hlb := (abs_le.mp hlo_err).1
    nlinarith [Real.exp_pos (367 / 100 : ℝ)]
  have hlog_hi : Real.log (671 / (2 * Real.pi * Real.exp 1)) < (3672 / 1000 : ℝ) := by
    rw [Real.log_lt_iff_lt_exp (by positivity)]
    have hfp : (3932 / 100 : ℝ) < fpVal (expPosSplit 3672000000) := by
      have h1 : (39320000000 : ℝ) < (expPosSplit 3672000000 : ℝ) := by
        exact_mod_cast expPosSplit_3672_gt
      simp only [fpVal_def, hS]; linarith
    have heq : ((3672000000 : ℕ) : ℝ) / (fpS : ℝ) = 3672 / 1000 := by rw [hS]; norm_num
    rw [heq, hS] at hhi_err
    have hub := (abs_le.mp hhi_err).2
    nlinarith [Real.exp_pos (3672 / 1000 : ℝ)]
  have hc_lo : (10679 / 100 : ℝ) < 671 / (2 * Real.pi) := by
    rw [lt_div_iff₀ (by positivity)]; linarith [Real.pi_lt_d20]
  have hc_hi : 671 / (2 * Real.pi) < (10680 / 100 : ℝ) := by
    rw [div_lt_iff₀ (by positivity)]; linarith [Real.pi_gt_d20]
  rw [riemannVonMangoldtMain_eq, abs_le]
  constructor <;> nlinarith

public section

/-- There are exactly `393` nontrivial zeros of `riemannZeta` (with multiplicity) in
`0 < Im ρ < 671`. -/
theorem zetaZeroCount_671 : zetaZeroCount 671 = 393 :=
  zetaZeroCount_eq_of_re_pos (by norm_num) re_riemannZeta_671_pos
    abs_riemannVonMangoldtMain_671_sub_le

end

/-! ### 3. IVT Zero Extraction and RH Verification on `|Im ρ| ≤ 671` -/

private lemma no_zetaZero_im_eq_671 (i : ZetaZeroIdx) : |(zetaZeroVal i).im| ≠ 671 := by
  intro habs
  have hpos_im : ∃ j : ZetaZeroIdx, (zetaZeroVal j).im = 671 := by
    rcases eq_or_eq_neg_of_abs_eq habs with h | h
    · exact ⟨i, h⟩
    · exact ⟨zetaZeroConj i, by simp [zetaZeroVal_zetaZeroConj, h]⟩
  obtain ⟨j0, hj0⟩ := hpos_im
  let j : ZetaZeroIdx := if (1 / 2 : ℝ) ≤ (zetaZeroVal j0).re then j0 else zetaZeroOneSubConj j0
  have hj_strip := zetaZeroVal_mem_criticalStrip j
  have hj_ge : (1 / 2 : ℝ) ≤ (zetaZeroVal j).re := by
    dsimp [j]; split_ifs with h
    · exact h
    · rw [zetaZeroVal_zetaZeroOneSubConj]; simp only [sub_re, one_re, conj_re]; linarith
  have hj_im : (zetaZeroVal j).im = 671 := by
    dsimp [j]; split_ifs
    · exact hj0
    · simp [zetaZeroVal_zetaZeroOneSubConj, hj0]
  have hpt : ((zetaZeroVal j).re : ℂ) + (671 : ℂ) * I = zetaZeroVal j :=
    Complex.ext (by simp) (by simp [hj_im])
  have hζ0 : riemannZeta (zetaZeroVal j) = 0 :=
    (TauCeti.LFunctions.zetaEntireCompletion_eq_zero_iff.mp
      (zetaEntireCompletion_zetaZeroVal j)).1
  have hgt := re_riemannZeta_671_pos (zetaZeroVal j).re ⟨hj_ge, by linarith [hj_strip.2.1]⟩
  rw [hpt, hζ0, zero_re] at hgt
  exact lt_irrefl 0 hgt

private lemma zetaZeroVal_im_ne_zero (i : ZetaZeroIdx) : (zetaZeroVal i).im ≠ 0 :=
  fun h => TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_im_eq_zero h
    (zetaEntireCompletion_zetaZeroVal i)

private lemma exists_rh_witness_fin :
    ∃ (idx : Fin 393 → ZetaZeroIdx),
      (∀ k : Fin 393, (zetaZeroVal (idx k)).re = 1 / 2) ∧
      (∀ k : Fin 393, 14 < (zetaZeroVal (idx k)).im ∧ (zetaZeroVal (idx k)).im < 671) ∧
      Function.Injective idx ∧
      (∑ k : Fin 393, (2 : ℝ) / (zetaZeroVal (idx k)).im) ≤ 7 / 2 := by
  have hlen := turingPts_length
  let tG : Fin 394 → ℝ := fun k =>
    ((turingPts[k.val]'(by omega)).1 : ℝ) / ((turingPts[k.val]'(by omega)).2.1 : ℝ)
  let pG : Fin 394 → Bool := fun k => (turingPts[k.val]'(by omega)).2.2.2.2
  have htG_lt : ∀ k : Fin 393, tG ⟨k.val, by omega⟩ < tG ⟨k.val + 1, by omega⟩ :=
    fun k => (turingPts_step k.val (by omega)).2.2.2.1
  have hpG_ne : ∀ k : Fin 393, pG ⟨k.val, by omega⟩ ≠ pG ⟨k.val + 1, by omega⟩ :=
    fun k => (turingPts_step k.val (by omega)).2.2.2.2
  have htG_strict : StrictMono tG := Fin.strictMono_iff_lt_succ.mpr fun k => htG_lt k
  have htG_zero : tG ⟨0, by omega⟩ = 14 := by
    have hh := turingPts_head
    simp only [tG, hh.1, hh.2]
    norm_num
  have htG_last : tG ⟨393, by omega⟩ = 671 := by
    have hl := turingPts_last
    simp only [tG, hl.1, hl.2]
    norm_num
  have hsignG : ∀ k : Fin 394,
      if pG k then 0 < hardyZ (tG k) else hardyZ (tG k) < 0 := fun k =>
    turingPts_signs (turingPts[k.val]'(by omega)) (List.getElem_mem _)
  have hex_each : ∀ k : Fin 393, ∃ i : ZetaZeroIdx,
      (zetaZeroVal i).re = 1 / 2 ∧
      tG ⟨k.val, by omega⟩ < (zetaZeroVal i).im ∧
      (zetaZeroVal i).im < tG ⟨k.val + 1, by omega⟩ := by
    intro k
    set u : ℝ := tG ⟨k.val, by omega⟩
    set v : ℝ := tG ⟨k.val + 1, by omega⟩
    have huv : u < v := htG_lt k
    have hu14 : 14 ≤ u := by
      have : tG ⟨0, by omega⟩ ≤ tG ⟨k.val, by omega⟩ :=
        htG_strict.monotone (show (⟨0, by omega⟩ : Fin 394) ≤ ⟨k.val, by omega⟩ from Fin.zero_le _)
      linarith [htG_zero]
    have hcont : ContinuousOn hardyZ (Icc u v) :=
      continuousOn_hardyZ_Ioi.mono fun x hx => by change (0 : ℝ) < x; linarith [hx.1]
    have hsu := hsignG ⟨k.val, by omega⟩
    have hsv := hsignG ⟨k.val + 1, by omega⟩
    have hne := hpG_ne k
    have hzero : ∃ γ ∈ Ioo u v, hardyZ γ = 0 := by
      cases hu_p : pG ⟨k.val, by omega⟩ <;> cases hv_p : pG ⟨k.val + 1, by omega⟩
      · exact absurd (hu_p.trans hv_p.symm) hne
      · simp only [hu_p, Bool.false_eq_true, ↓reduceIte] at hsu
        simp only [hv_p, ↓reduceIte] at hsv
        have hmem : (0 : ℝ) ∈ Icc (hardyZ u) (hardyZ v) := ⟨hsu.le, hsv.le⟩
        obtain ⟨γ, hγ_mem, hγ0⟩ := intermediate_value_Icc huv.le hcont hmem
        refine ⟨γ, ⟨lt_of_le_of_ne hγ_mem.1 (fun h => by subst h; linarith),
          lt_of_le_of_ne hγ_mem.2 (fun h => by subst h; linarith)⟩, hγ0⟩
      · simp only [hu_p, ↓reduceIte] at hsu
        simp only [hv_p, Bool.false_eq_true, ↓reduceIte] at hsv
        have hmem : (0 : ℝ) ∈ Icc (hardyZ v) (hardyZ u) := ⟨hsv.le, hsu.le⟩
        obtain ⟨γ, hγ_mem, hγ0⟩ := intermediate_value_Icc' huv.le hcont hmem
        refine ⟨γ, ⟨lt_of_le_of_ne hγ_mem.1 (fun h => by subst h; linarith),
          lt_of_le_of_ne hγ_mem.2 (fun h => by subst h; linarith)⟩, hγ0⟩
      · exact absurd (hu_p.trans hv_p.symm) hne
    obtain ⟨γ, hγ_ioo, hγ0⟩ := hzero
    have hγ_pos : 0 < γ := by linarith [hγ_ioo.1]
    have hξ0 : TauCeti.LFunctions.zetaEntireCompletion ((1 / 2 : ℂ) + (γ : ℂ) * I) = 0 :=
      (hardyZ_eq_zero_iff hγ_pos).mp hγ0
    let ρ : ZetaZeroSupport :=
      ⟨(1 / 2 : ℂ) + (γ : ℂ) * I, (divisor_zetaEntireCompletion_ne_zero_iff _).mpr hξ0⟩
    refine ⟨⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩, ?_, ?_, ?_⟩
    · simp [zetaZeroVal_def, ρ]
    · simpa [zetaZeroVal_def, ρ] using hγ_ioo.1
    · simpa [zetaZeroVal_def, ρ] using hγ_ioo.2
  choose idx hidx_re hidx_lo hidx_hi using hex_each
  refine ⟨idx, hidx_re, ?_, ?_, ?_⟩
  · intro k
    have h1 : 14 ≤ tG ⟨k.val, by omega⟩ := by
      have := htG_strict.monotone (show (⟨0, by omega⟩ : Fin 394) ≤ ⟨k.val, by omega⟩ from
        Fin.zero_le _)
      linarith [htG_zero]
    have h2 : tG ⟨k.val + 1, by omega⟩ ≤ 671 := by
      have := htG_strict.monotone (show (⟨k.val + 1, by omega⟩ : Fin 394) ≤ ⟨393, by omega⟩ by
        simp [Fin.le_def])
      linarith [htG_last]
    exact ⟨by linarith [hidx_lo k], by linarith [hidx_hi k]⟩
  · intro k₁ k₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : tG ⟨k₁.val + 1, by omega⟩ ≤ tG ⟨k₂.val, by omega⟩ :=
        htG_strict.monotone (show (⟨k₁.val + 1, by omega⟩ : Fin 394) ≤ ⟨k₂.val, by omega⟩ from hlt)
      have := hidx_hi k₁; have := hidx_lo k₂; rw [heq] at *
      linarith
    · have hmono : tG ⟨k₂.val + 1, by omega⟩ ≤ tG ⟨k₁.val, by omega⟩ :=
        htG_strict.monotone (show (⟨k₂.val + 1, by omega⟩ : Fin 394) ≤ ⟨k₁.val, by omega⟩ from hgt)
      have := hidx_hi k₂; have := hidx_lo k₁; rw [heq] at *
      linarith
  · have hterm_le : ∑ k : Fin 393, (2 : ℝ) / (zetaZeroVal (idx k)).im ≤
        ∑ k : Fin 393, (2 : ℝ) / tG ⟨k.val, by omega⟩ := by
      refine Finset.sum_le_sum fun k _ => ?_
      have htG_pos : 0 < tG ⟨k.val, by omega⟩ := by
        have := htG_strict.monotone (show (⟨0, by omega⟩ : Fin 394) ≤ ⟨k.val, by omega⟩ from
          Fin.zero_le _)
        linarith [htG_zero]
      exact div_le_div_of_nonneg_left (by norm_num) htG_pos (hidx_lo k).le
    exact hterm_le.trans turingPts_sumInv

private lemma rh_finset_eq :
    ∃ (idx : Fin 393 → ZetaZeroIdx),
      (∀ k : Fin 393, (zetaZeroVal (idx k)).re = 1 / 2) ∧
      (∀ k : Fin 393, 14 < (zetaZeroVal (idx k)).im ∧ (zetaZeroVal (idx k)).im < 671) ∧
      Function.Injective idx ∧
      (Finset.univ.image idx = (finite_zetaZeroIdx_im_mem_Ioo 0 671).toFinset) ∧
      (∑ k : Fin 393, (2 : ℝ) / (zetaZeroVal (idx k)).im) ≤ 7 / 2 := by
  obtain ⟨idx, hre, him, hinj, hsum⟩ := exists_rh_witness_fin
  refine ⟨idx, hre, him, hinj, ?_, hsum⟩
  have hsub : Finset.univ.image idx ⊆ (finite_zetaZeroIdx_im_mem_Ioo 0 671).toFinset := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨k, _, rfl⟩
    simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ioo]
    exact ⟨by linarith [(him k).1], (him k).2⟩
  have hcard_img : (Finset.univ.image idx).card = 393 := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hcard_F : (finite_zetaZeroIdx_im_mem_Ioo 0 671).toFinset.card = 393 := by
    rw [← zetaZeroCount_eq_card, zetaZeroCount_671]
  exact Finset.eq_of_subset_of_card_le hsub (by omega)

public section

/-- Every nontrivial zero of `riemannZeta` with `|Im ρ| ≤ 671` lies on `Re ρ = 1/2`. -/
theorem zetaZeroVal_re_eq_half_of_abs_im_le_671 {i : ZetaZeroIdx}
    (hγ : |(zetaZeroVal i).im| ≤ 671) :
    (zetaZeroVal i).re = 1 / 2 := by
  have hi_strip := zetaZeroVal_mem_criticalStrip i
  have hζ0 : riemannZeta (zetaZeroVal i) = 0 :=
    (TauCeti.LFunctions.zetaEntireCompletion_eq_zero_iff.mp
      (zetaEntireCompletion_zetaZeroVal i)).1
  exact (_root_.ExplicitPrimeAbundancy.riemannHypothesis_9019
    hζ0 hi_strip.1 (by linarith [hγ])).1

/-- Every nontrivial zero of `riemannZeta` has `14 < |Im ρ|`. -/
theorem fourteen_lt_abs_im_zetaZeroVal (i : ZetaZeroIdx) :
    14 < |(zetaZeroVal i).im| := by
  by_cases hle : |(zetaZeroVal i).im| ≤ 671
  · obtain ⟨idx, _, him, _, hfeq, _⟩ := rh_finset_eq
    have hne0 := zetaZeroVal_im_ne_zero i
    have hne671 := no_zetaZero_im_eq_671 i
    have hlt : |(zetaZeroVal i).im| < 671 := lt_of_le_of_ne hle hne671
    rcases lt_or_gt_of_ne hne0 with hneg | hpos
    · have hmem : zetaZeroConj i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 671).toFinset := by
        simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ioo, zetaZeroVal_zetaZeroConj,
          conj_im]
        rw [abs_of_neg hneg] at hlt
        exact ⟨by linarith, hlt⟩
      rw [← hfeq, Finset.mem_image] at hmem
      obtain ⟨k, _, hk⟩ := hmem
      have h1 := (him k).1
      rw [hk, zetaZeroVal_zetaZeroConj, conj_im] at h1
      rw [abs_of_neg hneg]; linarith
    · have hmem : i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 671).toFinset := by
        simp only [Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ioo]
        rw [abs_of_pos hpos] at hlt
        exact ⟨hpos, hlt⟩
      rw [← hfeq, Finset.mem_image] at hmem
      obtain ⟨k, _, rfl⟩ := hmem
      rw [abs_of_pos hpos]; exact (him k).1
  · linarith

/-- Explicit upper bound `∑_{0 < Im ρ < 671} 2 / Im ρ ≤ 7 / 2`. -/
theorem sum_two_div_im_zetaZeroVal_le_seven_halves :
    ∑ i ∈ (finite_zetaZeroIdx_im_mem_Ioo 0 671).toFinset,
      (2 : ℝ) / (zetaZeroVal i).im ≤ 7 / 2 := by
  obtain ⟨idx, _, _, hinj, hfeq, hsum⟩ := rh_finset_eq
  rw [← hfeq, Finset.sum_image (fun _ _ _ _ h => hinj h)]
  exact hsum

/-- Explicit upper bound `∑_{|Im ρ| ≤ 671} 1 / |Im ρ| ≤ 7 / 2`. -/
theorem sum_inv_abs_im_zetaZeroVal_le_seven_halves :
    ∑ i ∈ (finite_zetaZeroIdx_im_mem_Icc (-671) 671).toFinset,
      (1 : ℝ) / |(zetaZeroVal i).im| ≤ 7 / 2 := by
  let F := (finite_zetaZeroIdx_im_mem_Ioo 0 671).toFinset
  have hval_symm : ∀ j : ZetaZeroIdx, zetaZeroVal (zetaZeroConj.symm j) = conj (zetaZeroVal j) := by
    intro j
    have h := zetaZeroVal_zetaZeroConj (zetaZeroConj.symm j)
    rw [zetaZeroConj.apply_symm_apply] at h
    have h2 := congrArg (starRingEnd ℂ) h
    simpa using h2.symm
  have hunion : (finite_zetaZeroIdx_im_mem_Icc (-671) 671).toFinset = F ∪ F.image zetaZeroConj := by
    ext i
    simp only [F, Finset.mem_union, Finset.mem_image, Finite.mem_toFinset, Set.mem_ofPred_eq,
      mem_Icc, mem_Ioo]
    constructor
    · intro hi
      have hne0 := zetaZeroVal_im_ne_zero i
      have hne671 := no_zetaZero_im_eq_671 i
      have habs : |(zetaZeroVal i).im| < 671 :=
        lt_of_le_of_ne (abs_le.mpr hi) hne671
      rcases lt_or_gt_of_ne hne0 with hneg | hpos
      · right
        refine ⟨zetaZeroConj.symm i, ?_, zetaZeroConj.apply_symm_apply i⟩
        simp only [hval_symm, conj_im]
        rw [abs_of_neg hneg] at habs
        exact ⟨by linarith, habs⟩
      · left
        rw [abs_of_pos hpos] at habs
        exact ⟨hpos, habs⟩
    · rintro (h | ⟨j, hj, rfl⟩)
      · exact ⟨by linarith [h.1], h.2.le⟩
      · simp only [zetaZeroVal_zetaZeroConj, conj_im]
        exact ⟨by linarith [hj.2], by linarith [hj.1]⟩
  have hdisj : Disjoint F (F.image zetaZeroConj) := by
    rw [Finset.disjoint_left]
    intro i hi1 hi2
    rcases Finset.mem_image.mp hi2 with ⟨j, hj, rfl⟩
    simp only [F, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ioo,
      zetaZeroVal_zetaZeroConj, conj_im] at hi1 hj
    linarith
  have hinj_conj : Function.Injective zetaZeroConj := zetaZeroConj.injective
  rw [hunion, Finset.sum_union hdisj, Finset.sum_image (fun _ _ _ _ h => hinj_conj h)]
  have hsum_eq : ∑ i ∈ F, (1 : ℝ) / |(zetaZeroVal i).im| +
      ∑ i ∈ F, (1 : ℝ) / |(zetaZeroVal (zetaZeroConj i)).im| =
      ∑ i ∈ F, (2 : ℝ) / (zetaZeroVal i).im := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [F, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Ioo] at hi
    rw [zetaZeroVal_zetaZeroConj, conj_im, abs_neg, abs_of_pos hi.1]
    ring
  rw [hsum_eq]
  exact sum_two_div_im_zetaZeroVal_le_seven_halves

end

end Complex
