/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.HadamardZeta
public import TauCeti.Analysis.SpecialFunctions.Gamma.LogDeriv
public import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
public import TauCeti.Analysis.Meromorphic.Counting.Jensen
public import Mathlib.NumberTheory.LSeries.Dirichlet

import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.Basic

/-!
# Partial-Fraction Expansion and Bounds for `-ζ'/ζ`

This module derives the Hadamard partial-fraction expansion of `-ζ'/ζ(s)` from the symmetric
factorization of `ξ` established in `HadamardZeta`, together with the Stechkin real-part identity
for `Re s > 1`, Jensen local zero-density bounds on unit horizontal strips, and the horizontal-line
`O((log T)^2)` bound needed for contour shifts in the explicit formula.

## Main Results

* `Complex.zetaEntireCompletion_eq_mul_riemannZeta` — `ξ(s) = s (s - 1) Γℝ(s) ζ(s)` away from poles.
* `Complex.neg_logDeriv_riemannZeta_eq_hadamard` — symmetric partial fraction for `-ζ'/ζ(s)`.
* `Complex.re_neg_logDeriv_riemannZeta_eq_tsum` and
  `Complex.re_neg_logDeriv_riemannZeta_eq_stechkin` — real-part identities for `Re s > 1`.
* `Complex.zeroCount_strip_unit_le` and `Complex.exists_zeroCount_strip_unit_le` — local zero count
  in unit horizontal strips `Im ρ ∈ [T, T + 1]`.
* `Complex.exists_horizontal_neg_logDeriv_riemannZeta_bound` — existence of good horizontal lines
  `T' ∈ [T, T + 1]` on which `‖-ζ'/ζ(σ + i T')‖ ≤ C (log T')^2` uniformly for `σ ∈ [-1, 2]`.
-/

public section

open Complex Filter Metric Set Topology
open scoped LSeries.notation

namespace Complex

private lemma Gammaℝ_ne_zero_of_ne_neg_two_mul {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    Gammaℝ s ≠ 0 := by
  rw [Gammaℝ_def]
  refine mul_ne_zero (by simp [Real.pi_ne_zero]) (Gamma_ne_zero fun m hm ↦ hs m ?_)
  linear_combination 2 * hm

private lemma differentiableAt_Gammaℝ_of_ne_neg_two_mul {s : ℂ} (hs : ∀ n : ℕ, s ≠ -(2 * n)) :
    DifferentiableAt ℂ Gammaℝ s := by
  have hh : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := fun m hm ↦ hs m (by linear_combination 2 * hm)
  rw [show Gammaℝ = fun z : ℂ ↦ (Real.pi : ℂ) ^ (-z / 2) * Gamma (z / 2) from funext Gammaℝ_def]
  have hp := (((hasDerivAt_id' s).neg.div_const 2).const_cpow
    (Or.inl (ofReal_ne_zero.mpr Real.pi_ne_zero))).differentiableAt
  exact hp.mul ((differentiableAt_Gamma _ hh).comp s (by fun_prop))

/-- Away from `1` and the nonpositive even integers, `ξ(s) = s (s - 1) Γℝ(s) ζ(s)`. -/
theorem zetaEntireCompletion_eq_mul_riemannZeta {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(2 * n)) (hs1 : s ≠ 1) :
    TauCeti.LFunctions.zetaEntireCompletion s = s * (s - 1) * Gammaℝ s * riemannZeta s := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_ne_neg_two_mul hs
  rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hs0 hs1, riemannZeta_def_of_ne_zero hs0,
    mul_assoc (s * (s - 1)), mul_div_cancel₀ _ hG]

/-- Symmetric Hadamard partial-fraction expansion for `-ζ'/ζ(s)` away from `1`, the trivial
zeros/poles `-(2n)`, and the nontrivial zeros of `ζ`. -/
theorem neg_logDeriv_riemannZeta_eq_hadamard {s : ℂ}
    (hs : ∀ n : ℕ, s ≠ -(2 * n)) (hs1 : s ≠ 1) (hζ : riemannZeta s ≠ 0) :
    -logDeriv riemannZeta s =
      (s - 1)⁻¹ + s⁻¹ - (Real.log Real.pi : ℂ) / 2 + digamma (s / 2) / 2 -
        (1 / 2 : ℂ) * ∑' i : ZetaZeroIdx,
          ((s - zetaZeroVal i)⁻¹ + (s - (1 - zetaZeroVal i))⁻¹) := by
  have hs0 : s ≠ 0 := by simpa using hs 0
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_ne_neg_two_mul hs
  have hdiffG : DifferentiableAt ℂ Gammaℝ s := differentiableAt_Gammaℝ_of_ne_neg_two_mul hs
  have hdiffζ : DifferentiableAt ℂ riemannZeta s := differentiableAt_riemannZeta hs1
  have hξ : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 := by
    rw [zetaEntireCompletion_eq_mul_riemannZeta hs hs1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hG) hζ
  have hfeq : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 s]
      fun z : ℂ ↦ z * (z - 1) * Gammaℝ z * riemannZeta z := by
    have h0 : ∀ᶠ z in 𝓝 s, z ≠ 0 := continuousAt_id.eventually_ne hs0
    have h1 : ∀ᶠ z in 𝓝 s, z ≠ 1 := continuousAt_id.eventually_ne hs1
    have h2 : ∀ᶠ z in 𝓝 s, Gammaℝ z ≠ 0 := hdiffG.continuousAt.eventually_ne hG
    filter_upwards [h0, h1, h2] with z hz0 hz1 hzG
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1, riemannZeta_def_of_ne_zero hz0,
      mul_assoc (z * (z - 1)), mul_div_cancel₀ _ hzG]
  have hlog_eq : logDeriv TauCeti.LFunctions.zetaEntireCompletion s =
      logDeriv (fun z : ℂ ↦ z * (z - 1) * Gammaℝ z * riemannZeta z) s := by
    rw [logDeriv_apply, logDeriv_apply, hfeq.deriv_eq, hfeq.self_of_nhds]
  have h12 : logDeriv (fun z : ℂ ↦ z * (z - 1) * Gammaℝ z * riemannZeta z) s =
      s⁻¹ + (s - 1)⁻¹ + logDeriv Gammaℝ s + logDeriv riemannZeta s := by
    have hmul1 := logDeriv_fun_mul (f := fun z : ℂ ↦ z * (z - 1) * Gammaℝ z)
      (g := riemannZeta) s (mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hG) hζ
      (((differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))).mul
        hdiffG)) hdiffζ
    have hmul2 := logDeriv_fun_mul (f := fun z : ℂ ↦ z * (z - 1)) (g := Gammaℝ) s
      (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hG
      (differentiableAt_id.mul (differentiableAt_id.sub (differentiableAt_const 1))) hdiffG
    have hmul3 := logDeriv_fun_mul (f := fun z : ℂ ↦ z) (g := fun z : ℂ ↦ z - 1) s
      hs0 (sub_ne_zero.mpr hs1) differentiableAt_id
      (differentiableAt_id.sub (differentiableAt_const 1))
    have hsub : logDeriv (fun z : ℂ ↦ z - 1) s = (s - 1)⁻¹ := by
      rw [logDeriv_apply, deriv_sub_const, deriv_id'', one_div]
    have hid : logDeriv (fun z : ℂ ↦ z) s = s⁻¹ := by
      rw [logDeriv_apply, deriv_id'', one_div]
    rw [hmul1, hmul2, hmul3, hid, hsub]
  have hsum := logDeriv_zetaEntireCompletion_eq_half_tsum hξ
  rw [hlog_eq, h12, Complex.logDeriv_Gammaℝ hs] at hsum
  linear_combination -hsum

/-- For `Re s > 1`, the real parts `Re (1 / (s - ρ))` are summable over all nontrivial zeros. -/
theorem summable_re_inv_sub_zetaZeroVal {s : ℂ} (hs : 1 < s.re) :
    Summable (fun i : ZetaZeroIdx ↦ ((s - zetaZeroVal i)⁻¹).re) := by
  have hξ : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
    TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_one_le_re hs.le
  have hpair : Summable (fun i : ZetaZeroIdx ↦
      ((s - zetaZeroVal i)⁻¹ + (s - (1 - zetaZeroVal i))⁻¹).re) :=
    Complex.reCLM.summable (summable_zetaZero_pair hξ)
  refine hpair.of_nonneg_of_le (fun i ↦ ?_) (fun i ↦ ?_)
  · have hre : 0 < (s - zetaZeroVal i).re := by
      simp only [sub_re]; linarith [(zetaZeroVal_mem_criticalStrip i).2.1]
    rw [Complex.inv_re]
    exact div_nonneg hre.le (Complex.normSq_nonneg _)
  · have hre2 : 0 < (s - (1 - zetaZeroVal i)).re := by
      simp only [sub_re, one_re]; linarith [(zetaZeroVal_mem_criticalStrip i).1]
    have hnn2 : 0 ≤ ((s - (1 - zetaZeroVal i))⁻¹).re := by
      rw [Complex.inv_re]
      exact div_nonneg hre2.le (Complex.normSq_nonneg _)
    simp only [add_re]
    linarith

/-- Real-part Hadamard expansion of `-ζ'/ζ(s)` for `Re s > 1`. -/
theorem re_neg_logDeriv_riemannZeta_eq_tsum {s : ℂ} (hs : 1 < s.re) :
    (-logDeriv riemannZeta s).re =
      ((s - 1)⁻¹).re + (s⁻¹).re - Real.log Real.pi / 2 + (digamma (s / 2)).re / 2 -
        ∑' i : ZetaZeroIdx, ((s - zetaZeroVal i)⁻¹).re := by
  have hnp : ∀ n : ℕ, s ≠ -(2 * n) := by
    intro n hn
    have hre := congrArg Complex.re hn
    simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im,
      mul_zero, sub_zero] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hs1 : s ≠ 1 := fun h ↦ by simp [h] at hs
  have hξ : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 :=
    TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_one_le_re hs.le
  have hζ : riemannZeta s ≠ 0 :=
    fun h0 ↦ hξ (TauCeti.LFunctions.zetaEntireCompletion_eq_zero_iff.mpr ⟨h0, by linarith⟩)
  have hhad := congrArg Complex.re (neg_logDeriv_riemannZeta_eq_hadamard hnp hs1 hζ)
  have htsum_re : ((1 / 2 : ℂ) * ∑' i : ZetaZeroIdx,
        ((s - zetaZeroVal i)⁻¹ + (s - (1 - zetaZeroVal i))⁻¹)).re =
      (1 / 2 : ℝ) * ∑' i : ZetaZeroIdx,
        (((s - zetaZeroVal i)⁻¹).re + ((s - (1 - zetaZeroVal i))⁻¹).re) := by
    have h1 : ((1 / 2 : ℂ) * ∑' i : ZetaZeroIdx,
          ((s - zetaZeroVal i)⁻¹ + (s - (1 - zetaZeroVal i))⁻¹)).re =
        (1 / 2 : ℝ) * (∑' i : ZetaZeroIdx,
          ((s - zetaZeroVal i)⁻¹ + (s - (1 - zetaZeroVal i))⁻¹)).re := by
      simp [div_eq_mul_inv]
    rw [h1, ← Complex.reCLM_apply, Complex.reCLM.map_tsum (summable_zetaZero_pair hξ)]
    rfl
  have hsum1 := summable_re_inv_sub_zetaZeroVal hs
  have hsum2 : Summable (fun i : ZetaZeroIdx ↦ ((s - (1 - zetaZeroVal i))⁻¹).re) := by
    have hcomp := hsum1.comp_injective zetaZeroOneSub.injective
    refine hcomp.congr fun i ↦ ?_
    simp [zetaZeroVal_zetaZeroOneSub]
  have heq2 : (∑' i : ZetaZeroIdx, ((s - (1 - zetaZeroVal i))⁻¹).re) =
      ∑' i : ZetaZeroIdx, ((s - zetaZeroVal i)⁻¹).re := by
    rw [← zetaZeroOneSub.tsum_eq (fun i ↦ ((s - zetaZeroVal i)⁻¹).re)]
    congr 1; ext i; simp [zetaZeroVal_zetaZeroOneSub]
  have htsum_eq : (1 / 2 : ℝ) * ∑' i : ZetaZeroIdx,
        (((s - zetaZeroVal i)⁻¹).re + ((s - (1 - zetaZeroVal i))⁻¹).re) =
      ∑' i : ZetaZeroIdx, ((s - zetaZeroVal i)⁻¹).re := by
    rw [hsum1.tsum_add hsum2, heq2]; ring
  simp only [sub_re, add_re, div_ofNat_re, ofReal_re] at hhad
  rw [htsum_re, htsum_eq] at hhad
  exact hhad

/-- Stechkin-paired real-part Hadamard expansion of `-ζ'/ζ(s)` for `Re s > 1`, pairing each zero
`ρ = β + i γ` with `1 - conj ρ = (1 - β) + i γ`. -/
theorem re_neg_logDeriv_riemannZeta_eq_stechkin {s : ℂ} (hs : 1 < s.re) :
    (-logDeriv riemannZeta s).re =
      ((s - 1)⁻¹).re + (s⁻¹).re - Real.log Real.pi / 2 + (digamma (s / 2)).re / 2 -
        (1 / 2 : ℝ) * ∑' i : ZetaZeroIdx,
          (((s - zetaZeroVal i)⁻¹).re + ((s - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re) := by
  have hsum1 := summable_re_inv_sub_zetaZeroVal hs
  have hsum2 : Summable (fun i : ZetaZeroIdx ↦
      ((s - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re) := by
    refine (hsum1.comp_injective zetaZeroOneSubConj.injective).congr fun i ↦ ?_
    simp [zetaZeroVal_zetaZeroOneSubConj]
  have heq2 : (∑' i : ZetaZeroIdx, ((s - (1 - starRingEnd ℂ (zetaZeroVal i)))⁻¹).re) =
      ∑' i : ZetaZeroIdx, ((s - zetaZeroVal i)⁻¹).re := by
    rw [← zetaZeroOneSubConj.tsum_eq (fun i ↦ ((s - zetaZeroVal i)⁻¹).re)]
    congr 1; ext i; simp [zetaZeroVal_zetaZeroOneSubConj]
  rw [re_neg_logDeriv_riemannZeta_eq_tsum hs, hsum1.tsum_add hsum2, heq2]
  ring

/-- Uniform bound on `-ζ'/ζ(s)` on the half-plane `Re s ≥ 2` via the von Mangoldt Dirichlet
series. -/
theorem norm_neg_logDeriv_riemannZeta_le_of_two_le_re {s : ℂ} (hs : 2 ≤ s.re) :
    ‖-logDeriv riemannZeta s‖ ≤ (-logDeriv riemannZeta 2).re := by
  simpa using TauCeti.norm_logDeriv_riemannZeta_le_of_le_re (σ := 2) (by norm_num) hs

/-! ### Local Zero-Density Bounds in Unit Horizontal Strips -/

/-- Only finitely many nontrivial zeros have imaginary part in any compact interval `[a, b]`. -/
theorem finite_zetaZeroIdx_im_mem_Icc (a b : ℝ) :
    {i : ZetaZeroIdx | (zetaZeroVal i).im ∈ Set.Icc a b}.Finite := by
  refine (finite_zetaZeroIdx_norm_le (1 + max |a| |b|)).subset fun i hi ↦ ?_
  have hstrip := zetaZeroVal_mem_criticalStrip i
  have hre : |(zetaZeroVal i).re| ≤ 1 := by
    rw [abs_of_pos hstrip.1]; exact hstrip.2.1.le
  have him : |(zetaZeroVal i).im| ≤ max |a| |b| := by
    rw [abs_le]
    exact ⟨by linarith [hi.1, neg_abs_le a, le_max_left |a| |b|],
      by linarith [hi.2, le_abs_self b, le_max_right |a| |b|]⟩
  calc ‖zetaZeroVal i‖ ≤ |(zetaZeroVal i).re| + |(zetaZeroVal i).im| :=
        Complex.norm_le_abs_re_add_abs_im _
    _ ≤ 1 + max |a| |b| := add_le_add hre him

private lemma analyticOnNhd_riemannZeta_compl_one :
    AnalyticOnNhd ℂ riemannZeta {z : ℂ | z ≠ 1} :=
  DifferentiableOn.analyticOnNhd
    (fun _ hz ↦ (differentiableAt_riemannZeta hz).differentiableWithinAt) isOpen_ne

private lemma divisor_zetaEntireCompletion_eq_riemannZeta {s : ℂ} {U : Set ℂ}
    (hre : 0 < s.re) (hs1 : s ≠ 1) (hsU : s ∈ U) (hU : AnalyticOnNhd ℂ riemannZeta U) :
    MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ s =
      MeromorphicOn.divisor riemannZeta U s := by
  have hs0 : s ≠ 0 := fun h ↦ by simp [h] at hre
  have hnp : ∀ n : ℕ, s ≠ -(2 * n) := by
    intro n hn
    have h := congrArg Complex.re hn
    simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hG : Gammaℝ s ≠ 0 := Gammaℝ_ne_zero_of_re_pos hre
  let g : ℂ → ℂ := fun z ↦ z * (z - 1) * Gammaℝ z
  have hg_an : AnalyticAt ℂ g s := by
    have hG_an : AnalyticAt ℂ Gammaℝ s := by
      have h := (differentiable_Gammaℝ_inv.analyticAt s).inv (inv_ne_zero hG)
      rwa [show (fun z ↦ (Gammaℝ z)⁻¹)⁻¹ = Gammaℝ from funext (fun z ↦ inv_inv _)] at h
    exact (analyticAt_id.mul (analyticAt_id.sub analyticAt_const)).mul hG_an
  have hgs : g s ≠ 0 := mul_ne_zero (mul_ne_zero hs0 (sub_ne_zero.mpr hs1)) hG
  have hfeq : TauCeti.LFunctions.zetaEntireCompletion =ᶠ[𝓝 s] fun z ↦ g z * riemannZeta z := by
    have h0 : ∀ᶠ z in 𝓝 s, z ≠ 0 := continuousAt_id.eventually_ne hs0
    have h1 : ∀ᶠ z in 𝓝 s, z ≠ 1 := continuousAt_id.eventually_ne hs1
    have h2 : ∀ᶠ z in 𝓝 s, Gammaℝ z ≠ 0 :=
      (differentiableAt_Gammaℝ_of_ne_neg_two_mul hnp).continuousAt.eventually_ne hG
    filter_upwards [h0, h1, h2] with z hz0 hz1 hzG
    rw [TauCeti.LFunctions.zetaEntireCompletion_eq_mul hz0 hz1, riemannZeta_def_of_ne_zero hz0,
      mul_assoc (z * (z - 1)), mul_div_cancel₀ _ hzG]
  have hξ_an : AnalyticOnNhd ℂ TauCeti.LFunctions.zetaEntireCompletion Set.univ :=
    fun z _ ↦ TauCeti.LFunctions.differentiable_zetaEntireCompletion.analyticAt z
  rw [hξ_an.meromorphicOn.divisor_apply (mem_univ s), hU.meromorphicOn.divisor_apply hsU]
  have hord : meromorphicOrderAt TauCeti.LFunctions.zetaEntireCompletion s =
      meromorphicOrderAt riemannZeta s := by
    rw [meromorphicOrderAt_congr (hfeq.filter_mono nhdsWithin_le_nhds),
      fun_meromorphicOrderAt_mul hg_an.meromorphicAt (hU s hsU).meromorphicAt,
      hg_an.meromorphicOrderAt_eq, hg_an.analyticOrderAt_eq_zero.mpr hgs]
    change (0 : WithTop ℤ) + meromorphicOrderAt riemannZeta s = meromorphicOrderAt riemannZeta s
    exact zero_add _
  rw [hord]

/-- Explicit Jensen upper bound on the number of nontrivial zeros (with multiplicity) in any unit
horizontal strip `Im ρ ∈ [T, T + 1]` for `T ≥ 2`. -/
theorem zeroCount_strip_unit_le {T : ℝ} (hT : 2 ≤ T) :
    ((finite_zetaZeroIdx_im_mem_Icc T (T + 1)).toFinset.card : ℝ) ≤
      13 * Real.log (36 * (T + 7)) := by
  let F := (finite_zetaZeroIdx_im_mem_Icc T (T + 1)).toFinset
  let F_ge := F.filter (fun i ↦ (1 : ℝ) / 2 ≤ (zetaZeroVal i).re)
  let F_lt := F.filter (fun i ↦ ¬((1 : ℝ) / 2 ≤ (zetaZeroVal i).re))
  have hF_split : F.card = F_ge.card + F_lt.card := by
    simpa [F_ge, F_lt] using
      (Finset.sum_filter_add_sum_filter_not F (fun i ↦ (1 : ℝ) / 2 ≤ (zetaZeroVal i).re)
        (fun _ ↦ (1 : ℕ))).symm
  have hF_lt_le : F_lt.card ≤ F_ge.card := by
    refine Finset.card_le_card_of_injOn (fun i ↦ zetaZeroOneSubConj i) (fun i hi ↦ ?_)
      (fun i _ j _ hij ↦ zetaZeroOneSubConj.injective hij)
    simp only [Finset.mem_coe, F_lt, F_ge, Finset.mem_filter, F, Finite.mem_toFinset,
      Set.mem_ofPred_eq] at hi ⊢
    rw [zetaZeroVal_zetaZeroOneSubConj]
    refine ⟨?_, ?_⟩
    · simpa [sub_im] using hi.1
    · simp only [sub_re, one_re, conj_re]; linarith [hi.2]
  have hF_le : F.card ≤ 2 * F_ge.card := by omega
  let c : ℂ := (2 : ℂ) + ((T + 1 / 2 : ℝ) : ℂ) * I
  let r : ℝ := 8 / 5
  let R : ℝ := 19 / 10
  let S : Set ℂ := {z : ℂ | (1 : ℝ) / 2 ≤ z.re ∧ z.re < 1 ∧ z.im ∈ Set.Icc T (T + 1)}
  have hc_re : c.re = 2 := by simp [c]
  have hc_im : c.im = T + 1 / 2 := by simp [c]
  have hball_ne1 : ∀ z ∈ closedBall c R, z ≠ 1 := by
    intro z hz h1
    rw [mem_closedBall, dist_eq_norm, h1] at hz
    have him : |(1 - c).im| ≤ ‖(1 : ℂ) - c‖ := Complex.abs_im_le_norm _
    have h1im : (1 - c).im = -(T + 1 / 2) := by simp [c]
    rw [h1im, abs_neg, abs_of_pos (by linarith)] at him
    dsimp [R] at hz
    linarith
  have hU : AnalyticOnNhd ℂ riemannZeta (closedBall c R) :=
    analyticOnNhd_riemannZeta_compl_one.mono hball_ne1
  have hS_sub : S ⊆ closedBall c r := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm]
    have hre : |z.re - 2| ≤ 3 / 2 := by rw [abs_le]; constructor <;> linarith [hz.1, hz.2.1]
    have him : |z.im - (T + 1 / 2)| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [hz.2.2.1, hz.2.2.2]
    have hsq : ‖z - c‖ ^ 2 ≤ r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hzre : (z - c).re = z.re - 2 := by simp [c]
      have hzim : (z - c).im = z.im - (T + 1 / 2) := by simp [c]
      rw [hzre, hzim]
      have h1 : (z.re - 2) * (z.re - 2) ≤ (3 / 2 : ℝ) ^ 2 := by
        nlinarith [sq_abs (z.re - 2), abs_nonneg (z.re - 2)]
      have h2 : (z.im - (T + 1 / 2)) * (z.im - (T + 1 / 2)) ≤ (1 / 2 : ℝ) ^ 2 := by
        nlinarith [sq_abs (z.im - (T + 1 / 2)), abs_nonneg (z.im - (T + 1 / 2))]
      dsimp [r]; linarith
    dsimp [r] at hsq ⊢
    nlinarith [norm_nonneg (z - c)]
  have hM_bd : ∀ z ∈ sphere c R, ‖riemannZeta z‖ ≤ 12 * (T + 7) := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    have hre_diff : |z.re - 2| ≤ 19 / 10 := by
      have h := Complex.abs_re_le_norm (z - c)
      rw [sub_re, hc_re, hz] at h; exact h
    have him_diff : |z.im - (T + 1 / 2)| ≤ 19 / 10 := by
      have h := Complex.abs_im_le_norm (z - c)
      rw [sub_im, hc_im, hz] at h; exact h
    have hz_re : (1 : ℝ) / 10 ≤ z.re := by linarith [(abs_le.mp hre_diff).1]
    have hz_im : (3 : ℝ) / 5 ≤ z.im := by linarith [(abs_le.mp him_diff).1]
    have hz1 : (1 : ℝ) / 2 ≤ ‖z - 1‖ := by
      have h := Complex.abs_im_le_norm (z - 1)
      have h1 : (z - 1).im = z.im := by simp
      rw [h1, abs_of_pos (by linarith)] at h
      linarith
    have hc_norm : ‖c‖ ≤ T + 5 / 2 := by
      have h := Complex.norm_le_abs_re_add_abs_im c
      rw [hc_re, hc_im, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (by linarith : 0 < T + 1 / 2)] at h
      linarith
    have hz_norm : ‖z‖ ≤ T + 5 := by
      calc ‖z‖ = ‖(z - c) + c‖ := by ring_nf
        _ ≤ ‖z - c‖ + ‖c‖ := norm_add_le _ _
        _ ≤ 19 / 10 + (T + 5 / 2) := by rw [hz]; dsimp [R]; linarith
        _ ≤ T + 5 := by linarith
    exact (norm_riemannZeta_le_twelve_mul hz_re hz1).trans (by linarith)
  have hfc_ge : (1 : ℝ) / 3 ≤ ‖riemannZeta c‖ :=
    (re_riemannZeta_ge_one_third (by rw [hc_re])).trans (Complex.re_le_norm _)
  have hfc_ne : riemannZeta c ≠ 0 := norm_pos_iff.mp (by linarith)
  have hcard_eq : F_ge.card = TauCeti.zeroCount riemannZeta (closedBall c R) S := by
    let P : Finset ZetaZeroSupport := F_ge.image Sigma.fst
    have hFge_eq : F_ge = P.sigma (fun _ ↦ Finset.univ) := by
      ext ⟨ρ, k⟩
      simp only [Finset.mem_sigma, Finset.mem_univ, and_true, P, Finset.mem_image]
      constructor
      · intro h; exact ⟨⟨ρ, k⟩, h, rfl⟩
      · rintro ⟨⟨ρ', k'⟩, h, rfl⟩
        simpa only [F_ge, Finset.mem_filter, F, Finite.mem_toFinset, Set.mem_ofPred_eq,
          zetaZeroVal_def] using h
    have hFge_card : F_ge.card = ∑ ρ ∈ P, zetaZeroMult ρ := by
      rw [hFge_eq, Finset.card_sigma]
      exact Finset.sum_congr rfl fun ρ _ ↦ Finset.card_fin _
    let Q : Finset ℂ := P.image Subtype.val
    have hQ_sub : (Q : Set ℂ) ⊆ S := by
      intro z hz
      simp only [Finset.mem_coe, Q, Finset.mem_image, P, F_ge, Finset.mem_filter, F,
        Finite.mem_toFinset, Set.mem_ofPred_eq] at hz
      rcases hz with ⟨ρ, ⟨i, hi, rfl⟩, rfl⟩
      have hstrip := zetaZeroVal_mem_criticalStrip i
      rw [← zetaZeroVal_def i]
      exact ⟨hi.2, hstrip.2.1, hi.1⟩
    have hsupp_sub : ∀ z, z ∈ S ∧ (MeromorphicOn.divisor riemannZeta (closedBall c R) z).toNat ≠ 0 →
        z ∈ Q := by
      intro z ⟨hzS, hdiv_ne⟩
      have hz_re : 0 < z.re := by linarith [hzS.1]
      have hz_ne1 : z ≠ 1 := fun h ↦ by
        have hlt := hzS.2.1; rw [h, one_re] at hlt; linarith
      have hdeq := divisor_zetaEntireCompletion_eq_riemannZeta hz_re hz_ne1
        (closedBall_subset_closedBall (by norm_num : r ≤ R) (hS_sub hzS)) hU
      have hξ_div :
          MeromorphicOn.divisor TauCeti.LFunctions.zetaEntireCompletion Set.univ z ≠ 0 := by
        intro h0
        rw [h0] at hdeq
        exact hdiv_ne (by simp [← hdeq])
      let ρ : ZetaZeroSupport := ⟨z, hξ_div⟩
      have hpos := zetaZeroMult_pos ρ
      have hi : (⟨ρ, ⟨0, hpos⟩⟩ : ZetaZeroIdx) ∈ F_ge := by
        simp only [F_ge, Finset.mem_filter, F, Finite.mem_toFinset, Set.mem_ofPred_eq,
          zetaZeroVal_def]
        exact ⟨hzS.2.2, hzS.1⟩
      exact Finset.mem_image.mpr ⟨ρ, Finset.mem_image.mpr ⟨⟨ρ, ⟨0, hpos⟩⟩, hi, rfl⟩, rfl⟩
    rw [hFge_card, TauCeti.zeroCount_def,
      finsum_mem_eq_sum_of_subset _ (t := Q) (fun z hz ↦ hsupp_sub z ⟨hz.1, hz.2⟩) hQ_sub,
      Finset.sum_image (fun a _ b _ h ↦ Subtype.ext h)]
    refine Finset.sum_congr rfl fun ρ hρ ↦ ?_
    have hzS : (ρ : ℂ) ∈ S := hQ_sub (Finset.mem_image_of_mem _ hρ)
    rw [zetaZeroMult_def, divisor_zetaEntireCompletion_eq_riemannZeta (by linarith [hzS.1])
      (fun h ↦ by have hlt := hzS.2.1; rw [h, one_re] at hlt; linarith)
      (closedBall_subset_closedBall (by norm_num : r ≤ R) (hS_sub hzS)) hU]
  have hjensen := hU.zeroCount_le (by norm_num : (0 : ℝ) < r) (by norm_num : r < R)
    (by linarith : (1 : ℝ) ≤ 12 * (T + 7)) hfc_ne hM_bd (closedBall c R) hS_sub
  rw [← hcard_eq] at hjensen
  have hnum : Real.log (12 * (T + 7) / ‖riemannZeta c‖) ≤ Real.log (36 * (T + 7)) := by
    refine Real.log_le_log (div_pos (by linarith) (by linarith)) ?_
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hden : (3 : ℝ) / 19 ≤ Real.log (R / r) := by
    have hRr : R / r = 19 / 16 := by dsimp [R, r]; norm_num
    rw [hRr]
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 19 / 16)
    linarith
  have hlog_pos : 0 < Real.log (36 * (T + 7)) := Real.log_pos (by linarith)
  have hFge_bd : (F_ge.card : ℝ) ≤ (19 / 3 : ℝ) * Real.log (36 * (T + 7)) := by
    refine hjensen.trans ?_
    calc Real.log (12 * (T + 7) / ‖riemannZeta c‖) / Real.log (R / r)
        ≤ Real.log (36 * (T + 7)) / (3 / 19) :=
          div_le_div₀ hlog_pos.le hnum (by norm_num) hden
      _ = (19 / 3 : ℝ) * Real.log (36 * (T + 7)) := by ring
  calc (F.card : ℝ) ≤ 2 * (F_ge.card : ℝ) := by exact_mod_cast hF_le
    _ ≤ 2 * ((19 / 3 : ℝ) * Real.log (36 * (T + 7))) := by linarith
    _ ≤ 13 * Real.log (36 * (T + 7)) := by linarith

/-- Uniform logarithmic bound on the number of nontrivial zeros in every unit horizontal strip
`Im ρ ∈ [t, t + 1]`, for all `t ∈ ℝ`. -/
theorem exists_zeroCount_strip_unit_le :
    ∃ C > 0, ∀ t : ℝ,
      ((finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset.card : ℝ) ≤ C * Real.log (|t| + 6) := by
  let N₀ := (finite_zetaZeroIdx_im_mem_Icc (-3) 3).toFinset.card
  refine ⟨max 39 ((N₀ : ℝ) + 1), by positivity, fun t ↦ ?_⟩
  have hlog_ge1 : 1 ≤ Real.log (|t| + 6) := by
    have h6 : Real.exp 1 ≤ |t| + 6 := by
      linarith [Real.exp_one_lt_d9, abs_nonneg t]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (|t| + 6) := Real.log_le_log (Real.exp_pos 1) h6
  by_cases ht2 : 2 ≤ t
  · have h36 : 36 * (t + 7) ≤ (|t| + 6) ^ 3 := by
      rw [abs_of_nonneg (by linarith)]
      have hsq : 64 ≤ (t + 6) ^ 2 := by nlinarith
      nlinarith
    have hlog : Real.log (36 * (t + 7)) ≤ 3 * Real.log (|t| + 6) := by
      calc Real.log (36 * (t + 7)) ≤ Real.log ((|t| + 6) ^ 3) :=
            Real.log_le_log (by linarith) h36
        _ = 3 * Real.log (|t| + 6) := by rw [Real.log_pow]; norm_num
    calc ((finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset.card : ℝ)
        ≤ 13 * Real.log (36 * (t + 7)) := zeroCount_strip_unit_le ht2
      _ ≤ 39 * Real.log (|t| + 6) := by linarith
      _ ≤ max 39 ((N₀ : ℝ) + 1) * Real.log (|t| + 6) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  · by_cases htm3 : t ≤ -3
    · have hcard_le : (finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset.card ≤
          (finite_zetaZeroIdx_im_mem_Icc (-t - 1) (-t - 1 + 1)).toFinset.card := by
        refine Finset.card_le_card_of_injOn (fun i ↦ zetaZeroConj i) (fun i hi ↦ ?_)
          (fun i _ j _ hij ↦ zetaZeroConj.injective hij)
        simp only [Finset.mem_coe, Finite.mem_toFinset, Set.mem_ofPred_eq,
          zetaZeroVal_zetaZeroConj, conj_im] at hi ⊢
        exact ⟨by linarith [hi.2], by linarith [hi.1]⟩
      have h36 : 36 * (-t - 1 + 7) ≤ (|t| + 6) ^ 3 := by
        rw [abs_of_nonpos (by linarith)]
        have hsq : 81 ≤ (-t + 6) ^ 2 := by nlinarith
        nlinarith
      have hlog : Real.log (36 * (-t - 1 + 7)) ≤ 3 * Real.log (|t| + 6) := by
        calc Real.log (36 * (-t - 1 + 7)) ≤ Real.log ((|t| + 6) ^ 3) :=
              Real.log_le_log (by linarith) h36
          _ = 3 * Real.log (|t| + 6) := by rw [Real.log_pow]; norm_num
      calc ((finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset.card : ℝ)
          ≤ ((finite_zetaZeroIdx_im_mem_Icc (-t - 1) (-t - 1 + 1)).toFinset.card : ℝ) := by
            exact_mod_cast hcard_le
        _ ≤ 13 * Real.log (36 * (-t - 1 + 7)) := zeroCount_strip_unit_le (by linarith)
        _ ≤ 39 * Real.log (|t| + 6) := by linarith
        _ ≤ max 39 ((N₀ : ℝ) + 1) * Real.log (|t| + 6) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    · have hsub : (finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset ⊆
          (finite_zetaZeroIdx_im_mem_Icc (-3) 3).toFinset := by
        intro i hi
        simp only [Finite.mem_toFinset, Set.mem_ofPred_eq] at hi ⊢
        exact ⟨by linarith [hi.1], by linarith [hi.2]⟩
      have hle : ((finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset.card : ℝ) ≤ (N₀ : ℝ) := by
        dsimp [N₀]
        exact_mod_cast Finset.card_le_card hsub
      calc ((finite_zetaZeroIdx_im_mem_Icc t (t + 1)).toFinset.card : ℝ)
          ≤ (N₀ : ℝ) := hle
        _ ≤ ((N₀ : ℝ) + 1) * Real.log (|t| + 6) := by nlinarith
        _ ≤ max 39 ((N₀ : ℝ) + 1) * Real.log (|t| + 6) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith)

/-! ### Horizontal-Line `O((log T)^2)` Bound for `-ζ'/ζ` -/

private lemma norm_digamma_half_le {σ T' : ℝ} (hσ : σ ∈ Set.Icc (-1 : ℝ) 2) (hT' : 10 ≤ T') :
    ‖digamma (((σ : ℂ) + (T' : ℂ) * I) / 2)‖ ≤ Real.log T' + Real.pi + 2 := by
  let s : ℂ := (σ : ℂ) + (T' : ℂ) * I
  let w : ℂ := s / 2 + 1
  have hw_re : (1 : ℝ) / 2 ≤ w.re := by
    have : w.re = σ / 2 + 1 := by simp [w, s]
    linarith [hσ.1]
  have hw_im : w.im = T' / 2 := by simp [w, s]
  have hs_im : s.im = T' := by simp [s]
  have hw_norm_ge : T' / 2 ≤ ‖w‖ := by
    have h := Complex.abs_im_le_norm w
    rw [hw_im, abs_of_pos (by linarith)] at h; exact h
  have hw_norm_le : ‖w‖ ≤ T' := by
    have h := Complex.norm_le_abs_re_add_abs_im w
    have hre_eq : w.re = σ / 2 + 1 := by simp [w, s]
    rw [hre_eq, hw_im, abs_of_pos (by linarith [hσ.1]), abs_of_pos (by linarith)] at h
    linarith [hσ.2]
  have hs_np : ∀ m : ℕ, s / 2 ≠ -(m : ℂ) := by
    intro m hm
    have him := congrArg Complex.im hm
    simp [s] at him
    linarith
  have hshift : digamma (s / 2) = digamma w - (s / 2)⁻¹ := by
    have h := digamma_apply_add_one (s / 2) hs_np
    linear_combination -h
  have harg : |w.arg| ≤ Real.pi - Real.pi / 2 := by
    rw [show Real.pi - Real.pi / 2 = Real.pi / 2 by ring, Complex.abs_arg_le_pi_div_two_iff]
    linarith
  have hsec := @Complex.norm_digamma_sub_log_le_of_abs_arg_le w (Real.pi / 2)
    (by positivity) (by linarith [Real.pi_pos]) harg
  rw [Real.cos_pi_div_two] at hsec
  have hsec' : ‖digamma w - Complex.log w‖ ≤ 1 := by
    refine hsec.trans ?_
    have : (1 + 4 / (1 - (0 : ℝ)) ^ 2) / ‖w‖ = 5 / ‖w‖ := by norm_num
    rw [this, div_le_one (by linarith)]
    linarith
  have hlogw : ‖Complex.log w‖ ≤ Real.log T' + Real.pi := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (Complex.log w)
    rw [Complex.log_re, Complex.log_im] at h1
    have hlog_ge : 0 ≤ Real.log ‖w‖ := Real.log_nonneg (by linarith)
    have hlog_le : Real.log ‖w‖ ≤ Real.log T' := Real.log_le_log (by linarith) hw_norm_le
    rw [abs_of_nonneg hlog_ge] at h1
    linarith [Complex.abs_arg_le_pi w]
  have hinv : ‖(s / 2)⁻¹‖ ≤ 1 := by
    rw [norm_inv, norm_div, Complex.norm_two]
    have hs_ge : T' ≤ ‖s‖ := by
      have h := Complex.abs_im_le_norm s
      rw [hs_im, abs_of_pos (by linarith)] at h; exact h
    rw [inv_le_one₀ (by linarith), one_le_div (by norm_num)]
    linarith
  rw [hshift]
  calc ‖digamma w - (s / 2)⁻¹‖
      = ‖(digamma w - Complex.log w) + Complex.log w - (s / 2)⁻¹‖ := by ring_nf
    _ ≤ ‖(digamma w - Complex.log w) + Complex.log w‖ + ‖(s / 2)⁻¹‖ := norm_sub_le _ _
    _ ≤ ‖digamma w - Complex.log w‖ + ‖Complex.log w‖ + ‖(s / 2)⁻¹‖ := by
        gcongr; exact norm_add_le _ _
    _ ≤ 1 + (Real.log T' + Real.pi) + 1 := by linarith
    _ = Real.log T' + Real.pi + 2 := by ring

/-- There exists a constant `C > 0` such that every unit interval `[T, T + 1]` with `T ≥ 10`
contains a horizontal line `Im s = T'` avoiding all nontrivial zeros on which
`‖-ζ'/ζ(σ + i T')‖ ≤ C (log T')^2` uniformly for `σ ∈ [-1, 2]`. -/
theorem exists_horizontal_neg_logDeriv_riemannZeta_bound :
    ∃ C > 0, ∀ T : ℝ, 10 ≤ T →
      ∃ T' ∈ Set.Icc T (T + 1),
        (∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T') ∧
        ∀ σ ∈ Set.Icc (-1 : ℝ) 2,
          ‖-logDeriv riemannZeta ((σ : ℂ) + (T' : ℂ) * I)‖ ≤ C * (Real.log T') ^ 2 := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_zeroCount_strip_unit_le
  have hsum2 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ (2 : ℝ))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  have hsum32 : Summable (fun n : ℕ ↦ ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) :=
    Real.summable_nat_rpow_inv.mpr (by norm_num)
  let S₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ (2 : ℝ))⁻¹
  let S₃₂ : ℝ := ∑' n : ℕ, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹
  have hS₂_nn : 0 ≤ S₂ := tsum_nonneg fun n ↦ by positivity
  have hS₃₂_nn : 0 ≤ S₃₂ := tsum_nonneg fun n ↦ by positivity
  let C_2 : ℝ := max 0 (-logDeriv riemannZeta 2).re
  let C_near : ℝ := 3 * (6 * C₀ + 1) ^ 2
  let C_far : ℝ := 6 * C₀ * (3 * S₂ + 2 * S₃₂)
  let C_tot : ℝ := C_2 + 1 + (Real.pi + 3) + C_near + C_far
  refine ⟨C_tot, by positivity, fun T hT ↦ ?_⟩
  let F_near := (finite_zetaZeroIdx_im_mem_Icc (T - 1) (T + 2)).toFinset
  have hFnear_card : (F_near.card : ℝ) ≤ 6 * C₀ * Real.log T := by
    have hsub : F_near ⊆
        ((finite_zetaZeroIdx_im_mem_Icc (T - 1) (T - 1 + 1)).toFinset ∪
          (finite_zetaZeroIdx_im_mem_Icc T (T + 1)).toFinset) ∪
          (finite_zetaZeroIdx_im_mem_Icc (T + 1) (T + 1 + 1)).toFinset := by
      intro i hi
      simp only [F_near, Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_union] at hi ⊢
      rcases le_or_gt (zetaZeroVal i).im T with h1 | h1
      · exact Or.inl (Or.inl ⟨hi.1, by linarith⟩)
      · rcases le_or_gt (zetaZeroVal i).im (T + 1) with h2 | h2
        · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
        · exact Or.inr ⟨h2.le, by linarith [hi.2]⟩
    have hc1 : (F_near.card : ℝ) ≤
        ((finite_zetaZeroIdx_im_mem_Icc (T - 1) (T - 1 + 1)).toFinset.card : ℝ) +
          ((finite_zetaZeroIdx_im_mem_Icc T (T + 1)).toFinset.card : ℝ) +
          ((finite_zetaZeroIdx_im_mem_Icc (T + 1) (T + 1 + 1)).toFinset.card : ℝ) := by
      have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h' := h.trans (Nat.add_le_add_right (Finset.card_union_le _ _) _)
      exact_mod_cast h'
    have hl1 : Real.log (|T - 1| + 6) ≤ Real.log (T + 7) := by
      rw [abs_of_nonneg (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hl2 : Real.log (|T| + 6) ≤ Real.log (T + 7) := by
      rw [abs_of_nonneg (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hl3 : Real.log (|T + 1| + 6) ≤ Real.log (T + 7) := by
      rw [abs_of_nonneg (by linarith)]
      exact Real.log_le_log (by linarith) (by linarith)
    have hlT : Real.log (T + 7) ≤ 2 * Real.log T := by
      calc Real.log (T + 7) ≤ Real.log (T ^ 2) := Real.log_le_log (by linarith) (by nlinarith)
        _ = 2 * Real.log T := by rw [Real.log_pow]; norm_num
    have hb1 := hC₀ (T - 1)
    have hb2 := hC₀ T
    have hb3 := hC₀ (T + 1)
    nlinarith
  obtain ⟨T', hT'_mem, hT'_sep⟩ := exists_mem_Icc_abs_sub_ge F_near
    (fun i ↦ (zetaZeroVal i).im) (a := T) (b := T + 1) (by linarith)
  have hT'_ge : 10 ≤ T' := by linarith [hT'_mem.1]
  have hlogT'_ge1 : 1 ≤ Real.log T' := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T' := Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_one_lt_d9])
  have hno_zero : ∀ i : ZetaZeroIdx, (zetaZeroVal i).im ≠ T' := by
    intro i him
    have hi : i ∈ F_near := by
      simp only [F_near, Finite.mem_toFinset, Set.mem_ofPred_eq]
      exact ⟨by linarith [hT'_mem.1], by linarith [hT'_mem.2]⟩
    have hsep := hT'_sep i hi
    rw [him, sub_self, abs_zero, add_sub_cancel_left] at hsep
    have hpos : (0 : ℝ) < 1 / (2 * ((F_near.card : ℝ) + 1)) := by positivity
    linarith
  refine ⟨T', hT'_mem, hno_zero, fun σ hσ ↦ ?_⟩
  let s : ℂ := (σ : ℂ) + (T' : ℂ) * I
  let s₂ : ℂ := (2 : ℂ) + (T' : ℂ) * I
  have hs_im : s.im = T' := by simp [s]
  have hs₂_im : s₂.im = T' := by simp [s₂]
  have hs_np : ∀ n : ℕ, s ≠ -(2 * n) := by
    intro n hn; have h := congrArg Complex.im hn; simp [s] at h; linarith
  have hs₂_np : ∀ n : ℕ, s₂ ≠ -(2 * n) := by
    intro n hn; have h := congrArg Complex.im hn; simp [s₂] at h; linarith
  have hs_ne1 : s ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [s] at this; linarith
  have hs₂_ne1 : s₂ ≠ 1 := fun h ↦ by have := congrArg Complex.im h; simp [s₂] at this; linarith
  have hs_ζ : riemannZeta s ≠ 0 := by
    intro h0
    have hξ0 : TauCeti.LFunctions.zetaEntireCompletion s = 0 := by
      rw [zetaEntireCompletion_eq_mul_riemannZeta hs_np hs_ne1, h0, mul_zero]
    let ρ : ZetaZeroSupport := ⟨s, (divisor_zetaEntireCompletion_ne_zero_iff s).mpr hξ0⟩
    exact hno_zero ⟨ρ, ⟨0, zetaZeroMult_pos ρ⟩⟩ (by simp [zetaZeroVal_def, ρ, hs_im])
  have hξ_s : TauCeti.LFunctions.zetaEntireCompletion s ≠ 0 := by
    rw [zetaEntireCompletion_eq_mul_riemannZeta hs_np hs_ne1]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by simpa using hs_np 0)
      (sub_ne_zero.mpr hs_ne1)) (Gammaℝ_ne_zero_of_ne_neg_two_mul hs_np)) hs_ζ
  have hξ_s₂ : TauCeti.LFunctions.zetaEntireCompletion s₂ ≠ 0 :=
    TauCeti.LFunctions.zetaEntireCompletion_ne_zero_of_one_le_re (by simp [s₂])
  have hs₂_ζ : riemannZeta s₂ ≠ 0 :=
    fun h0 ↦ hξ_s₂ (TauCeti.LFunctions.zetaEntireCompletion_eq_zero_iff.mpr ⟨h0, by simp [s₂]⟩)
  let term : ZetaZeroIdx → ℂ := fun i ↦ (s - zetaZeroVal i)⁻¹ - (s₂ - zetaZeroVal i)⁻¹
  have hfin_bd : ∀ G : Finset ZetaZeroIdx,
      ∑ i ∈ G, ‖term i‖ ≤ (C_near + C_far) * (Real.log T') ^ 2 := by
    intro G
    let G_near := G.filter (· ∈ F_near)
    let G_far := G.filter (· ∉ F_near)
    have hsplit : ∑ i ∈ G, ‖term i‖ = ∑ i ∈ G_near, ‖term i‖ + ∑ i ∈ G_far, ‖term i‖ :=
      (Finset.sum_filter_add_sum_filter_not G (· ∈ F_near) _).symm
    have hnear_bd : ∑ i ∈ G_near, ‖term i‖ ≤ C_near * (Real.log T') ^ 2 := by
      have hterm_near : ∀ i ∈ G_near, ‖term i‖ ≤ 2 * (F_near.card : ℝ) + 3 := by
        intro i hi
        have hiF : i ∈ F_near := (Finset.mem_filter.mp hi).2
        have hsep := hT'_sep i hiF
        have hsep' : 1 / (2 * ((F_near.card : ℝ) + 1)) ≤ |T' - (zetaZeroVal i).im| := by
          rwa [add_sub_cancel_left] at hsep
        have h1 : ‖(s - zetaZeroVal i)⁻¹‖ ≤ 2 * (F_near.card : ℝ) + 2 := by
          rw [norm_inv]
          have him : |T' - (zetaZeroVal i).im| ≤ ‖s - zetaZeroVal i‖ := by
            simpa [sub_im, hs_im] using Complex.abs_im_le_norm (s - zetaZeroVal i)
          have hpos : (0 : ℝ) < 1 / (2 * ((F_near.card : ℝ) + 1)) := by positivity
          calc ‖s - zetaZeroVal i‖⁻¹ ≤ (1 / (2 * ((F_near.card : ℝ) + 1)))⁻¹ :=
                inv_anti₀ hpos (hsep'.trans him)
            _ = 2 * (F_near.card : ℝ) + 2 := by field_simp
        have h2 : ‖(s₂ - zetaZeroVal i)⁻¹‖ ≤ 1 := by
          rw [norm_inv]
          have hre : (1 : ℝ) ≤ ‖s₂ - zetaZeroVal i‖ := by
            have h := Complex.re_le_norm (s₂ - zetaZeroVal i)
            have : (s₂ - zetaZeroVal i).re = 2 - (zetaZeroVal i).re := by simp [s₂]
            linarith [(zetaZeroVal_mem_criticalStrip i).2.1]
          exact inv_le_one_of_one_le₀ hre
        calc ‖term i‖ ≤ ‖(s - zetaZeroVal i)⁻¹‖ + ‖(s₂ - zetaZeroVal i)⁻¹‖ := norm_sub_le _ _
          _ ≤ 2 * (F_near.card : ℝ) + 3 := by linarith
      have hG_le : (G_near.card : ℝ) ≤ (F_near.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (fun i hi ↦ (Finset.mem_filter.mp hi).2)
      have hFlog : (F_near.card : ℝ) ≤ 6 * C₀ * Real.log T' :=
        hFnear_card.trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by linarith) hT'_mem.1) (by positivity))
      calc ∑ i ∈ G_near, ‖term i‖
          ≤ ∑ _i ∈ G_near, (2 * (F_near.card : ℝ) + 3) := Finset.sum_le_sum hterm_near
        _ = (G_near.card : ℝ) * (2 * (F_near.card : ℝ) + 3) := by simp [Finset.sum_const]; ring
        _ ≤ (F_near.card : ℝ) * (2 * (F_near.card : ℝ) + 3) := by gcongr
        _ ≤ 3 * ((F_near.card : ℝ) + 1) ^ 2 := by nlinarith
        _ ≤ 3 * ((6 * C₀ + 1) * Real.log T') ^ 2 := by
            gcongr; nlinarith
        _ = C_near * (Real.log T') ^ 2 := by dsimp [C_near]; ring
    have hfar_bd : ∑ i ∈ G_far, ‖term i‖ ≤ C_far * (Real.log T') ^ 2 := by
      let key : ZetaZeroIdx → ℕ := fun i ↦ ⌊|T' - (zetaZeroVal i).im|⌋₊
      let N : ℕ := (G_far.image key).sup id
      have hmaps : ∀ i ∈ G_far, key i ∈ Finset.Icc 1 N := by
        intro i hi
        have hi_not : i ∉ F_near := (Finset.mem_filter.mp hi).2
        have hdist : 1 ≤ |T' - (zetaZeroVal i).im| := by
          simp only [F_near, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Icc, not_and_or,
            not_le] at hi_not
          rcases hi_not with hlt | hgt
          · rw [abs_of_pos (by linarith [hT'_mem.1])]; linarith [hT'_mem.1]
          · rw [abs_of_neg (by linarith [hT'_mem.2])]; linarith [hT'_mem.2]
        have hge1 : 1 ≤ key i := (Nat.le_floor_iff (abs_nonneg _)).mpr (by simpa using hdist)
        have hleN : key i ≤ N := Finset.le_sup (f := id) (Finset.mem_image_of_mem key hi)
        exact Finset.mem_Icc.mpr ⟨hge1, hleN⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfiber (n : ℕ) (hn : n ∈ Finset.Icc 1 N) :
          ∑ i ∈ G_far.filter (fun i ↦ key i = n), ‖term i‖ ≤
            6 * C₀ * ((Real.log T' + 2) * ((n : ℝ) ^ (2 : ℝ))⁻¹ +
              2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by
        have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hterm_n : ∀ i ∈ G_far.filter (fun i ↦ key i = n),
            ‖term i‖ ≤ 3 / (n : ℝ) ^ 2 := by
          intro i hi
          have hki : key i = n := (Finset.mem_filter.mp hi).2
          have hdist_ge : (n : ℝ) ≤ |T' - (zetaZeroVal i).im| := by
            rw [← hki]; exact Nat.floor_le (abs_nonneg _)
          have hs_ge : (n : ℝ) ≤ ‖s - zetaZeroVal i‖ :=
            hdist_ge.trans
              (by simpa [sub_im, hs_im] using Complex.abs_im_le_norm (s - zetaZeroVal i))
          have hs₂_ge : (n : ℝ) ≤ ‖s₂ - zetaZeroVal i‖ :=
            hdist_ge.trans
              (by simpa [sub_im, hs₂_im] using Complex.abs_im_le_norm (s₂ - zetaZeroVal i))
          have hs_ne : s - zetaZeroVal i ≠ 0 := norm_pos_iff.mp (by linarith)
          have hs₂_ne : s₂ - zetaZeroVal i ≠ 0 := norm_pos_iff.mp (by linarith)
          have hdiff_eq : term i = (s₂ - s) / ((s - zetaZeroVal i) * (s₂ - zetaZeroVal i)) := by
            dsimp [term]; field_simp [hs_ne, hs₂_ne]; ring
          have hs2s : ‖s₂ - s‖ ≤ 3 := by
            have heq : s₂ - s = ((2 - σ : ℝ) : ℂ) := by simp [s, s₂]
            rw [heq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hσ.2])]
            linarith [hσ.1]
          rw [hdiff_eq, norm_div, norm_mul]
          calc ‖s₂ - s‖ / (‖s - zetaZeroVal i‖ * ‖s₂ - zetaZeroVal i‖)
              ≤ 3 / ((n : ℝ) * (n : ℝ)) :=
                div_le_div₀ (by norm_num) hs2s (by positivity)
                  (mul_le_mul hs_ge hs₂_ge (by positivity) (by linarith))
            _ = 3 / (n : ℝ) ^ 2 := by ring
        let F_hi := (finite_zetaZeroIdx_im_mem_Icc (T' + n) (T' + n + 1)).toFinset
        let F_lo := (finite_zetaZeroIdx_im_mem_Icc (T' - n - 1) (T' - n - 1 + 1)).toFinset
        have hsub_n : G_far.filter (fun i ↦ key i = n) ⊆ F_hi ∪ F_lo := by
          intro i hi
          have hki : key i = n := (Finset.mem_filter.mp hi).2
          have hlo : (n : ℝ) ≤ |T' - (zetaZeroVal i).im| := by
            rw [← hki]; exact Nat.floor_le (abs_nonneg _)
          have hhi : |T' - (zetaZeroVal i).im| < (n : ℝ) + 1 := by
            rw [← hki]; exact Nat.lt_floor_add_one _
          simp only [Finset.mem_union, F_hi, F_lo, Finite.mem_toFinset, Set.mem_ofPred_eq, mem_Icc]
          rcases le_or_gt (zetaZeroVal i).im T' with hle | hgt
          · rw [abs_of_nonneg (by linarith)] at hlo hhi
            exact Or.inr ⟨by linarith, by linarith⟩
          · rw [abs_of_neg (by linarith)] at hlo hhi
            exact Or.inl ⟨by linarith, by linarith⟩
        have hcard_n : ((G_far.filter (fun i ↦ key i = n)).card : ℝ) ≤
            2 * C₀ * Real.log (T' + (n : ℝ) + 7) := by
          have hc : ((G_far.filter (fun i ↦ key i = n)).card : ℝ) ≤
              (F_hi.card : ℝ) + (F_lo.card : ℝ) := by
            exact_mod_cast (Finset.card_le_card hsub_n).trans (Finset.card_union_le _ _)
          have hl_hi : Real.log (|T' + n| + 6) ≤ Real.log (T' + (n : ℝ) + 7) := by
            rw [abs_of_nonneg (by linarith)]
            exact Real.log_le_log (by linarith) (by linarith)
          have hl_lo : Real.log (|T' - n - 1| + 6) ≤ Real.log (T' + (n : ℝ) + 7) := by
            have habs : |T' - (n : ℝ) - 1| ≤ T' + (n : ℝ) + 1 := by
              rw [abs_le]; constructor <;> linarith
            exact Real.log_le_log (by positivity) (by linarith)
          have hb_hi := hC₀ (T' + n)
          have hb_lo := hC₀ (T' - n - 1)
          nlinarith
        have hlog_n : Real.log (T' + (n : ℝ) + 7) ≤
            Real.log T' + 2 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
          have hprod : T' + (n : ℝ) + 7 ≤ T' * (3 * (n : ℝ)) := by
            have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
            nlinarith
          have hlog3 : Real.log 3 ≤ 2 := by
            have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
            linarith
          have hlogn : Real.log (n : ℝ) ≤ 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by
            have hsq : Real.log ((n : ℝ) ^ ((1 : ℝ) / 2)) = (1 / 2 : ℝ) * Real.log (n : ℝ) :=
              Real.log_rpow hn_pos _
            have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos ((1 : ℝ) / 2))
            linarith
          calc Real.log (T' + (n : ℝ) + 7)
              ≤ Real.log (T' * (3 * (n : ℝ))) := Real.log_le_log (by linarith) hprod
            _ = Real.log T' + (Real.log 3 + Real.log (n : ℝ)) := by
                rw [Real.log_mul (by linarith) (by positivity),
                  Real.log_mul (by norm_num) hn_pos.ne']
            _ ≤ Real.log T' + 2 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2) := by linarith
        have hpow_simp : (n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 2 =
            ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹ := by
          rw [div_eq_mul_inv, ← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_neg hn_pos.le,
            ← Real.rpow_add hn_pos, ← Real.rpow_neg hn_pos.le]
          congr 1; norm_num
        have hpow2 : (1 : ℝ) / (n : ℝ) ^ 2 = ((n : ℝ) ^ (2 : ℝ))⁻¹ := by
          rw [one_div, ← Real.rpow_natCast (n : ℝ) 2]; norm_num
        calc ∑ i ∈ G_far.filter (fun i ↦ key i = n), ‖term i‖
            ≤ ∑ _i ∈ G_far.filter (fun i ↦ key i = n), (3 / (n : ℝ) ^ 2) :=
              Finset.sum_le_sum hterm_n
          _ = ((G_far.filter (fun i ↦ key i = n)).card : ℝ) * (3 / (n : ℝ) ^ 2) := by simp
          _ ≤ (2 * C₀ * Real.log (T' + (n : ℝ) + 7)) * (3 / (n : ℝ) ^ 2) := by gcongr
          _ ≤ (2 * C₀ * (Real.log T' + 2 + 2 * (n : ℝ) ^ ((1 : ℝ) / 2))) *
                (3 / (n : ℝ) ^ 2) := by gcongr
          _ = 6 * C₀ * ((Real.log T' + 2) * (1 / (n : ℝ) ^ 2) +
                2 * ((n : ℝ) ^ ((1 : ℝ) / 2) / (n : ℝ) ^ 2)) := by ring
          _ = 6 * C₀ * ((Real.log T' + 2) * ((n : ℝ) ^ (2 : ℝ))⁻¹ +
                2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := by rw [hpow2, hpow_simp]
      have hCfar_nn : 0 ≤ C_far := by positivity
      calc ∑ n ∈ Finset.Icc 1 N, ∑ i ∈ G_far.filter (fun i ↦ key i = n), ‖term i‖
          ≤ ∑ n ∈ Finset.Icc 1 N, 6 * C₀ * ((Real.log T' + 2) * ((n : ℝ) ^ (2 : ℝ))⁻¹ +
              2 * ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹) := Finset.sum_le_sum hfiber
        _ = 6 * C₀ * ((Real.log T' + 2) * (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ (2 : ℝ))⁻¹) +
              2 * (∑ n ∈ Finset.Icc 1 N, ((n : ℝ) ^ ((3 : ℝ) / 2))⁻¹)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ 6 * C₀ * ((Real.log T' + 2) * S₂ + 2 * S₃₂) := by
            gcongr
            · exact hsum2.sum_le_tsum _ (fun n _ ↦ by positivity)
            · exact hsum32.sum_le_tsum _ (fun n _ ↦ by positivity)
        _ ≤ 6 * C₀ * (3 * S₂ + 2 * S₃₂) * Real.log T' := by
            have h1 : (Real.log T' + 2) * S₂ + 2 * S₃₂ ≤ (3 * S₂ + 2 * S₃₂) * Real.log T' := by
              nlinarith
            have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 6 * C₀)
            linarith
        _ ≤ C_far * (Real.log T') ^ 2 := by
            have hsq : Real.log T' ≤ (Real.log T') ^ 2 := by nlinarith
            calc 6 * C₀ * (3 * S₂ + 2 * S₃₂) * Real.log T'
                = C_far * Real.log T' := by dsimp [C_far]
              _ ≤ C_far * (Real.log T') ^ 2 := mul_le_mul_of_nonneg_left hsq hCfar_nn
    rw [hsplit]
    linarith
  have hsum_norm : Summable (fun i : ZetaZeroIdx ↦ ‖term i‖) :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hfin_bd
  have htsum_norm : ∑' i : ZetaZeroIdx, ‖term i‖ ≤ (C_near + C_far) * (Real.log T') ^ 2 :=
    Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hfin_bd
  have hsum_term : Summable term := hsum_norm.of_norm
  have hsum_term1 : Summable (fun i : ZetaZeroIdx ↦
      (s - (1 - zetaZeroVal i))⁻¹ - (s₂ - (1 - zetaZeroVal i))⁻¹) := by
    refine (hsum_term.comp_injective zetaZeroOneSub.injective).congr fun i ↦ ?_
    simp [term, zetaZeroVal_zetaZeroOneSub]
  have hsum_norm1 : ∑' i : ZetaZeroIdx,
      ‖(s - (1 - zetaZeroVal i))⁻¹ - (s₂ - (1 - zetaZeroVal i))⁻¹‖ =
      ∑' i : ZetaZeroIdx, ‖term i‖ := by
    rw [← zetaZeroOneSub.tsum_eq (fun i ↦ ‖term i‖)]
    congr 1; ext i; simp [term, zetaZeroVal_zetaZeroOneSub]
  have hdiff : (-logDeriv riemannZeta s) - (-logDeriv riemannZeta s₂) =
      ((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹) + (digamma (s / 2) - digamma (s₂ / 2)) / 2 -
        (1 / 2 : ℂ) * ((∑' i : ZetaZeroIdx, term i) +
          ∑' i : ZetaZeroIdx, ((s - (1 - zetaZeroVal i))⁻¹ - (s₂ - (1 - zetaZeroVal i))⁻¹)) := by
    rw [neg_logDeriv_riemannZeta_eq_hadamard hs_np hs_ne1 hs_ζ,
      neg_logDeriv_riemannZeta_eq_hadamard hs₂_np hs₂_ne1 hs₂_ζ]
    have hsub_tsum :
        (∑' i : ZetaZeroIdx, ((s - zetaZeroVal i)⁻¹ + (s - (1 - zetaZeroVal i))⁻¹)) -
          (∑' i : ZetaZeroIdx, ((s₂ - zetaZeroVal i)⁻¹ + (s₂ - (1 - zetaZeroVal i))⁻¹)) =
        (∑' i : ZetaZeroIdx, term i) +
          ∑' i : ZetaZeroIdx, ((s - (1 - zetaZeroVal i))⁻¹ - (s₂ - (1 - zetaZeroVal i))⁻¹) := by
      rw [← (summable_zetaZero_pair hξ_s).tsum_sub (summable_zetaZero_pair hξ_s₂),
        ← hsum_term.tsum_add hsum_term1]
      congr 1; ext i; dsimp [term]; ring
    linear_combination -(1 / 2 : ℂ) * hsub_tsum
  have hzero_bd : ‖(1 / 2 : ℂ) * ((∑' i : ZetaZeroIdx, term i) +
        ∑' i : ZetaZeroIdx, ((s - (1 - zetaZeroVal i))⁻¹ - (s₂ - (1 - zetaZeroVal i))⁻¹))‖ ≤
      (C_near + C_far) * (Real.log T') ^ 2 := by
    rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = (1 / 2 : ℝ) by norm_num]
    have h1 : ‖∑' i : ZetaZeroIdx, term i‖ ≤ ∑' i : ZetaZeroIdx, ‖term i‖ :=
      norm_tsum_le_tsum_norm hsum_norm
    have h2 : ‖∑' i : ZetaZeroIdx, ((s - (1 - zetaZeroVal i))⁻¹ - (s₂ - (1 - zetaZeroVal i))⁻¹)‖ ≤
        ∑' i : ZetaZeroIdx, ‖term i‖ := by
      rw [← hsum_norm1]
      exact norm_tsum_le_tsum_norm (hsum_norm.comp_injective zetaZeroOneSub.injective |>.congr
        fun i ↦ by simp [term, zetaZeroVal_zetaZeroOneSub])
    calc (1 / 2 : ℝ) * ‖(∑' i : ZetaZeroIdx, term i) +
            ∑' i : ZetaZeroIdx, ((s - (1 - zetaZeroVal i))⁻¹ - (s₂ - (1 - zetaZeroVal i))⁻¹)‖
        ≤ (1 / 2 : ℝ) * (‖∑' i : ZetaZeroIdx, term i‖ +
            ‖∑' i : ZetaZeroIdx,
              ((s - (1 - zetaZeroVal i))⁻¹ - (s₂ - (1 - zetaZeroVal i))⁻¹)‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ ∑' i : ZetaZeroIdx, ‖term i‖ := by linarith
      _ ≤ (C_near + C_far) * (Real.log T') ^ 2 := htsum_norm
  have hinv_ge (z : ℂ) (hz : z.im = T') : ‖z⁻¹‖ ≤ 1 / 10 := by
    rw [norm_inv]
    have h := Complex.abs_im_le_norm z
    rw [hz, abs_of_pos (by linarith)] at h
    calc ‖z‖⁻¹ ≤ T'⁻¹ := inv_anti₀ (by linarith) h
      _ ≤ 1 / 10 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT'_ge
  have hpole_bd : ‖((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹)‖ ≤ 1 := by
    have h1 : ‖(s - 1)⁻¹‖ ≤ 1 / 10 := hinv_ge (s - 1) (by simp [s])
    have h2 : ‖(s₂ - 1)⁻¹‖ ≤ 1 / 10 := hinv_ge (s₂ - 1) (by simp [s₂])
    have h3 : ‖s⁻¹‖ ≤ 1 / 10 := hinv_ge s hs_im
    have h4 : ‖s₂⁻¹‖ ≤ 1 / 10 := hinv_ge s₂ hs₂_im
    calc ‖((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹)‖
        ≤ ‖(s - 1)⁻¹ - (s₂ - 1)⁻¹‖ + ‖s⁻¹ - s₂⁻¹‖ := norm_add_le _ _
      _ ≤ (‖(s - 1)⁻¹‖ + ‖(s₂ - 1)⁻¹‖) + (‖s⁻¹‖ + ‖s₂⁻¹‖) :=
          add_le_add (norm_sub_le _ _) (norm_sub_le _ _)
      _ ≤ 1 := by linarith
  have hdig_bd : ‖(digamma (s / 2) - digamma (s₂ / 2)) / 2‖ ≤ Real.log T' + Real.pi + 2 := by
    rw [norm_div, Complex.norm_two]
    have hd1 := norm_digamma_half_le hσ hT'_ge
    have hd2 := norm_digamma_half_le (σ := 2) (by norm_num) hT'_ge
    have hle := (norm_sub_le (digamma (s / 2)) (digamma (s₂ / 2))).trans (add_le_add hd1 hd2)
    linarith
  have hs₂_bd : ‖-logDeriv riemannZeta s₂‖ ≤ C_2 :=
    (norm_neg_logDeriv_riemannZeta_le_of_two_le_re (by simp [s₂])).trans (le_max_right _ _)
  have hdecomp : -logDeriv riemannZeta s =
      (-logDeriv riemannZeta s₂) + (((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹)) +
        (digamma (s / 2) - digamma (s₂ / 2)) / 2 -
        (1 / 2 : ℂ) * ((∑' i : ZetaZeroIdx, term i) +
          ∑' i : ZetaZeroIdx, ((s - (1 - zetaZeroVal i))⁻¹ - (s₂ - (1 - zetaZeroVal i))⁻¹)) := by
    linear_combination hdiff
  rw [hdecomp]
  have htri : ‖(-logDeriv riemannZeta s₂) + (((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹)) +
        (digamma (s / 2) - digamma (s₂ / 2)) / 2 -
        (1 / 2 : ℂ) * ((∑' i : ZetaZeroIdx, term i) +
          ∑' i : ZetaZeroIdx, ((s - (1 - zetaZeroVal i))⁻¹ - (s₂ - (1 - zetaZeroVal i))⁻¹))‖ ≤
      C_2 + 1 + (Real.log T' + Real.pi + 2) + (C_near + C_far) * (Real.log T') ^ 2 := by
    calc _ ≤ ‖(-logDeriv riemannZeta s₂) + (((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹)) +
              (digamma (s / 2) - digamma (s₂ / 2)) / 2‖ +
            ‖(1 / 2 : ℂ) * ((∑' i : ZetaZeroIdx, term i) +
              ∑' i : ZetaZeroIdx, ((s - (1 - zetaZeroVal i))⁻¹ - (s₂ - (1 - zetaZeroVal i))⁻¹))‖ :=
          norm_sub_le _ _
      _ ≤ ‖(-logDeriv riemannZeta s₂) + (((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹))‖ +
            ‖(digamma (s / 2) - digamma (s₂ / 2)) / 2‖ + (C_near + C_far) * (Real.log T') ^ 2 := by
          gcongr; exact norm_add_le _ _
      _ ≤ ‖-logDeriv riemannZeta s₂‖ + ‖((s - 1)⁻¹ - (s₂ - 1)⁻¹) + (s⁻¹ - s₂⁻¹)‖ +
            (Real.log T' + Real.pi + 2) + (C_near + C_far) * (Real.log T') ^ 2 := by
          gcongr; exact norm_add_le _ _
      _ ≤ C_2 + 1 + (Real.log T' + Real.pi + 2) + (C_near + C_far) * (Real.log T') ^ 2 := by
          linarith
  refine htri.trans ?_
  dsimp [C_tot]
  have hsq_ge1 : 1 ≤ (Real.log T') ^ 2 := by nlinarith
  have hsq_ge_log : Real.log T' ≤ (Real.log T') ^ 2 := by nlinarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hC2_nn : 0 ≤ C_2 := le_max_left _ _
  nlinarith

end Complex
