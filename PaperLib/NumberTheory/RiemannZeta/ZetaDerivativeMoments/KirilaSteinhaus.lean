/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.EulerProduct.HarmonicInterval
public import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.BivDirichletPoly
public import PaperLib.NumberTheory.ZetaDerivativeMoments.KirilaBlocks

import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.LargeValuesBound
import PaperLib.NumberTheory.RiemannZeta.ZetaDerivativeMoments.SteinhausMoments
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Kirila Dyadic Block Steinhaus Moments and Degree Bounds

This module proves the unconditional (standard-Lean-axioms) Steinhaus polytorus moment
factorization, truncated-exponential remainder product, multi-scale bivariate degree, and
bivariate mean-value reduction lemmas for Kirila's dyadic Dirichlet blocks.

## Main declarations

* `PaperLib.ZetaDerivativeMoments.integral_prod_truncExp_sq_le`:
  product-block Steinhaus second-moment upper bound `≤ C * (log T)^(k^2)`.
* `PaperLib.ZetaDerivativeMoments.integral_prod_truncExp_sq_mul_prime_pow_le`:
  disjoint-block Steinhaus factorization with an extra prime-only `2s`-th moment.
* `PaperLib.ZetaDerivativeMoments.prod_one_add_two_exp_neg_half_sq_le`:
  uniform `exp 4` upper bound for the product of truncated-exponential relative errors.
* `PaperLib.ZetaDerivativeMoments.sum_kirilaAlpha_mul_ceil_r_le`:
  multi-scale degree exponent bound `∑ α_l * ⌈8 k α_l^(-3/4)⌉ ≤ 1 / 20`.
* `PaperLib.ZetaDerivativeMoments.biv_mean_value_of_IsBivPoly`:
  simplification of the bivariate zero mean-value inequality for degree `≤ T^(3/40)`.

*:

 (`integral_prod_truncExp_sq_le`),
 (`integral_prod_truncExp_sq_mul_prime_pow_le`),
 (`prod_one_add_two_exp_neg_half_sq_le`),
 (`sum_kirilaAlpha_mul_ceil_r_le`),
 (`biv_mean_value_of_IsBivPoly`).
* S. Kirila (2020), *An upper bound for discrete moments of the derivative of the Riemann
  zeta-function*, *Mathematika* 66(2), 475–497, Section 5.

## References

* Peng Gao, *Sharp lower bounds for moments of $\zeta'(\rho)$*, arXiv:2106.03057 (2021) (source
  licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Real
open RiemannZeta.DerivativeMoments
open scoped ArithmeticFunction

namespace PaperLib.ZetaDerivativeMoments

/-! ## Section 1: Kirila Block Steinhaus Representations and Coordinate Independence -/

private lemma log_lt_rpow_alpha_one {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T) :
    Real.log T < T ^ kirilaAlpha 1 T := by
  have hlogT_ge : Real.exp 25 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 25) hlogT_ge
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  set u : ℝ := Real.log (Real.log T)
  have hu_ge : 25 ≤ u := by
    simpa [u, Real.log_exp] using Real.log_le_log (Real.exp_pos 25) hlogT_ge
  have hu_pos : 0 < u := by linarith
  have hexp_u : u ^ 4 / 24 ≤ Real.log T := by
    have hsum := Real.sum_le_exp_of_nonneg hu_pos.le 5
    have hsingle : u ^ 4 / ((4 : ℕ).factorial : ℝ) ≤
        ∑ i ∈ Finset.range 5, u ^ i / (i.factorial : ℝ) :=
      Finset.single_le_sum (f := fun i : ℕ ↦ u ^ i / (i.factorial : ℝ))
        (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
    have hfac : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
    have hexp : Real.exp u = Real.log T := Real.exp_log hlogT_pos
    linarith
  have hu2 : 625 ≤ u ^ 2 := by nlinarith only [hu_ge]
  have hu3 : u ^ 3 < Real.log T := by
    have h1 : 24 * u ^ 3 < u ^ 4 := by
      have hu3_pos : 0 < u ^ 3 := pow_pos hu_pos 3
      nlinarith only [hu_ge, hu3_pos, show u ^ 4 = u * u ^ 3 by ring]
    linarith only [h1, hexp_u]
  have halpha1 : kirilaAlpha 1 T = 1 / u ^ 2 := by
    rw [kirilaAlpha_of_pos le_rfl T, Nat.sub_self, pow_zero]
  have hlog_lt : Real.log (Real.log T) < Real.log (T ^ kirilaAlpha 1 T) := by
    rw [Real.log_rpow hT_pos, halpha1, one_div_mul_eq_div, lt_div_iff₀ (sq_pos_of_pos hu_pos)]
    have hmul : u * u ^ 2 = u ^ 3 := by ring
    simpa only [u, hmul] using hu3
  calc Real.log T = Real.exp (Real.log (Real.log T)) := (Real.exp_log hlogT_pos).symm
    _ < Real.exp (Real.log (T ^ kirilaAlpha 1 T)) := Real.exp_lt_exp.mpr hlog_lt
    _ = T ^ kirilaAlpha 1 T := Real.exp_log (Real.rpow_pos_of_pos hT_pos _)

private lemma one_lt_of_exp_exp_25 {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T) : 1 < T := by
  linarith [Real.add_one_le_exp (Real.exp 25), Real.exp_pos 25]

private lemma exp_one_lt_of_exp_exp_25 {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T) :
    Real.exp 1 < T :=
  lt_of_lt_of_le (Real.exp_lt_exp.mpr (by linarith [Real.add_one_le_exp (25 : ℝ)])) hT

private lemma kirilaSteinhausSum_eq_prime_sum {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T)
    {l j : ℕ} (hl : 2 ≤ l) (x : ℕ → Circle) :
    kirilaSteinhausSum (Real.log T) l j T x =
      ∑ p ∈ (Finset.Ioc ⌊T ^ kirilaAlpha (l - 1) T⌋₊ ⌊T ^ kirilaAlpha l T⌋₊).filter Nat.Prime,
        (kirilaWeight (Real.log T) j T p / Real.sqrt p) *
          (SteinhausMultiplicative.steinhausChar p x : ℂ).re := by
  have hT_gt1 : 1 < T := one_lt_of_exp_exp_25 hT
  have hlog_lt : Real.log T < T ^ kirilaAlpha (l - 1) T :=
    (log_lt_rpow_alpha_one hT).trans_le
      (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (kirilaAlpha_mono (by omega : 1 ≤ l - 1) T))
  rw [kirilaSteinhausSum_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  split_ifs with hnp
  · rfl
  · have hkl0 : kirilaLambda (Real.log T) n = 0 := by
      rw [kirilaLambda_def]
      split_ifs with h
      · rcases h with hp | ⟨p, _, rfl, hle⟩
        · exact False.elim (hnp hp)
        · have hgt : T ^ kirilaAlpha (l - 1) T < ((p ^ 2 : ℕ) : ℝ) :=
            (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hn).1
          linarith
      · rfl
    rw [kirilaWeight_def, hkl0, zero_div, zero_mul, zero_div, zero_mul]

private lemma kirilaSteinhausSum_one_eq_prime_and_sq {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T)
    (j : ℕ) (x : ℕ → Circle) :
    let B₁ := ⌊T ^ kirilaAlpha 1 T⌋₊
    let P₁ := (Finset.Ioc 1 B₁).filter Nat.Prime
    kirilaSteinhausSum (Real.log T) 1 j T x =
      ∑ p ∈ P₁,
        ((kirilaWeight (Real.log T) j T p / Real.sqrt p) *
            (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
          (if p ^ 2 ≤ B₁ then kirilaWeight (Real.log T) j T (p ^ 2) / (p : ℝ) else 0) *
            ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re) := by
  classical
  intro B₁ P₁
  have hT_gt1 : 1 < T := one_lt_of_exp_exp_25 hT
  have hfl0 : ⌊T ^ kirilaAlpha (1 - 1) T⌋₊ = 1 := by
    rw [Nat.sub_self, kirilaAlpha_zero_left, Real.rpow_zero]; norm_num
  rw [kirilaSteinhausSum_def, hfl0,
    ← Finset.sum_filter_add_sum_filter_not (Finset.Ioc 1 B₁) Nat.Prime,
    Finset.sum_add_distrib]
  congr 1
  -- Prime-square terms: biject `(Ioc 1 B₁).filter (¬ Prime)` nonzero terms with `P₁`.
  set NonP := (Finset.Ioc 1 B₁).filter (fun n ↦ ¬ n.Prime)
  set Psq := fun n : ℕ ↦ ∃ p : ℕ, p.Prime ∧ n = p ^ 2
  rw [← Finset.sum_filter_add_sum_filter_not NonP Psq]
  have hother0 : ∑ n ∈ NonP.filter (fun n ↦ ¬ Psq n),
      (kirilaWeight (Real.log T) j T n / Real.sqrt n) *
        (SteinhausMultiplicative.steinhausChar n x : ℂ).re = 0 := by
    refine Finset.sum_eq_zero fun n hn ↦ ?_
    obtain ⟨hnNP, hnsq⟩ := Finset.mem_filter.mp hn
    have hnp := (Finset.mem_filter.mp hnNP).2
    have hkl0 : kirilaLambda (Real.log T) n = 0 := by
      rw [kirilaLambda_def]
      split_ifs with h
      · rcases h with hp | ⟨p, hp, rfl, _⟩
        · exact False.elim (hnp hp)
        · exact False.elim (hnsq ⟨p, hp, rfl⟩)
      · rfl
    rw [kirilaWeight_def, hkl0, zero_div, zero_mul, zero_div, zero_mul]
  rw [hother0, add_zero]
  refine (Finset.sum_bij_ne_zero (fun p _ _ ↦ p ^ 2) ?_ ?_ ?_ ?_).symm
  · intro p hp hne
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2_le : p ^ 2 ≤ B₁ := by
      by_contra hlt; apply hne; simp [hlt]
    have hp2_gt1 : 1 < p ^ 2 := by nlinarith [hpp.two_le]
    have hnotp : ¬ (p ^ 2).Prime := by
      rw [pow_two]; exact Nat.not_prime_mul hpp.ne_one hpp.ne_one
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp2_gt1, hp2_le⟩, hnotp⟩, p, hpp, rfl⟩
  · intro p₁ _ _ p₂ _ _ h; exact Nat.pow_left_injective (by norm_num : 2 ≠ 0) h
  · intro n hn hn_ne
    obtain ⟨hnNP, p, hpp, rfl⟩ := Finset.mem_filter.mp hn
    have hp2_le : p ^ 2 ≤ B₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hnNP).1).2
    have hp_le : p ≤ B₁ := (Nat.le_self_pow (by norm_num) p).trans hp2_le
    have hp_mem : p ∈ P₁ := Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hpp.one_lt, hp_le⟩, hpp⟩
    refine ⟨p, hp_mem, ?_, rfl⟩
    intro h0
    have hsqrt : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)]
    have hchar : (SteinhausMultiplicative.steinhausChar (p ^ 2) x : ℂ) =
        (SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2 := by
      rw [pow_two, SteinhausMultiplicative.steinhausChar_mul hpp.ne_zero hpp.ne_zero,
        PontryaginDual.mul_apply, Circle.coe_mul, sq]
    simp only [hp2_le, ↓reduceIte] at h0
    rw [hsqrt, hchar] at hn_ne; exact hn_ne h0
  · intro p hp hne
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    have hp2_le : p ^ 2 ≤ B₁ := by
      by_contra hlt; apply hne; simp [hlt]
    have hsqrt : Real.sqrt ((p ^ 2 : ℕ) : ℝ) = (p : ℝ) := by
      rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg p)]
    have hchar : (SteinhausMultiplicative.steinhausChar (p ^ 2) x : ℂ) =
        (SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2 := by
      rw [pow_two, SteinhausMultiplicative.steinhausChar_mul hpp.ne_zero hpp.ne_zero,
        PontryaginDual.mul_apply, Circle.coe_mul, sq]
    simp only [hp2_le, ↓reduceIte, hsqrt, hchar]

private lemma steinhausChar_prime_coord {p : ℕ} (hp : p.Prime) (x : ℕ → Circle) :
    (SteinhausMultiplicative.steinhausChar p x : ℂ) = (x (Nat.count Nat.Prime p) : ℂ) := by
  have hnth : SteinhausMultiplicative.nthPrime (Nat.count Nat.Prime p) = p := by
    rw [SteinhausMultiplicative.nthPrime_def]; exact Nat.nth_count hp
  have h1 : SteinhausMultiplicative.steinhausChar p x = x (Nat.count Nat.Prime p) := by
    simpa [hnth] using
      SteinhausMultiplicative.steinhausChar_nthPrime_apply (Nat.count Nat.Prime p) x
  exact congrArg Subtype.val h1

private lemma kirilaSteinhausSum_props {T : ℝ} (hT : Real.exp (Real.exp 25) ≤ T)
    {l j : ℕ} (hl : 1 ≤ l) (hlj : l ≤ j) :
    let P_l := (Finset.Ioc ⌊T ^ kirilaAlpha (l - 1) T⌋₊ ⌊T ^ kirilaAlpha l T⌋₊).filter Nat.Prime
    let S_l := P_l.image (Nat.count Nat.Prime)
    Continuous (kirilaSteinhausSum (Real.log T) l j T) ∧
      (∀ x₁ x₂ : ℕ → Circle, (∀ k ∈ S_l, x₁ k = x₂ k) →
        kirilaSteinhausSum (Real.log T) l j T x₁ = kirilaSteinhausSum (Real.log T) l j T x₂) ∧
      (∀ d : ℕ, 0 ≤ ∫ x : ℕ → Circle,
        (kirilaSteinhausSum (Real.log T) l j T x) ^ d ∂TauCeti.haarProb (ℕ → Circle)) := by
  classical
  intro P_l S_l
  have hT_gt1 : 1 < T := one_lt_of_exp_exp_25 hT
  have hcont_re : Continuous fun w : Circle ↦ (w : ℂ).re :=
    Complex.continuous_re.comp continuous_subtypeVal
  have hcont_re2 : Continuous fun w : Circle ↦ ((w : ℂ) ^ 2).re :=
    Complex.continuous_re.comp (continuous_subtypeVal.pow 2)
  rcases eq_or_lt_of_le hl with rfl | hl2
  · have hfl0 : ⌊T ^ kirilaAlpha (1 - 1) T⌋₊ = 1 := by
      rw [Nat.sub_self, kirilaAlpha_zero_left, Real.rpow_zero]; norm_num
    have hP1 : P_l = (Finset.Ioc 1 ⌊T ^ kirilaAlpha 1 T⌋₊).filter Nat.Prime := by
      dsimp only [P_l]; rw [hfl0]
    let a : ℕ → ℝ := fun p ↦ kirilaWeight (Real.log T) j T p / Real.sqrt p
    let b : ℕ → ℝ := fun p ↦
      if p ^ 2 ≤ ⌊T ^ kirilaAlpha 1 T⌋₊ then kirilaWeight (Real.log T) j T (p ^ 2) / (p : ℝ) else 0
    have hfun : kirilaSteinhausSum (Real.log T) 1 j T = fun x ↦
        ∑ p ∈ P_l, (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
          b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re) := by
      ext x; rw [kirilaSteinhausSum_one_eq_prime_and_sq hT j x, hP1]
    have ha_nn : ∀ p ∈ P_l, 0 ≤ a p := fun p hp ↦ by
      have hp_le : (p : ℝ) ≤ T ^ kirilaAlpha j T :=
        ((Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2).trans
          (Nat.floor_le (by positivity))).trans
          (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (kirilaAlpha_mono hlj T))
      exact div_nonneg (kirilaWeight_nonneg hT_gt1 hp_le) (Real.sqrt_nonneg _)
    have hb_nn : ∀ p ∈ P_l, 0 ≤ b p := fun p _ ↦ by
      dsimp only [b]; split_ifs with hsq
      · have hp2_le : ((p ^ 2 : ℕ) : ℝ) ≤ T ^ kirilaAlpha j T :=
          ((Nat.cast_le.mpr hsq).trans (Nat.floor_le (by positivity))).trans
            (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (kirilaAlpha_mono hlj T))
        exact div_nonneg (kirilaWeight_nonneg hT_gt1 hp2_le) (Nat.cast_nonneg _)
      · exact le_rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hfun]
      refine continuous_finsetSum P_l fun p hp ↦ ?_
      have hpp := (Finset.mem_filter.mp hp).2
      have hrew : (fun x : ℕ → Circle ↦
          a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
            b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re) =
          fun x : ℕ → Circle ↦
            a p * (x (Nat.count Nat.Prime p) : ℂ).re +
              b p * ((x (Nat.count Nat.Prime p) : ℂ) ^ 2).re :=
        funext fun x ↦ by rw [steinhausChar_prime_coord hpp x]
      rw [hrew]
      exact (continuous_const.mul (hcont_re.comp (continuous_apply (Nat.count Nat.Prime p)))).add
        (continuous_const.mul (hcont_re2.comp (continuous_apply (Nat.count Nat.Prime p))))
    · intro x₁ x₂ hEq
      rw [hfun]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpp := (Finset.mem_filter.mp hp).2
      have hk := hEq _ (Finset.mem_image_of_mem _ hp)
      rw [steinhausChar_prime_coord hpp x₁, steinhausChar_prime_coord hpp x₂, hk]
    · intro d
      rw [hfun]
      exact integral_prime_sq_sum_pow_nonneg (fun p hp ↦ (Finset.mem_filter.mp hp).2) ha_nn hb_nn d
  · let a : ℕ → ℝ := fun p ↦ kirilaWeight (Real.log T) j T p / Real.sqrt p
    have hfun : kirilaSteinhausSum (Real.log T) l j T = fun x ↦
        ∑ p ∈ P_l, (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
          (0 : ℝ) * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re) := by
      ext x; simp only [zero_mul, add_zero]; exact kirilaSteinhausSum_eq_prime_sum hT hl2 x
    have ha_nn : ∀ p ∈ P_l, 0 ≤ a p := fun p hp ↦ by
      have hp_le : (p : ℝ) ≤ T ^ kirilaAlpha j T :=
        ((Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2).trans
          (Nat.floor_le (by positivity))).trans
          (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (kirilaAlpha_mono hlj T))
      exact div_nonneg (kirilaWeight_nonneg hT_gt1 hp_le) (Real.sqrt_nonneg _)
    refine ⟨?_, ?_, ?_⟩
    · rw [hfun]
      refine continuous_finsetSum P_l fun p hp ↦ ?_
      have hpp := (Finset.mem_filter.mp hp).2
      have hrew : (fun x : ℕ → Circle ↦
          a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
            (0 : ℝ) * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re) =
          fun x : ℕ → Circle ↦ a p * (x (Nat.count Nat.Prime p) : ℂ).re :=
        funext fun x ↦ by rw [zero_mul, add_zero, steinhausChar_prime_coord hpp x]
      rw [hrew]
      exact continuous_const.mul (hcont_re.comp (continuous_apply (Nat.count Nat.Prime p)))
    · intro x₁ x₂ hEq
      rw [hfun]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      have hpp := (Finset.mem_filter.mp hp).2
      have hk := hEq _ (Finset.mem_image_of_mem _ hp)
      rw [steinhausChar_prime_coord hpp x₁, steinhausChar_prime_coord hpp x₂, hk]
    · intro d
      rw [hfun]
      exact integral_prime_sq_sum_pow_nonneg (fun p hp ↦ (Finset.mem_filter.mp hp).2) ha_nn
        (fun _ _ ↦ le_rfl) d

private lemma disjoint_kirila_block_coords {T : ℝ} (hT : 1 < T) {l₁ l₂ : ℕ}
    (hl₁ : 1 ≤ l₁) (hl₂ : 1 ≤ l₂) (hne : l₁ ≠ l₂) :
    Disjoint
      (((Finset.Ioc ⌊T ^ kirilaAlpha (l₁ - 1) T⌋₊ ⌊T ^ kirilaAlpha l₁ T⌋₊).filter Nat.Prime).image
        (Nat.count Nat.Prime))
      (((Finset.Ioc ⌊T ^ kirilaAlpha (l₂ - 1) T⌋₊ ⌊T ^ kirilaAlpha l₂ T⌋₊).filter Nat.Prime).image
        (Nat.count Nat.Prime)) := by
  refine Finset.disjoint_left.mpr fun k hk₁ hk₂ ↦ ?_
  obtain ⟨p₁, hp₁, rfl⟩ := Finset.mem_image.mp hk₁
  obtain ⟨p₂, hp₂, heq⟩ := Finset.mem_image.mp hk₂
  obtain ⟨hI₁, hpr₁⟩ := Finset.mem_filter.mp hp₁
  obtain ⟨hI₂, hpr₂⟩ := Finset.mem_filter.mp hp₂
  have hp_eq : p₁ = p₂ := by
    by_contra hpne
    rcases lt_or_gt_of_ne hpne with hlt | hgt
    · exact (Nat.count_strict_mono hpr₁ hlt).ne heq.symm
    · exact (Nat.count_strict_mono hpr₂ hgt).ne heq
  subst hp_eq
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmono : ⌊T ^ kirilaAlpha l₁ T⌋₊ ≤ ⌊T ^ kirilaAlpha (l₂ - 1) T⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT.le (kirilaAlpha_mono (by omega) T))
    have := (Finset.mem_Ioc.mp hI₁).2
    have := (Finset.mem_Ioc.mp hI₂).1
    omega
  · have hmono : ⌊T ^ kirilaAlpha l₂ T⌋₊ ≤ ⌊T ^ kirilaAlpha (l₁ - 1) T⌋₊ :=
      Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT.le (kirilaAlpha_mono (by omega) T))
    have := (Finset.mem_Ioc.mp hI₂).2
    have := (Finset.mem_Ioc.mp hI₁).1
    omega

/-- Product-block Steinhaus second-moment upper bound over blocks `1 .. j`, yielding
`≤ C_bl1 * exp(k^2 (|M| + 2)) * (log T)^(k^2)`. -/
theorem integral_prod_truncExp_sq_le {k : ℝ} (hk : 0 < k) {C_bl1 : ℝ}
    (hbl1 : ∀ {P : Finset ℕ}, (∀ p ∈ P, p.Prime) →
      ∀ {a b : ℕ → ℝ},
        (∀ p ∈ P, 0 ≤ a p ∧ a p ≤ 1 / Real.sqrt p) →
        (∀ p ∈ P, 0 ≤ b p ∧ b p ≤ 1 / (2 * (p : ℝ))) →
        ∫ x : ℕ → Circle,
          Real.exp ((2 * k) * ∑ p ∈ P, (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
            b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re))
          ∂TauCeti.haarProb (ℕ → Circle) ≤
          C_bl1 * Real.exp (((2 * k) ^ 2 / 4) * ∑ p ∈ P, (a p) ^ 2))
    (hC_bl1 : 0 < C_bl1) {T : ℝ}
    (hT : Real.exp (Real.exp (max 600 (4 * |EulerProduct.meisselMertensConstant| + 100))) ≤ T)
    {M j : ℕ} (hM : 1 ≤ M) (hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T)
    (hj1 : 1 ≤ j) (hjJ : j ≤ kirilaJ M T) (r : ℕ → ℕ) :
    ∫ x : ℕ → Circle,
      (∏ l ∈ Finset.Icc 1 j,
        truncExpReal (r l) (k * kirilaSteinhausSum (Real.log T) l j T x)) ^ 2
      ∂TauCeti.haarProb (ℕ → Circle) ≤
      C_bl1 * Real.exp (k ^ 2 * (|EulerProduct.meisselMertensConstant| + 2)) *
        (Real.log T) ^ (k ^ 2) := by
  have hT_25 : Real.exp (Real.exp 25) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ((by norm_num : (25 : ℝ) ≤ 600).trans
      (le_max_left _ _)))).trans hT
  have hT_gt1 : 1 < T := one_lt_of_exp_exp_25 hT_25
  have hT_exp1 : Real.exp 1 < T := exp_one_lt_of_exp_exp_25 hT_25
  have hlogT_ge : Real.exp 600 ≤ Real.log T := by
    have h1 := Real.log_le_log (Real.exp_pos _) hT
    rw [Real.log_exp] at h1
    exact (Real.exp_le_exp.mpr (le_max_left _ _)).trans h1
  have hlogT_pos : 0 < Real.log T := lt_of_lt_of_le (Real.exp_pos 600) hlogT_ge
  let P : ℕ → Finset ℕ := fun l ↦
    (Finset.Ioc ⌊T ^ kirilaAlpha (l - 1) T⌋₊ ⌊T ^ kirilaAlpha l T⌋₊).filter Nat.Prime
  let S : ℕ → Finset ℕ := fun l ↦ (P l).image (Nat.count Nat.Prime)
  let F : ℕ → (ℕ → Circle) → ℝ := fun l x ↦
    (truncExpReal (r l) (k * kirilaSteinhausSum (Real.log T) l j T x)) ^ 2
  have hsq_prod : (fun x : ℕ → Circle ↦
      (∏ l ∈ Finset.Icc 1 j,
        truncExpReal (r l) (k * kirilaSteinhausSum (Real.log T) l j T x)) ^ 2) =
      fun x ↦ ∏ l ∈ Finset.Icc 1 j, F l x :=
    funext fun x ↦ (Finset.prod_pow _ 2 _).symm
  rw [hsq_prod]
  have hF_cont : ∀ l ∈ Finset.Icc 1 j, Continuous (F l) := fun l hl ↦ by
    obtain ⟨hl1, hlj⟩ := Finset.mem_Icc.mp hl
    have hX := (kirilaSteinhausSum_props hT_25 hl1 hlj).1
    have htr : Continuous fun x ↦
        truncExpReal (r l) (k * kirilaSteinhausSum (Real.log T) l j T x) := by
      simp_rw [truncExpReal_def]
      exact continuous_finsetSum _ fun m _ ↦ ((continuous_const.mul hX).pow m).div_const _
    exact htr.pow 2
  have hF_dep : ∀ l ∈ Finset.Icc 1 j, ∀ x₁ x₂ : ℕ → Circle,
      (∀ c ∈ S l, x₁ c = x₂ c) → F l x₁ = F l x₂ := fun l hl x₁ x₂ hEq ↦ by
    obtain ⟨hl1, hlj⟩ := Finset.mem_Icc.mp hl
    dsimp only [F]
    rw [(kirilaSteinhausSum_props hT_25 hl1 hlj).2.1 x₁ x₂ hEq]
  have hdisj : Set.Pairwise (Finset.Icc 1 j : Set ℕ) fun l₁ l₂ ↦ Disjoint (S l₁) (S l₂) :=
    fun l₁ hl₁ l₂ hl₂ hne ↦ disjoint_kirila_block_coords hT_gt1
      (Finset.mem_Icc.mp hl₁).1 (Finset.mem_Icc.mp hl₂).1 hne
  rw [integral_prod_disjoint_coords (Finset.Icc 1 j) S F hF_cont hF_dep hdisj]
  have hblock1 : ∫ x : ℕ → Circle, F 1 x ∂TauCeti.haarProb (ℕ → Circle) ≤
      C_bl1 * Real.exp (k ^ 2 * ∑ p ∈ P 1, (1 : ℝ) / (p : ℝ)) := by
    have hprops := kirilaSteinhausSum_props hT_25 le_rfl hj1
    have hstep1 := integral_truncExpReal_sq_le_exp hprops.1 hprops.2.2 (r 1) hk.le
    have hfl0 : ⌊T ^ kirilaAlpha (1 - 1) T⌋₊ = 1 := by
      rw [Nat.sub_self, kirilaAlpha_zero_left, Real.rpow_zero]; norm_num
    have hP1 : P 1 = (Finset.Ioc 1 ⌊T ^ kirilaAlpha 1 T⌋₊).filter Nat.Prime := by
      dsimp only [P]; rw [hfl0]
    let a : ℕ → ℝ := fun p ↦ kirilaWeight (Real.log T) j T p / Real.sqrt p
    let b : ℕ → ℝ := fun p ↦
      if p ^ 2 ≤ ⌊T ^ kirilaAlpha 1 T⌋₊ then kirilaWeight (Real.log T) j T (p ^ 2) / (p : ℝ) else 0
    have hfun : (fun x : ℕ → Circle ↦
        Real.exp (2 * k * kirilaSteinhausSum (Real.log T) 1 j T x)) =
        fun x ↦ Real.exp ((2 * k) * ∑ p ∈ P 1,
          (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
            b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re)) :=
      funext fun x ↦ by rw [kirilaSteinhausSum_one_eq_prime_and_sq hT_25 j x, hP1]
    have ha_bd : ∀ p ∈ P 1, 0 ≤ a p ∧ a p ≤ 1 / Real.sqrt p := fun p hp ↦ by
      obtain ⟨hI, hpp⟩ := Finset.mem_filter.mp hp
      have hp_le : (p : ℝ) ≤ T ^ kirilaAlpha j T :=
        ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hI).2).trans (Nat.floor_le (by positivity))).trans
          (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (kirilaAlpha_mono hj1 T))
      exact ⟨div_nonneg (kirilaWeight_nonneg hT_gt1 hp_le) (Real.sqrt_nonneg _),
        div_le_div_of_nonneg_right (kirilaWeight_prime_le_one hj1 hT_exp1 hpp) (Real.sqrt_nonneg _)⟩
    have hb_bd : ∀ p ∈ P 1, 0 ≤ b p ∧ b p ≤ 1 / (2 * (p : ℝ)) := fun p hp ↦ by
      have hpp := (Finset.mem_filter.mp hp).2
      dsimp only [b]; split_ifs with hsq
      · have hp2_le : ((p ^ 2 : ℕ) : ℝ) ≤ T ^ kirilaAlpha j T :=
          ((Nat.cast_le.mpr hsq).trans (Nat.floor_le (by positivity))).trans
            (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (kirilaAlpha_mono hj1 T))
        refine ⟨div_nonneg (kirilaWeight_nonneg hT_gt1 hp2_le) (Nat.cast_nonneg _), ?_⟩
        calc kirilaWeight (Real.log T) j T (p ^ 2) / (p : ℝ)
            ≤ (1 / 2 : ℝ) / (p : ℝ) :=
              div_le_div_of_nonneg_right (kirilaWeight_prime_sq_le_half hj1 hT_exp1 hpp)
                (Nat.cast_nonneg _)
          _ = 1 / (2 * (p : ℝ)) := by ring
      · exact ⟨le_rfl, by positivity⟩
    have hstep2 := hbl1 (fun p hp ↦ (Finset.mem_filter.mp hp).2) ha_bd hb_bd
    have hsum_sq : ∑ p ∈ P 1, (a p) ^ 2 ≤ ∑ p ∈ P 1, (1 : ℝ) / (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      have h1 := pow_le_pow_left₀ (ha_bd p hp).1 (ha_bd p hp).2 2
      exact h1.trans_eq (by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg p)])
    have hstep3 : C_bl1 * Real.exp (((2 * k) ^ 2 / 4) * ∑ p ∈ P 1, (a p) ^ 2) ≤
        C_bl1 * Real.exp (k ^ 2 * ∑ p ∈ P 1, (1 : ℝ) / (p : ℝ)) := by
      have hk2 : (2 * k) ^ 2 / 4 = k ^ 2 := by ring
      rw [hk2]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg k))) hC_bl1.le
    rw [hfun] at hstep1
    exact hstep1.trans (hstep2.trans hstep3)
  have hblock_ge2 : ∀ l ∈ (Finset.Icc 1 j).erase 1,
      ∫ x : ℕ → Circle, F l x ∂TauCeti.haarProb (ℕ → Circle) ≤
        Real.exp (k ^ 2 * ∑ p ∈ P l, (1 : ℝ) / (p : ℝ)) := fun l hl ↦ by
    obtain ⟨hl_ne1, hl_Icc⟩ := Finset.mem_erase.mp hl
    obtain ⟨hl1, hlj⟩ := Finset.mem_Icc.mp hl_Icc
    have hl2 : 2 ≤ l := by omega
    have hprops := kirilaSteinhausSum_props hT_25 hl1 hlj
    have hstep1 := integral_truncExpReal_sq_le_exp hprops.1 hprops.2.2 (r l) hk.le
    let a : ℕ → ℝ := fun p ↦ kirilaWeight (Real.log T) j T p / Real.sqrt p
    have hfun : (fun x : ℕ → Circle ↦
        Real.exp (2 * k * kirilaSteinhausSum (Real.log T) l j T x)) =
        fun x ↦ Real.exp ((2 * k) * ∑ p ∈ P l,
          a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re) :=
      funext fun x ↦ by rw [kirilaSteinhausSum_eq_prime_sum hT_25 hl2 x]
    have hstep2 := integral_exp_prime_sum_le (P := P l)
      (fun p hp ↦ (Finset.mem_filter.mp hp).2) a (2 * k)
    have hsum_sq : ∑ p ∈ P l, (a p) ^ 2 ≤ ∑ p ∈ P l, (1 : ℝ) / (p : ℝ) := by
      refine Finset.sum_le_sum fun p hp ↦ ?_
      obtain ⟨hI, hpp⟩ := Finset.mem_filter.mp hp
      have hp_le : (p : ℝ) ≤ T ^ kirilaAlpha j T :=
        ((Nat.cast_le.mpr (Finset.mem_Ioc.mp hI).2).trans (Nat.floor_le (by positivity))).trans
          (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (kirilaAlpha_mono hlj T))
      have ha_nn : 0 ≤ a p := div_nonneg (kirilaWeight_nonneg hT_gt1 hp_le) (Real.sqrt_nonneg _)
      have ha_le : a p ≤ 1 / Real.sqrt p :=
        div_le_div_of_nonneg_right (kirilaWeight_prime_le_one hj1 hT_exp1 hpp) (Real.sqrt_nonneg _)
      have h1 := pow_le_pow_left₀ ha_nn ha_le 2
      exact h1.trans_eq (by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg p)])
    have hk2 : (2 * k) ^ 2 / 4 = k ^ 2 := by ring
    rw [hfun] at hstep1
    have hstep3 : Real.exp ((2 * k) ^ 2 / 4 * ∑ p ∈ P l, (a p) ^ 2) ≤
        Real.exp (k ^ 2 * ∑ p ∈ P l, (1 : ℝ) / (p : ℝ)) := by
      rw [hk2]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg k))
    exact hstep1.trans (hstep2.trans hstep3)
  have h1_mem : 1 ∈ Finset.Icc 1 j := Finset.mem_Icc.mpr ⟨le_rfl, hj1⟩
  rw [← Finset.mul_prod_erase _ _ h1_mem]
  have hprod_ge2 : ∏ l ∈ (Finset.Icc 1 j).erase 1,
      ∫ x : ℕ → Circle, F l x ∂TauCeti.haarProb (ℕ → Circle) ≤
      ∏ l ∈ (Finset.Icc 1 j).erase 1, Real.exp (k ^ 2 * ∑ p ∈ P l, (1 : ℝ) / (p : ℝ)) :=
    Finset.prod_le_prod₀ (fun l _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) hblock_ge2
  have hcomb : (∫ x : ℕ → Circle, F 1 x ∂TauCeti.haarProb (ℕ → Circle)) *
      (∏ l ∈ (Finset.Icc 1 j).erase 1, ∫ x : ℕ → Circle, F l x ∂TauCeti.haarProb (ℕ → Circle)) ≤
      C_bl1 * Real.exp (k ^ 2 * ∑ l ∈ Finset.Icc 1 j, ∑ p ∈ P l, (1 : ℝ) / (p : ℝ)) := by
    calc _ ≤ (C_bl1 * Real.exp (k ^ 2 * ∑ p ∈ P 1, (1 : ℝ) / (p : ℝ))) *
              (∏ l ∈ (Finset.Icc 1 j).erase 1, Real.exp (k ^ 2 * ∑ p ∈ P l, (1 : ℝ) / (p : ℝ))) :=
            mul_le_mul hblock1 hprod_ge2
              (Finset.prod_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)
      _ = C_bl1 * (∏ l ∈ Finset.Icc 1 j, Real.exp (k ^ 2 * ∑ p ∈ P l, (1 : ℝ) / (p : ℝ))) := by
            rw [mul_assoc, Finset.mul_prod_erase (Finset.Icc 1 j)
              (fun l ↦ Real.exp (k ^ 2 * ∑ p ∈ P l, (1 : ℝ) / (p : ℝ))) h1_mem]
      _ = C_bl1 * Real.exp (k ^ 2 * ∑ l ∈ Finset.Icc 1 j, ∑ p ∈ P l, (1 : ℝ) / (p : ℝ)) := by
            rw [← Real.exp_sum, Finset.mul_sum]
  have htel : ∑ l ∈ Finset.Icc 1 j, ∑ p ∈ P l, (1 : ℝ) / (p : ℝ) ≤
      Real.log (Real.log T) + |EulerProduct.meisselMertensConstant| + 2 := by
    have hdisjP : Set.Pairwise (Finset.Icc 1 j : Set ℕ) fun l₁ l₂ ↦ Disjoint (P l₁) (P l₂) := by
      intro l₁ hl₁ l₂ hl₂ hne
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      have := disjoint_kirila_block_coords hT_gt1
        (Finset.mem_Icc.mp hl₁).1 (Finset.mem_Icc.mp hl₂).1 hne
      exact Finset.disjoint_left.mp this (Finset.mem_image_of_mem _ hp₁)
        (Finset.mem_image_of_mem _ hp₂)
    rw [← Finset.sum_biUnion hdisjP]
    have hα_le2 : kirilaAlpha j T ≤ 2 := by
      have h1 := kirilaAlpha_le_twenty_mul hT_M hjJ
      have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 10 := by
        rw [zpow_neg, zpow_natCast, one_div]
        exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hM))
      linarith
    have hsub : (Finset.Icc 1 j).biUnion P ⊆ (Finset.Icc 1 ⌊T ^ (2 : ℝ)⌋₊).filter Nat.Prime := by
      intro p hp
      obtain ⟨l, hl, hpP⟩ := Finset.mem_biUnion.mp hp
      obtain ⟨hI, hpp⟩ := Finset.mem_filter.mp hpP
      have hle : p ≤ ⌊T ^ (2 : ℝ)⌋₊ :=
        (Finset.mem_Ioc.mp hI).2.trans (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT_gt1.le
          ((kirilaAlpha_mono (Finset.mem_Icc.mp hl).2 T).trans hα_le2)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpp.one_le, hle⟩, hpp⟩
    have hT2_ge2 : 2 ≤ T ^ (2 : ℝ) := by
      have hT2 : (2 : ℝ) ≤ T := by
        linarith [hT_25, Real.add_one_le_exp (Real.exp 25), Real.add_one_le_exp (25 : ℝ)]
      calc (2 : ℝ) = 2 ^ (1 : ℝ) := (Real.rpow_one 2).symm
        _ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow (by norm_num) hT2 zero_le_one
        _ ≤ T ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT_gt1.le (by norm_num)
    have hsum_le := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun p : ℕ ↦ (1 : ℝ) / (p : ℝ)) (fun p _ _ ↦ by positivity)
    have hmert := (abs_le.mp
      (EulerProduct.abs_sum_prime_one_div_sub_log_log_sub_meisselMertens_le hT2_ge2)).2
    have hlogT2 : Real.log (T ^ (2 : ℝ)) = 2 * Real.log T := by
      rw [Real.log_rpow (by linarith)]
    have hloglogT2 : Real.log (Real.log (T ^ (2 : ℝ))) ≤ Real.log (Real.log T) + 1 := by
      rw [hlogT2, Real.log_mul (by norm_num) hlogT_pos.ne']
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [← Real.log_exp 1]
        exact Real.log_le_log (by norm_num) Real.exp_one_gt_two.le
      linarith
    have herr : 15 / Real.log (T ^ (2 : ℝ)) ≤ 1 := by
      rw [hlogT2, div_le_one (by linarith)]
      have h600 : (600 : ℝ) ≤ Real.log T :=
        (by linarith [Real.add_one_le_exp (600 : ℝ)] : (600 : ℝ) ≤ Real.exp 600).trans hlogT_ge
      linarith
    have hM_le : EulerProduct.meisselMertensConstant ≤ |EulerProduct.meisselMertensConstant| :=
      le_abs_self _
    linarith
  calc _ ≤ C_bl1 * Real.exp (k ^ 2 * (Real.log (Real.log T) +
              |EulerProduct.meisselMertensConstant| + 2)) :=
            hcomb.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_left htel (sq_nonneg k))) hC_bl1.le)
    _ = C_bl1 * Real.exp (k ^ 2 * (|EulerProduct.meisselMertensConstant| + 2)) *
          Real.exp (k ^ 2 * Real.log (Real.log T)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ = C_bl1 * Real.exp (k ^ 2 * (|EulerProduct.meisselMertensConstant| + 2)) *
          (Real.log T) ^ (k ^ 2) := by
            congr 1; rw [Real.rpow_def_of_pos hlogT_pos]; ring_nf

/-! ## Section 2: Disjoint Prime-Power Factorization and Degree/Decay Lemmas -/

/-- Disjoint-block Steinhaus factorization combining the truncated-exponential product over
blocks `1 .. j` with the `2s`-th moment of the prime-only block `j + 1`. -/
theorem integral_prod_truncExp_sq_mul_prime_pow_le {k : ℝ} (hk : 0 < k) {C_bl1 : ℝ}
    (hbl1 : ∀ {P : Finset ℕ}, (∀ p ∈ P, p.Prime) →
      ∀ {a b : ℕ → ℝ},
        (∀ p ∈ P, 0 ≤ a p ∧ a p ≤ 1 / Real.sqrt p) →
        (∀ p ∈ P, 0 ≤ b p ∧ b p ≤ 1 / (2 * (p : ℝ))) →
        ∫ x : ℕ → Circle,
          Real.exp ((2 * k) * ∑ p ∈ P, (a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re +
            b p * ((SteinhausMultiplicative.steinhausChar p x : ℂ) ^ 2).re))
          ∂TauCeti.haarProb (ℕ → Circle) ≤
          C_bl1 * Real.exp (((2 * k) ^ 2 / 4) * ∑ p ∈ P, (a p) ^ 2))
    (hC_bl1 : 0 < C_bl1) {T : ℝ}
    (hT : Real.exp (Real.exp (max 600 (4 * |EulerProduct.meisselMertensConstant| + 100))) ≤ T)
    {M j q s : ℕ} (hM : 1 ≤ M) (hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T)
    (hj1 : 1 ≤ j) (hj_lt : j < kirilaJ M T) (hq1 : j + 1 ≤ q) (_hqJ : q ≤ kirilaJ M T)
    (hs1 : 1 ≤ s) (r : ℕ → ℕ) :
    ∫ x : ℕ → Circle,
      ((∏ l ∈ Finset.Icc 1 j,
          truncExpReal (r l) (k * kirilaSteinhausSum (Real.log T) l j T x)) *
        (kirilaSteinhausSum (Real.log T) (j + 1) q T x) ^ s) ^ 2
      ∂TauCeti.haarProb (ℕ → Circle) ≤
      (C_bl1 * Real.exp (k ^ 2 * (|EulerProduct.meisselMertensConstant| + 2)) *
        (Real.log T) ^ (k ^ 2)) *
      (2 * Real.exp 1 * (s : ℝ) * ((s : ℝ) * 10 / Real.exp 1) ^ s) := by
  have hT_25 : Real.exp (Real.exp 25) ≤ T :=
    (Real.exp_le_exp.mpr (Real.exp_le_exp.mpr ((by norm_num : (25 : ℝ) ≤ 600).trans
      (le_max_left _ _)))).trans hT
  have hT_gt1 : 1 < T := one_lt_of_exp_exp_25 hT_25
  have hT_exp1 : Real.exp 1 < T := exp_one_lt_of_exp_exp_25 hT_25
  let P : ℕ → Finset ℕ := fun l ↦
    (Finset.Ioc ⌊T ^ kirilaAlpha (l - 1) T⌋₊ ⌊T ^ kirilaAlpha l T⌋₊).filter Nat.Prime
  let S : ℕ → Finset ℕ := fun l ↦ (P l).image (Nat.count Nat.Prime)
  let F₀ : (ℕ → Circle) → ℝ := fun x ↦
    (∏ l ∈ Finset.Icc 1 j, truncExpReal (r l) (k * kirilaSteinhausSum (Real.log T) l j T x)) ^ 2
  let F₁ : (ℕ → Circle) → ℝ := fun x ↦
    (kirilaSteinhausSum (Real.log T) (j + 1) q T x) ^ (2 * s)
  have hrew : (fun x : ℕ → Circle ↦
      ((∏ l ∈ Finset.Icc 1 j,
          truncExpReal (r l) (k * kirilaSteinhausSum (Real.log T) l j T x)) *
        (kirilaSteinhausSum (Real.log T) (j + 1) q T x) ^ s) ^ 2) =
      fun x ↦ ∏ i ∈ ({0, 1} : Finset ℕ), (if i = 0 then F₀ x else F₁ x) := by
    ext x
    rw [Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
    simp only [↓reduceIte, one_ne_zero, F₀, F₁, mul_pow, ← pow_mul, mul_comm s 2]
  rw [hrew]
  let S' : ℕ → Finset ℕ := fun i ↦ if i = 0 then (Finset.Icc 1 j).biUnion S else S (j + 1)
  have hF₀_cont : Continuous F₀ := by
    refine (continuous_finsetProd _ fun l hl ↦ ?_).pow 2
    obtain ⟨hl1, hlj⟩ := Finset.mem_Icc.mp hl
    have hX := (kirilaSteinhausSum_props hT_25 hl1 hlj).1
    simp_rw [truncExpReal_def]
    exact continuous_finsetSum _ fun m _ ↦ ((continuous_const.mul hX).pow m).div_const _
  have hF₁_cont : Continuous F₁ :=
    (kirilaSteinhausSum_props hT_25 (by omega : 1 ≤ j + 1) hq1).1.pow (2 * s)
  have hcont : ∀ i ∈ ({0, 1} : Finset ℕ), Continuous (fun x ↦ if i = 0 then F₀ x else F₁ x) := by
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | h1
    · simpa using hF₀_cont
    · rw [Finset.mem_singleton.mp h1]; simpa using hF₁_cont
  have hdep : ∀ i ∈ ({0, 1} : Finset ℕ), ∀ x₁ x₂ : ℕ → Circle,
      (∀ c ∈ S' i, x₁ c = x₂ c) →
        (if i = 0 then F₀ x₁ else F₁ x₁) = (if i = 0 then F₀ x₂ else F₁ x₂) := by
    intro i hi x₁ x₂ hEq
    rcases Finset.mem_insert.mp hi with rfl | h1
    · simp only [↓reduceIte, F₀]
      congr 1
      refine Finset.prod_congr rfl fun l hl ↦ ?_
      obtain ⟨hl1, hlj⟩ := Finset.mem_Icc.mp hl
      have hEq_l : ∀ c ∈ S l, x₁ c = x₂ c := fun c hc ↦
        hEq c (by simpa only [S', ↓reduceIte] using Finset.mem_biUnion.mpr ⟨l, hl, hc⟩)
      rw [(kirilaSteinhausSum_props hT_25 hl1 hlj).2.1 x₁ x₂ hEq_l]
    · have hi1 : i = 1 := Finset.mem_singleton.mp h1
      subst hi1
      simp only [one_ne_zero, ↓reduceIte, F₁]
      have hEq1 : ∀ c ∈ S (j + 1), x₁ c = x₂ c := fun c hc ↦
        hEq c (by simpa only [S', one_ne_zero, ↓reduceIte] using hc)
      rw [(kirilaSteinhausSum_props hT_25 (by omega : 1 ≤ j + 1) hq1).2.1 x₁ x₂ hEq1]
  have hdisj : Set.Pairwise (({0, 1} : Finset ℕ) : Set ℕ) fun i₁ i₂ ↦ Disjoint (S' i₁) (S' i₂) := by
    have h01 : Disjoint ((Finset.Icc 1 j).biUnion S) (S (j + 1)) := by
      refine Finset.disjoint_left.mpr fun c hc₁ hc₂ ↦ ?_
      obtain ⟨l, hl, hcl⟩ := Finset.mem_biUnion.mp hc₁
      obtain ⟨hl1, _⟩ := Finset.mem_Icc.mp hl
      exact Finset.disjoint_left.mp
        (disjoint_kirila_block_coords hT_gt1 hl1 (by omega) (by omega)) hcl hc₂
    intro i₁ hi₁ i₂ hi₂ hne
    rcases Finset.mem_insert.mp hi₁ with rfl | hi₁'
    · have hi₂' : i₂ = 1 :=
        Finset.mem_singleton.mp ((Finset.mem_insert.mp hi₂).resolve_left hne.symm)
      subst hi₂'; simpa only [S', ↓reduceIte, one_ne_zero] using h01
    · have hi₁'' : i₁ = 1 := Finset.mem_singleton.mp hi₁'
      subst hi₁''
      have hi₂' : i₂ = 0 := (Finset.mem_insert.mp hi₂).resolve_right (by simpa using hne.symm)
      subst hi₂'; simpa only [S', ↓reduceIte, one_ne_zero] using h01.symm
  rw [integral_prod_disjoint_coords ({0, 1} : Finset ℕ) S'
    (fun i x ↦ if i = 0 then F₀ x else F₁ x) hcont hdep hdisj,
    Finset.prod_pair (by decide : (0 : ℕ) ≠ 1)]
  simp only [↓reduceIte, one_ne_zero]
  have hbd0 := integral_prod_truncExp_sq_le hk hbl1 hC_bl1 hT hM hT_M hj1 hj_lt.le r
  have hbd1 : ∫ x : ℕ → Circle, F₁ x ∂TauCeti.haarProb (ℕ → Circle) ≤
      2 * Real.exp 1 * (s : ℝ) * ((s : ℝ) * 10 / Real.exp 1) ^ s := by
    let a : ℕ → ℝ := fun p ↦ kirilaWeight (Real.log T) q T p / Real.sqrt p
    have hF₁_eq : F₁ = fun x ↦
        (∑ p ∈ P (j + 1), a p * (SteinhausMultiplicative.steinhausChar p x : ℂ).re) ^ (2 * s) := by
      ext x; dsimp only [F₁]; rw [kirilaSteinhausSum_eq_prime_sum hT_25 (by omega : 2 ≤ j + 1) x]
    rw [hF₁_eq]
    have ha_nn : ∀ p ∈ P (j + 1), 0 ≤ a p := fun p hp ↦ by
      have hp_le : (p : ℝ) ≤ T ^ kirilaAlpha q T :=
        ((Nat.cast_le.mpr (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).2).trans
          (Nat.floor_le (by positivity))).trans
          (Real.rpow_le_rpow_of_exponent_le hT_gt1.le (kirilaAlpha_mono hq1 T))
      exact div_nonneg (kirilaWeight_nonneg hT_gt1 hp_le) (Real.sqrt_nonneg _)
    have hV : ∑ p ∈ P (j + 1), (a p) ^ 2 ≤ 10 := by
      have hsq : ∑ p ∈ P (j + 1), (a p) ^ 2 ≤ ∑ p ∈ P (j + 1), (1 : ℝ) / (p : ℝ) := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        have hpp := (Finset.mem_filter.mp hp).2
        have ha_le : a p ≤ 1 / Real.sqrt p :=
          div_le_div_of_nonneg_right
            (kirilaWeight_prime_le_one (by omega : 1 ≤ q) hT_exp1 hpp) (Real.sqrt_nonneg _)
        have h1 := pow_le_pow_left₀ (ha_nn p hp) ha_le 2
        exact h1.trans_eq (by rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg p)])
      have hy_ge2 : 2 ≤ T ^ kirilaAlpha j T := by
        have hlog25 : (25 : ℝ) ≤ Real.log T :=
          (by linarith [Real.add_one_le_exp (25 : ℝ)] : (25 : ℝ) ≤ Real.exp 25).trans
            (by simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hT_25)
        have h1 : Real.log T < T ^ kirilaAlpha 1 T := log_lt_rpow_alpha_one hT_25
        have h2 : T ^ kirilaAlpha 1 T ≤ T ^ kirilaAlpha j T :=
          Real.rpow_le_rpow_of_exponent_le hT_gt1.le (kirilaAlpha_mono hj1 T)
        linarith
      have hyz : T ^ kirilaAlpha j T ≤ T ^ kirilaAlpha (j + 1) T :=
        Real.rpow_le_rpow_of_exponent_le hT_gt1.le (kirilaAlpha_mono (Nat.le_succ j) T)
      have hz_pow : T ^ kirilaAlpha (j + 1) T ≤ (T ^ kirilaAlpha j T) ^ (20 : ℝ) := by
        rw [← Real.rpow_mul (by linarith), kirilaAlpha_succ hj1 T, mul_comm]
      have hten := sum_Ioc_prime_one_div_le_ten_of_le_pow hy_ge2 hyz hz_pow
      have hP_eq : P (j + 1) =
          (Finset.Ioc ⌊T ^ kirilaAlpha j T⌋₊ ⌊T ^ kirilaAlpha (j + 1) T⌋₊).filter Nat.Prime := by
        dsimp only [P]; rw [Nat.add_sub_cancel]
      rw [hP_eq]
      exact hsq.trans hten
    exact integral_prime_sum_even_pow_le (fun p hp ↦ (Finset.mem_filter.mp hp).2) ha_nn
      (by norm_num) hV hs1
  have hF₁_nn : 0 ≤ ∫ x : ℕ → Circle, F₁ x ∂TauCeti.haarProb (ℕ → Circle) := by
    refine integral_nonneg fun x ↦ ?_
    dsimp only [F₁]; rw [pow_mul]; exact pow_nonneg (sq_nonneg _) s
  have hlogT_nn : 0 ≤ Real.log T := Real.log_nonneg hT_gt1.le
  exact mul_le_mul hbd0 hbd1 hF₁_nn
    (mul_nonneg (by positivity) (Real.rpow_nonneg hlogT_nn _))

/-- Uniform `exp 4` upper bound on the product of truncated-exponential relative-error factors
over blocks `1 .. j`. -/
theorem prod_one_add_two_exp_neg_half_sq_le {k : ℝ} (hk : 0 < k) {M j : ℕ} {T : ℝ}
    (hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) (hT_exp1 : Real.exp 1 < T)
    (hjJ : j ≤ kirilaJ M T)
    (hM_r : 4 ≤ 8 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ))) :
    ∏ l ∈ Finset.Icc 1 j,
      (1 + 2 * Real.exp (-((Nat.ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ))) : ℝ) / 2))) ^ 2 ≤
      Real.exp 4 := by
  have h20_pow : (2 : ℝ) ≤ (20 : ℝ) ^ (3 / 4 : ℝ) := by
    have h1 : (2 : ℝ) ^ (4 : ℕ) ≤ ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast ((20 : ℝ) ^ (3 / 4 : ℝ)) 4, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) h1
  have hfac : ∀ l ∈ Finset.Icc 1 j,
      (1 + 2 * Real.exp (-((Nat.ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ))) : ℝ) / 2))) ^ 2 ≤
        Real.exp (4 * (1 / 2 : ℝ) ^ (j - l + 1)) := fun l hl ↦ by
    obtain ⟨hl1, hlj⟩ := Finset.mem_Icc.mp hl
    have hαl_pos : 0 < kirilaAlpha l T := kirilaAlpha_pos hl1 hT_exp1
    have hαj_pos : 0 < kirilaAlpha j T := kirilaAlpha_pos (hl1.trans hlj) hT_exp1
    have hα_rel : kirilaAlpha l T * (20 : ℝ) ^ (j - l) = kirilaAlpha j T := by
      rw [kirilaAlpha_of_pos hl1 T, kirilaAlpha_of_pos (hl1.trans hlj) T]
      have hpow : (20 : ℝ) ^ (j - 1) = (20 : ℝ) ^ (l - 1) * (20 : ℝ) ^ (j - l) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]; ring
    have hαl_le : kirilaAlpha l T ≤ 20 * (10 : ℝ) ^ (-(M : ℤ)) / (20 : ℝ) ^ (j - l) := by
      rw [le_div_iff₀ (by positivity), hα_rel]
      exact kirilaAlpha_le_twenty_mul hT_M hjJ
    have hinv_ge : (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) *
        ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (j - l) ≤ kirilaAlpha l T ^ (-(3 / 4 : ℝ)) := by
      have h1 := Real.rpow_le_rpow_of_nonpos hαl_pos hαl_le (by norm_num : -(3 / 4 : ℝ) ≤ 0)
      have h2 : (20 * (10 : ℝ) ^ (-(M : ℤ)) / (20 : ℝ) ^ (j - l)) ^ (-(3 / 4 : ℝ)) =
          (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) *
            ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (j - l) := by
        rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast (20 : ℝ) (j - l),
          ← Real.rpow_mul (by norm_num), div_eq_mul_inv, ← Real.rpow_neg (by norm_num),
          show -(((j - l : ℕ) : ℝ) * -(3 / 4 : ℝ)) = (3 / 4 : ℝ) * ((j - l : ℕ) : ℝ) by ring,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]
      linarith
    have hpow2 : ((j - l + 1 : ℕ) : ℝ) ≤ ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (j - l) := by
      have hnat : j - l + 1 ≤ 2 ^ (j - l) := Nat.succ_le_of_lt (Nat.lt_two_pow_self)
      calc ((j - l + 1 : ℕ) : ℝ) ≤ ((2 ^ (j - l) : ℕ) : ℝ) := Nat.cast_le.mpr hnat
        _ = (2 : ℝ) ^ (j - l) := by push_cast; rfl
        _ ≤ ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (j - l) := pow_le_pow_left₀ (by norm_num) h20_pow _
    have hr_ge : 4 * ((j - l + 1 : ℕ) : ℝ) ≤
        (Nat.ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ))) : ℝ) := by
      have hceil := Nat.le_ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ)))
      calc 4 * ((j - l + 1 : ℕ) : ℝ)
          ≤ 4 * ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (j - l) := by linarith
        _ ≤ (8 * k * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ))) *
              ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (j - l) :=
            mul_le_mul_of_nonneg_right hM_r (by positivity)
        _ = 8 * k * ((20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (-(3 / 4 : ℝ)) *
              ((20 : ℝ) ^ (3 / 4 : ℝ)) ^ (j - l)) := by ring
        _ ≤ 8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ)) :=
            mul_le_mul_of_nonneg_left hinv_ge (by positivity)
        _ ≤ _ := hceil
    have hexp_le : Real.exp (-((Nat.ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ))) : ℝ) / 2)) ≤
        (1 / 2 : ℝ) ^ (j - l + 1) := by
      have he2 : (2 : ℝ) ≤ Real.exp 2 := by
        have := Real.add_one_le_exp (2 : ℝ); linarith
      have hinv_e2 : Real.exp (-2 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he2
      calc Real.exp (-((Nat.ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ))) : ℝ) / 2))
          ≤ Real.exp (-(2 * ((j - l + 1 : ℕ) : ℝ))) := Real.exp_le_exp.mpr (by linarith)
        _ = (Real.exp (-2 : ℝ)) ^ (j - l + 1) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
        _ ≤ (1 / 2 : ℝ) ^ (j - l + 1) := pow_le_pow_left₀ (Real.exp_nonneg _) hinv_e2 _
    have h1x : 1 + 2 * Real.exp (-((Nat.ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ))) : ℝ) / 2)) ≤
        Real.exp (2 * (1 / 2 : ℝ) ^ (j - l + 1)) := by
      have hlin := Real.add_one_le_exp (2 * (1 / 2 : ℝ) ^ (j - l + 1))
      linarith
    calc _ ≤ (Real.exp (2 * (1 / 2 : ℝ) ^ (j - l + 1))) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1x 2
      _ = Real.exp (4 * (1 / 2 : ℝ) ^ (j - l + 1)) := by
            rw [← Real.exp_natCast_mul]; congr 1; ring
  have hsum_geom : ∑ l ∈ Finset.Icc 1 j, (1 / 2 : ℝ) ^ (j - l + 1) ≤ 1 := by
    have hbij : ∑ l ∈ Finset.Icc 1 j, (1 / 2 : ℝ) ^ (j - l + 1) =
        ∑ m ∈ Finset.range j, (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ m := by
      refine Finset.sum_bij (fun l _ ↦ j - l)
        (fun l hl ↦ Finset.mem_range.mpr (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₂; omega)
        (fun m hm ↦ ⟨j - m, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega,
          by omega⟩, by have := Finset.mem_range.mp hm; omega⟩)
        (fun l _ ↦ by rw [pow_succ', mul_comm])
    rw [hbij, ← Finset.mul_sum, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
    have hgeom_eq : (1 / 2 : ℝ) * (((1 / 2 : ℝ) ^ j - 1) / (1 / 2 - 1)) = 1 - (1 / 2 : ℝ) ^ j := by
      ring
    linarith
  calc ∏ l ∈ Finset.Icc 1 j,
        (1 + 2 * Real.exp (-((Nat.ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ))) : ℝ) / 2))) ^ 2
      ≤ ∏ l ∈ Finset.Icc 1 j, Real.exp (4 * (1 / 2 : ℝ) ^ (j - l + 1)) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ sq_nonneg _) hfac
    _ = Real.exp (4 * ∑ l ∈ Finset.Icc 1 j, (1 / 2 : ℝ) ^ (j - l + 1)) := by
          rw [← Real.exp_sum, Finset.mul_sum]
    _ ≤ Real.exp 4 := Real.exp_le_exp.mpr (by linarith)

/-- Multi-scale degree exponent bound `∑_{l=1}^j α_l * ⌈8 k α_l^(-3/4)⌉ ≤ 1 / 20`. -/
theorem sum_kirilaAlpha_mul_ceil_r_le {k : ℝ} (hk : 0 < k) {M j : ℕ} {T : ℝ}
    (hM : 3 ≤ M) (hT_M : Real.exp (Real.exp (10 ^ ((M : ℝ) / 2))) ≤ T) (hT_exp1 : Real.exp 1 < T)
    (hjJ : j ≤ kirilaJ M T)
    (hM_deg : 2 * (8 * k + 1) * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 4 : ℝ) ≤ 1 / 20) :
    ∑ l ∈ Finset.Icc 1 j,
      kirilaAlpha l T * (Nat.ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ))) : ℝ) ≤ 1 / 20 := by
  rcases eq_or_ne j 0 with rfl | hj0
  · simp
  have h120_pow : (1 / 20 : ℝ) ^ (1 / 4 : ℝ) ≤ 1 / 2 := by
    have h1 : ((1 / 20 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) ≤ (1 / 2 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by norm_num) h1
  have hαj_le : kirilaAlpha j T ≤ 20 * (10 : ℝ) ^ (-(M : ℤ)) := kirilaAlpha_le_twenty_mul hT_M hjJ
  have hαj_le1 : kirilaAlpha j T ≤ 1 := by
    have h10 : (10 : ℝ) ^ (-(M : ℤ)) ≤ 1 / 1000 := by
      rw [zpow_neg, zpow_natCast, one_div]
      exact inv_anti₀ (by norm_num) (le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) hM))
    linarith
  have hterm : ∀ l ∈ Finset.Icc 1 j,
      kirilaAlpha l T * (Nat.ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ))) : ℝ) ≤
        (8 * k + 1) * kirilaAlpha j T ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j - l) := fun l hl ↦ by
    obtain ⟨hl1, hlj⟩ := Finset.mem_Icc.mp hl
    have hαl_pos : 0 < kirilaAlpha l T := kirilaAlpha_pos hl1 hT_exp1
    have hαl_le1 : kirilaAlpha l T ≤ 1 := (kirilaAlpha_mono hlj T).trans hαj_le1
    have hceil_lt :=
      Nat.ceil_lt_add_one (by positivity : 0 ≤ 8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ)))
    have hmul : kirilaAlpha l T * kirilaAlpha l T ^ (-(3 / 4 : ℝ)) =
        kirilaAlpha l T ^ (1 / 4 : ℝ) := by
      conv_lhs => arg 1; rw [← Real.rpow_one (kirilaAlpha l T)]
      rw [← Real.rpow_add hαl_pos]; norm_num
    have hαl_le_q : kirilaAlpha l T ≤ kirilaAlpha l T ^ (1 / 4 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (kirilaAlpha l T)]
      exact Real.rpow_le_rpow_of_exponent_ge hαl_pos hαl_le1 (by norm_num)
    have hα_rel : kirilaAlpha l T = kirilaAlpha j T * (1 / 20 : ℝ) ^ (j - l) := by
      rw [kirilaAlpha_of_pos hl1 T, kirilaAlpha_of_pos (Nat.pos_of_ne_zero hj0) T]
      have hpow : (20 : ℝ) ^ (j - 1) = (20 : ℝ) ^ (l - 1) * (20 : ℝ) ^ (j - l) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow, one_div, inv_pow]
      field_simp [(by positivity : (20 : ℝ) ^ (j - l) ≠ 0)]
    have hαq_le : kirilaAlpha l T ^ (1 / 4 : ℝ) ≤
        kirilaAlpha j T ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j - l) := by
      rw [hα_rel, Real.mul_rpow (kirilaAlpha_nonneg j T) (by positivity)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg (kirilaAlpha_nonneg j T) _)
      rw [← Real.rpow_natCast (1 / 20 : ℝ) (j - l), ← Real.rpow_mul (by norm_num),
        mul_comm ((j - l : ℕ) : ℝ), Real.rpow_mul (by norm_num), Real.rpow_natCast]
      exact pow_le_pow_left₀ (by positivity) h120_pow _
    calc kirilaAlpha l T * (Nat.ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ))) : ℝ)
        ≤ kirilaAlpha l T * (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ)) + 1) :=
          mul_le_mul_of_nonneg_left hceil_lt.le hαl_pos.le
      _ = 8 * k * (kirilaAlpha l T * kirilaAlpha l T ^ (-(3 / 4 : ℝ))) + kirilaAlpha l T := by ring
      _ = 8 * k * kirilaAlpha l T ^ (1 / 4 : ℝ) + kirilaAlpha l T := by rw [hmul]
      _ ≤ (8 * k + 1) * kirilaAlpha l T ^ (1 / 4 : ℝ) := by linarith
      _ ≤ (8 * k + 1) * (kirilaAlpha j T ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j - l)) :=
          mul_le_mul_of_nonneg_left hαq_le (by positivity)
      _ = (8 * k + 1) * kirilaAlpha j T ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j - l) := by ring
  have hgeom : ∑ l ∈ Finset.Icc 1 j, (1 / 2 : ℝ) ^ (j - l) ≤ 2 := by
    have hbij : ∑ l ∈ Finset.Icc 1 j, (1 / 2 : ℝ) ^ (j - l) =
        ∑ m ∈ Finset.range j, (1 / 2 : ℝ) ^ m := by
      refine Finset.sum_bij (fun l _ ↦ j - l)
        (fun l hl ↦ Finset.mem_range.mpr (by obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl; omega))
        (fun l₁ hl₁ l₂ hl₂ h ↦ by
          obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₁; obtain ⟨_, _⟩ := Finset.mem_Icc.mp hl₂; omega)
        (fun m hm ↦ ⟨j - m, Finset.mem_Icc.mpr ⟨by have := Finset.mem_range.mp hm; omega,
          by omega⟩, by have := Finset.mem_range.mp hm; omega⟩)
        (fun _ _ ↦ rfl)
    rw [hbij, geom_sum_eq (by norm_num : (1 / 2 : ℝ) ≠ 1)]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ j := by positivity
    linarith [show ((1 / 2 : ℝ) ^ j - 1) / (1 / 2 - 1) = 2 - 2 * (1 / 2 : ℝ) ^ j by ring]
  calc ∑ l ∈ Finset.Icc 1 j,
        kirilaAlpha l T * (Nat.ceil (8 * k * kirilaAlpha l T ^ (-(3 / 4 : ℝ))) : ℝ)
      ≤ ∑ l ∈ Finset.Icc 1 j,
          (8 * k + 1) * kirilaAlpha j T ^ (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (j - l) :=
        Finset.sum_le_sum hterm
    _ = (8 * k + 1) * kirilaAlpha j T ^ (1 / 4 : ℝ) *
          ∑ l ∈ Finset.Icc 1 j, (1 / 2 : ℝ) ^ (j - l) := by
        rw [← Finset.mul_sum]
    _ ≤ (8 * k + 1) * kirilaAlpha j T ^ (1 / 4 : ℝ) * 2 :=
        mul_le_mul_of_nonneg_left hgeom
          (mul_nonneg (by positivity) (Real.rpow_nonneg (kirilaAlpha_nonneg j T) _))
    _ ≤ 2 * (8 * k + 1) * (20 * (10 : ℝ) ^ (-(M : ℤ))) ^ (1 / 4 : ℝ) := by
        have hq := Real.rpow_le_rpow (kirilaAlpha_nonneg j T) hαj_le (by norm_num : (0 : ℝ) ≤ 1 / 4)
        nlinarith [hk]
    _ ≤ 1 / 20 := hM_deg

/-- Bivariate zero mean-value reduction for real-valued bivariate polynomials of degree
`U ≤ T^(3 / 40)`. -/
theorem biv_mean_value_of_IsBivPoly {C_mv T : ℝ} {U : ℕ} {f : ℝ → ℝ} {F : (ℕ → Circle) → ℝ}
    (hC_mv : 0 < C_mv) (hT : Real.exp 25 ≤ T)
    (hmv : ∀ {U' V' : ℕ} (d : ℕ → ℕ → ℂ), 1 ≤ U' → 1 ≤ V' →
      ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
          RiemannZeta.PairCorrelation.zetaZerosIoc T,
        (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) *
          ‖bivEval U' V' d ρ.im‖ ^ 2 ≤
        (RiemannZeta.PairCorrelation.zeroCount (2 * T) -
            RiemannZeta.PairCorrelation.zeroCount T +
          C_mv * (T * Real.log (U' * V' + 2) + (U' : ℝ) ^ 2 * (V' : ℝ) ^ 2 * (Real.log T) ^ 2)) *
          ∫ x : ℕ → Circle, ‖bivSteinhaus U' V' d x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle))
    (hbiv : IsBivPoly U U f F) (hU_le : (U : ℝ) ≤ T ^ (3 / 40 : ℝ)) :
    ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
        RiemannZeta.PairCorrelation.zetaZerosIoc T,
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * (f ρ.im) ^ 2 ≤
      (12 + 2 * C_mv) * T * Real.log T *
        ∫ x : ℕ → Circle, (F x) ^ 2 ∂TauCeti.haarProb (ℕ → Circle) := by
  obtain ⟨hU1, _, d, hf, hF⟩ := isBivPoly_iff.mp hbiv
  have hT_pos : 0 < T := lt_of_lt_of_le (Real.exp_pos 25) hT
  have hlogT_ge : 25 ≤ Real.log T := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos 25) hT
  have hT_ge10 : 10 ≤ T := by
    have := Real.add_one_le_exp (25 : ℝ); linarith
  have hstep := hmv d hU1 hU1
  have hLHS : ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
        RiemannZeta.PairCorrelation.zetaZerosIoc T,
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * ‖bivEval U U d ρ.im‖ ^ 2 =
      ∑ ρ ∈ RiemannZeta.PairCorrelation.zetaZerosIoc (2 * T) \
        RiemannZeta.PairCorrelation.zetaZerosIoc T,
      (RiemannZeta.PairCorrelation.zeroMultiplicity ρ : ℝ) * (f ρ.im) ^ 2 := by
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [← hf ρ.im, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hRHS_int : ∫ x : ℕ → Circle, ‖bivSteinhaus U U d x‖ ^ 2 ∂TauCeti.haarProb (ℕ → Circle) =
      ∫ x : ℕ → Circle, (F x) ^ 2 ∂TauCeti.haarProb (ℕ → Circle) := by
    congr 1; ext x; rw [← hF x, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hLHS, hRHS_int] at hstep
  have hzc_diff : RiemannZeta.PairCorrelation.zeroCount (2 * T) -
      RiemannZeta.PairCorrelation.zeroCount T ≤ 12 * T * Real.log T := by
    have hzc2T := zeroCount_le_three_mul_log (by linarith : 10 ≤ 2 * T)
    have hzcT_nn := RiemannZeta.PairCorrelation.zeroCount_nonneg T
    have hlog2T : Real.log (2 * T) ≤ 2 * Real.log T := by
      rw [Real.log_mul (by norm_num) hT_pos.ne']
      have hlog2 : Real.log 2 ≤ 1 := by
        rw [← Real.log_exp 1]; exact Real.log_le_log (by norm_num) Real.exp_one_gt_two.le
      linarith
    nlinarith
  have hlog_uv : Real.log ((U : ℝ) * (U : ℝ) + 2) ≤ Real.log T := by
    have hU2 : (U : ℝ) * (U : ℝ) ≤ T ^ (3 / 20 : ℝ) := by
      calc (U : ℝ) * (U : ℝ) ≤ T ^ (3 / 40 : ℝ) * T ^ (3 / 40 : ℝ) :=
            mul_le_mul hU_le hU_le (Nat.cast_nonneg _) (by positivity)
        _ = T ^ (3 / 20 : ℝ) := by rw [← Real.rpow_add hT_pos]; norm_num
    have hT320 : T ^ (3 / 20 : ℝ) + 2 ≤ T := by
      have h1 : T ^ (3 / 20 : ℝ) ≤ T ^ (1 / 2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      have h2 : T ^ (1 / 2 : ℝ) ≤ T / 2 := by
        have hsq : (T ^ (1 / 2 : ℝ)) ^ 2 ≤ (T / 2) ^ 2 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hT_pos.le]; norm_num; nlinarith
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      linarith
    exact Real.log_le_log (by positivity) (by linarith)
  have hU4_log2 : (U : ℝ) ^ 2 * (U : ℝ) ^ 2 * (Real.log T) ^ 2 ≤ T * Real.log T := by
    have hU4 : (U : ℝ) ^ 2 * (U : ℝ) ^ 2 ≤ T ^ (3 / 10 : ℝ) := by
      have hpow : ((U : ℝ) ^ 4) ≤ (T ^ (3 / 40 : ℝ)) ^ (4 : ℕ) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hU_le 4
      rw [← Real.rpow_natCast (T ^ (3 / 40 : ℝ)) 4, ← Real.rpow_mul hT_pos.le] at hpow
      have : (3 / 40 : ℝ) * (4 : ℕ) = 3 / 10 := by norm_num
      rw [this] at hpow
      nlinarith [hpow]
    have hlog_le : Real.log T ≤ T ^ (7 / 10 : ℝ) := by
      have h1 : (Real.log T) ^ 3 / 6 ≤ Real.exp (Real.log T) := by
        have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ Real.log T) 4
        have hsingle : (Real.log T) ^ 3 / ((3 : ℕ).factorial : ℝ) ≤
            ∑ i ∈ Finset.range 4, (Real.log T) ^ i / (i.factorial : ℝ) :=
          Finset.single_le_sum (f := fun i : ℕ ↦ (Real.log T) ^ i / (i.factorial : ℝ))
            (fun i _ ↦ by positivity) (Finset.mem_range.mpr (by decide))
        norm_num at hsingle; linarith
      rw [Real.exp_log hT_pos] at h1
      have h2 : Real.log T ≤ T ^ (1 / 2 : ℝ) := by
        have hsq : (Real.log T) ^ 2 ≤ (T ^ (1 / 2 : ℝ)) ^ 2 := by
          rw [← Real.rpow_natCast (T ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hT_pos.le]; norm_num
          nlinarith [h1, hlogT_ge, sq_nonneg (Real.log T)]
        exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsq
      exact h2.trans (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num))
    calc (U : ℝ) ^ 2 * (U : ℝ) ^ 2 * (Real.log T) ^ 2
        = ((U : ℝ) ^ 2 * (U : ℝ) ^ 2) * Real.log T * Real.log T := by ring
      _ ≤ (T ^ (3 / 10 : ℝ) * T ^ (7 / 10 : ℝ)) * Real.log T := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact mul_le_mul hU4 hlog_le (by linarith) (by positivity)
      _ = T * Real.log T := by rw [← Real.rpow_add hT_pos]; norm_num
  have hpref : RiemannZeta.PairCorrelation.zeroCount (2 * T) -
      RiemannZeta.PairCorrelation.zeroCount T +
      C_mv * (T * Real.log ((U : ℝ) * (U : ℝ) + 2) +
        (U : ℝ) ^ 2 * (U : ℝ) ^ 2 * (Real.log T) ^ 2) ≤
      (12 + 2 * C_mv) * T * Real.log T := by
    have h1 : T * Real.log ((U : ℝ) * (U : ℝ) + 2) ≤ T * Real.log T :=
      mul_le_mul_of_nonneg_left hlog_uv hT_pos.le
    nlinarith [hC_mv, hzc_diff, h1, hU4_log2]
  exact hstep.trans (mul_le_mul_of_nonneg_right hpref
    (integral_nonneg fun _ ↦ sq_nonneg _))

end PaperLib.ZetaDerivativeMoments
