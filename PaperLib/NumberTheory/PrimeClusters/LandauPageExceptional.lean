/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Analytic.PolyaVinogradov

import PaperLib.Dynamics.NilfactorGowers.LandauLogDeriv
import PaperLib.Dynamics.NilfactorGowers.PerronContour
import PaperLib.Dynamics.NilfactorGowers.SiegelTheorem
import PaperLib.Dynamics.NilfactorGowers.ZeroFreeRegion
import Mathlib.Data.Nat.MaxPrimeFac
import TauCeti.NumberTheory.DirichletCharacter.Dyadic.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Basic
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Bounds
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Box
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ChangeLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.CoefficientBound
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ExceptionalPole
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Horizontal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.LeftContour
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Local
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PoleRemoved
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.PowerLevel
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Principal
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Repulsion
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ResidueClass
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.SafeHeight
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Taylor
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.Truncation
import TauCeti.NumberTheory.DirichletCharacter.LFunction.LogDeriv.ZeroFreeRegion
import TauCeti.NumberTheory.DirichletCharacter.Quadratic
import TauCeti.NumberTheory.DirichletCharacter.Quadratic.OddPart
import TauCeti.NumberTheory.LSeries.RiemannZeta.LogDeriv.NearOne

/-!
# Landau–Page Exceptional-Modulus Theorem

This module proves the Landau–Page real-zero uniqueness theorem and largest-prime-factor
exceptional modulus avoidance for Dirichlet $L$-functions and twisted Chebyshev sums
`Chebyshev.psiTwist`, under standard Lean axioms.

## Main results

- `PaperLib.DirichletCharacter.exists_landauPage_exceptional_modulus`: for sufficiently large $x$,
  there is an integer $B \in [1, \exp(c_1 \sqrt{\log x})]$ — either $B = 1$ or a prime
  $B > \log\log x$ — such that every primitive Dirichlet character $\chi$ modulo
  $d \in [3, \exp(c_1 \sqrt{\log x})]$ coprime to $B$ satisfies
  $\|\psi(y, \chi)\| \le C_{\mathrm{LP}} y \exp(-c_{\mathrm{LP}} \sqrt{\log y})$ for all
  $y \ge \sqrt{x}$.

## References

- Harold Davenport (1980), *Multiplicative Number Theory*, Springer,
  doi:10.1007/978-1-4757-5927-3.
- John Friedlander and Henryk Iwaniec (2010), *Opera de Cribro*, AMS,
  doi:10.1090/coll/057.
- Hugh L. Montgomery and Robert C. Vaughan (1973), *The large sieve*, Mathematika,
  doi:10.1112/s0025579300004708.
- Hugh L. Montgomery and Robert C. Vaughan (2006), *Multiplicative Number Theory I*,
  Cambridge University Press, doi:10.1017/cbo9780511618314.
- James Maynard (2016), *Dense clusters of primes in subsets*, Compositio Mathematica,
  doi:10.1112/s0010437x16007296.
* Yong-Gao Chen, Yuchen Ding, *Quantitative results of the Romanov type representation
  functions*, arXiv:2204.12287 (2022) (source licensed under CC BY 4.0).

## Tags

Landau–Page theorem, Siegel zero, exceptional modulus, Dirichlet L-function, prime clusters
-/

public section

open ArithmeticFunction Complex Finset Filter MeasureTheory Metric Real Set Topology
open MeasureTheory.PolynomialSiegelWalfisz
open scoped LSeries.notation

namespace PaperLib.DirichletCharacter

open _root_.DirichletCharacter

private lemma three_le_of_isPrimitive_of_ne_one {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) (hχ : χ ≠ 1) : 3 ≤ q := by
  have hq0 : 0 < q := NeZero.pos q
  have hq1 : q ≠ 1 := fun h1 ↦ hχ (χ.level_one' h1)
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hu : ∀ x : (ZMod 2)ˣ, x = 1 := by decide
    exact hχ (MulChar.ext fun x ↦ by
      rw [hu x, Units.val_one, map_one, MulChar.one_apply isUnit_one])
  omega

private lemma ne_one_of_isPrimitive_of_three_le {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    {χ : DirichletCharacter ℂ q} (hprim : χ.IsPrimitive) : χ ≠ 1 := by
  intro h1
  have hc : χ.conductor = q := (isPrimitive_def χ).mp hprim
  rw [h1, conductor_one] at hc
  omega

private lemma mul_ne_one_of_isPrimitive_isQuadratic_ne {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hprim₁ : χ₁.IsPrimitive) (hprim₂ : χ₂.IsPrimitive) (hquad₁ : χ₁.IsQuadratic)
    (hne : (⟨q₁, χ₁⟩ : (q : ℕ) × DirichletCharacter ℂ q) ≠ ⟨q₂, χ₂⟩) :
    χ₁.mul χ₂ ≠ 1 := by
  intro h1
  have hmul : changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ *
      changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂ = 1 := h1
  have hsq : changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ *
      changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ = 1 := by
    rw [← sq]
    exact (hquad₁.changeLevel (Nat.dvd_lcm_left q₁ q₂)).sq_eq_one
  have heq : changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂ =
      changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ := by
    calc
      changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂
        = 1 * changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂ := (one_mul _).symm
      _ = (changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ *
            changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁) *
            changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂ := by rw [hsq]
      _ = changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ * 1 := by rw [mul_assoc, hmul]
      _ = changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ := mul_one _
  let _ : NeZero (q₁.lcm q₂) := ⟨Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have hc := congrArg conductor heq
  rw [conductor_changeLevel, conductor_changeLevel,
    (isPrimitive_def χ₁).mp hprim₁, (isPrimitive_def χ₂).mp hprim₂] at hc
  subst hc
  have hχ_eq : χ₂ = χ₁ := changeLevel_injective (Nat.dvd_lcm_left q₂ q₂) heq
  subst hχ_eq
  exact hne rfl

private lemma one_add_quad_pair_re_nonneg {q₁ q₂ : ℕ}
    {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hquad₁ : χ₁.IsQuadratic) (hquad₂ : χ₂.IsQuadratic) (n : ℕ) :
    0 ≤ 1 + (χ₁ n).re + (χ₂ n).re + ((χ₁.mul χ₂) n).re := by
  by_cases hc₁ : n.Coprime q₁
  · by_cases hc₂ : n.Coprime q₂
    · have hmul_val : (χ₁.mul χ₂) (n : ZMod (q₁.lcm q₂)) =
          χ₁ (n : ZMod q₁) * χ₂ (n : ZMod q₂) := by
        have hcL : n.Coprime (q₁.lcm q₂) :=
          (hc₁.mul_right hc₂).coprime_dvd_right (Nat.lcm_dvd_mul q₁ q₂)
        have h1 : changeLevel (Nat.dvd_lcm_left q₁ q₂) χ₁ (n : ZMod (q₁.lcm q₂)) =
            χ₁ (n : ZMod q₁) := by
          rw [← Int.cast_natCast n,
            changeLevel_eq_cast_of_dvd' χ₁ (Nat.dvd_lcm_left q₁ q₂)
              (Nat.isCoprime_iff_coprime.mpr hcL),
            Int.cast_natCast]
        have h2 : changeLevel (Nat.dvd_lcm_right q₁ q₂) χ₂ (n : ZMod (q₁.lcm q₂)) =
            χ₂ (n : ZMod q₂) := by
          rw [← Int.cast_natCast n,
            changeLevel_eq_cast_of_dvd' χ₂ (Nat.dvd_lcm_right q₁ q₂)
              (Nat.isCoprime_iff_coprime.mpr hcL),
            Int.cast_natCast]
        rw [_root_.DirichletCharacter.mul, MulChar.mul_apply, h1, h2]
      rw [hmul_val]
      rcases hquad₁ n with h1 | h1 | h1 <;> rcases hquad₂ n with h2 | h2 | h2 <;>
        simp only [h1, h2, mul_zero, mul_one, mul_neg, neg_neg, zero_re, one_re, neg_re] <;>
        norm_num
    · have hnu₂ : ¬ IsUnit (n : ZMod q₂) := by rwa [ZMod.isUnit_iff_coprime]
      have hnuL : ¬ IsUnit (n : ZMod (q₁.lcm q₂)) := by
        rw [ZMod.isUnit_iff_coprime]
        exact fun h ↦ hc₂ (h.coprime_dvd_right (Nat.dvd_lcm_right q₁ q₂))
      rw [MulChar.map_nonunit χ₂ hnu₂, MulChar.map_nonunit (χ₁.mul χ₂) hnuL]
      rcases hquad₁ n with h1 | h1 | h1 <;>
        simp only [h1, zero_re, one_re, neg_re] <;> norm_num
  · have hnu₁ : ¬ IsUnit (n : ZMod q₁) := by rwa [ZMod.isUnit_iff_coprime]
    have hnuL : ¬ IsUnit (n : ZMod (q₁.lcm q₂)) := by
      rw [ZMod.isUnit_iff_coprime]
      exact fun h ↦ hc₁ (h.coprime_dvd_right (Nat.dvd_lcm_left q₁ q₂))
    rw [MulChar.map_nonunit χ₁ hnu₁, MulChar.map_nonunit (χ₁.mul χ₂) hnuL]
    rcases hquad₂ n with h2 | h2 | h2 <;>
      simp only [h2, zero_re, one_re, neg_re] <;> norm_num

private lemma quad_pair_neg_re_logDeriv_nonneg {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
    [NeZero (q₁.lcm q₂)] {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂}
    (hquad₁ : χ₁.IsQuadratic) (hquad₂ : χ₂.IsQuadratic) {σ : ℝ} (hσ : 1 < σ) :
    0 ≤ (-logDeriv riemannZeta σ).re + (-logDeriv χ₁.LFunction σ).re +
      (-logDeriv χ₂.LFunction σ).re + (-logDeriv (χ₁.mul χ₂).LFunction σ).re := by
  have h1 : 1 < (σ : ℂ).re := by simpa using hσ
  rw [neg_logDeriv_riemannZeta_eq_LSeries_vonMangoldt h1,
    χ₁.logDeriv_LFunction_eq_neg_LSeries h1, neg_neg,
    χ₂.logDeriv_LFunction_eq_neg_LSeries h1, neg_neg,
    (χ₁.mul χ₂).logDeriv_LFunction_eq_neg_LSeries h1, neg_neg]
  have hs0 := ArithmeticFunction.LSeriesSummable_vonMangoldt h1
  have hs1 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₁ h1
  have hs2 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ₂ h1
  have hs3 := DirichletCharacter.LSeriesSummable_twist_vonMangoldt (χ₁.mul χ₂) h1
  have hr0 := (Complex.hasSum_re hs0.hasSum).summable
  have hr1 := (Complex.hasSum_re hs1.hasSum).summable
  have hr2 := (Complex.hasSum_re hs2.hasSum).summable
  have hr3 := (Complex.hasSum_re hs3.hasSum).summable
  rw [LSeries, LSeries, LSeries, LSeries,
    Complex.re_tsum hs0, Complex.re_tsum hs1, Complex.re_tsum hs2, Complex.re_tsum hs3,
    ← hr0.tsum_add hr1, ← (hr0.add hr1).tsum_add hr2, ← ((hr0.add hr1).add hr2).tsum_add hr3]
  refine tsum_nonneg fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    have hpow : (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow hn_pos.le]
    simp only [LSeries.term_of_ne_zero hn0, Pi.mul_apply, hpow, Complex.div_ofReal_re,
      Complex.ofReal_re, Complex.re_mul_ofReal]
    have hcomb : vonMangoldt n / (n : ℝ) ^ σ + (χ₁ n).re * vonMangoldt n / (n : ℝ) ^ σ +
        (χ₂ n).re * vonMangoldt n / (n : ℝ) ^ σ +
        ((χ₁.mul χ₂) n).re * vonMangoldt n / (n : ℝ) ^ σ =
        (1 + (χ₁ n).re + (χ₂ n).re + ((χ₁.mul χ₂) n).re) * (vonMangoldt n / (n : ℝ) ^ σ) := by
      ring
    rw [hcomb]
    exact mul_nonneg (one_add_quad_pair_re_nonneg hquad₁ hquad₂ n)
      (div_nonneg vonMangoldt_nonneg (by positivity))

private lemma neg_re_logDeriv_LFunction_real_le {q : ℕ} [NeZero q]
    {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1) {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1 / 16)
    (T : Finset ℂ) (hT : ∀ ρ ∈ T, ρ ∈ closedBall ((1 + η : ℝ) : ℂ) (1 / 4) ∧ χ.LFunction ρ = 0) :
    (-logDeriv χ.LFunction ((1 + η : ℝ) : ℂ)).re ≤
      100 * Real.log (12 * (q : ℝ) / η) - ∑ ρ ∈ T, ((((1 + η : ℝ) : ℂ) - ρ)⁻¹).re := by
  let s₀ : ℂ := ((1 + η : ℝ) : ℂ)
  have hs₀_re : s₀.re = 1 + η := by simp [s₀]
  have hs₀_im : s₀.im = 0 := by simp [s₀]
  have hs₀_gt1 : 1 < s₀.re := by linarith
  have hs₀_ne : χ.LFunction s₀ ≠ 0 := χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) hs₀_gt1.le
  have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
  have hq_pos : (0 : ℝ) < q := by positivity
  have hinv_s₀ : ‖(χ.LFunction s₀)⁻¹‖ ≤ 2 / η := by
    have hbd := norm_inv_LFunction_le χ hs₀_gt1
    rw [hs₀_re, add_sub_cancel_left] at hbd
    have h2le : (2 : ℝ) ≤ η⁻¹ := by rw [le_inv_comm₀ zero_lt_two hη0]; linarith
    calc
      ‖(χ.LFunction s₀)⁻¹‖ ≤ η⁻¹ + 2 := hbd
      _ ≤ η⁻¹ + η⁻¹ := by linarith
      _ = 2 / η := by ring
  let M : ℝ := Real.log (12 * (q : ℝ) / η)
  have hM_pos : 0 < M := Real.log_pos (by rw [one_lt_div hη0]; linarith)
  have hbd : ∀ z ∈ closedBall s₀ (1 / 2), ‖χ.LFunction z‖ ≤ Real.exp M * ‖χ.LFunction s₀‖ := by
    intro z hz
    have hdz : ‖z - s₀‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hz
    have hz_re : 1 / 2 ≤ z.re := by
      have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).1]
    have hz_re_hi : z.re ≤ 2 := by
      have := (Complex.abs_re_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_re, hs₀_re] at this; linarith [(abs_le.mp this).2]
    have hz_im : |z.im| ≤ 1 / 2 := by
      have := (Complex.abs_im_le_norm (z - s₀)).trans hdz
      rw [Complex.sub_im, hs₀_im, sub_zero] at this; exact this
    have hzn : ‖z‖ ≤ 3 := by
      calc
        ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ 2 + 1 / 2 := by rw [abs_of_nonneg (by linarith)]; linarith
        _ ≤ 3 := by norm_num
    have hL_le : ‖χ.LFunction z‖ ≤ 6 * (q : ℝ) := by
      refine (χ.norm_LFunction_le_level_mul_norm_div_re hχ (by linarith)).trans ?_
      rw [div_le_iff₀ (by linarith : 0 < z.re)]
      have hqzn : (q : ℝ) * ‖z‖ ≤ 3 * (q : ℝ) := by nlinarith
      nlinarith
    rw [Real.exp_log (by positivity)]
    have hpos_s₀ : 0 < ‖χ.LFunction s₀‖ := norm_pos_iff.mpr hs₀_ne
    rw [← div_le_iff₀ hpos_s₀, div_eq_mul_inv, ← norm_inv]
    calc
      ‖χ.LFunction z‖ * ‖(χ.LFunction s₀)⁻¹‖ ≤ (6 * (q : ℝ)) * (2 / η) :=
        mul_le_mul hL_le hinv_s₀ (norm_nonneg _) (by positivity)
      _ = 12 * (q : ℝ) / η := by ring
  have hre_zeros : ∀ ρ ∈ closedBall s₀ ((1 / 2 : ℝ) / 2), χ.LFunction ρ = 0 → ρ.re ≤ s₀.re := by
    intro ρ _ hρ0
    by_contra hgt; push Not at hgt
    exact χ.LFunction_ne_zero_of_one_le_re (Or.inl hχ) (hs₀_gt1.trans hgt).le hρ0
  have hT' : ∀ ρ ∈ T, ρ ∈ closedBall s₀ ((1 / 2 : ℝ) / 2) ∧ χ.LFunction ρ = 0 := by
    intro ρ hρ; rw [show (1 / 2 : ℝ) / 2 = 1 / 4 by norm_num]; exact hT ρ hρ
  have hlandau := neg_re_logDeriv_le_sub_sum_of_re_le (R := 1 / 2) (by norm_num) hM_pos
    ((differentiable_LFunction hχ).differentiableOn.analyticOnNhd isOpen_univ
      |>.mono (subset_univ _))
    hs₀_ne hbd hre_zeros T hT'
  have h50 : 50 * M / (1 / 2) = 100 * Real.log (12 * (q : ℝ) / η) := by dsimp only [M]; ring
  rw [h50] at hlandau
  simpa [s₀] using hlandau

private lemma log_twelve_le_three_aux : Real.log 12 ≤ 3 := by
  have h3 : (12 : ℝ) ≤ Real.exp 3 := by
    have he := Real.exp_one_gt_d9
    have hpow : (2.718 : ℝ) ^ 3 ≤ Real.exp 3 := by
      rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) 3
    linarith [show (12 : ℝ) ≤ (2.718 : ℝ) ^ 3 by norm_num]
  exact (Real.log_le_iff_le_exp (by norm_num)).mpr h3

private lemma exists_landauPage_unique_real_zero :
    ∃ c_LP0 : ℝ, 0 < c_LP0 ∧ c_LP0 ≤ 1 / 16 ∧
      ∀ {Q : ℝ}, 3 ≤ Q →
        ∀ {q₁ q₂ : ℕ} [NeZero q₁] [NeZero q₂]
          {χ₁ : DirichletCharacter ℂ q₁} {χ₂ : DirichletCharacter ℂ q₂},
          χ₁.IsPrimitive → χ₁ ≠ 1 → χ₁.IsQuadratic → (q₁ : ℝ) ≤ Q →
          χ₂.IsPrimitive → χ₂ ≠ 1 → χ₂.IsQuadratic → (q₂ : ℝ) ≤ Q →
          ∀ {β₁ β₂ : ℝ}, 1 - c_LP0 / Real.log Q ≤ β₁ → χ₁.LFunction (β₁ : ℂ) = 0 →
            1 - c_LP0 / Real.log Q ≤ β₂ → χ₂.LFunction (β₂ : ℂ) = 0 →
            (⟨q₁, χ₁⟩ : (q : ℕ) × DirichletCharacter ℂ q) = ⟨q₂, χ₂⟩ := by
  obtain ⟨Cζ, hCζ⟩ := TauCeti.exists_norm_neg_logDeriv_riemannZeta_one_add_sub_inv_le
  let M₀ : ℝ := max Cζ 0
  have hM0_nn : 0 ≤ M₀ := le_max_right _ _
  let K : ℝ := max (10000 + 20 * M₀) 64
  have hK_ge64 : 64 ≤ K := le_max_right _ _
  have hK_big : 10000 + 20 * M₀ ≤ K := le_max_left _ _
  let c₀ : ℝ := 1 / (8 * K ^ 2)
  refine ⟨c₀, by positivity, ?_,
    fun {Q} hQ {q₁ q₂} _ _ {χ₁ χ₂} hp₁ hne₁ hq₁ hle₁ hp₂ hne₂ hq₂ hle₂ {β₁ β₂}
      hβ₁ hz₁ hβ₂ hz₂ ↦ ?_⟩
  · dsimp only [c₀]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  by_contra hdistinct
  have h12 : χ₁.mul χ₂ ≠ 1 := mul_ne_one_of_isPrimitive_isQuadratic_ne hp₁ hp₂ hq₁ hdistinct
  let _ : NeZero (q₁.lcm q₂) := ⟨Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)⟩
  have hlogQ_gt1 : 1 < Real.log Q := by
    have : Real.exp 1 < Q := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
  let lg : ℝ := Real.log Q
  have hlg1 : 1 ≤ lg := hlogQ_gt1.le
  let η : ℝ := 1 / (K ^ 2 * lg)
  have hη_pos : 0 < η := by positivity
  have hη16 : η ≤ 1 / 16 := by
    dsimp only [η]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hinv_eq : η⁻¹ = K ^ 2 * lg := by dsimp only [η]; field_simp
  have hβ₁_lt1 : β₁ < 1 := by
    by_contra hge; push Not at hge
    exact χ₁.LFunction_ne_zero_of_one_le_re (Or.inl hne₁) (by simpa using hge) hz₁
  have hβ₂_lt1 : β₂ < 1 := by
    by_contra hge; push Not at hge
    exact χ₂.LFunction_ne_zero_of_one_le_re (Or.inl hne₂) (by simpa using hge) hz₂
  have h1sub₁ : 1 - β₁ ≤ η / 8 := by
    have : c₀ / lg = η / 8 := by dsimp only [c₀, η]; field_simp
    linarith
  have h1sub₂ : 1 - β₂ ≤ η / 8 := by
    have : c₀ / lg = η / 8 := by dsimp only [c₀, η]; field_simp
    linarith
  have h4pos := quad_pair_neg_re_logDeriv_nonneg hq₁ hq₂ (by linarith : 1 < 1 + η)
  have hζ_le : (-logDeriv riemannZeta ((1 + η : ℝ) : ℂ)).re ≤ η⁻¹ + M₀ := by
    have hbd := hCζ η hη_pos (by linarith)
    have hre := (Complex.abs_re_le_norm _).trans hbd
    rw [Complex.sub_re, ← Complex.ofReal_inv, Complex.ofReal_re] at hre
    have hcast : ((1 + η : ℝ) : ℂ) = 1 + (η : ℂ) := by push_cast; ring
    rw [hcast]
    linarith [le_abs_self ((-logDeriv riemannZeta (1 + (η : ℂ))).re - η⁻¹), le_max_left Cζ 0]
  have hball_pole : ∀ {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q} (hχ : χ ≠ 1)
      {β : ℝ} (hβ_lt : β < 1) (h1s : 1 - β ≤ η / 8) (hz : χ.LFunction (β : ℂ) = 0)
      (hqQ : (q : ℝ) ≤ Q),
      (-logDeriv χ.LFunction ((1 + η : ℝ) : ℂ)).re ≤
        100 * (6 * lg + 2 * K) - 8 / (9 * η) := by
    intro q _ χ hχ β hβ_lt h1s hz hqQ
    have hb_in : (β : ℂ) ∈ closedBall ((1 + η : ℝ) : ℂ) (1 / 4) := by
      rw [mem_closedBall, dist_eq_norm, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs, abs_of_neg (by linarith)]
      linarith
    have hld := neg_re_logDeriv_LFunction_real_le hχ hη_pos hη16 {(β : ℂ)}
      (fun ρ hρ ↦ by rw [mem_singleton.mp hρ]; exact ⟨hb_in, hz⟩)
    simp only [sum_singleton] at hld
    have hpole : 8 / (9 * η) ≤ ((((1 + η : ℝ) : ℂ) - (β : ℂ))⁻¹).re := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re,
        show 1 + η - β = η + (1 - β) by ring, ← one_div]
      have hpos : 0 < η + (1 - β) := by linarith
      calc 8 / (9 * η) = 1 / (9 / 8 * η) := by field_simp
        _ ≤ 1 / (η + (1 - β)) := one_div_le_one_div_of_le hpos (by linarith)
    have hlog_le : Real.log (12 * (q : ℝ) / η) ≤ 6 * lg + 2 * K := by
      have hle : 12 * (q : ℝ) / η ≤ (12 * Q) * K ^ 2 * lg := by
        rw [div_eq_mul_inv, hinv_eq]
        calc 12 * (q : ℝ) * (K ^ 2 * lg) ≤ 12 * Q * (K ^ 2 * lg) := by gcongr
          _ = (12 * Q) * K ^ 2 * lg := by ring
      have h1q : (1 : ℝ) ≤ q := by exact_mod_cast NeZero.pos q
      have hlog_lg : Real.log lg ≤ lg :=
        (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have hlog_K : Real.log (K ^ 2) ≤ 2 * K := by
        rw [Real.log_pow]; push_cast
        linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < K)]
      calc Real.log (12 * (q : ℝ) / η)
          ≤ Real.log ((12 * Q) * K ^ 2 * lg) := Real.log_le_log (by positivity) hle
        _ = Real.log 12 + lg + Real.log (K ^ 2) + Real.log lg := by
            dsimp only [lg]
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity)]
        _ ≤ 3 + lg + 2 * K + lg := by linarith [log_twelve_le_three_aux]
        _ ≤ 6 * lg + 2 * K := by linarith
    linarith
  have hχ₁_le := hball_pole hne₁ hβ₁_lt1 h1sub₁ hz₁ hle₁
  have hχ₂_le := hball_pole hne₂ hβ₂_lt1 h1sub₂ hz₂ hle₂
  have hχ₁₂_le : (-logDeriv (χ₁.mul χ₂).LFunction ((1 + η : ℝ) : ℂ)).re ≤
      100 * (7 * lg + 2 * K) := by
    have hld := neg_re_logDeriv_LFunction_real_le h12 hη_pos hη16 ∅ (by simp)
    simp only [sum_empty, sub_zero] at hld
    have hlcm_le : (q₁.lcm q₂ : ℝ) ≤ Q ^ 2 := by
      have hdvd : (q₁.lcm q₂ : ℝ) ≤ (q₁ : ℝ) * q₂ := by
        exact_mod_cast Nat.le_of_dvd (Nat.mul_pos (NeZero.pos q₁) (NeZero.pos q₂))
          (Nat.lcm_dvd_mul q₁ q₂)
      exact hdvd.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) q₁, Nat.cast_nonneg (α := ℝ) q₂])
    have hlcm_pos : (0 : ℝ) < q₁.lcm q₂ :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (NeZero.ne q₁) (NeZero.ne q₂)))
    have hle : 12 * (q₁.lcm q₂ : ℝ) / η ≤ (12 * Q ^ 2) * K ^ 2 * lg := by
      rw [div_eq_mul_inv, hinv_eq]
      calc 12 * (q₁.lcm q₂ : ℝ) * (K ^ 2 * lg) ≤ 12 * Q ^ 2 * (K ^ 2 * lg) := by gcongr
        _ = (12 * Q ^ 2) * K ^ 2 * lg := by ring
    have hlog_lg : Real.log lg ≤ lg :=
      (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
    have hlog_K : Real.log (K ^ 2) ≤ 2 * K := by
      rw [Real.log_pow]; push_cast
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < K)]
    have hlog_le : Real.log (12 * (q₁.lcm q₂ : ℝ) / η) ≤ 7 * lg + 2 * K := by
      calc Real.log (12 * (q₁.lcm q₂ : ℝ) / η)
          ≤ Real.log ((12 * Q ^ 2) * K ^ 2 * lg) := Real.log_le_log (by positivity) hle
        _ = Real.log 12 + 2 * lg + Real.log (K ^ 2) + Real.log lg := by
            dsimp only [lg]
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity),
              Real.log_mul (by positivity) (by positivity), Real.log_pow]
            push_cast; ring
        _ ≤ 3 + 2 * lg + 2 * K + lg := by linarith [log_twelve_le_three_aux]
        _ ≤ 7 * lg + 2 * K := by linarith
    linarith
  have hsum_le : 0 ≤ -(1 / 2 : ℝ) * (K ^ 2 * lg) + (1900 + M₀) * lg + 600 * K := by
    have hpole_sum : η⁻¹ - 8 / (9 * η) - 8 / (9 * η) ≤ -(1 / 2 : ℝ) * (K ^ 2 * lg) := by
      have h1 : η⁻¹ - 8 / (9 * η) - 8 / (9 * η) = -(7 / 9 : ℝ) * η⁻¹ := by field_simp; ring
      rw [h1, hinv_eq]
      nlinarith [show 0 ≤ K ^ 2 * lg by positivity]
    have hM0_lg : M₀ ≤ M₀ * lg := le_mul_of_one_le_right hM0_nn hlg1
    linarith
  have h1 : (1 / 2 : ℝ) * K ^ 2 * lg ≤ (1900 + M₀) * lg + 600 * K := by linarith
  have h2 : (1900 + M₀) * lg + 600 * K ≤ (2500 + M₀) * (K * lg) := by
    have : (2500 + M₀) * (K * lg) - ((1900 + M₀) * lg + 600 * K) =
        (1900 + M₀) * lg * (K - 1) + 600 * K * (lg - 1) := by ring
    have hnn : 0 ≤ (1900 + M₀) * lg * (K - 1) + 600 * K * (lg - 1) := by
      have : 0 ≤ K - 1 := by linarith
      have : 0 ≤ lg - 1 := by linarith
      positivity
    linarith
  have h3 : (2500 + M₀) * (K * lg) < (1 / 2 : ℝ) * K ^ 2 * lg := by
    have hlt : 2500 + M₀ < (1 / 2 : ℝ) * K := by linarith
    have hpos : 0 < K * lg := by positivity
    nlinarith [mul_lt_mul_of_pos_right hlt hpos]
  linarith

private lemma maxPrimeFac_gt_of_isPrimitive_isQuadratic_zero
    {C_sieg c_LP0 c₁ x : ℝ} (hCs : 0 < C_sieg) (hc0 : 0 < c_LP0) (hc1 : 0 < c₁)
    (hsieg : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q),
      χ ≠ 1 → χ.IsQuadratic → ∀ σ : ℝ, 1 - C_sieg * (q : ℝ) ^ (-(1 / 8 : ℝ)) ≤ σ →
        χ.LFunction (σ : ℂ) ≠ 0)
    (hx_gt1 : 1 < Real.log x)
    (hllx_big : max 4 (|Real.log ((C_sieg * c₁ / c_LP0) ^ 8 / 8)| + 2) ≤
      Real.log (Real.log x))
    {q₀ : ℕ} [NeZero q₀] {χ₀ : DirichletCharacter ℂ q₀}
    (hprim : χ₀.IsPrimitive) (hne : χ₀ ≠ 1) (hquad : χ₀.IsQuadratic)
    {β₀ : ℝ} (hβ₀ : 1 - c_LP0 / (c₁ * Real.sqrt (Real.log x)) ≤ β₀)
    (hz₀ : χ₀.LFunction (β₀ : ℂ) = 0) :
    q₀.maxPrimeFac.Prime ∧ Real.log (Real.log x) < (q₀.maxPrimeFac : ℝ) := by
  have hq3 : 3 ≤ q₀ := three_le_of_isPrimitive_of_ne_one hprim hne
  have hB_pr : q₀.maxPrimeFac.Prime := Nat.prime_maxPrimeFac_of_one_lt (by omega)
  refine ⟨hB_pr, ?_⟩
  have hq0_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr (by omega)
  have hsqrt_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr (zero_lt_one.trans hx_gt1)
  have hgap_lt : β₀ < 1 - C_sieg * (q₀ : ℝ) ^ (-(1 / 8 : ℝ)) := by
    by_contra hge; push Not at hge
    exact hsieg q₀ χ₀ hne hquad β₀ hge hz₀
  have hpow_gt : (C_sieg * c₁ / c_LP0) * Real.sqrt (Real.log x) < (q₀ : ℝ) ^ (1 / 8 : ℝ) := by
    have h1 : C_sieg * (q₀ : ℝ) ^ (-(1 / 8 : ℝ)) < c_LP0 / (c₁ * Real.sqrt (Real.log x)) := by
      linarith
    rw [Real.rpow_neg hq0_pos.le, ← div_eq_mul_inv,
      div_lt_div_iff₀ (Real.rpow_pos_of_pos hq0_pos _) (by positivity)] at h1
    rw [div_mul_eq_mul_div, div_lt_iff₀ hc0]
    linarith
  have hq0_gt : (C_sieg * c₁ / c_LP0) ^ 8 * (Real.log x) ^ 4 < (q₀ : ℝ) := by
    have hp8 := pow_lt_pow_left₀ hpow_gt (by positivity) (by decide : 8 ≠ 0)
    have hsq8 : (Real.sqrt (Real.log x)) ^ 8 = (Real.log x) ^ 4 := by
      rw [show (8 : ℕ) = 2 * 4 by decide, pow_mul, Real.sq_sqrt (by linarith)]
    have hq8 : ((q₀ : ℝ) ^ (1 / 8 : ℝ)) ^ 8 = (q₀ : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq0_pos.le]; norm_num
    rw [mul_pow, hsq8, hq8] at hp8
    exact hp8
  set m : ℕ := ordCompl[2] q₀
  have hm_pos : 0 < m := Nat.ordCompl_pos 2 (NeZero.ne q₀)
  have hord : 2 ^ (q₀.factorization 2) * m = q₀ := Nat.ordProj_mul_ordCompl_eq_self q₀ 2
  have hv3 : q₀.factorization 2 ≤ 3 := hprim.factorization_two_le_three hquad
  have h2v : 2 ^ (q₀.factorization 2) ≤ 8 :=
    (Nat.pow_le_pow_right (by decide) hv3).trans_eq (by decide)
  have hq0_le_8m : (q₀ : ℝ) ≤ 8 * (m : ℝ) := by
    have : q₀ ≤ 8 * m := hord ▸ Nat.mul_le_mul_right m h2v
    exact_mod_cast this
  have hm_gt : ((C_sieg * c₁ / c_LP0) ^ 8 / 8) * (Real.log x) ^ 4 < (m : ℝ) := by linarith
  have hm_sf : Squarefree m := hprim.squarefree_ordCompl_two hquad
  have hsub : m.primeFactors ⊆ Nat.primesLE q₀.maxPrimeFac := fun p hp ↦ by
    have hp_pr := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_q₀ : p ∣ q₀ := (Nat.dvd_of_mem_primeFactors hp).trans ⟨2 ^ (q₀.factorization 2), by
      rw [mul_comm]; exact hord.symm⟩
    exact Nat.mem_primesLE.mpr ⟨Nat.le_maxPrimeFac (NeZero.ne q₀) hp_pr hp_dvd_q₀, hp_pr⟩
  have hlogm_le : Real.log (m : ℝ) ≤ 2 * (q₀.maxPrimeFac : ℝ) := by
    have hprod : (∏ p ∈ m.primeFactors, (p : ℝ)) = (m : ℝ) := by
      rw [← Nat.cast_prod]; exact_mod_cast Nat.prod_primeFactors_of_squarefree hm_sf
    rw [← hprod, Real.log_prod fun p hp ↦
      Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero]
    have hlog4 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]
      push_cast; linarith [Real.log_two_lt_d9]
    calc ∑ p ∈ m.primeFactors, Real.log (p : ℝ)
        ≤ ∑ p ∈ Nat.primesLE q₀.maxPrimeFac, Real.log (p : ℝ) :=
          sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦ Real.log_natCast_nonneg p
      _ = Chebyshev.theta (q₀.maxPrimeFac : ℝ) :=
          (Chebyshev.theta_eq_sum_primesLE_log q₀.maxPrimeFac).symm
      _ ≤ Real.log 4 * (q₀.maxPrimeFac : ℝ) :=
          Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)
      _ ≤ 2 * (q₀.maxPrimeFac : ℝ) :=
          mul_le_mul_of_nonneg_right hlog4 (Nat.cast_nonneg _)
  have hlogm_gt : Real.log ((C_sieg * c₁ / c_LP0) ^ 8 / 8) +
      4 * Real.log (Real.log x) < Real.log (m : ℝ) := by
    have hlog := Real.log_lt_log (by positivity) hm_gt
    rwa [Real.log_mul (by positivity) (by positivity), Real.log_pow, Nat.cast_ofNat] at hlog
  have hllx4 : 4 ≤ Real.log (Real.log x) := (le_max_left _ _).trans hllx_big
  have hllx_abs : |Real.log ((C_sieg * c₁ / c_LP0) ^ 8 / 8)| + 2 ≤ Real.log (Real.log x) :=
    (le_max_right _ _).trans hllx_big
  have hneg_abs := neg_abs_le (Real.log ((C_sieg * c₁ / c_LP0) ^ 8 / 8))
  linarith

private lemma log_div_r_mul_inv_r_le_lp {C_r M c₀ u : ℝ}
    (hC_r : 0 < C_r) (hM : 0 < M) (hc₀ : 0 < c₀) (hc₀_le : c₀ ≤ 1) (hu4 : 4 ≤ u)
    (hlogM : Real.log M + 2 ≤ 2 * c₀ * Real.sqrt u) :
    C_r * (Real.log (M / (c₀ / Real.sqrt u)) + 1) / (c₀ / Real.sqrt u) ≤
      (4 * C_r / c₀ ^ 2) * u ^ 2 := by
  have hsqrt_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  have hr_pos : 0 < c₀ / Real.sqrt u := div_pos hc₀ hsqrt_pos
  have hsq_le : Real.sqrt u ≤ u := by
    have : Real.sqrt u ≤ Real.sqrt (u ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
    rwa [Real.sqrt_sq (by linarith)] at this
  have hlog_bd : Real.log (M / (c₀ / Real.sqrt u)) + 1 ≤ 4 * u / c₀ := by
    rw [Real.log_div hM.ne' hr_pos.ne']
    have hlogr := neg_log_div_sqrt_le hc₀ hc₀_le hu4
    have hM_le : Real.log M + 2 ≤ 2 * u :=
      hlogM.trans (mul_le_mul (by linarith : 2 * c₀ ≤ 2) hsq_le hsqrt_pos.le zero_le_two)
    have h2u_le : 2 * u ≤ 2 * u / c₀ := le_div_self (by linarith) hc₀ hc₀_le
    have hadd : 2 * u / c₀ + 2 * u / c₀ = 4 * u / c₀ := by ring
    linarith
  have hsq_mul : u * Real.sqrt u ≤ u ^ 2 := by
    rw [sq]; exact mul_le_mul_of_nonneg_left hsq_le (by linarith)
  calc
    C_r * (Real.log (M / (c₀ / Real.sqrt u)) + 1) / (c₀ / Real.sqrt u)
      ≤ C_r * (4 * u / c₀) / (c₀ / Real.sqrt u) := by gcongr
    _ = (4 * C_r / c₀ ^ 2) * (u * Real.sqrt u) := by field_simp
    _ ≤ (4 * C_r / c₀ ^ 2) * u ^ 2 := mul_le_mul_of_nonneg_left hsq_mul (by positivity)

private lemma differentiableOn_neg_logDeriv_mul_cpow_div {d : ℕ} [NeZero d]
    {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1) {r c T y₁ : ℝ}
    (hr0 : 0 < r) (hr20 : r ≤ 1 / 20) (hc1 : 1 < c) (hT : 0 < T) (hy₁ : 0 < y₁)
    (hzf : ∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → χ.LFunction w ≠ 0) :
    DifferentiableOn ℂ (fun s ↦ (-logDeriv χ.LFunction s) * ((y₁ : ℂ) ^ s / s))
      (Set.uIcc (1 - r) c ×ℂ Set.uIcc (-T) T) := by
  intro z hz
  have hre : 1 - r ≤ z.re ∧ z.re ≤ c := by
    simpa [Set.uIcc_of_le (by linarith : 1 - r ≤ c)] using hz.1
  have him : -T ≤ z.im ∧ z.im ≤ T := by
    simpa [Set.uIcc_of_le (by linarith : -T ≤ T)] using hz.2
  have hne0 : χ.LFunction z ≠ 0 := hzf z (by linarith) ((abs_le.mpr him).trans (by linarith))
  have hz0 : z ≠ 0 := Complex.ne_zero_of_re_pos (by linarith)
  have hd_ld : DifferentiableAt ℂ (fun w ↦ -logDeriv χ.LFunction w) z := by
    change DifferentiableAt ℂ (fun w ↦ -(deriv χ.LFunction w / χ.LFunction w)) z
    have hd_deriv := ((differentiable_LFunction hχ).analyticAt z).deriv
    exact (hd_deriv.differentiableAt.div (differentiable_LFunction hχ z) hne0).neg
  have hd_pow : DifferentiableAt ℂ (fun w ↦ (y₁ : ℂ) ^ w / w) z :=
    (differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hy₁.ne'))).div
      differentiableAt_id hz0
  exact (hd_ld.mul hd_pow).differentiableWithinAt

private lemma psiTwist_exp_bound_step {C_p C_r c₀ K_abs : ℝ}
    (hC_p : 0 < C_p) (hC_r : 0 < C_r) (hc₀ : 0 < c₀) (hc₀_20 : c₀ ≤ 1 / 20)
    (hK_abs_pos : 0 < K_abs)
    (hperron : ∀ (N : ℕ) (T : ℝ) (f : ℕ → ℂ),
      3 ≤ N → 2 ≤ T → (∀ n : ℕ, ‖f n‖ ≤ vonMangoldt n) →
      let y : ℝ := (N : ℝ) + 1 / 2
      let c : ℝ := 1 + 1 / Real.log y
      ‖((2 * π : ℝ) : ℂ)⁻¹ *
          (∫ t in (-T)..T, LSeries f ((c : ℂ) + t * I) * TauCeti.perronIntegrand y c t) -
          ∑ n ∈ Icc 1 N, f n‖ ≤ C_p * y * (Real.log y) ^ 2 / T)
    (hrect : ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ ≠ 1 →
      ∀ (r T : ℝ), 0 < r → r ≤ 1 / 20 → 1 ≤ T →
        (∀ w : ℂ, 1 - 3 * r ≤ w.re → |w.im| ≤ T + 1 → χ.LFunction w ≠ 0) →
        ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ 2 → |z.im| ≤ T →
          ‖logDeriv χ.LFunction z‖ ≤ C_r * (Real.log ((q : ℝ) * (T + 4) / r) + 1) / r)
    (hK_abs : ∀ y : ℝ, 3 ≤ y → (Real.log y) ^ (3 : ℝ) *
      Real.exp (-(c₀ / 2) * Real.sqrt (Real.log y)) ≤ K_abs)
    {d : ℕ} [NeZero d] {χ : DirichletCharacter ℂ d} (hχ : χ ≠ 1)
    {y : ℝ} (hy4 : 4 < y) (hlogy_big : max 8 (2 * ((8 / c₀) ^ 2 + 1)) ≤ Real.log y)
    (hd_log : Real.log (d : ℝ) ≤ (c₀ / 2) * Real.sqrt (Real.log ((⌊y⌋₊ : ℝ) + 1 / 2)))
    (hzf_rect : ∀ w : ℂ,
      1 - 3 * (c₀ / Real.sqrt (Real.log ((⌊y⌋₊ : ℝ) + 1 / 2))) ≤ w.re →
        |w.im| ≤ Real.exp (c₀ * Real.sqrt (Real.log ((⌊y⌋₊ : ℝ) + 1 / 2))) + 1 →
        χ.LFunction w ≠ 0) :
    ‖Chebyshev.psiTwist χ y‖ ≤
      (2 * (C_p + 20 * (4 * C_r / c₀ ^ 2)) * K_abs) * y *
        Real.exp (-(c₀ / 4) * Real.sqrt (Real.log y)) := by
  let N : ℕ := ⌊y⌋₊
  have hN3 : 3 ≤ N := Nat.le_floor (by norm_num; linarith)
  let y₁ : ℝ := (N : ℝ) + 1 / 2
  have hy₁_3 : (3 : ℝ) ≤ y₁ := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    dsimp only [y₁]; linarith
  have hy₁_pos : 0 < y₁ := by linarith
  have hy₁_le_2y : y₁ ≤ 2 * y := by
    have : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
    dsimp only [y₁]; linarith
  let u : ℝ := Real.log y₁
  have hu_ge_logy : Real.log y / 2 ≤ u := by
    have hy_div2 : y / 2 ≤ y₁ := by
      have : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
      dsimp only [y₁]; linarith
    have h1 := Real.log_le_log (by linarith) hy_div2
    rw [Real.log_div (by linarith) two_ne_zero] at h1
    have hlogy_ge2 : 8 ≤ Real.log y := (le_max_left _ _).trans hlogy_big
    linarith [Real.log_two_lt_d9]
  have hu4 : 4 ≤ u := by linarith [(le_max_left _ _).trans hlogy_big]
  have hsqrt_u_ge8c₀ : 8 / c₀ ≤ Real.sqrt u := by
    have hu_c₀ : (8 / c₀) ^ 2 ≤ u := by
      have := (le_max_right _ _).trans hlogy_big; linarith
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 / c₀)]
    exact Real.sqrt_le_sqrt hu_c₀
  have hsqrt_y : Real.sqrt (Real.log y) / 2 ≤ Real.sqrt u := by
    have hlogy_nn : 0 ≤ Real.log y := by linarith [(le_max_left _ _).trans hlogy_big]
    have h2 : Real.sqrt (Real.log y / 4) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_div hlogy_nn, show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h2
  let r : ℝ := c₀ / Real.sqrt u
  let T : ℝ := Real.exp (c₀ * Real.sqrt u)
  let c : ℝ := 1 + 1 / u
  have hr_pos : 0 < r := by positivity
  have hr20 : r ≤ 1 / 20 := by
    have : (2 : ℝ) ≤ 8 / c₀ := by rw [le_div_iff₀ hc₀]; linarith
    exact (div_le_self hc₀.le (by linarith)).trans hc₀_20
  have h8_cu : 8 ≤ c₀ * Real.sqrt u := by
    have := (div_le_iff₀ hc₀).mp hsqrt_u_ge8c₀; linarith
  have hT2 : 2 ≤ T := by
    calc (2 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
      _ ≤ Real.exp (c₀ * Real.sqrt u) := Real.exp_le_exp.mpr h8_cu
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlog_dT : Real.log ((d : ℝ) * (T + 4)) + 2 ≤ 2 * c₀ * Real.sqrt u := by
    have hlogT4 : Real.log (T + 4) ≤ c₀ * Real.sqrt u + 2 := by
      have h1 : Real.log (T + 4) ≤ Real.log (3 * T) :=
        Real.log_le_log (by positivity) (by linarith)
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp] at h1
      have hlog3 : Real.log 3 ≤ 2 :=
        (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (2 : ℝ)])
      linarith
    rw [Real.log_mul hd_pos.ne' (by positivity)]
    linarith
  let M_coef : ℝ := 4 * C_r / c₀ ^ 2
  have hF_bd : ∀ z : ℂ, 1 - r ≤ z.re → z.re ≤ c → |z.im| ≤ T → r ≤ ‖z - 1‖ →
      ‖-logDeriv χ.LFunction z‖ ≤ M_coef * u ^ 2 := by
    intro z hz_lo hz_hi hz_im _
    have hc2 : c ≤ 2 := by
      have : 1 / u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
      dsimp only [c]; linarith
    rw [norm_neg]
    refine (hrect d χ hχ r T hr_pos hr20 (by linarith) hzf_rect z hz_lo (hz_hi.trans hc2)
      hz_im).trans ?_
    exact log_div_r_mul_inv_r_le_lp hC_r (by positivity) hc₀ (by linarith) hu4 hlog_dT
  have hc_gt1 : 1 < c := by dsimp only [c]; linarith [div_pos zero_lt_one (by linarith : 0 < u)]
  have hH_diff := differentiableOn_neg_logDeriv_mul_cpow_div hχ hr_pos hr20 hc_gt1
    (by linarith) hy₁_pos hzf_rect
  have hf_bd : ∀ n : ℕ, ‖(↗χ * ↗Λ) n‖ ≤ vonMangoldt n := fun n ↦ by
    simp only [Pi.mul_apply, norm_mul]
    rw [show ‖(↗Λ : ℕ → ℂ) n‖ = vonMangoldt n by
      simp [Complex.norm_real, Real.norm_of_nonneg vonMangoldt_nonneg]]
    exact mul_le_of_le_one_left vonMangoldt_nonneg (χ.norm_le_one n)
  have hmain := perron_rect_shift_error hC_p hperron hN3 (rfl : y₁ = _) (rfl : u = _)
    (rfl : r = _) (rfl : T = _) (rfl : c = _) hc₀ hc₀_20 (by positivity) hu4 hT2 hf_bd
    (F := fun s ↦ -logDeriv χ.LFunction s) (R := 0)
    (fun t ↦ by
      have hre : 1 < ((c : ℂ) + t * I).re := by
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
          Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
        exact hc_gt1
      rw [χ.logDeriv_LFunction_eq_neg_LSeries hre, neg_neg])
    hH_diff (fun _ _ _ ↦ by simp only [zero_mul, sub_zero]) hF_bd
  have hsum_eq : ∑ n ∈ Finset.Icc 1 N, (↗χ * ↗Λ) n = Chebyshev.psiTwist χ y := by
    rw [Chebyshev.psiTwist_def,
      show Finset.Ioc 0 N = Finset.Icc 1 N by ext n; simp [Finset.mem_Ioc, Finset.mem_Icc]; omega]
    exact sum_congr rfl fun n _ ↦ by simp [Pi.mul_apply, mul_comm]
  rw [hsum_eq, sub_zero] at hmain
  have habs : u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u) ≤ K_abs := by
    simpa [u, Real.rpow_natCast] using hK_abs y₁ hy₁_3
  have hexp_split : Real.exp (-c₀ * Real.sqrt u) =
      Real.exp (-(c₀ / 2) * Real.sqrt u) * Real.exp (-(c₀ / 2) * Real.sqrt u) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp_y : Real.exp (-(c₀ / 2) * Real.sqrt u) ≤
      Real.exp (-(c₀ / 4) * Real.sqrt (Real.log y)) :=
    Real.exp_le_exp.mpr (by nlinarith [hsqrt_y])
  calc
    ‖Chebyshev.psiTwist χ y‖
      ≤ (C_p + 20 * M_coef) * y₁ * (u ^ 3 * Real.exp (-(c₀ / 2) * Real.sqrt u)) *
          Real.exp (-(c₀ / 2) * Real.sqrt u) := by
        rw [hexp_split] at hmain; exact hmain.trans_eq (by ring)
    _ ≤ (C_p + 20 * M_coef) * (2 * y) * K_abs *
          Real.exp (-(c₀ / 4) * Real.sqrt (Real.log y)) := by gcongr
    _ = (2 * (C_p + 20 * M_coef) * K_abs) * y *
          Real.exp (-(c₀ / 4) * Real.sqrt (Real.log y)) := by ring

private lemma exists_psiTwist_exp_bound_of_no_real_zero {c_LP0 : ℝ} (hc_LP0 : 0 < c_LP0) :
    ∃ (c₁ c_LP C_LP U₀ : ℝ), 0 < c₁ ∧ 0 < c_LP ∧ 4 * c₁ ≤ c_LP ∧ 0 < C_LP ∧ 16 ≤ U₀ ∧
      ∀ {x : ℝ}, 0 < x → U₀ ≤ Real.log x →
        ∀ {d : ℕ} [NeZero d], 3 ≤ d →
          (d : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) →
          ∀ {χ : DirichletCharacter ℂ d}, χ.IsPrimitive →
            (χ.IsQuadratic → ∀ σ : ℝ,
              1 - c_LP0 / (c₁ * Real.sqrt (Real.log x)) ≤ σ → χ.LFunction (σ : ℂ) ≠ 0) →
            ∀ {y : ℝ}, Real.sqrt x ≤ y →
              ‖Chebyshev.psiTwist χ y‖ ≤
                C_LP * y * Real.exp (-c_LP * Real.sqrt (Real.log y)) := by
  obtain ⟨c_zf, hc_zf, hzf⟩ := exists_LFunction_zeroFree_region
  obtain ⟨C_p, hC_p, hperron⟩ := exists_perron_vonMangoldt_error
  obtain ⟨C_r, hC_r, hrect⟩ := exists_logDeriv_LFunction_bound_of_zeroFree
  let c₀ : ℝ := min (c_zf / 12) (1 / 20)
  have hc₀ : 0 < c₀ := lt_min (by positivity) (by norm_num)
  have hc₀_20 : c₀ ≤ 1 / 20 := min_le_right _ _
  have hc₀_zf : 12 * c₀ ≤ c_zf := by have : c₀ ≤ c_zf / 12 := min_le_left _ _; linarith
  let c₁ : ℝ := min (c₀ / 16) (min (c_LP0 / (6 * c₀)) (1 / 16))
  have hc₁ : 0 < c₁ := lt_min (by positivity) (lt_min (by positivity) (by norm_num))
  have hc₁_c₀ : 16 * c₁ ≤ c₀ := by have : c₁ ≤ c₀ / 16 := min_le_left _ _; linarith
  have hc₁_lp : 6 * c₀ * c₁ ≤ c_LP0 := by
    have : c₁ ≤ c_LP0 / (6 * c₀) := (min_le_right _ _).trans (min_le_left _ _)
    linarith [(le_div_iff₀ (by positivity : 0 < 6 * c₀)).mp this]
  obtain ⟨K_abs, hK_abs_pos, hK_abs⟩ := rpow_log_mul_exp_neg_sqrt_le (c₀ / 2) 3 (by positivity)
  let M_coef : ℝ := 4 * C_r / c₀ ^ 2
  let C_LP : ℝ := 2 * (C_p + 20 * M_coef) * K_abs
  let U₀ : ℝ := max 16 (4 * ((8 / c₀) ^ 2 + 1))
  refine ⟨c₁, c₀ / 4, C_LP, U₀, hc₁, by positivity, by linarith, by positivity,
    le_max_left _ _, fun {x} hx_pos hx_big {d} _ hd3 hd_le {χ} hprim hno_real {y} hy_ge ↦ ?_⟩
  have hχ : χ ≠ 1 := ne_one_of_isPrimitive_of_three_le hd3 hprim
  have hlogx_16 : 16 ≤ Real.log x := (le_max_left _ _).trans hx_big
  have hy_gt4 : 4 < y := by
    have h4 : (4 : ℝ) < Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
    have hexp8 : Real.exp 8 ≤ Real.sqrt x := by
      rw [Real.le_sqrt (by positivity) hx_pos.le, ← Real.exp_natCast_mul]
      exact (Real.exp_le_exp.mpr (by norm_num; linarith)).trans_eq (Real.exp_log hx_pos)
    linarith
  have hlogy_ge : Real.log x / 2 ≤ Real.log y := by
    have h := Real.log_le_log (Real.sqrt_pos.mpr hx_pos) hy_ge
    rwa [Real.log_sqrt hx_pos.le] at h
  have hlogy_big : max 8 (2 * ((8 / c₀) ^ 2 + 1)) ≤ Real.log y := by
    rw [max_le_iff]
    exact ⟨by linarith, by linarith [(le_max_right _ _).trans hx_big]⟩
  let u : ℝ := Real.log ((⌊y⌋₊ : ℝ) + 1 / 2)
  have hu_ge_logy : Real.log y / 2 ≤ u := by
    have hy_div2 : y / 2 ≤ (⌊y⌋₊ : ℝ) + 1 / 2 := by linarith [Nat.lt_floor_add_one y]
    have h1 := Real.log_le_log (by linarith) hy_div2
    rw [Real.log_div (by linarith) two_ne_zero] at h1
    linarith [Real.log_two_lt_d9]
  have hu4 : 4 ≤ u := by linarith [(le_max_left _ _).trans hlogy_big]
  have hsqrt_u_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr (by linarith)
  have hsqrt_x : Real.sqrt (Real.log x) / 2 ≤ Real.sqrt u := by
    have h2 : Real.sqrt (Real.log x / 4) ≤ Real.sqrt u := Real.sqrt_le_sqrt (by linarith)
    rwa [Real.sqrt_div (by linarith), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]] at h2
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd_log : Real.log (d : ℝ) ≤ (c₀ / 2) * Real.sqrt u := by
    have h1 := (Real.log_le_iff_le_exp hd_pos).mpr hd_le
    nlinarith
  have hzf_rect : ∀ w : ℂ, 1 - 3 * (c₀ / Real.sqrt u) ≤ w.re →
      |w.im| ≤ Real.exp (c₀ * Real.sqrt u) + 1 → χ.LFunction w ≠ 0 := by
    intro w hw_re hw_im
    by_cases hcond : ¬ χ.IsQuadratic ∨ w.im ≠ 0
    · refine hzf d χ hχ w ?_ hcond
      have h8_cu : 8 ≤ c₀ * Real.sqrt u := by
        have : (8 / c₀) ^ 2 ≤ u := by
          have := (le_max_right _ _).trans hlogy_big; linarith
        have hsq : 8 / c₀ ≤ Real.sqrt u := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ 8 / c₀)]
          exact Real.sqrt_le_sqrt this
        linarith [(div_le_iff₀ hc₀).mp hsq]
      have h2exp : 2 ≤ Real.exp (c₀ * Real.sqrt u) := by
        calc (2 : ℝ) ≤ Real.exp 8 := by linarith [Real.add_one_le_exp (8 : ℝ)]
          _ ≤ Real.exp (c₀ * Real.sqrt u) := Real.exp_le_exp.mpr h8_cu
      have hlogT4 : Real.log (Real.exp (c₀ * Real.sqrt u) + 4) ≤ c₀ * Real.sqrt u + 2 := by
        have h1 : Real.log (Real.exp (c₀ * Real.sqrt u) + 4) ≤
            Real.log (3 * Real.exp (c₀ * Real.sqrt u)) :=
          Real.log_le_log (by positivity) (by linarith)
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp] at h1
        have hlog3 : Real.log 3 ≤ 2 :=
          (Real.log_le_iff_le_exp (by norm_num)).mpr (by linarith [Real.add_one_le_exp (2 : ℝ)])
        linarith
      have hlog_w : Real.log ((d : ℝ) * (|w.im| + 3)) + 2 ≤ 2 * c₀ * Real.sqrt u := by
        have h1 : Real.log ((d : ℝ) * (|w.im| + 3)) ≤
            Real.log (d : ℝ) + Real.log (Real.exp (c₀ * Real.sqrt u) + 4) :=
          (Real.log_le_log (by positivity)
            (mul_le_mul_of_nonneg_left (by linarith) hd_pos.le)).trans_eq
            (Real.log_mul hd_pos.ne' (by positivity))
        linarith [h1, hd_log, hlogT4, h8_cu]
      have hlog_w_pos : 0 < Real.log ((d : ℝ) * (|w.im| + 3)) + 2 := by
        have h1d : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
        linarith [Real.log_nonneg (by nlinarith [abs_nonneg w.im] : 1 ≤ (d : ℝ) * (|w.im| + 3))]
      have hstep : 3 * (c₀ / Real.sqrt u) ≤ c_zf / (2 * c₀ * Real.sqrt u) := by
        rw [mul_div_assoc', div_le_div_iff₀ hsqrt_u_pos (by positivity)]
        nlinarith [hc₀_zf, hc₀_20]
      linarith [hstep.trans (div_le_div_of_nonneg_left hc_zf.le hlog_w_pos hlog_w)]
    · push Not at hcond
      rcases hcond with ⟨hquad, him0⟩
      have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [him0])
      rw [hw_eq]
      refine hno_real hquad w.re ?_
      have hsqrtx_pos : 0 < Real.sqrt (Real.log x) := Real.sqrt_pos.mpr (by linarith)
      have h3r_le : 3 * (c₀ / Real.sqrt u) ≤ c_LP0 / (c₁ * Real.sqrt (Real.log x)) := by
        calc 3 * (c₀ / Real.sqrt u) = 3 * c₀ / Real.sqrt u := by ring
          _ ≤ 3 * c₀ / (Real.sqrt (Real.log x) / 2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsqrt_x
          _ = 6 * c₀ / Real.sqrt (Real.log x) := by ring
          _ ≤ c_LP0 / (c₁ * Real.sqrt (Real.log x)) := by
              rw [div_le_div_iff₀ hsqrtx_pos (by positivity)]; nlinarith [hc₁_lp]
      linarith
  exact psiTwist_exp_bound_step hC_p hC_r hc₀ hc₀_20 hK_abs_pos hperron hrect hK_abs
    hχ hy_gt4 hlogy_big hd_log hzf_rect

private lemma exists_landauPage_exceptional_modulus_aux :
    ∃ (c₁ c_LP C_LP x₀ : ℝ), 0 < c₁ ∧ 0 < c_LP ∧ 4 * c₁ ≤ c_LP ∧ 0 < C_LP ∧ 16 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) ∧
          (B = 1 ∨ (B.Prime ∧ Real.log (Real.log x) < (B : ℝ))) ∧
          ∀ (d : ℕ) [NeZero d], 3 ≤ d →
            (d : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) → d.Coprime B →
            ∀ (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
              ∀ y : ℝ, Real.sqrt x ≤ y →
                ‖Chebyshev.psiTwist χ y‖ ≤
                  C_LP * y * Real.exp (-c_LP * Real.sqrt (Real.log y)) := by
  classical
  obtain ⟨c_LP0, hc_LP0_pos, _, hLP_uniq⟩ := exists_landauPage_unique_real_zero
  obtain ⟨C_sieg, hCs_pos, hsieg⟩ := exists_siegel_real_zero_gap (ε := 1 / 8) (by norm_num)
  obtain ⟨c₁, c_LP, C_LP, U₀, hc₁_pos, hc_LP_pos, hc₁_le, hC_LP_pos, _, hpsi⟩ :=
    exists_psiTwist_exp_bound_of_no_real_zero hc_LP0_pos
  let M_llx : ℝ := max 4 (|Real.log ((C_sieg * c₁ / c_LP0) ^ 8 / 8)| + 2)
  let U_min : ℝ := max U₀ (max ((2 / c₁) ^ 2 + 1) (Real.exp M_llx))
  let x₀ : ℝ := max 16 (Real.exp U_min)
  refine ⟨c₁, c_LP, C_LP, x₀, hc₁_pos, hc_LP_pos, hc₁_le, hC_LP_pos, le_max_left _ _, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans hx)
  have hlogx_ge : U_min ≤ Real.log x := by
    have : Real.exp U_min ≤ x := (le_max_right _ _).trans hx
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) this
  have hU₀_le : U₀ ≤ Real.log x := (le_max_left _ _).trans hlogx_ge
  have hllx_ge : M_llx ≤ Real.log (Real.log x) := by
    have : Real.exp M_llx ≤ Real.log x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans hlogx_ge
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) this
  have hlogx_gt1 : 1 < Real.log x := by
    have : (16 : ℝ) ≤ x := (le_max_left _ _).trans hx
    have : Real.exp 1 < x := by linarith [Real.exp_one_lt_d9]
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) this
  let Q₁ : ℝ := Real.exp (c₁ * Real.sqrt (Real.log x))
  have hQ₁_ge3 : 3 ≤ Q₁ := by
    have h2c : (2 / c₁) ^ 2 ≤ Real.log x := by
      have := ((le_max_left _ _).trans (le_max_right _ _)).trans hlogx_ge; linarith
    have hsq : 2 / c₁ ≤ Real.sqrt (Real.log x) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 2 / c₁)]
      exact Real.sqrt_le_sqrt h2c
    have h2 : 2 ≤ c₁ * Real.sqrt (Real.log x) := by
      have := (div_le_iff₀ hc₁_pos).mp hsq; linarith
    calc (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp (2 : ℝ)]
      _ ≤ Q₁ := Real.exp_le_exp.mpr h2
  have hlogQ₁ : Real.log Q₁ = c₁ * Real.sqrt (Real.log x) := Real.log_exp _
  by_cases hex : ∃ (q₀ : ℕ) (_ : NeZero q₀) (χ₀ : DirichletCharacter ℂ q₀) (β₀ : ℝ),
      χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀.IsQuadratic ∧ (q₀ : ℝ) ≤ Q₁ ∧
      1 - c_LP0 / (c₁ * Real.sqrt (Real.log x)) ≤ β₀ ∧ χ₀.LFunction (β₀ : ℂ) = 0
  · obtain ⟨q₀, hnq₀, χ₀, β₀, hprim₀, hne₀, hquad₀, hq₀_le, hβ₀, hz₀⟩ := hex
    let B : ℕ := q₀.maxPrimeFac
    have hB_props := maxPrimeFac_gt_of_isPrimitive_isQuadratic_zero hCs_pos hc_LP0_pos hc₁_pos
      hsieg hlogx_gt1 hllx_ge hprim₀ hne₀ hquad₀ hβ₀ hz₀
    have hB_le : (B : ℝ) ≤ Q₁ :=
      (by exact_mod_cast Nat.maxPrimeFac_le : (B : ℝ) ≤ q₀).trans hq₀_le
    refine ⟨B, hB_props.1.one_lt.le, hB_le, Or.inr hB_props,
      fun d _ hd3 hd_le hd_cop χ hprim y hy ↦
        hpsi hx_pos hU₀_le hd3 hd_le hprim (fun hquad σ hσ hz ↦ ?_) hy⟩
    have hd_ne_q₀ : d ≠ q₀ := by
      rintro rfl
      have h1 : B ∣ d.gcd B := Nat.dvd_gcd Nat.maxPrimeFac_dvd (dvd_refl B)
      rw [hd_cop.gcd_eq_one] at h1
      exact hB_props.1.not_dvd_one h1
    have hne_pair : (⟨d, χ⟩ : (q : ℕ) × DirichletCharacter ℂ q) ≠ ⟨q₀, χ₀⟩ :=
      fun h ↦ hd_ne_q₀ (congrArg Sigma.fst h)
    exact hne_pair (hLP_uniq hQ₁_ge3 hprim (ne_one_of_isPrimitive_of_three_le hd3 hprim)
      hquad hd_le hprim₀ hne₀ hquad₀ hq₀_le (hlogQ₁.symm ▸ hσ) hz (hlogQ₁.symm ▸ hβ₀) hz₀)
  · refine ⟨1, le_rfl, by push_cast; linarith [hQ₁_ge3], Or.inl rfl,
      fun d _ hd3 hd_le _ χ hprim y hy ↦
        hpsi hx_pos hU₀_le hd3 hd_le hprim (fun hquad σ hσ hz ↦ hex ⟨d, inferInstance, χ, σ,
          hprim, ne_one_of_isPrimitive_of_three_le hd3 hprim, hquad, hd_le, hσ, hz⟩) hy⟩

/-- **Landau–Page exceptional-modulus theorem.**
There exist constants $c_1, c_{\mathrm{LP}}, C_{\mathrm{LP}} > 0$ and $x_0 \ge 16$ such that for
every $x \ge x_0$, there is an integer $B \in [1, \exp(c_1 \sqrt{\log x})]$ — either $B = 1$ or a
prime $B > \log\log x$ — such that every primitive Dirichlet character $\chi$ modulo
$d \in [3, \exp(c_1 \sqrt{\log x})]$ coprime to $B$ satisfies
$\|\psi(y, \chi)\| \le C_{\mathrm{LP}} y \exp(-c_{\mathrm{LP}} \sqrt{\log y})$ for all
$y \ge \sqrt{x}$. -/
theorem exists_landauPage_exceptional_modulus :
    ∃ (c₁ c_LP C_LP x₀ : ℝ), 0 < c₁ ∧ 0 < c_LP ∧ 0 < C_LP ∧ 16 ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x →
        ∃ B : ℕ, 1 ≤ B ∧ (B : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) ∧
          (B = 1 ∨ (B.Prime ∧ Real.log (Real.log x) < (B : ℝ))) ∧
          ∀ (d : ℕ) [NeZero d], 3 ≤ d →
            (d : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log x)) → d.Coprime B →
            ∀ (χ : DirichletCharacter ℂ d), χ.IsPrimitive →
              ∀ y : ℝ, Real.sqrt x ≤ y →
                ‖Chebyshev.psiTwist χ y‖ ≤
                  C_LP * y * Real.exp (-c_LP * Real.sqrt (Real.log y)) := by
  obtain ⟨c₁, c_LP, C_LP, x₀, hc₁, hc_LP, _, hC_LP, hx₀, h⟩ :=
    exists_landauPage_exceptional_modulus_aux
  exact ⟨c₁, c_LP, C_LP, x₀, hc₁, hc_LP, hC_LP, hx₀, h⟩

end PaperLib.DirichletCharacter

