/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ContourShift
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.ConvexityBound

import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Analytic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.Basic
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Rat
import TauCeti.NumberTheory.LSeries.SmoothedSum.Basic
import TauCeti.NumberTheory.LSeries.SmoothedSum.Contour
import TauCeti.NumberTheory.LSeries.SmoothedSum.ContourEstimate
import TauCeti.NumberTheory.LSeries.SmoothedSum.MoebiusMollifier
import TauCeti.NumberTheory.LSeries.SmoothedSum.Prefix
import TauCeti.NumberTheory.LSeries.SmoothedSum.ZeroFreeRegion
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Smooth Mellin Inversion Contour Shifts for Hecke `L`-Functions

This module combines the `n`-uniform strip convexity bounds of `ConvexityBound` with the
simple-pole vertical contour shift and Gamma `L¹` estimates of `ContourShift` to prove
`n`-uniform smooth Mellin asymptotics for:

1. Twisted ray class character sums `∑_n a_χ(n) n^{-i τ} e^{-n / Y}`,
2. Deuring–Heilbronn convolution sums `∑_n (1 * χ₁)(n) e^{-n / Y}` with `deuringResidue K χ₁ ≥ 0`,
3. `β₁`-shifted Dedekind zeta sums at a real zero `β₁ ∈ (3/4, 1)` of `ζ_K`,
4. `β₁`-shifted Deuring–Heilbronn convolution sums at a real zero `β₁ ∈ (3/4, 1)` of `L(χ₁, ·)`.

## Main results

* `TauCeti.LFunctions.hecke_mellin_bounds`: unified four-part smooth Mellin theorem.
-/

public noncomputable section

open Complex ComplexConjugate Filter IsDedekindDomain MeasureTheory Metric Set Topology
open scoped BigOperators nonZeroDivisors NumberField Real

attribute [local instance] Classical.propDecidable

namespace TauCeti.LFunctions

open PaperLib.LSeries

private abbrev HeckeTateSpecM (K : Type) [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) (d : AnalyticLFunctionData) : Prop :=
  d.degree = Module.finrank ℚ K ∧
  (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm ψ.conductor.finitePart ∧
  d.coeff = TauCeti.normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
  (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧
  (∀ ν ∈ d.gammaC, ν = 0) ∧
  (ψ.character ≠ 1 → d.polarOrder = 0) ∧
  (ψ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
  d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
  d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
  (ψ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
  (ψ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)

private lemma absNorm_conductor_le_of_dvd {K : Type} [Field K] [NumberField K]
    {𝔪 𝔫 : GlobalNumberFields.Modulus K} (h : 𝔪 ∣ 𝔫) :
    Ideal.absNorm 𝔪.finitePart ≤ Ideal.absNorm 𝔫.finitePart := by
  have hdvd : 𝔪.finitePart ∣ 𝔫.finitePart := (GlobalNumberFields.Modulus.dvd_iff.mp h).1
  have hnat : Ideal.absNorm 𝔪.finitePart ∣ Ideal.absNorm 𝔫.finitePart := map_dvd Ideal.absNorm hdvd
  have hpos : 0 < Ideal.absNorm 𝔫.finitePart :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔫.finitePart_ne_bot)
  exact Nat.le_of_dvd hpos hnat

private lemma eulerCorrection_one_real {K : Type} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) :
    (1 : GlobalNumberFields.RayClassCharacter (GlobalNumberFields.Modulus.one K)).eulerCorrection
        𝔪 1 =
      ((∏ v ∈ 𝔪.support, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹) : ℝ) : ℂ) := by
  rw [GlobalNumberFields.RayClassCharacter.eulerCorrection_one]
  push_cast
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  rw [Complex.cpow_neg_one]

private lemma polarOrder_eq_zero_of_ne_zero_one_m {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpecM K ψ d)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) : d.polarOrder s = 0 := by
  by_cases h1 : ψ.character = 1
  · rw [h.2.2.2.2.2.2.1 h1, add_apply, Finsupp.single_eq_of_ne hs0,
      Finsupp.single_eq_of_ne hs1, add_zero]
  · rw [h.2.2.2.2.2.1 h1]; simp

private lemma rpow_le_max_endpoints {X a b σ : ℝ} (hX : 0 < X) (hσ : σ ∈ Icc a b) :
    X ^ σ ≤ max (X ^ a) (X ^ b) := by
  rcases le_or_gt 1 X with h1 | h1
  · exact (Real.rpow_le_rpow_of_exponent_le h1 hσ.2).trans (le_max_right _ _)
  · exact (Real.rpow_le_rpow_of_exponent_ge hX h1.le hσ.1).trans (le_max_left _ _)

private lemma hasSum_smooth_mellin {f : ℕ → ℂ} (hf0 : f 0 = 0) (hs2 : LSeriesSummable f (2 : ℂ))
    {Y : ℝ} (hY : 0 < Y) :
    HasSum (fun m : ℕ ↦ f m * (Real.exp (-(m : ℝ) / Y) : ℂ))
      (((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) * LSeries f ((2 : ℂ) + (t : ℂ) * I)) := by
  have h := TauCeti.LSeries.hasSum_mellinInv_Gamma_mul_LSeries hf0 (σ := (2 : ℝ))
    (by norm_num) (by simpa using hs2) (x := Y⁻¹) (inv_pos.mpr hY)
  have hfun : (fun m : ℕ ↦ f m * (Real.exp (-(m : ℝ) * Y⁻¹) : ℂ)) =
      (fun m : ℕ ↦ f m * (Real.exp (-(m : ℝ) / Y) : ℂ)) := by funext m; rw [div_eq_mul_inv]
  rw [hfun] at h
  have hval : mellinInv 2 (fun s ↦ Complex.Gamma s * LSeries f s) Y⁻¹ =
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t : ℝ, (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
          Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) * LSeries f ((2 : ℂ) + (t : ℂ) * I) := by
    rw [mellinInv, Complex.real_smul]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only [smul_eq_mul]
    rw [show ((Y⁻¹ : ℝ) : ℂ) = ((Y : ℂ))⁻¹ by push_cast; rfl,
      Complex.inv_cpow _ _ (by rw [Complex.arg_ofReal_of_nonneg hY.le]; exact Real.pi_pos.ne),
      Complex.cpow_neg, inv_inv, Complex.ofReal_ofNat]
    ring
  rwa [hval] at h

private lemma norm_mellin_vertical_bound {σ Y B : ℝ} {G : ℂ → ℂ} {m : ℕ} (hY : 0 < Y) (hB : 0 ≤ B)
    (hlo : -1 / 2 ≤ σ) (hhi : σ ≤ 1 / 2) (hdist : 1 / 4 ≤ |σ|)
    (hint : Integrable fun t : ℝ ↦ (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) *
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * G ((σ : ℂ) + (t : ℂ) * I))
    (hG : ∀ t : ℝ, ‖G ((σ : ℂ) + (t : ℂ) * I)‖ ≤ B * (|t| + 5) ^ m) :
    ‖((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t : ℝ, (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) *
        Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * G ((σ : ℂ) + (t : ℂ) * I)‖ ≤
      32 * 6 ^ m * ((m + 3).factorial : ℝ) * B * Y ^ σ := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hpi : 1 / (2 * Real.pi) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [Real.pi_gt_three]
  have hGam := integrable_and_integral_norm_Gamma_mul_pow_le hlo hhi hdist m
  have hpt (t : ℝ) :
      ‖(Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) *
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * G ((σ : ℂ) + (t : ℂ) * I)‖ ≤
        (Y ^ σ * B) * (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m) := by
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY,
      show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp]
    calc Y ^ σ * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * ‖G ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ Y ^ σ * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (B * (|t| + 5) ^ m) := by
          gcongr; exact hG t
      _ = (Y ^ σ * B) * (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ m) := by ring
  have hmono := integral_mono hint.norm (hGam.1.const_mul _) hpt
  rw [integral_const_mul] at hmono
  calc 1 / (2 * Real.pi) * ‖∫ t : ℝ, (Y : ℂ) ^ ((σ : ℂ) + (t : ℂ) * I) *
          Complex.Gamma ((σ : ℂ) + (t : ℂ) * I) * G ((σ : ℂ) + (t : ℂ) * I)‖
      ≤ 1 * ((Y ^ σ * B) * (32 * 6 ^ m * ((m + 3).factorial : ℝ))) :=
        mul_le_mul hpi ((norm_integral_le_integral_norm _).trans
          (hmono.trans (mul_le_mul_of_nonneg_left hGam.2 (by positivity))))
          (norm_nonneg _) zero_le_one
    _ = 32 * 6 ^ m * ((m + 3).factorial : ℝ) * B * Y ^ σ := by ring

private lemma lFunction_mul_eulerCorrection_eq_LSeries {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    {d : AnalyticLFunctionData} (hspec : HeckeTateSpecM K (PrimitiveRayClassCharacter.of χ) d)
    {s : ℂ} (hs : 1 < s.re) :
    lFunction d s * (PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪 s =
      LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  have hL := HasDirichletAgreement.lFunction_eq_LSeries hspec.2.2.2.2.2.2.2.1
    hspec.2.2.2.2.2.2.2.2.1 (s := s) hs
    (polarOrder_eq_zero_of_ne_zero_one_m hspec
      (fun h ↦ by subst h; norm_num at hs) (fun h ↦ by subst h; norm_num at hs))
    (gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by linarith))
  rw [hL, hspec.2.2.1]
  have hind := (PrimitiveRayClassCharacter.of χ).character.LSeries_induced
    (PrimitiveRayClassCharacter.conductor_of_dvd χ) hs
  simpa [PrimitiveRayClassCharacter.induced_character_of] using hind.symm

private lemma realChar_lFunction_at_one_real_nonneg {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {χ : GlobalNumberFields.RayClassCharacter 𝔪}
    (hχ1 : χ ≠ 1) (hreal : χ ^ 2 = 1) {d : AnalyticLFunctionData}
    (hspec : HeckeTateSpecM K (PrimitiveRayClassCharacter.of χ) d) :
    (lFunction d 1 * (PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪 1).im = 0 ∧
    0 ≤ (lFunction d 1 * (PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪 1).re := by
  set ψ := PrimitiveRayClassCharacter.of χ
  have hψ1 : ψ.character ≠ 1 := fun h ↦ hχ1 (by
    rw [← PrimitiveRayClassCharacter.induced_character_of χ, h, map_one])
  set F : ℂ → ℂ := fun s ↦ lFunction d s * ψ.character.eulerCorrection 𝔪 s
  have hF_cont : Continuous F :=
    (hspec.2.2.2.2.2.2.2.2.2.2.2.1 hψ1).continuous.mul
      (ψ.character.differentiable_eulerCorrection 𝔪).continuous
  have hFeq (x : ℝ) (hx : 1 < x) :
      F (x : ℂ) =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction) (x : ℂ) :=
    lFunction_mul_eulerCorrection_eq_LSeries χ hspec (by simpa using hx)
  have hreal_pos (x : ℝ) (hx : 1 < x) : (F (x : ℂ)).im = 0 ∧ 0 ≤ (F (x : ℂ)).re := by
    rw [hFeq x hx]
    have hsum_id : Summable (TauCeti.idealTerm K
        χ.toMultiplicativeIdealWeight.toIdealArithmeticFunction (x : ℂ)) := by
      rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
        ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
      exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re χ.toUnitaryIdealWeight
        (by simpa using hx)
    have hexp := χ.toMultiplicativeIdealWeight.exp_tsum_neg_log_one_sub_eq_LSeries hsum_id
    rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
      ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hexp
    rw [← hexp]
    have hterm_im (P : HeightOneSpectrum (𝓞 K)) :
        (-Complex.log (1 - χ.toMultiplicativeIdealWeight P.asIdeal /
          (Ideal.absNorm P.asIdeal : ℂ) ^ (x : ℂ))).im = 0 := by
      have hχ_real : (χ.toMultiplicativeIdealWeight P.asIdeal).im = 0 := by
        by_cases hI : Ideal.IsPrimeTo P.asIdeal 𝔪.support
        · rw [χ.toMultiplicativeIdealWeight_apply_of_isPrimeTo hI,
            GlobalNumberFields.RayClassCharacter.onIdeals_apply]
          have hsq : (χ (GlobalNumberFields.idealClass 𝔪
              ⟨P.asIdeal, NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
                (Ideal.isPrimeTo_iff.mp hI)⟩) : ℂ) ^ 2 = 1 := by
            have := congrArg (fun f : GlobalNumberFields.RayClassCharacter 𝔪 ↦
              (f (GlobalNumberFields.idealClass 𝔪
                ⟨P.asIdeal, NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
                  (Ideal.isPrimeTo_iff.mp hI)⟩) : ℂ)) hreal
            simpa [pow_two] using this
          rcases sq_eq_one_iff.mp hsq with h | h <;> simp [h]
        · rw [χ.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo hI]; simp
      have hN2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) :=
        TauCeti.two_le_absNorm_asIdeal_real P
      have hNpos : (0 : ℝ) < (Ideal.absNorm P.asIdeal : ℝ) := by linarith
      have h2 : (2 : ℝ) ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ x :=
        hN2.trans ((Real.rpow_one _).symm.trans_le
          (Real.rpow_le_rpow_of_exponent_le (by linarith) hx.le))
      have hre_le : |(χ.toMultiplicativeIdealWeight P.asIdeal).re| ≤ 1 :=
        (Complex.abs_re_le_norm _).trans (by
          simpa using χ.toUnitaryIdealWeight.norm_le_one P.asIdeal)
      have hval_pos : 0 < 1 - (χ.toMultiplicativeIdealWeight P.asIdeal).re /
          (Ideal.absNorm P.asIdeal : ℝ) ^ x := by
        have hdiv : (χ.toMultiplicativeIdealWeight P.asIdeal).re /
            (Ideal.absNorm P.asIdeal : ℝ) ^ x ≤ 1 / 2 := by
          rw [div_le_iff₀ (by linarith)]
          linarith [(abs_le.mp hre_le).2]
        linarith
      have hbase : 1 - χ.toMultiplicativeIdealWeight P.asIdeal /
          (Ideal.absNorm P.asIdeal : ℂ) ^ (x : ℂ) =
          (((1 - (χ.toMultiplicativeIdealWeight P.asIdeal).re /
            (Ideal.absNorm P.asIdeal : ℝ) ^ x : ℝ)) : ℂ) := by
        rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_div,
          Complex.ofReal_cpow hNpos.le, Complex.ofReal_natCast]
        congr 2; exact Complex.ext rfl (by simp [hχ_real])
      rw [hbase, ← Complex.ofReal_log hval_pos.le, neg_im, Complex.ofReal_im, neg_zero]
    have hsum_log : Summable fun P : HeightOneSpectrum (𝓞 K) ↦
        -Complex.log (1 - χ.toMultiplicativeIdealWeight P.asIdeal /
          (Ideal.absNorm P.asIdeal : ℂ) ^ (x : ℂ)) :=
      χ.toMultiplicativeIdealWeight.summable_neg_log_one_sub hsum_id
    have htsum_im : (∑' P : HeightOneSpectrum (𝓞 K),
        -Complex.log (1 - χ.toMultiplicativeIdealWeight P.asIdeal /
          (Ideal.absNorm P.asIdeal : ℂ) ^ (x : ℂ))).im = 0 := by
      rw [Complex.im_tsum hsum_log]; simp [hterm_im]
    simp only [GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
    set S : ℂ := ∑' P : HeightOneSpectrum (𝓞 K),
      -Complex.log (1 - χ.toMultiplicativeIdealWeight P.asIdeal /
        (Ideal.absNorm P.asIdeal : ℂ) ^ (x : ℂ))
    change (Complex.exp S).im = 0 ∧ 0 ≤ (Complex.exp S).re
    rw [Complex.exp_im, Complex.exp_re, htsum_im, Real.sin_zero, Real.cos_zero, mul_zero, mul_one]
    exact ⟨rfl, (Real.exp_pos _).le⟩
  have hlim : Tendsto (fun m : ℕ ↦ ((1 + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 (1 : ℂ)) := by
    have h1 : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
    rw [add_zero] at h1
    exact (Complex.continuous_ofReal.continuousAt.tendsto.comp h1).congr fun _ ↦ rfl
  have hFlim := hF_cont.continuousAt.tendsto.comp hlim
  have hgt1 (m : ℕ) : 1 < (1 : ℝ) + 1 / ((m : ℝ) + 1) := by
    linarith [one_div_pos.mpr (show (0 : ℝ) < (m : ℝ) + 1 by positivity)]
  have him0 : (F 1).im = 0 := tendsto_nhds_unique
    (Complex.continuous_im.continuousAt.tendsto.comp hFlim)
    (tendsto_const_nhds.congr fun m ↦ (hreal_pos _ (hgt1 m)).1.symm)
  have hre0 : 0 ≤ (F 1).re := ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hFlim)
    (Eventually.of_forall fun m ↦ (hreal_pos _ (hgt1 m)).2)
  exact ⟨him0, hre0⟩

private lemma deuring_LSeries_eq {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (TauCeti.normCoeff K (deuringIdealFn χ₁)) s ∧
    LSeries (TauCeti.normCoeff K (deuringIdealFn χ₁)) s =
      NumberField.dedekindZeta K s *
        LSeries (TauCeti.normCoeff K χ₁.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  have h1 : Summable (TauCeti.idealTerm K (1 : TauCeti.IdealArithmeticFunction K) s) := by
    rw [← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
    exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re (1 : TauCeti.UnitaryIdealWeight K) hs
  have h2 : Summable (TauCeti.idealTerm K χ₁.toUnitaryIdealWeight.toIdealArithmeticFunction s) :=
    TauCeti.summable_idealTerm_of_unitary_of_one_lt_re χ₁.toUnitaryIdealWeight hs
  have hc := TauCeti.summable_idealTerm_convolution h1 h2
  rw [deuringIdealFn_def]
  refine ⟨TauCeti.LSeriesSummable_normCoeff K hc, ?_⟩
  rw [TauCeti.LSeries_normCoeff K hc,
    TauCeti.tsum_idealTerm_convolution h1 h2,
    ← TauCeti.LSeries_normCoeff K h1, ← TauCeti.LSeries_normCoeff K h2,
    ← TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]

private lemma cond_mul_absNorm_le_Q_sq {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    {d : AnalyticLFunctionData}
    (hspec : HeckeTateSpecM K (PrimitiveRayClassCharacter.of χ) d) :
    ((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Ideal.absNorm 𝔪.finitePart : ℝ) ≤
      (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 2 := by
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  have hD1 : 1 ≤ (NumberField.discr K).natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hnn1 : 1 ≤ n ^ n := Nat.one_le_pow n n Module.finrank_pos
  have hQψ_le : (d.conductor : ℕ) ≤ Q := by
    rw [hspec.2.1]
    have hdvd := absNorm_conductor_le_of_dvd (PrimitiveRayClassCharacter.conductor_of_dvd χ)
    calc (NumberField.discr K).natAbs *
            Ideal.absNorm (PrimitiveRayClassCharacter.of χ).conductor.finitePart
        ≤ (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart := Nat.mul_le_mul_left _ hdvd
      _ ≤ Q := le_mul_of_one_le_right (Nat.zero_le _) hnn1
  have hM_le : Ideal.absNorm 𝔪.finitePart ≤ Q :=
    (le_mul_of_one_le_left (Nat.zero_le _) hD1).trans (le_mul_of_one_le_right (Nat.zero_le _) hnn1)
  have h1 : ((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (Q : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (z := (1 : ℝ))
      (Nat.one_le_cast.mpr d.conductor.pos) (by norm_num)).trans
      (by rw [Real.rpow_one]; exact Nat.cast_le.mpr hQψ_le)
  have h2 : (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ (Q : ℝ) := Nat.cast_le.mpr hM_le
  have hnn_c : (0 : ℝ) ≤ ((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) := by positivity
  have hnn_m : (0 : ℝ) ≤ (Ideal.absNorm 𝔪.finitePart : ℝ) := Nat.cast_nonneg _
  nlinarith

private lemma dedekindZeta_eq_dir_of_spec {K : Type} [Field K] [NumberField K]
    {dζ : AnalyticLFunctionData} (hspecζ : HeckeTateSpecM K 1 dζ)
    {z : ℂ} (hz : 1 < z.re) : lFunction dζ z = NumberField.dedekindZeta K z := by
  rw [HasDirichletAgreement.lFunction_eq_LSeries hspecζ.2.2.2.2.2.2.2.1
    hspecζ.2.2.2.2.2.2.2.2.1 (s := z) hz
    (polarOrder_eq_zero_of_ne_zero_one_m hspecζ (fun h ↦ by subst h; norm_num at hz)
      (fun h ↦ by subst h; norm_num at hz))
    (gammaFactor_ne_zero_of_re_pos hspecζ.2.2.2.1 hspecζ.2.2.2.2.1 (by linarith)),
    hspecζ.2.2.1, PrimitiveRayClassCharacter.character_one,
    GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
    TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]

private lemma finrank_pow_self_le_Q {K : Type} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) :
    ((Module.finrank ℚ K ^ Module.finrank ℚ K : ℕ) : ℝ) ≤
      (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) := by
  have hD1 : 1 ≤ (NumberField.discr K).natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hM1 : 1 ≤ Ideal.absNorm 𝔪.finitePart :=
    Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot)
  exact_mod_cast le_mul_of_one_le_left (Nat.zero_le _) (Nat.mul_le_mul hD1 hM1)

private lemma Q_bounds {K : Type} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) :
    1 ≤ Module.finrank ℚ K ∧
    ((Module.finrank ℚ K ^ Module.finrank ℚ K : ℕ) : ℝ) ≤
      (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ∧
    (0 : ℝ) < (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) :=
  ⟨Module.finrank_pos, finrank_pow_self_le_Q 𝔪,
    lt_of_lt_of_le (Nat.cast_pos.mpr (Nat.one_le_pow _ _ Module.finrank_pos))
      (finrank_pow_self_le_Q 𝔪)⟩

private lemma base_pow_finrank_le_const_mul_Q {K : Type} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) {b Ce : ℝ} (hb : 0 < b) (hCe : 0 < Ce)
    (hCe_le : ∀ n : ℕ, 1 ≤ n → Real.exp (Real.log b * (n : ℝ)) ≤ Ce * ((n ^ n : ℕ) : ℝ)) :
    b ^ Module.finrank ℚ K ≤
      Ce * (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) := by
  have heq : b ^ Module.finrank ℚ K = Real.exp (Real.log b * (Module.finrank ℚ K : ℝ)) := by
    rw [mul_comm (Real.log b), Real.exp_natCast_mul, Real.exp_log hb]
  rw [heq]
  exact (hCe_le (Module.finrank ℚ K) Module.finrank_pos).trans
    (mul_le_mul_of_nonneg_left (finrank_pow_self_le_Q 𝔪) hCe.le)

private lemma dedekindZeta_cond_le_Q_sq {K : Type} [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) {dζ : AnalyticLFunctionData}
    (hspecζ : HeckeTateSpecM K 1 dζ) :
    ((dζ.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤
      (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 2 := by
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  have hM1 : 1 ≤ Ideal.absNorm 𝔪.finitePart :=
    Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot)
  have hnn1 : 1 ≤ n ^ n := Nat.one_le_pow n n Module.finrank_pos
  have hQ1 : (1 : ℝ) ≤ (Q : ℝ) :=
    (Nat.one_le_cast.mpr hnn1).trans (finrank_pow_self_le_Q 𝔪)
  have hle : (dζ.conductor : ℕ) ≤ Q := by
    rw [hspecζ.2.1, PrimitiveRayClassCharacter.conductor_one,
      GlobalNumberFields.Modulus.one_finitePart, Ideal.absNorm_top, mul_one]
    exact (le_mul_of_one_le_right (Nat.zero_le _) hM1).trans
      (le_mul_of_one_le_right (Nat.zero_le _) hnn1)
  have h1 : ((dζ.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (Q : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le (z := (1 : ℝ))
      (Nat.one_le_cast.mpr dζ.conductor.pos) (by norm_num)).trans
      (by rw [Real.rpow_one]; exact Nat.cast_le.mpr hle)
  nlinarith

private lemma deuring_product_convexity_bound {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hdir_bdd : ∀ (w : TauCeti.UnitaryIdealWeight K) {s : ℂ}, 3 / 2 ≤ s.re →
      ‖LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s‖ ≤
        Real.exp (C₁ * (Module.finrank ℚ K : ℝ)))
    {dζ : AnalyticLFunctionData} (hspecζ : HeckeTateSpecM K 1 dζ)
    (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) {d₁ : AnalyticLFunctionData}
    (hspec₁ : HeckeTateSpecM K (PrimitiveRayClassCharacter.of χ₁) d₁)
    {z : ℂ} (hlo : 1 / 2 ≤ z.re) (havoid : z.re = 1 / 2 ∨ 1 ≤ |z.im|) :
    ‖lFunction dζ z *
      (lFunction d₁ z * (PrimitiveRayClassCharacter.of χ₁).character.eulerCorrection 𝔪 z)‖ ≤
      49 * (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 4 *
      (9 * (Real.exp C₁) ^ 2) ^ Module.finrank ℚ K * (|z.im| + 5) ^ (2 * Module.finrank ℚ K) := by
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  have hconvζ := hecke_strip_convexity_of_tate hspecζ hC₁ hdir_bdd
  have hconv₁ := hecke_strip_convexity_of_tate hspec₁ hC₁ hdir_bdd
  have hζ_cond := dedekindZeta_cond_le_Q_sq 𝔪 hspecζ
  rw [norm_mul, norm_mul]
  have h1 : ‖lFunction dζ z‖ ≤ 7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|z.im| + 5) ^ n :=
    (hconvζ.2.2 z hlo havoid).trans (by gcongr)
  have h2 := hconv₁.2.2 z hlo havoid
  have h3 := norm_eulerCorrection_le_absNorm χ₁ hlo
  have hL1_le : ‖lFunction d₁ z‖ *
      ‖(PrimitiveRayClassCharacter.of χ₁).character.eulerCorrection 𝔪 z‖ ≤
      7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|z.im| + 5) ^ n := by
    calc ‖lFunction d₁ z‖ * ‖(PrimitiveRayClassCharacter.of χ₁).character.eulerCorrection 𝔪 z‖
        ≤ (7 * ((d₁.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (3 * Real.exp C₁) ^ n *
              (|z.im| + 5) ^ n) * (Ideal.absNorm 𝔪.finitePart : ℝ) :=
          mul_le_mul h2 h3 (norm_nonneg _) (by positivity)
      _ = 7 * (((d₁.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Ideal.absNorm 𝔪.finitePart : ℝ)) *
            (3 * Real.exp C₁) ^ n * (|z.im| + 5) ^ n := by ring
      _ ≤ 7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|z.im| + 5) ^ n := by
          gcongr; exact cond_mul_absNorm_le_Q_sq χ₁ hspec₁
  calc ‖lFunction dζ z‖ * (‖lFunction d₁ z‖ *
          ‖(PrimitiveRayClassCharacter.of χ₁).character.eulerCorrection 𝔪 z‖)
      ≤ (7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|z.im| + 5) ^ n) *
          (7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|z.im| + 5) ^ n) :=
        mul_le_mul h1 hL1_le (by positivity) (by positivity)
    _ = 49 * (Q : ℝ) ^ 4 * ((3 * Real.exp C₁) ^ n * (3 * Real.exp C₁) ^ n) *
          ((|z.im| + 5) ^ n * (|z.im| + 5) ^ n) := by ring
    _ = 49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n * (|z.im| + 5) ^ (2 * n) := by
        rw [← mul_pow, ← pow_add, two_mul]; congr 2; ring

private lemma hecke_mellin_part1 {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {C₁ Ce1 C_mel : ℝ} (hC₁ : 0 < C₁) (hCe1 : 0 < Ce1)
    (hC_ge : 32 * 96 * 7 * Ce1 ≤ C_mel)
    (hCe1_le : ∀ n : ℕ, 1 ≤ n → Real.exp (Real.log (18 * Real.exp C₁) * (n : ℝ)) ≤
      Ce1 * ((n ^ n : ℕ) : ℝ))
    (hdir_bdd : ∀ (w : TauCeti.UnitaryIdealWeight K) {s : ℂ}, 3 / 2 ≤ s.re →
      ‖LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s‖ ≤
        Real.exp (C₁ * (Module.finrank ℚ K : ℝ)))
    (χ : GlobalNumberFields.RayClassCharacter 𝔪) {d : AnalyticLFunctionData}
    (hspec : HeckeTateSpecM K (PrimitiveRayClassCharacter.of χ) d)
    (τ Y : ℝ) (hY : 0 < Y) :
    Summable (fun m : ℕ ↦
        TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction m *
        (m : ℂ) ^ (-(τ : ℂ) * I) * (Real.exp (-(m : ℝ) / Y) : ℂ)) ∧
    ‖(∑' m : ℕ, TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction m *
        (m : ℂ) ^ (-(τ : ℂ) * I) * (Real.exp (-(m : ℝ) / Y) : ℂ)) -
      (if χ = 1 then (rayClassResidue K 𝔪 : ℂ) * (Y : ℂ) ^ (1 - (τ : ℂ) * I) *
        Complex.Gamma (1 - (τ : ℂ) * I) else 0)‖ ≤
      C_mel * (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 5 *
      (|τ| + 3) ^ (Module.finrank ℚ K) * Y ^ (1 / 2 : ℝ) := by
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  obtain ⟨hn1, hnn_le_Q, hQpos⟩ := Q_bounds 𝔪
  have hpow1_le : (18 * Real.exp C₁) ^ n ≤ Ce1 * (Q : ℝ) :=
    base_pow_finrank_le_const_mul_Q 𝔪 (by positivity) hCe1 hCe1_le
  set ψ := PrimitiveRayClassCharacter.of χ
  have hconv := hecke_strip_convexity_of_tate hspec hC₁ hdir_bdd
  let L_m : ℂ → ℂ := fun s ↦ lFunction d s * ψ.character.eulerCorrection 𝔪 s
  let f_tw : ℕ → ℂ := fun m ↦
    TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction m *
      (m : ℂ) ^ (-(τ : ℂ) * I)
  have hf0 : f_tw 0 = 0 := by simp [f_tw]
  have hL_tw (s : ℂ) (hs : 1 < s.re) :
      LSeriesSummable f_tw s ∧ LSeries f_tw s = L_m (s + (τ : ℂ) * I) := by
    have hs1 : LSeriesSummable
        (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction)
        (s + (τ : ℂ) * I) :=
      TauCeti.LSeriesSummable_normCoeff K
        (TauCeti.summable_idealTerm_of_unitary_of_one_lt_re χ.toUnitaryIdealWeight
          (by simpa using hs))
    have hterm_eq (m : ℕ) :
        LSeries.term f_tw s m =
          LSeries.term (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction)
            (s + (τ : ℂ) * I) m := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm]
        dsimp only [f_tw]
        rw [Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr hm), neg_mul, Complex.cpow_neg]
        field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hm))]
    refine ⟨hs1.congr fun m ↦ (hterm_eq m).symm, ?_⟩
    rw [LSeries, show ∑' m, LSeries.term f_tw s m =
        LSeries (TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction)
          (s + (τ : ℂ) * I) from tsum_congr hterm_eq]
    exact (lFunction_mul_eulerCorrection_eq_LSeries χ hspec (by simpa using hs)).symm
  have hhs := hasSum_smooth_mellin hf0 (hL_tw 2 (by norm_num)).1 hY
  refine ⟨hhs.summable, ?_⟩
  rw [hhs.tsum_eq]
  let Φ : ℂ → ℂ := fun s ↦ (Y : ℂ) ^ s * Complex.Gamma s * L_m (s + (τ : ℂ) * I)
  have hΦ2 : (∫ t : ℝ, (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
      Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) * LSeries f_tw ((2 : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, Φ ((2 : ℂ) + (t : ℂ) * I) :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only [Φ]; rw [(hL_tw _ (by simp)).2])
  rw [hΦ2]
  set R : ℂ := if χ = 1 then (rayClassResidue K 𝔪 : ℂ) * (Y : ℂ) ^ (1 - (τ : ℂ) * I) *
      Complex.Gamma (1 - (τ : ℂ) * I) else 0
  set s₀ : ℂ := 1 - (τ : ℂ) * I
  have hLm_bd (σ t : ℝ) (hlo : 1 / 2 ≤ σ) (havoid : σ = 1 / 2 ∨ 1 ≤ |t + τ|) :
      ‖L_m (((σ : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I)‖ ≤
        7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|τ| + 3) ^ n * (|t| + 5) ^ n := by
    set z : ℂ := ((σ : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I
    have hz_re : z.re = σ := by simp [z]
    have hz_im : z.im = t + τ := by simp [z]
    dsimp only [L_m]; rw [norm_mul]
    have h1 := hconv.2.2 z (by rw [hz_re]; exact hlo) (by rw [hz_re, hz_im]; exact havoid)
    rw [hz_im] at h1
    have h2 := norm_eulerCorrection_le_absNorm χ (by rw [hz_re]; exact hlo)
    have htri : |t + τ| + 5 ≤ (|τ| + 3) * (|t| + 5) := by
      have := abs_add_le t τ; nlinarith [abs_nonneg t, abs_nonneg τ]
    have hpow : (|t + τ| + 5) ^ n ≤ (|τ| + 3) ^ n * (|t| + 5) ^ n := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri n
    calc ‖lFunction d z‖ * ‖ψ.character.eulerCorrection 𝔪 z‖
        ≤ (7 * ((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (3 * Real.exp C₁) ^ n *
              (|t + τ| + 5) ^ n) * (Ideal.absNorm 𝔪.finitePart : ℝ) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 7 * (((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) * (Ideal.absNorm 𝔪.finitePart : ℝ)) *
            (3 * Real.exp C₁) ^ n * (|t + τ| + 5) ^ n := by ring
      _ ≤ 7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * ((|τ| + 3) ^ n * (|t| + 5) ^ n) := by
          gcongr; exact cond_mul_absNorm_le_Q_sq χ hspec
      _ = 7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|τ| + 3) ^ n * (|t| + 5) ^ n := by ring
  have hex_Ψ : ∃ Ψ : ℂ → ℂ, DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Icc (1 / 2) 2) ∧
      ∀ s : ℂ, 1 / 2 ≤ s.re → s.re ≤ 2 → s ≠ s₀ → Ψ s = Φ s - R * ((s - s₀)⁻¹ - (s + 2)⁻¹) := by
    have hY_diff :
        DifferentiableOn ℂ (fun s : ℂ ↦ (Y : ℂ) ^ s) (Complex.re ⁻¹' Icc (1 / 2) 2) :=
      fun s _ ↦ (differentiableAt_id.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))).differentiableWithinAt
    have hG_diff : DifferentiableOn ℂ Complex.Gamma (Complex.re ⁻¹' Icc (1 / 2) 2) := fun s hs ↦
      (Complex.differentiableAt_Gamma s fun k hk ↦ by
        have := congrArg Complex.re hk; simp at this
        linarith [hs.1, Nat.cast_nonneg (α := ℝ) k]).differentiableWithinAt
    have h2_diff : DifferentiableOn ℂ (fun s : ℂ ↦ (s + 2)⁻¹) (Complex.re ⁻¹' Icc (1 / 2) 2) :=
      fun s hs ↦ ((differentiableAt_id.add_const 2).inv fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [hs.1]).differentiableWithinAt
    by_cases hχ1 : χ = 1
    · subst hχ1
      have hψ1 : ψ.character = 1 := by simp [ψ, PrimitiveRayClassCharacter.of_one]
      obtain ⟨H, hH_diff, hH_eq⟩ := hconv.2.1 hψ1
      let A_fn : ℂ → ℂ := fun s ↦
        (Y : ℂ) ^ s * Complex.Gamma s * ψ.character.eulerCorrection 𝔪 (s + (τ : ℂ) * I)
      have hA_diff : DifferentiableOn ℂ A_fn (Complex.re ⁻¹' Icc (1 / 2) 2) :=
        (hY_diff.mul hG_diff).mul
          (((ψ.character.differentiable_eulerCorrection 𝔪).comp
            (differentiable_id.add_const _)).differentiableOn)
      have hR_eq : R = (NumberField.dedekindZeta_residue K : ℂ) * A_fn s₀ := by
        dsimp only [R, A_fn, s₀]
        simp only [ite_true]
        rw [show 1 - (τ : ℂ) * I + (τ : ℂ) * I = 1 by ring,
          show ψ = 1 from PrimitiveRayClassCharacter.of_one,
          PrimitiveRayClassCharacter.character_one, eulerCorrection_one_real 𝔪,
          rayClassResidue_def]
        push_cast; ring
      let Ψ : ℂ → ℂ := fun s ↦
        A_fn s * H (s + (τ : ℂ) * I) +
        (NumberField.dedekindZeta_residue K : ℂ) * dslope A_fn s₀ s + R * (s + 2)⁻¹
      have hΨ_diff : DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Icc (1 / 2) 2) := by
        refine ((hA_diff.mul
          ((hH_diff.comp (differentiable_id.add_const _)).differentiableOn)).add
          (DifferentiableOn.const_mul ?_ _)).add (h2_diff.const_mul _)
        have hmem : Complex.re ⁻¹' Ioo (1 / 4 : ℝ) 3 ∈ 𝓝 s₀ :=
          (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by simp [s₀]; norm_num)
        have hA_open : DifferentiableOn ℂ A_fn (Complex.re ⁻¹' Ioo (1 / 4 : ℝ) 3) := fun s hs ↦
          (((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))).mul
            (Complex.differentiableAt_Gamma s fun k hk ↦ by
              have := congrArg Complex.re hk; simp at this
              linarith [hs.1, Nat.cast_nonneg (α := ℝ) k])).mul
            (((ψ.character.differentiable_eulerCorrection 𝔪).comp
              (differentiable_id.add_const _)) s)).differentiableWithinAt
        exact ((Complex.differentiableOn_dslope hmem).mpr hA_open).mono fun s hs ↦
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
      refine ⟨Ψ, hΨ_diff, fun s _ _ hsne ↦ ?_⟩
      have hst : s + (τ : ℂ) * I ≠ 1 := fun h ↦ hsne (by dsimp only [s₀]; linear_combination h)
      have hsub : s + (τ : ℂ) * I - 1 = s - s₀ := by dsimp only [s₀]; ring
      dsimp only [Ψ, Φ, L_m]
      rw [hH_eq _ hst, hsub, dslope_of_ne _ hsne, slope_def_field, hR_eq]
      dsimp only [A_fn]; field_simp [sub_ne_zero.mpr hsne]; ring
    · refine ⟨Φ, ?_, fun s _ _ _ ↦ by
        rw [show R = 0 by simp only [R, hχ1, ite_false]]; ring⟩
      have hψ1 : ψ.character ≠ 1 := fun h ↦ hχ1 (by
        rw [← PrimitiveRayClassCharacter.induced_character_of χ, h, map_one])
      have hLm_diff : Differentiable ℂ L_m :=
        (hspec.2.2.2.2.2.2.2.2.2.2.2.1 hψ1).mul (ψ.character.differentiable_eulerCorrection 𝔪)
      exact (hY_diff.mul hG_diff).mul
        ((hLm_diff.comp (differentiable_id.add_const _)).differentiableOn)
  obtain ⟨Ψ, hΨ_diff, hΨ_eq⟩ := hex_Ψ
  have hshift := vertical_contour_shift_simple_pole (Φ := Φ) (Ψ := Ψ) (a := 1 / 2) (b := 2)
    (s₀ := s₀) (R := R) (by norm_num) (by simp [s₀]; norm_num) (by simp [s₀])
    (by norm_num) hΨ_diff hΨ_eq ?_
  · simp only [Complex.ofReal_ofNat] at hshift
    rw [hshift.2.2, add_sub_cancel_left]
    have hnb := norm_mellin_vertical_bound (σ := 1 / 2) (Y := Y)
      (G := fun s ↦ L_m (s + (τ : ℂ) * I))
      (B := 7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|τ| + 3) ^ n) (m := n)
      hY (by positivity) (by norm_num) (by norm_num) (by norm_num) hshift.2.1
      (fun t ↦ hLm_bd (1 / 2) t le_rfl (Or.inl rfl))
    have hfac := factorial_add_three_le n hn1
    have h63 : 6 ^ n * (3 * Real.exp C₁) ^ n = (18 * Real.exp C₁) ^ n := by
      rw [← mul_pow]; ring_nf
    refine hnb.trans ?_
    calc 32 * 6 ^ n * ((n + 3).factorial : ℝ) *
          (7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|τ| + 3) ^ n) * Y ^ (1 / 2 : ℝ)
        = 32 * 7 * ((n + 3).factorial : ℝ) * (6 ^ n * (3 * Real.exp C₁) ^ n) *
            (Q : ℝ) ^ 2 * (|τ| + 3) ^ n * Y ^ (1 / 2 : ℝ) := by ring
      _ ≤ 32 * 7 * (96 * ((n ^ n : ℕ) : ℝ) ^ 2) * (Ce1 * (Q : ℝ)) *
            (Q : ℝ) ^ 2 * (|τ| + 3) ^ n * Y ^ (1 / 2 : ℝ) := by rw [h63]; gcongr
      _ ≤ 32 * 7 * (96 * (Q : ℝ) ^ 2) * (Ce1 * (Q : ℝ)) *
            (Q : ℝ) ^ 2 * (|τ| + 3) ^ n * Y ^ (1 / 2 : ℝ) := by gcongr
      _ = (32 * 96 * 7 * Ce1) * (Q : ℝ) ^ 5 * (|τ| + 3) ^ n * Y ^ (1 / 2 : ℝ) := by ring
      _ ≤ C_mel * (Q : ℝ) ^ 5 * (|τ| + 3) ^ n * Y ^ (1 / 2 : ℝ) := by gcongr
  · set M_bd : ℝ := max (Y ^ (1 / 2 : ℝ)) (Y ^ (2 : ℝ)) *
      (7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|τ| + 3) ^ n) *
      (2 * 6 ^ n * ((n + 3).factorial : ℝ))
    refine ⟨M_bd, |τ| + 2, by positivity, by simp [s₀], fun σ t hσ ht ↦ ?_⟩
    have ht1 : 1 ≤ |t| := by linarith [abs_nonneg τ]
    have httau : 1 ≤ |t + τ| := by
      have htri := abs_sub_abs_le_abs_sub t (-τ)
      rw [sub_neg_eq_add, abs_neg] at htri; linarith
    dsimp only [Φ]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY,
      show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp, div_eq_mul_inv]
    have hY_le : Y ^ σ ≤ max (Y ^ (1 / 2 : ℝ)) (Y ^ (2 : ℝ)) := rpow_le_max_endpoints hY hσ
    have hL := hLm_bd σ t hσ.1 (Or.inr httau)
    have hG := norm_Gamma_mul_pow_le_of_one_le_abs (by linarith [hσ.1]) hσ.2 ht1 n
    calc Y ^ σ * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ *
          ‖L_m (((σ : ℂ) + (t : ℂ) * I) + (τ : ℂ) * I)‖
        ≤ max (Y ^ (1 / 2 : ℝ)) (Y ^ (2 : ℝ)) *
            (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ *
              (7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|τ| + 3) ^ n * (|t| + 5) ^ n)) := by
          rw [mul_assoc]; exact mul_le_mul hY_le
            (mul_le_mul_of_nonneg_left hL (norm_nonneg _)) (by positivity) (by positivity)
      _ = max (Y ^ (1 / 2 : ℝ)) (Y ^ (2 : ℝ)) *
            (7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|τ| + 3) ^ n) *
            (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ n) := by ring
      _ ≤ max (Y ^ (1 / 2 : ℝ)) (Y ^ (2 : ℝ)) *
            (7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|τ| + 3) ^ n) *
            (2 * 6 ^ n * ((n + 3).factorial : ℝ) * (1 + t ^ 2)⁻¹) := by gcongr
      _ = M_bd * (1 + t ^ 2)⁻¹ := by dsimp only [M_bd]; ring

private lemma hecke_mellin_part2 {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {C₁ Ce2 C_mel : ℝ} (hC₁ : 0 < C₁) (hCe2 : 0 < Ce2)
    (hC_ge : 32 * 480 * 49 * Ce2 ≤ C_mel)
    (hCe2_le : ∀ n : ℕ, 1 ≤ n →
      Real.exp (Real.log (324 * (Real.exp C₁) ^ 2) * (n : ℝ)) ≤ Ce2 * ((n ^ n : ℕ) : ℝ))
    (hdir_bdd : ∀ (w : TauCeti.UnitaryIdealWeight K) {s : ℂ}, 3 / 2 ≤ s.re →
      ‖LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s‖ ≤
        Real.exp (C₁ * (Module.finrank ℚ K : ℝ)))
    {dζ : AnalyticLFunctionData} (hspecζ : HeckeTateSpecM K 1 dζ)
    (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (hχ₁ : χ₁ ≠ 1) (hreal : χ₁ ^ 2 = 1)
    {d₁ : AnalyticLFunctionData}
    (hspec₁ : HeckeTateSpecM K (PrimitiveRayClassCharacter.of χ₁) d₁) :
    0 ≤ deuringResidue K χ₁ ∧
    ∀ (Y : ℝ), 0 < Y →
      Summable (fun m : ℕ ↦ TauCeti.normCoeff K (deuringIdealFn χ₁) m *
          (Real.exp (-(m : ℝ) / Y) : ℂ)) ∧
      ‖(∑' m : ℕ, TauCeti.normCoeff K (deuringIdealFn χ₁) m *
          (Real.exp (-(m : ℝ) / Y) : ℂ)) -
        (deuringResidue K χ₁ : ℂ) * (Y : ℂ)‖ ≤
        C_mel * (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 9 * Y ^ (1 / 2 : ℝ) := by
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  obtain ⟨hn1, hnn_le_Q, hQpos⟩ := Q_bounds 𝔪
  have hpow2_le : (324 * (Real.exp C₁) ^ 2) ^ n ≤ Ce2 * (Q : ℝ) :=
    base_pow_finrank_le_const_mul_Q 𝔪 (by positivity) hCe2 hCe2_le
  have hconvζ := hecke_strip_convexity_of_tate hspecζ hC₁ hdir_bdd
  obtain ⟨Hζ, hHζ_diff, hHζ_eq⟩ := hconvζ.2.1 rfl
  set ψ₁ := PrimitiveRayClassCharacter.of χ₁
  have hψ₁ : ψ₁.character ≠ 1 := fun h ↦ hχ₁ (by
    rw [← PrimitiveRayClassCharacter.induced_character_of χ₁, h, map_one])
  have hconv₁ := hecke_strip_convexity_of_tate hspec₁ hC₁ hdir_bdd
  have h1rn := realChar_lFunction_at_one_real_nonneg hχ₁ hreal hspec₁
  have hres_nn : 0 ≤ deuringResidue K χ₁ := by
    rw [deuringResidue_def, ← hconv₁.1]
    exact mul_nonneg (NumberField.dedekindZeta_residue_pos K).le h1rn.2
  have hres_eq : (deuringResidue K χ₁ : ℂ) =
      (NumberField.dedekindZeta_residue K : ℂ) *
        (lFunction d₁ 1 * ψ₁.character.eulerCorrection 𝔪 1) := by
    rw [deuringResidue_def, ← hconv₁.1, Complex.ofReal_mul]
    congr 1; exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using h1rn.1.symm)
  refine ⟨hres_nn, fun Y hY ↦ ?_⟩
  let L₁ : ℂ → ℂ := fun s ↦ lFunction d₁ s * ψ₁.character.eulerCorrection 𝔪 s
  have hL₁_diff : Differentiable ℂ L₁ :=
    (hspec₁.2.2.2.2.2.2.2.2.2.2.2.1 hψ₁).mul (ψ₁.character.differentiable_eulerCorrection 𝔪)
  have hL₁_dir (s : ℂ) (hs : 1 < s.re) :
      L₁ s = LSeries
        (TauCeti.normCoeff K χ₁.toUnitaryIdealWeight.toIdealArithmeticFunction) s :=
    lFunction_mul_eulerCorrection_eq_LSeries χ₁ hspec₁ hs
  have hhs := hasSum_smooth_mellin (by simp) (deuring_LSeries_eq χ₁ (by norm_num)).1 hY
  refine ⟨hhs.summable, ?_⟩
  rw [hhs.tsum_eq]
  let Φ : ℂ → ℂ := fun s ↦ (Y : ℂ) ^ s * Complex.Gamma s * (lFunction dζ s * L₁ s)
  have hΦ2 : (∫ t : ℝ, (Y : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
      Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) *
      LSeries (TauCeti.normCoeff K (deuringIdealFn χ₁)) ((2 : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, Φ ((2 : ℂ) + (t : ℂ) * I) :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only [Φ]
      rw [(deuring_LSeries_eq χ₁ (by simp)).2, dedekindZeta_eq_dir_of_spec hspecζ (by simp),
        hL₁_dir _ (by simp)])
  rw [hΦ2]
  let A_fn : ℂ → ℂ := fun s ↦ (Y : ℂ) ^ s * Complex.Gamma s * L₁ s
  set R : ℂ := (deuringResidue K χ₁ : ℂ) * (Y : ℂ)
  have hR_eq : R = (NumberField.dedekindZeta_residue K : ℂ) * A_fn 1 := by
    dsimp only [R, A_fn, L₁]
    rw [Complex.cpow_one, Complex.Gamma_one, mul_one, hres_eq]; ring
  let Ψ : ℂ → ℂ := fun s ↦
    A_fn s * Hζ s + (NumberField.dedekindZeta_residue K : ℂ) * dslope A_fn 1 s + R * (s + 2)⁻¹
  have hA_open : DifferentiableOn ℂ A_fn (Complex.re ⁻¹' Ioo (1 / 4 : ℝ) 3) := fun s hs ↦
    (((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hY.ne'))).mul
      (Complex.differentiableAt_Gamma s fun k hk ↦ by
        have := congrArg Complex.re hk; simp at this
        linarith [hs.1, Nat.cast_nonneg (α := ℝ) k])).mul
      (hL₁_diff s)).differentiableWithinAt
  have h2_diff : DifferentiableOn ℂ (fun s : ℂ ↦ (s + 2)⁻¹) (Complex.re ⁻¹' Icc (1 / 2) 2) :=
    fun s hs ↦ ((differentiableAt_id.add_const 2).inv fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith [hs.1]).differentiableWithinAt
  have hΨ_diff : DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Icc (1 / 2) 2) := by
    have hsub : Complex.re ⁻¹' Icc (1 / 2 : ℝ) 2 ⊆ Complex.re ⁻¹' Ioo (1 / 4 : ℝ) 3 :=
      fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmem : Complex.re ⁻¹' Ioo (1 / 4 : ℝ) 3 ∈ 𝓝 (1 : ℂ) :=
      (isOpen_Ioo.preimage Complex.continuous_re).mem_nhds (by norm_num)
    exact (((hA_open.mono hsub).mul hHζ_diff.differentiableOn).add
      ((((Complex.differentiableOn_dslope hmem).mpr hA_open).mono hsub).const_mul _)).add
      (h2_diff.const_mul _)
  have hΨ_eq (s : ℂ) (_ : 1 / 2 ≤ s.re) (_ : s.re ≤ 2) (hs1 : s ≠ 1) :
      Ψ s = Φ s - R * ((s - 1)⁻¹ - (s + 2)⁻¹) := by
    dsimp only [Ψ, Φ]
    rw [hHζ_eq s hs1, dslope_of_ne _ hs1, slope_def_field, hR_eq]
    dsimp only [A_fn]; field_simp [sub_ne_zero.mpr hs1]; ring
  have hD_bd (z : ℂ) (hlo : 1 / 2 ≤ z.re) (havoid : z.re = 1 / 2 ∨ 1 ≤ |z.im|) :
      ‖lFunction dζ z * L₁ z‖ ≤
        49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n * (|z.im| + 5) ^ (2 * n) :=
    deuring_product_convexity_bound hC₁ hdir_bdd hspecζ χ₁ hspec₁ hlo havoid
  have hshift := vertical_contour_shift_simple_pole (Φ := Φ) (Ψ := Ψ) (a := 1 / 2) (b := 2)
    (s₀ := 1) (R := R) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hΨ_diff hΨ_eq ?_
  · simp only [Complex.ofReal_ofNat] at hshift
    rw [hshift.2.2, add_sub_cancel_left]
    have hnb := norm_mellin_vertical_bound (σ := 1 / 2) (Y := Y)
      (G := fun s ↦ lFunction dζ s * L₁ s)
      (B := 49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n) (m := 2 * n)
      hY (by positivity) (by norm_num) (by norm_num) (by norm_num) hshift.2.1
      (fun t ↦ by
        simpa using hD_bd ((((1 / 2 : ℝ) : ℂ)) + (t : ℂ) * I) (by simp) (Or.inl (by simp)))
    have hfac := factorial_two_mul_add_three_le n hn1
    have h69 : 6 ^ (2 * n) * (9 * (Real.exp C₁) ^ 2) ^ n = (324 * (Real.exp C₁) ^ 2) ^ n := by
      rw [pow_mul, ← mul_pow]; congr 1; ring
    refine hnb.trans ?_
    calc 32 * 6 ^ (2 * n) * ((2 * n + 3).factorial : ℝ) *
          (49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n) * Y ^ (1 / 2 : ℝ)
        = 32 * 49 * ((2 * n + 3).factorial : ℝ) *
            (6 ^ (2 * n) * (9 * (Real.exp C₁) ^ 2) ^ n) * (Q : ℝ) ^ 4 * Y ^ (1 / 2 : ℝ) := by ring
      _ ≤ 32 * 49 * (480 * ((n ^ n : ℕ) : ℝ) ^ 4) * (Ce2 * (Q : ℝ)) *
            (Q : ℝ) ^ 4 * Y ^ (1 / 2 : ℝ) := by rw [h69]; gcongr
      _ ≤ 32 * 49 * (480 * (Q : ℝ) ^ 4) * (Ce2 * (Q : ℝ)) *
            (Q : ℝ) ^ 4 * Y ^ (1 / 2 : ℝ) := by gcongr
      _ = (32 * 480 * 49 * Ce2) * (Q : ℝ) ^ 9 * Y ^ (1 / 2 : ℝ) := by ring
      _ ≤ C_mel * (Q : ℝ) ^ 9 * Y ^ (1 / 2 : ℝ) := by gcongr
  · set M_bd : ℝ := max (Y ^ (1 / 2 : ℝ)) (Y ^ (2 : ℝ)) *
      (49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n) *
      (2 * 6 ^ (2 * n) * ((2 * n + 3).factorial : ℝ))
    refine ⟨M_bd, 2, by positivity, by simp, fun σ t hσ ht ↦ ?_⟩
    dsimp only [Φ]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hY,
      show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp, div_eq_mul_inv]
    have hY_le : Y ^ σ ≤ max (Y ^ (1 / 2 : ℝ)) (Y ^ (2 : ℝ)) := rpow_le_max_endpoints hY hσ
    have hD := hD_bd ((σ : ℂ) + (t : ℂ) * I) (by simpa using hσ.1) (Or.inr (by simp; linarith))
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at hD
    have hG := norm_Gamma_mul_pow_le_of_one_le_abs (by linarith [hσ.1]) hσ.2 (by linarith) (2 * n)
    calc Y ^ σ * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ *
          ‖lFunction dζ ((σ : ℂ) + (t : ℂ) * I) * L₁ ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ max (Y ^ (1 / 2 : ℝ)) (Y ^ (2 : ℝ)) *
            (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ *
              (49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n * (|t| + 5) ^ (2 * n))) := by
          rw [mul_assoc]; exact mul_le_mul hY_le
            (mul_le_mul_of_nonneg_left hD (norm_nonneg _)) (by positivity) (by positivity)
      _ = max (Y ^ (1 / 2 : ℝ)) (Y ^ (2 : ℝ)) *
            (49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n) *
            (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ (2 * n)) := by ring
      _ ≤ max (Y ^ (1 / 2 : ℝ)) (Y ^ (2 : ℝ)) *
            (49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n) *
            (2 * 6 ^ (2 * n) * ((2 * n + 3).factorial : ℝ) * (1 + t ^ 2)⁻¹) := by gcongr
      _ = M_bd * (1 + t ^ 2)⁻¹ := by dsimp only [M_bd]; ring

private lemma hecke_mellin_part3 {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {C₁ Ce1 C_mel : ℝ} (hC₁ : 0 < C₁) (hCe1 : 0 < Ce1)
    (hC_ge : 32 * 96 * 7 * Ce1 ≤ C_mel)
    (hCe1_le : ∀ n : ℕ, 1 ≤ n → Real.exp (Real.log (18 * Real.exp C₁) * (n : ℝ)) ≤
      Ce1 * ((n ^ n : ℕ) : ℝ))
    (hdir_bdd : ∀ (w : TauCeti.UnitaryIdealWeight K) {s : ℂ}, 3 / 2 ≤ s.re →
      ‖LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s‖ ≤
        Real.exp (C₁ * (Module.finrank ℚ K : ℝ)))
    {dζ : AnalyticLFunctionData} (hspecζ : HeckeTateSpecM K 1 dζ)
    (β₁ X : ℝ) (hβlo : 3 / 4 < β₁) (hβhi : β₁ < 1) (hX : 0 < X)
    (hzero : dedekindZetaC K (β₁ : ℂ) = 0) :
    Summable (fun m : ℕ ↦ TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m *
        (((m : ℝ) ^ (-β₁) : ℝ) : ℂ) * (Real.exp (-(m : ℝ) / X) : ℂ)) ∧
    ‖(∑' m : ℕ, TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m *
        (((m : ℝ) ^ (-β₁) : ℝ) : ℂ) * (Real.exp (-(m : ℝ) / X) : ℂ)) -
      (NumberField.dedekindZeta_residue K : ℂ) * Complex.Gamma (1 - (β₁ : ℂ)) *
        (X : ℂ) ^ (1 - (β₁ : ℂ))‖ ≤
      C_mel * (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 5 * X ^ (1 / 2 - β₁) := by
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  obtain ⟨hn1, hnn_le_Q, hQpos⟩ := Q_bounds 𝔪
  have hpow1_le : (18 * Real.exp C₁) ^ n ≤ Ce1 * (Q : ℝ) :=
    base_pow_finrank_le_const_mul_Q 𝔪 (by positivity) hCe1 hCe1_le
  have hconvζ := hecke_strip_convexity_of_tate hspecζ hC₁ hdir_bdd
  obtain ⟨Hζ, hHζ_diff, hHζ_eq⟩ := hconvζ.2.1 rfl
  have hζ_eq_C : lFunction dζ = dedekindZetaC K := by
    rw [hconvζ.1, heckeLFunctionC_def, dedekindZetaC_def,
      PrimitiveRayClassCharacter.character_one,
      GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
    congr 1; funext s; exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s).symm
  have hζ_cond : ((dζ.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) ≤ (Q : ℝ) ^ 2 :=
    dedekindZeta_cond_le_Q_sq 𝔪 hspecζ
  have hζ_bd (z : ℂ) (hlo : 1 / 2 ≤ z.re) (havoid : z.re = 1 / 2 ∨ 1 ≤ |z.im|) :
      ‖lFunction dζ z‖ ≤ 7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|z.im| + 5) ^ n :=
    (hconvζ.2.2 z hlo havoid).trans (by gcongr)
  let f_sh : ℕ → ℂ := fun m ↦
    TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m * (((m : ℝ) ^ (-β₁) : ℝ) : ℂ)
  have hf0 : f_sh 0 = 0 := by simp [f_sh]
  have hL_sh (s : ℂ) (hs : 1 < s.re) :
      LSeriesSummable f_sh s ∧ LSeries f_sh s = lFunction dζ (s + (β₁ : ℂ)) := by
    have hs1 : LSeriesSummable (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K))
        (s + (β₁ : ℂ)) :=
      (TauCeti.LSeriesSummable_normCoeff_one_iff K).mpr (by simp; linarith)
    have hterm_eq (m : ℕ) :
        LSeries.term f_sh s m =
          LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K))
            (s + (β₁ : ℂ)) m := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm]
        dsimp only [f_sh]
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hmpos.le,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hmpos.ne'),
          Complex.ofReal_neg, Complex.cpow_neg]
        field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hmpos.ne'))]
    refine ⟨hs1.congr fun m ↦ (hterm_eq m).symm, ?_⟩
    rw [LSeries, show ∑' m, LSeries.term f_sh s m =
        LSeries (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) (s + (β₁ : ℂ))
        from tsum_congr hterm_eq, ← TauCeti.dedekindZeta_eq_LSeries_normCoeff_one,
      ← dedekindZeta_eq_dir_of_spec hspecζ (by simp; linarith)]
  have hhs := hasSum_smooth_mellin hf0 (hL_sh 2 (by norm_num)).1 hX
  refine ⟨hhs.summable, ?_⟩
  rw [hhs.tsum_eq]
  set a : ℝ := 1 / 2 - β₁
  set s₀ : ℂ := ((1 - β₁ : ℝ) : ℂ)
  set R : ℂ := (NumberField.dedekindZeta_residue K : ℂ) * Complex.Gamma (1 - (β₁ : ℂ)) *
    (X : ℂ) ^ (1 - (β₁ : ℂ))
  let g_rem : ℂ → ℂ := fun s ↦ (s - s₀)⁻¹ - (s + 2)⁻¹
  let A_fn : ℂ → ℂ := fun s ↦ (X : ℂ) ^ s * Complex.Gamma s
  let Z_sh : ℂ → ℂ := fun s ↦ lFunction dζ (s + (β₁ : ℂ))
  have hZ0 : Z_sh 0 = 0 := by dsimp only [Z_sh]; rw [zero_add, hζ_eq_C]; exact hzero
  let Φ : ℂ → ℂ := fun s ↦
    if s = 0 then (X : ℂ) ^ (0 : ℂ) * Complex.Gamma 1 * dslope Z_sh 0 0
    else (X : ℂ) ^ s * Complex.Gamma s * Z_sh s
  have hΦ_ne0 (s : ℂ) (hs : s ≠ 0) : Φ s = (X : ℂ) ^ s * Complex.Gamma s * Z_sh s := by
    simp only [Φ, hs, ite_false]
  have hΦ2 : (∫ t : ℝ, (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
      Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) * LSeries f_sh ((2 : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, Φ ((2 : ℂ) + (t : ℂ) * I) :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [hΦ_ne0 _ (fun h ↦ by have := congrArg Complex.re h; simp at this),
        (hL_sh _ (by simp)).2])
  rw [hΦ2]
  let Ψ : ℂ → ℂ := fun s ↦
    if s = s₀ then
      A_fn s₀ * Hζ 1 + (NumberField.dedekindZeta_residue K : ℂ) * dslope A_fn s₀ s₀ +
        R * (s₀ + 2)⁻¹
    else Φ s - R * g_rem s
  have hΨ_left_eq (s : ℂ) (hs : s.re < 1 - β₁) :
      Ψ s = (X : ℂ) ^ s * Complex.Gamma (s + 1) * dslope Z_sh 0 s - R * g_rem s := by
    have hne_s₀ : s ≠ s₀ := fun h ↦ by rw [h] at hs; simp [s₀] at hs
    rw [show Ψ s = Φ s - R * g_rem s by simp only [Ψ, hne_s₀, ite_false]]
    congr 1
    by_cases hs0 : s = 0
    · subst hs0; simp [Φ]
    · rw [hΦ_ne0 s hs0, Complex.Gamma_add_one s hs0, dslope_of_ne _ hs0, slope_def_field,
        hZ0, sub_zero, sub_zero]
      field_simp [hs0]
  have hΨ_right_eq (s : ℂ) (hs : 0 < s.re) :
      Ψ s = A_fn s * Hζ (s + (β₁ : ℂ)) +
        (NumberField.dedekindZeta_residue K : ℂ) * dslope A_fn s₀ s + R * (s + 2)⁻¹ := by
    have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs; simp at hs
    by_cases hss₀ : s = s₀
    · subst hss₀
      simp only [Ψ, ite_true, s₀, Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel]
    · rw [show Ψ s = Φ s - R * g_rem s by simp only [Ψ, hss₀, ite_false], hΦ_ne0 s hs0]
      have hsβ1 : s + (β₁ : ℂ) ≠ 1 := fun h ↦ hss₀ (by
        dsimp only [s₀]; push_cast; linear_combination h)
      have hsub : s + (β₁ : ℂ) - 1 = s - s₀ := by dsimp only [s₀]; push_cast; ring
      have hR_eq : R = (NumberField.dedekindZeta_residue K : ℂ) * A_fn s₀ := by
        dsimp only [R, A_fn, s₀]; push_cast; ring
      dsimp only [Z_sh, g_rem]
      rw [hHζ_eq _ hsβ1, hsub, dslope_of_ne _ hss₀, slope_def_field, hR_eq]
      dsimp only [A_fn]; field_simp [sub_ne_zero.mpr hss₀]; ring
  have hΨ_diff : DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Icc a 2) := by
    have hU1_open : IsOpen (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) :=
      isOpen_Ioo.preimage Complex.continuous_re
    have hU2_open : IsOpen (Complex.re ⁻¹' Ioo (0 : ℝ) 3) :=
      isOpen_Ioo.preimage Complex.continuous_re
    have hZ_diff0 : DifferentiableOn ℂ Z_sh (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) :=
      fun s hs ↦ ((hspecζ.2.2.2.2.2.2.2.2.2.2.2.2 rfl (s + (β₁ : ℂ)) fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [hs.2]).differentiableAt.comp s
        (differentiableAt_id.add_const _)).differentiableWithinAt
    have hX_diff1 : DifferentiableOn ℂ (fun s : ℂ ↦ (X : ℂ) ^ s)
        (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) := fun s _ ↦
      (differentiableAt_id.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))).differentiableWithinAt
    have hG1_diff : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.Gamma (s + 1))
        (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) := fun s hs ↦
      ((Complex.differentiableAt_Gamma (s + 1) fun k hk ↦ by
        have := congrArg Complex.re hk; simp at this
        linarith [hs.1, Nat.cast_nonneg (α := ℝ) k]).comp s
          (differentiableAt_id.add_const 1)).differentiableWithinAt
    have hg1_diff : DifferentiableOn ℂ g_rem (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) := by
      have ha_d : DifferentiableOn ℂ (fun s : ℂ ↦ (s - s₀)⁻¹)
          (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) := fun s hs ↦
        ((differentiableAt_id.sub_const s₀).inv fun h ↦ by
          have := congrArg Complex.re h; simp [s₀] at this; linarith [hs.2]).differentiableWithinAt
      have hb_d : DifferentiableOn ℂ (fun s : ℂ ↦ (s + 2)⁻¹)
          (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) := fun s hs ↦
        ((differentiableAt_id.add_const 2).inv fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hs.1]).differentiableWithinAt
      exact ha_d.sub hb_d
    have hΨ1_diff : DifferentiableOn ℂ
        (fun s ↦ (X : ℂ) ^ s * Complex.Gamma (s + 1) * dslope Z_sh 0 s - R * g_rem s)
        (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) := by
      have h0mem : Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁) ∈ 𝓝 (0 : ℂ) :=
        hU1_open.mem_nhds (by simp; constructor <;> linarith)
      exact ((hX_diff1.mul hG1_diff).mul
        ((Complex.differentiableOn_dslope h0mem).mpr hZ_diff0)).sub (hg1_diff.const_mul R)
    have hA_diff2 : DifferentiableOn ℂ A_fn (Complex.re ⁻¹' Ioo (0 : ℝ) 3) := fun s hs ↦
      ((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))).mul
        (Complex.differentiableAt_Gamma s fun k hk ↦ by
          have := congrArg Complex.re hk; simp at this
          linarith [hs.1, Nat.cast_nonneg (α := ℝ) k])).differentiableWithinAt
    have h2_diff2 : DifferentiableOn ℂ (fun s : ℂ ↦ (s + 2)⁻¹)
        (Complex.re ⁻¹' Ioo (0 : ℝ) 3) := fun s hs ↦
      ((differentiableAt_id.add_const 2).inv fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [hs.1]).differentiableWithinAt
    have hΨ2_diff : DifferentiableOn ℂ
        (fun s ↦ A_fn s * Hζ (s + (β₁ : ℂ)) +
          (NumberField.dedekindZeta_residue K : ℂ) * dslope A_fn s₀ s + R * (s + 2)⁻¹)
        (Complex.re ⁻¹' Ioo (0 : ℝ) 3) := by
      have hs₀mem : Complex.re ⁻¹' Ioo (0 : ℝ) 3 ∈ 𝓝 s₀ :=
        hU2_open.mem_nhds (by simp [s₀]; constructor <;> linarith)
      exact ((hA_diff2.mul
        ((hHζ_diff.comp (differentiable_id.add_const _)).differentiableOn)).add
        (((Complex.differentiableOn_dslope hs₀mem).mpr hA_diff2).const_mul _)).add
        (h2_diff2.const_mul R)
    intro s hs
    rcases lt_or_ge s.re (1 - β₁) with hlt | hge
    · have hsU1 : s ∈ Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁) :=
        ⟨by dsimp only [a] at hs; linarith [hs.1], hlt⟩
      exact ((hΨ1_diff.differentiableAt (hU1_open.mem_nhds hsU1)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU1_open.mem_nhds hsU1)
          fun z hz ↦ hΨ_left_eq z hz.2)).differentiableWithinAt
    · have hsU2 : s ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 3 := ⟨by linarith, by linarith [hs.2]⟩
      exact ((hΨ2_diff.differentiableAt (hU2_open.mem_nhds hsU2)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU2_open.mem_nhds hsU2)
          fun z hz ↦ hΨ_right_eq z hz.1)).differentiableWithinAt
  have hshift := vertical_contour_shift_simple_pole (Φ := Φ) (Ψ := Ψ) (a := a) (b := 2)
    (s₀ := s₀) (R := R) (by dsimp only [a]; linarith) (by dsimp only [a, s₀]; simp; linarith)
    (by simp [s₀]; linarith) (by dsimp only [a]; linarith) hΨ_diff
    (fun s _ _ hsne ↦ by simp only [Ψ, g_rem, hsne, ite_false]) ?_
  · simp only [Complex.ofReal_ofNat] at hshift
    rw [hshift.2.2, add_sub_cancel_left]
    have ha_ne0 (t : ℝ) : (a : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [a] at this; linarith
    have hΦa_eq : (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I)) =
        (fun t : ℝ ↦ (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) *
          Complex.Gamma ((a : ℂ) + (t : ℂ) * I) * Z_sh ((a : ℂ) + (t : ℂ) * I)) :=
      funext fun t ↦ hΦ_ne0 _ (ha_ne0 t)
    have hint_a : Integrable fun t : ℝ ↦ (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) *
        Complex.Gamma ((a : ℂ) + (t : ℂ) * I) * Z_sh ((a : ℂ) + (t : ℂ) * I) :=
      hΦa_eq ▸ hshift.2.1
    rw [hΦa_eq]
    have hnb := norm_mellin_vertical_bound (σ := a) (Y := X)
      (B := 7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n) (m := n) hX (by positivity)
      (by dsimp only [a]; linarith) (by dsimp only [a]; linarith)
      (by dsimp only [a]; rw [abs_of_neg (by linarith)]; linarith)
      hint_a (fun t ↦ by
        dsimp only [Z_sh]
        have h := hζ_bd (((a : ℂ) + (t : ℂ) * I) + (β₁ : ℂ))
          (by simp [a]) (Or.inl (by simp [a]))
        simpa using h)
    have hfac := factorial_add_three_le n hn1
    have h63 : 6 ^ n * (3 * Real.exp C₁) ^ n = (18 * Real.exp C₁) ^ n := by
      rw [← mul_pow]; ring_nf
    refine hnb.trans ?_
    calc 32 * 6 ^ n * ((n + 3).factorial : ℝ) *
          (7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n) * X ^ a
        = 32 * 7 * ((n + 3).factorial : ℝ) * (6 ^ n * (3 * Real.exp C₁) ^ n) *
            (Q : ℝ) ^ 2 * X ^ a := by ring
      _ ≤ 32 * 7 * (96 * ((n ^ n : ℕ) : ℝ) ^ 2) * (Ce1 * (Q : ℝ)) *
            (Q : ℝ) ^ 2 * X ^ a := by rw [h63]; gcongr
      _ ≤ 32 * 7 * (96 * (Q : ℝ) ^ 2) * (Ce1 * (Q : ℝ)) *
            (Q : ℝ) ^ 2 * X ^ a := by gcongr
      _ = (32 * 96 * 7 * Ce1) * (Q : ℝ) ^ 5 * X ^ a := by ring
      _ ≤ C_mel * (Q : ℝ) ^ 5 * X ^ a := by gcongr
  · set M_bd : ℝ := max (X ^ a) (X ^ (2 : ℝ)) *
      (7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n) * (2 * 6 ^ n * ((n + 3).factorial : ℝ))
    refine ⟨M_bd, 2, by positivity, by simp [s₀], fun σ t hσ ht ↦ ?_⟩
    have hne0 : (σ : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
      have him : t = 0 := by
        simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, zero_im] using congrArg Complex.im h
      rw [him, abs_zero] at ht; norm_num at ht
    rw [hΦ_ne0 _ hne0, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
      show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp, div_eq_mul_inv]
    have hX_le : X ^ σ ≤ max (X ^ a) (X ^ (2 : ℝ)) := rpow_le_max_endpoints hX hσ
    have hZ := hζ_bd (((σ : ℂ) + (t : ℂ) * I) + (β₁ : ℂ))
      (by dsimp only [a] at hσ; simp; linarith [hσ.1]) (Or.inr (by simp; linarith))
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at hZ
    have hG := norm_Gamma_mul_pow_le_of_one_le_abs (by dsimp only [a] at hσ; linarith [hσ.1])
      hσ.2 (by linarith) n
    calc X ^ σ * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ *
          ‖Z_sh ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ max (X ^ a) (X ^ (2 : ℝ)) *
            (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ *
              (7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n * (|t| + 5) ^ n)) := by
          rw [mul_assoc]; exact mul_le_mul hX_le
            (mul_le_mul_of_nonneg_left hZ (norm_nonneg _)) (by positivity) (by positivity)
      _ = max (X ^ a) (X ^ (2 : ℝ)) * (7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n) *
            (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ n) := by ring
      _ ≤ max (X ^ a) (X ^ (2 : ℝ)) * (7 * (Q : ℝ) ^ 2 * (3 * Real.exp C₁) ^ n) *
            (2 * 6 ^ n * ((n + 3).factorial : ℝ) * (1 + t ^ 2)⁻¹) := by gcongr
      _ = M_bd * (1 + t ^ 2)⁻¹ := by dsimp only [M_bd]; ring

private lemma hecke_mellin_part4 {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} {C₁ Ce2 C_mel : ℝ} (hC₁ : 0 < C₁) (hCe2 : 0 < Ce2)
    (hC_ge : 32 * 480 * 49 * Ce2 ≤ C_mel)
    (hCe2_le : ∀ n : ℕ, 1 ≤ n →
      Real.exp (Real.log (324 * (Real.exp C₁) ^ 2) * (n : ℝ)) ≤ Ce2 * ((n ^ n : ℕ) : ℝ))
    (hdir_bdd : ∀ (w : TauCeti.UnitaryIdealWeight K) {s : ℂ}, 3 / 2 ≤ s.re →
      ‖LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s‖ ≤
        Real.exp (C₁ * (Module.finrank ℚ K : ℝ)))
    {dζ : AnalyticLFunctionData} (hspecζ : HeckeTateSpecM K 1 dζ)
    (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (hχ₁ : χ₁ ≠ 1) (hreal : χ₁ ^ 2 = 1)
    {d₁ : AnalyticLFunctionData}
    (hspec₁ : HeckeTateSpecM K (PrimitiveRayClassCharacter.of χ₁) d₁)
    (β₁ X : ℝ) (hβlo : 3 / 4 < β₁) (hβhi : β₁ < 1) (hX : 0 < X)
    (hzero : heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0) :
    Summable (fun m : ℕ ↦ TauCeti.normCoeff K (deuringIdealFn χ₁) m *
        (((m : ℝ) ^ (-β₁) : ℝ) : ℂ) * (Real.exp (-(m : ℝ) / X) : ℂ)) ∧
    ‖(∑' m : ℕ, TauCeti.normCoeff K (deuringIdealFn χ₁) m *
        (((m : ℝ) ^ (-β₁) : ℝ) : ℂ) * (Real.exp (-(m : ℝ) / X) : ℂ)) -
      (deuringResidue K χ₁ : ℂ) * Complex.Gamma (1 - (β₁ : ℂ)) *
        (X : ℂ) ^ (1 - (β₁ : ℂ))‖ ≤
      C_mel * (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
        (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 9 * X ^ (1 / 2 - β₁) := by
  set n : ℕ := Module.finrank ℚ K
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  obtain ⟨hn1, hnn_le_Q, hQpos⟩ := Q_bounds 𝔪
  have hpow2_le : (324 * (Real.exp C₁) ^ 2) ^ n ≤ Ce2 * (Q : ℝ) :=
    base_pow_finrank_le_const_mul_Q 𝔪 (by positivity) hCe2 hCe2_le
  have hconvζ := hecke_strip_convexity_of_tate hspecζ hC₁ hdir_bdd
  obtain ⟨Hζ, hHζ_diff, hHζ_eq⟩ := hconvζ.2.1 rfl
  set ψ₁ := PrimitiveRayClassCharacter.of χ₁
  have hψ₁ : ψ₁.character ≠ 1 := fun h ↦ hχ₁ (by
    rw [← PrimitiveRayClassCharacter.induced_character_of χ₁, h, map_one])
  have hconv₁ := hecke_strip_convexity_of_tate hspec₁ hC₁ hdir_bdd
  have h1rn := realChar_lFunction_at_one_real_nonneg hχ₁ hreal hspec₁
  have hres_eq : (deuringResidue K χ₁ : ℂ) =
      (NumberField.dedekindZeta_residue K : ℂ) *
        (lFunction d₁ 1 * ψ₁.character.eulerCorrection 𝔪 1) := by
    rw [deuringResidue_def, ← hconv₁.1, Complex.ofReal_mul]
    congr 1; exact Complex.ext rfl (by simpa only [Complex.ofReal_im] using h1rn.1.symm)
  let L₁ : ℂ → ℂ := fun s ↦ lFunction d₁ s * ψ₁.character.eulerCorrection 𝔪 s
  have hL₁_diff : Differentiable ℂ L₁ :=
    (hspec₁.2.2.2.2.2.2.2.2.2.2.2.1 hψ₁).mul (ψ₁.character.differentiable_eulerCorrection 𝔪)
  have hL₁_dir (s : ℂ) (hs : 1 < s.re) :
      L₁ s = LSeries
        (TauCeti.normCoeff K χ₁.toUnitaryIdealWeight.toIdealArithmeticFunction) s :=
    lFunction_mul_eulerCorrection_eq_LSeries χ₁ hspec₁ hs
  let f_sh : ℕ → ℂ := fun m ↦
    TauCeti.normCoeff K (deuringIdealFn χ₁) m * (((m : ℝ) ^ (-β₁) : ℝ) : ℂ)
  have hf0 : f_sh 0 = 0 := by simp [f_sh]
  have hL_sh (s : ℂ) (hs : 1 < s.re) :
      LSeriesSummable f_sh s ∧
      LSeries f_sh s = lFunction dζ (s + (β₁ : ℂ)) * L₁ (s + (β₁ : ℂ)) := by
    have hs1 := deuring_LSeries_eq χ₁ (s := s + (β₁ : ℂ)) (by simp; linarith)
    have hterm_eq (m : ℕ) :
        LSeries.term f_sh s m =
          LSeries.term (TauCeti.normCoeff K (deuringIdealFn χ₁)) (s + (β₁ : ℂ)) m := by
      rcases eq_or_ne m 0 with rfl | hm
      · simp [LSeries.term]
      · rw [LSeries.term_of_ne_zero hm, LSeries.term_of_ne_zero hm]
        dsimp only [f_sh]
        have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm)
        rw [← Complex.ofReal_natCast, Complex.ofReal_cpow hmpos.le,
          Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hmpos.ne'),
          Complex.ofReal_neg, Complex.cpow_neg]
        field_simp [Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr hmpos.ne'))]
    refine ⟨hs1.1.congr fun m ↦ (hterm_eq m).symm, ?_⟩
    rw [LSeries, show ∑' m, LSeries.term f_sh s m =
        LSeries (TauCeti.normCoeff K (deuringIdealFn χ₁)) (s + (β₁ : ℂ))
        from tsum_congr hterm_eq, hs1.2, ← dedekindZeta_eq_dir_of_spec hspecζ (by simp; linarith),
      ← hL₁_dir _ (by simp; linarith)]
  have hhs := hasSum_smooth_mellin hf0 (hL_sh 2 (by norm_num)).1 hX
  refine ⟨hhs.summable, ?_⟩
  rw [hhs.tsum_eq]
  set a : ℝ := 1 / 2 - β₁
  set s₀ : ℂ := ((1 - β₁ : ℝ) : ℂ)
  set R : ℂ := (deuringResidue K χ₁ : ℂ) * Complex.Gamma (1 - (β₁ : ℂ)) *
    (X : ℂ) ^ (1 - (β₁ : ℂ))
  let g_rem : ℂ → ℂ := fun s ↦ (s - s₀)⁻¹ - (s + 2)⁻¹
  let A_fn : ℂ → ℂ := fun s ↦ (X : ℂ) ^ s * Complex.Gamma s * L₁ (s + (β₁ : ℂ))
  let D_sh : ℂ → ℂ := fun s ↦ lFunction dζ (s + (β₁ : ℂ)) * L₁ (s + (β₁ : ℂ))
  have hD0 : D_sh 0 = 0 := by
    dsimp only [D_sh, L₁]; rw [zero_add, hconv₁.1, hzero, zero_mul, mul_zero]
  let Φ : ℂ → ℂ := fun s ↦
    if s = 0 then (X : ℂ) ^ (0 : ℂ) * Complex.Gamma 1 * dslope D_sh 0 0
    else (X : ℂ) ^ s * Complex.Gamma s * D_sh s
  have hΦ_ne0 (s : ℂ) (hs : s ≠ 0) : Φ s = (X : ℂ) ^ s * Complex.Gamma s * D_sh s := by
    simp only [Φ, hs, ite_false]
  have hΦ2 : (∫ t : ℝ, (X : ℂ) ^ ((2 : ℂ) + (t : ℂ) * I) *
      Complex.Gamma ((2 : ℂ) + (t : ℂ) * I) * LSeries f_sh ((2 : ℂ) + (t : ℂ) * I)) =
      ∫ t : ℝ, Φ ((2 : ℂ) + (t : ℂ) * I) :=
    integral_congr_ae (Eventually.of_forall fun t ↦ by
      dsimp only
      rw [hΦ_ne0 _ (fun h ↦ by have := congrArg Complex.re h; simp at this),
        (hL_sh _ (by simp)).2])
  rw [hΦ2]
  let Ψ : ℂ → ℂ := fun s ↦
    if s = s₀ then
      A_fn s₀ * Hζ 1 + (NumberField.dedekindZeta_residue K : ℂ) * dslope A_fn s₀ s₀ +
        R * (s₀ + 2)⁻¹
    else Φ s - R * g_rem s
  have hΨ_left_eq (s : ℂ) (hs : s.re < 1 - β₁) :
      Ψ s = (X : ℂ) ^ s * Complex.Gamma (s + 1) * dslope D_sh 0 s - R * g_rem s := by
    have hne_s₀ : s ≠ s₀ := fun h ↦ by rw [h] at hs; simp [s₀] at hs
    rw [show Ψ s = Φ s - R * g_rem s by simp only [Ψ, hne_s₀, ite_false]]
    congr 1
    by_cases hs0 : s = 0
    · subst hs0; simp [Φ]
    · rw [hΦ_ne0 s hs0, Complex.Gamma_add_one s hs0, dslope_of_ne _ hs0, slope_def_field,
        hD0, sub_zero, sub_zero]
      field_simp [hs0]
  have hΨ_right_eq (s : ℂ) (hs : 0 < s.re) :
      Ψ s = A_fn s * Hζ (s + (β₁ : ℂ)) +
        (NumberField.dedekindZeta_residue K : ℂ) * dslope A_fn s₀ s + R * (s + 2)⁻¹ := by
    have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs; simp at hs
    by_cases hss₀ : s = s₀
    · subst hss₀
      simp only [Ψ, ite_true, s₀, Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel]
    · rw [show Ψ s = Φ s - R * g_rem s by simp only [Ψ, hss₀, ite_false], hΦ_ne0 s hs0]
      have hsβ1 : s + (β₁ : ℂ) ≠ 1 := fun h ↦ hss₀ (by
        dsimp only [s₀]; push_cast; linear_combination h)
      have hsub : s + (β₁ : ℂ) - 1 = s - s₀ := by dsimp only [s₀]; push_cast; ring
      have hR_eq : R = (NumberField.dedekindZeta_residue K : ℂ) * A_fn s₀ := by
        dsimp only [R, A_fn, L₁, s₀]
        rw [Complex.ofReal_sub, Complex.ofReal_one, sub_add_cancel, hres_eq]; ring
      dsimp only [D_sh, g_rem]
      rw [hHζ_eq _ hsβ1, hsub, dslope_of_ne _ hss₀, slope_def_field, hR_eq]
      dsimp only [A_fn]; field_simp [sub_ne_zero.mpr hss₀]; ring
  have hΨ_diff : DifferentiableOn ℂ Ψ (Complex.re ⁻¹' Icc a 2) := by
    have hU1_open : IsOpen (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) :=
      isOpen_Ioo.preimage Complex.continuous_re
    have hU2_open : IsOpen (Complex.re ⁻¹' Ioo (0 : ℝ) 3) :=
      isOpen_Ioo.preimage Complex.continuous_re
    have hD_diff0 : DifferentiableOn ℂ D_sh (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) :=
      fun s hs ↦ (((hspecζ.2.2.2.2.2.2.2.2.2.2.2.2 rfl (s + (β₁ : ℂ)) fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [hs.2]).differentiableAt.comp s
        (differentiableAt_id.add_const _)).mul
        ((hL₁_diff.comp (differentiable_id.add_const _)) s)).differentiableWithinAt
    have hX_diff1 : DifferentiableOn ℂ (fun s : ℂ ↦ (X : ℂ) ^ s)
        (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) := fun s _ ↦
      (differentiableAt_id.const_cpow
        (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))).differentiableWithinAt
    have hG1_diff : DifferentiableOn ℂ (fun s : ℂ ↦ Complex.Gamma (s + 1))
        (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) := fun s hs ↦
      ((Complex.differentiableAt_Gamma (s + 1) fun k hk ↦ by
        have := congrArg Complex.re hk; simp at this
        linarith [hs.1, Nat.cast_nonneg (α := ℝ) k]).comp s
          (differentiableAt_id.add_const 1)).differentiableWithinAt
    have hg1_diff : DifferentiableOn ℂ g_rem (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) := by
      have ha_d : DifferentiableOn ℂ (fun s : ℂ ↦ (s - s₀)⁻¹)
          (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) := fun s hs ↦
        ((differentiableAt_id.sub_const s₀).inv fun h ↦ by
          have := congrArg Complex.re h; simp [s₀] at this; linarith [hs.2]).differentiableWithinAt
      have hb_d : DifferentiableOn ℂ (fun s : ℂ ↦ (s + 2)⁻¹)
          (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) := fun s hs ↦
        ((differentiableAt_id.add_const 2).inv fun h ↦ by
          have := congrArg Complex.re h; simp at this; linarith [hs.1]).differentiableWithinAt
      exact ha_d.sub hb_d
    have hΨ1_diff : DifferentiableOn ℂ
        (fun s ↦ (X : ℂ) ^ s * Complex.Gamma (s + 1) * dslope D_sh 0 s - R * g_rem s)
        (Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁)) := by
      have h0mem : Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁) ∈ 𝓝 (0 : ℂ) :=
        hU1_open.mem_nhds (by simp; constructor <;> linarith)
      exact ((hX_diff1.mul hG1_diff).mul
        ((Complex.differentiableOn_dslope h0mem).mpr hD_diff0)).sub (hg1_diff.const_mul R)
    have hA_diff2 : DifferentiableOn ℂ A_fn (Complex.re ⁻¹' Ioo (0 : ℝ) 3) := fun s hs ↦
      (((differentiableAt_id.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr hX.ne'))).mul
        (Complex.differentiableAt_Gamma s fun k hk ↦ by
          have := congrArg Complex.re hk; simp at this
          linarith [hs.1, Nat.cast_nonneg (α := ℝ) k])).mul
        ((hL₁_diff.comp (differentiable_id.add_const _)) s)).differentiableWithinAt
    have h2_diff2 : DifferentiableOn ℂ (fun s : ℂ ↦ (s + 2)⁻¹)
        (Complex.re ⁻¹' Ioo (0 : ℝ) 3) := fun s hs ↦
      ((differentiableAt_id.add_const 2).inv fun h ↦ by
        have := congrArg Complex.re h; simp at this; linarith [hs.1]).differentiableWithinAt
    have hΨ2_diff : DifferentiableOn ℂ
        (fun s ↦ A_fn s * Hζ (s + (β₁ : ℂ)) +
          (NumberField.dedekindZeta_residue K : ℂ) * dslope A_fn s₀ s + R * (s + 2)⁻¹)
        (Complex.re ⁻¹' Ioo (0 : ℝ) 3) := by
      have hs₀mem : Complex.re ⁻¹' Ioo (0 : ℝ) 3 ∈ 𝓝 s₀ :=
        hU2_open.mem_nhds (by simp [s₀]; constructor <;> linarith)
      exact ((hA_diff2.mul
        ((hHζ_diff.comp (differentiable_id.add_const _)).differentiableOn)).add
        (((Complex.differentiableOn_dslope hs₀mem).mpr hA_diff2).const_mul _)).add
        (h2_diff2.const_mul R)
    intro s hs
    rcases lt_or_ge s.re (1 - β₁) with hlt | hge
    · have hsU1 : s ∈ Complex.re ⁻¹' Ioo (-3 / 4 : ℝ) (1 - β₁) :=
        ⟨by dsimp only [a] at hs; linarith [hs.1], hlt⟩
      exact ((hΨ1_diff.differentiableAt (hU1_open.mem_nhds hsU1)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU1_open.mem_nhds hsU1)
          fun z hz ↦ hΨ_left_eq z hz.2)).differentiableWithinAt
    · have hsU2 : s ∈ Complex.re ⁻¹' Ioo (0 : ℝ) 3 := ⟨by linarith, by linarith [hs.2]⟩
      exact ((hΨ2_diff.differentiableAt (hU2_open.mem_nhds hsU2)).congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU2_open.mem_nhds hsU2)
          fun z hz ↦ hΨ_right_eq z hz.1)).differentiableWithinAt
  have hD_bd (z : ℂ) (hlo : 1 / 2 ≤ z.re) (havoid : z.re = 1 / 2 ∨ 1 ≤ |z.im|) :
      ‖lFunction dζ z * L₁ z‖ ≤
        49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n * (|z.im| + 5) ^ (2 * n) :=
    deuring_product_convexity_bound hC₁ hdir_bdd hspecζ χ₁ hspec₁ hlo havoid
  have hshift := vertical_contour_shift_simple_pole (Φ := Φ) (Ψ := Ψ) (a := a) (b := 2)
    (s₀ := s₀) (R := R) (by dsimp only [a]; linarith) (by dsimp only [a, s₀]; simp; linarith)
    (by simp [s₀]; linarith) (by dsimp only [a]; linarith) hΨ_diff
    (fun s _ _ hsne ↦ by simp only [Ψ, g_rem, hsne, ite_false]) ?_
  · simp only [Complex.ofReal_ofNat] at hshift
    rw [hshift.2.2, add_sub_cancel_left]
    have ha_ne0 (t : ℝ) : (a : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp [a] at this; linarith
    have hΦa_eq : (fun t : ℝ ↦ Φ ((a : ℂ) + (t : ℂ) * I)) =
        (fun t : ℝ ↦ (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) *
          Complex.Gamma ((a : ℂ) + (t : ℂ) * I) * D_sh ((a : ℂ) + (t : ℂ) * I)) :=
      funext fun t ↦ hΦ_ne0 _ (ha_ne0 t)
    have hint_a : Integrable fun t : ℝ ↦ (X : ℂ) ^ ((a : ℂ) + (t : ℂ) * I) *
        Complex.Gamma ((a : ℂ) + (t : ℂ) * I) * D_sh ((a : ℂ) + (t : ℂ) * I) :=
      hΦa_eq ▸ hshift.2.1
    rw [hΦa_eq]
    have hnb := norm_mellin_vertical_bound (σ := a) (Y := X)
      (B := 49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n) (m := 2 * n) hX (by positivity)
      (by dsimp only [a]; linarith) (by dsimp only [a]; linarith)
      (by dsimp only [a]; rw [abs_of_neg (by linarith)]; linarith)
      hint_a (fun t ↦ by
        dsimp only [D_sh]
        have h := hD_bd (((a : ℂ) + (t : ℂ) * I) + (β₁ : ℂ))
          (by simp [a]) (Or.inl (by simp [a]))
        simpa using h)
    have hfac := factorial_two_mul_add_three_le n hn1
    have h69 : 6 ^ (2 * n) * (9 * (Real.exp C₁) ^ 2) ^ n = (324 * (Real.exp C₁) ^ 2) ^ n := by
      rw [pow_mul, ← mul_pow]; congr 1; ring
    refine hnb.trans ?_
    calc 32 * 6 ^ (2 * n) * ((2 * n + 3).factorial : ℝ) *
          (49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n) * X ^ a
        = 32 * 49 * ((2 * n + 3).factorial : ℝ) *
            (6 ^ (2 * n) * (9 * (Real.exp C₁) ^ 2) ^ n) * (Q : ℝ) ^ 4 * X ^ a := by ring
      _ ≤ 32 * 49 * (480 * ((n ^ n : ℕ) : ℝ) ^ 4) * (Ce2 * (Q : ℝ)) *
            (Q : ℝ) ^ 4 * X ^ a := by rw [h69]; gcongr
      _ ≤ 32 * 49 * (480 * (Q : ℝ) ^ 4) * (Ce2 * (Q : ℝ)) *
            (Q : ℝ) ^ 4 * X ^ a := by gcongr
      _ = (32 * 480 * 49 * Ce2) * (Q : ℝ) ^ 9 * X ^ a := by ring
      _ ≤ C_mel * (Q : ℝ) ^ 9 * X ^ a := by gcongr
  · set M_bd : ℝ := max (X ^ a) (X ^ (2 : ℝ)) *
      (49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n) *
      (2 * 6 ^ (2 * n) * ((2 * n + 3).factorial : ℝ))
    refine ⟨M_bd, 2, by positivity, by simp [s₀], fun σ t hσ ht ↦ ?_⟩
    have hne0 : (σ : ℂ) + (t : ℂ) * I ≠ 0 := fun h ↦ by
      have him : t = 0 := by
        simpa only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
          add_zero, zero_add, zero_im] using congrArg Complex.im h
      rw [him, abs_zero] at ht; norm_num at ht
    rw [hΦ_ne0 _ hne0, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hX,
      show ((σ : ℂ) + (t : ℂ) * I).re = σ by simp, div_eq_mul_inv]
    have hX_le : X ^ σ ≤ max (X ^ a) (X ^ (2 : ℝ)) := rpow_le_max_endpoints hX hσ
    have hD := hD_bd (((σ : ℂ) + (t : ℂ) * I) + (β₁ : ℂ))
      (by dsimp only [a] at hσ; simp; linarith [hσ.1]) (Or.inr (by simp; linarith))
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_im, mul_one, I_re, mul_zero,
      add_zero, zero_add] at hD
    have hG := norm_Gamma_mul_pow_le_of_one_le_abs (by dsimp only [a] at hσ; linarith [hσ.1])
      hσ.2 (by linarith) (2 * n)
    calc X ^ σ * ‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ *
          ‖D_sh ((σ : ℂ) + (t : ℂ) * I)‖
        ≤ max (X ^ a) (X ^ (2 : ℝ)) *
            (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ *
              (49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n * (|t| + 5) ^ (2 * n))) := by
          rw [mul_assoc]; exact mul_le_mul hX_le
            (mul_le_mul_of_nonneg_left hD (norm_nonneg _)) (by positivity) (by positivity)
      _ = max (X ^ a) (X ^ (2 : ℝ)) * (49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n) *
            (‖Complex.Gamma ((σ : ℂ) + (t : ℂ) * I)‖ * (|t| + 5) ^ (2 * n)) := by ring
      _ ≤ max (X ^ a) (X ^ (2 : ℝ)) * (49 * (Q : ℝ) ^ 4 * (9 * (Real.exp C₁) ^ 2) ^ n) *
            (2 * 6 ^ (2 * n) * ((2 * n + 3).factorial : ℝ) * (1 + t ^ 2)⁻¹) := by gcongr
      _ = M_bd * (1 + t ^ 2)⁻¹ := by dsimp only [M_bd]; ring

/-- **Unified smooth Mellin contour-shift theorem** from `hHT`:
produces an absolute constant `C_mel > 0` such that for every number field `K` and modulus `𝔪`
(with `Q = |D_K| * N(𝔪_f) * [K : ℚ]^[K : ℚ]`):
1. Twisted ray class sum `∑_n a_χ(n) n^{-i τ} e^{-n / Y}` equals its `s = 1 - i τ` pole plus
   `O(Q^5 (|τ| + 3)^n Y^{1/2})`;
2. Deuring–Heilbronn convolution sum `∑_n (1 * χ₁)(n) e^{-n / Y}` (for real `χ₁ ≠ 1`) has
   `deuringResidue K χ₁ ≥ 0` and equals `deuringResidue K χ₁ * Y + O(Q^9 Y^{1/2})`;
3. At a real zero `β₁ ∈ (3/4, 1)` of `ζ_K`, `∑_n a_1(n) n^{-β₁} e^{-n / X}` equals
   `ρ_K Γ(1 - β₁) X^{1 - β₁} + O(Q^5 X^{1/2 - β₁})`;
4. At a real zero `β₁ ∈ (3/4, 1)` of `L(χ₁, ·)` (real `χ₁ ≠ 1`),
   `∑_n (1 * χ₁)(n) n^{-β₁} e^{-n / X}` equals
   `deuringResidue K χ₁ * Γ(1 - β₁) X^{1 - β₁} + O(Q^9 X^{1/2 - β₁})`. -/
theorem hecke_mellin_bounds
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData,
        d.degree = Module.finrank ℚ K ∧
        (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
        d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
        (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧
        (∀ ν ∈ d.gammaC, ν = 0) ∧
        (χ.character ≠ 1 → d.polarOrder = 0) ∧
        (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
        d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
        d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
        (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) :
    ∃ C_mel > (0 : ℝ), ∀ (K : Type) [Field K] [NumberField K]
      (𝔪 : GlobalNumberFields.Modulus K),
      (∀ (χ : GlobalNumberFields.RayClassCharacter 𝔪) (τ Y : ℝ), 0 < Y →
        Summable (fun n : ℕ ↦
            TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction n *
            (n : ℂ) ^ (-(τ : ℂ) * I) * (Real.exp (-(n : ℝ) / Y) : ℂ)) ∧
        ‖(∑' n : ℕ, TauCeti.normCoeff K χ.toUnitaryIdealWeight.toIdealArithmeticFunction n *
            (n : ℂ) ^ (-(τ : ℂ) * I) * (Real.exp (-(n : ℝ) / Y) : ℂ)) -
          (if χ = 1 then (rayClassResidue K 𝔪 : ℂ) * (Y : ℂ) ^ (1 - (τ : ℂ) * I) *
            Complex.Gamma (1 - (τ : ℂ) * I) else 0)‖ ≤
          C_mel * (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 5 *
          (|τ| + 3) ^ (Module.finrank ℚ K) * Y ^ (1 / 2 : ℝ)) ∧
      (∀ (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪), χ₁ ≠ 1 → χ₁ ^ 2 = 1 →
        0 ≤ deuringResidue K χ₁ ∧
        ∀ (Y : ℝ), 0 < Y →
          Summable (fun n : ℕ ↦ TauCeti.normCoeff K (deuringIdealFn χ₁) n *
              (Real.exp (-(n : ℝ) / Y) : ℂ)) ∧
          ‖(∑' n : ℕ, TauCeti.normCoeff K (deuringIdealFn χ₁) n *
              (Real.exp (-(n : ℝ) / Y) : ℂ)) -
            (deuringResidue K χ₁ : ℂ) * (Y : ℂ)‖ ≤
            C_mel * (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
              (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 9 * Y ^ (1 / 2 : ℝ)) ∧
      (∀ (β₁ X : ℝ), 3 / 4 < β₁ → β₁ < 1 → 0 < X →
        dedekindZetaC K (β₁ : ℂ) = 0 →
        Summable (fun n : ℕ ↦ TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n *
            (((n : ℝ) ^ (-β₁) : ℝ) : ℂ) * (Real.exp (-(n : ℝ) / X) : ℂ)) ∧
        ‖(∑' n : ℕ, TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n *
            (((n : ℝ) ^ (-β₁) : ℝ) : ℂ) * (Real.exp (-(n : ℝ) / X) : ℂ)) -
          (NumberField.dedekindZeta_residue K : ℂ) * Complex.Gamma (1 - (β₁ : ℂ)) *
            (X : ℂ) ^ (1 - (β₁ : ℂ))‖ ≤
          C_mel * (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 5 * X ^ (1 / 2 - β₁)) ∧
      (∀ (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ X : ℝ),
        χ₁ ≠ 1 → χ₁ ^ 2 = 1 → 3 / 4 < β₁ → β₁ < 1 → 0 < X →
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 →
        Summable (fun n : ℕ ↦ TauCeti.normCoeff K (deuringIdealFn χ₁) n *
            (((n : ℝ) ^ (-β₁) : ℝ) : ℂ) * (Real.exp (-(n : ℝ) / X) : ℂ)) ∧
        ‖(∑' n : ℕ, TauCeti.normCoeff K (deuringIdealFn χ₁) n *
            (((n : ℝ) ^ (-β₁) : ℝ) : ℂ) * (Real.exp (-(n : ℝ) / X) : ℂ)) -
          (deuringResidue K χ₁ : ℂ) * Complex.Gamma (1 - (β₁ : ℂ)) *
            (X : ℂ) ^ (1 - (β₁ : ℂ))‖ ≤
          C_mel * (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ^ 9 * X ^ (1 / 2 - β₁)) := by
  obtain ⟨C₁, hC₁, hdir_bdd⟩ := norm_LSeries_unitary_le_exp_finrank
  obtain ⟨Ce1, hCe1, hCe1_le⟩ := exp_linear_le_const_mul_pow_self (Real.log (18 * Real.exp C₁))
  obtain ⟨Ce2, hCe2, hCe2_le⟩ :=
    exp_linear_le_const_mul_pow_self (Real.log (324 * (Real.exp C₁) ^ 2))
  set C_mel : ℝ := max (32 * 96 * 7 * Ce1 + 1) (32 * 480 * 49 * Ce2 + 1)
  have hC1_ge : 32 * 96 * 7 * Ce1 ≤ C_mel := by
    dsimp only [C_mel]; linarith [le_max_left (32 * 96 * 7 * Ce1 + 1) (32 * 480 * 49 * Ce2 + 1)]
  have hC2_ge : 32 * 480 * 49 * Ce2 ≤ C_mel := by
    dsimp only [C_mel]; linarith [le_max_right (32 * 96 * 7 * Ce1 + 1) (32 * 480 * 49 * Ce2 + 1)]
  refine ⟨C_mel, by positivity, fun K _ _ 𝔪 ↦ ?_⟩
  obtain ⟨dζ, hspecζ⟩ := hHT K 1
  refine ⟨fun χ τ Y hY ↦ ?_, fun χ₁ hχ₁ hreal ↦ ?_, fun β₁ X hβlo hβhi hX hzero ↦ ?_,
    fun χ₁ β₁ X hχ₁ hreal hβlo hβhi hX hzero ↦ ?_⟩
  · obtain ⟨d, hspec⟩ := hHT K (PrimitiveRayClassCharacter.of χ)
    exact hecke_mellin_part1 hC₁ hCe1 hC1_ge hCe1_le (fun w s hs ↦ hdir_bdd K w hs) χ hspec τ Y hY
  · obtain ⟨d₁, hspec₁⟩ := hHT K (PrimitiveRayClassCharacter.of χ₁)
    exact hecke_mellin_part2 hC₁ hCe2 hC2_ge hCe2_le (fun w s hs ↦ hdir_bdd K w hs)
      hspecζ χ₁ hχ₁ hreal hspec₁
  · exact hecke_mellin_part3 hC₁ hCe1 hC1_ge hCe1_le (fun w s hs ↦ hdir_bdd K w hs)
      hspecζ β₁ X hβlo hβhi hX hzero
  · obtain ⟨d₁, hspec₁⟩ := hHT K (PrimitiveRayClassCharacter.of χ₁)
    exact hecke_mellin_part4 hC₁ hCe2 hC2_ge hCe2_le (fun w s hs ↦ hdir_bdd K w hs)
      hspecζ χ₁ hχ₁ hreal hspec₁ β₁ X hβlo hβhi hX hzero

end TauCeti.LFunctions
