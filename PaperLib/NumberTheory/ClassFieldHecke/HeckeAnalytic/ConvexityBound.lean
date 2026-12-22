/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GammaBounds
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeContinuation
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convolution.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.RingTheory.DedekindDomain.Factorization
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Archimedean
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Bounds
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.ExponentialMellin
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Integrability
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.MellinShift
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.RealFactor
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical.Values
import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.DedekindZeta.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.ResidueDegree
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Rat
import TauCeti.NumberTheory.NumberField.DedekindZeta

/-!
# Phragmén–Lindelöf Convexity Bounds for Hecke `L`-Functions

This module derives `n`-uniform Phragmén–Lindelöf convexity bounds on the critical strip
`-1 / 2 ≤ Re s ≤ 3 / 2` (and hence on `Re s ≥ 1 / 2`) for primitive and imprimitive ray class
`L`-functions, unconditionally from the parametric Hecke–Tate analytic specification.

## Main definitions

* `TauCeti.LFunctions.rayClassResidue`: the residue of `L_𝔪(1, s)` at `s = 1`.
* `TauCeti.LFunctions.deuringIdealFn`: the Dirichlet convolution `1 * χ` on nonzero ideals.
* `TauCeti.LFunctions.deuringResidue`: the real residue of `ζ_K(s) L_𝔪(χ₁, s)` at `s = 1`.

## Main results

* `TauCeti.LFunctions.norm_LSeries_unitary_le_exp_finrank`: uniform `O(exp(C [K : ℚ]))` bound on
  `‖L(s, w)‖` for unitary ideal weights on `Re s ≥ 3 / 2`.
* `TauCeti.LFunctions.norm_eulerCorrection_le_absNorm`: bound `‖E_𝔪(χ, s)‖ ≤ N(𝔪_f)` on
  `Re s ≥ 1 / 2`.
* `TauCeti.LFunctions.hecke_strip_convexity_of_tate`: strip convexity bound on `Re s ≥ 1 / 2`
  together with the entire pole-subtracted decomposition for `ψ = 1`.
-/

public noncomputable section

open Complex ComplexConjugate Filter IsDedekindDomain MeasureTheory Metric Set Topology
open scoped BigOperators nonZeroDivisors NumberField Real

namespace TauCeti.LFunctions

open PaperLib.LSeries

private abbrev HeckeTateSpec (K : Type) [Field K] [NumberField K]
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

/-- Residue of the imprimitive trivial ray class `L`-function `L_𝔪(1, s)` at `s = 1`. -/
def rayClassResidue (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) : ℝ :=
  NumberField.dedekindZeta_residue K *
    ∏ v ∈ 𝔪.support, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹)

theorem rayClassResidue_def (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) :
    rayClassResidue K 𝔪 = NumberField.dedekindZeta_residue K *
      ∏ v ∈ 𝔪.support, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹) := (rfl)

@[simp] theorem rayClassResidue_one (K : Type) [Field K] [NumberField K] :
    rayClassResidue K (GlobalNumberFields.Modulus.one K) = NumberField.dedekindZeta_residue K := by
  simp [rayClassResidue_def]

/-- The ideal arithmetic function `1 * χ` (Dirichlet convolution of the constant `1` weight
with a ray class character `χ`). -/
def deuringIdealFn {K : Type} [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
    (χ : GlobalNumberFields.RayClassCharacter 𝔪) : TauCeti.IdealArithmeticFunction K :=
  TauCeti.IdealArithmeticFunction.convolution 1
    χ.toUnitaryIdealWeight.toIdealArithmeticFunction

theorem deuringIdealFn_def {K : Type} [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
    (χ : GlobalNumberFields.RayClassCharacter 𝔪) :
    deuringIdealFn χ = TauCeti.IdealArithmeticFunction.convolution 1
      χ.toUnitaryIdealWeight.toIdealArithmeticFunction := (rfl)

@[simp] theorem deuringIdealFn_one_apply {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) :
    deuringIdealFn χ 1 = 1 := by
  rw [deuringIdealFn_def, TauCeti.IdealArithmeticFunction.convolution_apply_one]
  simp

/-- Real residue of `ζ_K(s) L_𝔪(χ₁, s)` at `s = 1`. -/
def deuringResidue (K : Type) [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
    (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) : ℝ :=
  NumberField.dedekindZeta_residue K *
    (heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character 1 *
      (PrimitiveRayClassCharacter.of χ₁).character.eulerCorrection 𝔪 1).re

theorem deuringResidue_def (K : Type) [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
    (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) :
    deuringResidue K χ₁ = NumberField.dedekindZeta_residue K *
      (heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character 1 *
        (PrimitiveRayClassCharacter.of χ₁).character.eulerCorrection 𝔪 1).re := (rfl)

@[simp] theorem rayClassResidue_pos (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) : 0 < rayClassResidue K 𝔪 := by
  rw [rayClassResidue_def]
  refine mul_pos (NumberField.dedekindZeta_residue_pos K) (Finset.prod_pos fun v _ ↦ ?_)
  have h2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := TauCeti.two_le_absNorm_asIdeal_real v
  have hinv : (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two h2
  linarith

theorem rayClassResidue_le_dedekindZeta_residue (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) :
    rayClassResidue K 𝔪 ≤ NumberField.dedekindZeta_residue K := by
  rw [rayClassResidue_def]
  have hprod : ∏ v ∈ 𝔪.support, (1 - (Ideal.absNorm v.asIdeal : ℝ)⁻¹) ≤ 1 := by
    refine Finset.prod_le_one₀ (fun v _ ↦ ?_) (fun v _ ↦ ?_)
    · have h2 := TauCeti.two_le_absNorm_asIdeal_real v
      have hinv : (Ideal.absNorm v.asIdeal : ℝ)⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ zero_lt_two h2
      linarith
    · have hpos : (0 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ)⁻¹ := by positivity
      linarith
  nlinarith [NumberField.dedekindZeta_residue_pos K]

/-! ### 1. Dirichlet-Series Bounds on `Re s ≥ 3 / 2` -/

private lemma norm_dedekindZeta_three_halves_le_exp_finrank :
    ∃ C₁ > (0 : ℝ), ∀ (K : Type) [Field K] [NumberField K],
      (∑' n : ℕ, ‖LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K))
          (3 / 2 : ℂ) n‖) ≤ Real.exp (C₁ * (Module.finrank ℚ K : ℝ)) := by
  set C32 : ℝ := ∑' m : ℕ, (m : ℝ) ^ (-(3 / 2 : ℝ))
  have hC32_nn : 0 ≤ C32 := tsum_nonneg fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) _
  refine ⟨2 * C32 + 1, by linarith, fun K _ _ ↦ ?_⟩
  have hsum1 : LSeriesSummable (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K))
      (3 / 2 : ℂ) :=
    (TauCeti.LSeriesSummable_normCoeff_one_iff K (s := (3 / 2 : ℂ))).mpr (by norm_num)
  have hterm_eq (n : ℕ) :
      ‖LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) (3 / 2 : ℂ) n‖ =
        (LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K))
          (3 / 2 : ℂ) n).re := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, TauCeti.normCoeff_one_apply, ite_eq_right hn]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hdiv_eq : (TauCeti.dedekindZetaCoeff K n : ℂ) / (n : ℂ) ^ (3 / 2 : ℂ) =
          (((TauCeti.dedekindZetaCoeff K n : ℝ) / (n : ℝ) ^ (3 / 2 : ℝ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_cpow hn_pos.le]
        push_cast; rfl
      rw [hdiv_eq, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by positivity)]
  have htsum_eq :
      (∑' n : ℕ, ‖LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K))
          (3 / 2 : ℂ) n‖) =
        (NumberField.dedekindZeta K ((3 / 2 : ℝ) : ℂ)).re := by
    rw [TauCeti.dedekindZeta_eq_LSeries_normCoeff_one, show ((3 / 2 : ℝ) : ℂ) = (3 / 2 : ℂ) by
      push_cast; rfl, LSeries, Complex.re_tsum hsum1]
    exact tsum_congr hterm_eq
  rw [htsum_eq, TauCeti.dedekindZeta_ofReal_eq_exp_tsum_neg_log_one_sub (by norm_num),
    Complex.ofReal_re]
  refine Real.exp_le_exp.mpr ?_
  have hsum_log := TauCeti.summable_neg_log_one_sub_absNorm_rpow (K := K)
    (by norm_num : (1 : ℝ) < 3 / 2)
  have hsum_p := TauCeti.summable_absNorm_rpow_primes_of_one_lt (K := K)
    (by norm_num : (1 : ℝ) < 3 / 2)
  calc ∑' P : HeightOneSpectrum (𝓞 K),
        -Real.log (1 - (Ideal.absNorm P.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)))
      ≤ ∑' P : HeightOneSpectrum (𝓞 K), 2 * (Ideal.absNorm P.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) := by
        refine hsum_log.tsum_le_tsum (fun P ↦ ?_) (hsum_p.mul_left 2)
        have hx0 : 0 ≤ (Ideal.absNorm P.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) := by positivity
        have hx := P.absNorm_rpow_neg_le_half (by norm_num : (1 : ℝ) ≤ 3 / 2)
        nlinarith [Real.neg_log_one_sub_le_add_two_mul_sq hx]
    _ = 2 * ∑' P : HeightOneSpectrum (𝓞 K), (Ideal.absNorm P.asIdeal : ℝ) ^ (-(3 / 2 : ℝ)) :=
        tsum_mul_left
    _ ≤ 2 * ((Module.finrank ℚ K : ℝ) * C32) :=
        mul_le_mul_of_nonneg_left
          (TauCeti.tsum_absNorm_rpow_le_finrank_mul_tsum (by norm_num : (1 : ℝ) < 3 / 2))
          zero_le_two
    _ ≤ (2 * C32 + 1) * (Module.finrank ℚ K : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ K)]

/-- Uniform `exp(C₁ [K : ℚ])` bound on `‖L(s, w)‖` for any unitary ideal weight `w` on
`Re s ≥ 3 / 2`. -/
theorem norm_LSeries_unitary_le_exp_finrank :
    ∃ C₁ > (0 : ℝ), ∀ (K : Type) [Field K] [NumberField K]
      (w : TauCeti.UnitaryIdealWeight K) {s : ℂ}, 3 / 2 ≤ s.re →
      ‖LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s‖ ≤
        Real.exp (C₁ * (Module.finrank ℚ K : ℝ)) := by
  obtain ⟨C₁, hC₁, hζ⟩ := norm_dedekindZeta_three_halves_le_exp_finrank
  refine ⟨C₁, hC₁, fun K _ _ w s hs ↦ ?_⟩
  have hsum1 : LSeriesSummable (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K))
      (3 / 2 : ℂ) :=
    (TauCeti.LSeriesSummable_normCoeff_one_iff K (s := (3 / 2 : ℂ))).mpr (by norm_num)
  have hterm (n : ℕ) :
      ‖LSeries.term (TauCeti.normCoeff K w.toIdealArithmeticFunction) s n‖ ≤
        ‖LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K))
          (3 / 2 : ℂ) n‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      have hre : (3 / 2 : ℂ).re = 3 / 2 := by norm_num
      rw [hre]
      exact div_le_div₀ (norm_nonneg _)
        (TauCeti.UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K w n)
        (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le h1 hs)
  have hsum_w := hsum1.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_w).trans
    ((hsum_w.tsum_le_tsum hterm hsum1.norm).trans (hζ K))

/-! ### 2. Exact Algebraic Gamma Ratios on `Re s = -1 / 2` -/

private lemma norm_Gammaℝ_ratio_zero (u : ℝ) :
    ‖Complex.Gammaℝ ((3 / 2 : ℂ) - (u : ℂ) * I) /
      Complex.Gammaℝ ((-1 / 2 : ℂ) + (u : ℂ) * I)‖ ≤ |u| + 3 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
  have harg1 : (-(3 / 2 - (u : ℂ) * I) / 2).re = -3 / 4 := by simp; norm_num
  have harg2 : (-(-1 / 2 + (u : ℂ) * I) / 2).re = 1 / 4 := by simp; norm_num
  have hne : ((-1 / 2 : ℂ) + (u : ℂ) * I) / 2 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hshift : Complex.Gamma (((-1 / 2 : ℂ) + (u : ℂ) * I) / 2 + 1) =
      (((-1 / 2 : ℂ) + (u : ℂ) * I) / 2) * Complex.Gamma (((-1 / 2 : ℂ) + (u : ℂ) * I) / 2) :=
    Complex.Gamma_add_one _ hne
  have hconj_arg : conj (((-1 / 2 : ℂ) + (u : ℂ) * I) / 2 + 1) =
      ((3 / 2 : ℂ) - (u : ℂ) * I) / 2 := by
    apply Complex.ext
    · simp [map_ofNat]; norm_num
    · simp [map_ofNat]
  have hG_norm : ‖Complex.Gamma (((3 / 2 : ℂ) - (u : ℂ) * I) / 2)‖ =
      ‖((-1 / 2 : ℂ) + (u : ℂ) * I) / 2‖ *
        ‖Complex.Gamma (((-1 / 2 : ℂ) + (u : ℂ) * I) / 2)‖ := by
    rw [← hconj_arg, Complex.Gamma_conj, Complex.norm_conj, hshift, norm_mul]
  have hG_ne : Complex.Gamma (((-1 / 2 : ℂ) + (u : ℂ) * I) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre : (-1 / 2 : ℝ) / 2 = -(m : ℝ) := by
      have h := congrArg Complex.re hm
      simpa only [div_ofNat_re, add_re, neg_re, one_re, mul_re, ofReal_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, natCast_re] using h
    rcases m with _ | m
    · norm_num at hre
    · push_cast at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpi,
    Complex.norm_cpow_eq_rpow_re_of_pos hpi, harg1, harg2, hG_norm]
  have hpi_ratio : Real.pi ^ (-3 / 4 : ℝ) / Real.pi ^ (1 / 4 : ℝ) ≤ 1 := by
    rw [← Real.rpow_sub hpi, show (-3 / 4 : ℝ) - 1 / 4 = -1 by norm_num, Real.rpow_neg_one]
    exact (inv_le_one₀ hpi).mpr (by linarith [Real.pi_gt_three])
  have hGn : ‖Complex.Gamma (((-1 / 2 : ℂ) + (u : ℂ) * I) / 2)‖ ≠ 0 := norm_ne_zero_iff.mpr hG_ne
  have hcancel :
      Real.pi ^ (-3 / 4 : ℝ) * (‖((-1 / 2 : ℂ) + (u : ℂ) * I) / 2‖ *
        ‖Complex.Gamma (((-1 / 2 : ℂ) + (u : ℂ) * I) / 2)‖) /
      (Real.pi ^ (1 / 4 : ℝ) * ‖Complex.Gamma (((-1 / 2 : ℂ) + (u : ℂ) * I) / 2)‖) =
      (Real.pi ^ (-3 / 4 : ℝ) / Real.pi ^ (1 / 4 : ℝ)) * ‖((-1 / 2 : ℂ) + (u : ℂ) * I) / 2‖ := by
    rw [← mul_assoc, mul_div_mul_right _ _ hGn, mul_div_right_comm]
  rw [hcancel]
  have hlin : ‖((-1 / 2 : ℂ) + (u : ℂ) * I) / 2‖ ≤ |u| + 3 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (((-1 / 2 : ℂ) + (u : ℂ) * I) / 2)
    have hre : |(((-1 / 2 : ℂ) + (u : ℂ) * I) / 2).re| = 1 / 4 := by
      rw [show (((-1 / 2 : ℂ) + (u : ℂ) * I) / 2).re = -1 / 4 by simp; norm_num]; norm_num
    have him : |(((-1 / 2 : ℂ) + (u : ℂ) * I) / 2).im| = |u| / 2 := by
      rw [show (((-1 / 2 : ℂ) + (u : ℂ) * I) / 2).im = u / 2 by simp, abs_div]; norm_num
    linarith [abs_nonneg u]
  calc _ ≤ 1 * (|u| + 3) := mul_le_mul hpi_ratio hlin (norm_nonneg _) zero_le_one
    _ = |u| + 3 := one_mul _

private lemma norm_Gammaℝ_ratio_one (u : ℝ) :
    ‖Complex.Gammaℝ (((3 / 2 : ℂ) - (u : ℂ) * I) + 1) /
      Complex.Gammaℝ (((-1 / 2 : ℂ) + (u : ℂ) * I) + 1)‖ ≤ |u| + 3 := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  rw [Complex.Gammaℝ_def, Complex.Gammaℝ_def]
  have harg1 : (-(((3 / 2 : ℂ) - (u : ℂ) * I) + 1) / 2).re = -5 / 4 := by simp; norm_num
  have harg2 : (-(((-1 / 2 : ℂ) + (u : ℂ) * I) + 1) / 2).re = -1 / 4 := by simp; norm_num
  have hne : ((1 / 2 : ℂ) - (u : ℂ) * I) / 2 ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have harg_eq : (((3 / 2 : ℂ) - (u : ℂ) * I) + 1) / 2 = ((1 / 2 : ℂ) - (u : ℂ) * I) / 2 + 1 := by
    ring
  have hshift : Complex.Gamma ((((3 / 2 : ℂ) - (u : ℂ) * I) + 1) / 2) =
      (((1 / 2 : ℂ) - (u : ℂ) * I) / 2) * Complex.Gamma (((1 / 2 : ℂ) - (u : ℂ) * I) / 2) := by
    rw [harg_eq]; exact Complex.Gamma_add_one _ hne
  have hconj_arg : conj (((1 / 2 : ℂ) - (u : ℂ) * I) / 2) =
      (((-1 / 2 : ℂ) + (u : ℂ) * I) + 1) / 2 := by
    apply Complex.ext
    · simp [map_ofNat]; norm_num
    · simp [map_ofNat]
  have hG_norm : ‖Complex.Gamma ((((3 / 2 : ℂ) - (u : ℂ) * I) + 1) / 2)‖ =
      ‖((1 / 2 : ℂ) - (u : ℂ) * I) / 2‖ *
        ‖Complex.Gamma ((((-1 / 2 : ℂ) + (u : ℂ) * I) + 1) / 2)‖ := by
    rw [hshift, norm_mul, ← hconj_arg, Complex.Gamma_conj, Complex.norm_conj]
  have hG_ne : Complex.Gamma ((((-1 / 2 : ℂ) + (u : ℂ) * I) + 1) / 2) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre := congrArg Complex.re hm
    simp at hre
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [norm_div, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hpi,
    Complex.norm_cpow_eq_rpow_re_of_pos hpi, harg1, harg2, hG_norm]
  have hpi_ratio : Real.pi ^ (-5 / 4 : ℝ) / Real.pi ^ (-1 / 4 : ℝ) ≤ 1 := by
    rw [← Real.rpow_sub hpi, show (-5 / 4 : ℝ) - (-1 / 4) = -1 by norm_num, Real.rpow_neg_one]
    exact (inv_le_one₀ hpi).mpr (by linarith [Real.pi_gt_three])
  have hGn : ‖Complex.Gamma ((((-1 / 2 : ℂ) + (u : ℂ) * I) + 1) / 2)‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hG_ne
  have hcancel :
      Real.pi ^ (-5 / 4 : ℝ) * (‖((1 / 2 : ℂ) - (u : ℂ) * I) / 2‖ *
        ‖Complex.Gamma ((((-1 / 2 : ℂ) + (u : ℂ) * I) + 1) / 2)‖) /
      (Real.pi ^ (-1 / 4 : ℝ) * ‖Complex.Gamma ((((-1 / 2 : ℂ) + (u : ℂ) * I) + 1) / 2)‖) =
      (Real.pi ^ (-5 / 4 : ℝ) / Real.pi ^ (-1 / 4 : ℝ)) * ‖((1 / 2 : ℂ) - (u : ℂ) * I) / 2‖ := by
    rw [← mul_assoc, mul_div_mul_right _ _ hGn, mul_div_right_comm]
  rw [hcancel]
  have hlin : ‖((1 / 2 : ℂ) - (u : ℂ) * I) / 2‖ ≤ |u| + 3 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im (((1 / 2 : ℂ) - (u : ℂ) * I) / 2)
    have hre : |(((1 / 2 : ℂ) - (u : ℂ) * I) / 2).re| = 1 / 4 := by
      rw [show (((1 / 2 : ℂ) - (u : ℂ) * I) / 2).re = 1 / 4 by simp; norm_num]; norm_num
    have him : |(((1 / 2 : ℂ) - (u : ℂ) * I) / 2).im| = |u| / 2 := by
      rw [show (((1 / 2 : ℂ) - (u : ℂ) * I) / 2).im = -u / 2 by simp, abs_div, abs_neg]
      norm_num
    linarith [abs_nonneg u]
  calc _ ≤ 1 * (|u| + 3) := mul_le_mul hpi_ratio hlin (norm_nonneg _) zero_le_one
    _ = |u| + 3 := one_mul _

private lemma norm_Gammaℂ_ratio_zero (u : ℝ) :
    ‖Complex.Gammaℂ ((3 / 2 : ℂ) - (u : ℂ) * I) /
      Complex.Gammaℂ ((-1 / 2 : ℂ) + (u : ℂ) * I)‖ ≤ (|u| + 3) ^ 2 := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def]
  have h2pi_c : ((2 : ℂ) * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
  have hne1 : (1 / 2 : ℂ) - (u : ℂ) * I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hne2 : (-1 / 2 : ℂ) + (u : ℂ) * I ≠ 0 := fun h ↦ by
    have := congrArg Complex.re h; simp at this
  have hshift1 : Complex.Gamma ((3 / 2 : ℂ) - (u : ℂ) * I) =
      ((1 / 2 : ℂ) - (u : ℂ) * I) * Complex.Gamma ((1 / 2 : ℂ) - (u : ℂ) * I) := by
    rw [show (3 / 2 : ℂ) - (u : ℂ) * I = ((1 / 2 : ℂ) - (u : ℂ) * I) + 1 by ring]
    exact Complex.Gamma_add_one _ hne1
  have hshift2 : Complex.Gamma ((1 / 2 : ℂ) + (u : ℂ) * I) =
      ((-1 / 2 : ℂ) + (u : ℂ) * I) * Complex.Gamma ((-1 / 2 : ℂ) + (u : ℂ) * I) := by
    rw [show (1 / 2 : ℂ) + (u : ℂ) * I = ((-1 / 2 : ℂ) + (u : ℂ) * I) + 1 by ring]
    exact Complex.Gamma_add_one _ hne2
  have hconj : conj ((1 / 2 : ℂ) + (u : ℂ) * I) = (1 / 2 : ℂ) - (u : ℂ) * I := by
    apply Complex.ext <;> simp
  have hG_conj_norm : ‖Complex.Gamma ((1 / 2 : ℂ) - (u : ℂ) * I)‖ =
      ‖(-1 / 2 : ℂ) + (u : ℂ) * I‖ * ‖Complex.Gamma ((-1 / 2 : ℂ) + (u : ℂ) * I)‖ := by
    rw [← hconj, Complex.Gamma_conj, Complex.norm_conj, hshift2, norm_mul]
  have hG_norm : ‖Complex.Gamma ((3 / 2 : ℂ) - (u : ℂ) * I)‖ =
      ‖(1 / 2 : ℂ) - (u : ℂ) * I‖ * ‖(-1 / 2 : ℂ) + (u : ℂ) * I‖ *
        ‖Complex.Gamma ((-1 / 2 : ℂ) + (u : ℂ) * I)‖ := by
    rw [hshift1, norm_mul, hG_conj_norm, mul_assoc]
  have hG_ne : Complex.Gamma ((-1 / 2 : ℂ) + (u : ℂ) * I) ≠ 0 := by
    refine Complex.Gamma_ne_zero fun m hm ↦ ?_
    have hre : (-1 / 2 : ℝ) = -(m : ℝ) := by
      have h := congrArg Complex.re hm
      simpa only [add_re, neg_re, div_ofNat_re, one_re, mul_re, ofReal_re, I_re, mul_zero,
        ofReal_im, I_im, mul_one, sub_self, add_zero, natCast_re] using h
    rcases m with _ | m
    · norm_num at hre
    · push_cast at hre; linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [norm_div, norm_mul, norm_mul, norm_mul, norm_mul, h2pi_c,
    Complex.norm_cpow_eq_rpow_re_of_pos h2pi, Complex.norm_cpow_eq_rpow_re_of_pos h2pi,
    show (-((3 / 2 : ℂ) - (u : ℂ) * I)).re = -3 / 2 by simp; norm_num,
    show (-((-1 / 2 : ℂ) + (u : ℂ) * I)).re = 1 / 2 by simp; norm_num,
    Complex.norm_two, hG_norm]
  have h2pi_ratio : (2 * Real.pi) ^ (-3 / 2 : ℝ) / (2 * Real.pi) ^ (1 / 2 : ℝ) ≤ 1 := by
    rw [← Real.rpow_sub h2pi, show (-3 / 2 : ℝ) - 1 / 2 = -2 by norm_num]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.pi_gt_three]) (by norm_num)
  have hGn : ‖Complex.Gamma ((-1 / 2 : ℂ) + (u : ℂ) * I)‖ ≠ 0 := norm_ne_zero_iff.mpr hG_ne
  have hcancel :
      2 * (2 * Real.pi) ^ (-3 / 2 : ℝ) *
        (‖(1 / 2 : ℂ) - (u : ℂ) * I‖ * ‖(-1 / 2 : ℂ) + (u : ℂ) * I‖ *
          ‖Complex.Gamma ((-1 / 2 : ℂ) + (u : ℂ) * I)‖) /
      (2 * (2 * Real.pi) ^ (1 / 2 : ℝ) * ‖Complex.Gamma ((-1 / 2 : ℂ) + (u : ℂ) * I)‖) =
      ((2 * Real.pi) ^ (-3 / 2 : ℝ) / (2 * Real.pi) ^ (1 / 2 : ℝ)) *
        (‖(1 / 2 : ℂ) - (u : ℂ) * I‖ * ‖(-1 / 2 : ℂ) + (u : ℂ) * I‖) := by
    rw [← mul_assoc, mul_div_mul_right _ _ hGn, mul_assoc (2 : ℝ),
      mul_div_mul_left _ _ two_ne_zero, mul_div_right_comm]
  rw [hcancel]
  have hb1 : ‖(1 / 2 : ℂ) - (u : ℂ) * I‖ ≤ |u| + 3 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im ((1 / 2 : ℂ) - (u : ℂ) * I)
    simp at h1; linarith
  have hb2 : ‖(-1 / 2 : ℂ) + (u : ℂ) * I‖ ≤ |u| + 3 := by
    have h1 := Complex.norm_le_abs_re_add_abs_im ((-1 / 2 : ℂ) + (u : ℂ) * I)
    simp at h1; linarith
  calc _ ≤ 1 * ((|u| + 3) * (|u| + 3)) :=
        mul_le_mul h2pi_ratio (mul_le_mul hb1 hb2 (norm_nonneg _) (by positivity))
          (by positivity) zero_le_one
    _ = (|u| + 3) ^ 2 := by ring

private lemma norm_gammaFactor_ratio_neg_half {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0) (u : ℝ) :
    ‖d.gammaFactor ((3 / 2 : ℂ) - (u : ℂ) * I) /
      d.gammaFactor ((-1 / 2 : ℂ) + (u : ℂ) * I)‖ ≤ (|u| + 3) ^ d.degree := by
  have h1 : ∀ m : Multiset ℂ, (∀ μ ∈ m, μ = 0 ∨ μ = 1) →
      ‖(m.map fun μ ↦ Complex.Gammaℝ ((3 / 2 : ℂ) - (u : ℂ) * I + μ)).prod /
        (m.map fun μ ↦ Complex.Gammaℝ ((-1 / 2 : ℂ) + (u : ℂ) * I + μ)).prod‖ ≤
        (|u| + 3) ^ m.card := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | cons μ s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      rw [mul_div_mul_comm, norm_mul]
      have hμ : ‖Complex.Gammaℝ ((3 / 2 : ℂ) - (u : ℂ) * I + μ) /
          Complex.Gammaℝ ((-1 / 2 : ℂ) + (u : ℂ) * I + μ)‖ ≤ |u| + 3 := by
        rcases hm μ (Multiset.mem_cons_self μ s) with rfl | rfl
        · simpa only [add_zero] using norm_Gammaℝ_ratio_zero u
        · exact norm_Gammaℝ_ratio_one u
      exact mul_le_mul hμ (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx))
        (norm_nonneg _) (by positivity)
  have h2 : ∀ m : Multiset ℂ, (∀ ν ∈ m, ν = 0) →
      ‖(m.map fun ν ↦ Complex.Gammaℂ ((3 / 2 : ℂ) - (u : ℂ) * I + ν)).prod /
        (m.map fun ν ↦ Complex.Gammaℂ ((-1 / 2 : ℂ) + (u : ℂ) * I + ν)).prod‖ ≤
        ((|u| + 3) ^ 2) ^ m.card := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | cons ν s ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons]
      rw [pow_succ', mul_div_mul_comm, norm_mul]
      have hν : ‖Complex.Gammaℂ ((3 / 2 : ℂ) - (u : ℂ) * I + ν) /
          Complex.Gammaℂ ((-1 / 2 : ℂ) + (u : ℂ) * I + ν)‖ ≤ (|u| + 3) ^ 2 := by
        rw [hm ν (Multiset.mem_cons_self ν s), add_zero, add_zero]
        exact norm_Gammaℂ_ratio_zero u
      exact mul_le_mul hν (ih fun x hx ↦ hm x (Multiset.mem_cons_of_mem hx))
        (norm_nonneg _) (by positivity)
  rw [d.gammaFactor_def, d.gammaFactor_def, mul_div_mul_comm, norm_mul, d.degree_def, pow_add,
    pow_mul]
  exact mul_le_mul (h1 d.gammaR hR) (h2 d.gammaC hC) (norm_nonneg _) (by positivity)

/-! ### 3. Elementary Lower Bound on `‖Γ(z)‖` for Phragmén–Lindelöf Growth -/

private lemma norm_inv_Gamma_le_exp_of_strip {z : ℂ} (hlo : -1 / 2 ≤ z.re) (hhi : z.re ≤ 5 / 2)
    (him : 1 ≤ |z.im|) :
    ‖(Complex.Gamma z)⁻¹‖ ≤ 2 * Real.exp (Real.pi * ‖z‖) := by
  have href := Complex.Gamma_mul_Gamma_one_sub z
  have hGne : Complex.Gamma z ≠ 0 := Complex.Gamma_ne_zero fun m hm ↦ by
    have hz0 : z.im = 0 := by
      simpa only [neg_im, natCast_im, neg_zero] using congrArg Complex.im hm
    rw [hz0] at him; norm_num at him
  have h1ne : (1 : ℂ) - z ≠ 0 := fun h ↦ by
    have hz0 : z.im = 0 := by
      have h' := congrArg Complex.im h; simp only [sub_im, one_im, zero_im] at h'; linarith
    rw [hz0] at him; norm_num at him
  have h2ne : (2 : ℂ) - z ≠ 0 := fun h ↦ by
    have hz0 : z.im = 0 := by
      have h' := congrArg Complex.im h; simp only [sub_im, im_ofNat, zero_im] at h'; linarith
    rw [hz0] at him; norm_num at him
  have hshift : Complex.Gamma (3 - z) = (2 - z) * ((1 - z) * Complex.Gamma (1 - z)) := by
    rw [show (3 : ℂ) - z = (2 - z) + 1 by ring, Complex.Gamma_add_one _ h2ne,
      show (2 : ℂ) - z = (1 - z) + 1 by ring, Complex.Gamma_add_one _ h1ne]
  have hG3 : ‖Complex.Gamma (3 - z)‖ ≤ 6 := by
    have hre3 : 0 < (3 - z).re := by simp; linarith
    refine (Complex.norm_Gamma_le_Gamma_re hre3).trans ?_
    have hre_le : (3 - z).re ≤ 4 := by simp; linarith
    have hre_ge : 1 / 2 ≤ (3 - z).re := by simp; linarith
    have hG4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = ((3 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
      norm_num [Nat.factorial]
    have hlog := Real.convexOn_Gamma.2 (show (1 / 2 : ℝ) ∈ Ioi 0 by norm_num)
      (show (4 : ℝ) ∈ Ioi 0 by norm_num)
    set t : ℝ := ((3 - z).re - 1 / 2) / (7 / 2)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (by norm_num)
    have ht1 : t ≤ 1 := (div_le_one (by norm_num)).mpr (by linarith)
    have hcomb : (1 - t) * (1 / 2) + t * 4 = (3 - z).re := by dsimp only [t]; field_simp; ring
    have hcv := hlog (sub_nonneg.mpr ht1) ht0 (by ring : (1 - t) + t = 1)
    simp only [smul_eq_mul, hcomb, hG4] at hcv
    have hGhalf : Real.Gamma (1 / 2) ≤ 6 := by
      rw [Real.Gamma_one_half_eq]
      exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    nlinarith
  have h1ge : 1 ≤ ‖(1 : ℂ) - z‖ := by
    have : |(1 - z).im| = |z.im| := by simp
    exact him.trans (this ▸ Complex.abs_im_le_norm _)
  have h2ge : 1 ≤ ‖(2 : ℂ) - z‖ := by
    have : |(2 - z).im| = |z.im| := by simp
    exact him.trans (this ▸ Complex.abs_im_le_norm _)
  have hG1 : ‖Complex.Gamma (1 - z)‖ ≤ 6 := by
    have hnorm := congrArg norm hshift
    rw [norm_mul, norm_mul] at hnorm
    have hprod : 1 ≤ ‖(2 : ℂ) - z‖ * ‖(1 : ℂ) - z‖ := one_le_mul_of_one_le_of_one_le h2ge h1ge
    nlinarith [norm_nonneg (Complex.Gamma (1 - z))]
  have hsin : ‖Complex.sin ((Real.pi : ℂ) * z)‖ ≤ Real.exp (Real.pi * ‖z‖) := by
    rw [Complex.sin]
    simp only [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_two]
    have he1 : ‖Complex.exp (-((Real.pi : ℂ) * z) * I)‖ ≤ Real.exp (Real.pi * ‖z‖) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre : (-((Real.pi : ℂ) * z) * I).re = Real.pi * z.im := by simp
      rw [hre]; nlinarith [Real.pi_pos, le_abs_self z.im, Complex.abs_im_le_norm z]
    have he2 : ‖Complex.exp (((Real.pi : ℂ) * z) * I)‖ ≤ Real.exp (Real.pi * ‖z‖) := by
      rw [Complex.norm_exp]; refine Real.exp_le_exp.mpr ?_
      have hre : (((Real.pi : ℂ) * z) * I).re = -(Real.pi * z.im) := by simp
      rw [hre]; nlinarith [Real.pi_pos, neg_abs_le z.im, Complex.abs_im_le_norm z]
    have hsub := (norm_sub_le (Complex.exp (-((Real.pi : ℂ) * z) * I))
      (Complex.exp (((Real.pi : ℂ) * z) * I))).trans (add_le_add he1 he2)
    rw [div_le_iff₀ zero_lt_two]; linarith
  have hinv_eq : (Complex.Gamma z)⁻¹ =
      Complex.Gamma (1 - z) * Complex.sin ((Real.pi : ℂ) * z) / (Real.pi : ℂ) := by
    have hsin_ne : Complex.sin ((Real.pi : ℂ) * z) ≠ 0 := by
      intro hs0
      rw [hs0, div_zero] at href
      rcases mul_eq_zero.mp href with h | h
      · exact hGne h
      · exact Complex.Gamma_ne_zero (fun m hm ↦ by
          have hz0 : z.im = 0 := by
            have h' := congrArg Complex.im hm
            simp only [sub_im, one_im, neg_im, natCast_im, neg_zero] at h'; linarith
          rw [hz0] at him; norm_num at him) h
    have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [eq_div_iff hpi_ne, mul_comm]
    calc (Real.pi : ℂ) * (Complex.Gamma z)⁻¹
        = (Complex.Gamma z * Complex.Gamma (1 - z) * Complex.sin ((Real.pi : ℂ) * z)) *
            (Complex.Gamma z)⁻¹ := by rw [href, div_mul_cancel₀ _ hsin_ne]
      _ = Complex.Gamma (1 - z) * Complex.sin ((Real.pi : ℂ) * z) := by
          field_simp [hGne]
  rw [hinv_eq, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  calc ‖Complex.Gamma (1 - z)‖ * ‖Complex.sin ((Real.pi : ℂ) * z)‖ / Real.pi
      ≤ 6 * Real.exp (Real.pi * ‖z‖) / Real.pi := by gcongr
    _ ≤ 2 * Real.exp (Real.pi * ‖z‖) := by
        rw [div_le_iff₀ Real.pi_pos]
        nlinarith [Real.pi_gt_three, Real.exp_pos (Real.pi * ‖z‖)]

private lemma norm_inv_gammaFactor_le_exp {d : AnalyticLFunctionData}
    (hR : ∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) (hC : ∀ ν ∈ d.gammaC, ν = 0)
    {s : ℂ} (hlo : -1 / 2 ≤ s.re) (hhi : s.re ≤ 3 / 2) (him : 2 ≤ |s.im|) :
    ‖(d.gammaFactor s)⁻¹‖ ≤
      (2 * Real.pi ^ (5 / 4 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ)) ^ d.degree *
        Real.exp ((d.degree : ℝ) * Real.pi * (‖s‖ + 1)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  set K₀ : ℝ := 2 * Real.pi ^ (5 / 4 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ)
  have hK₀1 : 1 ≤ K₀ := by
    have h1 : (1 : ℝ) ≤ Real.pi ^ (5 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
    have h2 : (1 : ℝ) ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
    dsimp only [K₀]; nlinarith
  have hfacR : ∀ μ ∈ d.gammaR, ‖(Complex.Gammaℝ (s + μ))⁻¹‖ ≤
      K₀ * Real.exp (Real.pi * (‖s‖ + 1)) := by
    intro μ hμ
    rw [Complex.Gammaℝ_def, mul_inv, norm_mul, ← Complex.cpow_neg, neg_div, neg_neg,
      Complex.norm_cpow_eq_rpow_re_of_pos hpi]
    have hre1 : -1 / 2 ≤ ((s + μ) / 2).re := by rcases hR μ hμ with rfl | rfl <;> simp <;> linarith
    have hre2 : ((s + μ) / 2).re ≤ 5 / 4 := by rcases hR μ hμ with rfl | rfl <;> simp <;> linarith
    have him2 : 1 ≤ |((s + μ) / 2).im| := by
      rcases hR μ hμ with rfl | rfl <;>
        (simp only [add_zero, add_im, one_im, div_ofNat_im, abs_div, Nat.abs_ofNat]; linarith)
    have hnorm2 : ‖(s + μ) / 2‖ ≤ ‖s‖ + 1 := by
      have hsm : ‖s + μ‖ ≤ ‖s‖ + 1 := by
        rcases hR μ hμ with rfl | rfl
        · simp
        · exact (norm_add_le s 1).trans (by simp)
      rw [norm_div, Complex.norm_two]; linarith [norm_nonneg s]
    have hp : Real.pi ^ ((s + μ) / 2).re ≤ Real.pi ^ (5 / 4 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hre2
    have hG : ‖(Complex.Gamma ((s + μ) / 2))⁻¹‖ ≤ 2 * Real.exp (Real.pi * (‖s‖ + 1)) :=
      (norm_inv_Gamma_le_exp_of_strip hre1 (by linarith) him2).trans
        (mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, hnorm2])) zero_le_two)
    have h2pi1 : (1 : ℝ) ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) :=
      Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
    calc _ ≤ Real.pi ^ (5 / 4 : ℝ) * (2 * Real.exp (Real.pi * (‖s‖ + 1))) :=
          mul_le_mul hp hG (norm_nonneg _) (by positivity)
      _ ≤ Real.pi ^ (5 / 4 : ℝ) * (2 * Real.exp (Real.pi * (‖s‖ + 1))) *
            (2 * Real.pi) ^ (3 / 2 : ℝ) :=
          le_mul_of_one_le_right (by positivity) h2pi1
      _ = K₀ * Real.exp (Real.pi * (‖s‖ + 1)) := by dsimp only [K₀]; ring
  have hfacC : ∀ ν ∈ d.gammaC, ‖(Complex.Gammaℂ (s + ν))⁻¹‖ ≤
      K₀ ^ 2 * Real.exp (2 * Real.pi * (‖s‖ + 1)) := by
    intro ν hν
    rw [hC ν hν, add_zero, Complex.Gammaℂ_def, mul_inv, mul_inv, norm_mul, norm_mul, norm_inv,
      Complex.norm_two, ← Complex.cpow_neg, neg_neg,
      show ((2 : ℂ) * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi]
    have hp : (2 * Real.pi) ^ s.re ≤ (2 * Real.pi) ^ (3 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [Real.pi_gt_three]) hhi
    have hG := norm_inv_Gamma_le_exp_of_strip hlo (by linarith) (by linarith)
    have hexp : Real.exp (Real.pi * ‖s‖) ≤ Real.exp (2 * Real.pi * (‖s‖ + 1)) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos, norm_nonneg s])
    have hpi1 : (1 : ℝ) ≤ Real.pi ^ (5 / 4 : ℝ) :=
      Real.one_le_rpow (by linarith [Real.pi_gt_three]) (by norm_num)
    have hK_ge : (2 * Real.pi) ^ (3 / 2 : ℝ) ≤ K₀ ^ 2 := by
      have hle : (2 * Real.pi) ^ (3 / 2 : ℝ) ≤ K₀ := by
        dsimp only [K₀]; nlinarith [Real.rpow_pos_of_pos h2pi (3 / 2 : ℝ)]
      nlinarith
    calc _ ≤ 2⁻¹ * (2 * Real.pi) ^ (3 / 2 : ℝ) * (2 * Real.exp (2 * Real.pi * (‖s‖ + 1))) := by
          gcongr; exact hG.trans (mul_le_mul_of_nonneg_left hexp zero_le_two)
      _ = (2 * Real.pi) ^ (3 / 2 : ℝ) * Real.exp (2 * Real.pi * (‖s‖ + 1)) := by ring
      _ ≤ K₀ ^ 2 * Real.exp (2 * Real.pi * (‖s‖ + 1)) := by gcongr
  have hprod_bound : ∀ (m : Multiset ℂ) (B : ℝ) (f : ℂ → ℂ), 0 ≤ B →
      (∀ x ∈ m, ‖(f x)⁻¹‖ ≤ B) → ‖((m.map f).prod)⁻¹‖ ≤ B ^ m.card := by
    intro m B f hB hf
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a t ih =>
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ', mul_inv,
        norm_mul]
      exact mul_le_mul (hf a (Multiset.mem_cons_self a t))
        (ih fun x hx ↦ hf x (Multiset.mem_cons_of_mem hx)) (norm_nonneg _) hB
  rw [d.gammaFactor_def, mul_inv, norm_mul, d.degree_def, pow_add, pow_mul, Nat.cast_add,
    Nat.cast_mul, Nat.cast_ofNat, add_mul, add_mul, Real.exp_add]
  have hR_le := hprod_bound d.gammaR (K₀ * Real.exp (Real.pi * (‖s‖ + 1)))
    (fun μ ↦ Complex.Gammaℝ (s + μ)) (by positivity) hfacR
  have hC_le := hprod_bound d.gammaC (K₀ ^ 2 * Real.exp (2 * Real.pi * (‖s‖ + 1)))
    (fun ν ↦ Complex.Gammaℂ (s + ν)) (by positivity) hfacC
  rw [mul_pow, ← Real.exp_natCast_mul] at hR_le hC_le
  calc ‖((d.gammaR.map fun μ ↦ Complex.Gammaℝ (s + μ)).prod)⁻¹‖ *
        ‖((d.gammaC.map fun ν ↦ Complex.Gammaℂ (s + ν)).prod)⁻¹‖
      ≤ (K₀ ^ d.gammaR.card * Real.exp ((d.gammaR.card : ℝ) * (Real.pi * (‖s‖ + 1)))) *
          ((K₀ ^ 2) ^ d.gammaC.card * Real.exp ((d.gammaC.card : ℝ) * (2 * Real.pi * (‖s‖ + 1)))) :=
        mul_le_mul hR_le hC_le (norm_nonneg _) (by positivity)
    _ = K₀ ^ d.gammaR.card * (K₀ ^ 2) ^ d.gammaC.card *
          (Real.exp ((d.gammaR.card : ℝ) * Real.pi * (‖s‖ + 1)) *
            Real.exp (2 * (d.gammaC.card : ℝ) * Real.pi * (‖s‖ + 1))) := by
        ring_nf

/-! ### 4. Phragmén–Lindelöf Convexity Bound on `-1 / 2 ≤ Re s ≤ 3 / 2` -/

private lemma polarOrder_eq_zero_of_ne_zero_one {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {s : ℂ} (hs0 : s ≠ 0) (hs1 : s ≠ 1) : d.polarOrder s = 0 := by
  by_cases h1 : ψ.character = 1
  · rw [h.2.2.2.2.2.2.1 h1, add_apply, Finsupp.single_eq_of_ne hs0,
      Finsupp.single_eq_of_ne hs1, add_zero]
  · rw [h.2.2.2.2.2.1 h1]; simp

private lemma heckeLFunctionC_eq_lFunction {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d) :
    lFunction d = heckeLFunctionC ψ.character := by
  have hpole : ∀ s : ℂ, 1 < s.re → d.polarOrder s = 0 := fun s hs ↦
    polarOrder_eq_zero_of_ne_zero_one h (fun h0 ↦ by subst h0; norm_num at hs)
      (fun h1 ↦ by subst h1; norm_num at hs)
  rw [heckeLFunctionC_def, ← h.2.2.1]
  exact HasDirichletAgreement.lFunction_eq_meromorphicContinuation
    h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 hpole
    (fun s hs ↦ gammaFactor_ne_zero_of_re_pos h.2.2.2.1 h.2.2.2.2.1 (by linarith))

private lemma primitive_eq_one_of_character_eq_one {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} (h : ψ.character = 1) : ψ = 1 := by
  have h1 : ψ.character.induced (GlobalNumberFields.Modulus.dvd_refl ψ.conductor) =
      (1 : PrimitiveRayClassCharacter K).character.induced
        (GlobalNumberFields.Modulus.one_dvd ψ.conductor) := by
    rw [h, PrimitiveRayClassCharacter.character_one, map_one, map_one]
  exact PrimitiveRayClassCharacter.eq_of_induced_eq
    (GlobalNumberFields.Modulus.dvd_refl ψ.conductor)
    (GlobalNumberFields.Modulus.one_dvd ψ.conductor) h1

private lemma isPreconnected_halfSpace_sdiff_one {c : ℝ} (hc : c < 1) :
    IsPreconnected ({s : ℂ | c < s.re} \ {(1 : ℂ)}) := by
  set U : Set ℂ := {s : ℂ | c < s.re}
  set S1 : Set ℂ := {s : ℂ | 1 < s.re}
  set S2 : Set ℂ := {s : ℂ | c < s.re ∧ 0 < s.im}
  set S3 : Set ℂ := {s : ℂ | c < s.re ∧ s.im < 0}
  set S4 : Set ℂ := {s : ℂ | c < s.re ∧ s.re < 1}
  have hU_eq' : U \ {(1 : ℂ)} = ((S1 ∪ S2) ∪ S3) ∪ S4 := by
    ext s; simp only [U, S1, S2, S3, S4, Set.mem_sdiff, mem_ofPred_eq, mem_union]
    constructor
    · rintro ⟨hs, hne⟩
      rcases lt_trichotomy s.re 1 with hlt | heq | hgt
      · exact Or.inr ⟨hs, hlt⟩
      · rcases lt_trichotomy s.im 0 with him | him | him
        · exact Or.inl (Or.inr ⟨hs, him⟩)
        · exact absurd (Complex.ext heq him) hne
        · exact Or.inl (Or.inl (Or.inr ⟨hs, him⟩))
      · exact Or.inl (Or.inl (Or.inl hgt))
    · rintro (((h | ⟨hs, him⟩) | ⟨hs, him⟩) | ⟨hs, hlt⟩)
      · exact ⟨by linarith [hc], fun h1 ↦ by rw [h1] at h; norm_num at h⟩
      · exact ⟨hs, fun h1 ↦ by rw [h1] at him; norm_num at him⟩
      · exact ⟨hs, fun h1 ↦ by rw [h1] at him; norm_num at him⟩
      · exact ⟨hs, fun h1 ↦ by rw [h1] at hlt; norm_num at hlt⟩
  rw [hU_eq']
  have hS1 : IsPreconnected S1 := (convex_halfSpace_re_gt 1).isPreconnected
  have hS2 : IsPreconnected S2 :=
    ((convex_halfSpace_re_gt c).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have hS3 : IsPreconnected S3 :=
    ((convex_halfSpace_re_gt c).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have hS4 : IsPreconnected S4 :=
    ((convex_halfSpace_re_gt c).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have h12 : IsPreconnected (S1 ∪ S2) :=
    hS1.union' ⟨(2 : ℂ) + I, by simp [S1], by simp [S2]; linarith⟩ hS2
  have h123 : IsPreconnected ((S1 ∪ S2) ∪ S3) :=
    h12.union' ⟨(2 : ℂ) - I, Or.inl (by simp [S1]), by simp [S3]; linarith⟩ hS3
  exact h123.union' ⟨(((c + 1) / 2 : ℝ) : ℂ) + I, Or.inl (Or.inr (by simp [S2]; linarith)),
    by simp [S4]; constructor <;> linarith⟩ hS4

private lemma exists_entire_lFunction_sub_pole {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (hspec : HeckeTateSpec K ψ d)
    (h1 : ψ.character = 1) :
    ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      ∀ s : ℂ, s ≠ 1 →
        lFunction d s = H s + (NumberField.dedekindZeta_residue K : ℂ) / (s - 1) := by
  obtain ⟨G, hG, hGζ⟩ := TauCeti.exists_differentiableOn_eq_dedekindZeta_sub K
  have hψ1 := primitive_eq_one_of_character_eq_one h1
  set U : Set ℂ := {s : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < s.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hce : 1 - 1 / (Module.finrank ℚ K : ℝ) < 1 := by
    have : (0 : ℝ) < 1 / (Module.finrank ℚ K : ℝ) :=
      one_div_pos.mpr (Nat.cast_pos.mpr Module.finrank_pos)
    linarith
  have h1U : (1 : ℂ) ∈ U := by simpa [U] using hce
  have hL_eq_zeta (s : ℂ) (hs : 1 < s.re) : lFunction d s = NumberField.dedekindZeta K s := by
    rw [HasDirichletAgreement.lFunction_eq_LSeries hspec.2.2.2.2.2.2.2.1
      hspec.2.2.2.2.2.2.2.2.1 hs
      (polarOrder_eq_zero_of_ne_zero_one hspec (fun h0 ↦ by subst h0; norm_num at hs)
        (fun h0 ↦ by subst h0; norm_num at hs))
      (gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by linarith)),
      hspec.2.2.1, hψ1, PrimitiveRayClassCharacter.character_one,
      GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
      TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
  set H : ℂ → ℂ := fun s ↦ if s = 1 then G 1 else
      lFunction d s - (NumberField.dedekindZeta_residue K : ℂ) / (s - 1)
  have hHeq_U : Set.EqOn H G U := by
    have hdiff_sub : DifferentiableOn ℂ
        (fun s ↦ lFunction d s - (NumberField.dedekindZeta_residue K : ℂ) / (s - 1))
        (U \ {1}) := fun s hs ↦
      ((hspec.2.2.2.2.2.2.2.2.2.2.2.2 h1 s hs.2).differentiableAt.sub
        (differentiableAt_const _ |>.div (differentiableAt_id.sub_const 1)
          (sub_ne_zero.mpr hs.2))).differentiableWithinAt
    have hconn : IsPreconnected (U \ {(1 : ℂ)}) := isPreconnected_halfSpace_sdiff_one hce
    have h2mem : (2 : ℂ) ∈ U \ {(1 : ℂ)} :=
      ⟨by simp only [U, mem_ofPred_eq, re_ofNat]; linarith [hce], by norm_num⟩
    have hev :
        (fun s ↦ lFunction d s - (NumberField.dedekindZeta_residue K : ℂ) / (s - 1)) =ᶠ[
          𝓝 (2 : ℂ)] G := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with s hs
      rw [hL_eq_zeta s hs, hGζ s hs]
    have hEq_diff : Set.EqOn
        (fun s ↦ lFunction d s - (NumberField.dedekindZeta_residue K : ℂ) / (s - 1)) G (U \ {1}) :=
      hdiff_sub.analyticOnNhd (hUo.sdiff isClosed_singleton) |>.eqOn_of_preconnected_of_eventuallyEq
        (hG.analyticOnNhd hUo |>.mono sdiff_subset) hconn h2mem hev
    intro s hs
    by_cases hs1 : s = 1
    · subst hs1; simp [H]
    · simp only [H, ite_eq_right hs1]; exact hEq_diff ⟨hs, hs1⟩
  refine ⟨H, fun s ↦ ?_, fun s hs1 ↦ by simp only [H, ite_eq_right hs1]; ring⟩
  by_cases hs1 : s = 1
  · subst hs1
    exact (hG.differentiableAt (hUo.mem_nhds h1U)).congr_of_eventuallyEq
      (Filter.eventuallyEq_of_mem (hUo.mem_nhds h1U) fun z hz ↦ hHeq_U hz)
  · have hev : H =ᶠ[𝓝 s] fun z ↦
        lFunction d z - (NumberField.dedekindZeta_residue K : ℂ) / (z - 1) := by
      filter_upwards [isOpen_compl_singleton.mem_nhds hs1] with z hz
      exact ite_eq_right hz
    exact ((hspec.2.2.2.2.2.2.2.2.2.2.2.2 h1 s hs1).differentiableAt.sub
      (differentiableAt_const _ |>.div (differentiableAt_id.sub_const 1)
        (sub_ne_zero.mpr hs1))).congr_of_eventuallyEq hev

private lemma norm_lFunction_convexity_of_spec {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (hspec : HeckeTateSpec K ψ d) {C₁ : ℝ} (_hC₁ : 0 < C₁)
    (hdir_bdd : ∀ (w : TauCeti.UnitaryIdealWeight K) {s : ℂ}, 3 / 2 ≤ s.re →
      ‖LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s‖ ≤
        Real.exp (C₁ * (Module.finrank ℚ K : ℝ))) :
    ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 3 / 2 → s ≠ 1 →
      ‖((s - 1) / (s + 3)) * lFunction d s‖ ≤
        ((d.conductor : ℕ) : ℝ) ^ ((3 / 2 - s.re) / 2) *
          (3 * Real.exp C₁) ^ Module.finrank ℚ K * (|s.im| + 5) ^ Module.finrank ℚ K := by
  have hdeg : d.degree = Module.finrank ℚ K := hspec.1
  set n : ℕ := Module.finrank ℚ K
  have hR := hspec.2.2.2.1
  have hC := hspec.2.2.2.2.1
  have hD := hspec.2.2.2.2.2.2.2.1
  have hM := hspec.2.2.2.2.2.2.2.2.1
  have hFE := hspec.2.2.2.2.2.2.2.2.2.1
  have hFO := hspec.2.2.2.2.2.2.2.2.2.2.1
  have hL_eq_dir (z : ℂ) (hz : 1 < z.re) : lFunction d z = LSeries d.coeff z :=
    HasDirichletAgreement.lFunction_eq_LSeries hD hM hz
      (polarOrder_eq_zero_of_ne_zero_one hspec (fun h0 ↦ by subst h0; norm_num at hz)
        (fun h0 ↦ by subst h0; norm_num at hz))
      (gammaFactor_ne_zero_of_re_pos hR hC (by linarith))
  have hL_right (z : ℂ) (hz : 3 / 2 ≤ z.re) : ‖lFunction d z‖ ≤ Real.exp (C₁ * (n : ℝ)) := by
    rw [hL_eq_dir z (by linarith), hspec.2.2.1]
    exact hdir_bdd ψ.character.toUnitaryIdealWeight hz
  have hL_dual_right (z : ℂ) (hz : 3 / 2 ≤ z.re) :
      ‖LSeries d.dual.coeff z‖ ≤ Real.exp (C₁ * (n : ℝ)) := by
    have hcoeff_inv : d.dual.coeff =
        TauCeti.normCoeff K ψ.character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction := by
      funext k
      rw [d.dual_coeff, hspec.2.2.1]
      have hconj : ∀ I : (Ideal (𝓞 K))⁰,
          conj (ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction I) =
            ψ.character⁻¹.toUnitaryIdealWeight.toIdealArithmeticFunction I := fun I ↦ by
        simp only [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
          GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
        by_cases hI : ψ.conductor.IsCoprimeTo (I : Ideal (𝓞 K))
        · have hpr : Ideal.IsPrimeTo (I : Ideal (𝓞 K)) ψ.conductor.support :=
            Ideal.isPrimeTo_iff.mpr (GlobalNumberFields.Modulus.isCoprimeTo_iff.mp hI)
          rw [GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
              _ hpr,
            GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
              _ hpr]
          have hpow1 : ((ψ.character.onIdeals ⟨I.val,
              NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
                (Ideal.isPrimeTo_iff.mp hpr)⟩ : ℂ) ^
              Nat.card (GlobalNumberFields.RayClassGroup ψ.conductor)) = 1 := by
            rw [GlobalNumberFields.RayClassCharacter.onIdeals_apply, ← Units.val_pow_eq_pow_val,
              ← map_pow, pow_card_eq_one', map_one, Units.val_one]
          have hnorm1 : ‖(ψ.character.onIdeals ⟨I.val,
              NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
                (Ideal.isPrimeTo_iff.mp hpr)⟩ : ℂ)‖ = 1 := by
            have hnp : ‖(ψ.character.onIdeals ⟨I.val,
                NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
                  (Ideal.isPrimeTo_iff.mp hpr)⟩ : ℂ)‖ ^
                Nat.card (GlobalNumberFields.RayClassGroup ψ.conductor) = 1 := by
              rw [← norm_pow, hpow1, norm_one]
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · exact ne_of_lt (pow_lt_one₀ (norm_nonneg _) hlt Nat.card_pos.ne') hnp
            · exact ne_of_gt (one_lt_pow₀ hgt Nat.card_pos.ne') hnp
          have hinv : (ψ.character⁻¹.onIdeals ⟨I.val,
              NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
                (Ideal.isPrimeTo_iff.mp hpr)⟩ : ℂ) =
              ((ψ.character.onIdeals ⟨I.val,
                NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
                  (Ideal.isPrimeTo_iff.mp hpr)⟩ : ℂ))⁻¹ := by
            simp [GlobalNumberFields.RayClassCharacter.onIdeals_apply]
          rw [hinv, Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm1, one_pow]
          simp
        · have hpr : ¬ Ideal.IsPrimeTo (I : Ideal (𝓞 K)) ψ.conductor.support := fun h ↦
            hI (GlobalNumberFields.Modulus.isCoprimeTo_iff.mpr (Ideal.isPrimeTo_iff.mp h))
          rw [ψ.character.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo hpr,
            ψ.character⁻¹.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo hpr, map_zero]
      rw [TauCeti.normCoeff_eq_sum_absNormFiber, TauCeti.normCoeff_eq_sum_absNormFiber, map_sum]
      exact Finset.sum_congr rfl fun I _ ↦ hconj I
    rw [hcoeff_inv]
    exact hdir_bdd ψ.character⁻¹.toUnitaryIdealWeight hz
  have hL_neg_half (u : ℝ) :
      ‖lFunction d ((-1 / 2 : ℂ) + (u : ℂ) * I)‖ ≤
        ((d.conductor : ℕ) : ℝ) * Real.exp (C₁ * (n : ℝ)) * (|u| + 3) ^ n := by
    set w : ℂ := (-1 / 2 : ℂ) + (u : ℂ) * I
    have hw_ne0 : w ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp [w] at this
    have hw_ne1 : w ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp [w] at this; norm_num at this
    have h1w : 1 - w = (3 / 2 : ℂ) - (u : ℂ) * I := by simp [w]; ring
    have h1wc : (1 - conj w).re = 3 / 2 := by simp [w, map_ofNat]; norm_num
    have hp_w : d.polarOrder w = 0 := polarOrder_eq_zero_of_ne_zero_one hspec hw_ne0 hw_ne1
    have hp_1wc : d.polarOrder (1 - conj w) = 0 := polarOrder_eq_zero_of_ne_zero_one hspec
      (fun h ↦ by rw [h] at h1wc; norm_num at h1wc)
      (fun h ↦ by rw [h] at h1wc; norm_num at h1wc)
    have hγw : d.gammaFactor w ≠ 0 :=
      gammaFactor_ne_zero_of_neg_half_le_re hR hC (by simp [w]) hw_ne0
    have hfe := hFE.completed_eq w hp_w hp_1wc
    rw [HasMeromorphicContinuation.completed_eq_mul_lFunction hM hp_w hγw,
      hD.dual.completed_eq (1 - w) (by rw [h1w]; simp; norm_num),
      d.dual_conductor] at hfe
    have hγ_dual : d.dual.gammaFactor (1 - w) = d.gammaFactor (1 - w) := by
      have hconjR : d.gammaR.map conj = d.gammaR := by
        conv_rhs => rw [← Multiset.map_id' d.gammaR]
        exact Multiset.map_congr rfl fun μ hμ ↦ by rcases hR μ hμ with rfl | rfl <;> simp
      have hconjC : d.gammaC.map conj = d.gammaC := by
        conv_rhs => rw [← Multiset.map_id' d.gammaC]
        exact Multiset.map_congr rfl fun ν hν ↦ by rw [hC ν hν]; simp
      rw [d.dual.gammaFactor_def, d.gammaFactor_def, d.dual_gammaR, d.dual_gammaC, hconjR, hconjC]
    rw [hγ_dual] at hfe
    have hQpos : (0 : ℝ) < (d.conductor : ℕ) := Nat.cast_pos.mpr d.conductor.pos
    have hQw_ne : ((d.conductor : ℕ) : ℂ) ^ (w / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))
    have hL_eq : lFunction d w =
        d.rootNumber *
          (((d.conductor : ℕ) : ℂ) ^ ((1 - w) / 2) / ((d.conductor : ℕ) : ℂ) ^ (w / 2)) *
        (d.gammaFactor (1 - w) / d.gammaFactor w) * LSeries d.dual.coeff (1 - w) := by
      have hmul := congrArg (fun z ↦ z / (((d.conductor : ℕ) : ℂ) ^ (w / 2) * d.gammaFactor w)) hfe
      rw [mul_div_cancel_left₀ _ (mul_ne_zero hQw_ne hγw)] at hmul
      rw [hmul]; field_simp [hQw_ne, hγw]
    rw [hL_eq, norm_mul, norm_mul, norm_mul, hFE.norm_rootNumber, one_mul, norm_div,
      show ((d.conductor : ℕ) : ℂ) = (((d.conductor : ℕ) : ℝ) : ℂ) from rfl,
      Complex.norm_cpow_eq_rpow_re_of_pos hQpos, Complex.norm_cpow_eq_rpow_re_of_pos hQpos,
      ← Real.rpow_sub hQpos, h1w,
      show (((3 / 2 : ℂ) - (u : ℂ) * I) / 2).re - (w / 2).re = 1 by simp [w]; norm_num,
      Real.rpow_one]
    have hrat := hdeg ▸ norm_gammaFactor_ratio_neg_half hR hC u
    have hdual := hL_dual_right ((3 / 2 : ℂ) - (u : ℂ) * I) (by simp)
    calc ((d.conductor : ℕ) : ℝ) *
          ‖d.gammaFactor ((3 / 2 : ℂ) - (u : ℂ) * I) / d.gammaFactor w‖ *
          ‖LSeries d.dual.coeff ((3 / 2 : ℂ) - (u : ℂ) * I)‖
        ≤ ((d.conductor : ℕ) : ℝ) * (|u| + 3) ^ n * Real.exp (C₁ * (n : ℝ)) := by gcongr
      _ = ((d.conductor : ℕ) : ℝ) * Real.exp (C₁ * (n : ℝ)) * (|u| + 3) ^ n := by ring
  have hex_H : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ s : ℂ, s ≠ 1 → f s = (s - 1) * lFunction d s := by
    by_cases h1 : ψ.character = 1
    · obtain ⟨H, hHdiff, hHeq⟩ := exists_entire_lFunction_sub_pole hspec h1
      refine ⟨fun s ↦ (s - 1) * H s + (NumberField.dedekindZeta_residue K : ℂ),
        ((differentiable_id.sub_const 1).mul hHdiff).add_const _, fun s hs1 ↦ ?_⟩
      rw [hHeq s hs1, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hs1)]
    · refine ⟨fun s ↦ (s - 1) * lFunction d s,
        (differentiable_id.sub_const 1).mul (hspec.2.2.2.2.2.2.2.2.2.2.2.1 h1), fun _ _ ↦ rfl⟩
  obtain ⟨f, hf_diff, hf_eq⟩ := hex_H
  let g : ℂ → ℂ := fun s ↦ f s / (s + 3) ^ (n + 1)
  have hadd3_ge (z : ℂ) (hz : -1 / 2 ≤ z.re) : (5 / 2 : ℝ) ≤ ‖z + 3‖ := by
    have hre : (5 / 2 : ℝ) ≤ (z + 3).re := by simp; linarith
    exact hre.trans (Complex.re_le_norm _)
  have hadd3_ne (z : ℂ) (hz : -1 / 2 ≤ z.re) : z + 3 ≠ 0 :=
    norm_pos_iff.mp (by linarith [hadd3_ge z hz])
  have hdiff_g : DiffContOnCl ℂ g (Complex.re ⁻¹' Ioo (-1 / 2) (3 / 2)) := by
    have hd : DifferentiableOn ℂ g (Complex.re ⁻¹' Icc (-1 / 2) (3 / 2)) := fun z hz ↦
      ((hf_diff z).div ((differentiableAt_id.add_const 3).pow (n + 1))
        (pow_ne_zero _ (hadd3_ne z hz.1))).differentiableWithinAt
    have hcl : closure (Complex.re ⁻¹' Ioo (-1 / 2 : ℝ) (3 / 2)) ⊆
        Complex.re ⁻¹' Icc (-1 / 2) (3 / 2) :=
      (isClosed_Icc.preimage Complex.continuous_re).closure_subset_iff.mpr
        (preimage_mono Ioo_subset_Icc_self)
    exact ⟨hd.mono (preimage_mono Ioo_subset_Icc_self), hd.continuousOn.mono hcl⟩
  have hgrowth_g : ∃ A B : ℝ,
      g =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Ioo (-1 / 2) (3 / 2))]
        (fun w ↦ Real.exp (B * ‖w‖ ^ A)) := by
    obtain ⟨A₀, hA₀⟩ := TauCeti.isFiniteOrder_def.mp hFO
    have hbigE : d.entireCompletion =O[Bornology.cobounded ℂ]
        (fun w ↦ Real.exp (‖w‖ ^ (max A₀ 1 + 1))) :=
      hA₀.isBigO (lt_of_le_of_lt (le_max_left A₀ 1) (lt_add_one _))
    obtain ⟨CE, hCE⟩ := hbigE.bound
    set Kγ : ℝ := (2 * Real.pi ^ (5 / 4 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ)) ^ d.degree
    set B₀ : ℝ := (d.degree : ℝ) * Real.pi + Real.log ((d.conductor : ℕ) : ℝ) + 2
    refine ⟨max A₀ 1 + 1, 2 * B₀ + 2, Asymptotics.IsBigO.of_bound
      (max CE 1 * Kγ * Real.exp (2 * B₀ + 2)) ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards [hCE, tendsto_norm_cobounded_atTop.eventually_ge_atTop (10 : ℝ)]
      with w hEw hw10 hw_strip
    have hw_re_lo : -1 / 2 ≤ w.re := hw_strip.1.le
    have hw_re_hi : w.re ≤ 3 / 2 := hw_strip.2.le
    have hw_im : 2 ≤ |w.im| := by
      have hre_abs : |w.re| ≤ 3 / 2 := abs_le.mpr ⟨by linarith, hw_re_hi⟩
      linarith [Complex.norm_le_abs_re_add_abs_im w]
    have hw_ne0 : w ≠ 0 := fun h ↦ by rw [h, norm_zero] at hw10; linarith
    have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h, norm_one] at hw10; linarith
    have hp_w : d.polarOrder w = 0 := polarOrder_eq_zero_of_ne_zero_one hspec hw_ne0 hw_ne1
    have hγw : d.gammaFactor w ≠ 0 :=
      gammaFactor_ne_zero_of_neg_half_le_re hR hC hw_re_lo hw_ne0
    have hQw_ne : ((d.conductor : ℕ) : ℂ) ^ (w / 2) ≠ 0 :=
      Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))
    have hE_eq := hM.entireCompletion_eq hp_w
    rw [HasMeromorphicContinuation.completed_eq_mul_lFunction hM hp_w hγw] at hE_eq
    have hgw_fac : ‖g w‖ ≤ ‖d.entireCompletion w‖ *
        ‖(((d.conductor : ℕ) : ℂ) ^ (w / 2))⁻¹‖ * ‖(d.gammaFactor w)⁻¹‖ := by
      have hdiv_ge : (1 : ℝ) ≤ ‖(w + 3) ^ (n + 1)‖ := by
        rw [norm_pow]; exact one_le_pow₀ (by linarith [hadd3_ge w hw_re_lo])
      have h3ge : ‖w - 1‖ ≤ ‖w + 3‖ := by
        have h1 : ‖w - 1‖ ^ 2 = (w.re - 1) ^ 2 + w.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        have h2 : ‖w + 3‖ ^ 2 = (w.re + 3) ^ 2 + w.im ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
        exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by nlinarith)
      by_cases h1 : ψ.character = 1
      · have hpoly : d.polarPolynomial.eval w = w * (w - 1) := by
          rw [d.polarPolynomial_eval, hspec.2.2.2.2.2.2.1 h1]
          have hsupp : (Finsupp.single (0 : ℂ) 1 + Finsupp.single (1 : ℂ) 1).support = {0, 1} := by
            ext z; simp [Finsupp.mem_support_iff, eq_comm]
            by_cases hz0 : z = 0
            · subst hz0; simp
            · by_cases hz1 : z = 1
              · subst hz1; simp
              · simp [hz0, hz1]
          rw [hsupp, Finset.prod_pair (by norm_num : (0 : ℂ) ≠ 1)]
          simp [Finsupp.single_eq_of_ne (by norm_num : (1 : ℂ) ≠ 0),
            Finsupp.single_eq_of_ne (by norm_num : (0 : ℂ) ≠ 1)]
        have hfw : f w = d.entireCompletion w * w⁻¹ *
            (((d.conductor : ℕ) : ℂ) ^ (w / 2))⁻¹ * (d.gammaFactor w)⁻¹ := by
          rw [hf_eq w hw_ne1, hE_eq, hpoly]
          field_simp [hw_ne0, sub_ne_zero.mpr hw_ne1, hQw_ne, hγw]
        change ‖f w / (w + 3) ^ (n + 1)‖ ≤ _
        rw [hfw, norm_div, norm_mul, norm_mul, norm_mul, norm_inv]
        have hrat : ‖w‖⁻¹ / ‖(w + 3) ^ (n + 1)‖ ≤ 1 :=
          (div_le_one (by linarith [hdiv_ge])).mpr
            (((inv_le_one₀ (by linarith)).mpr (by linarith)).trans hdiv_ge)
        calc ‖d.entireCompletion w‖ * ‖w‖⁻¹ * ‖(((d.conductor : ℕ) : ℂ) ^ (w / 2))⁻¹‖ *
              ‖(d.gammaFactor w)⁻¹‖ / ‖(w + 3) ^ (n + 1)‖
            = (‖w‖⁻¹ / ‖(w + 3) ^ (n + 1)‖) *
                (‖d.entireCompletion w‖ * ‖(((d.conductor : ℕ) : ℂ) ^ (w / 2))⁻¹‖ *
                  ‖(d.gammaFactor w)⁻¹‖) := by ring
          _ ≤ 1 * (‖d.entireCompletion w‖ * ‖(((d.conductor : ℕ) : ℂ) ^ (w / 2))⁻¹‖ *
                ‖(d.gammaFactor w)⁻¹‖) := mul_le_mul_of_nonneg_right hrat (by positivity)
          _ = _ := one_mul _
      · have hpoly : d.polarPolynomial.eval w = 1 := by
          rw [d.polarPolynomial_eval, hspec.2.2.2.2.2.1 h1]; simp
        have hfw : f w = d.entireCompletion w * (w - 1) *
            (((d.conductor : ℕ) : ℂ) ^ (w / 2))⁻¹ * (d.gammaFactor w)⁻¹ := by
          rw [hf_eq w hw_ne1, hE_eq, hpoly]; field_simp [hQw_ne, hγw]
        change ‖f w / (w + 3) ^ (n + 1)‖ ≤ _
        rw [hfw, norm_div, norm_mul, norm_mul, norm_mul]
        have hrat : ‖w - 1‖ / ‖(w + 3) ^ (n + 1)‖ ≤ 1 := by
          rw [norm_pow, pow_succ']
          have h1n : (1 : ℝ) ≤ ‖w + 3‖ ^ n := one_le_pow₀ (by linarith [hadd3_ge w hw_re_lo])
          have hden : 0 < ‖w + 3‖ * ‖w + 3‖ ^ n := by nlinarith [hadd3_ge w hw_re_lo]
          exact (div_le_one hden).mpr (by nlinarith [hadd3_ge w hw_re_lo])
        calc ‖d.entireCompletion w‖ * ‖w - 1‖ * ‖(((d.conductor : ℕ) : ℂ) ^ (w / 2))⁻¹‖ *
              ‖(d.gammaFactor w)⁻¹‖ / ‖(w + 3) ^ (n + 1)‖
            = (‖w - 1‖ / ‖(w + 3) ^ (n + 1)‖) *
                (‖d.entireCompletion w‖ * ‖(((d.conductor : ℕ) : ℂ) ^ (w / 2))⁻¹‖ *
                  ‖(d.gammaFactor w)⁻¹‖) := by ring
          _ ≤ 1 * (‖d.entireCompletion w‖ * ‖(((d.conductor : ℕ) : ℂ) ^ (w / 2))⁻¹‖ *
                ‖(d.gammaFactor w)⁻¹‖) := mul_le_mul_of_nonneg_right hrat (by positivity)
          _ = _ := one_mul _
    have hQinv : ‖(((d.conductor : ℕ) : ℂ) ^ (w / 2))⁻¹‖ ≤
        Real.exp (Real.log ((d.conductor : ℕ) : ℝ)) := by
      have hQpos : (0 : ℝ) < (d.conductor : ℕ) := Nat.cast_pos.mpr d.conductor.pos
      have hQ1 : (1 : ℝ) ≤ (d.conductor : ℕ) := Nat.one_le_cast.mpr d.conductor.pos
      rw [norm_inv, show ((d.conductor : ℕ) : ℂ) = (((d.conductor : ℕ) : ℝ) : ℂ) from rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hQpos, ← Real.rpow_neg hQpos.le,
        Real.rpow_def_of_pos hQpos]
      refine Real.exp_le_exp.mpr ?_
      have hre : -(w / 2).re ≤ 1 := by simp; linarith
      nlinarith [Real.log_nonneg hQ1]
    have hγinv := norm_inv_gammaFactor_le_exp hR hC hw_re_lo hw_re_hi hw_im
    have hE_norm : ‖d.entireCompletion w‖ ≤ max CE 1 * Real.exp (‖w‖ ^ (max A₀ 1 + 1)) := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le] at hEw
      exact hEw.trans (mul_le_mul_of_nonneg_right (le_max_left CE 1) (Real.exp_pos _).le)
    have hgw : ‖g w‖ ≤ max CE 1 * Kγ *
        Real.exp (‖w‖ ^ (max A₀ 1 + 1) + Real.log ((d.conductor : ℕ) : ℝ) +
          (d.degree : ℝ) * Real.pi * (‖w‖ + 1)) := by
      refine hgw_fac.trans ?_
      rw [Real.exp_add, Real.exp_add]
      calc ‖d.entireCompletion w‖ * ‖(((d.conductor : ℕ) : ℂ) ^ (w / 2))⁻¹‖ * ‖(d.gammaFactor w)⁻¹‖
          ≤ (max CE 1 * Real.exp (‖w‖ ^ (max A₀ 1 + 1))) *
              Real.exp (Real.log ((d.conductor : ℕ) : ℝ)) *
              (Kγ * Real.exp ((d.degree : ℝ) * Real.pi * (‖w‖ + 1))) := by gcongr
        _ = _ := by ring
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, mul_assoc, ← Real.exp_add]
    refine hgw.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity))
    have hpow1 : ‖w‖ ≤ ‖w‖ ^ (max A₀ 1 + 1) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : (1 : ℝ) ≤ ‖w‖)
        (by linarith [le_max_right A₀ 1] : (1 : ℝ) ≤ max A₀ 1 + 1)
    have hpow2 : (1 : ℝ) ≤ ‖w‖ ^ (max A₀ 1 + 1) := by linarith
    have hlogQ_nn : 0 ≤ Real.log ((d.conductor : ℕ) : ℝ) :=
      Real.log_nonneg (Nat.one_le_cast.mpr d.conductor.pos)
    have hdegpi_nn : 0 ≤ (d.degree : ℝ) * Real.pi := by positivity
    have h1 : (d.degree : ℝ) * Real.pi * (‖w‖ + 1) ≤
        2 * ((d.degree : ℝ) * Real.pi) * ‖w‖ ^ (max A₀ 1 + 1) := by nlinarith
    have h2 : Real.log ((d.conductor : ℕ) : ℝ) ≤
        Real.log ((d.conductor : ℕ) : ℝ) * ‖w‖ ^ (max A₀ 1 + 1) := by nlinarith
    dsimp only [B₀]
    nlinarith
  have hratio_edge (w : ℂ) (hlo : -1 / 2 ≤ w.re) (hhi : w.re ≤ 3 / 2) :
      ‖w - 1‖ / ‖w + 3‖ ≤ 1 := by
    have h1 : ‖w - 1‖ ^ 2 = (w.re - 1) ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    have h2 : ‖w + 3‖ ^ 2 = (w.re + 3) ^ 2 + w.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
    exact (div_le_one (by linarith [hadd3_ge w hlo])).mpr
      (le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) (by nlinarith))
  have hline_left : ∀ w : ℂ, w.re = -1 / 2 →
      ‖g w‖ ≤ ((d.conductor : ℕ) : ℝ) * (3 * Real.exp C₁) ^ n := by
    intro w hw
    have hw_eq : w = (-1 / 2 : ℂ) + (w.im : ℂ) * I := by
      apply Complex.ext <;> simp [hw]
    have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h] at hw; norm_num at hw
    change ‖f w / (w + 3) ^ (n + 1)‖ ≤ _
    rw [hf_eq w hw_ne1, norm_div, norm_mul, norm_pow, pow_succ',
      show ‖w - 1‖ * ‖lFunction d w‖ / (‖w + 3‖ * ‖w + 3‖ ^ n) =
        (‖w - 1‖ / ‖w + 3‖) * (‖lFunction d w‖ / ‖w + 3‖ ^ n) by ring]
    have h1 := hratio_edge w (by linarith) (by linarith)
    have hL : ‖lFunction d w‖ ≤
        ((d.conductor : ℕ) : ℝ) * Real.exp (C₁ * (n : ℝ)) * (|w.im| + 3) ^ n := by
      simpa only [← hw_eq] using hL_neg_half w.im
    have h2 : (|w.im| + 3) ≤ 3 * ‖w + 3‖ := by
      have hre : (5 / 2 : ℝ) ≤ ‖w + 3‖ := hadd3_ge w (by linarith)
      have him : |w.im| ≤ ‖w + 3‖ := by simpa using Complex.abs_im_le_norm (w + 3)
      linarith
    have hden_pos : 0 < ‖w + 3‖ ^ n := pow_pos (by linarith [hadd3_ge w (by linarith)]) n
    have h3n : (|w.im| + 3) ^ n / ‖w + 3‖ ^ n ≤ 3 ^ n := by
      rw [div_le_iff₀ hden_pos, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) h2 n
    calc (‖w - 1‖ / ‖w + 3‖) * (‖lFunction d w‖ / ‖w + 3‖ ^ n)
        ≤ 1 * ((((d.conductor : ℕ) : ℝ) * Real.exp (C₁ * (n : ℝ)) * (|w.im| + 3) ^ n) /
            ‖w + 3‖ ^ n) :=
          mul_le_mul h1 (div_le_div_of_nonneg_right hL hden_pos.le) (by positivity) zero_le_one
      _ = ((d.conductor : ℕ) : ℝ) * Real.exp (C₁ * (n : ℝ)) * ((|w.im| + 3) ^ n / ‖w + 3‖ ^ n) := by
          ring
      _ ≤ ((d.conductor : ℕ) : ℝ) * Real.exp (C₁ * (n : ℝ)) * 3 ^ n := by gcongr
      _ = ((d.conductor : ℕ) : ℝ) * (3 * Real.exp C₁) ^ n := by
          rw [mul_pow, ← Real.exp_natCast_mul]; ring_nf
  have hline_right : ∀ w : ℂ, w.re = 3 / 2 → ‖g w‖ ≤ (3 * Real.exp C₁) ^ n := by
    intro w hw
    have hw_ne1 : w ≠ 1 := fun h ↦ by rw [h] at hw; norm_num at hw
    change ‖f w / (w + 3) ^ (n + 1)‖ ≤ _
    rw [hf_eq w hw_ne1, norm_div, norm_mul, norm_pow, pow_succ',
      show ‖w - 1‖ * ‖lFunction d w‖ / (‖w + 3‖ * ‖w + 3‖ ^ n) =
        (‖w - 1‖ / ‖w + 3‖) * (‖lFunction d w‖ / ‖w + 3‖ ^ n) by ring]
    have h1 := hratio_edge w (by linarith) (by linarith)
    have hL := hL_right w (by linarith)
    have hden1 : 1 ≤ ‖w + 3‖ ^ n := one_le_pow₀ (by linarith [hadd3_ge w (by linarith)])
    have h3 : (1 : ℝ) ≤ 3 ^ n := one_le_pow₀ (by norm_num)
    calc (‖w - 1‖ / ‖w + 3‖) * (‖lFunction d w‖ / ‖w + 3‖ ^ n)
        ≤ 1 * (Real.exp (C₁ * (n : ℝ)) / 1) :=
          mul_le_mul h1 (div_le_div₀ (Real.exp_pos _).le hL zero_lt_one hden1)
            (by positivity) zero_le_one
      _ = Real.exp (C₁ * (n : ℝ)) := by ring
      _ ≤ (3 * Real.exp C₁) ^ n := by
          rw [mul_pow, ← Real.exp_natCast_mul, mul_comm (n : ℝ) C₁]
          nlinarith [Real.exp_pos (C₁ * (n : ℝ))]
  intro s hlo hhi hs1
  have hinterp := TauCeti.PhragmenLindelof.norm_le_interp_of_isBigO_exp_rpow
    (by norm_num : (-1 / 2 : ℝ) < 3 / 2) hdiff_g hgrowth_g hline_left hline_right ⟨hlo, hhi⟩
  set θ : ℝ := (s.re - (-1 / 2)) / ((3 / 2 : ℝ) - (-1 / 2))
  have h1θ : 1 - θ = (3 / 2 - s.re) / 2 := by dsimp only [θ]; ring
  have hQnn : (0 : ℝ) ≤ ((d.conductor : ℕ) : ℝ) := Nat.cast_nonneg _
  have hCnn : (0 : ℝ) ≤ (3 * Real.exp C₁) ^ n := by positivity
  have hCpos : (0 : ℝ) < (3 * Real.exp C₁) ^ n := by positivity
  have hprod : (((d.conductor : ℕ) : ℝ) * (3 * Real.exp C₁) ^ n) ^ (1 - θ) *
      ((3 * Real.exp C₁) ^ n) ^ θ =
      ((d.conductor : ℕ) : ℝ) ^ ((3 / 2 - s.re) / 2) * (3 * Real.exp C₁) ^ n := by
    rw [Real.mul_rpow hQnn hCnn, mul_assoc, ← Real.rpow_add hCpos, sub_add_cancel, Real.rpow_one,
      h1θ]
  change ‖f s / (s + 3) ^ (n + 1)‖ ≤ _ at hinterp
  rw [hf_eq s hs1, norm_div, norm_pow, pow_succ', ← div_div, ← norm_div,
    show (s - 1) * lFunction d s / (s + 3) = ((s - 1) / (s + 3)) * lFunction d s by ring,
    div_le_iff₀ (pow_pos (by linarith [hadd3_ge s hlo]) n)] at hinterp
  rw [hprod] at hinterp
  have hs3 : ‖s + 3‖ ≤ |s.im| + 5 := by
    have htri := Complex.norm_le_abs_re_add_abs_im (s + 3)
    have hre : |(s + 3).re| ≤ 5 := by
      simp only [add_re, re_ofNat]; rw [abs_le]; constructor <;> linarith
    have him : |(s + 3).im| = |s.im| := by simp
    linarith
  exact hinterp.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hs3 n) (by positivity))

/-- On `Re s ≥ 1 / 2`, the Euler correction deleting primes of `𝔪` is bounded by `N(𝔪_f)`. -/
theorem norm_eulerCorrection_le_absNorm {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    {s : ℂ} (hs : 1 / 2 ≤ s.re) :
    ‖(PrimitiveRayClassCharacter.of χ).character.eulerCorrection 𝔪 s‖ ≤
      (Ideal.absNorm 𝔪.finitePart : ℝ) := by
  rw [(PrimitiveRayClassCharacter.of χ).character.eulerCorrection_eq_prod_support, norm_prod]
  have hsupp : ∏ v ∈ 𝔪.support, Ideal.absNorm v.asIdeal ≤ Ideal.absNorm 𝔪.finitePart := by
    have hfin : 𝔪.finitePart = ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        v.asIdeal ^ multiplicity v.asIdeal 𝔪.finitePart :=
      (Ideal.finprod_heightOneSpectrum_pow_multiplicity 𝔪.finitePart_ne_bot).symm
    have hs' : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) ↦
        v.asIdeal ^ multiplicity v.asIdeal 𝔪.finitePart) ⊆ (𝔪.support : Set _) := by
      intro v hv
      rw [Function.mem_mulSupport] at hv
      rw [Finset.mem_coe, GlobalNumberFields.Modulus.mem_support_iff_exponent_ne_zero,
        GlobalNumberFields.Modulus.exponent_eq_multiplicity]
      exact fun h0 ↦ hv (by rw [h0, pow_zero])
    rw [finprod_eq_prod_of_mulSupport_subset _ hs'] at hfin
    have hnorm : Ideal.absNorm 𝔪.finitePart =
        ∏ v ∈ 𝔪.support, Ideal.absNorm v.asIdeal ^ 𝔪.exponent v := by
      rw [hfin, map_prod]
      exact Finset.prod_congr rfl fun v _ ↦ by
        rw [map_pow, GlobalNumberFields.Modulus.exponent_eq_multiplicity]
    rw [hnorm]
    gcongr with v hv
    exact le_self_pow₀ (Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot))
      (Nat.pos_iff_ne_zero.mp (GlobalNumberFields.Modulus.exponent_pos_of_mem_support hv))
  have hterm (v : HeightOneSpectrum (𝓞 K)) :
      ‖1 - (PrimitiveRayClassCharacter.of χ).character.toMultiplicativeIdealWeight v.asIdeal *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ (Ideal.absNorm v.asIdeal : ℝ) := by
    have h2 : (2 : ℝ) ≤ (Ideal.absNorm v.asIdeal : ℝ) := TauCeti.two_le_absNorm_asIdeal_real v
    have hpow : ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤ 1 := by
      rw [Complex.cpow_neg, norm_inv, Complex.norm_natCast_cpow_of_pos
        (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp v.ne_bot))]
      exact (inv_le_one₀ (Real.rpow_pos_of_pos (by linarith) _)).mpr
        (Real.one_le_rpow (by linarith) (by linarith))
    have hw1 :
        ‖(PrimitiveRayClassCharacter.of χ).character.toMultiplicativeIdealWeight v.asIdeal‖ ≤
          1 := by
      simpa using
        (PrimitiveRayClassCharacter.of χ).character.toUnitaryIdealWeight.norm_le_one v.asIdeal
    calc ‖1 - (PrimitiveRayClassCharacter.of χ).character.toMultiplicativeIdealWeight v.asIdeal *
            (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖
        ≤ 1 + ‖(PrimitiveRayClassCharacter.of χ).character.toMultiplicativeIdealWeight v.asIdeal‖ *
            ‖(Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ :=
          (norm_sub_le (1 : ℂ) _).trans (by rw [norm_one, norm_mul])
      _ ≤ 1 + 1 * 1 := by gcongr
      _ ≤ (Ideal.absNorm v.asIdeal : ℝ) := by linarith
  have hprod_le : ∏ v ∈ 𝔪.support,
      ‖1 - (PrimitiveRayClassCharacter.of χ).character.toMultiplicativeIdealWeight v.asIdeal *
        (Ideal.absNorm v.asIdeal : ℂ) ^ (-s)‖ ≤
      ∏ v ∈ 𝔪.support, (Ideal.absNorm v.asIdeal : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) (fun v _ ↦ hterm v)
  refine hprod_le.trans ?_
  rw [← Nat.cast_prod]; exact_mod_cast hsupp

/-- **Strip convexity package** for any primitive ray class character `ψ` satisfying the
Hecke–Tate analytic specification: gives `d.lFunction = heckeLFunctionC ψ.character`,
an entire decomposition `d.lFunction s = H s + ρ_K / (s - 1)` when `ψ = 1`, and the
`n`-uniform convexity bound on `Re s ≥ 1 / 2` away from `s = 1`. -/
theorem hecke_strip_convexity_of_tate {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (hspec :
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
      (ψ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s))
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hdir_bdd : ∀ (w : TauCeti.UnitaryIdealWeight K) {s : ℂ}, 3 / 2 ≤ s.re →
      ‖LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s‖ ≤
        Real.exp (C₁ * (Module.finrank ℚ K : ℝ))) :
    lFunction d = heckeLFunctionC ψ.character ∧
    (ψ.character = 1 → ∃ H : ℂ → ℂ, Differentiable ℂ H ∧
      ∀ s : ℂ, s ≠ 1 →
        lFunction d s = H s + (NumberField.dedekindZeta_residue K : ℂ) / (s - 1)) ∧
    (∀ s : ℂ, 1 / 2 ≤ s.re → (s.re = 1 / 2 ∨ 1 ≤ |s.im|) →
      ‖lFunction d s‖ ≤
        7 * ((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
          (3 * Real.exp C₁) ^ Module.finrank ℚ K * (|s.im| + 5) ^ Module.finrank ℚ K) := by
  refine ⟨heckeLFunctionC_eq_lFunction hspec, exists_entire_lFunction_sub_pole hspec,
    fun s hlo havoid ↦ ?_⟩
  set n : ℕ := Module.finrank ℚ K
  have hQ1 : (1 : ℝ) ≤ (d.conductor : ℕ) := Nat.one_le_cast.mpr d.conductor.pos
  by_cases h32 : 3 / 2 ≤ s.re
  · have hL_eq : lFunction d s = LSeries d.coeff s :=
      HasDirichletAgreement.lFunction_eq_LSeries hspec.2.2.2.2.2.2.2.1
        hspec.2.2.2.2.2.2.2.2.1 (by linarith)
        (polarOrder_eq_zero_of_ne_zero_one hspec (fun h ↦ by subst h; norm_num at h32)
          (fun h ↦ by subst h; norm_num at h32))
        (gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by linarith))
    rw [hL_eq, hspec.2.2.1]
    have hb := hdir_bdd ψ.character.toUnitaryIdealWeight h32
    have hQhalf : (1 : ℝ) ≤ ((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
      Real.one_le_rpow hQ1 (by norm_num)
    have h3n : (1 : ℝ) ≤ (3 : ℝ) ^ n := one_le_pow₀ (by norm_num)
    have h5n : (1 : ℝ) ≤ (|s.im| + 5) ^ n := one_le_pow₀ (by linarith [abs_nonneg s.im])
    have heq : Real.exp (C₁ * (n : ℝ)) = (Real.exp C₁) ^ n := by
      rw [← Real.exp_natCast_mul]; ring_nf
    rw [heq] at hb
    rw [mul_pow]
    have hpos : (0 : ℝ) ≤ (Real.exp C₁) ^ n := by positivity
    calc ‖LSeries (TauCeti.normCoeff K
            ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s‖
        ≤ (Real.exp C₁) ^ n := hb
      _ = 1 * 1 * (1 * (Real.exp C₁) ^ n) * 1 := by ring
      _ ≤ 7 * ((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            (3 ^ n * (Real.exp C₁) ^ n) * (|s.im| + 5) ^ n := by
          gcongr; norm_num
  · push Not at h32
    have hs1 : s ≠ 1 := by
      intro h; subst h
      rcases havoid with h1 | h2
      · norm_num at h1
      · norm_num at h2
    have hconv := norm_lFunction_convexity_of_spec hspec hC₁ hdir_bdd s (by linarith) h32.le hs1
    have hratio : ‖(s + 3) / (s - 1)‖ ≤ 7 := by
      rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr hs1))]
      have hsq1 : ‖s + 3‖ ^ 2 = (s.re + 3) ^ 2 + s.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      have hsq2 : ‖s - 1‖ ^ 2 = (s.re - 1) ^ 2 + s.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, hsq1, hsq2]
      rcases havoid with hre | him
      · rw [hre]; nlinarith [sq_nonneg s.im]
      · have him2 : 1 ≤ s.im ^ 2 := by rw [← sq_abs s.im]; nlinarith [abs_nonneg s.im]
        nlinarith [sq_nonneg (s.re - 1)]
    have hQexp :
        ((d.conductor : ℕ) : ℝ) ^ ((3 / 2 - s.re) / 2) ≤ ((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hQ1 (by linarith)
    have hrew : lFunction d s = ((s + 3) / (s - 1)) * (((s - 1) / (s + 3)) * lFunction d s) := by
      have hs3 : s + 3 ≠ 0 := fun h ↦ by have := congrArg Complex.re h; simp at this; linarith
      field_simp [sub_ne_zero.mpr hs1, hs3]
    rw [hrew, norm_mul]
    calc ‖(s + 3) / (s - 1)‖ * ‖((s - 1) / (s + 3)) * lFunction d s‖
        ≤ 7 * (((d.conductor : ℕ) : ℝ) ^ ((3 / 2 - s.re) / 2) *
            (3 * Real.exp C₁) ^ n * (|s.im| + 5) ^ n) :=
          mul_le_mul hratio hconv (norm_nonneg _) (by norm_num)
      _ = 7 * ((d.conductor : ℕ) : ℝ) ^ ((3 / 2 - s.re) / 2) *
            (3 * Real.exp C₁) ^ n * (|s.im| + 5) ^ n := by ring
      _ ≤ 7 * ((d.conductor : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
            (3 * Real.exp C₁) ^ n * (|s.im| + 5) ^ n := by gcongr

end TauCeti.LFunctions
