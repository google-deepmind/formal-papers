/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.LaplaceWeight
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.StripBounds

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import TauCeti.Analysis.Calculus.ContDiff.PiecewiseC1On.AbsolutelyContinuous
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.LogDeriv
import TauCeti.Analysis.Contour.Winding.Number.Rectangle
import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Logarithm.VonMangoldtCoeff
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Rat
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.Global.RayClass.Character.Cancellation

/-!
# Smooth Explicit Formula for Primitive Ray-Class Hecke `L`-Functions

This module proves `TauCeti.LFunctions.hecke_smooth_explicit_formula`, the smooth contour explicit
formula for every ray-class character `χ` mod `𝔪` of a number field `K`, admissible contour weight
`f : ℝ → ℝ`, and `x > 1`, from the Hecke–Tate analytic continuation hypothesis `hHT`.

## Main result

* `TauCeti.LFunctions.hecke_smooth_explicit_formula`
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Real

namespace TauCeti.LFunctions

open PaperLib.LSeries

/-! ### 1. Hecke–Tate Local-Order and Dirichlet-Series Helpers -/

private abbrev HeckeTateSpec (K : Type) [Field K] [NumberField K]
    (ψ : PrimitiveRayClassCharacter K) (d : AnalyticLFunctionData) : Prop :=
  d.degree = Module.finrank ℚ K ∧
  (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm ψ.conductor.finitePart ∧
  d.coeff = TauCeti.normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
  (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧ (∀ ν ∈ d.gammaC, ν = 0) ∧
  (ψ.character ≠ 1 → d.polarOrder = 0) ∧
  (ψ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
  d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
  d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
  (ψ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
  (ψ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)

private lemma primitiveCharacter_eq_one_iff {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪) :
    (PrimitiveRayClassCharacter.of χ).character = 1 ↔ χ = 1 :=
  ⟨fun h ↦ by rw [← PrimitiveRayClassCharacter.induced_character_of χ, h, map_one],
   by rintro rfl; rw [PrimitiveRayClassCharacter.of_one, PrimitiveRayClassCharacter.character_one]⟩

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
    polarOrder_eq_zero_of_ne_zero_one h (fun h0 ↦ by rw [h0] at hs; norm_num at hs)
      (fun h1 ↦ by rw [h1] at hs; norm_num at hs)
  rw [heckeLFunctionC_def, ← h.2.2.1]
  exact HasDirichletAgreement.lFunction_eq_meromorphicContinuation h.2.2.2.2.2.2.2.1
    h.2.2.2.2.2.2.2.2.1 hpole fun s hs ↦
      gammaFactor_ne_zero_of_re_pos h.2.2.2.1 h.2.2.2.2.1 (by linarith)

private lemma lFunction_eq_LSeries_of_one_lt_re {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {s : ℂ} (hs : 1 < s.re) :
    lFunction d s = LSeries (TauCeti.normCoeff K
      ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  rw [← h.2.2.1]
  exact HasDirichletAgreement.lFunction_eq_LSeries h.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1 hs
    (polarOrder_eq_zero_of_ne_zero_one h (fun h0 ↦ by rw [h0] at hs; norm_num at hs)
      (fun h1 ↦ by rw [h1] at hs; norm_num at hs))
    (gammaFactor_ne_zero_of_re_pos h.2.2.2.1 h.2.2.2.2.1 (by linarith))

private lemma lFunction_ne_zero_of_one_le_re {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {s : ℂ} (hs : 1 ≤ s.re) (hs1 : ψ.character = 1 → s ≠ 1) : lFunction d s ≠ 0 := by
  have hspec := h
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hL0, hL1⟩ := h
  by_cases h1 : ψ.character = 1
  · have hne1 : s ≠ 1 := hs1 h1
    have hψ1 : ψ = 1 := PrimitiveRayClassCharacter.eq_of_induced_eq
      (GlobalNumberFields.Modulus.dvd_refl ψ.conductor)
      (GlobalNumberFields.Modulus.one_dvd ψ.conductor)
      (by rw [h1, PrimitiveRayClassCharacter.character_one, map_one, map_one])
    have hdir_zeta (z : ℂ) (hz : 1 < z.re) : lFunction d z = NumberField.dedekindZeta K z := by
      rw [lFunction_eq_LSeries_of_one_lt_re hspec hz, hψ1, PrimitiveRayClassCharacter.character_one,
        GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
        TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
        TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]
    rcases hs.eq_or_lt with hre1 | hre_gt
    · exact TauCeti.ne_zero_of_eqOn_dedekindZeta hre1.symm hne1 (hL1 h1 s hne1).differentiableAt
        (fun z hz ↦ hdir_zeta z hz)
    · have hsum : Summable (TauCeti.idealTerm K
          ψ.character.toMultiplicativeIdealWeight.toIdealArithmeticFunction s) := by
        rw [← GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight,
          ← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val]
        exact TauCeti.summable_idealTerm_of_unitary_of_one_lt_re
          ψ.character.toUnitaryIdealWeight hre_gt
      rw [lFunction_eq_LSeries_of_one_lt_re hspec hre_gt,
        TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val,
        GlobalNumberFields.RayClassCharacter.val_toUnitaryIdealWeight]
      exact ψ.character.toMultiplicativeIdealWeight.LSeries_ne_zero_of_summable_idealTerm hsum
  · have hcanc := GlobalNumberFields.RayClassCharacter.hasCancellation_toUnitaryIdealWeight h1
    set U : Set ℂ := {z : ℂ | 1 - 1 / (Module.finrank ℚ K : ℝ) < z.re}
    have ha1 : AnalyticOnNhd ℂ (lFunction d) U := fun z _ ↦ (hL0 h1).analyticAt z
    have ha2 : AnalyticOnNhd ℂ
        (TauCeti.continuedLFunctionOfWeight ψ.character.toUnitaryIdealWeight) U :=
      (TauCeti.differentiableOn_continuedLFunctionOfWeight hcanc).analyticOnNhd
        (isOpen_lt continuous_const Complex.continuous_re)
    have hev2 : lFunction d =ᶠ[𝓝 (2 : ℂ)]
        TauCeti.continuedLFunctionOfWeight ψ.character.toUnitaryIdealWeight := by
      filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with z hz
      rw [lFunction_eq_LSeries_of_one_lt_re hspec hz,
        TauCeti.continuedLFunctionOfWeight_eq_LSeries _ hz]
    have heqU := ha1.eqOn_of_preconnected_of_eventuallyEq ha2
      (convex_halfSpace_re_gt (1 - 1 / (Module.finrank ℚ K : ℝ))).isPreconnected
      ((TauCeti.cancellationExponent_lt_one (K := K)).trans (by norm_num)) hev2
    rw [heqU ((TauCeti.cancellationExponent_lt_one (K := K)).trans_le hs)]
    exact ClassFieldTheory.continuedLFunctionOfWeight_rayClassCharacter_ne_zero h1 hs

private lemma entireCompletion_ne_zero_of_one_le_re {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {s : ℂ} (hs : 1 ≤ s.re) : d.entireCompletion s ≠ 0 := by
  have hM := h.2.2.2.2.2.2.2.2.1
  have hγ : d.gammaFactor s ≠ 0 := gammaFactor_ne_zero_of_re_pos h.2.2.2.1 h.2.2.2.2.1 (by linarith)
  by_cases hs1 : ψ.character = 1 ∧ s = 1
  · exact hM.entireCompletion_ne_zero_of_pole (by rw [h.2.2.2.2.2.2.1 hs1.1, hs1.2]; simp)
  · have hps : d.polarOrder s = 0 := by
      by_cases h1 : ψ.character = 1
      · exact polarOrder_eq_zero_of_ne_zero_one h (fun h0 ↦ by rw [h0] at hs; norm_num at hs)
          (fun h' ↦ hs1 ⟨h1, h'⟩)
      · rw [h.2.2.2.2.2.1 h1]; simp
    rw [hM.entireCompletion_eq hps,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hM hps hγ]
    exact mul_ne_zero (by rwa [Ne, d.polarPolynomial_eval_eq_zero_iff, not_not])
      (mul_ne_zero (mul_ne_zero
        (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))) hγ)
        (lFunction_ne_zero_of_one_le_re h hs fun h1 h' ↦ hs1 ⟨h1, h'⟩))

private lemma entireCompletion_ne_zero_of_re_le_zero {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {s : ℂ} (hs : s.re ≤ 0) : d.entireCompletion s ≠ 0 :=
  h.2.2.2.2.2.2.2.2.2.1.entireCompletion_ne_zero_of_re_nonpos h.2.2.2.2.2.2.2.2.1
    (fun _ hz ↦ entireCompletion_ne_zero_of_one_le_re h hz) hs

private lemma ord_entireCompletion_pos_of_eq_zero {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {ρ : ℂ} (hρ : d.entireCompletion ρ = 0) : 1 ≤ analyticOrderNatAt d.entireCompletion ρ := by
  have hE_diff := h.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion
  have hE_an : AnalyticOnNhd ℂ d.entireCompletion Set.univ := fun z _ ↦ hE_diff.analyticAt z
  have hntop : analyticOrderAt d.entireCompletion ρ ≠ ⊤ := fun htop ↦
    entireCompletion_ne_zero_of_re_le_zero h (by simp)
      (hE_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ ρ) (analyticOrderAt_eq_top.mp htop) (mem_univ 0))
  have hne0 : analyticOrderAt d.entireCompletion ρ ≠ 0 := by
    rw [Ne, (hE_diff.analyticAt ρ).analyticOrderAt_eq_zero]; exact not_not.mpr hρ
  cases ho : analyticOrderAt d.entireCompletion ρ with
  | top => exact absurd ho hntop
  | coe k =>
    simp only [analyticOrderNatAt, ho, ENat.toNat_natCast]
    exact Nat.pos_of_ne_zero fun hk ↦ hne0 (by simp [ho, hk])

private lemma analyticOrderNatAt_entireCompletion_eq_lFunction {K : Type} [Field K]
    [NumberField K] {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (h : HeckeTateSpec K ψ d) {ρ : ℂ} (hρ_re : 0 < ρ.re) (hρp : d.polarOrder ρ = 0) :
    (d.entireCompletion ρ = 0 ↔ lFunction d ρ = 0) ∧
    analyticOrderNatAt d.entireCompletion ρ = analyticOrderNatAt (lFunction d) ρ ∧
    (MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat =
      analyticOrderNatAt d.entireCompletion ρ := by
  have hM := h.2.2.2.2.2.2.2.2.1
  have hγ : d.gammaFactor ρ ≠ 0 := gammaFactor_ne_zero_of_re_pos h.2.2.2.1 h.2.2.2.2.1 hρ_re
  let u : ℂ → ℂ := fun z ↦
    d.polarPolynomial.eval z * (((d.conductor : ℕ) : ℂ) ^ (z / 2) * d.gammaFactor z)
  have hu_an : AnalyticAt ℂ u ρ :=
    (AnalyticOnNhd.eval_polynomial d.polarPolynomial ρ trivial).mul
      ((((differentiable_id.div_const 2).const_cpow
        (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))).analyticAt ρ).mul
        (d.analyticAt_gammaFactor hγ))
  have hu_ne : u ρ ≠ 0 := mul_ne_zero
    (by rwa [Ne, d.polarPolynomial_eval_eq_zero_iff, not_not])
    (mul_ne_zero (Complex.cpow_ne_zero_iff.mpr
      (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))) hγ)
  have hev_p : ∀ᶠ z in 𝓝 ρ, d.polarOrder z = 0 := by
    filter_upwards [(d.polarOrder.support.finite_toSet.isClosed.isOpen_compl).mem_nhds
      (by simp [hρp])] with z hz; simpa using hz
  have hev : d.entireCompletion =ᶠ[𝓝 ρ] fun z ↦ u z * lFunction d z := by
    filter_upwards [hev_p, (d.analyticAt_gammaFactor hγ).continuousAt.eventually_ne hγ]
      with z hzp hzγ
    rw [hM.entireCompletion_eq hzp,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hM hzp hzγ]
    dsimp only [u]; ring
  have hL_an : AnalyticAt ℂ (lFunction d) ρ :=
    HasMeromorphicContinuation.analyticAt_lFunction_of_polarOrder_eq_zero hM hρp
  have hE_ord : analyticOrderAt d.entireCompletion ρ = analyticOrderAt (lFunction d) ρ := by
    rw [analyticOrderAt_congr hev, show (fun z ↦ u z * lFunction d z) = u * lFunction d from rfl,
      analyticOrderAt_mul hu_an hL_an, hu_an.analyticOrderAt_eq_zero.mpr hu_ne, zero_add]
  have hE_an : AnalyticOnNhd ℂ d.entireCompletion Set.univ :=
    fun z _ ↦ hM.differentiable_entireCompletion.analyticAt z
  have hE_ntop : analyticOrderAt d.entireCompletion ρ ≠ ⊤ := fun htop ↦
    entireCompletion_ne_zero_of_re_le_zero h (by simp)
      (hE_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (mem_univ ρ)
        (analyticOrderAt_eq_top.mp htop) (mem_univ 0))
  have hdiv : (MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat =
      analyticOrderNatAt d.entireCompletion ρ := by
    rw [MeromorphicOn.divisor_apply (meromorphicOn_lFunction d) (mem_univ ρ),
      hL_an.meromorphicOrderAt_eq, ← hE_ord]
    cases ho : analyticOrderAt d.entireCompletion ρ with
    | top => exact absurd ho hE_ntop
    | coe n => simp [analyticOrderNatAt, ho]
  exact ⟨by rw [hev.eq_of_nhds, mul_eq_zero, or_iff_right hu_ne],
    by simp only [analyticOrderNatAt, hE_ord], hdiv⟩

private lemma meromorphicOrderAt_lFunction_one_of_eq_one {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    (h1 : ψ.character = 1) :
    meromorphicOrderAt (lFunction d) 1 = ((-1 : ℤ) : WithTop ℤ) := by
  have hP1 := h.2.2.2.2.2.2.1 h1
  have hM := h.2.2.2.2.2.2.2.2.1
  have hγ : d.gammaFactor 1 ≠ 0 := gammaFactor_ne_zero_of_re_pos h.2.2.2.1 h.2.2.2.2.1 (by norm_num)
  have hE1 : d.entireCompletion 1 ≠ 0 := hM.entireCompletion_ne_zero_of_pole (by rw [hP1]; simp)
  have hpoly_eq (z : ℂ) : d.polarPolynomial.eval z = z * (z - 1) := by
    rw [AnalyticLFunctionData.polarPolynomial_def, hP1, Finsupp.prod_add_index' (fun _ ↦ pow_zero _)
      (fun _ _ _ ↦ pow_add _ _ _)]
    simp [Finsupp.prod_single_index]
  let u : ℂ → ℂ := fun z ↦ z * (((d.conductor : ℕ) : ℂ) ^ (z / 2) * d.gammaFactor z)
  have hu_an : AnalyticAt ℂ u 1 := analyticAt_id.mul
    ((((differentiable_id.div_const 2).const_cpow
      (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))).analyticAt 1).mul
      (d.analyticAt_gammaFactor hγ))
  have hu_ne : u 1 ≠ 0 := mul_ne_zero one_ne_zero (mul_ne_zero
    (Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr d.conductor.ne_zero))) hγ)
  have hne0_nhds : ∀ᶠ z in 𝓝 (1 : ℂ), z ≠ 0 := isOpen_ne.mem_nhds (by norm_num)
  have hev_p : ∀ᶠ z in 𝓝[≠] (1 : ℂ), d.polarOrder z = 0 := by
    filter_upwards [hne0_nhds.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with z hz0 hz1
    exact polarOrder_eq_zero_of_ne_zero_one h hz0 hz1
  have hev : d.entireCompletion =ᶠ[𝓝[≠] (1 : ℂ)] fun z ↦ (z - 1) * (u z * lFunction d z) := by
    filter_upwards [hev_p, ((d.analyticAt_gammaFactor hγ).continuousAt.eventually_ne hγ).filter_mono
      nhdsWithin_le_nhds] with z hzp hzγ
    rw [hM.entireCompletion_eq hzp,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hM hzp hzγ, hpoly_eq z]
    dsimp only [u]; ring
  have hE_ord : meromorphicOrderAt d.entireCompletion 1 = 0 := by
    rw [(hM.differentiable_entireCompletion.analyticAt 1).meromorphicOrderAt_eq,
      (hM.differentiable_entireCompletion.analyticAt 1).analyticOrderAt_eq_zero.mpr hE1]; simp
  have hu_ord : meromorphicOrderAt u 1 = 0 := by
    rw [hu_an.meromorphicOrderAt_eq, hu_an.analyticOrderAt_eq_zero.mpr hu_ne]; simp
  have hsub_m : MeromorphicAt (fun z : ℂ ↦ z - 1) 1 :=
    (analyticAt_id.sub analyticAt_const).meromorphicAt
  have hmul_ord : meromorphicOrderAt d.entireCompletion 1 =
      meromorphicOrderAt (fun z : ℂ ↦ z - 1) 1 +
        (meromorphicOrderAt u 1 + meromorphicOrderAt (lFunction d) 1) := by
    rw [meromorphicOrderAt_congr hev,
      show (fun z ↦ (z - 1) * (u z * lFunction d z)) =
        (fun z ↦ z - 1) * (u * lFunction d) from rfl,
      meromorphicOrderAt_mul hsub_m
        (hu_an.meromorphicAt.mul (meromorphicOn_lFunction d 1 (mem_univ 1))),
      meromorphicOrderAt_mul hu_an.meromorphicAt (meromorphicOn_lFunction d 1 (mem_univ 1))]
  rw [hE_ord, meromorphicOrderAt_id_sub_const, hu_ord, zero_add] at hmul_ord
  cases ho : meromorphicOrderAt (lFunction d) 1 with
  | top => rw [ho] at hmul_ord; exact absurd hmul_ord (by decide)
  | coe m =>
    rw [ho] at hmul_ord
    have hm : (0 : ℤ) = 1 + m := by exact_mod_cast hmul_ord
    rw [show m = -1 by omega]

private lemma analyticAt_lFunction_of_ne_one {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {s : ℂ} (hs : ψ.character = 1 → s ≠ 1) : AnalyticAt ℂ (lFunction d) s := by
  by_cases h1 : ψ.character = 1
  · exact h.2.2.2.2.2.2.2.2.2.2.2.2 h1 s (hs h1)
  · exact (h.2.2.2.2.2.2.2.2.2.2.2.1 h1).analyticAt s

private lemma meromorphicOrderAt_lFunction_of_analyticAt {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {s : ℂ} (hs : ψ.character = 1 → s ≠ 1) :
    meromorphicOrderAt (lFunction d) s =
      ((analyticOrderNatAt (lFunction d) s : ℤ) : WithTop ℤ) := by
  have han : AnalyticAt ℂ (lFunction d) s := analyticAt_lFunction_of_ne_one h hs
  have h2ne : lFunction d 2 ≠ 0 :=
    lFunction_ne_zero_of_one_le_re h (by norm_num) (fun _ ↦ by norm_num)
  have hntop : analyticOrderAt (lFunction d) s ≠ ⊤ := by
    intro htop
    by_cases h1 : ψ.character = 1
    · have ha : AnalyticOnNhd ℂ (lFunction d) {(1 : ℂ)}ᶜ :=
        fun z hz ↦ h.2.2.2.2.2.2.2.2.2.2.2.2 h1 z hz
      have hpre : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
        (isConnected_compl_singleton_of_one_lt_rank
          (by rw [← Module.finrank_eq_rank, Complex.finrank_real_complex]; norm_num)
          1).isPreconnected
      exact h2ne (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero hpre
        (hs h1) (analyticOrderAt_eq_top.mp htop) (by norm_num))
    · have ha : AnalyticOnNhd ℂ (lFunction d) Set.univ :=
        fun z _ ↦ (h.2.2.2.2.2.2.2.2.2.2.2.1 h1).analyticAt z
      exact h2ne (ha.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
        (mem_univ s) (analyticOrderAt_eq_top.mp htop) (mem_univ 2))
  rw [han.meromorphicOrderAt_eq]
  cases ho : analyticOrderAt (lFunction d) s with
  | top => exact absurd ho hntop
  | coe m => simp [analyticOrderNatAt, ho]

private lemma hasSum_neg_logDeriv_lFunction {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (TauCeti.normCoeff K
      ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform) s
      (-logDeriv (lFunction d) s) := by
  let w := ψ.character.toUnitaryIdealWeight
  have hev : lFunction d =ᶠ[𝓝 s] LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs] with z hz
    exact lFunction_eq_LSeries_of_one_lt_re h hz
  have hld_eq : logDeriv (lFunction d) s =
      logDeriv (LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction)) s := by
    simp only [logDeriv_apply, hev.deriv_eq, hev.eq_of_nhds]
  have habs : TauCeti.idealAbscissaOfAbsConv K w.val.toIdealArithmeticFunction < s.re :=
    TauCeti.idealAbscissaOfAbsConv_lt_re_of_bounded (C := 1) (fun I ↦ by
      simpa [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] using w.norm_le_one I) hs
  have hsum_id := TauCeti.IdealArithmeticFunction.summable_idealTerm_vonMangoldtTransform habs
  have hval_id := w.val.logDeriv_LSeries_eq_neg_tsum_vonMangoldtTransform habs
  rw [← TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_eq_val] at hsum_id hval_id
  exact TauCeti.regroupByNorm K (by rw [hld_eq, hval_id, neg_neg]; exact hsum_id.hasSum)

private lemma norm_LSeries_unitary_le_of_two_le_re {K : Type} [Field K] [NumberField K]
    (w : TauCeti.UnitaryIdealWeight K) :
    ∃ M : ℝ, ∀ s : ℂ, 2 ≤ s.re →
      ‖LSeries (TauCeti.normCoeff K w.toIdealArithmeticFunction) s‖ ≤ M := by
  have hsum1 : LSeriesSummable (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) 2 :=
    (TauCeti.LSeriesSummable_normCoeff_one_iff K (s := (2 : ℂ))).mpr (by norm_num)
  refine ⟨∑' n : ℕ, ‖LSeries.term (TauCeti.normCoeff K 1) 2 n‖, fun s hs ↦ ?_⟩
  have hterm (n : ℕ) :
      ‖LSeries.term (TauCeti.normCoeff K w.toIdealArithmeticFunction) s n‖ ≤
        ‖LSeries.term (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K)) 2 n‖ := by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, norm_div, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.pos_of_ne_zero hn)
      simpa using div_le_div₀ (norm_nonneg _)
        (TauCeti.UnitaryIdealWeight.norm_normCoeff_le_norm_normCoeff_one K w n)
        (Real.rpow_pos_of_pos (by linarith) _) (Real.rpow_le_rpow_of_exponent_le h1 hs)
  have hsum_w := hsum1.norm.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  exact (norm_tsum_le_tsum_norm hsum_w).trans (hsum_w.tsum_le_tsum hterm hsum1.norm)

private lemma continuous_neg_logDeriv_vertical {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {c : ℂ} (hc1 : c.re ≠ 1) (hne : ∀ t : ℝ, lFunction d (c + (t : ℂ) * Complex.I) ≠ 0) :
    Continuous (fun t : ℝ ↦ -(deriv (lFunction d) (c + (t : ℂ) * Complex.I) /
      lFunction d (c + (t : ℂ) * Complex.I))) := by
  let line : ℝ → ℂ := fun t ↦ c + (t : ℂ) * Complex.I
  have hline : Continuous line := by fun_prop
  have hL_an : ∀ t : ℝ, AnalyticAt ℂ (lFunction d) (line t) := fun t ↦
    analyticAt_lFunction_of_ne_one h fun _ heq ↦
      hc1 (by have hre := congrArg Complex.re heq; simpa [line] using hre)
  exact ((continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (f := line) (hL_an t).deriv.continuousAt hline.continuousAt).div
    (continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (f := line) (hL_an t).continuousAt hline.continuousAt) hne).neg

/-! ### 2. Critical-Strip Zero Summability and Vertical-Line Integrability -/

private lemma summable_criticalStrip_zero_terms {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {C_LO : ℝ} (hCLO : 0 < C_LO)
    (hband : ∀ t : ℝ, (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand t 1) : ℝ) ≤
      C_LO * (Real.log ((d.conductor : ℕ) : ℝ) + (d.degree : ℝ) * Real.log (|t| + 3)))
    {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f) {x : ℝ} (hx : 1 < x) :
    Summable (fun ρ : ℂ ↦ criticalStrip.indicator (fun ρ : ℂ ↦
      (analyticOrderNatAt (lFunction d) ρ : ℂ) * bilatLaplace f (-ρ * (Real.log x : ℂ))) ρ) := by
  classical
  obtain ⟨CF, _, hFbd⟩ := exists_norm_bilatLaplace_scaled_le hf hx 0 1
  set Q : ℝ := ((d.conductor : ℕ) : ℝ)
  set n : ℝ := (d.degree : ℝ)
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg (Nat.one_le_cast.mpr d.conductor.pos)
  set A : ℝ := C_LO * (Real.log Q + 4 * n) * (4 * CF)
  let term : ℂ → ℂ := fun ρ ↦ criticalStrip.indicator (fun ρ : ℂ ↦
    (analyticOrderNatAt (lFunction d) ρ : ℂ) * bilatLaplace f (-ρ * (Real.log x : ℂ))) ρ
  have hslice_le (k : ℤ) (s : Finset ℂ) (hs : ∀ ρ ∈ s, ⌊ρ.im⌋ = k) :
      ∑ ρ ∈ s, ‖term ρ‖ ≤ A * (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ)) := by
    let s' : Finset ℂ := s.filter (· ∈ criticalStrip)
    rw [← Finset.sum_filter_of_ne (p := (· ∈ criticalStrip)) fun ρ _ hne ↦ by
      by_contra hnot; exact hne (by simp [term, Set.indicator_of_notMem hnot])]
    have hpt (ρ : ℂ) (hρ : ρ ∈ s') :
        ‖term ρ‖ ≤ ((MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat : ℝ) *
          (4 * CF / (1 + |(k : ℝ)|) ^ 2) := by
      obtain ⟨hρs, hcs⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hcs1, hcs2⟩ := (mem_criticalStrip_iff ρ).mp hcs
      have hlo : (k : ℝ) ≤ ρ.im := by rw [← hs ρ hρs]; exact Int.floor_le ρ.im
      have hhi : ρ.im < (k : ℝ) + 1 := by rw [← hs ρ hρs]; exact Int.lt_floor_add_one ρ.im
      have hord_eq : (MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat =
          analyticOrderNatAt (lFunction d) ρ := by
        have hp := polarOrder_eq_zero_of_ne_zero_one h (s := ρ)
          (fun h0 ↦ by rw [h0] at hcs1; norm_num at hcs1)
          (fun h1 ↦ by rw [h1] at hcs2; norm_num at hcs2)
        have hp3 := analyticOrderNatAt_entireCompletion_eq_lFunction h hcs1 hp
        exact hp3.2.2.trans hp3.2.1
      have hden_cmp : 1 + |(k : ℝ)| ≤ 2 * (1 + |ρ.im|) := by
        rcases le_or_gt (0 : ℤ) k with hk0 | hk0
        · have hk_nn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
          rw [abs_of_nonneg hk_nn, abs_of_nonneg (by linarith)]; linarith
        · have hk1 : (k : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : k + 1 ≤ 0)
          rw [abs_of_neg (by exact_mod_cast hk0 : (k : ℝ) < 0)]; linarith [neg_le_abs ρ.im]
      have hsq : (1 + |(k : ℝ)|) ^ 2 ≤ 4 * (1 + |ρ.im|) ^ 2 := by
        calc (1 + |(k : ℝ)|) ^ 2 ≤ (2 * (1 + |ρ.im|)) ^ 2 := by gcongr
          _ = 4 * (1 + |ρ.im|) ^ 2 := by ring
      have hF_le : ‖bilatLaplace f (-ρ * (Real.log x : ℂ))‖ ≤ 4 * CF / (1 + |(k : ℝ)|) ^ 2 :=
        calc ‖bilatLaplace f (-ρ * (Real.log x : ℂ))‖ ≤ CF / (1 + |ρ.im|) ^ 2 :=
              hFbd ρ hcs1.le hcs2.le
          _ = 4 * CF / (4 * (1 + |ρ.im|) ^ 2) := by field_simp
          _ ≤ 4 * CF / (1 + |(k : ℝ)|) ^ 2 :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      dsimp only [term]
      rw [Set.indicator_of_mem hcs, norm_mul, Complex.norm_natCast, hord_eq]
      exact mul_le_mul_of_nonneg_left hF_le (Nat.cast_nonneg _)
    have hsub_band : ∀ ρ ∈ s', ρ ∈ criticalHorizontalBand (k : ℝ) 1 := fun ρ hρ ↦ by
      obtain ⟨hρs, hcs⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hcs1, hcs2⟩ := (mem_criticalStrip_iff ρ).mp hcs
      have hlo : (k : ℝ) ≤ ρ.im := by rw [← hs ρ hρs]; exact Int.floor_le ρ.im
      have hhi : ρ.im < (k : ℝ) + 1 := by rw [← hs ρ hρs]; exact Int.lt_floor_add_one ρ.im
      exact (mem_criticalHorizontalBand_iff (k : ℝ) 1 ρ).mpr
        ⟨hcs1, hcs2, abs_le.mpr ⟨by linarith, by linarith⟩⟩
    have hcnt_le :
        (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand (k : ℝ) 1) : ℝ) ≤
          C_LO * (Real.log Q + 4 * n) * (1 + |(k : ℝ)|) ^ (1 / 2 : ℝ) := by
      have hq := le_mul_of_one_le_right hlogQ_nn
        (Real.one_le_rpow (x := 1 + |(k : ℝ)|) (by linarith [abs_nonneg (k : ℝ)])
          (by norm_num : (0 : ℝ) ≤ 1 / 2))
      have hn := mul_le_mul_of_nonneg_left (log_add_three_le_four_mul_rpow_half (k : ℝ))
        (Nat.cast_nonneg d.degree)
      have hcomb : Real.log Q + n * Real.log (|(k : ℝ)| + 3) ≤
          (Real.log Q + 4 * n) * (1 + |(k : ℝ)|) ^ (1 / 2 : ℝ) := by dsimp only [n]; linarith
      exact (hband (k : ℝ)).trans (by nlinarith)
    have hrpow : (1 + |(k : ℝ)|) ^ (1 / 2 : ℝ) / (1 + |(k : ℝ)|) ^ 2 =
        (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ)) := by
      rw [← Real.rpow_natCast (1 + |(k : ℝ)|) 2, ← Real.rpow_sub (by positivity)]; norm_num
    calc ∑ ρ ∈ s', ‖term ρ‖
        ≤ (∑ ρ ∈ s', ((MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat : ℝ)) *
            (4 * CF / (1 + |(k : ℝ)|) ^ 2) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hpt
      _ ≤ (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand (k : ℝ) 1) : ℝ) *
            (4 * CF / (1 + |(k : ℝ)|) ^ 2) :=
          mul_le_mul_of_nonneg_right (sum_divisor_toNat_le_zeroCount d (k : ℝ) s' hsub_band)
            (by positivity)
      _ ≤ (C_LO * (Real.log Q + 4 * n) * (1 + |(k : ℝ)|) ^ (1 / 2 : ℝ)) *
            (4 * CF / (1 + |(k : ℝ)|) ^ 2) := mul_le_mul_of_nonneg_right hcnt_le (by positivity)
      _ = A * ((1 + |(k : ℝ)|) ^ (1 / 2 : ℝ) / (1 + |(k : ℝ)|) ^ 2) := by dsimp only [A]; ring
      _ = A * (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ)) := by rw [hrpow]
  have hsum_int := summable_one_add_abs_int_rpow_neg_three_halves.mul_left A
  refine Summable.of_norm (summable_of_sum_le
    (c := ∑' k : ℤ, A * (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ))) (fun _ ↦ norm_nonneg _) fun s ↦ ?_)
  set K : Finset ℤ := s.image (fun ρ : ℂ ↦ ⌊ρ.im⌋)
  calc ∑ ρ ∈ s, ‖term ρ‖
      = ∑ k ∈ K, ∑ ρ ∈ s.filter (fun ρ : ℂ ↦ ⌊ρ.im⌋ = k), ‖term ρ‖ :=
        (Finset.sum_fiberwise_of_maps_to (g := fun ρ : ℂ ↦ ⌊ρ.im⌋) (t := K)
          (fun ρ hρ ↦ Finset.mem_image_of_mem _ hρ) (fun ρ ↦ ‖term ρ‖)).symm
    _ ≤ ∑ k ∈ K, A * (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hslice_le k _ fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2
    _ ≤ ∑' k : ℤ, A * (1 + |(k : ℝ)|) ^ (-(3 / 2 : ℝ)) :=
        hsum_int.sum_le_tsum K fun _ _ ↦ by positivity

private lemma integrable_neg_half_line {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {C_LO : ℝ} (hCLO : 0 < C_LO)
    (hne_left : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 0 → s ≠ 0 → lFunction d s ≠ 0)
    (hleft_bd : ∀ t : ℝ, ‖-(deriv (lFunction d) (-1 / 2 + (t : ℂ) * Complex.I) /
        lFunction d (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
      C_LO * (Real.log ((d.conductor : ℕ) : ℝ) + (d.degree : ℝ) * Real.log (|t| + 3)))
    {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f) {x : ℝ} (hx : 1 < x) :
    Integrable (fun t : ℝ ↦
      (-(deriv (lFunction d) (-1 / 2 + (t : ℂ) * Complex.I) /
          lFunction d (-1 / 2 + (t : ℂ) * Complex.I))) *
        bilatLaplace f (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))) := by
  obtain ⟨CF, _, hFbd⟩ := exists_norm_bilatLaplace_scaled_le hf hx (-1 / 2) (-1 / 2)
  set Q : ℝ := ((d.conductor : ℕ) : ℝ)
  set n : ℝ := (d.degree : ℝ)
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg (Nat.one_le_cast.mpr d.conductor.pos)
  set A : ℝ := C_LO * (Real.log Q + 4 * n) * CF
  have hcont : Continuous (fun t : ℝ ↦
      (-(deriv (lFunction d) (-1 / 2 + (t : ℂ) * Complex.I) /
          lFunction d (-1 / 2 + (t : ℂ) * Complex.I))) *
        bilatLaplace f (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))) :=
    (continuous_neg_logDeriv_vertical h (c := (-1 / 2 : ℂ)) (by norm_num) fun t ↦
      hne_left _ (by simp) (by simp; norm_num) (fun heq ↦ by
        have hre := congrArg Complex.re heq; simp at hre)).mul
      ((differentiable_bilatLaplace_scaled hf x).continuous.comp (by fun_prop))
  refine (integrable_one_add_abs_rpow_neg_three_halves.const_mul A).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  rw [norm_mul]
  have h2 := hFbd (-1 / 2 + (t : ℂ) * Complex.I) (by simp) (by simp)
  rw [show (-1 / 2 + (t : ℂ) * Complex.I).im = t by simp] at h2
  have hq := le_mul_of_one_le_right hlogQ_nn
    (Real.one_le_rpow (x := 1 + |t|) (by linarith [abs_nonneg t]) (by norm_num : (0 : ℝ) ≤ 1 / 2))
  have hn := mul_le_mul_of_nonneg_left (log_add_three_le_four_mul_rpow_half t)
    (Nat.cast_nonneg d.degree)
  have h1' : ‖-(deriv (lFunction d) (-1 / 2 + (t : ℂ) * Complex.I) /
      lFunction d (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
      C_LO * (Real.log Q + 4 * n) * (1 + |t|) ^ (1 / 2 : ℝ) := by
    have hcomb : Real.log Q + n * Real.log (|t| + 3) ≤
        (Real.log Q + 4 * n) * (1 + |t|) ^ (1 / 2 : ℝ) := by dsimp only [n]; linarith
    exact (hleft_bd t).trans (by nlinarith)
  have hrpow : (1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2 = (1 + |t|) ^ (-(3 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast (1 + |t|) 2, ← Real.rpow_sub (by positivity)]; norm_num
  calc _ ≤ (C_LO * (Real.log Q + 4 * n) * (1 + |t|) ^ (1 / 2 : ℝ)) * (CF / (1 + |t|) ^ 2) :=
        mul_le_mul h1' h2 (norm_nonneg _) (by positivity)
    _ = A * ((1 + |t|) ^ (1 / 2 : ℝ) / (1 + |t|) ^ 2) := by dsimp only [A]; ring
    _ = A * (1 + |t|) ^ (-(3 / 2 : ℝ)) := by rw [hrpow]

/-! ### 3. Right Vertical Line (`Re s = 2`) Termwise Integration -/

private lemma right_line_integral_eq_finsum {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f) {x : ℝ} (hx : 1 < x) :
    Integrable (fun t : ℝ ↦
      (-logDeriv (lFunction d) (2 + (t : ℂ) * Complex.I)) *
        bilatLaplace f (-(2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))) ∧
    ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      ∫ t : ℝ, (-logDeriv (lFunction d) (2 + (t : ℂ) * Complex.I)) *
        bilatLaplace f (-(2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ)) =
      (Real.log x : ℂ)⁻¹ *
        ∑ᶠ n : ℕ, TauCeti.normCoeff K
            (ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform) n *
          (f (Real.log (n : ℝ) / Real.log x) : ℂ) := by
  obtain ⟨_, hf_supp, _⟩ := (isAdmissibleContourWeight_iff f).mp hf
  have hlogx : 0 < Real.log x := Real.log_pos hx
  let a : ℕ → ℂ := TauCeti.normCoeff K
    ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform
  let F : ℂ → ℂ := fun s ↦ bilatLaplace f (-s * (Real.log x : ℂ))
  have ha_sum2 : Summable (fun n : ℕ ↦ ‖LSeries.term a 2 n‖) :=
    (hasSum_neg_logDeriv_lFunction h (s := 2) (by norm_num)).LSeriesSummable.norm
  obtain ⟨CF, _, hFbd⟩ := exists_norm_bilatLaplace_scaled_le hf hx 2 2
  have hF_c : Continuous (fun t : ℝ ↦ F (2 + (t : ℂ) * Complex.I)) :=
    (differentiable_bilatLaplace_scaled hf x).continuous.comp (by fun_prop)
  have hF_int : Integrable (fun t : ℝ ↦ F (2 + (t : ℂ) * Complex.I)) := by
    have hinv_int : Integrable (fun t : ℝ ↦ ((1 + |t|) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.mono'
        (((continuous_const.add continuous_abs).pow 2).inv₀ fun t ↦
          ne_of_gt (by positivity : (0 : ℝ) < (1 + |t|) ^ 2)).aestronglyMeasurable
        (Eventually.of_forall fun t ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact inv_anti₀ (by positivity) (by nlinarith [sq_abs t, abs_nonneg t]))
    refine (hinv_int.const_mul CF).mono' hF_c.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    have hle := hFbd (2 + (t : ℂ) * Complex.I) (by simp) (by simp)
    rw [show (2 + (t : ℂ) * Complex.I).im = t by simp, div_eq_mul_inv] at hle; exact hle
  have hterm_norm (n : ℕ) (t : ℝ) :
      ‖LSeries.term a (2 + (t : ℂ) * Complex.I) n‖ = ‖LSeries.term a 2 n‖ := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]; simp
  let H : ℕ → ℝ → ℂ := fun n t ↦
    LSeries.term a (2 + (t : ℂ) * Complex.I) n * F (2 + (t : ℂ) * Complex.I)
  have hH_int (n : ℕ) : Integrable (H n) := by
    have hcont_n : Continuous (H n) := by
      rcases eq_or_ne n 0 with rfl | hn0
      · simp only [H, LSeries.term_zero, zero_mul]; exact continuous_const
      · have ht_c : Continuous (fun t : ℝ ↦ LSeries.term a (2 + (t : ℂ) * Complex.I) n) := by
          simp_rw [LSeries.term_of_ne_zero hn0]
          exact continuous_const.div (Continuous.const_cpow (by fun_prop)
            (Or.inl (Nat.cast_ne_zero.mpr hn0))) fun _ ↦
            Complex.cpow_ne_zero_iff.mpr (Or.inl (Nat.cast_ne_zero.mpr hn0))
        exact ht_c.mul hF_c
    refine (hF_int.norm.const_mul ‖LSeries.term a 2 n‖).mono' hcont_n.aestronglyMeasurable
      (Eventually.of_forall fun t ↦ by dsimp only [H]; rw [norm_mul, hterm_norm])
  have hH_norm_sum : Summable (fun n : ℕ ↦ ∫ t : ℝ, ‖H n t‖) := by
    have heq : (fun n : ℕ ↦ ∫ t : ℝ, ‖H n t‖) =
        fun n : ℕ ↦ ‖LSeries.term a 2 n‖ * ∫ t : ℝ, ‖F (2 + (t : ℂ) * Complex.I)‖ := by
      funext n; rw [← MeasureTheory.integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only [H]; rw [norm_mul,
        hterm_norm])
    rw [heq]; exact ha_sum2.mul_right _
  have hright_int : Integrable (fun t : ℝ ↦
      (-logDeriv (lFunction d) (2 + (t : ℂ) * Complex.I)) * F (2 + (t : ℂ) * Complex.I)) := by
    have hcont_r : Continuous (fun t : ℝ ↦
        (-logDeriv (lFunction d) (2 + (t : ℂ) * Complex.I)) * F (2 + (t : ℂ) * Complex.I)) := by
      simp_rw [logDeriv_apply]
      exact (continuous_neg_logDeriv_vertical h (c := (2 : ℂ)) (by norm_num) fun t ↦
        lFunction_ne_zero_of_one_le_re h (by simp) fun _ heq ↦ by
          have hre := congrArg Complex.re heq; simp at hre).mul hF_c
    refine (hF_int.norm.const_mul (∑' n : ℕ, ‖LSeries.term a 2 n‖)).mono'
      hcont_r.aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
    rw [norm_mul]
    have hsum := hasSum_neg_logDeriv_lFunction h (s := 2 + (t : ℂ) * Complex.I) (by simp)
    exact mul_le_mul_of_nonneg_right (by
      rw [← hsum.tsum_eq]
      exact (norm_tsum_le_tsum_norm hsum.LSeriesSummable.norm).trans_eq
        (tsum_congr fun n ↦ hterm_norm n t)) (norm_nonneg _)
  have hterm_int (n : ℕ) :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, H n t =
        (Real.log x : ℂ)⁻¹ * (a n * (f (Real.log (n : ℝ) / Real.log x) : ℂ)) := by
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [H, LSeries.term_zero, zero_mul, integral_zero, mul_zero, Nat.cast_zero,
        Real.log_zero, zero_div, hf.apply_zero, Complex.ofReal_zero]
    · have hH_eq : (fun t : ℝ ↦ H n t) = fun t : ℝ ↦
          a n * ((n : ℂ) ^ (-((2 : ℂ) + (t : ℂ) * Complex.I)) * F (2 + (t : ℂ) * Complex.I)) := by
        funext t
        simp only [H, LSeries.term_of_ne_zero hn0, div_eq_mul_inv, Complex.cpow_neg, mul_assoc]
      have hinv := bilatLaplace_vertical_inversion hf hx (2 : ℝ) (Nat.one_le_iff_ne_zero.mpr hn0)
      simp only [Complex.ofReal_ofNat] at hinv
      rw [hH_eq, MeasureTheory.integral_const_mul, ← mul_assoc,
        mul_comm ((2 * Real.pi : ℝ) : ℂ)⁻¹ (a n), mul_assoc]
      dsimp only [F]; rw [hinv]; ring
  have hsupp_fin : (Function.support fun n : ℕ ↦
      a n * (f (Real.log (n : ℝ) / Real.log x) : ℂ)).Finite := by
    refine (Set.finite_Iic ⌊x⌋₊).subset fun n hn ↦ ?_
    have hmem : Real.log (n : ℝ) / Real.log x ∈ Set.Icc (0 : ℝ) 1 := by
      by_contra hnot; exact (Function.mem_support.mp hn) (by simp [hf_supp _ hnot])
    rcases eq_or_ne n 0 with rfl | hn0
    · exact Nat.zero_le _
    · exact Nat.le_floor ((Real.log_le_log_iff (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0))
        (by linarith)).mp ((div_le_one hlogx).mp hmem.2))
  refine ⟨hright_int, ?_⟩
  calc ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t : ℝ, (-logDeriv (lFunction d) (2 + (t : ℂ) * Complex.I)) * F (2 + (t : ℂ) * Complex.I)
      = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, ∑' n : ℕ, H n t := by
          congr 1; refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_); dsimp only [H]
          rw [← (hasSum_neg_logDeriv_lFunction h (s := 2 + (t : ℂ) * Complex.I) (by simp)).tsum_eq,
            ← tsum_mul_right]
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∑' n : ℕ, ∫ t : ℝ, H n t := by
          rw [← MeasureTheory.integral_tsum_of_summable_integral_norm hH_int hH_norm_sum]
    _ = ∑' n : ℕ, ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, H n t := tsum_mul_left.symm
    _ = ∑' n : ℕ, (Real.log x : ℂ)⁻¹ * (a n * (f (Real.log (n : ℝ) / Real.log x) : ℂ)) :=
        tsum_congr hterm_int
    _ = (Real.log x : ℂ)⁻¹ * ∑ᶠ n : ℕ, a n * (f (Real.log (n : ℝ) / Real.log x) : ℂ) := by
        rw [tsum_mul_left, tsum_eq_finsum hsupp_fin]

/-! ### 4. Horizontal Hadamard Bounds -/

private lemma hadamard_slice_pos_bound {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {C_LO : ℝ} (hCLO : 0 < C_LO)
    (hband : ∀ t : ℝ, (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand t 1) : ℝ) ≤
      C_LO * (Real.log ((d.conductor : ℕ) : ℝ) + (d.degree : ℝ) * Real.log (|t| + 3)))
    {m : ℤ} {T σ : ℝ} (hT_le : |T| ≤ |(m : ℝ)| + 1) (hσ_lo : -1 / 2 ≤ σ) (hσ_hi : σ ≤ 2)
    (j : ℕ) (Fj : Finset ℂ) (hFj : ∀ ρ ∈ Fj, ⌊|ρ.im - T|⌋₊ = j + 1) :
    ∑ ρ ∈ Fj, ‖(analyticOrderNatAt d.entireCompletion ρ : ℂ) *
        (((σ : ℂ) + (T : ℂ) * Complex.I - ρ)⁻¹ - ((2 : ℂ) + (T : ℂ) * Complex.I - ρ)⁻¹)‖ ≤
      (6 * C_LO * (Real.log ((d.conductor : ℕ) : ℝ) + (d.degree : ℝ)) *
          Real.log ((|m| : ℝ) + 4)) * ((j : ℝ) + 1) ^ (-(2 : ℝ)) +
        (24 * C_LO * (d.degree : ℝ)) * ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by
  classical
  set s : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
  set s₂ : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
  set Q : ℝ := ((d.conductor : ℕ) : ℝ)
  set n : ℝ := (d.degree : ℝ)
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg (Nat.one_le_cast.mpr d.conductor.pos)
  have hlogm_ge1 : (1 : ℝ) ≤ Real.log ((|m| : ℝ) + 4) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9, show (0 : ℝ) ≤ (|m| : ℝ) by positivity]))
  have hE_diff := h.2.2.2.2.2.2.2.2.1.differentiable_entireCompletion
  let hterm : ℂ → ℂ := fun ρ ↦
    (analyticOrderNatAt d.entireCompletion ρ : ℂ) * ((s - ρ)⁻¹ - (s₂ - ρ)⁻¹)
  let Fz := Fj.filter (fun ρ ↦ d.entireCompletion ρ = 0)
  have hfilt : ∑ ρ ∈ Fj, ‖hterm ρ‖ = ∑ ρ ∈ Fz, ‖hterm ρ‖ :=
    (Finset.sum_filter_of_ne fun ρ _ hne ↦ by
      by_contra hne0
      have hord0 : analyticOrderNatAt d.entireCompletion ρ = 0 := by
        simp [analyticOrderNatAt, (hE_diff.analyticAt ρ).analyticOrderAt_eq_zero.mpr hne0]
      exact hne (by simp [hterm, hord0])).symm
  have hzero_cs (ρ : ℂ) (hρ : d.entireCompletion ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 :=
    ⟨by by_contra hle; push Not at hle; exact entireCompletion_ne_zero_of_re_le_zero h hle hρ,
     by by_contra hge; push Not at hge; exact entireCompletion_ne_zero_of_one_le_re h hge hρ⟩
  have hpt (ρ : ℂ) (hρ : ρ ∈ Fz) :
      ‖hterm ρ‖ ≤ ((MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat : ℝ) *
        (3 * ((j : ℝ) + 1) ^ (-(2 : ℝ))) := by
    obtain ⟨hρF, hρz⟩ := Finset.mem_filter.mp hρ
    have ⟨h1, h2⟩ := hzero_cs ρ hρz
    have hord_div : (MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat =
        analyticOrderNatAt d.entireCompletion ρ :=
      (analyticOrderNatAt_entireCompletion_eq_lFunction h h1
        (polarOrder_eq_zero_of_ne_zero_one h (fun h0 ↦ by rw [h0] at h1; norm_num at h1)
          (fun h1' ↦ by rw [h1'] at h2; norm_num at h2))).2.2
    have hlo_im : ((j : ℝ) + 1) ≤ |ρ.im - T| := by
      have hfl := Nat.floor_le (abs_nonneg (ρ.im - T)); rw [hFj ρ hρF] at hfl; exact_mod_cast hfl
    have hsρ_ge : ((j : ℝ) + 1) ≤ ‖s - ρ‖ :=
      hlo_im.trans ((show |(s - ρ).im| = |ρ.im - T| by simp [s, abs_sub_comm]) ▸
        Complex.abs_im_le_norm (s - ρ))
    have hs₂ρ_ge : ((j : ℝ) + 1) ≤ ‖s₂ - ρ‖ :=
      hlo_im.trans ((show |(s₂ - ρ).im| = |ρ.im - T| by simp [s₂, abs_sub_comm]) ▸
        Complex.abs_im_le_norm (s₂ - ρ))
    have hsρ_ne : s - ρ ≠ 0 := fun h0 ↦ by
      have := norm_eq_zero.mpr h0; linarith [show (0 : ℝ) < (j : ℝ) + 1 by positivity]
    have hs₂ρ_ne : s₂ - ρ ≠ 0 := fun h0 ↦ by
      have := norm_eq_zero.mpr h0; linarith [show (0 : ℝ) < (j : ℝ) + 1 by positivity]
    have hnum_le : ‖s₂ - s‖ ≤ 3 := by
      have heq : s₂ - s = ((2 - σ : ℝ) : ℂ) := by dsimp only [s, s₂]; push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by linarith)]; linarith
    have hsq_j : ((j : ℝ) + 1) ^ (2 : ℝ) = ((j : ℝ) + 1) * ((j : ℝ) + 1) := by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq]
    have hdiff_le : ‖(s - ρ)⁻¹ - (s₂ - ρ)⁻¹‖ ≤ 3 * ((j : ℝ) + 1) ^ (-(2 : ℝ)) := by
      rw [show (s - ρ)⁻¹ - (s₂ - ρ)⁻¹ = (s₂ - s) / ((s - ρ) * (s₂ - ρ)) by
        field_simp [hsρ_ne, hs₂ρ_ne]; ring, norm_div, norm_mul, Real.rpow_neg (by positivity),
        hsq_j, ← div_eq_mul_inv]
      exact div_le_div₀ (by positivity) hnum_le (by positivity)
        (mul_le_mul hsρ_ge hs₂ρ_ge (by positivity) (norm_nonneg _))
    rw [hord_div]; dsimp only [hterm]; rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul_of_nonneg_left hdiff_le (Nat.cast_nonneg _)
  have hside (Fside : Finset ℂ) (t_pm : ℝ) (hFsub : Fside ⊆ Fz)
      (hband_sub : ∀ ρ ∈ Fside, ρ ∈ criticalHorizontalBand t_pm 1)
      (htpm : |t_pm| ≤ |T| + ((j : ℝ) + 1)) :
      ∑ ρ ∈ Fside, ‖hterm ρ‖ ≤
        (C_LO * (Real.log Q + n) * Real.log ((|m| : ℝ) + 4) +
          4 * C_LO * n * ((j : ℝ) + 1) ^ (1 / 2 : ℝ)) * (3 * ((j : ℝ) + 1) ^ (-(2 : ℝ))) := by
    have hprod_le : |t_pm| + 3 ≤ ((|m| : ℝ) + 4) * ((j : ℝ) + 3) := by
      have hc : |(m : ℝ)| = ((|m| : ℤ) : ℝ) := by simp
      have hTle : |T| + 3 ≤ (|m| : ℝ) + 4 := by linarith
      nlinarith [Nat.cast_nonneg (α := ℝ) j, show (0 : ℝ) ≤ (|m| : ℝ) by positivity]
    have hlog_le : Real.log (|t_pm| + 3) ≤
        Real.log ((|m| : ℝ) + 4) + 4 * ((j : ℝ) + 1) ^ (1 / 2 : ℝ) := by
      have hl := Real.log_le_log (by positivity) hprod_le
      rw [Real.log_mul (by positivity) (by positivity)] at hl
      have hjlog := log_add_three_le_four_mul_rpow_half (j : ℝ)
      rw [abs_of_nonneg (Nat.cast_nonneg j), show (1 : ℝ) + (j : ℝ) = (j : ℝ) + 1 by ring] at hjlog
      linarith
    have hq := le_mul_of_one_le_right hlogQ_nn hlogm_ge1
    have hcnt : (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand t_pm 1) : ℝ) ≤
        C_LO * (Real.log Q + n) * Real.log ((|m| : ℝ) + 4) +
        4 * C_LO * n * ((j : ℝ) + 1) ^ (1 / 2 : ℝ) :=
      calc (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand t_pm 1) : ℝ)
          ≤ C_LO * (Real.log Q + n * Real.log (|t_pm| + 3)) := hband t_pm
        _ ≤ C_LO * (Real.log Q * Real.log ((|m| : ℝ) + 4) +
              n * (Real.log ((|m| : ℝ) + 4) + 4 * ((j : ℝ) + 1) ^ (1 / 2 : ℝ))) := by gcongr
        _ = _ := by ring
    calc ∑ ρ ∈ Fside, ‖hterm ρ‖
        ≤ (∑ ρ ∈ Fside, ((MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat : ℝ)) *
            (3 * ((j : ℝ) + 1) ^ (-(2 : ℝ))) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun ρ hρ ↦ hpt ρ (hFsub hρ)
      _ ≤ (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand t_pm 1) : ℝ) *
            (3 * ((j : ℝ) + 1) ^ (-(2 : ℝ))) :=
          mul_le_mul_of_nonneg_right (sum_divisor_toNat_le_zeroCount d t_pm Fside hband_sub)
            (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right hcnt (by positivity)
  have hfl_bd (ρ : ℂ) (hρF : ρ ∈ Fj) :
      ((j : ℝ) + 1) ≤ |ρ.im - T| ∧ |ρ.im - T| < ((j : ℝ) + 1) + 1 :=
    ⟨by have h1 := Nat.floor_le (abs_nonneg (ρ.im - T)); rw [hFj ρ hρF] at h1; exact_mod_cast h1,
     by have h2 := Nat.lt_floor_add_one |ρ.im - T|; rw [hFj ρ hρF] at h2; exact_mod_cast h2⟩
  have hj1_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have hhi_bd := hside (Fz.filter (fun ρ ↦ T ≤ ρ.im)) (T + ((j : ℝ) + 1))
    (Finset.filter_subset _ _) (fun ρ hρ ↦ by
      obtain ⟨hρFz, hge⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hρF, hρz⟩ := Finset.mem_filter.mp hρFz
      have ⟨h1, h2⟩ := hzero_cs ρ hρz; have ⟨hlo, hhi⟩ := hfl_bd ρ hρF
      rw [abs_of_nonneg (by linarith)] at hlo hhi
      exact (mem_criticalHorizontalBand_iff _ 1 ρ).mpr
        ⟨h1, h2, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    ((abs_add_le T ((j : ℝ) + 1)).trans (by rw [abs_of_pos hj1_pos]))
  have hlo_bd := hside (Fz.filter (fun ρ ↦ ¬ T ≤ ρ.im)) (T - ((j : ℝ) + 1))
    (Finset.filter_subset _ _) (fun ρ hρ ↦ by
      obtain ⟨hρFz, hlt_T⟩ := Finset.mem_filter.mp hρ; push Not at hlt_T
      obtain ⟨hρF, hρz⟩ := Finset.mem_filter.mp hρFz
      have ⟨h1, h2⟩ := hzero_cs ρ hρz; have ⟨hlo, hhi⟩ := hfl_bd ρ hρF
      rw [abs_of_neg (by linarith)] at hlo hhi
      exact (mem_criticalHorizontalBand_iff _ 1 ρ).mpr
        ⟨h1, h2, abs_le.mpr ⟨by linarith, by linarith⟩⟩)
    ((abs_sub T ((j : ℝ) + 1)).trans (by rw [abs_of_pos hj1_pos]))
  have hrpow_j : ((j : ℝ) + 1) ^ (1 / 2 : ℝ) * ((j : ℝ) + 1) ^ (-(2 : ℝ)) =
      ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by rw [← Real.rpow_add hj1_pos]; norm_num
  change ∑ ρ ∈ Fj, ‖hterm ρ‖ ≤ _
  rw [hfilt, ← Finset.sum_filter_add_sum_filter_not Fz (fun ρ ↦ T ≤ ρ.im)]
  calc (∑ ρ ∈ Fz.filter (fun ρ ↦ T ≤ ρ.im), ‖hterm ρ‖) +
        ∑ ρ ∈ Fz.filter (fun ρ ↦ ¬ T ≤ ρ.im), ‖hterm ρ‖
      ≤ (6 * C_LO * (Real.log Q + n) * Real.log ((|m| : ℝ) + 4)) * ((j : ℝ) + 1) ^ (-(2 : ℝ)) +
          (24 * C_LO * n) * (((j : ℝ) + 1) ^ (1 / 2 : ℝ) * ((j : ℝ) + 1) ^ (-(2 : ℝ))) := by
        linarith
    _ = (6 * C_LO * (Real.log Q + n) * Real.log ((|m| : ℝ) + 4)) * ((j : ℝ) + 1) ^ (-(2 : ℝ)) +
          (24 * C_LO * n) * ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ)) := by rw [hrpow_j]

private lemma exists_horizontal_logDeriv_bound {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData} (h : HeckeTateSpec K ψ d)
    {C_LO : ℝ} (hCLO : 0 < C_LO)
    (hband : ∀ t : ℝ, (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand t 1) : ℝ) ≤
      C_LO * (Real.log ((d.conductor : ℕ) : ℝ) + (d.degree : ℝ) * Real.log (|t| + 3))) :
    ∃ C_H > (0 : ℝ), ∀ (m : ℤ), 2 ≤ |m| →
      ∃ T : ℝ, (m : ℝ) + 1 / 4 ≤ T ∧ T ≤ (m : ℝ) + 3 / 4 ∧
        (∀ ρ : ℂ, d.entireCompletion ρ = 0 → ρ.im ≠ T) ∧
        ∀ σ : ℝ, -1 / 2 ≤ σ → σ ≤ 2 →
          lFunction d ((σ : ℂ) + (T : ℂ) * Complex.I) ≠ 0 ∧
          ‖-logDeriv (lFunction d) ((σ : ℂ) + (T : ℂ) * Complex.I)‖ ≤
            C_H * (Real.log ((|m| : ℝ) + 4)) ^ 2 := by
  classical
  have hspec := h
  obtain ⟨_, _, hcoeff, hR, hC, _, _, hD, hM, hFE, hFO, _, _⟩ := h
  obtain ⟨Cγ, hCγ_pos, hγ_bd⟩ := exists_norm_logDeriv_gammaFactor_horizontal
  have hE_diff := hM.differentiable_entireCompletion
  have hE_ne : d.entireCompletion ≠ 0 :=
    fun h0 ↦ entireCompletion_ne_zero_of_re_le_zero hspec (s := 0) (by simp) (by simp [h0])
  have hord1 : TauCeti.OrderLE d.entireCompletion 1 :=
    orderLE_entireCompletion_one hR hC hD hM hFE hFO
      (fun z hz ↦ polarOrder_eq_zero_of_ne_zero_one hspec
        (fun h0 ↦ by rw [h0] at hz; norm_num at hz) (fun h1 ↦ by rw [h1] at hz; norm_num at hz))
      (hcoeff ▸ norm_LSeries_unitary_le_of_two_le_re ψ.character.toUnitaryIdealWeight)
  let a : ℕ → ℂ := TauCeti.normCoeff K
    ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform
  set M2 : ℝ := ∑' n : ℕ, ‖LSeries.term a 2 n‖
  have hM2_nn : 0 ≤ M2 := tsum_nonneg fun _ ↦ norm_nonneg _
  have hld2_le (T : ℝ) : ‖logDeriv (lFunction d) (2 + (T : ℂ) * Complex.I)‖ ≤ M2 := by
    have hsum := hasSum_neg_logDeriv_lFunction hspec (s := 2 + (T : ℂ) * Complex.I) (by simp)
    rw [← norm_neg, ← hsum.tsum_eq]
    refine (norm_tsum_le_tsum_norm hsum.LSeriesSummable.norm).trans_eq (tsum_congr fun n ↦ ?_)
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn0, LSeries.term_of_ne_zero hn0, norm_div, norm_div,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0),
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn0)]
      simp [a]
  have hsum_j2 : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-(2 : ℝ))) :=
    ((summable_nat_add_iff 1).mpr ((Real.summable_nat_rpow_inv (p := 2)).mpr (by norm_num))).congr
      fun j ↦ by rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
  have hsum_j32 : Summable (fun j : ℕ ↦ ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))) :=
    ((summable_nat_add_iff 1).mpr
      ((Real.summable_nat_rpow_inv (p := 3 / 2)).mpr (by norm_num))).congr
      fun j ↦ by rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity)]
  set S2 : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(2 : ℝ))
  set S32 : ℝ := ∑' j : ℕ, ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))
  have hS2_nn : 0 ≤ S2 := tsum_nonneg fun _ ↦ by positivity
  have hS32_nn : 0 ≤ S32 := tsum_nonneg fun _ ↦ by positivity
  set Q : ℝ := ((d.conductor : ℕ) : ℝ)
  set n : ℝ := (d.degree : ℝ)
  have hlogQ_nn : 0 ≤ Real.log Q := Real.log_nonneg (Nat.one_le_cast.mpr d.conductor.pos)
  set B_band : ℝ := C_LO * (Real.log Q + n)
  have hB_nn : 0 ≤ B_band := mul_nonneg hCLO.le (add_nonneg hlogQ_nn (Nat.cast_nonneg _))
  set C_H : ℝ := M2 + 4 + 2 * Cγ * n + B_band * (4 * B_band + 5) +
    6 * C_LO * (Real.log Q + n) * S2 + 24 * C_LO * n * S32 + 1
  refine ⟨C_H, by positivity, fun m hm ↦ ?_⟩
  have hfin_m : (criticalHorizontalBand (m : ℝ) 1 ∩
      Function.support (fun z ↦ (MeromorphicOn.divisor (lFunction d) Set.univ z).toNat)).Finite :=
    TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support (f := lFunction d)
        (isBounded_criticalHorizontalBand (m : ℝ) 1) (subset_univ _))
  set Zm : Finset ℂ := hfin_m.toFinset
  obtain ⟨T, hT_lo, hT_hi, hT_sep⟩ := exists_good_horizontal_height m Zm
  have hT_abs_ge : (1 : ℝ) < |T| := by
    have hm_abs : (2 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast hm
    rcases le_or_gt (0 : ℤ) m with hm0 | hm0
    · rw [abs_of_nonneg (by exact_mod_cast hm0)] at hm_abs
      rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_of_neg (by exact_mod_cast hm0 : (m : ℝ) < 0)] at hm_abs
      rw [abs_of_neg (by linarith)]; linarith
  have hT_abs_le : |T| ≤ |(m : ℝ)| + 1 := by
    rcases le_or_gt (0 : ℤ) m with hm0 | hm0
    · have hm_nn : (0 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm0
      rw [abs_of_nonneg hm_nn, abs_of_nonneg (by linarith)]; linarith
    · have hm1 : (m : ℝ) + 1 ≤ 0 := by exact_mod_cast (by omega : m + 1 ≤ 0)
      rw [abs_of_neg (by exact_mod_cast hm0 : (m : ℝ) < 0), abs_of_neg (by linarith)]; linarith
  have hlogm_ge1 : (1 : ℝ) ≤ Real.log ((|m| : ℝ) + 4) :=
    (Real.log_exp 1).symm.trans_le (Real.log_le_log (Real.exp_pos 1)
      (by linarith [Real.exp_one_lt_d9, show (0 : ℝ) ≤ (|m| : ℝ) by positivity]))
  have hcast_m : |(m : ℝ)| = ((|m| : ℤ) : ℝ) := by simp
  have hlogT_le : Real.log (|T| + 3) ≤ Real.log ((|m| : ℝ) + 4) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlogm_le : Real.log (|(m : ℝ)| + 3) ≤ Real.log ((|m| : ℝ) + 4) :=
    Real.log_le_log (by positivity) (by linarith)
  have hzero_cs (ρ : ℂ) (hρ : d.entireCompletion ρ = 0) : 0 < ρ.re ∧ ρ.re < 1 :=
    ⟨by by_contra hle; push Not at hle; exact entireCompletion_ne_zero_of_re_le_zero hspec hle hρ,
     by by_contra hge; push Not at hge; exact entireCompletion_ne_zero_of_one_le_re hspec hge hρ⟩
  have hord_div (ρ : ℂ) (hρ : d.entireCompletion ρ = 0) :
      (MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat =
        analyticOrderNatAt d.entireCompletion ρ := by
    have ⟨h1, h2⟩ := hzero_cs ρ hρ
    exact (analyticOrderNatAt_entireCompletion_eq_lFunction hspec h1
      (polarOrder_eq_zero_of_ne_zero_one hspec (fun h0 ↦ by rw [h0] at h1; norm_num at h1)
        (fun h1' ↦ by rw [h1'] at h2; norm_num at h2))).2.2
  have hZm_bd : (Zm.card : ℝ) ≤ B_band * Real.log ((|m| : ℝ) + 4) := by
    have hcard_le : Zm.card ≤
        TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand (m : ℝ) 1) := by
      rw [TauCeti.zeroCount_def, finsum_mem_eq_sum _ hfin_m]
      calc Zm.card = ∑ _ ∈ Zm, 1 := by simp
        _ ≤ ∑ z ∈ Zm, (MeromorphicOn.divisor (lFunction d) Set.univ z).toNat :=
            Finset.sum_le_sum fun z hz ↦
              Nat.pos_of_ne_zero (Function.mem_support.mp (hfin_m.mem_toFinset.mp hz).2)
    have hq := le_mul_of_one_le_right hlogQ_nn hlogm_ge1
    have hn := mul_le_mul_of_nonneg_left hlogm_le (Nat.cast_nonneg d.degree)
    exact ((by exact_mod_cast hcard_le : (Zm.card : ℝ) ≤ _).trans (hband (m : ℝ))).trans
      (by dsimp only [B_band]; nlinarith)
  set δ : ℝ := 1 / (4 * ((Zm.card : ℝ) + 1))
  have hδ_pos : 0 < δ := by positivity
  have hsep_all (ρ : ℂ) (hρ : d.entireCompletion ρ = 0) : δ ≤ |ρ.im - T| := by
    have ⟨hcs1, hcs2⟩ := hzero_cs ρ hρ
    by_cases him_m : (m : ℝ) ≤ ρ.im ∧ ρ.im ≤ (m : ℝ) + 1
    · have hpos := ord_entireCompletion_pos_of_eq_zero hspec hρ
      exact hT_sep ρ (hfin_m.mem_toFinset.mpr
        ⟨(mem_criticalHorizontalBand_iff (m : ℝ) 1 ρ).mpr
          ⟨hcs1, hcs2, abs_le.mpr ⟨by linarith, by linarith⟩⟩,
         by rw [Function.mem_support, hord_div ρ hρ]; omega⟩)
    · have hge_q : (1 / 4 : ℝ) ≤ |ρ.im - T| := by
        rcases not_and_or.mp him_m with hlt | hgt
        · push Not at hlt; rw [abs_of_neg (by linarith)]; linarith
        · push Not at hgt; rw [abs_of_pos (by linarith)]; linarith
      exact (div_le_div_of_nonneg_left zero_le_one (by norm_num)
        (by linarith [Nat.cast_nonneg (α := ℝ) Zm.card])).trans hge_q
  refine ⟨T, hT_lo, hT_hi, fun ρ hρ hEq ↦ by
      have h1 := hsep_all ρ hρ; rw [hEq, sub_self, abs_zero] at h1; linarith,
    fun σ hσ_lo hσ_hi ↦ ?_⟩
  set s : ℂ := (σ : ℂ) + (T : ℂ) * Complex.I
  set s₂ : ℂ := (2 : ℂ) + (T : ℂ) * Complex.I
  have hs_im : s.im = T := by simp [s]
  have hs₂_im : s₂.im = T := by simp [s₂]
  have hs0 : s ≠ 0 := fun h0 ↦ by
    have h1 : T = 0 := by simpa [hs_im] using congrArg Complex.im h0
    rw [h1] at hT_abs_ge; norm_num at hT_abs_ge
  have hs1 : s ≠ 1 := fun h1 ↦ by
    have h2 : T = 0 := by simpa [hs_im] using congrArg Complex.im h1
    rw [h2] at hT_abs_ge; norm_num at hT_abs_ge
  have hps : d.polarOrder s = 0 := polarOrder_eq_zero_of_ne_zero_one hspec hs0 hs1
  have hps₂ : d.polarOrder s₂ = 0 := polarOrder_eq_zero_of_ne_zero_one hspec
    (fun h0 ↦ by have h1 := congrArg Complex.re h0; simp [s₂] at h1)
    (fun h1 ↦ by have h2 := congrArg Complex.re h1; simp [s₂] at h2)
  have hγs : d.gammaFactor s ≠ 0 :=
    gammaFactor_ne_zero_of_neg_half_le_re hR hC (by simp [s]; linarith) hs0
  have hγs₂ : d.gammaFactor s₂ ≠ 0 := gammaFactor_ne_zero_of_re_pos hR hC (by simp [s₂])
  have hEs_ne : d.entireCompletion s ≠ 0 := fun h0 ↦ by
    have h1 := hsep_all s h0; rw [hs_im, sub_self, abs_zero] at h1; linarith
  have hEs₂_ne : d.entireCompletion s₂ ≠ 0 :=
    entireCompletion_ne_zero_of_one_le_re hspec (by simp [s₂])
  have hLs_ne : lFunction d s ≠ 0 := fun h0 ↦ hEs_ne <| by
    rw [hM.entireCompletion_eq hps,
      HasMeromorphicContinuation.completed_eq_mul_lFunction hM hps hγs, h0, mul_zero, mul_zero]
  have hLs₂_ne : lFunction d s₂ ≠ 0 := lFunction_ne_zero_of_one_le_re hspec (by simp [s₂])
    (fun _ h1 ↦ by have h2 := congrArg Complex.re h1; simp [s₂] at h2)
  refine ⟨hLs_ne, ?_⟩
  have hrel_s := logDeriv_entireCompletion_eq_add_logDeriv_lFunction hM hps hγs hLs_ne
  have hrel_s₂ := logDeriv_entireCompletion_eq_add_logDeriv_lFunction hM hps₂ hγs₂ hLs₂_ne
  have hdiff_id : logDeriv (lFunction d) s - logDeriv (lFunction d) s₂ =
      (logDeriv d.entireCompletion s - logDeriv d.entireCompletion s₂) -
      ((∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)) -
        (∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s₂ - p))) -
      (logDeriv d.gammaFactor s - logDeriv d.gammaFactor s₂) := by
    linear_combination hrel_s₂ - hrel_s
  have hpol_le (z : ℂ) (hz_im : 1 ≤ |z.im|) :
      ‖∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (z - p)‖ ≤ 2 := by
    by_cases h1 : ψ.character = 1
    · have hp1 := hspec.2.2.2.2.2.2.1 h1
      have hsupp : d.polarOrder.support ⊆ ({0, 1} : Finset ℂ) := by
        intro p hp; rw [Finsupp.mem_support_iff, hp1] at hp
        by_contra hnot; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact hp (by rw [add_apply, Finsupp.single_eq_of_ne hnot.1,
          Finsupp.single_eq_of_ne hnot.2, add_zero])
      calc ‖∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (z - p)‖
          ≤ ∑ p ∈ ({0, 1} : Finset ℂ), ‖(d.polarOrder p : ℂ) / (z - p)‖ :=
            (norm_sum_le _ _).trans
              (Finset.sum_le_sum_of_subset_of_nonneg hsupp fun _ _ _ ↦ norm_nonneg _)
        _ = ‖(d.polarOrder 0 : ℂ) / (z - 0)‖ + ‖(d.polarOrder 1 : ℂ) / (z - 1)‖ :=
            Finset.sum_pair (by norm_num)
        _ ≤ 1 + 1 := by
            have hd0 : d.polarOrder 0 = 1 := by rw [hp1]; simp
            have hd1 : d.polarOrder 1 = 1 := by rw [hp1]; simp
            have him1 : |(z - 1).im| = |z.im| := by simp
            rw [hd0, hd1, Nat.cast_one, sub_zero, one_div, one_div, norm_inv, norm_inv]
            exact add_le_add
              (inv_le_one_of_one_le₀ (hz_im.trans (Complex.abs_im_le_norm z)))
              (inv_le_one_of_one_le₀ ((him1 ▸ hz_im).trans (Complex.abs_im_le_norm (z - 1))))
        _ = 2 := by norm_num
    · rw [hspec.2.2.2.2.2.1 h1]; simp
  obtain ⟨hsum_had, hhad_eq⟩ :=
    logDeriv_sub_logDeriv_hadamard_orderOne hE_diff hE_ne hord1 hEs_ne hEs₂_ne
  let hterm : ℂ → ℂ := fun ρ ↦
    (analyticOrderNatAt d.entireCompletion ρ : ℂ) * ((s - ρ)⁻¹ - (s₂ - ρ)⁻¹)
  have hcount_T :
      (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand T 1) : ℝ) ≤
        B_band * Real.log ((|m| : ℝ) + 4) := by
    have hq := le_mul_of_one_le_right hlogQ_nn hlogm_ge1
    have hn := mul_le_mul_of_nonneg_left hlogT_le (Nat.cast_nonneg d.degree)
    exact (hband T).trans (by dsimp only [B_band]; nlinarith)
  have hslice0_le (F₀ : Finset ℂ) (hF₀ : ∀ ρ ∈ F₀, ⌊|ρ.im - T|⌋₊ = 0) :
      ∑ ρ ∈ F₀, ‖hterm ρ‖ ≤ (B_band * (4 * B_band + 5)) * (Real.log ((|m| : ℝ) + 4)) ^ 2 := by
    let F₀' := F₀.filter (fun ρ ↦ d.entireCompletion ρ = 0)
    have hfilt : ∑ ρ ∈ F₀, ‖hterm ρ‖ = ∑ ρ ∈ F₀', ‖hterm ρ‖ :=
      (Finset.sum_filter_of_ne fun ρ _ hne ↦ by
        by_contra hne0
        have hord0 : analyticOrderNatAt d.entireCompletion ρ = 0 := by
          simp [analyticOrderNatAt, (hE_diff.analyticAt ρ).analyticOrderAt_eq_zero.mpr hne0]
        exact hne (by simp [hterm, hord0])).symm
    rw [hfilt]
    have hsub_band : ∀ ρ ∈ F₀', ρ ∈ criticalHorizontalBand T 1 := fun ρ hρ ↦ by
      obtain ⟨hρF, hρz⟩ := Finset.mem_filter.mp hρ
      have ⟨h1, h2⟩ := hzero_cs ρ hρz
      exact (mem_criticalHorizontalBand_iff T 1 ρ).mpr
        ⟨h1, h2, (Nat.floor_eq_zero.mp (hF₀ ρ hρF)).le⟩
    have hpt (ρ : ℂ) (hρ : ρ ∈ F₀') :
        ‖hterm ρ‖ ≤ ((MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat : ℝ) * (δ⁻¹ + 1) := by
      obtain ⟨_, hρz⟩ := Finset.mem_filter.mp hρ
      have ⟨_, hcs2⟩ := hzero_cs ρ hρz
      rw [hord_div ρ hρz]; dsimp only [hterm]; rw [norm_mul, Complex.norm_natCast]
      have h1 : ‖(s - ρ)⁻¹‖ ≤ δ⁻¹ := by
        rw [norm_inv]; refine inv_anti₀ hδ_pos ?_
        have him_eq : |(s - ρ).im| = |ρ.im - T| := by rw [sub_im, hs_im, abs_sub_comm]
        exact (hsep_all ρ hρz).trans (him_eq ▸ Complex.abs_im_le_norm (s - ρ))
      have h2 : ‖(s₂ - ρ)⁻¹‖ ≤ 1 := by
        rw [norm_inv]; refine inv_le_one_of_one_le₀ ?_
        exact (show (1 : ℝ) ≤ (s₂ - ρ).re by simp [s₂]; linarith).trans
          ((le_abs_self _).trans (Complex.abs_re_le_norm (s₂ - ρ)))
      exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add h1 h2))
        (Nat.cast_nonneg _)
    have hδ_inv : δ⁻¹ + 1 ≤ (4 * B_band + 5) * Real.log ((|m| : ℝ) + 4) := by
      have heq : δ⁻¹ = 4 * ((Zm.card : ℝ) + 1) := by dsimp only [δ]; rw [inv_div, div_one]
      rw [heq]; nlinarith [hZm_bd, hlogm_ge1]
    have hδ1_nn : 0 ≤ δ⁻¹ + 1 := by linarith [inv_pos.mpr hδ_pos]
    have hB_log_nn : 0 ≤ B_band * Real.log ((|m| : ℝ) + 4) := mul_nonneg hB_nn (by linarith)
    calc ∑ ρ ∈ F₀', ‖hterm ρ‖
        ≤ (∑ ρ ∈ F₀', ((MeromorphicOn.divisor (lFunction d) Set.univ ρ).toNat : ℝ)) *
            (δ⁻¹ + 1) := by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum hpt
      _ ≤ (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand T 1) : ℝ) *
            (δ⁻¹ + 1) :=
          mul_le_mul_of_nonneg_right (sum_divisor_toNat_le_zeroCount d T F₀' hsub_band) hδ1_nn
      _ ≤ (B_band * Real.log ((|m| : ℝ) + 4)) * ((4 * B_band + 5) * Real.log ((|m| : ℝ) + 4)) :=
          mul_le_mul hcount_T hδ_inv hδ1_nn hB_log_nn
      _ = (B_band * (4 * B_band + 5)) * (Real.log ((|m| : ℝ) + 4)) ^ 2 := by ring
  have hhad_bound : ‖logDeriv d.entireCompletion s - logDeriv d.entireCompletion s₂‖ ≤
      (B_band * (4 * B_band + 5) + 6 * C_LO * (Real.log Q + n) * S2 + 24 * C_LO * n * S32) *
        (Real.log ((|m| : ℝ) + 4)) ^ 2 := by
    simp only [logDeriv_apply]; rw [hhad_eq]
    refine (norm_tsum_le_tsum_norm hsum_had.norm).trans
      (le_of_tendsto hsum_had.norm.hasSum (Eventually.of_forall fun F ↦ ?_))
    let K : Finset ℕ := F.image (fun ρ : ℂ ↦ ⌊|ρ.im - T|⌋₊)
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun ρ : ℂ ↦ ⌊|ρ.im - T|⌋₊) (t := K)
      (fun ρ hρ ↦ Finset.mem_image_of_mem _ hρ)]
    let g_tail : ℕ → ℝ := fun j ↦
      (6 * C_LO * (Real.log Q + n) * Real.log ((|m| : ℝ) + 4)) * ((j : ℝ) + 1) ^ (-(2 : ℝ)) +
      (24 * C_LO * n) * ((j : ℝ) + 1) ^ (-(3 / 2 : ℝ))
    have hg_sum : Summable g_tail := (hsum_j2.mul_left _).add (hsum_j32.mul_left _)
    have hg_tsum : ∑' j : ℕ, g_tail j =
        (6 * C_LO * (Real.log Q + n) * Real.log ((|m| : ℝ) + 4)) * S2 + (24 * C_LO * n) * S32 := by
      dsimp only [g_tail, S2, S32]
      rw [Summable.tsum_add (hsum_j2.mul_left _) (hsum_j32.mul_left _),
        tsum_mul_left, tsum_mul_left]
    have hsplit : (∑ k ∈ K, ∑ ρ ∈ F.filter (fun ρ : ℂ ↦ ⌊|ρ.im - T|⌋₊ = k), ‖hterm ρ‖) ≤
        (B_band * (4 * B_band + 5)) * (Real.log ((|m| : ℝ) + 4)) ^ 2 + ∑' j : ℕ, g_tail j := by
      rw [← Finset.sum_filter_add_sum_filter_not K (· = 0)]
      refine add_le_add ?_ ?_
      · by_cases h0 : (0 : ℕ) ∈ K
        · have hf0 : K.filter (· = 0) = {0} := by
            ext k; simp only [Finset.mem_filter, Finset.mem_singleton]
            exact ⟨fun hk ↦ hk.2, fun hk ↦ ⟨hk ▸ h0, hk⟩⟩
          rw [hf0, Finset.sum_singleton]
          exact hslice0_le _ fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2
        · have hf0 : K.filter (· = 0) = ∅ := by
            ext k; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            exact fun hk h0' ↦ h0 (h0' ▸ hk)
          rw [hf0, Finset.sum_empty]
          exact mul_nonneg (mul_nonneg hB_nn (by linarith)) (sq_nonneg _)
      · let K' : Finset ℕ := (K.filter (· ≠ 0)).image (· - 1)
        have hbij : (∑ k ∈ K.filter (· ≠ 0),
            ∑ ρ ∈ F.filter (fun ρ : ℂ ↦ ⌊|ρ.im - T|⌋₊ = k), ‖hterm ρ‖) =
            ∑ j ∈ K', ∑ ρ ∈ F.filter (fun ρ : ℂ ↦ ⌊|ρ.im - T|⌋₊ = j + 1), ‖hterm ρ‖ := by
          refine Finset.sum_nbij (· - 1) (fun k hk ↦ Finset.mem_image_of_mem _ hk) ?_ ?_ ?_
          · intro a ha b hb hab
            have ha' : a ≠ 0 := (Finset.mem_filter.mp ha).2
            have hb' : b ≠ 0 := (Finset.mem_filter.mp hb).2
            dsimp only at hab; omega
          · intro j hj; obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj; exact ⟨k, hk, rfl⟩
          · intro k hk
            rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hk).2)]
        rw [hbij]
        exact (Finset.sum_le_sum fun j _ ↦
          hadamard_slice_pos_bound hspec hCLO hband hT_abs_le hσ_lo hσ_hi j _
            fun ρ hρ ↦ (Finset.mem_filter.mp hρ).2).trans
          (hg_sum.sum_le_tsum K' fun j _ ↦ add_nonneg
            (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
              (add_nonneg hlogQ_nn (Nat.cast_nonneg _))) (by linarith [hlogm_ge1])) (by positivity))
            (by positivity))
    rw [hg_tsum] at hsplit
    have hlog_sq : Real.log ((|m| : ℝ) + 4) ≤ (Real.log ((|m| : ℝ) + 4)) ^ 2 := by
      rw [sq]; exact le_mul_of_one_le_right (by linarith [hlogm_ge1]) hlogm_ge1
    have h1_sq : (1 : ℝ) ≤ (Real.log ((|m| : ℝ) + 4)) ^ 2 := hlogm_ge1.trans hlog_sq
    have hA1 := mul_le_mul_of_nonneg_left hlog_sq
      (by positivity : 0 ≤ 6 * C_LO * (Real.log Q + n) * S2)
    have hA2 := mul_le_mul_of_nonneg_left h1_sq (by positivity : 0 ≤ 24 * C_LO * n * S32)
    linarith
  have hγs_le : ‖logDeriv d.gammaFactor s‖ ≤ Cγ * n * Real.log ((|m| : ℝ) + 4) := by
    have h1 := hγ_bd d hR hC (s := s) (by simp [s]; linarith) (by simp [s]; linarith)
      (by rw [hs_im]; linarith)
    rw [hs_im] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hlogT_le (by positivity))
  have hγs₂_le : ‖logDeriv d.gammaFactor s₂‖ ≤ Cγ * n * Real.log ((|m| : ℝ) + 4) := by
    have h1 := hγ_bd d hR hC (s := s₂) (by simp [s₂]; norm_num) (by simp [s₂])
      (by rw [hs₂_im]; linarith)
    rw [hs₂_im] at h1; exact h1.trans (mul_le_mul_of_nonneg_left hlogT_le (by positivity))
  let P1 : ℂ := ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s - p)
  let P2 : ℂ := ∑ p ∈ d.polarOrder.support, (d.polarOrder p : ℂ) / (s₂ - p)
  have hpol_s : ‖P1‖ ≤ 2 := hpol_le s (by rw [hs_im]; linarith)
  have hpol_s₂ : ‖P2‖ ≤ 2 := hpol_le s₂ (by rw [hs₂_im]; linarith)
  have hld_s₂ := hld2_le T
  rw [norm_neg, show logDeriv (lFunction d) s =
      (logDeriv (lFunction d) s - logDeriv (lFunction d) s₂) + logDeriv (lFunction d) s₂ by ring,
    hdiff_id]
  have htri : ‖(logDeriv d.entireCompletion s - logDeriv d.entireCompletion s₂) - (P1 - P2) -
      (logDeriv d.gammaFactor s - logDeriv d.gammaFactor s₂) + logDeriv (lFunction d) s₂‖ ≤
      ‖logDeriv d.entireCompletion s - logDeriv d.entireCompletion s₂‖ + (‖P1‖ + ‖P2‖) +
      (‖logDeriv d.gammaFactor s‖ + ‖logDeriv d.gammaFactor s₂‖) + ‖logDeriv (lFunction d) s₂‖ := by
    have h1 := norm_add_le ((logDeriv d.entireCompletion s - logDeriv d.entireCompletion s₂) -
      (P1 - P2) - (logDeriv d.gammaFactor s - logDeriv d.gammaFactor s₂))
      (logDeriv (lFunction d) s₂)
    have h2 := norm_sub_le ((logDeriv d.entireCompletion s - logDeriv d.entireCompletion s₂) -
      (P1 - P2)) (logDeriv d.gammaFactor s - logDeriv d.gammaFactor s₂)
    linarith [
      norm_sub_le (logDeriv d.entireCompletion s - logDeriv d.entireCompletion s₂) (P1 - P2),
      norm_sub_le P1 P2, norm_sub_le (logDeriv d.gammaFactor s) (logDeriv d.gammaFactor s₂)]
  have hlog_sq : Real.log ((|m| : ℝ) + 4) ≤ (Real.log ((|m| : ℝ) + 4)) ^ 2 := by
    rw [sq]; exact le_mul_of_one_le_right (by linarith [hlogm_ge1]) hlogm_ge1
  have h1_sq : (1 : ℝ) ≤ (Real.log ((|m| : ℝ) + 4)) ^ 2 := hlogm_ge1.trans hlog_sq
  have hM2_le : M2 ≤ M2 * (Real.log ((|m| : ℝ) + 4)) ^ 2 := le_mul_of_one_le_right hM2_nn h1_sq
  have hγ_le : 2 * Cγ * n * Real.log ((|m| : ℝ) + 4) ≤
      (2 * Cγ * n) * (Real.log ((|m| : ℝ) + 4)) ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hlog_sq (by positivity : 0 ≤ 2 * Cγ * n); linarith
  have h5_le : (4 : ℝ) ≤ 5 * (Real.log ((|m| : ℝ) + 4)) ^ 2 := by linarith
  dsimp only [C_H]
  calc _ ≤ _ := htri
    _ ≤ (B_band * (4 * B_band + 5) + 6 * C_LO * (Real.log Q + n) * S2 +
          24 * C_LO * n * S32) * (Real.log ((|m| : ℝ) + 4)) ^ 2 +
        (2 + 2) + (Cγ * n * Real.log ((|m| : ℝ) + 4) + Cγ * n * Real.log ((|m| : ℝ) + 4)) + M2 :=
      add_le_add (add_le_add (add_le_add hhad_bound (add_le_add hpol_s hpol_s₂))
        (add_le_add hγs_le hγs₂_le)) hld_s₂
    _ ≤ _ := by
      have hsum_le : (4 : ℝ) + 2 * Cγ * n * Real.log ((|m| : ℝ) + 4) + M2 ≤
          (M2 + 4 + 2 * Cγ * n + 1) * (Real.log ((|m| : ℝ) + 4)) ^ 2 := by linarith
      linarith

/-! ### 5. Rectangle Residue Theorem and Proof of `hecke_smooth_explicit_formula` -/

/-- **Smooth explicit formula for primitive ray-class Hecke `L`-functions** under the Hecke–Tate
analytic continuation hypothesis `hHT`. -/
theorem hecke_smooth_explicit_formula
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (ψ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData,
        d.degree = Module.finrank ℚ K ∧
        (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm ψ.conductor.finitePart ∧
        d.coeff = TauCeti.normCoeff K ψ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
        (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧ (∀ ν ∈ d.gammaC, ν = 0) ∧
        (ψ.character ≠ 1 → d.polarOrder = 0) ∧
        (ψ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
        d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
        d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
        (ψ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
        (ψ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s))
    {K : Type} [Field K] [NumberField K]
    {𝔪 : GlobalNumberFields.Modulus K} (χ : GlobalNumberFields.RayClassCharacter 𝔪)
    {f : ℝ → ℝ} (hf : IsAdmissibleContourWeight f) {x : ℝ} (hx : 1 < x) :
    Summable (fun ρ : ℂ ↦ criticalStrip.indicator (fun ρ : ℂ ↦
        (analyticOrderNatAt (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) ρ : ℂ) *
          bilatLaplace f (-ρ * (Real.log x : ℂ))) ρ) ∧
    MeasureTheory.Integrable (fun t : ℝ ↦
        (-(deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
              (-1 / 2 + (t : ℂ) * Complex.I) /
            heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character
              (-1 / 2 + (t : ℂ) * Complex.I))) *
          bilatLaplace f (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ))) ∧
    ((Real.log x : ℂ)⁻¹ *
      ∑ᶠ n : ℕ, TauCeti.normCoeff K
          ((PrimitiveRayClassCharacter.of
            χ).character.toUnitaryIdealWeight.toIdealArithmeticFunction.vonMangoldtTransform) n *
        (f (Real.log (n : ℝ) / Real.log x) : ℂ)) =
      Set.indicator ({1} : Set (GlobalNumberFields.RayClassCharacter 𝔪))
        (fun _ ↦ bilatLaplace f (-(Real.log x : ℂ))) χ -
        (∑' ρ : ℂ, criticalStrip.indicator (fun ρ : ℂ ↦
          (analyticOrderNatAt (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) ρ : ℂ) *
            bilatLaplace f (-ρ * (Real.log x : ℂ))) ρ) -
        (analyticOrderNatAt (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character) 0 : ℂ) *
          bilatLaplace f 0 +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
          ∫ t : ℝ,
            (-(deriv (heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character)
                  (-1 / 2 + (t : ℂ) * Complex.I) /
                heckeLFunctionC (PrimitiveRayClassCharacter.of χ).character
                  (-1 / 2 + (t : ℂ) * Complex.I))) *
              bilatLaplace f (-(-1 / 2 + (t : ℂ) * Complex.I) * (Real.log x : ℂ)) := by
  classical
  let ψ : PrimitiveRayClassCharacter K := PrimitiveRayClassCharacter.of χ
  obtain ⟨d, hspec⟩ := hHT K ψ
  have hLeq : lFunction d = heckeLFunctionC ψ.character := heckeLFunctionC_eq_lFunction hspec
  obtain ⟨C_LO, _, hCLO, _, hstrip⟩ := hecke_strip_and_band_bounds hHT
  obtain ⟨hband_raw, hleft_bd_raw, hne_left_raw, _, _, _⟩ := hstrip K 𝔪
  have hcond_eq : ((d.conductor : ℕ) : ℝ) = ((NumberField.discr K).natAbs : ℝ) *
      (Ideal.absNorm ψ.conductor.finitePart : ℝ) := by rw [hspec.2.1, Nat.cast_mul]
  have hband (t : ℝ) :
      (TauCeti.zeroCount (lFunction d) Set.univ (criticalHorizontalBand t 1) : ℝ) ≤
        C_LO * (Real.log ((d.conductor : ℕ) : ℝ) + (d.degree : ℝ) * Real.log (|t| + 3)) := by
    rw [hLeq, hspec.1, hcond_eq]; exact hband_raw χ t
  have hleft_bd (t : ℝ) :
      ‖-(deriv (lFunction d) (-1 / 2 + (t : ℂ) * Complex.I) /
          lFunction d (-1 / 2 + (t : ℂ) * Complex.I))‖ ≤
        C_LO * (Real.log ((d.conductor : ℕ) : ℝ) + (d.degree : ℝ) * Real.log (|t| + 3)) := by
    rw [hLeq, hspec.1, hcond_eq]; exact hleft_bd_raw χ t
  have hne_left : ∀ s : ℂ, -1 / 2 ≤ s.re → s.re ≤ 0 → s ≠ 0 → lFunction d s ≠ 0 :=
    fun s h1 h2 h3 ↦ hLeq ▸ hne_left_raw χ s h1 h2 h3
  have hsum_zeros := summable_criticalStrip_zero_terms hspec hCLO hband hf hx
  have hint_left := integrable_neg_half_line hspec hCLO hne_left hleft_bd hf hx
  obtain ⟨hint_right, hright_eq⟩ := right_line_integral_eq_finsum hspec hf hx
  rw [← hLeq]
  refine ⟨hsum_zeros, hint_left, ?_⟩
  let F : ℂ → ℂ := fun s ↦ bilatLaplace f (-s * (Real.log x : ℂ))
  let G : ℂ → ℂ := fun s ↦ (-logDeriv (lFunction d) s) * F s
  have hF_diff : Differentiable ℂ F := differentiable_bilatLaplace_scaled hf x
  have hG_eq_div (s : ℂ) : G s = (-(deriv (lFunction d) s / lFunction d s)) * F s := by
    simp only [G, logDeriv_apply]
  obtain ⟨C_H, hCH_pos, hhoriz⟩ := exists_horizontal_logDeriv_bound hspec hCLO hband
  have hpos_ex (k : ℕ) := hhoriz ((k : ℤ) + 2) (by rw [abs_of_nonneg (by positivity)]; omega)
  have hneg_ex (k : ℕ) :=
    hhoriz (-((k : ℤ) + 3)) (by rw [abs_neg, abs_of_nonneg (by positivity)]; omega)
  choose Tpos hTp_lo hTp_hi hTp_nz hTp_bd using hpos_ex
  choose Tneg hTn_lo hTn_hi hTn_nz hTn_bd using hneg_ex
  have hTp_tendsto : Tendsto Tpos atTop atTop :=
    tendsto_atTop_mono (fun k ↦ by have h1 := hTp_lo k; push_cast at h1; linarith)
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
  have hTn_tendsto : Tendsto Tneg atTop atBot :=
    tendsto_atBot_mono (fun k ↦ by
        have h1 := hTn_hi k; push_cast at h1; change Tneg k ≤ -((k : ℝ) + 2); linarith)
      (tendsto_neg_atTop_atBot.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ)))))
  obtain ⟨CF_strip, hCF_strip, hF_strip⟩ := exists_norm_bilatLaplace_scaled_le hf hx (-1 / 2) 2
  have hhoriz_vanish (T : ℕ → ℝ) (m_seq : ℕ → ℤ)
      (hT_ge : ∀ k : ℕ, (k : ℝ) + 2 ≤ 1 + |T k|)
      (hm_le : ∀ k : ℕ, (|m_seq k| : ℝ) ≤ (k : ℝ) + 3)
      (hbd : ∀ k (σ : ℝ), -1 / 2 ≤ σ → σ ≤ 2 →
        ‖-logDeriv (lFunction d) ((σ : ℂ) + (T k : ℂ) * Complex.I)‖ ≤
          C_H * (Real.log ((|m_seq k| : ℝ) + 4)) ^ 2) :
      Tendsto (fun k : ℕ ↦ ∫ σ in (-1 / 2 : ℝ)..2, G ((σ : ℂ) + (T k : ℂ) * Complex.I))
        atTop (𝓝 0) :=
    horiz_edge_tendsto_zero hCH_pos hCF_strip hT_ge fun k σ h1 h2 ↦ by
      dsimp only [G]; rw [norm_mul]
      have hF := hF_strip ((σ : ℂ) + (T k : ℂ) * Complex.I) (by simp; linarith) (by simpa using h2)
      rw [show ((σ : ℂ) + (T k : ℂ) * Complex.I).im = T k by simp] at hF
      have hlog_nn : 0 ≤ Real.log ((|m_seq k| : ℝ) + 4) :=
        Real.log_nonneg (by linarith [show (0 : ℝ) ≤ (|m_seq k| : ℝ) by positivity])
      have hlog_le : Real.log ((|m_seq k| : ℝ) + 4) ≤ Real.log ((k : ℝ) + 7) :=
        Real.log_le_log (by positivity) (by linarith [hm_le k])
      exact mul_le_mul ((hbd k σ h1 h2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlog_nn hlog_le 2) hCH_pos.le))
        hF (norm_nonneg _) (by positivity)
  have hhoriz_top_zero := hhoriz_vanish Tpos (fun k ↦ (k : ℤ) + 2)
    (fun k ↦ by have hlo := hTp_lo k; push_cast at hlo; rw [abs_of_pos (by linarith)]; linarith)
    (fun k ↦ by rw [abs_of_nonneg (by positivity)]; push_cast; linarith)
    (fun k σ h1 h2 ↦ (hTp_bd k σ h1 h2).2)
  have hhoriz_bot_zero := hhoriz_vanish Tneg (fun k ↦ -((k : ℤ) + 3))
    (fun k ↦ by have hhi := hTn_hi k; push_cast at hhi; rw [abs_of_neg (by linarith)]; linarith)
    (fun k ↦ by push_cast; rw [abs_neg, abs_of_nonneg (by positivity)])
    (fun k σ h1 h2 ↦ (hTn_bd k σ h1 h2).2)
  have hfin_box (k : ℕ) :
      ({ρ : ℂ | ρ ∈ criticalStrip ∧ Tneg k < ρ.im ∧ ρ.im < Tpos k} ∩
        Function.support (fun z ↦ (MeromorphicOn.divisor (lFunction d) Set.univ z).toNat)).Finite :=
    TauCeti.zeroCount_support_finite
      (MeromorphicOn.divisor_finite_inter_support (f := lFunction d)
        (((isBounded_Icc (0 : ℝ) 1).reProdIm (isBounded_Icc (Tneg k) (Tpos k))).subset fun z hz ↦ by
          obtain ⟨h1, h2⟩ := (mem_criticalStrip_iff z).mp hz.1
          exact ⟨⟨h1.le, h2.le⟩, hz.2.1.le, hz.2.2.le⟩) (subset_univ _))
  let Zk : ℕ → Finset ℂ := fun k ↦ (hfin_box k).toFinset
  have hres0 : TauCeti.Contour.residue G 0 = -(analyticOrderNatAt (lFunction d) 0 : ℂ) * F 0 := by
    simpa only [Int.cast_natCast] using residue_neg_logDeriv_mul_analytic
      (meromorphicOn_lFunction d 0 (mem_univ 0))
      (meromorphicOrderAt_lFunction_of_analyticAt hspec (s := 0) (fun _ ↦ by norm_num))
      (hF_diff.analyticAt 0)
  have hres1 : TauCeti.Contour.residue G 1 =
      Set.indicator ({1} : Set (GlobalNumberFields.RayClassCharacter 𝔪))
        (fun _ ↦ bilatLaplace f (-(Real.log x : ℂ))) χ := by
    have hL1 := meromorphicOn_lFunction d 1 (mem_univ 1)
    by_cases hχ1 : χ = 1
    · have hr := residue_neg_logDeriv_mul_analytic hL1
        (meromorphicOrderAt_lFunction_one_of_eq_one hspec
          ((primitiveCharacter_eq_one_iff χ).mpr hχ1)) (hF_diff.analyticAt 1)
      rw [hχ1, Set.indicator_of_mem (Set.mem_singleton 1), hr]; simp [F]
    · have hψne : ψ.character ≠ 1 := fun h1 ↦ hχ1 ((primitiveCharacter_eq_one_iff χ).mp h1)
      have hord0 : analyticOrderNatAt (lFunction d) 1 = 0 := by
        simp [analyticOrderNatAt, (analyticAt_lFunction_of_ne_one hspec (s := 1)
          (fun h1 ↦ absurd h1 hψne)).analyticOrderAt_eq_zero.mpr
          (lFunction_ne_zero_of_one_le_re hspec (s := 1) (by norm_num) (fun h1 ↦ absurd h1 hψne))]
      have hr := residue_neg_logDeriv_mul_analytic hL1
        (meromorphicOrderAt_lFunction_of_analyticAt hspec (s := 1) (fun h1 ↦ absurd h1 hψne))
        (hF_diff.analyticAt 1)
      rw [Set.indicator_of_notMem (by simpa using hχ1), hr, hord0]; simp
  have hres_cs (ρ : ℂ) (hcs : ρ ∈ criticalStrip) :
      TauCeti.Contour.residue G ρ = -(analyticOrderNatAt (lFunction d) ρ : ℂ) * F ρ := by
    have ⟨_, h2⟩ := (mem_criticalStrip_iff ρ).mp hcs
    simpa only [Int.cast_natCast] using residue_neg_logDeriv_mul_analytic
      (meromorphicOn_lFunction d ρ (mem_univ ρ))
      (meromorphicOrderAt_lFunction_of_analyticAt hspec (s := ρ)
        (fun _ h1 ↦ by rw [h1] at h2; norm_num at h2))
      (hF_diff.analyticAt ρ)
  have hrect_id (k : ℕ) :
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (Tneg k)..(Tpos k), G ((2 : ℂ) + (t : ℂ) * Complex.I) =
      Set.indicator ({1} : Set (GlobalNumberFields.RayClassCharacter 𝔪))
        (fun _ ↦ bilatLaplace f (-(Real.log x : ℂ))) χ -
      (∑ ρ ∈ Zk k, (analyticOrderNatAt (lFunction d) ρ : ℂ) * F ρ) -
      (analyticOrderNatAt (lFunction d) 0 : ℂ) * F 0 +
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        (∫ t in (Tneg k)..(Tpos k), G ((-1 / 2 : ℂ) + (t : ℂ) * Complex.I)) -
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ σ in (-1 / 2 : ℝ)..2, G ((σ : ℂ) + (Tneg k : ℂ) * Complex.I)) -
          (∫ σ in (-1 / 2 : ℝ)..2, G ((σ : ℂ) + (Tpos k : ℂ) * Complex.I))) := by
    set zk : ℂ := (-1 / 2 : ℂ) + (Tneg k : ℂ) * Complex.I
    set wk : ℂ := (2 : ℂ) + (Tpos k : ℂ) * Complex.I
    have hzk_re : zk.re = -1 / 2 := by simp [zk]
    have hzk_im : zk.im = Tneg k := by simp [zk]
    have hwk_re : wk.re = 2 := by simp [wk]
    have hwk_im : wk.im = Tpos k := by simp [wk]
    have hTn_neg : Tneg k ≤ -2 := by have h := hTn_hi k; push_cast at h; linarith
    have hTp_pos : 2 ≤ Tpos k := by have h := hTp_lo k; push_cast at h; linarith
    set Sk : Finset ℂ := insert (0 : ℂ) (insert (1 : ℂ) (Zk k))
    set R_open : Set ℂ := Set.Ioo (-1 / 2 : ℝ) 2 ×ℂ Set.Ioo (Tneg k) (Tpos k)
    set Uk : Set ℂ := R_open ∪ {z : ℂ | AnalyticAt ℂ G z}
    have hUk_open : IsOpen Uk := (isOpen_Ioo.reProdIm isOpen_Ioo).union (isOpen_analyticAt ℂ G)
    have hSk_in_open : ∀ s ∈ Sk, s ∈ R_open := fun s hs ↦ by
      simp only [Sk, Finset.mem_insert] at hs
      rcases hs with rfl | rfl | hmem
      · exact ⟨⟨by norm_num, by norm_num⟩, by simp; linarith, by simp; linarith⟩
      · exact ⟨⟨by norm_num, by norm_num⟩, by simp; linarith, by simp; linarith⟩
      · have ⟨hcs, h3, h4⟩ := ((hfin_box k).mem_toFinset.mp hmem).1
        obtain ⟨h1, h2⟩ :=
          (mem_criticalStrip_iff s).mp hcs; exact ⟨⟨by linarith, by linarith⟩, h3, h4⟩
    have hG_an_rect_compl : ∀ z ∈ Complex.Rectangle zk wk, z ∉ Sk → AnalyticAt ℂ G z := by
      intro z hz hz_not
      have hz_re : -1 / 2 ≤ z.re ∧ z.re ≤ 2 := by
        have h1 := hz.1; rwa [hzk_re, hwk_re, Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 2)] at h1
      have hz_im : Tneg k ≤ z.im ∧ z.im ≤ Tpos k := by
        have h1 := hz.2; rwa [hzk_im, hwk_im, Set.uIcc_of_le (by linarith)] at h1
      have hz0 : z ≠ 0 := fun h0 ↦ hz_not (by simp [Sk, h0])
      have hz1 : z ≠ 1 := fun h1 ↦ hz_not (by simp [Sk, h1])
      refine ((AnalyticAt.logDeriv (analyticAt_lFunction_of_ne_one hspec fun _ ↦ hz1) ?_).neg).mul
        (hF_diff.analyticAt z)
      by_cases hre0 : z.re ≤ 0
      · exact hne_left z hz_re.1 hre0 hz0
      · push Not at hre0
        by_cases hre1 : 1 ≤ z.re
        · exact lFunction_ne_zero_of_one_le_re hspec hre1 fun _ ↦ hz1
        · push Not at hre1
          rcases hz_im.1.eq_or_lt with hbot | hgt_bot
          · rw [show z = (z.re : ℂ) + (Tneg k : ℂ) * Complex.I by rw [hbot, Complex.re_add_im]]
            exact (hTn_bd k z.re hz_re.1 hz_re.2).1
          · rcases hz_im.2.eq_or_lt with htop | hlt_top
            · rw [show z = (z.re : ℂ) + (Tpos k : ℂ) * Complex.I by rw [← htop, Complex.re_add_im]]
              exact (hTp_bd k z.re hz_re.1 hz_re.2).1
            · intro hLz0
              have hp3 := analyticOrderNatAt_entireCompletion_eq_lFunction hspec hre0
                (polarOrder_eq_zero_of_ne_zero_one hspec hz0 hz1)
              have hpos := ord_entireCompletion_pos_of_eq_zero hspec (hp3.1.mpr hLz0)
              have hmemZk : z ∈ Zk k := (hfin_box k).mem_toFinset.mpr
                ⟨⟨(mem_criticalStrip_iff z).mpr ⟨hre0, hre1⟩, hgt_bot, hlt_top⟩,
                  by rw [Function.mem_support, hp3.2.2]; omega⟩
              exact hz_not (by simp [Sk, hmemZk])
    have hRect_sub : Complex.Rectangle zk wk ⊆ Uk := fun z hz ↦
      if hzS : z ∈ Sk then Or.inl (hSk_in_open z hzS) else Or.inr (hG_an_rect_compl z hz hzS)
    have hfront_off : ∀ z ∈ frontier (Complex.Rectangle zk wk), z ∉ Sk := fun z hz hzS ↦
      Set.disjoint_left.mp disjoint_interior_frontier (by
        rw [Complex.interior_rectangle (by linarith [hzk_re, hwk_re])
          (by linarith [hzk_im, hwk_im]), hzk_re, hwk_re, hzk_im, hwk_im]
        exact hSk_in_open z hzS) hz
    have hG_diff : DifferentiableOn ℂ G (Uk \ (Sk : Set ℂ)) := fun z ⟨hzU, hznot⟩ ↦ by
      have hznot' : z ∉ Sk := fun h ↦ hznot (Finset.mem_coe.mpr h)
      rcases hzU with hzopen | hzan
      · refine (hG_an_rect_compl z ⟨?_, ?_⟩ hznot').differentiableAt.differentiableWithinAt
        · rw [hzk_re, hwk_re, Set.uIcc_of_le (by norm_num : (-1 / 2 : ℝ) ≤ 2)]
          exact ⟨hzopen.1.1.le, hzopen.1.2.le⟩
        · rw [hzk_im, hwk_im, Set.uIcc_of_le (by linarith)]; exact ⟨hzopen.2.1.le, hzopen.2.2.le⟩
      · exact hzan.differentiableAt.differentiableWithinAt
    have hres_thm := TauCeti.Contour.classicalResidueTheorem_nullHomologous hUk_open hG_diff
      (Complex.isPiecewiseC1On_rectBoundary zk wk).absolutelyContinuousOnInterval
      (fun t _ ↦ hRect_sub (Complex.rectBoundary_mem_rectangle t)) (by simp)
      (fun t _ hm ↦ hfront_off _ (Complex.rectBoundary_mem_frontier t) (Finset.mem_coe.mp hm))
      (TauCeti.Contour.isNullHomologous_rectBoundary hRect_sub)
    have hbd_eq := Complex.integral_rectBoundary fun z hz ↦
      (hG_an_rect_compl z ((Complex.isClosed_rectangle zk wk).frontier_subset hz)
        (hfront_off z hz)).continuousAt.continuousWithinAt
    rw [hzk_re, hwk_re, hzk_im, hwk_im] at hbd_eq
    have h0_not_Zk : (0 : ℂ) ∉ Zk k := fun hm ↦ by
      have hcs := ((hfin_box k).mem_toFinset.mp hm).1.1
      rw [mem_criticalStrip_iff] at hcs; norm_num at hcs
    have h1_not_Zk : (1 : ℂ) ∉ Zk k := fun hm ↦ by
      have hcs := ((hfin_box k).mem_toFinset.mp hm).1.1
      rw [mem_criticalStrip_iff] at hcs; norm_num at hcs
    have hres_sum :
        (∑ s ∈ Sk, TauCeti.Contour.windingNumber (Complex.rectBoundary zk wk) 0 4 s *
          TauCeti.Contour.residue G s) =
        Set.indicator ({1} : Set (GlobalNumberFields.RayClassCharacter 𝔪))
          (fun _ ↦ bilatLaplace f (-(Real.log x : ℂ))) χ -
        (∑ ρ ∈ Zk k, (analyticOrderNatAt (lFunction d) ρ : ℂ) * F ρ) -
        (analyticOrderNatAt (lFunction d) 0 : ℂ) * F 0 := by
      rw [Finset.sum_congr rfl fun s hs ↦ by
        rw [TauCeti.Contour.windingNumber_rectBoundary_eq_one
          (by rw [hzk_re, hwk_re, hzk_im, hwk_im]; exact hSk_in_open s hs), one_mul]]
      dsimp only [Sk]
      rw [Finset.sum_insert (by simp [h0_not_Zk]), Finset.sum_insert h1_not_Zk, hres0, hres1,
        show ∑ ρ ∈ Zk k, TauCeti.Contour.residue G ρ =
          -∑ ρ ∈ Zk k, (analyticOrderNatAt (lFunction d) ρ : ℂ) * F ρ by
          rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun ρ hρ ↦ by
            rw [hres_cs ρ ((hfin_box k).mem_toFinset.mp hρ).1.1, neg_mul]]; ring
    have hcomb := hbd_eq.symm.trans hres_thm
    simp only [smul_eq_mul] at hcomb; rw [hres_sum] at hcomb
    have h2piI : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := mul_ne_zero
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hI_simp : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.I = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
      push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    set Rhs := Set.indicator ({1} : Set (GlobalNumberFields.RayClassCharacter 𝔪))
      (fun _ ↦ bilatLaplace f (-(Real.log x : ℂ))) χ -
      (∑ ρ ∈ Zk k, (analyticOrderNatAt (lFunction d) ρ : ℂ) * F ρ) -
      (analyticOrderNatAt (lFunction d) 0 : ℂ) * F 0
    have hdiv := congrArg (fun z : ℂ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * z) hcomb
    simp only [Complex.ofReal_ofNat, Complex.ofReal_div, Complex.ofReal_neg,
      Complex.ofReal_one] at hdiv
    set Ib := ∫ σ in (-1 / 2 : ℝ)..2, G ((σ : ℂ) + (Tneg k : ℂ) * Complex.I)
    set It := ∫ σ in (-1 / 2 : ℝ)..2, G ((σ : ℂ) + (Tpos k : ℂ) * Complex.I)
    set Ir := ∫ t in (Tneg k)..(Tpos k), G ((2 : ℂ) + (t : ℂ) * Complex.I)
    set Il := ∫ t in (Tneg k)..(Tpos k), G ((-1 / 2 : ℂ) + (t : ℂ) * Complex.I)
    have hL_alg : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        (Ib - It + Complex.I * Ir - Complex.I * Il) =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (Ib - It) +
        ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Ir - ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Il := by rw [← hI_simp]; ring
    have hR_alg : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (2 * (Real.pi : ℂ) * Complex.I * Rhs) =
        Rhs := by rw [← mul_assoc, inv_mul_cancel₀ h2piI, one_mul]
    rw [hL_alg, hR_alg] at hdiv; linear_combination hdiv
  let zterm : ℂ → ℂ := fun ρ ↦
    criticalStrip.indicator (fun ρ : ℂ ↦ (analyticOrderNatAt (lFunction d) ρ : ℂ) * F ρ) ρ
  have hZk_tendsto :
      Tendsto (fun k : ℕ ↦ ∑ ρ ∈ Zk k, (analyticOrderNatAt (lFunction d) ρ : ℂ) * F ρ)
      atTop (𝓝 (∑' ρ : ℂ, zterm ρ)) := by
    simp_rw [show ∀ k : ℕ, (∑ ρ ∈ Zk k, (analyticOrderNatAt (lFunction d) ρ : ℂ) * F ρ) =
      ∑ ρ ∈ Zk k, zterm ρ from fun k ↦ Finset.sum_congr rfl fun ρ hρ ↦ by
        dsimp only [zterm]; rw [Set.indicator_of_mem ((hfin_box k).mem_toFinset.mp hρ).1.1]]
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨s₀, hs₀⟩ := (Metric.tendsto_atTop.mp hsum_zeros.hasSum) ε hε
    let s_supp := s₀.filter (fun ρ ↦ ρ ∈ criticalStrip ∧ analyticOrderNatAt (lFunction d) ρ ≠ 0)
    obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ ρ ∈ s_supp, |ρ.im| < M := by
      by_cases hemp : s_supp.Nonempty
      · obtain ⟨M, hM⟩ := Finset.exists_max_image s_supp (fun ρ : ℂ ↦ |ρ.im|) hemp
        exact ⟨|M.im| + 1, fun ρ hρ ↦ by linarith [hM.2 ρ hρ]⟩
      · rw [Finset.not_nonempty_iff_eq_empty] at hemp; exact ⟨0, fun _ hρ ↦ by simp [hemp] at hρ⟩
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((hTp_tendsto.eventually (eventually_gt_atTop M)).and
        (hTn_tendsto.eventually (eventually_lt_atBot (-M))))
    refine ⟨N, fun k hk ↦ ?_⟩
    have hsub : s_supp ⊆ Zk k := fun ρ hρ ↦ by
      obtain ⟨_, hcs, hord_ne⟩ := Finset.mem_filter.mp hρ
      obtain ⟨hcs1, hcs2⟩ := (mem_criticalStrip_iff ρ).mp hcs
      have ⟨hhi, hlo⟩ := hN k hk
      have hp3 := analyticOrderNatAt_entireCompletion_eq_lFunction hspec hcs1
        (polarOrder_eq_zero_of_ne_zero_one hspec
          (fun h0 ↦ by rw [h0] at hcs1; norm_num at hcs1)
          (fun h1 ↦ by rw [h1] at hcs2; norm_num at hcs2))
      exact (hfin_box k).mem_toFinset.mpr ⟨⟨hcs, by linarith [(abs_lt.mp (hM ρ hρ)).1],
        by linarith [(abs_lt.mp (hM ρ hρ)).2]⟩,
        by rw [Function.mem_support, hp3.2.2, hp3.2.1]; exact hord_ne⟩
    rw [Finset.sum_subset Finset.subset_union_left fun ρ hρU hρnot ↦ by
      have hρs₀ := (Finset.mem_union.mp hρU).resolve_left hρnot
      dsimp only [zterm]
      by_cases hcs : ρ ∈ criticalStrip
      · rw [Set.indicator_of_mem hcs]
        by_cases hord0 : analyticOrderNatAt (lFunction d) ρ = 0
        · simp [hord0]
        · exact absurd (hsub (Finset.mem_filter.mpr ⟨hρs₀, hcs, hord0⟩)) hρnot
      · exact Set.indicator_of_notMem hcs _]
    exact hs₀ (Zk k ∪ s₀) Finset.subset_union_right
  have hlhs_tendsto :=
    (MeasureTheory.intervalIntegral_tendsto_integral hint_right hTn_tendsto hTp_tendsto).const_mul
      ((2 * Real.pi : ℝ) : ℂ)⁻¹
  have hleft_tendsto :=
    (MeasureTheory.intervalIntegral_tendsto_integral (by simpa only [hG_eq_div] using hint_left)
      hTn_tendsto hTp_tendsto).const_mul ((2 * Real.pi : ℝ) : ℂ)⁻¹
  have hhoriz_tendsto :
      Tendsto (fun k : ℕ ↦ (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((∫ σ in (-1 / 2 : ℝ)..2, G ((σ : ℂ) + (Tneg k : ℂ) * Complex.I)) -
          (∫ σ in (-1 / 2 : ℝ)..2, G ((σ : ℂ) + (Tpos k : ℂ) * Complex.I)))) atTop (𝓝 0) := by
    simpa using (hhoriz_bot_zero.sub hhoriz_top_zero).const_mul (2 * (Real.pi : ℂ) * Complex.I)⁻¹
  have hrhs_tendsto :
      Tendsto (fun k : ℕ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
        ∫ t in (Tneg k)..(Tpos k), G ((2 : ℂ) + (t : ℂ) * Complex.I)) atTop
        (𝓝 (Set.indicator ({1} : Set (GlobalNumberFields.RayClassCharacter 𝔪))
              (fun _ ↦ bilatLaplace f (-(Real.log x : ℂ))) χ -
            (∑' ρ : ℂ, zterm ρ) - (analyticOrderNatAt (lFunction d) 0 : ℂ) * F 0 +
            ((2 * Real.pi : ℝ) : ℂ)⁻¹ * ∫ t : ℝ, G ((-1 / 2 : ℂ) + (t : ℂ) * Complex.I))) := by
    rw [← sub_zero (_ + _)]
    exact ((((tendsto_const_nhds.sub hZk_tendsto).sub tendsto_const_nhds).add
      hleft_tendsto).sub hhoriz_tendsto).congr fun k ↦ (hrect_id k).symm
  have hlim_eq := tendsto_nhds_unique hlhs_tendsto hrhs_tendsto
  have hF0 : F 0 = bilatLaplace f 0 := by simp [F]
  rw [← hright_eq, hlim_eq, hF0]; simp only [hG_eq_div, zterm, F]
end TauCeti.LFunctions
