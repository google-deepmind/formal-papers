/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassMellin
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff

import Mathlib.LinearAlgebra.Countable
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Estimates
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Regroup
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.LFunctions.Theta.Surface.Invariance
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice

/-!
# Mellin Unfolding of the Hecke Theta Kernel on `Re s > 1`

This module unfolds the Mellin transform `(rayClassFEPair χ).Λ s` on the half-plane `1 < s.re`
by folding the unit fundamental domain `unitFundamentalDomain K` back to `normOneSurface K` via
Fubini–Tonelli, evaluating the archimedean Mellin integrals into products of `Gammaℝ` and `Gammaℂ`,
and regrouping nonzero ideal elements over principal multiples of ideal-class representatives.

## Main results

* `TauCeti.LFunctions.rayClassFEPair_Λ_eq_dirichlet`: on `1 < s.re`,
  `(rayClassFEPair χ).Λ s = (|d_K| N(𝔣))^(s / 2) * Γ_χ(s) * L(s, χ)`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units
  TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped BigOperators ComplexConjugate Pointwise Real Topology nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

private theorem countable_unitQuot_unfold : Countable ((𝓞 K)ˣ ⧸ torsion K) := by
  have hO : Countable (𝓞 K) := Countable.of_moduleFinite (R := ℤ)
  have hU : Countable (𝓞 K)ˣ :=
    Function.Injective.countable (f := fun u : (𝓞 K)ˣ ↦ ((u : 𝓞 K), ((u⁻¹ : (𝓞 K)ˣ) : 𝓞 K)))
      fun _ _ h ↦ Units.ext (Prod.mk.inj h).1
  exact Quotient.countable

private theorem countable_idealSet_unfold (J : (Ideal (𝓞 K))⁰) : Countable (idealSet K J) := by
  have hO : Countable (𝓞 K) := Countable.of_moduleFinite (R := ℤ)
  refine Function.Injective.countable
    (f := fun x : idealSet K J ↦ (preimageOfMemIntegerSet (idealSetEquiv K J x).val : 𝓞 K))
    fun x₁ x₂ h ↦ Subtype.ext ?_
  have h1 := mixedEmbedding_preimageOfMemIntegerSet (idealSetEquiv K J x₁).val
  have h2 := mixedEmbedding_preimageOfMemIntegerSet (idealSetEquiv K J x₂).val
  have h1' : mixedEmbedding K (algebraMap (𝓞 K) K
      (preimageOfMemIntegerSet (idealSetEquiv K J x₁).val)) = (x₁ : mixedSpace K) := by
    simp [idealSetEquiv_apply]
  have h2' : mixedEmbedding K (algebraMap (𝓞 K) K
      (preimageOfMemIntegerSet (idealSetEquiv K J x₂).val)) = (x₂ : mixedSpace K) := by
    simp [idealSetEquiv_apply]
  dsimp only at h
  rw [← h1', h, h2']

private def idealSetGen (J : (Ideal (𝓞 K))⁰) (x : idealSet K J) : 𝓞 K :=
  preimageOfMemIntegerSet (idealSetEquiv K J x).val

private theorem idealSetGen_mem (J : (Ideal (𝓞 K))⁰) (x : idealSet K J) :
    idealSetGen J x ∈ (J : Ideal (𝓞 K)) :=
  (idealSetEquiv K J x).property

private theorem mixedEmbedding_idealSetGen (J : (Ideal (𝓞 K))⁰) (x : idealSet K J) :
    mixedEmbedding K (algebraMap (𝓞 K) K (idealSetGen J x)) = (x : mixedSpace K) := by
  simp [idealSetGen, idealSetEquiv_apply]

private theorem idealSetGen_ne_zero (J : (Ideal (𝓞 K))⁰) (x : idealSet K J) :
    idealSetGen J x ≠ 0 := by
  intro h0
  have hpos := fundamentalCone.norm_pos_of_mem x.property.1
  rw [← mixedEmbedding_idealSetGen J x, h0, map_zero, map_zero, map_zero] at hpos
  exact lt_irrefl 0 hpos

omit [NumberField K] in
private theorem unit_smul_mixedEmbedding_ringOfIntegers (u : (𝓞 K)ˣ) (a : 𝓞 K) :
    u • mixedEmbedding K (algebraMap (𝓞 K) K a) =
      mixedEmbedding K (algebraMap (𝓞 K) K ((u : 𝓞 K) * a)) := by
  rw [map_mul, map_mul]; rfl

private def idealSetUnitEquiv (J : (Ideal (𝓞 K))⁰) :
    ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J ≃
      {a : (J : Ideal (𝓞 K)) // (a : 𝓞 K) ≠ 0} :=
  have hnorm_ne (a : {a : (J : Ideal (𝓞 K)) // (a : 𝓞 K) ≠ 0}) :
      mixedEmbedding.norm (mixedEmbedding K (algebraMap (𝓞 K) K (a.val : 𝓞 K))) ≠ 0 := by
    rw [mixedEmbedding.norm_eq_norm]
    have haK : algebraMap (𝓞 K) K (a.val : 𝓞 K) ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr a.property
    exact Rat.cast_ne_zero.mpr (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr haK))
  have hmem_lat (a : 𝓞 K) (ha : a ∈ (J : Ideal (𝓞 K))) :
      mixedEmbedding K (algebraMap (𝓞 K) K a) ∈ idealLattice K (FractionalIdeal.mk0 K J) := by
    rw [mem_idealLattice]
    refine ⟨algebraMap (𝓞 K) K a, ?_, rfl⟩
    rw [FractionalIdeal.coe_mk0]
    exact (FractionalIdeal.mem_coeIdeal _).mpr ⟨a, ha, rfl⟩
  { toFun := fun ⟨q, x⟩ ↦
      ⟨⟨(q.out : 𝓞 K) * idealSetGen J x, Ideal.mul_mem_left _ _ (idealSetGen_mem J x)⟩,
        mul_ne_zero q.out.ne_zero (idealSetGen_ne_zero J x)⟩
    invFun := fun a ↦
      let u : (𝓞 K)ˣ := (fundamentalCone.exists_unit_smul_mem (hnorm_ne a)).choose
      let q : (𝓞 K)ˣ ⧸ torsion K := QuotientGroup.mk u⁻¹
      (q, ⟨q.out⁻¹ • mixedEmbedding K (algebraMap (𝓞 K) K (a.val : 𝓞 K)), by
        refine ⟨?_, ?_⟩
        · obtain ⟨ζ, hζ⟩ := QuotientGroup.mk_out_eq_mul (torsion K) u⁻¹
          have hq_inv : q.out⁻¹ = ((ζ⁻¹ : torsion K) : (𝓞 K)ˣ) * u := by
            have h1 : q.out = u⁻¹ * (ζ : (𝓞 K)ˣ) := hζ
            rw [h1, mul_inv_rev, inv_inv, Subgroup.coe_inv]
          rw [hq_inv, mul_smul]
          exact fundamentalCone.torsion_smul_mem_of_mem
            (fundamentalCone.exists_unit_smul_mem (hnorm_ne a)).choose_spec ζ⁻¹.property
        · rw [unit_smul_mixedEmbedding_ringOfIntegers]
          exact hmem_lat _ (Ideal.mul_mem_left _ _ a.val.property)⟩)
    left_inv := fun ⟨q, x⟩ ↦ by
      set a : {a : (J : Ideal (𝓞 K)) // (a : 𝓞 K) ≠ 0} :=
        ⟨⟨(q.out : 𝓞 K) * idealSetGen J x, Ideal.mul_mem_left _ _ (idealSetGen_mem J x)⟩,
          mul_ne_zero q.out.ne_zero (idealSetGen_ne_zero J x)⟩
      set u : (𝓞 K)ˣ := (fundamentalCone.exists_unit_smul_mem (hnorm_ne a)).choose
      have hu : (u * q.out) • (x : mixedSpace K) ∈ fundamentalCone K := by
        rw [mul_smul, ← mixedEmbedding_idealSetGen J x, unit_smul_mixedEmbedding_ringOfIntegers]
        exact (fundamentalCone.exists_unit_smul_mem (hnorm_ne a)).choose_spec
      have htors : u * q.out ∈ torsion K :=
        (fundamentalCone.unit_smul_mem_iff_mem_torsion x.property.1 (u * q.out)).mp hu
      have hq : (QuotientGroup.mk u⁻¹ : (𝓞 K)ˣ ⧸ torsion K) = q := by
        have hmk : QuotientGroup.mk q.out = q := QuotientGroup.out_eq' q
        rw [← hmk, QuotientGroup.eq]
        simpa using htors
      refine Prod.ext hq (Subtype.ext ?_)
      change (QuotientGroup.mk u⁻¹ : (𝓞 K)ˣ ⧸ torsion K).out⁻¹ •
        mixedEmbedding K (algebraMap (𝓞 K) K ((q.out : 𝓞 K) * idealSetGen J x)) =
        (x : mixedSpace K)
      rw [hq, ← unit_smul_mixedEmbedding_ringOfIntegers, inv_smul_smul,
        mixedEmbedding_idealSetGen]
    right_inv := fun a ↦ by
      set u : (𝓞 K)ˣ := (fundamentalCone.exists_unit_smul_mem (hnorm_ne a)).choose
      set q : (𝓞 K)ˣ ⧸ torsion K := QuotientGroup.mk u⁻¹
      set x : idealSet K J :=
        ⟨q.out⁻¹ • mixedEmbedding K (algebraMap (𝓞 K) K (a.val : 𝓞 K)), by
          refine ⟨?_, ?_⟩
          · obtain ⟨ζ, hζ⟩ := QuotientGroup.mk_out_eq_mul (torsion K) u⁻¹
            have hq_inv : q.out⁻¹ = ((ζ⁻¹ : torsion K) : (𝓞 K)ˣ) * u := by
              have h1 : q.out = u⁻¹ * (ζ : (𝓞 K)ˣ) := hζ
              rw [h1, mul_inv_rev, inv_inv, Subgroup.coe_inv]
            rw [hq_inv, mul_smul]
            exact fundamentalCone.torsion_smul_mem_of_mem
              (fundamentalCone.exists_unit_smul_mem (hnorm_ne a)).choose_spec ζ⁻¹.property
          · rw [unit_smul_mixedEmbedding_ringOfIntegers]
            exact hmem_lat _ (Ideal.mul_mem_left _ _ a.val.property)⟩
      apply Subtype.ext; apply Subtype.ext
      change (q.out : 𝓞 K) * idealSetGen J x = (a.val : 𝓞 K)
      apply IsFractionRing.injective (𝓞 K) K
      apply mixedEmbedding_injective K
      rw [← unit_smul_mixedEmbedding_ringOfIntegers, mixedEmbedding_idealSetGen]
      exact smul_inv_smul q.out _ }

private theorem norm_integral_archGaussianOdd_le
    (S : Finset {w : InfinitePlace K // w.IsReal}) {x : mixedSpace K}
    (hx : mixedEmbedding.norm x ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫ y, ‖(realParityWeight S y : ℂ) * archGaussianOdd S y x * (archNorm y : ℂ) ^ (s / 2)‖
        ∂archHaar K ≤
      ‖Gammaℝ (s.re : ℂ) ^ (nrRealPlaces K - S.card) *
        Gammaℝ ((s.re : ℂ) + 1) ^ S.card *
        Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K‖ *
        (mixedEmbedding.norm x) ^ (-s.re) := by
  let εx : ℂ := ∏ w ∈ S, (Real.sign (x.1 w) : ℂ)
  have hnorm_eq : ∀ᵐ y ∂archHaar K,
      ‖(realParityWeight S y : ℂ) * archGaussianOdd S y x * (archNorm y : ℂ) ^ (s / 2)‖ =
        (εx * ((realParityWeight S y : ℂ) * archGaussianOdd S y x *
          (archNorm y : ℂ) ^ ((s.re : ℂ) / 2))).re := by
    filter_upwards [ae_archHaar_pos] with y hy
    have hyn : 0 < archNorm y := archNorm_pos hy
    have hwt : 0 ≤ realParityWeight S y := realParityWeight_nonneg S y
    have hpoly : εx * realParityPoly S x = ((∏ w ∈ S, |x.1 w| : ℝ) : ℂ) := by
      rw [realParityPoly_def, ← Finset.prod_mul_distrib, Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [← Complex.ofReal_mul]
      congr 1
      rcases lt_trichotomy (x.1 w) 0 with hlt | heq | hgt
      · rw [Real.sign_of_neg hlt, abs_of_neg hlt]; ring
      · rw [heq, Real.sign_zero, abs_zero, zero_mul]
      · rw [Real.sign_of_pos hgt, abs_of_pos hgt, one_mul]
    have hgauss : archGaussian y x =
        (Real.exp (-Real.pi * ∑ w : InfinitePlace K, y w * normAtPlace w x ^ 2) : ℂ) := by
      rw [archGaussian_apply, Complex.ofReal_exp]
    have hcpow_re : (archNorm y : ℂ) ^ ((s.re : ℂ) / 2) =
        ((archNorm y ^ (s.re / 2) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cpow hyn.le, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hcpow_norm : ‖(archNorm y : ℂ) ^ (s / 2)‖ = archNorm y ^ (s.re / 2) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hyn]; simp
    have hprod_real : εx * ((realParityWeight S y : ℂ) * archGaussianOdd S y x *
          (archNorm y : ℂ) ^ ((s.re : ℂ) / 2)) =
        ((realParityWeight S y * (∏ w ∈ S, |x.1 w|) *
          Real.exp (-Real.pi * ∑ w : InfinitePlace K, y w * normAtPlace w x ^ 2) *
          archNorm y ^ (s.re / 2) : ℝ) : ℂ) := by
      rw [archGaussianOdd_apply, hgauss, hcpow_re, Complex.ofReal_mul, Complex.ofReal_mul,
        Complex.ofReal_mul, ← hpoly]
      ring
    rw [hprod_real, Complex.ofReal_re, archGaussianOdd_apply, norm_mul, norm_mul, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hwt, realParityPoly_def, norm_prod, hgauss,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hcpow_norm]
    have hpoly_norm : (∏ w ∈ S, ‖(x.1 w : ℂ)‖) = ∏ w ∈ S, |x.1 w| :=
      Finset.prod_congr rfl fun w _ ↦ by simp
    rw [hpoly_norm]; ring
  have hint_sre : Integrable (fun y ↦
      εx * ((realParityWeight S y : ℂ) * archGaussianOdd S y x *
        (archNorm y : ℂ) ^ ((s.re : ℂ) / 2))) (archHaar K) :=
    (integrable_archGaussianOdd_mul_archNorm_cpow S hx (by simpa using hs)).const_mul εx
  have hcomp_re :
      ∫ y, (εx * ((realParityWeight S y : ℂ) * archGaussianOdd S y x *
        (archNorm y : ℂ) ^ ((s.re : ℂ) / 2))).re ∂archHaar K =
      Complex.reCLM (∫ y, εx * ((realParityWeight S y : ℂ) * archGaussianOdd S y x *
        (archNorm y : ℂ) ^ ((s.re : ℂ) / 2)) ∂archHaar K) :=
    ContinuousLinearMap.integral_comp_comm Complex.reCLM hint_sre
  rw [integral_congr_ae hnorm_eq, hcomp_re, integral_const_mul,
    integral_archGaussianOdd_mul_archNorm_cpow S hx (by simpa using hs)]
  have hε_norm : ‖εx‖ ≤ 1 := by
    rw [norm_prod]
    refine Finset.induction_on S (by simp) fun w t hw ih ↦ ?_
    rw [Finset.prod_insert hw]
    have hw1 : ‖(Real.sign (x.1 w) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      rcases lt_trichotomy (x.1 w) 0 with hlt | heq | hgt
      · rw [Real.sign_of_neg hlt]; norm_num
      · rw [heq, Real.sign_zero]; norm_num
      · rw [Real.sign_of_pos hgt]; norm_num
    exact (mul_le_mul hw1 ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) zero_le_one).trans
      (by norm_num)
  have hx_pos : 0 < mixedEmbedding.norm x :=
    (mixedEmbedding.norm_nonneg x).lt_of_ne' hx
  calc (Complex.reCLM _) ≤ ‖εx * (εx *
          Gammaℝ (s.re : ℂ) ^ (nrRealPlaces K - S.card) *
          Gammaℝ ((s.re : ℂ) + 1) ^ S.card *
          Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K *
          (mixedEmbedding.norm x : ℂ) ^ (-(s.re : ℂ)))‖ := Complex.re_le_norm _
    _ = ‖εx‖ * ‖εx‖ *
          ‖Gammaℝ (s.re : ℂ) ^ (nrRealPlaces K - S.card) *
            Gammaℝ ((s.re : ℂ) + 1) ^ S.card *
            Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K‖ *
          ‖(mixedEmbedding.norm x : ℂ) ^ (-(s.re : ℂ))‖ := by
        simp only [norm_mul]; ring
    _ ≤ 1 * 1 *
          ‖Gammaℝ (s.re : ℂ) ^ (nrRealPlaces K - S.card) *
            Gammaℝ ((s.re : ℂ) + 1) ^ S.card *
            Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K‖ *
          (mixedEmbedding.norm x) ^ (-s.re) := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.neg_re, Complex.ofReal_re]
        have h1 : ‖εx‖ * ‖εx‖ ≤ 1 * 1 := mul_le_mul hε_norm hε_norm (norm_nonneg _) zero_le_one
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (Real.rpow_nonneg hx_pos.le _)
    _ = _ := by ring

private theorem archHaar_eq_map_scaled {c : ℝ} (hc : 0 < c) :
    archHaar K = ((surfaceHaar K).prod multHaar).map
      fun p : normOneSurface K × ℝ ↦ surfaceScale (p.1 : realSpace K) (c * p.2) := by
  have hm : Measurable (fun u : ℝ ↦ c * u) := measurable_const.mul measurable_id
  have h1 : (surfaceHaar K).prod multHaar =
      ((surfaceHaar K).prod multHaar).map (Prod.map id (fun u : ℝ ↦ c * u)) := by
    rw [← Measure.map_prod_map (surfaceHaar K) multHaar measurable_id hm,
      Measure.map_id, map_multHaar_mul_left hc]
  have hΦ : Measurable fun p : normOneSurface K × ℝ ↦ surfaceScale (p.1 : realSpace K) p.2 :=
    continuous_surfaceScale.measurable.comp (measurable_subtypeVal.prodMap measurable_id)
  calc archHaar K
      = ((surfaceHaar K).prod multHaar).map
          (fun p : normOneSurface K × ℝ ↦ surfaceScale (p.1 : realSpace K) p.2) := archHaar_eq_map
    _ = (((surfaceHaar K).prod multHaar).map (Prod.map id (fun u : ℝ ↦ c * u))).map
          (fun p : normOneSurface K × ℝ ↦ surfaceScale (p.1 : realSpace K) p.2) := by rw [← h1]
    _ = ((surfaceHaar K).prod multHaar).map
          (fun p : normOneSurface K × ℝ ↦ surfaceScale (p.1 : realSpace K) (c * p.2)) := by
        rw [Measure.map_map hΦ (measurable_id.prodMap hm)]; rfl

private theorem character_ideal_factor (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) (𝔟 : (Ideal (𝓞 K))⁰)
    {a : 𝓞 K} (ha : a ≠ 0) (hspan : Ideal.span {a} = (𝔞 : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K))) :
    ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
      (finiteMulChar χ.character (Ideal.Quotient.mk χ.conductor.finitePart a) *
        realSignProd χ.conductor.infinitePart (algebraMap (𝓞 K) K a)) =
      χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction 𝔟 := by
  let 𝔪 := χ.conductor
  rw [TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_apply,
    RayClassCharacter.val_toUnitaryIdealWeight]
  by_cases h𝔟_pr : Ideal.IsPrimeTo (𝔟 : Ideal (𝓞 K)) 𝔪.support
  · have h𝔟_mem : (𝔟 : Ideal (𝓞 K)) ∈ integralIdealsPrimeTo 𝔪 :=
      NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr (Ideal.isPrimeTo_iff.mp h𝔟_pr)
    let 𝔟' : integralIdealsPrimeTo 𝔪 := ⟨(𝔟 : Ideal (𝓞 K)), h𝔟_mem⟩
    have haK : algebraMap (𝓞 K) K a ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr ha
    let x : Kˣ := Units.mk0 (algebraMap (𝓞 K) K a) haK
    have hspan_f : FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K) =
        (((𝔞 * 𝔟' : integralIdealsPrimeTo 𝔪) : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      rw [show (x : K) = algebraMap (𝓞 K) K a from rfl, ← FractionalIdeal.coeIdeal_span_singleton,
        hspan, Submonoid.coe_mul]
    have hx_mem : x ∈ primeToSubgroup 𝔪 := by
      rw [← NumberFieldArithmetic.toPrincipalIdeal_mem_idealsAway_iff]
      have heq_u : toPrincipalIdeal (R := 𝓞 K) (K := K) x =
          (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support (𝔞 * 𝔟') :
            (FractionalIdeal (𝓞 K)⁰ K)ˣ) := Units.ext <| by
        simpa [coe_toPrincipalIdeal, NumberFieldArithmetic.coe_integralIdealsAwayHom] using hspan_f
      rw [heq_u]
      exact (NumberFieldArithmetic.integralIdealsAwayHom K 𝔪.support (𝔞 * 𝔟')).property
    let xp : primeToSubgroup 𝔪 := ⟨x, hx_mem⟩
    have hres : (residueHom 𝔪 xp : 𝓞 K ⧸ 𝔪.finitePart) = Ideal.Quotient.mk 𝔪.finitePart a := by
      rw [coe_residueHom]
      exact residue_eq xp (a := a) (b := 1) (by simp) (by simp [xp, x])
    have hfin : finiteMulChar χ.character (Ideal.Quotient.mk 𝔪.finitePart a) =
        (finiteUnitChar χ.character (residueHom 𝔪 xp) : ℂ) := by
      rw [← hres, finiteMulChar_coe_unit]
    have hinf : realSignProd 𝔪.infinitePart (algebraMap (𝓞 K) K a) =
        (infiniteSignChar χ.character (modulusSignHom 𝔪 (xp : Kˣ)) : ℂ) :=
      (infiniteSignChar_modulusSignHom_eq_realSignProd χ x).symm
    have hcl : principalRayClass 𝔪 xp = idealClass 𝔪 (𝔞 * 𝔟') := by
      rw [principalRayClass_apply, idealClass_apply]
      congr 1; apply Subtype.ext; apply Units.ext
      simpa [NumberFieldArithmetic.coe_principalIdealAway,
        NumberFieldArithmetic.coe_integralIdealsAwayHom] using hspan_f
    have hval : finiteMulChar χ.character (Ideal.Quotient.mk 𝔪.finitePart a) *
          realSignProd 𝔪.infinitePart (algebraMap (𝓞 K) K a) =
        ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ) * ((χ.character.onIdeals 𝔟' : ℂˣ) : ℂ) := by
      rw [hfin, hinf, ← Units.val_mul, ← apply_principalRayClass, hcl, map_mul, map_mul,
        Units.val_mul, RayClassCharacter.onIdeals_apply, RayClassCharacter.onIdeals_apply]
    rw [hval, ← mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), one_mul,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo χ.character h𝔟_pr]
  · have ha_not : ¬ 𝔪.IsCoprimeTo (Ideal.span {a}) := by
      intro hcop
      apply h𝔟_pr
      have hp : Ideal.IsPrimeTo ((𝔞 : Ideal (𝓞 K)) * (𝔟 : Ideal (𝓞 K))) 𝔪.support :=
        Ideal.isPrimeTo_iff.mpr (Modulus.isCoprimeTo_iff.mp (hspan ▸ hcop))
      exact (Ideal.isPrimeTo_mul_iff.mp hp).2
    have hnu : ¬ IsUnit (Ideal.Quotient.mk 𝔪.finitePart a) :=
      (isUnit_mk_iff_isCoprimeTo 𝔪 ha).not.mpr ha_not
    rw [MulChar.map_nonunit _ hnu, zero_mul, mul_zero,
      RayClassCharacter.toMultiplicativeIdealWeight_apply_of_not_isPrimeTo χ.character h𝔟_pr]

private theorem ofReal_pow_cpow {r : ℝ} (hr : 0 < r) (n : ℕ) (z : ℂ) :
    ((r : ℂ) ^ n) ^ z = (r : ℂ) ^ ((n : ℂ) * z) := by
  rw [← Complex.ofReal_pow,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr (pow_pos hr n).ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    ← Complex.ofReal_log (pow_pos hr n).le, Real.log_pow,
    Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_log hr.le]
  congr 1; ring

private theorem summable_of_tsum_ofReal_ne_top {ι : Type*} {f : ι → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hne : ∑' i, ENNReal.ofReal (f i) ≠ ⊤) : Summable f := by
  have hcoe : ∑' i, ((f i).toNNReal : ENNReal) ≠ ⊤ := by
    simpa only [ENNReal.ofReal] using hne
  have hnn : Summable fun i ↦ (f i).toNNReal := ENNReal.tsum_coe_ne_top_iff_summable.mp hcoe
  exact (NNReal.summable_coe.mpr hnn).congr fun i ↦ Real.coe_toNNReal (f i) (hf i)

private theorem partialKernel_hasMellin (χ : PrimitiveRayClassCharacter K)
    (𝔞 : integralIdealsPrimeTo χ.conductor) {s : ℂ} (hs : 1 < s.re) :
    let D := unitFundamentalDomain K
    let J : (Ideal (𝓞 K))⁰ := ⟨(𝔞 : Ideal (𝓞 K)),
      mem_nonZeroDivisors_of_ne_zero
        (Modulus.isCoprimeTo_iff_sup_eq_top.mp (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)).1⟩
    HasMellin (fun u ↦ rayClassPartialKernel χ D 𝔞 u - rayClassPartialKernelConst χ D 𝔞) (s / 2)
      ((((NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart : ℕ) : ℂ) ^ (s / 2) *
        (Gammaℝ s ^ (nrRealPlaces K - χ.conductor.infinitePart.card) *
          Gammaℝ (s + 1) ^ χ.conductor.infinitePart.card *
          Gammaℂ s ^ nrComplexPlaces K) *
        ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ //
            Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)))},
          TauCeti.idealTerm K
            χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s 𝔟.val) := by
  intro D J
  let S := χ.conductor.infinitePart
  let 𝔣 := χ.conductor.finitePart
  let c : ℝ := rayClassScaleConst χ 𝔞
  have hc : 0 < c := rayClassScaleConst_pos χ 𝔞
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain
  have hD_meas : MeasurableSet (Subtype.val ⁻¹' D : Set (normOneSurface K)) :=
    measurable_subtypeVal hD.measurableSet
  have hfin_D : IsFiniteMeasure ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) :=
    isFiniteMeasure_restrict.mpr (surfaceHaar_preimage_lt_top hD.isBounded).ne
  let μ_D : Measure (normOneSurface K × ℝ) :=
    ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)).prod multHaar
  have hcount_Q : Countable ((𝓞 K)ˣ ⧸ torsion K) := countable_unitQuot_unfold
  have hcount_X : Countable (idealSet K J) := countable_idealSet_unfold J
  have hpos_m : ∀ᵐ u : ℝ ∂multHaar, 0 < u := by
    rw [ae_iff]; simp only [not_lt]; exact multHaar_Iic_zero
  have hae_snd : ∀ᵐ p : normOneSurface K × ℝ ∂((surfaceHaar K).prod multHaar), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae hpos_m
  have hΦc_meas : Measurable (fun p : normOneSurface K × ℝ ↦
      surfaceScale (p.1 : realSpace K) (c * p.2)) :=
    continuous_surfaceScale.measurable.comp
      (measurable_subtypeVal.prodMap (measurable_const.mul measurable_id))
  let F : idealSet K J → normOneSurface K × ℝ → ℂ := fun x p ↦
    if 0 < p.2 then
      (realParityWeight S (surfaceScale (p.1 : realSpace K) (c * p.2)) : ℂ) *
        (finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
          archGaussianOdd S (surfaceScale (p.1 : realSpace K) (c * p.2)) (x : mixedSpace K)) *
        (p.2 : ℂ) ^ (s / 2)
    else 0
  let H : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J → normOneSurface K × ℝ → ℂ := fun i p ↦
    F i.2 (⟨unitScale i.1.out p.1.val,
        (unitScale_mem_normOneSurface i.1.out).mpr p.1.property⟩, p.2)
  have hFx_int (x : idealSet K J) : Integrable (F x) ((surfaceHaar K).prod multHaar) := by
    have hx_ne : mixedEmbedding.norm (x : mixedSpace K) ≠ 0 :=
      (fundamentalCone.norm_pos_of_mem x.property.1).ne'
    have hg_int : Integrable (fun y : realSpace K ↦
        (c : ℂ) ^ (-s / 2) * finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
          ((realParityWeight S y : ℂ) * archGaussianOdd S y (x : mixedSpace K) *
            (archNorm y : ℂ) ^ (s / 2))) (archHaar K) :=
      (integrable_archGaussianOdd_mul_archNorm_cpow S hx_ne (zero_lt_one.trans hs)).const_mul _
    rw [archHaar_eq_map_scaled hc] at hg_int
    have hcomp :=
      (integrable_map_measure hg_int.aestronglyMeasurable hΦc_meas.aemeasurable).mp hg_int
    refine hcomp.congr ?_
    filter_upwards [hae_snd] with p hp
    have hcp : 0 < c * p.2 := mul_pos hc hp
    have harch : archNorm (surfaceScale (p.1 : realSpace K) (c * p.2)) = c * p.2 :=
      archNorm_surfaceScale_of_mem_normOneSurface p.1.property hcp.le
    have hcpow : (c : ℂ) ^ (-s / 2) * ((c * p.2 : ℝ) : ℂ) ^ (s / 2) = (p.2 : ℂ) ^ (s / 2) := by
      rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hc.le, ← mul_assoc,
        ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hc.ne')]
      have h0 : -s / 2 + s / 2 = 0 := by ring
      rw [h0, Complex.cpow_zero, one_mul]
    simp only [Function.comp_apply, F, hp, ↓reduceIte, harch]
    linear_combination
      finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
        ((realParityWeight S (surfaceScale (p.1 : realSpace K) (c * p.2)) : ℂ) *
          archGaussianOdd S (surfaceScale (p.1 : realSpace K) (c * p.2)) (x : mixedSpace K)) *
        hcpow
  have hFx_val (x : idealSet K J) :
      ∫ p, F x p ∂((surfaceHaar K).prod multHaar) =
        (c : ℂ) ^ (-s / 2) *
          finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
          realSignProd S (algebraMap (𝓞 K) K (idealSetGen J x)) *
          (2 : ℂ) ^ ((nrComplexPlaces K : ℂ) * (s - 1)) *
          (Gammaℝ s ^ (nrRealPlaces K - S.card) *
            Gammaℝ (s + 1) ^ S.card *
            Gammaℂ s ^ nrComplexPlaces K) *
          (mixedEmbedding.norm (x : mixedSpace K) : ℂ) ^ (-s) := by
    have hx_ne : mixedEmbedding.norm (x : mixedSpace K) ≠ 0 :=
      (fundamentalCone.norm_pos_of_mem x.property.1).ne'
    have hg_int : Integrable (fun y : realSpace K ↦
        (c : ℂ) ^ (-s / 2) * finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
          ((realParityWeight S y : ℂ) * archGaussianOdd S y (x : mixedSpace K) *
            (archNorm y : ℂ) ^ (s / 2))) (archHaar K) :=
      (integrable_archGaussianOdd_mul_archNorm_cpow S hx_ne (zero_lt_one.trans hs)).const_mul _
    have hmap : ∫ p, F x p ∂((surfaceHaar K).prod multHaar) =
        ∫ y, (c : ℂ) ^ (-s / 2) *
          finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
          ((realParityWeight S y : ℂ) * archGaussianOdd S y (x : mixedSpace K) *
            (archNorm y : ℂ) ^ (s / 2)) ∂archHaar K := by
      rw [archHaar_eq_map_scaled hc,
        integral_map hΦc_meas.aemeasurable
          (by rw [← archHaar_eq_map_scaled hc]; exact hg_int.aestronglyMeasurable)]
      refine integral_congr_ae ?_
      filter_upwards [hae_snd] with p hp
      have hcp : 0 < c * p.2 := mul_pos hc hp
      have harch : archNorm (surfaceScale (p.1 : realSpace K) (c * p.2)) = c * p.2 :=
        archNorm_surfaceScale_of_mem_normOneSurface p.1.property hcp.le
      have hcpow : (c : ℂ) ^ (-s / 2) * ((c * p.2 : ℝ) : ℂ) ^ (s / 2) = (p.2 : ℂ) ^ (s / 2) := by
        rw [Complex.ofReal_mul, Complex.ofReal_mul_cpow hc.le, ← mul_assoc,
          ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hc.ne')]
        have h0 : -s / 2 + s / 2 = 0 := by ring
        rw [h0, Complex.cpow_zero, one_mul]
      simp only [F, hp, ↓reduceIte, harch]
      linear_combination
        -(finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
          ((realParityWeight S (surfaceScale (p.1 : realSpace K) (c * p.2)) : ℂ) *
            archGaussianOdd S (surfaceScale (p.1 : realSpace K) (c * p.2)) (x : mixedSpace K)) *
          hcpow)
    rw [hmap, integral_const_mul,
      integral_archGaussianOdd_mul_archNorm_cpow_eq_Gammaℂ S hx_ne (zero_lt_one.trans hs)]
    have hsign_eq : (∏ w ∈ S, (Real.sign ((x : mixedSpace K).1 w) : ℂ)) =
        realSignProd S (algebraMap (𝓞 K) K (idealSetGen J x)) := by
      rw [realSignProd_def]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [← mixedEmbedding_idealSetGen J x]; rfl
    rw [hsign_eq]; ring
  have hFx_norm_le (x : idealSet K J) :
      ∫ p, ‖F x p‖ ∂((surfaceHaar K).prod multHaar) ≤
        c ^ (-s.re / 2) *
          ‖Gammaℝ (s.re : ℂ) ^ (nrRealPlaces K - S.card) *
            Gammaℝ ((s.re : ℂ) + 1) ^ S.card *
            Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K‖ *
          (mixedEmbedding.norm (x : mixedSpace K)) ^ (-s.re) := by
    have hx_ne : mixedEmbedding.norm (x : mixedSpace K) ≠ 0 :=
      (fundamentalCone.norm_pos_of_mem x.property.1).ne'
    have hgm_int : Integrable (fun y : realSpace K ↦
        c ^ (-s.re / 2) * ‖(realParityWeight S y : ℂ) * archGaussianOdd S y (x : mixedSpace K) *
          (archNorm y : ℂ) ^ (s / 2)‖) (archHaar K) :=
      (integrable_archGaussianOdd_mul_archNorm_cpow S hx_ne (zero_lt_one.trans hs)).norm.const_mul _
    have hmap_norm : ∫ p, ‖F x p‖ ∂((surfaceHaar K).prod multHaar) ≤
        ∫ y, c ^ (-s.re / 2) *
          ‖(realParityWeight S y : ℂ) * archGaussianOdd S y (x : mixedSpace K) *
            (archNorm y : ℂ) ^ (s / 2)‖ ∂archHaar K := by
      rw [archHaar_eq_map_scaled hc,
        integral_map hΦc_meas.aemeasurable
          (by rw [← archHaar_eq_map_scaled hc]; exact hgm_int.aestronglyMeasurable)]
      have hgm_comp : Integrable (fun p : normOneSurface K × ℝ ↦
          c ^ (-s.re / 2) * ‖(realParityWeight S (surfaceScale (p.1 : realSpace K) (c * p.2)) : ℂ) *
            archGaussianOdd S (surfaceScale (p.1 : realSpace K) (c * p.2)) (x : mixedSpace K) *
            (archNorm (surfaceScale (p.1 : realSpace K) (c * p.2)) : ℂ) ^ (s / 2)‖)
          ((surfaceHaar K).prod multHaar) :=
        (integrable_map_measure
          (g := fun y : realSpace K ↦ c ^ (-s.re / 2) *
            ‖(realParityWeight S y : ℂ) * archGaussianOdd S y (x : mixedSpace K) *
              (archNorm y : ℂ) ^ (s / 2)‖)
          (by rw [← archHaar_eq_map_scaled hc]; exact hgm_int.aestronglyMeasurable)
          hΦc_meas.aemeasurable).mp (by rw [← archHaar_eq_map_scaled hc]; exact hgm_int)
      refine integral_mono_ae (hFx_int x).norm hgm_comp ?_
      filter_upwards [hae_snd] with p hp
      have hcp : 0 < c * p.2 := mul_pos hc hp
      have harch : archNorm (surfaceScale (p.1 : realSpace K) (c * p.2)) = c * p.2 :=
        archNorm_surfaceScale_of_mem_normOneSurface p.1.property hcp.le
      have hch_le : ‖finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x))‖ ≤ 1 := by
        by_cases hu : IsUnit (Ideal.Quotient.mk 𝔣 (idealSetGen J x))
        · rw [← hu.unit_spec, finiteMulChar_coe_unit, finiteUnitChar_apply, norm_rayClassChar_val]
        · rw [MulChar.map_nonunit _ hu, norm_zero]; exact zero_le_one
      have hcpow_eq :
          c ^ (-s.re / 2) * ‖((c * p.2 : ℝ) : ℂ) ^ (s / 2)‖ = ‖(p.2 : ℂ) ^ (s / 2)‖ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hcp, Complex.norm_cpow_eq_rpow_re_of_pos hp,
          Complex.div_ofNat_re, Real.mul_rpow hc.le hp.le, ← mul_assoc, ← Real.rpow_add hc]
        have h0 : -s.re / 2 + s.re / 2 = 0 := by ring
        rw [h0, Real.rpow_zero, one_mul]
      simp only [F, hp, ↓reduceIte, harch, norm_mul]
      let y0 := surfaceScale (p.1 : realSpace K) (c * p.2)
      calc ‖(realParityWeight S y0 : ℂ)‖ *
              (‖finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x))‖ *
                ‖archGaussianOdd S y0 (x : mixedSpace K)‖) *
              ‖(p.2 : ℂ) ^ (s / 2)‖
          ≤ ‖(realParityWeight S y0 : ℂ)‖ *
              (1 * ‖archGaussianOdd S y0 (x : mixedSpace K)‖) *
              ‖(p.2 : ℂ) ^ (s / 2)‖ := by gcongr
        _ = c ^ (-s.re / 2) *
              (‖(realParityWeight S y0 : ℂ)‖ *
                ‖archGaussianOdd S y0 (x : mixedSpace K)‖ *
                ‖((c * p.2 : ℝ) : ℂ) ^ (s / 2)‖) := by
              rw [one_mul, ← hcpow_eq]; ring
    rw [integral_const_mul] at hmap_norm
    refine hmap_norm.trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (norm_integral_archGaussianOdd_le S hx_ne (zero_lt_one.trans hs))
      (Real.rpow_nonneg hc.le _)
  have hH_meas (i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J) : AEStronglyMeasurable (H i) μ_D := by
    let sm : normOneSurface K × ℝ → normOneSurface K × ℝ := fun p ↦
      (⟨unitScale i.1.out p.1.val, (unitScale_mem_normOneSurface i.1.out).mpr p.1.property⟩, p.2)
    have hmp_s : MeasurePreserving
        (fun x : normOneSurface K ↦
          (⟨unitScale i.1.out x.val, (unitScale_mem_normOneSurface i.1.out).mpr x.property⟩ :
            normOneSurface K)) (surfaceHaar K) (surfaceHaar K) := by
      have heq : (fun x : normOneSurface K ↦
          (⟨unitScale i.1.out x.val, (unitScale_mem_normOneSurface i.1.out).mpr x.property⟩ :
            normOneSurface K)) =
          surfaceMul ⟨unitScale i.1.out 1,
            (unitScale_mem_normOneSurface i.1.out).mpr
              (mem_normOneSurface.mpr ⟨fun _ ↦ one_pos, map_one _⟩)⟩ := by
        funext x; apply Subtype.ext; ext w; simp [surfaceMul_apply, unitScale_apply]
      rw [heq]; exact measurePreserving_surfaceMul _
    have hmp_prod : MeasurePreserving sm ((surfaceHaar K).prod multHaar)
        ((surfaceHaar K).prod multHaar) :=
      hmp_s.prod (MeasurePreserving.id multHaar)
    have hcomp : AEStronglyMeasurable (H i) ((surfaceHaar K).prod multHaar) :=
      (hFx_int i.2).aestronglyMeasurable.comp_measurePreserving hmp_prod
    exact hcomp.mono_measure (Measure.prod_mono Measure.restrict_le_self le_rfl)
  have hH_lintegral_q (x : idealSet K J) :
      ∑' q : (𝓞 K)ˣ ⧸ torsion K, ∫⁻ p, ‖H (q, x) p‖ₑ ∂μ_D =
        ENNReal.ofReal (∫ p, ‖F x p‖ ∂((surfaceHaar K).prod multHaar)) := by
    have hswap (q : (𝓞 K)ˣ ⧸ torsion K) :
        ∫⁻ p, ‖H (q, x) p‖ₑ ∂μ_D =
          ∫⁻ u : ℝ, ∫⁻ z in Subtype.val ⁻¹' D,
            ‖F x (⟨unitScale q.out z.val, (unitScale_mem_normOneSurface q.out).mpr z.property⟩, u)‖ₑ
            ∂surfaceHaar K ∂multHaar := by
      rw [lintegral_prod_symm _ (hH_meas (q, x)).eNorm]
    simp_rw [hswap]
    rw [← lintegral_tsum fun q ↦ (hH_meas (q, x)).eNorm.lintegral_prod_left']
    have hinner (u : ℝ) :
        ∑' q : (𝓞 K)ˣ ⧸ torsion K,
          ∫⁻ z in Subtype.val ⁻¹' D,
            ‖F x (⟨unitScale q.out z.val, (unitScale_mem_normOneSurface q.out).mpr z.property⟩, u)‖ₑ
            ∂surfaceHaar K =
          ∫⁻ z : normOneSurface K, ‖F x (z, u)‖ₑ ∂surfaceHaar K :=
      (lintegral_surfaceHaar_eq_tsum_unitQuot hD (fun z ↦ ‖F x (z, u)‖ₑ)).symm
    rw [lintegral_congr hinner]
    rw [← lintegral_prod_symm _ (hFx_int x).aestronglyMeasurable.eNorm]
    exact (ofReal_integral_norm_eq_lintegral_eNorm (hFx_int x)).symm
  have hH_ne_top : ∑' i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J, ∫⁻ p, ‖H i p‖ₑ ∂μ_D ≠ ⊤ := by
    rw [tsum_prod', tsum_comm, tsum_congr hH_lintegral_q]
    have hsum_norm : Summable fun x : idealSet K J ↦
        ∫ p, ‖F x p‖ ∂((surfaceHaar K).prod multHaar) := by
      have hdom : Summable fun x : idealSet K J ↦
          (c ^ (-s.re / 2) *
            ‖Gammaℝ (s.re : ℂ) ^ (nrRealPlaces K - S.card) *
              Gammaℝ ((s.re : ℂ) + 1) ^ S.card *
              Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K‖) *
            (mixedEmbedding.norm (x : mixedSpace K)) ^ (-s.re) := by
        refine ((hasSum_norm_cpow_idealSet J hs).summable.norm.congr fun x ↦ ?_).mul_left _
        have hx_pos := fundamentalCone.norm_pos_of_mem x.property.1
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hx_pos, Complex.neg_re]
      exact Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        hFx_norm_le hdom
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum_norm]
    exact ENNReal.ofReal_ne_top
  have htsum_eq : ∫ p, (∑' i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J, H i p) ∂μ_D =
      ∑' i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J, ∫ p, H i p ∂μ_D :=
    integral_tsum hH_meas hH_ne_top
  have hsum_int : Integrable (fun p ↦ ∑' i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J, H i p) μ_D := by
    refine ⟨AEStronglyMeasurable.tsum hH_meas, ?_⟩
    refine lt_of_le_of_lt ?_ (lt_top_iff_ne_top.mpr hH_ne_top)
    calc ∫⁻ p, ‖∑' i, H i p‖ₑ ∂μ_D
        ≤ ∫⁻ p, ∑' i, ‖H i p‖ₑ ∂μ_D :=
          lintegral_mono fun p ↦ eNorm_tsum_le_tsum_eNorm
      _ = ∑' i, ∫⁻ p, ‖H i p‖ₑ ∂μ_D := lintegral_tsum fun i ↦ (hH_meas i).eNorm
  have hsum_pt (p : normOneSurface K × ℝ) (hp : 0 < p.2) :
      (∑' i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J, H i p) =
        (rayClassIdealTheta χ 𝔞 (surfaceScale (p.1 : realSpace K) (c * p.2)) -
          rayClassIdealThetaConst χ) * (p.2 : ℂ) ^ (s / 2) := by
    have hcp : 0 < c * p.2 := mul_pos hc hp
    have hy_pos : ∀ w, 0 < surfaceScale (p.1 : realSpace K) (c * p.2) w :=
      surfaceScale_pos (mem_normOneSurface.mp p.1.property).1 hcp
    rw [rayClassIdealTheta_sub_const_eq_tsum_ne_zero χ 𝔞 hy_pos, ← tsum_mul_left, ← tsum_mul_right]
    rw [← (idealSetUnitEquiv J).tsum_eq]
    refine tsum_congr fun ⟨q, x⟩ ↦ ?_
    have hsc : surfaceScale (unitScale q.out (p.1 : realSpace K)) (c * p.2) =
        unitScale q.out (surfaceScale (p.1 : realSpace K) (c * p.2)) := by
      ext w; simp [surfaceScale_apply, unitScale_apply]; ring
    simp only [H, F, hp, ↓reduceIte, hsc, ← mixedEmbedding_idealSetGen J x]
    rw [rayClassIdealTheta_term_unitScale χ q.out (idealSetGen J x)
      (surfaceScale (p.1 : realSpace K) (c * p.2))]
    rfl
  have hinner_eq : ∀ᵐ u : ℝ ∂multHaar,
      ((2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ)) *
        ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
        ∫ z in Subtype.val ⁻¹' D,
          (∑' i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J, H i (z, u)) ∂surfaceHaar K =
        (u : ℂ) ^ (s / 2) • (rayClassPartialKernel χ D 𝔞 u - rayClassPartialKernelConst χ D 𝔞) := by
    filter_upwards [hpos_m] with u hu
    have hcu : 0 < c * u := mul_pos hc hu
    have hcongr_z : ∫ z in Subtype.val ⁻¹' D,
          (∑' i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J, H i (z, u)) ∂surfaceHaar K =
        (u : ℂ) ^ (s / 2) * ∫ z in Subtype.val ⁻¹' D,
          (rayClassIdealTheta χ 𝔞 (surfaceScale (z : realSpace K) (c * u)) -
            rayClassIdealThetaConst χ) ∂surfaceHaar K := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hD_meas fun z _ ↦ ?_
      rw [hsum_pt (z, u) hu]; ring
    have hcont_z : Continuous fun z : normOneSurface K ↦
        rayClassIdealTheta χ 𝔞 (surfaceScale (z : realSpace K) (c * u)) :=
      continuous_iff_continuousAt.mpr fun z ↦
        ContinuousAt.comp (g := rayClassIdealTheta χ 𝔞)
          (continuousAt_rayClassIdealTheta χ 𝔞
            (surfaceScale_pos (mem_normOneSurface.mp z.property).1 hcu))
          ((continuous_surfaceScale.comp
            (continuous_subtypeVal.prodMk continuous_const)).continuousAt)
    obtain ⟨c₁, hc₁, C₁, hC₁, hbd₁⟩ := exists_norm_rayClassIdealTheta_surfaceScale_sub_le χ 𝔞
      hD.isBounded hD.subset hcu
    have hint_z : IntegrableOn (fun z : normOneSurface K ↦
        rayClassIdealTheta χ 𝔞 (surfaceScale (z : realSpace K) (c * u)))
        (Subtype.val ⁻¹' D) (surfaceHaar K) := by
      refine Integrable.of_bound hcont_z.aestronglyMeasurable (‖rayClassIdealThetaConst χ‖ + C₁) ?_
      refine (ae_restrict_iff' hD_meas).mpr (Eventually.of_forall fun z hz ↦ ?_)
      have hexp : Real.exp (-c₁ * (c * u) ^ (Module.finrank ℚ K : ℝ)⁻¹) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₁.le)
          (Real.rpow_nonneg hcu.le _))
      have h1 : ‖rayClassIdealTheta χ 𝔞 (surfaceScale (z : realSpace K) (c * u)) -
          rayClassIdealThetaConst χ‖ ≤ C₁ :=
        (hbd₁ z.val hz (c * u) le_rfl).trans (by simpa using mul_le_mul_of_nonneg_left hexp hC₁)
      calc ‖rayClassIdealTheta χ 𝔞 (surfaceScale (z : realSpace K) (c * u))‖
          = ‖rayClassIdealThetaConst χ +
              (rayClassIdealTheta χ 𝔞 (surfaceScale (z : realSpace K) (c * u)) -
                rayClassIdealThetaConst χ)‖ := by ring_nf
        _ ≤ ‖rayClassIdealThetaConst χ‖ + C₁ := (norm_add_le _ _).trans (add_le_add_right h1 _)
    rw [hcongr_z, integral_sub hint_z (integrable_const _), setIntegral_const, Measure.real,
      Complex.real_smul, rayClassPartialKernel_def, rayClassPartialKernelConst_def, smul_eq_mul]
    ring
  have hconv : MellinConvergent
      (fun u ↦ rayClassPartialKernel χ D 𝔞 u - rayClassPartialKernelConst χ D 𝔞) (s / 2) := by
    have hint_m : Integrable (fun u : ℝ ↦
        (u : ℂ) ^ (s / 2) •
          (rayClassPartialKernel χ D 𝔞 u - rayClassPartialKernelConst χ D 𝔞)) multHaar :=
      (hsum_int.integral_prod_right.const_mul _).congr hinner_eq
    exact integrable_multHaar_cpow_smul_iff.mp hint_m
  refine ⟨hconv, ?_⟩
  have hLHS :
      ((2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ)) *
        ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
        ∫ p, (∑' i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J, H i p) ∂μ_D =
      mellin (fun u ↦ rayClassPartialKernel χ D 𝔞 u - rayClassPartialKernelConst χ D 𝔞)
        (s / 2) := by
    rw [integral_prod_symm _ hsum_int, ← integral_const_mul, integral_congr_ae hinner_eq,
      integral_multHaar_cpow_smul]
  have hRHS_q (x : idealSet K J) :
      ∑' q : (𝓞 K)ˣ ⧸ torsion K, ∫ p, H (q, x) p ∂μ_D =
        ∫ p, F x p ∂((surfaceHaar K).prod multHaar) := by
    have hq_ne_top : ∑' q : (𝓞 K)ˣ ⧸ torsion K, ∫⁻ p, ‖H (q, x) p‖ₑ ∂μ_D ≠ ⊤ := by
      rw [hH_lintegral_q x]; exact ENNReal.ofReal_ne_top
    have hq_int (q : (𝓞 K)ˣ ⧸ torsion K) : Integrable (H (q, x)) μ_D := by
      refine ⟨hH_meas (q, x), ?_⟩
      exact lt_of_le_of_lt (le_tsum (f := fun q ↦ ∫⁻ p, ‖H (q, x) p‖ₑ ∂μ_D) q)
        (lt_top_iff_ne_top.mpr hq_ne_top)
    have hfold_u : ∀ᵐ u : ℝ ∂multHaar,
        ∑' q : (𝓞 K)ˣ ⧸ torsion K,
          ∫ z in Subtype.val ⁻¹' D, H (q, x) (z, u) ∂surfaceHaar K =
          ∫ z : normOneSurface K, F x (z, u) ∂surfaceHaar K := by
      filter_upwards [(hFx_int x).prod_left_ae] with u hu
      exact (integral_surfaceHaar_eq_tsum_unitQuot hD hu).symm
    have hsum_q_int : Summable fun q : (𝓞 K)ˣ ⧸ torsion K ↦
        ∫ u : ℝ, ‖∫ z in Subtype.val ⁻¹' D, H (q, x) (z, u) ∂surfaceHaar K‖ ∂multHaar := by
      have hdom : Summable fun q : (𝓞 K)ˣ ⧸ torsion K ↦ ∫ p, ‖H (q, x) p‖ ∂μ_D := by
        have h1 : ∑' q : (𝓞 K)ˣ ⧸ torsion K, ENNReal.ofReal (∫ p, ‖H (q, x) p‖ ∂μ_D) ≠ ⊤ := by
          refine ne_of_eq_of_ne ?_ hq_ne_top
          exact tsum_congr fun q ↦ ofReal_integral_norm_eq_lintegral_eNorm (hq_int q)
        exact summable_of_tsum_ofReal_ne_top (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) h1
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun q ↦ ?_) hdom
      rw [integral_prod_symm _ (hq_int q).norm]
      exact integral_mono_ae (hq_int q).integral_prod_right.norm (hq_int q).norm.integral_prod_right
        (Eventually.of_forall fun u ↦ norm_integral_le_integral_norm _)
    calc ∑' q : (𝓞 K)ˣ ⧸ torsion K, ∫ p, H (q, x) p ∂μ_D
        = ∑' q : (𝓞 K)ˣ ⧸ torsion K,
            ∫ u : ℝ, (∫ z in Subtype.val ⁻¹' D, H (q, x) (z, u) ∂surfaceHaar K) ∂multHaar :=
          tsum_congr fun q ↦ integral_prod_symm _ (hq_int q)
      _ = ∫ u : ℝ, (∑' q : (𝓞 K)ˣ ⧸ torsion K,
            ∫ z in Subtype.val ⁻¹' D, H (q, x) (z, u) ∂surfaceHaar K) ∂multHaar :=
          integral_tsum_of_summable_integral_norm
            (fun q ↦ (hq_int q).integral_prod_right) hsum_q_int
      _ = ∫ u : ℝ, (∫ z : normOneSurface K, F x (z, u) ∂surfaceHaar K) ∂multHaar :=
          integral_congr_ae hfold_u
      _ = ∫ p, F x p ∂((surfaceHaar K).prod multHaar) := (integral_prod_symm _ (hFx_int x)).symm
  have hRHS_summable :
      Summable fun i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J ↦ ∫ p, H i p ∂μ_D := by
    have h1 : Summable fun i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J ↦ ∫ p, ‖H i p‖ ∂μ_D := by
      have hi_int (i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J) : Integrable (H i) μ_D :=
        ⟨hH_meas i, lt_of_le_of_lt (le_tsum (f := fun j ↦ ∫⁻ p, ‖H j p‖ₑ ∂μ_D) i)
          (lt_top_iff_ne_top.mpr hH_ne_top)⟩
      have hne : ∑' i, ENNReal.ofReal (∫ p, ‖H i p‖ ∂μ_D) ≠ ⊤ := by
        refine ne_of_eq_of_ne ?_ hH_ne_top
        exact tsum_congr fun i ↦ ofReal_integral_norm_eq_lintegral_eNorm (hi_int i)
      exact summable_of_tsum_ofReal_ne_top (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hne
    exact h1.of_norm_bounded fun i ↦ norm_integral_le_integral_norm _
  have hRHS_comm :
      ∑' i : ((𝓞 K)ˣ ⧸ torsion K) × idealSet K J, ∫ p, H i p ∂μ_D =
        ∑' x : idealSet K J, ∑' q : (𝓞 K)ˣ ⧸ torsion K, ∫ p, H (q, x) p ∂μ_D := by
    rw [← (Equiv.prodComm _ _).tsum_eq]
    have hsum_sw : Summable fun i : idealSet K J × ((𝓞 K)ˣ ⧸ torsion K) ↦
        ∫ p, H (i.2, i.1) p ∂μ_D :=
      hRHS_summable.comp_injective (Equiv.prodComm _ _).injective
    exact hsum_sw.tsum_prod' fun x ↦
      hsum_sw.comp_injective (fun _ _ h ↦ (Prod.mk.inj h).2)
  rw [← hLHS, htsum_eq, hRHS_comm, tsum_congr hRHS_q]
  simp_rw [hFx_val]
  have hpref :
      (2 : ℂ) ^ nrComplexPlaces K * (c : ℂ) ^ (-s / 2) *
        (2 : ℂ) ^ ((nrComplexPlaces K : ℂ) * (s - 1)) =
      (((NumberField.discr K).natAbs * Ideal.absNorm 𝔣 : ℕ) : ℂ) ^ (s / 2) *
        (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s := by
    let N : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔣
    have hN_pos : (0 : ℝ) < (N : ℝ) := by
      have hd : 0 < (NumberField.discr K).natAbs := Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
      have hf : 0 < Ideal.absNorm 𝔣 :=
        Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr χ.conductor.finitePart_ne_bot)
      exact Nat.cast_pos.mpr (mul_pos hd hf)
    have ha_pos : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) :=
      Nat.cast_pos.mpr
        (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
            (nonZeroDivisors.ne_zero J.property)))
    have hc_eq : c = (4 : ℝ) ^ nrComplexPlaces K /
        ((N : ℝ) * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ 2) := by
      dsimp only [c, N]; rw [rayClassScaleConst_def]; push_cast; ring
    have h4 : (0 : ℝ) < (4 : ℝ) ^ nrComplexPlaces K := by positivity
    have hden : (0 : ℝ) < (N : ℝ) * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) ^ 2 := by positivity
    have hc_cpow : (c : ℂ) ^ (-s / 2) =
        ((4 : ℝ) ^ nrComplexPlaces K : ℂ) ^ (-s / 2) *
          ((N : ℝ) : ℂ) ^ (s / 2) *
          ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) : ℂ) ^ s := by
      rw [hc_eq, Complex.ofReal_div, Complex.div_cpow_ofReal_nonneg h4.le hden.le,
        div_eq_mul_inv, ← Complex.cpow_neg, show -(-s / 2) = s / 2 by ring,
        Complex.ofReal_mul, Complex.ofReal_mul_cpow hN_pos.le,
        Complex.ofReal_pow (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) 2,
        Complex.ofReal_pow (4 : ℝ) (nrComplexPlaces K),
        ofReal_pow_cpow ha_pos 2 (s / 2), Nat.cast_ofNat, mul_div_cancel₀ _ two_ne_zero]
      ring
    have h2_cancel : (2 : ℂ) ^ nrComplexPlaces K * ((4 : ℝ) ^ nrComplexPlaces K : ℂ) ^ (-s / 2) *
        (2 : ℂ) ^ ((nrComplexPlaces K : ℂ) * (s - 1)) = 1 := by
      have h4_eq : ((4 : ℝ) ^ nrComplexPlaces K : ℂ) = ((2 : ℝ) : ℂ) ^ (2 * nrComplexPlaces K) := by
        rw [pow_mul]; norm_num
      rw [h4_eq, ofReal_pow_cpow two_pos (2 * nrComplexPlaces K) (-s / 2),
        ← Complex.cpow_natCast (2 : ℂ) (nrComplexPlaces K), Complex.ofReal_ofNat,
        ← Complex.cpow_add _ _ two_ne_zero, ← Complex.cpow_add _ _ two_ne_zero]
      have hexp : (nrComplexPlaces K : ℂ) + (2 * nrComplexPlaces K : ℕ) * (-s / 2) +
          (nrComplexPlaces K : ℂ) * (s - 1) = 0 := by
        push_cast; ring
      rw [hexp, Complex.cpow_zero]
    rw [hc_cpow]
    simp only [Complex.ofReal_natCast]
    linear_combination ((N : ℂ) ^ (s / 2) * (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s) * h2_cancel
  have hsum_ideal :
      (torsionOrder K : ℂ)⁻¹ * ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
        (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s *
        ∑' x : idealSet K J,
          finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
            realSignProd S (algebraMap (𝓞 K) K (idealSetGen J x)) *
            (mixedEmbedding.norm (x : mixedSpace K) : ℂ) ^ (-s) =
      ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ //
          Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)))},
        TauCeti.idealTerm K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s 𝔟.val := by
    let eB : {𝔟 : (Ideal (𝓞 K))⁰ //
          Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)))} ≃
        {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ I ∧ Submodule.IsPrincipal (I : Ideal (𝓞 K))} :=
      ((Equiv.dvd J).subtypeEquiv (q := fun I ↦ Submodule.IsPrincipal (I.val : Ideal (𝓞 K)))
          fun 𝔟 ↦ by rw [Equiv.dvd_apply, Submonoid.coe_mul, mul_comm]).trans <|
        (Equiv.subtypeSubtypeEquivSubtypeInter (fun I ↦ J ∣ I)
          fun I : (Ideal (𝓞 K))⁰ ↦ Submodule.IsPrincipal (I : Ideal (𝓞 K))).trans <|
          Equiv.subtypeEquivRight fun _ ↦ by rw [nonZeroDivisors_dvd_iff_dvd_coe]
    let ePrincipal : idealSet K J ≃
        {I : (Ideal (𝓞 K))⁰ // (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)) ∧
          Submodule.IsPrincipal (I : Ideal (𝓞 K))} × torsion K :=
      (idealSetEquiv K J).trans <|
        (Equiv.subtypeEquiv (integerSetEquiv K) fun a ↦ by
          change (preimageOfMemIntegerSet a : 𝓞 K) ∈ (J : Ideal (𝓞 K)) ↔
            (J : Ideal (𝓞 K)) ∣ ((integerSetEquiv K a).1 : Ideal (𝓞 K))
          rw [integerSetEquiv_apply_fst, Ideal.dvd_span_singleton]).trans <|
        (Equiv.prodSubtypeFstEquivSubtypeProd
          (p := fun I : {I : (Ideal (𝓞 K))⁰ // Submodule.IsPrincipal (I : Ideal (𝓞 K))} ↦
            (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)))).trans <|
        Equiv.prodCongrLeft fun _ ↦
          (Equiv.subtypeSubtypeEquivSubtypeInter
            (fun I : (Ideal (𝓞 K))⁰ ↦ Submodule.IsPrincipal (I : Ideal (𝓞 K)))
            (fun I ↦ (J : Ideal (𝓞 K)) ∣ (I : Ideal (𝓞 K)))).trans
            (Equiv.subtypeEquivRight fun _ ↦ and_comm)
    let eAll : idealSet K J ≃
        {𝔟 : (Ideal (𝓞 K))⁰ //
          Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)))} × torsion K :=
      ePrincipal.trans (Equiv.prodCongr eB.symm (Equiv.refl _))
    rw [← tsum_mul_left, ← eAll.symm.tsum_eq]
    have hterm_all (p : {𝔟 : (Ideal (𝓞 K))⁰ //
        Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)))} × torsion K) :
        (torsionOrder K : ℂ)⁻¹ * ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
            (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s *
            (finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J (eAll.symm p))) *
              realSignProd S (algebraMap (𝓞 K) K (idealSetGen J (eAll.symm p))) *
              (mixedEmbedding.norm ((eAll.symm p : idealSet K J) : mixedSpace K) : ℂ) ^ (-s)) =
        (torsionOrder K : ℂ)⁻¹ *
          TauCeti.idealTerm K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s p.1.val *
          1 := by
      set x : idealSet K J := eAll.symm p
      have hx_span : Ideal.span {idealSetGen J x} =
          (𝔞 : Ideal (𝓞 K)) * (p.1.val : Ideal (𝓞 K)) := by
        have h1 : ((ePrincipal x).1.val : Ideal (𝓞 K)) = Ideal.span {idealSetGen J x} :=
          integerSetEquiv_apply_fst (idealSetEquiv K J x).val
        have h2 : (ePrincipal x).1 = eB p.1 := by
          have hfst := congrArg Prod.fst (eAll.apply_symm_apply p)
          dsimp only [eAll, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst] at hfst
          exact eB.symm.injective (hfst.trans (eB.symm_apply_apply p.1).symm)
        rw [← h1, h2]; rfl
      have hnorm_x : (mixedEmbedding.norm (x : mixedSpace K) : ℂ) =
          (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) * (Ideal.absNorm (p.1.val : Ideal (𝓞 K)) : ℂ) := by
        rw [← intNorm_idealSetEquiv_apply x, intNorm, ← Ideal.absNorm_span_singleton,
          show (preimageOfMemIntegerSet (idealSetEquiv K J x).val : 𝓞 K) = idealSetGen J x from rfl,
          hx_span, map_mul, Nat.cast_mul, Complex.ofReal_mul, Complex.ofReal_natCast,
          Complex.ofReal_natCast]
      have hch_eq := character_ideal_factor χ 𝔞 p.1.val (idealSetGen_ne_zero J x) hx_span
      have ha_pos : (0 : ℝ) < (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℝ) :=
        Nat.cast_pos.mpr
          (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr
              (nonZeroDivisors.ne_zero J.property)))
      have ha_ne : (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr
            (nonZeroDivisors.ne_zero J.property))
      have hpow_split : ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) *
          (Ideal.absNorm (p.1.val : Ideal (𝓞 K)) : ℂ)) ^ (-s) =
          (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ (-s) *
          (Ideal.absNorm (p.1.val : Ideal (𝓞 K)) : ℂ) ^ (-s) := by
        simpa only [Complex.ofReal_natCast] using
          Complex.ofReal_mul_cpow ha_pos.le (Ideal.absNorm (p.1.val : Ideal (𝓞 K)) : ℂ) (-s)
      have ha_cancel : (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s *
          (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ (-s) = 1 := by
        rw [← Complex.cpow_add _ _ ha_ne, add_neg_cancel, Complex.cpow_zero]
      rw [hnorm_x, hpow_split, TauCeti.idealTerm_def,
        Complex.cpow_neg (Ideal.absNorm (p.1.val : Ideal (𝓞 K)) : ℂ) s, mul_one]
      calc (torsionOrder K : ℂ)⁻¹ * ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
              (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s *
              (finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
                realSignProd S (algebraMap (𝓞 K) K (idealSetGen J x)) *
                ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ (-s) *
                  ((Ideal.absNorm (p.1.val : Ideal (𝓞 K)) : ℂ) ^ s)⁻¹))
          = (torsionOrder K : ℂ)⁻¹ *
              (((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
                (finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
                  realSignProd S (algebraMap (𝓞 K) K (idealSetGen J x)))) *
              ((Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s *
                (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ (-s)) *
              ((Ideal.absNorm (p.1.val : Ideal (𝓞 K)) : ℂ) ^ s)⁻¹ := by ring
        _ = (torsionOrder K : ℂ)⁻¹ *
              (χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction p.1.val /
                (Ideal.absNorm (p.1.val : Ideal (𝓞 K)) : ℂ) ^ s) := by
              rw [hch_eq, ha_cancel, mul_one, div_eq_mul_inv]; ring
    simp_rw [hterm_all]
    have hsum_b : Summable fun 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ //
        Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)))} ↦
        ‖(torsionOrder K : ℂ)⁻¹ *
          TauCeti.idealTerm K
            χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s 𝔟.val‖ := by
      have h1 :=
        (TauCeti.summable_idealTerm_of_unitary_of_one_lt_re
          χ.character.toUnitaryIdealWeight hs).norm
      exact (h1.subtype _).mul_left _ |>.congr fun _ ↦ (norm_mul _ _).symm
    have hsum_1 : Summable fun _ : torsion K ↦ ‖(1 : ℂ)‖ := Summable.of_finite
    have hsum_prod : Summable fun p : {𝔟 : (Ideal (𝓞 K))⁰ //
        Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K)))} × torsion K ↦
        (torsionOrder K : ℂ)⁻¹ *
          TauCeti.idealTerm K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s p.1.val *
          1 := by
      refine Summable.of_norm ?_
      refine (summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).mpr ⟨fun _ ↦ Summable.of_finite, ?_⟩
      simp_rw [mul_one, tsum_const, nsmul_eq_mul]
      exact hsum_b.mul_left _
    rw [hsum_prod.tsum_prod' (fun _ ↦ Summable.of_finite)]
    have hw : (Nat.card (torsion K) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
    simp_rw [mul_one, tsum_const, nsmul_eq_mul, ← mul_assoc]
    simp [torsionOrder, mul_inv_cancel₀ hw]
  have hpull :
      ((2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ)) *
        ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
        ∑' x : idealSet K J,
          (c : ℂ) ^ (-s / 2) *
            finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
            realSignProd S (algebraMap (𝓞 K) K (idealSetGen J x)) *
            (2 : ℂ) ^ ((nrComplexPlaces K : ℂ) * (s - 1)) *
            (Gammaℝ s ^ (nrRealPlaces K - S.card) *
              Gammaℝ (s + 1) ^ S.card *
              Gammaℂ s ^ nrComplexPlaces K) *
            (mixedEmbedding.norm (x : mixedSpace K) : ℂ) ^ (-s) =
      (((2 : ℂ) ^ nrComplexPlaces K * (c : ℂ) ^ (-s / 2) *
          (2 : ℂ) ^ ((nrComplexPlaces K : ℂ) * (s - 1))) *
        (Gammaℝ s ^ (nrRealPlaces K - S.card) *
          Gammaℝ (s + 1) ^ S.card *
          Gammaℂ s ^ nrComplexPlaces K)) *
        ((torsionOrder K : ℂ)⁻¹ * ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
          ∑' x : idealSet K J,
            finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
              realSignProd S (algebraMap (𝓞 K) K (idealSetGen J x)) *
              (mixedEmbedding.norm (x : mixedSpace K) : ℂ) ^ (-s)) := by
    have hre : ∀ x : idealSet K J,
        (c : ℂ) ^ (-s / 2) *
          finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
          realSignProd S (algebraMap (𝓞 K) K (idealSetGen J x)) *
          (2 : ℂ) ^ ((nrComplexPlaces K : ℂ) * (s - 1)) *
          (Gammaℝ s ^ (nrRealPlaces K - S.card) *
            Gammaℝ (s + 1) ^ S.card *
            Gammaℂ s ^ nrComplexPlaces K) *
          (mixedEmbedding.norm (x : mixedSpace K) : ℂ) ^ (-s) =
        ((c : ℂ) ^ (-s / 2) * (2 : ℂ) ^ ((nrComplexPlaces K : ℂ) * (s - 1)) *
          (Gammaℝ s ^ (nrRealPlaces K - S.card) *
            Gammaℝ (s + 1) ^ S.card *
            Gammaℂ s ^ nrComplexPlaces K)) *
          (finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
            realSignProd S (algebraMap (𝓞 K) K (idealSetGen J x)) *
            (mixedEmbedding.norm (x : mixedSpace K) : ℂ) ^ (-s)) := fun _ ↦ by ring
    simp_rw [hre, tsum_mul_left]; ring
  rw [hpull, hpref]
  calc ((((NumberField.discr K).natAbs * Ideal.absNorm 𝔣 : ℕ) : ℂ) ^ (s / 2) *
          (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s *
          (Gammaℝ s ^ (nrRealPlaces K - S.card) *
            Gammaℝ (s + 1) ^ S.card *
            Gammaℂ s ^ nrComplexPlaces K)) *
        ((torsionOrder K : ℂ)⁻¹ * ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
          ∑' x : idealSet K J,
            finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
              realSignProd S (algebraMap (𝓞 K) K (idealSetGen J x)) *
              (mixedEmbedding.norm (x : mixedSpace K) : ℂ) ^ (-s))
      = (((NumberField.discr K).natAbs * Ideal.absNorm 𝔣 : ℕ) : ℂ) ^ (s / 2) *
          (Gammaℝ s ^ (nrRealPlaces K - S.card) *
            Gammaℝ (s + 1) ^ S.card *
            Gammaℂ s ^ nrComplexPlaces K) *
          ((torsionOrder K : ℂ)⁻¹ * ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
            (Ideal.absNorm (𝔞 : Ideal (𝓞 K)) : ℂ) ^ s *
            ∑' x : idealSet K J,
              finiteMulChar χ.character (Ideal.Quotient.mk 𝔣 (idealSetGen J x)) *
                realSignProd S (algebraMap (𝓞 K) K (idealSetGen J x)) *
                (mixedEmbedding.norm (x : mixedSpace K) : ℂ) ^ (-s)) := by ring
    _ = _ := by rw [hsum_ideal]

/-- **Mellin unfolding on `Re s > 1`**: the completed L-function `(rayClassFEPair χ).Λ s` equals
`(|d_K| N(𝔣))^(s/2) * Γ_χ(s) * L(s, χ)`. -/
theorem rayClassFEPair_Λ_eq_dirichlet (χ : PrimitiveRayClassCharacter K) {s : ℂ}
    (hs : 1 < s.re) :
    (rayClassFEPair χ).Λ s =
      (((NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart : ℕ) : ℂ) ^ (s / 2) *
        (Gammaℝ s ^ (nrRealPlaces K - χ.conductor.infinitePart.card) *
          Gammaℝ (s + 1) ^ χ.conductor.infinitePart.card *
          Gammaℂ s ^ nrComplexPlaces K) *
        LSeries
          (TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction) s := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  rw [rayClassFEPair_Λ_eq_mellin χ hs]
  have hker_eq : (fun u ↦ rayClassKernel χ u - rayClassKernelConst χ) =
      fun u ↦ ∑ c : RayClassGroup (Modulus.one K),
        (rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor c) u -
          rayClassPartialKernelConst χ (unitFundamentalDomain K)
            (rayClassIdealRep χ.conductor c)) := by
    funext u
    rw [rayClassKernel_def, ← sum_rayClassPartialKernelConst_eq χ, Finset.sum_sub_distrib]
  have hmellin_sum :
      mellin (fun u ↦ rayClassKernel χ u - rayClassKernelConst χ) (s / 2) =
        ∑ c : RayClassGroup (Modulus.one K),
          mellin (fun u ↦
            rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor c) u -
              rayClassPartialKernelConst χ (unitFundamentalDomain K)
                (rayClassIdealRep χ.conductor c)) (s / 2) := by
    rw [hker_eq]
    have hsum_ind : ∀ t : Finset (RayClassGroup (Modulus.one K)),
        mellin (fun u ↦ ∑ c ∈ t,
          (rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor c) u -
            rayClassPartialKernelConst χ (unitFundamentalDomain K)
              (rayClassIdealRep χ.conductor c))) (s / 2) =
        ∑ c ∈ t, mellin (fun u ↦
          rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor c) u -
            rayClassPartialKernelConst χ (unitFundamentalDomain K)
              (rayClassIdealRep χ.conductor c)) (s / 2) := by
      intro t
      refine Finset.induction_on t (by simp [mellin]) fun c t hc ih ↦ ?_
      have hconv_c : MellinConvergent
          (fun u ↦
            rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor c) u -
              rayClassPartialKernelConst χ (unitFundamentalDomain K)
                (rayClassIdealRep χ.conductor c)) (s / 2) :=
        (partialKernel_hasMellin χ (rayClassIdealRep χ.conductor c) hs).1
      have hconv_t : MellinConvergent (fun u ↦ ∑ g ∈ t,
          (rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor g) u -
            rayClassPartialKernelConst χ (unitFundamentalDomain K)
              (rayClassIdealRep χ.conductor g))) (s / 2) := by
        refine Finset.induction_on t (by simp [MellinConvergent]) fun g t' hg ih' ↦ ?_
        have hconv_g := (partialKernel_hasMellin χ (rayClassIdealRep χ.conductor g) hs).1
        refine (hconv_g.add ih').congr (Eventually.of_forall fun u ↦ ?_)
        simp only [Finset.sum_insert hg, Pi.add_apply, smul_add]
      have hrew : (fun u ↦ ∑ g ∈ insert c t,
          (rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor g) u -
            rayClassPartialKernelConst χ (unitFundamentalDomain K)
              (rayClassIdealRep χ.conductor g))) =
          (fun u ↦
            (rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor c) u -
              rayClassPartialKernelConst χ (unitFundamentalDomain K)
                (rayClassIdealRep χ.conductor c)) +
            ∑ g ∈ t,
              (rayClassPartialKernel χ (unitFundamentalDomain K)
                  (rayClassIdealRep χ.conductor g) u -
                rayClassPartialKernelConst χ (unitFundamentalDomain K)
                  (rayClassIdealRep χ.conductor g))) := by
        funext u; exact Finset.sum_insert hc
      have hmellin_add : ∀ (f g : ℝ → ℂ) (z : ℂ),
          MellinConvergent f z → MellinConvergent g z →
            mellin (fun u ↦ f u + g u) z = mellin f z + mellin g z := fun f g z hf hg ↦ by
        simp only [mellin, smul_add]; exact integral_add hf hg
      rw [hrew, hmellin_add _ _ _ hconv_c hconv_t, ih, Finset.sum_insert hc]
    exact hsum_ind Finset.univ
  rw [hmellin_sum]
  have hterm (c : RayClassGroup (Modulus.one K)) :
      mellin (fun u ↦
        rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor c) u -
          rayClassPartialKernelConst χ (unitFundamentalDomain K)
            (rayClassIdealRep χ.conductor c)) (s / 2) =
        (((NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart : ℕ) : ℂ) ^ (s / 2) *
          (Gammaℝ s ^ (nrRealPlaces K - χ.conductor.infinitePart.card) *
            Gammaℝ (s + 1) ^ χ.conductor.infinitePart.card *
            Gammaℂ s ^ nrComplexPlaces K) *
          ∑' 𝔟 : {𝔟 : (Ideal (𝓞 K))⁰ //
              idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm 𝔟) = c},
            TauCeti.idealTerm K
              χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s 𝔟.val := by
    rw [(partialKernel_hasMellin χ (rayClassIdealRep χ.conductor c) hs).2]
    congr 1
    let J : (Ideal (𝓞 K))⁰ := ⟨(rayClassIdealRep χ.conductor c : Ideal (𝓞 K)),
      mem_nonZeroDivisors_of_ne_zero
        (Modulus.isCoprimeTo_iff_sup_eq_top.mp
          (Modulus.mem_integralIdealsPrimeTo.mp (rayClassIdealRep χ.conductor c).property)).1⟩
    have hiff (𝔟 : (Ideal (𝓞 K))⁰) :
        Submodule.IsPrincipal ((𝔟 : Ideal (𝓞 K)) * (J : Ideal (𝓞 K))) ↔
          idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm 𝔟) = c := by
      have hJ : idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm J) = c⁻¹ := by
        have heq : integralIdealsPrimeToOneEquiv.symm J =
            integralIdealsPrimeToInclusion (Modulus.one_dvd χ.conductor)
              (rayClassIdealRep χ.conductor c) := Subtype.ext (by
                simp [integralIdealsPrimeToOneEquiv_symm_apply_coe, J])
        rw [heq]; exact rayClassIdealRep_spec χ.conductor c
      rw [← mul_inv_eq_one, ← hJ, ← idealClass_mul, idealClass_one_eq_one_iff_isPrincipal,
        Submonoid.coe_mul, integralIdealsPrimeToOneEquiv_symm_apply_coe,
        integralIdealsPrimeToOneEquiv_symm_apply_coe]
    exact (Equiv.subtypeEquivRight hiff).tsum_eq
      (fun 𝔟 ↦
        TauCeti.idealTerm K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s 𝔟.val)
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  have hsum_all :=
    TauCeti.summable_idealTerm_of_unitary_of_one_lt_re χ.character.toUnitaryIdealWeight hs
  rw [TauCeti.LSeries_normCoeff K hsum_all]
  let f : (Ideal (𝓞 K))⁰ → RayClassGroup (Modulus.one K) :=
    fun 𝔟 ↦ idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm 𝔟)
  have hsum_sig :
      Summable fun p : (c : RayClassGroup (Modulus.one K)) × {𝔟 : (Ideal (𝓞 K))⁰ // f 𝔟 = c} ↦
        TauCeti.idealTerm K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s p.2.val :=
    hsum_all.comp_injective (Equiv.sigmaFiberEquiv f).injective
  have htsum_sig :
      ∑' 𝔟 : (Ideal (𝓞 K))⁰,
          TauCeti.idealTerm K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s 𝔟 =
        ∑' p : (c : RayClassGroup (Modulus.one K)) × {𝔟 : (Ideal (𝓞 K))⁰ // f 𝔟 = c},
          TauCeti.idealTerm K
            χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction s p.2.val :=
    ((Equiv.sigmaFiberEquiv f).tsum_eq _).symm
  rw [htsum_sig, hsum_sig.tsum_sigma' (fun _ ↦ hsum_all.subtype _), tsum_fintype]

end TauCeti.LFunctions
