/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterMellin

import Mathlib.MeasureTheory.Group.FundamentalDomain
import TauCeti.Analysis.MellinTransform
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.LFunctions.Theta.GammaIntegral

/-!
# Unit-quotient unfolding of weighted Grössencharakter Mellin transforms

This file proves Hecke's unfolding identity (`mellin_weightedMellinKernel_sub_const`): for an ideal
lattice `M = idealLattice K (FractionalIdeal.mk0 K J)` and a bounded weight `c : M → ℂ` satisfying
the unit compatibility `c (u • x) * archChar p m v (u • x) = c x * archChar p m v x`, the Mellin
transform at `s / 2` (`1 < Re s`) of `weightedMellinKernel - weightedMellinConst` equals
`heckeGammaFactor p m v s` times the fundamental-cone Dirichlet series
`∑' a : idealSet K J, c a * archChar p m v a * |N(a)|^(-s)`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units
  TauCeti.NumberField.mixedEmbedding TauCeti.NumberField.Units
open scoped BigOperators ComplexConjugate ENNReal Pointwise Real Topology nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

private abbrev ArchUnitQuot (E : Type*) [Field E] : Type _ :=
  (𝓞 E)ˣ ⧸ torsion E

private instance : Countable (ArchUnitQuot K) := by
  have h1 : Countable ((𝓞 K)ˣ) := by
    let f : (𝓞 K)ˣ → torsion K × (Fin (Units.rank K) → ℤ) := fun u ↦
      (exist_unique_eq_mul_prod K u).exists.choose
    have hf : Function.Injective f := fun u₁ u₂ h ↦ by
      have h1 : u₁ = ((f u₁).1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ (f u₁).2 i :=
        (exist_unique_eq_mul_prod K u₁).exists.choose_spec
      have h2 : u₂ = ((f u₂).1 : (𝓞 K)ˣ) * ∏ i, fundSystem K i ^ (f u₂).2 i :=
        (exist_unique_eq_mul_prod K u₂).exists.choose_spec
      rw [h1, h2, h]
    exact hf.countable
  exact Quotient.countable

private theorem place_torsion_eq_one (ζ : torsion K) (w : InfinitePlace K) :
    w (algebraMap (𝓞 K) K (ζ : (𝓞 K)ˣ)) ^ 2 = 1 := by
  have h := congrFun ((unitScale_eq_self_iff (fun _ ↦ one_ne_zero) (ζ : (𝓞 K)ˣ)).mpr ζ.property) w
  simpa [unitScale_apply] using h

private def archUnitQuotScale (q : ArchUnitQuot K) (y : realSpace K) : realSpace K :=
  unitScale q.out y

private theorem archUnitQuotScale_mk (u : (𝓞 K)ˣ) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    archUnitQuotScale (QuotientGroup.mk u : ArchUnitQuot K) y = unitScale u y := by
  obtain ⟨ζ, hζ⟩ := QuotientGroup.mk_out_eq_mul (torsion K) u
  have hζ' : (QuotientGroup.mk u : (𝓞 K)ˣ ⧸ torsion K).out = u * ζ := hζ
  unfold archUnitQuotScale
  rw [hζ', ← unitScale_unitScale,
    (unitScale_eq_self_iff (fun w ↦ (hy w).ne') ζ).mpr ζ.property]

private instance : MulAction (ArchUnitQuot K) (realSpace K) where
  smul := archUnitQuotScale
  one_smul y := by
    change archUnitQuotScale (QuotientGroup.mk 1 : ArchUnitQuot K) y = y
    obtain ⟨ζ, hζ⟩ := QuotientGroup.mk_out_eq_mul (torsion K) (1 : (𝓞 K)ˣ)
    have hζ' : (QuotientGroup.mk 1 : (𝓞 K)ˣ ⧸ torsion K).out = ζ := by simpa using hζ
    unfold archUnitQuotScale
    rw [hζ']
    ext w
    rw [unitScale_apply, place_torsion_eq_one ζ w, one_mul]
  mul_smul q₁ q₂ y := by
    refine QuotientGroup.induction_on q₁ fun u₁ ↦ QuotientGroup.induction_on q₂ fun u₂ ↦ ?_
    obtain ⟨ζ₁₂, hζ₁₂⟩ := QuotientGroup.mk_out_eq_mul (torsion K) (u₁ * u₂)
    obtain ⟨ζ₁, hζ₁⟩ := QuotientGroup.mk_out_eq_mul (torsion K) u₁
    obtain ⟨ζ₂, hζ₂⟩ := QuotientGroup.mk_out_eq_mul (torsion K) u₂
    change unitScale (QuotientGroup.mk (u₁ * u₂) : (𝓞 K)ˣ ⧸ torsion K).out y =
      unitScale (QuotientGroup.mk u₁ : (𝓞 K)ˣ ⧸ torsion K).out
        (unitScale (QuotientGroup.mk u₂ : (𝓞 K)ˣ ⧸ torsion K).out y)
    rw [hζ₁₂, hζ₁, hζ₂]
    ext w
    simp only [unitScale_apply, Units.val_mul, map_mul, mul_pow,
      place_torsion_eq_one ζ₁₂ w, place_torsion_eq_one ζ₁ w, place_torsion_eq_one ζ₂ w]
    ring

private instance : MeasurableConstSMul (ArchUnitQuot K) (realSpace K) where
  measurable_const_smul q := by
    have heq : (fun y : realSpace K ↦ q • y) = ((unitScale q.out 1) * ·) := funext fun y ↦ by
      ext w; change unitScale q.out y w = unitScale q.out 1 w * y w; simp [unitScale_apply]
    rw [heq]
    exact measurable_const_mul _

private theorem one_mem_normOneSurface_u : (1 : realSpace K) ∈ normOneSurface K :=
  mem_normOneSurface.mpr ⟨fun _ ↦ zero_lt_one, by simp [archNorm_apply]⟩

private instance : SMulInvariantMeasure (ArchUnitQuot K) (realSpace K) (archHaar K) where
  measure_preimage_smul q s hs := by
    have hpos : ∀ w, 0 < unitScale q.out 1 w :=
      (mem_normOneSurface.mp ((unitScale_mem_normOneSurface q.out).mpr one_mem_normOneSurface_u)).1
    have heq : (fun y : realSpace K ↦ q • y) = ((unitScale q.out 1) * ·) := funext fun y ↦ by
      ext w; change unitScale q.out y w = unitScale q.out 1 w * y w; simp [unitScale_apply]
    rw [heq, ← Measure.map_apply (measurable_const_mul _) hs, map_archHaar_mul_left hpos]

private theorem measurableSet_coneOfDomain {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) :
    MeasurableSet ({y : realSpace K | (∀ w, 0 < y w) ∧ surfacePart y ∈ D}) := by
  have hpos_meas : MeasurableSet {y : realSpace K | ∀ w, 0 < y w} := by
    have heq : {y : realSpace K | ∀ w, 0 < y w} = ⋂ w : InfinitePlace K, {y | 0 < y w} := by
      ext y; simp
    rw [heq]
    exact MeasurableSet.iInter fun w ↦ measurableSet_lt measurable_const (measurable_pi_apply w)
  have hsp : MeasurableSet (surfacePart ⁻¹' D) := by
    have hsub : D = Subtype.val '' (Subtype.val ⁻¹' D : Set (normOneSurface K)) := by
      ext y
      simp only [mem_image, mem_preimage, Subtype.exists, exists_and_right, exists_eq_right]
      exact ⟨fun hy ↦ ⟨hD.subset hy, hy⟩, fun ⟨_, hy⟩ ↦ hy⟩
    have hA : MeasurableSet (Subtype.val ⁻¹' D : Set (normOneSurface K)) :=
      measurable_subtypeVal hD.measurableSet
    rw [hsub]
    exact measurable_surfacePart ((measurableSet_normOneSurface K).subtype_image hA)
  exact hpos_meas.inter hsp

private theorem isFundamentalDomain_archHaar {D : Set (realSpace K)}
    (hD : IsUnitFundamentalDomain K D) :
    IsFundamentalDomain (ArchUnitQuot K)
      ({y : realSpace K | (∀ w, 0 < y w) ∧ surfacePart y ∈ D}) (archHaar K) := by
  refine
    { nullMeasurableSet := (measurableSet_coneOfDomain hD).nullMeasurableSet
      ae_covers := ?_
      aedisjoint := ?_ }
  · filter_upwards [ae_archHaar_pos] with y hy
    have hsp_mem : surfacePart y ∈ normOneSurface K := surfacePart_mem_normOneSurface hy
    obtain ⟨u, hu⟩ := hD.exists_unitScale_mem (surfacePart y) hsp_mem
    refine ⟨QuotientGroup.mk u, ?_, ?_⟩
    · intro w
      change 0 < archUnitQuotScale (QuotientGroup.mk u : ArchUnitQuot K) y w
      rw [archUnitQuotScale_mk u hy, unitScale_apply]
      exact mul_pos (sq_pos_of_pos (AbsoluteValue.pos _
        (Units.ne_zero (Units.map (algebraMap (𝓞 K) K).toMonoidHom u)))) (hy w)
    · change surfacePart (archUnitQuotScale (QuotientGroup.mk u : ArchUnitQuot K) y) ∈ D
      rw [archUnitQuotScale_mk u hy, surfacePart_unitScale]
      exact hu
  · intro q₁ q₂ hne
    refine Disjoint.aedisjoint (disjoint_left.mpr fun y hy₁ hy₂ ↦ hne ?_)
    rw [mem_smul_set_iff_inv_smul_mem] at hy₁ hy₂
    obtain ⟨hpos₁, hsp₁⟩ := hy₁
    obtain ⟨_, hsp₂⟩ := hy₂
    have hy_pos : ∀ w, 0 < y w := fun w ↦ by
      have hq : ∀ v, 0 < unitScale (q₁⁻¹).out 1 v :=
        (mem_normOneSurface.mp ((unitScale_mem_normOneSurface (q₁⁻¹).out).mpr
          one_mem_normOneSurface_u)).1
      have hmul : unitScale (q₁⁻¹).out y w = unitScale (q₁⁻¹).out 1 w * y w := by
        simp [unitScale_apply]
      have h1 : 0 < unitScale (q₁⁻¹).out 1 w * y w := by
        rw [← hmul]; exact hpos₁ w
      exact pos_of_mul_pos_right h1 (hq w).le
    refine QuotientGroup.induction_on q₁ (fun u₁ hsp₁ ↦
      QuotientGroup.induction_on q₂ (fun u₂ hsp₂ ↦ ?_) hsp₂) hsp₁
    have h1 : unitScale u₁⁻¹ (surfacePart y) ∈ D := by
      have : surfacePart (archUnitQuotScale (QuotientGroup.mk u₁⁻¹ : ArchUnitQuot K) y) ∈ D := hsp₁
      rwa [archUnitQuotScale_mk u₁⁻¹ hy_pos, surfacePart_unitScale] at this
    have h2 : unitScale u₂⁻¹ (surfacePart y) ∈ D := by
      have : surfacePart (archUnitQuotScale (QuotientGroup.mk u₂⁻¹ : ArchUnitQuot K) y) ∈ D := hsp₂
      rwa [archUnitQuotScale_mk u₂⁻¹ hy_pos, surfacePart_unitScale] at this
    have hmem : unitScale (u₂⁻¹ * u₁) (unitScale u₁⁻¹ (surfacePart y)) ∈ D := by
      rw [unitScale_unitScale, mul_assoc, mul_inv_cancel, mul_one]; exact h2
    have htors : u₂⁻¹ * u₁ ∈ torsion K := (hD.unitScale_mem_iff _ h1 (u₂⁻¹ * u₁)).mp hmem
    have hinv : u₁⁻¹ * u₂ ∈ torsion K := by
      have := (torsion K).inv_mem htors
      simpa using this
    exact (QuotientGroup.eq).mpr hinv

private theorem unit_smul_mem_idealLattice (J : (Ideal (𝓞 K))⁰) (u : (𝓞 K)ˣ)
    {x : mixedSpace K} (hx : x ∈ idealLattice K (FractionalIdeal.mk0 K J)) :
    u • x ∈ idealLattice K (FractionalIdeal.mk0 K J) := by
  have h := (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) ⟨x, hx⟩).property
  rwa [Units.unitSMulIdealLatticeEquiv_apply] at h

private def idealSetUnitEquiv (J : (Ideal (𝓞 K))⁰) :
    ArchUnitQuot K × idealSet K J ≃
      {x : idealLattice K (FractionalIdeal.mk0 K J) // x ≠ 0} :=
  let M := idealLattice K (FractionalIdeal.mk0 K J)
  have hnorm_ne_zero : ∀ x : {x : M // x ≠ 0}, mixedEmbedding.norm (x.val : mixedSpace K) ≠ 0 :=
    fun x ↦ by
      obtain ⟨b, _, hbx⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J)).mp x.val.property
      have hb0 : b ≠ 0 := fun h ↦ x.property (Subtype.ext (by rw [← hbx, h, map_zero]; rfl))
      rw [← hbx, mixedEmbedding.norm_eq_norm]
      exact Rat.cast_ne_zero.mpr (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hb0))
  { toFun := fun ⟨q, a⟩ ↦
      ⟨⟨q.out • (a : mixedSpace K), unit_smul_mem_idealLattice J q.out a.property.2⟩, fun h0 ↦ by
        have hval : q.out • (a : mixedSpace K) = 0 := congrArg Subtype.val h0
        have ha0 : (a : mixedSpace K) = 0 := by
          have := congrArg (q.out⁻¹ • ·) hval
          rw [inv_smul_smul, smul_zero] at this
          exact this
        have hpos := fundamentalCone.norm_pos_of_mem a.property.1
        rw [ha0, map_zero] at hpos
        exact lt_irrefl 0 hpos⟩
    invFun := fun x ↦
      let u := (fundamentalCone.exists_unit_smul_mem (hnorm_ne_zero x)).choose
      let q : ArchUnitQuot K := QuotientGroup.mk u⁻¹
      (q, ⟨q.out⁻¹ • (x.val : mixedSpace K), by
        refine ⟨?_, unit_smul_mem_idealLattice J q.out⁻¹ x.val.property⟩
        obtain ⟨ζ, hζ⟩ := QuotientGroup.mk_out_eq_mul (torsion K) u⁻¹
        have hq_inv : q.out⁻¹ = ((ζ⁻¹ : torsion K) : (𝓞 K)ˣ) * u := by
          have h1 : q.out = u⁻¹ * (ζ : (𝓞 K)ˣ) := hζ
          rw [h1, mul_inv_rev, inv_inv, Subgroup.coe_inv]
        rw [hq_inv, mul_smul]
        exact fundamentalCone.torsion_smul_mem_of_mem
          (fundamentalCone.exists_unit_smul_mem (hnorm_ne_zero x)).choose_spec ζ⁻¹.property⟩)
    left_inv := fun ⟨q, a⟩ ↦ by
      set x : {x : M // x ≠ 0} :=
        ⟨⟨q.out • (a : mixedSpace K), unit_smul_mem_idealLattice J q.out a.property.2⟩, fun h0 ↦ by
          have hval : q.out • (a : mixedSpace K) = 0 := congrArg Subtype.val h0
          have ha0 : (a : mixedSpace K) = 0 := by
            have := congrArg (q.out⁻¹ • ·) hval
            rw [inv_smul_smul, smul_zero] at this
            exact this
          have hpos := fundamentalCone.norm_pos_of_mem a.property.1
          rw [ha0, map_zero] at hpos
          exact lt_irrefl 0 hpos⟩
      set u := (fundamentalCone.exists_unit_smul_mem (hnorm_ne_zero x)).choose
      have hu : (u * q.out) • (a : mixedSpace K) ∈ fundamentalCone K := by
        rw [mul_smul]
        exact (fundamentalCone.exists_unit_smul_mem (hnorm_ne_zero x)).choose_spec
      have htors : u * q.out ∈ torsion K :=
        (fundamentalCone.unit_smul_mem_iff_mem_torsion a.property.1 (u * q.out)).mp hu
      have hq : (QuotientGroup.mk u⁻¹ : ArchUnitQuot K) = q := by
        have hmk : QuotientGroup.mk q.out = q := QuotientGroup.out_eq' q
        rw [← hmk, QuotientGroup.eq]
        simpa using htors
      refine Prod.ext hq (Subtype.ext ?_)
      change (QuotientGroup.mk u⁻¹ : ArchUnitQuot K).out⁻¹ • (q.out • (a : mixedSpace K)) =
        (a : mixedSpace K)
      rw [hq, inv_smul_smul]
    right_inv := fun x ↦ by
      apply Subtype.ext
      apply Subtype.ext
      exact smul_inv_smul _ (x.val : mixedSpace K) }

private theorem lintegral_archGaussian_half_mul_archNorm_cpow
    {a : mixedSpace K} (ha : mixedEmbedding.norm a ≠ 0) {s : ℂ} (hs : 0 < s.re) :
    ∫⁻ y, ‖archGaussian ((1 / 2 : ℝ) • y) a * (archNorm y : ℂ) ^ (s / 2)‖ₑ ∂archHaar K =
      ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℚ K : ℝ) * s.re / 2) *
        (Gammaℝ (s.re : ℂ) ^ nrRealPlaces K * Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K *
          (mixedEmbedding.norm a : ℂ) ^ (-(s.re : ℂ))).re) := by
  have hnorm_eq : ∀ᵐ y ∂archHaar K,
      ‖archGaussian ((1 / 2 : ℝ) • y) a * (archNorm y : ℂ) ^ (s / 2)‖ₑ =
        ENNReal.ofReal ((2 : ℝ) ^ ((Module.finrank ℚ K : ℝ) * s.re / 2)) *
          ‖archGaussian ((1 / 2 : ℝ) • y) a *
            (archNorm ((1 / 2 : ℝ) • y) : ℂ) ^ ((s.re : ℂ) / 2)‖ₑ := by
    filter_upwards [ae_archHaar_pos] with y hy
    have hy2 : ∀ w, 0 < ((1 / 2 : ℝ) • y) w := fun w ↦ mul_pos (by norm_num) (hy w)
    have harch : archNorm ((1 / 2 : ℝ) • y) =
        (1 / 2 : ℝ) ^ Module.finrank ℚ K * archNorm y := by
      rw [archNorm_smul]
    have hpos_y : 0 < archNorm y := archNorm_pos hy
    have hpos_y2 : 0 < archNorm ((1 / 2 : ℝ) • y) := archNorm_pos hy2
    rw [eNorm_mul, eNorm_mul, ← mul_assoc, mul_comm (ENNReal.ofReal _), mul_assoc]
    congr 1
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hpos_y, Complex.norm_cpow_eq_rpow_re_of_pos hpos_y2,
      harch, Complex.div_ofNat_re, Complex.div_ofNat_re, Complex.ofReal_re,
      Real.mul_rpow (by positivity) hpos_y.le, ← mul_assoc]
    have hcancel : (2 : ℝ) ^ ((Module.finrank ℚ K : ℝ) * s.re / 2) *
        ((1 / 2 : ℝ) ^ Module.finrank ℚ K) ^ (s.re / 2) = 1 := by
      rw [one_div, inv_pow, Real.inv_rpow (by positivity), ← Real.rpow_natCast (2 : ℝ),
        ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show (Module.finrank ℚ K : ℝ) * (s.re / 2) = (Module.finrank ℚ K : ℝ) * s.re / 2 by ring,
        mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two _).ne']
    rw [hcancel, one_mul]
  rw [lintegral_congr_ae hnorm_eq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hmeas_smul : Measurable (fun y : realSpace K ↦ (1 / 2 : ℝ) • y) := measurable_const_smul _
  have hmp : MeasurePreserving (fun y : realSpace K ↦ (1 / 2 : ℝ) • y) (archHaar K) (archHaar K) :=
    ⟨hmeas_smul, map_archHaar_smul (by norm_num)⟩
  have hint := integrable_archGaussian_mul_archNorm_cpow ha (s := (s.re : ℂ)) (by simpa using hs)
  have hae_m : AEMeasurable (fun y : realSpace K ↦
      ‖archGaussian y a * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2)‖ₑ) (archHaar K) :=
    hint.aestronglyMeasurable.eNorm
  have hl_eq : (∫⁻ y, ‖archGaussian ((1 / 2 : ℝ) • y) a *
        (archNorm ((1 / 2 : ℝ) • y) : ℂ) ^ ((s.re : ℂ) / 2)‖ₑ ∂archHaar K) =
      ∫⁻ y, ‖archGaussian y a * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2)‖ₑ ∂archHaar K := by
    have h1 := lintegral_map' (μ := archHaar K)
      (f := fun y : realSpace K ↦ ‖archGaussian y a * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2)‖ₑ)
      (g := fun y : realSpace K ↦ (1 / 2 : ℝ) • y)
      (by rwa [hmp.map_eq]) hmeas_smul.aemeasurable
    rw [hmp.map_eq] at h1
    exact h1.symm
  rw [hl_eq]
  have hreal_nonneg : ∀ᵐ y ∂archHaar K,
      archGaussian y a * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2) =
        (‖archGaussian y a * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2)‖ : ℂ) := by
    filter_upwards [ae_archHaar_pos] with y hy
    rw [archGaussian_apply, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_div,
      ← Complex.ofReal_cpow (archNorm_pos hy).le, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (Real.rpow_nonneg
        (archNorm_pos hy).le _))]
  have hval := integral_archGaussian_mul_archNorm_cpow ha (s := (s.re : ℂ)) (by simpa using hs)
  have hint_norm : ∫ y, ‖archGaussian y a * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2)‖ ∂archHaar K =
      (Gammaℝ (s.re : ℂ) ^ nrRealPlaces K * Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K *
        (mixedEmbedding.norm a : ℂ) ^ (-(s.re : ℂ))).re := by
    rw [← hval]
    have h1 : (∫ y, archGaussian y a * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2) ∂archHaar K) =
        ((∫ y, ‖archGaussian y a * (archNorm y : ℂ) ^ ((s.re : ℂ) / 2)‖ ∂archHaar K : ℝ) : ℂ) := by
      rw [integral_congr_ae hreal_nonneg]
      exact integral_ofReal
    rw [h1, Complex.ofReal_re]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hint, hint_norm,
    ← ENNReal.ofReal_mul (by positivity)]

private instance countable_idealSet (J : (Ideal (𝓞 K))⁰) : Countable (idealSet K J) := by
  have hK : Countable K := by
    let b := Module.finBasis ℚ K
    exact b.equivFun.symm.surjective.countable
  have hM : Countable (idealLattice K (FractionalIdeal.mk0 K J)) := by
    have hsurj : Function.Surjective (fun x : K ↦
        if hx : mixedEmbedding K x ∈ idealLattice K (FractionalIdeal.mk0 K J) then
          (⟨mixedEmbedding K x, hx⟩ : idealLattice K (FractionalIdeal.mk0 K J))
        else 0) := by
      intro y
      obtain ⟨x, _, hx⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J)).mp y.property
      refine ⟨x, ?_⟩
      dsimp only
      rw [dite_eq_left (hx.symm ▸ y.property)]
      exact Subtype.ext hx
    exact hsurj.countable
  exact Function.Injective.countable
    (f := fun a : idealSet K J ↦ (⟨a.val, a.property.2⟩ : idealLattice K (FractionalIdeal.mk0 K J)))
    fun a b h ↦ Subtype.ext
      (congrArg (fun z : idealLattice K (FractionalIdeal.mk0 K J) ↦ z.val) h)

private theorem Gammaℝ_ofReal_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ (Gammaℝ (t : ℂ)).re ∧ (Gammaℝ (t : ℂ)).im = 0 := by
  rw [Gammaℝ_def, ← Complex.ofReal_neg, ← Complex.ofReal_ofNat 2, ← Complex.ofReal_div,
    ← Complex.ofReal_cpow Real.pi_pos.le, ← Complex.ofReal_div, Complex.Gamma_ofReal,
    ← Complex.ofReal_mul]
  exact ⟨mul_nonneg (Real.rpow_nonneg Real.pi_pos.le _)
    (Real.Gamma_pos_of_pos (half_pos ht)).le, Complex.ofReal_im _⟩

private theorem gamma_prod_re_nonneg {t : ℝ} (ht : 0 < t) :
    0 ≤ (Gammaℝ (t : ℂ) ^ nrRealPlaces K * Gammaℝ (2 * (t : ℂ)) ^ nrComplexPlaces K).re := by
  have h1 := Gammaℝ_ofReal_nonneg ht
  have h2 := Gammaℝ_ofReal_nonneg (mul_pos zero_lt_two ht)
  have h1_eq : Gammaℝ (t : ℂ) = ((Gammaℝ (t : ℂ)).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact h1.2)
  have h2_eq : Gammaℝ ((2 * t : ℝ) : ℂ) = ((Gammaℝ ((2 * t : ℝ) : ℂ)).re : ℂ) :=
    Complex.ext rfl (by rw [Complex.ofReal_im]; exact h2.2)
  have h2' : (2 : ℂ) * (t : ℂ) = ((2 * t : ℝ) : ℂ) := by push_cast; rfl
  rw [h2', h1_eq, h2_eq, ← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  exact mul_nonneg (pow_nonneg h1.1 _) (pow_nonneg h2.1 _)

private theorem tonelli_weightedMellin_ne_top
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (J : (Ideal (𝓞 K))⁰)
    {c : idealLattice K (FractionalIdeal.mk0 K J) → ℂ} {B : ℝ} (hB0 : 0 ≤ B)
    (hc_bdd : ∀ x, ‖c x‖ ≤ B) {s : ℂ} (hs : 1 < s.re) :
    (∑' p' : ArchUnitQuot K × idealSet K J,
      ∫⁻ y in {y : realSpace K | (∀ w, 0 < y w) ∧ surfacePart y ∈ D},
        ‖c ⟨p'.2.val, p'.2.property.2⟩ *
          (archWeight p m v (p'.1 • y) * archGaussianHarmonic p m (p'.1 • y) p'.2.val *
            (archNorm (p'.1 • y) : ℂ) ^ (s / 2))‖ₑ ∂archHaar K) ≠ ∞ := by
  set C_D : Set (realSpace K) := {y : realSpace K | (∀ w, 0 < y w) ∧ surfacePart y ∈ D}
  have hFD := isFundamentalDomain_archHaar hD
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  rw [tsum_prod', tsum_comm]
  set C₀ : ℝ := B * harmonicDomConst p m * (2 : ℝ) ^ ((Module.finrank ℚ K : ℝ) * s.re / 2) *
    (Gammaℝ (s.re : ℂ) ^ nrRealPlaces K * Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K).re
  have hC₀ : 0 ≤ C₀ := by
    have hdom := (harmonicDomConst_pos p m).le
    have hgam := gamma_prod_re_nonneg (K := K) hs0
    positivity
  have hinner (a : idealSet K J) :
      (∑' q : ArchUnitQuot K, ∫⁻ y in C_D,
          ‖c ⟨a.val, a.property.2⟩ * (archWeight p m v (q • y) * archGaussianHarmonic p m
              (q • y) a.val *
            (archNorm (q • y) : ℂ) ^ (s / 2))‖ₑ ∂archHaar K) ≤
        ENNReal.ofReal C₀ * ENNReal.ofReal ((mixedEmbedding.norm a.val : ℝ) ^ (-s.re)) := by
    have ha_pos : 0 < mixedEmbedding.norm a.val := fundamentalCone.norm_pos_of_mem a.property.1
    have ha_norm : mixedEmbedding.norm a.val ≠ 0 := ha_pos.ne'
    have hle_q (q : ArchUnitQuot K) :
        (∫⁻ y in C_D, ‖c ⟨a.val, a.property.2⟩ * (archWeight p m v (q • y) *
            archGaussianHarmonic p m (q • y) a.val * (archNorm (q • y) : ℂ) ^ (s / 2))‖ₑ
          ∂archHaar K) ≤
          ENNReal.ofReal (B * harmonicDomConst p m) *
            ∫⁻ y in C_D, ‖archGaussian ((1 / 2 : ℝ) • (q • y)) a.val *
              (archNorm (q • y) : ℂ) ^ (s / 2)‖ₑ ∂archHaar K := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono_ae ?_
      filter_upwards [ae_restrict_of_ae ae_archHaar_pos] with y hy
      have hqy : ∀ w, 0 < (q • y) w := fun w ↦ by
        change 0 < unitScale q.out y w
        rw [unitScale_apply]
        exact mul_pos (sq_pos_of_pos (AbsoluteValue.pos _
          (Units.ne_zero (Units.map (algebraMap (𝓞 K) K).toMonoidHom q.out)))) (hy w)
      have hbd : ‖c ⟨a.val, a.property.2⟩ * (archWeight p m v (q • y) *
            archGaussianHarmonic p m (q • y) a.val * (archNorm (q • y) : ℂ) ^ (s / 2))‖ ≤
          (B * harmonicDomConst p m) *
            ‖archGaussian ((1 / 2 : ℝ) • (q • y)) a.val * (archNorm (q • y) : ℂ) ^ (s / 2)‖ := by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, mul_assoc B]
        have h1 := norm_archWeight_mul_archGaussianHarmonic_le p m v hqy a.val
        rw [norm_mul] at h1
        calc ‖c ⟨a.val, a.property.2⟩‖ * (‖archWeight p m v (q • y)‖ *
              ‖archGaussianHarmonic p m (q • y) a.val‖ * ‖(archNorm (q • y) : ℂ) ^ (s / 2)‖)
            ≤ B * (harmonicDomConst p m * ‖archGaussian ((1 / 2 : ℝ) • (q • y)) a.val‖ *
              ‖(archNorm (q • y) : ℂ) ^ (s / 2)‖) :=
              mul_le_mul (hc_bdd ⟨a.val, a.property.2⟩) (mul_le_mul_of_nonneg_right h1
                  (norm_nonneg _))
                (by positivity) hB0
          _ = B * (harmonicDomConst p m * (‖archGaussian ((1 / 2 : ℝ) • (q • y)) a.val‖ *
              ‖(archNorm (q • y) : ℂ) ^ (s / 2)‖)) := by ring
      rw [← ofReal_norm, ← ofReal_norm,
        ← ENNReal.ofReal_mul (mul_nonneg hB0 (harmonicDomConst_pos p m).le)]
      exact ENNReal.ofReal_le_ofReal hbd
    calc (∑' q : ArchUnitQuot K, ∫⁻ y in C_D,
            ‖c ⟨a.val, a.property.2⟩ * (archWeight p m v (q • y) * archGaussianHarmonic p m
                (q • y) a.val *
              (archNorm (q • y) : ℂ) ^ (s / 2))‖ₑ ∂archHaar K)
        ≤ ∑' q : ArchUnitQuot K, ENNReal.ofReal (B * harmonicDomConst p m) *
            ∫⁻ y in C_D, ‖archGaussian ((1 / 2 : ℝ) • (q • y)) a.val *
              (archNorm (q • y) : ℂ) ^ (s / 2)‖ₑ ∂archHaar K :=
          tsum_le_tsum hle_q
      _ = ENNReal.ofReal (B * harmonicDomConst p m) *
            ∑' q : ArchUnitQuot K, ∫⁻ y in C_D, ‖archGaussian ((1 / 2 : ℝ) • (q • y)) a.val *
              (archNorm (q • y) : ℂ) ^ (s / 2)‖ₑ ∂archHaar K := ENNReal.tsum_mul_left
      _ = ENNReal.ofReal (B * harmonicDomConst p m) *
            ∫⁻ y, ‖archGaussian ((1 / 2 : ℝ) • y) a.val *
              (archNorm y : ℂ) ^ (s / 2)‖ₑ ∂archHaar K := by
          congr 1
          rw [hFD.lintegral_eq_tsum', ← (Equiv.inv (ArchUnitQuot K)).tsum_eq]
          rfl
      _ = ENNReal.ofReal C₀ * ENNReal.ofReal ((mixedEmbedding.norm a.val : ℝ) ^ (-s.re)) := by
          rw [lintegral_archGaussian_half_mul_archNorm_cpow ha_norm hs0,
            ← ENNReal.ofReal_mul (mul_nonneg hB0 (harmonicDomConst_pos p m).le),
            ← ENNReal.ofReal_mul hC₀]
          congr 1
          have hre_split : (Gammaℝ (s.re : ℂ) ^ nrRealPlaces K *
              Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K *
              (mixedEmbedding.norm a.val : ℂ) ^ (-(s.re : ℂ))).re =
              (Gammaℝ (s.re : ℂ) ^ nrRealPlaces K *
                Gammaℝ (2 * (s.re : ℂ)) ^ nrComplexPlaces K).re *
              (mixedEmbedding.norm a.val : ℝ) ^ (-s.re) := by
            rw [← Complex.ofReal_neg, ← Complex.ofReal_cpow ha_pos.le, Complex.mul_re,
              Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
          rw [hre_split]; dsimp only [C₀]; ring
  have hsum_norm : Summable fun a : idealSet K J ↦ (mixedEmbedding.norm a.val : ℝ) ^ (-s.re) := by
    have hhs := (hasSum_norm_cpow_idealSet J (s := (s.re : ℂ)) (by simpa using hs)).summable.norm
    refine hhs.congr fun a ↦ ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (fundamentalCone.norm_pos_of_mem a.property.1)]
    simp
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hinner)
  rw [ENNReal.tsum_mul_left]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun a ↦ Real.rpow_nonneg
    (fundamentalCone.norm_pos_of_mem a.property.1).le _) hsum_norm]
  exact ENNReal.ofReal_ne_top

private theorem integral_cone_weightedTheta_eq_mellin
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (M : Submodule ℤ (mixedSpace K)) [DiscreteTopology M]
    {c : M → ℂ} {B : ℝ} (hB0 : 0 ≤ B) (hc_bdd : ∀ x, ‖c x‖ ≤ B) {s : ℂ}
    (hInt : IntegrableOn (fun y ↦
      (weightedLatticeTheta p m v M c y - weightedLatticeThetaConst p m v M c y) *
        (archNorm y : ℂ) ^ (s / 2))
      {y : realSpace K | (∀ w, 0 < y w) ∧ surfacePart y ∈ D} (archHaar K)) :
    ∫ y in {y : realSpace K | (∀ w, 0 < y w) ∧ surfacePart y ∈ D},
        (weightedLatticeTheta p m v M c y - weightedLatticeThetaConst p m v M c y) *
          (archNorm y : ℂ) ^ (s / 2) ∂archHaar K =
      mellin (fun u ↦
        weightedMellinKernel p m v D M c u - weightedMellinConst p m v D M c) (s / 2) := by
  set C_D : Set (realSpace K) := {y : realSpace K | (∀ w, 0 < y w) ∧ surfacePart y ∈ D}
  set G : realSpace K → ℂ := fun y ↦
    (weightedLatticeTheta p m v M c y - weightedLatticeThetaConst p m v M c y) *
      (archNorm y : ℂ) ^ (s / 2)
  have hCD_meas : MeasurableSet C_D := measurableSet_coneOfDomain hD
  have hG_ind_int : Integrable (C_D.indicator G) (archHaar K) :=
    (integrable_indicator_iff hCD_meas).mpr hInt
  set Φ : normOneSurface K × ℝ → realSpace K := fun q ↦ surfaceScale (q.1 : realSpace K) q.2
  have hΦ_meas : Measurable Φ :=
    continuous_surfaceScale.measurable.comp (measurable_subtypeVal.prodMap measurable_id)
  have hcomp_int : Integrable (fun q : normOneSurface K × ℝ ↦ (C_D.indicator G) (Φ q))
      ((surfaceHaar K).prod multHaar) := by
    have h1 : Integrable (C_D.indicator G) (((surfaceHaar K).prod multHaar).map Φ) := by
      rwa [← archHaar_eq_map]
    exact (integrable_map_measure h1.aestronglyMeasurable hΦ_meas.aemeasurable).mp h1
  rw [← integral_indicator hCD_meas, archHaar_eq_map,
    integral_map hΦ_meas.aemeasurable
      (by rw [← archHaar_eq_map]; exact hG_ind_int.aestronglyMeasurable),
    integral_prod_symm _ hcomp_int]
  have hae_pos : ∀ᵐ u : ℝ ∂multHaar, 0 < u := by
    rw [ae_iff]
    simp only [not_lt]
    exact multHaar_Iic_zero
  have hsp_scale (x : normOneSurface K) {u : ℝ} (hu : 0 < u) :
      surfacePart (surfaceScale (x : realSpace K) u) = (x : realSpace K) := by
    ext w
    rw [surfacePart_apply _ (archNorm_pos (surfaceScale_pos
        (mem_normOneSurface.mp x.property).1 hu)).le w,
      archNorm_surfaceScale_of_mem_normOneSurface x.property hu.le, surfaceScale_apply]
    have hpow : u ^ (1 / (Module.finrank ℚ K : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hu _).ne'
    rw [mul_div_cancel_right₀ _ hpow]
  have hinner_eq : ∀ᵐ u ∂multHaar,
      (∫ x : normOneSurface K, (C_D.indicator G) (surfaceScale (x : realSpace K) u)
        ∂surfaceHaar K) =
        (u : ℂ) ^ (s / 2) •
          (weightedMellinKernel p m v D M c u - weightedMellinConst p m v D M c) := by
    filter_upwards [hae_pos] with u hu
    have hpt (x : normOneSurface K) :
        (C_D.indicator G) (surfaceScale (x : realSpace K) u) =
          (u : ℂ) ^ (s / 2) * (Subtype.val ⁻¹' D : Set (normOneSurface K)).indicator
            (fun z : normOneSurface K ↦
              weightedLatticeTheta p m v M c (surfaceScale (z : realSpace K) u) -
                weightedLatticeThetaConst p m v M c (surfaceScale (z : realSpace K) u)) x := by
      have hpos := surfaceScale_pos (mem_normOneSurface.mp x.property).1 hu
      have hmem_iff : surfaceScale (x : realSpace K) u ∈ C_D ↔ x ∈ Subtype.val ⁻¹' D := by
        simp only [C_D, mem_ofPred_eq, mem_preimage, hpos, hsp_scale x hu, forall_const, true_and]
      by_cases hx : x ∈ Subtype.val ⁻¹' D
      · rw [Set.indicator_of_mem (hmem_iff.mpr hx), Set.indicator_of_mem hx]
        dsimp only [G]
        rw [archNorm_surfaceScale_of_mem_normOneSurface x.property hu.le]; ring
      · rw [Set.indicator_of_notMem (mt hmem_iff.mp hx), Set.indicator_of_notMem hx, mul_zero]
    simp_rw [hpt]
    rw [integral_const_mul, integral_indicator (measurable_subtypeVal hD.measurableSet),
      smul_eq_mul]
    congr 1
    have hfin_m : IsFiniteMeasure ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) :=
      isFiniteMeasure_restrict.mpr (surfaceHaar_preimage_lt_top hD.isBounded).ne
    have hconst_int : weightedMellinConst p m v D M c =
        ∫ x in Subtype.val ⁻¹' D,
          weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u)
          ∂surfaceHaar K := by
      rw [weightedMellinConst_def]
      by_cases hdeg : harmonicDeg p m = 0
      · rw [ite_eq_left hdeg, ← integral_const_mul]
        refine setIntegral_congr_fun (measurable_subtypeVal hD.measurableSet) fun x _ ↦ ?_
        rw [weightedLatticeThetaConst_def, ite_eq_left hdeg,
          archWeight_surfaceScale_of_deg_zero hdeg hv (mem_normOneSurface.mp x.property).1 hu]
      · simp [hdeg, weightedLatticeThetaConst_def]
    have hconst_intbl : Integrable (fun x : normOneSurface K ↦
        weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u))
        ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) := by
      rw [show (fun x : normOneSurface K ↦
          weightedLatticeThetaConst p m v M c (surfaceScale (x : realSpace K) u)) =
          fun x : normOneSurface K ↦
            if harmonicDeg p m = 0 then
              c 0 * archWeight p m v (x : realSpace K)
            else 0 by
        funext x; rw [weightedLatticeThetaConst_def]
        split_ifs with hdeg
        · rw [archWeight_surfaceScale_of_deg_zero hdeg hv (mem_normOneSurface.mp x.property).1 hu]
        · rfl]
      split_ifs with hdeg
      · have hcont : Continuous fun x : normOneSurface K ↦
            c 0 * archWeight p m v (x : realSpace K) :=
          continuous_const.mul (continuous_iff_continuousAt.mpr fun x ↦
            (continuousAt_archWeight p m v (mem_normOneSurface.mp x.property).1).comp
              continuous_subtypeVal.continuousAt)
        refine Integrable.of_bound hcont.aestronglyMeasurable ‖c 0‖ ?_
        filter_upwards with x
        rw [norm_mul, norm_archWeight p m v (mem_normOneSurface.mp x.property).1]
        simp [harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg]
      · exact integrable_zero _ _ _
    have hth_intbl : Integrable (fun x : normOneSurface K ↦
        weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u))
        ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) := by
      obtain ⟨C, _, hC⟩ := exists_forall_mem_Icc_of_isBounded hD.isBounded
      set δ := C⁻¹ * u ^ (1 / (Module.finrank ℚ K : ℝ))
      have hδ : 0 < δ := by positivity
      have hscale : Continuous fun x : normOneSurface K ↦ surfaceScale (x : realSpace K) u :=
        continuous_surfaceScale.comp (continuous_subtypeVal.prodMk continuous_const)
      have hcont : Continuous fun x : normOneSurface K ↦
          weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) :=
        continuous_iff_continuousAt.mpr fun x ↦
          ContinuousAt.comp (g := weightedLatticeTheta p m v M c)
            (continuousAt_weightedLatticeTheta p m v M hB0 hc_bdd
              (surfaceScale_pos (mem_normOneSurface.mp x.property).1 hu)) hscale.continuousAt
      refine Integrable.of_bound hcont.aestronglyMeasurable
        (B * harmonicDomConst p m * ‖latticeTheta M fun _ ↦ δ / 2‖) ?_
      filter_upwards [ae_restrict_mem (measurable_subtypeVal hD.measurableSet)] with x hx
      have hpos := surfaceScale_pos (mem_normOneSurface.mp x.property).1 hu
      have hlt_le : ‖weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u)‖ ≤
          B * harmonicDomConst p m *
            ‖latticeTheta M ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)‖ := by
        have hheq : weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) u) =
            ∑' a : M, c a * (archWeight p m v (surfaceScale (x : realSpace K) u) *
              archGaussianHarmonic p m (surfaceScale (x : realSpace K) u) (a : mixedSpace K)) := by
          rw [weightedLatticeTheta_def, ← tsum_mul_left]
          exact tsum_congr fun a ↦ by ring
        rw [hheq]
        have hy2 : ∀ w, 0 < ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u) w :=
          fun w ↦ mul_pos (by norm_num) (hpos w)
        have hlt_norm : ‖latticeTheta M ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)‖ =
            ∑' a : M, ‖archGaussian ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)
              (a : mixedSpace K)‖ := by
          rw [latticeTheta_def]
          have hpos_a (a : M) : archGaussian ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)
              (a : mixedSpace K) =
              (‖archGaussian ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)
                (a : mixedSpace K)‖ : ℂ) := by
            rw [archGaussian_apply, Complex.norm_real, Real.norm_eq_abs,
              abs_of_pos (Real.exp_pos _)]
          have hts : (∑' a : M, archGaussian ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)
              (a : mixedSpace K)) =
              ((∑' a : M, ‖archGaussian ((1 / 2 : ℝ) • surfaceScale (x : realSpace K) u)
                (a : mixedSpace K)‖ : ℝ) : ℂ) := by
            rw [Complex.ofReal_tsum]; exact tsum_congr hpos_a
          rw [hts, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _)]
        rw [hlt_norm, ← tsum_mul_left]
        refine tsum_of_norm_bounded
          ((summable_archGaussian M _ hy2).norm.mul_left (B * harmonicDomConst p m)).hasSum
          fun a ↦ ?_
        rw [norm_mul, mul_assoc]
        exact mul_le_mul (hc_bdd a)
          (norm_archWeight_mul_archGaussianHarmonic_le p m v hpos _) (norm_nonneg _) hB0
      refine hlt_le.trans (mul_le_mul_of_nonneg_left
        (norm_latticeTheta_le M (fun _ ↦ half_pos hδ) fun w ↦ ?_)
        (mul_nonneg hB0 (harmonicDomConst_pos p m).le))
      simp only [Pi.smul_apply, smul_eq_mul, surfaceScale_apply]
      have hle : δ ≤ x.val w * u ^ (1 / (Module.finrank ℚ K : ℝ)) :=
        mul_le_mul_of_nonneg_right (hC x hx x.property w).1 (by positivity)
      linarith
    rw [integral_sub hth_intbl hconst_intbl, weightedMellinKernel_def, hconst_int]
  rw [integral_congr_ae hinner_eq, integral_multHaar_cpow_smul]

private theorem weightedTheta_sub_const_eq_tsum_unitQuot
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (J : (Ideal (𝓞 K))⁰)
    {c : idealLattice K (FractionalIdeal.mk0 K J) → ℂ} {B : ℝ}
    (hc_bdd : ∀ x, ‖c x‖ ≤ B)
    (hc_unit : ∀ (u : (𝓞 K)ˣ) (x : idealLattice K (FractionalIdeal.mk0 K J)),
      c (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x) *
        archChar p m v (u • (x : mixedSpace K)) =
      c x * archChar p m v (x : mixedSpace K))
    (s : ℂ) {y : realSpace K} (hy : ∀ w, 0 < y w) :
    (weightedLatticeTheta p m v (idealLattice K (FractionalIdeal.mk0 K J)) c y -
        weightedLatticeThetaConst p m v (idealLattice K (FractionalIdeal.mk0 K J)) c y) *
        (archNorm y : ℂ) ^ (s / 2) =
      ∑' p' : ArchUnitQuot K × idealSet K J,
        c ⟨p'.2.val, p'.2.property.2⟩ * (archWeight p m v (p'.1 • y) *
          archGaussianHarmonic p m (p'.1 • y) p'.2.val * (archNorm (p'.1 • y) : ℂ) ^ (s / 2)) := by
  have hterm_unit (u : (𝓞 K)ˣ) (a : idealSet K J) :
      c ⟨u • a.val, unit_smul_mem_idealLattice J u a.property.2⟩ *
          (archWeight p m v y * archGaussianHarmonic p m y (u • a.val)) =
        c ⟨a.val, a.property.2⟩ *
          (archWeight p m v (unitScale u y) * archGaussianHarmonic p m (unitScale u y) a.val) := by
    have ha_norm : mixedEmbedding.norm a.val ≠ 0 :=
        (fundamentalCone.norm_pos_of_mem a.property.1).ne'
    have hchar_a : archChar p m v a.val ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_archChar p m v ha_norm]; exact one_ne_zero
    have hu_norm : mixedEmbedding.norm (mixedEmbedding K (u : K)) ≠ 0 := by
      rw [mixedEmbedding.norm_unit]; exact one_ne_zero
    have hchar_u : archChar p m v (mixedEmbedding K (u : K)) ≠ 0 := by
      rw [← norm_ne_zero_iff, norm_archChar p m v hu_norm]; exact one_ne_zero
    have hc_rel : c ⟨u • a.val, unit_smul_mem_idealLattice J u a.property.2⟩ *
        archChar p m v (mixedEmbedding K (u : K)) = c ⟨a.val, a.property.2⟩ := by
      have h1 := hc_unit u ⟨a.val, a.property.2⟩
      have heq : (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) ⟨a.val, a.property.2⟩) =
          ⟨u • a.val, unit_smul_mem_idealLattice J u a.property.2⟩ :=
        Subtype.ext (Units.unitSMulIdealLatticeEquiv_apply u _ _)
      have hchar_mul : archChar p m v (u • a.val) =
          archChar p m v (mixedEmbedding K (u : K)) * archChar p m v a.val := by
        rw [unitSMul_smul, archChar_mul]
      rw [heq] at h1
      change c ⟨u • a.val, unit_smul_mem_idealLattice J u a.property.2⟩ * archChar p m v
          (u • a.val) =
        c ⟨a.val, a.property.2⟩ * archChar p m v a.val at h1
      rw [hchar_mul] at h1
      apply mul_right_cancel₀ hchar_a
      linear_combination h1
    rw [archWeight_unitScale_mul_archGaussianHarmonic p m v u hy a.val, ← hc_rel]
    field_simp [hchar_u]
  rw [weightedLatticeTheta_sub_const p m v (idealLattice K (FractionalIdeal.mk0 K J)) hc_bdd hy,
    ← tsum_mul_right, ← (idealSetUnitEquiv J).tsum_eq]
  refine tsum_congr fun ⟨q, a⟩ ↦ ?_
  change c ⟨q.out • a.val, unit_smul_mem_idealLattice J q.out a.property.2⟩ *
      (archWeight p m v y * archGaussianHarmonic p m y (q.out • a.val)) *
      (archNorm y : ℂ) ^ (s / 2) =
    c ⟨a.val, a.property.2⟩ * (archWeight p m v (unitScale q.out y) *
      archGaussianHarmonic p m (unitScale q.out y) a.val *
      (archNorm (unitScale q.out y) : ℂ) ^ (s / 2))
  rw [hterm_unit q.out a, archNorm_unitScale]
  ring

private theorem integral_cone_weightedTheta_eq_rhs
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (J : (Ideal (𝓞 K))⁰)
    {c : idealLattice K (FractionalIdeal.mk0 K J) → ℂ} {B : ℝ} (hB0 : 0 ≤ B)
    (hc_bdd : ∀ x, ‖c x‖ ≤ B)
    (hc_unit : ∀ (u : (𝓞 K)ˣ) (x : idealLattice K (FractionalIdeal.mk0 K J)),
      c (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x) *
        archChar p m v (u • (x : mixedSpace K)) =
      c x * archChar p m v (x : mixedSpace K))
    {s : ℂ} (hs : 1 < s.re) :
    (IntegrableOn (fun y ↦
        (weightedLatticeTheta p m v (idealLattice K (FractionalIdeal.mk0 K J)) c y -
          weightedLatticeThetaConst p m v (idealLattice K (FractionalIdeal.mk0 K J)) c y) *
          (archNorm y : ℂ) ^ (s / 2))
        {y : realSpace K | (∀ w, 0 < y w) ∧ surfacePart y ∈ D} (archHaar K)) ∧
      (∫ y in {y : realSpace K | (∀ w, 0 < y w) ∧ surfacePart y ∈ D},
          (weightedLatticeTheta p m v (idealLattice K (FractionalIdeal.mk0 K J)) c y -
            weightedLatticeThetaConst p m v (idealLattice K (FractionalIdeal.mk0 K J)) c y) *
            (archNorm y : ℂ) ^ (s / 2) ∂archHaar K =
        heckeGammaFactor p m v s *
          ∑' a : idealSet K J,
            c ⟨a.val, a.property.2⟩ * archChar p m v a.val * (mixedEmbedding.norm a.val : ℂ) ^
                (-s)) := by
  set C_D : Set (realSpace K) := {y : realSpace K | (∀ w, 0 < y w) ∧ surfacePart y ∈ D}
  have hFD := isFundamentalDomain_archHaar hD
  have hs0 : 0 < s.re := lt_trans zero_lt_one hs
  set F : ArchUnitQuot K × idealSet K J → realSpace K → ℂ := fun p' y ↦
    c ⟨p'.2.val, p'.2.property.2⟩ * (archWeight p m v (p'.1 • y) *
      archGaussianHarmonic p m (p'.1 • y) p'.2.val * (archNorm (p'.1 • y) : ℂ) ^ (s / 2))
  have hF_meas (p' : ArchUnitQuot K × idealSet K J) :
      AEStronglyMeasurable (F p') ((archHaar K).restrict C_D) := by
    have ha_norm : mixedEmbedding.norm p'.2.val ≠ 0 :=
        (fundamentalCone.norm_pos_of_mem p'.2.property.1).ne'
    have hint_a := integrable_archWeight_mul_archGaussianHarmonic p m v ha_norm hs0
    have hmp : MeasurePreserving (fun y : realSpace K ↦ p'.1 • y) (archHaar K) (archHaar K) :=
      measurePreserving_smul p'.1 (archHaar K)
    exact ((hint_a.aestronglyMeasurable.comp_quasiMeasurePreserving
      hmp.quasiMeasurePreserving).const_mul (c ⟨p'.2.val, p'.2.property.2⟩)).mono_measure
      Measure.restrict_le_self
  have hTonelli : (∑' p' : ArchUnitQuot K × idealSet K J,
      ∫⁻ y in C_D, ‖F p' y‖ₑ ∂archHaar K) ≠ ∞ :=
    tonelli_weightedMellin_ne_top p m v hD J hB0 hc_bdd hs
  have hae_G : (fun y ↦
        (weightedLatticeTheta p m v (idealLattice K (FractionalIdeal.mk0 K J)) c y -
          weightedLatticeThetaConst p m v (idealLattice K (FractionalIdeal.mk0 K J)) c y) *
          (archNorm y : ℂ) ^ (s / 2)) =ᵐ[(archHaar K).restrict C_D]
      fun y ↦ ∑' p' : ArchUnitQuot K × idealSet K J, F p' y := by
    filter_upwards [ae_restrict_of_ae ae_archHaar_pos] with y hy
    exact weightedTheta_sub_const_eq_tsum_unitQuot p m v J hc_bdd hc_unit s hy
  have hG_int_CD : IntegrableOn (fun y ↦
        (weightedLatticeTheta p m v (idealLattice K (FractionalIdeal.mk0 K J)) c y -
          weightedLatticeThetaConst p m v (idealLattice K (FractionalIdeal.mk0 K J)) c y) *
          (archNorm y : ℂ) ^ (s / 2)) C_D (archHaar K) := by
    refine Integrable.congr ?_ hae_G.symm
    refine ⟨AEStronglyMeasurable.tsum hF_meas, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun y ↦ eNorm_tsum_le_tsum_eNorm) ?_
    rw [lintegral_tsum fun p' ↦ (hF_meas p').eNorm]
    exact lt_top_iff_ne_top.mpr hTonelli
  refine ⟨hG_int_CD, ?_⟩
  rw [integral_congr_ae hae_G, integral_tsum hF_meas hTonelli]
  have hSumInt : Summable fun p' : ArchUnitQuot K × idealSet K J ↦
      ∫ y in C_D, F p' y ∂archHaar K := by
    refine Summable.of_norm ?_
    have hsum_nn : Summable fun p' : ArchUnitQuot K × idealSet K J ↦
        ‖∫ y in C_D, F p' y ∂archHaar K‖₊ := by
      refine ENNReal.tsum_coe_ne_top_iff_summable.mp
        (ne_top_of_le_ne_top hTonelli (tsum_le_tsum fun p' ↦ ?_))
      rw [← eNorm_eq_nnNorm]
      exact eNorm_integral_le_lintegral_eNorm _
    exact NNReal.summable_coe.mpr hsum_nn
  have hSumInt_swap : Summable (Function.uncurry fun (a : idealSet K J) (q : ArchUnitQuot K) ↦
      ∫ y in C_D, F (q, a) y ∂archHaar K) :=
    ((Equiv.prodComm (idealSet K J) (ArchUnitQuot K)).summable_iff).mpr hSumInt
  rw [Summable.tsum_prod' hSumInt (fun q ↦ hSumInt.comp_injective
      (fun _ _ h ↦ by simpa using h)),
    Summable.tsum_comm hSumInt_swap, ← tsum_mul_left]
  refine tsum_congr fun a ↦ ?_
  have ha_norm : mixedEmbedding.norm a.val ≠ 0 := (fundamentalCone.norm_pos_of_mem a.property.1).ne'
  have hint_a := integrable_archWeight_mul_archGaussianHarmonic p m v ha_norm hs0
  have htsum_a : (∑' q : ArchUnitQuot K, ∫ y in C_D, F (q, a) y ∂archHaar K) =
      c ⟨a.val, a.property.2⟩ * ∫ y, archWeight p m v y * archGaussianHarmonic p m y a.val *
        (archNorm y : ℂ) ^ (s / 2) ∂archHaar K := by
    have h1 (q : ArchUnitQuot K) :
        (∫ y in C_D, F (q, a) y ∂archHaar K) =
          c ⟨a.val, a.property.2⟩ * ∫ y in C_D,
            archWeight p m v (q • y) * archGaussianHarmonic p m (q • y) a.val *
              (archNorm (q • y) : ℂ) ^ (s / 2) ∂archHaar K :=
      integral_const_mul (c ⟨a.val, a.property.2⟩) _
    rw [tsum_congr h1, tsum_mul_left]
    congr 1
    exact (hFD.integral_eq_tsum'' _ hint_a).symm
  rw [htsum_a, integral_archWeight_mul_archGaussianHarmonic p m v ha_norm hs0]
  ring

/-- **Unit-quotient unfolding of the Mellin transform** of
`weightedMellinKernel - weightedMellinConst` on an ideal lattice
`M = idealLattice K (FractionalIdeal.mk0 K J)` for `1 < Re s`. -/
theorem mellin_weightedMellinKernel_sub_const
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (J : (Ideal (𝓞 K))⁰)
    {c : idealLattice K (FractionalIdeal.mk0 K J) → ℂ} {B : ℝ} (hB0 : 0 ≤ B)
    (hc_bdd : ∀ x, ‖c x‖ ≤ B)
    (hc_unit : ∀ (u : (𝓞 K)ˣ) (x : idealLattice K (FractionalIdeal.mk0 K J)),
      c (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x) *
        archChar p m v (u • (x : mixedSpace K)) =
      c x * archChar p m v (x : mixedSpace K))
    {s : ℂ} (hs : 1 < s.re) :
    mellin (fun u ↦
        weightedMellinKernel p m v D (idealLattice K (FractionalIdeal.mk0 K J)) c u -
          weightedMellinConst p m v D (idealLattice K (FractionalIdeal.mk0 K J)) c) (s / 2) =
      heckeGammaFactor p m v s *
        ∑' a : idealSet K J,
          c ⟨a.val, a.property.2⟩ * archChar p m v a.val * (mixedEmbedding.norm a.val : ℂ) ^
              (-s) := by
  obtain ⟨hInt, hEq⟩ := integral_cone_weightedTheta_eq_rhs p m v hD J hB0 hc_bdd hc_unit hs
  rw [← integral_cone_weightedTheta_eq_mellin p m v hv hD
    (idealLattice K (FractionalIdeal.mk0 K J)) hB0 hc_bdd hInt, hEq]

end TauCeti.LFunctions
