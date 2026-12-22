/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LSeries.AbstractFuncEq
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.RayClassTheta
public import TauCeti.Analysis.Complex.GrowthOrder

import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.Analysis.SpecialFunctions.Pow.Complex
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.LFunctions.Theta.Surface.Invariance
import TauCeti.NumberTheory.LFunctions.Theta.Surface.Volume
import TauCeti.NumberTheory.LSeries.MellinGrowth
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice

/-!
# Hecke Mellin Kernel and `WeakFEPair` for Primitive Ray Class Characters

This module builds the summed Hecke Mellin kernel `rayClassKernel χ` of a primitive ray class
character `χ : PrimitiveRayClassCharacter K`, proves its continuity on `(0, ∞)`, stretched-
exponential decay at infinity, complex conjugation symmetry, and modular inversion formula with
the canonical unit-modulus root number `rayClassRootNumber χ`. It packages the rescaled kernel
into Mathlib's `WeakFEPair ℂ` (`rayClassFEPair χ`), establishing its reflection symmetry and
entire order-`1` growth bound `OrderLE (rayClassFEPair χ).Λ₀ 1`.

## Main definitions

* `TauCeti.LFunctions.rayClassKernel`: the summed Hecke Mellin kernel over ideal classes of `K`.
* `TauCeti.LFunctions.rayClassKernelConst`: its constant term at infinity.
* `TauCeti.LFunctions.rayClassFEPair`: the `WeakFEPair ℂ` encoding the completed L-function
  `Λ(s, χ)`.
-/

public noncomputable section

open Complex Filter MeasureTheory Set NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.Units
  TauCeti.GlobalNumberFields TauCeti.NumberField.mixedEmbedding
open scoped BigOperators ComplexConjugate Pointwise Real Topology nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Ideal-class representatives and partial Mellin kernels -/

private theorem exists_primeTo_classRep (𝔪 : Modulus K) (c : RayClassGroup (Modulus.one K)) :
    ∃ 𝔞 : integralIdealsPrimeTo 𝔪,
      idealClass (Modulus.one K) (integralIdealsPrimeToInclusion (Modulus.one_dvd 𝔪) 𝔞) = c⁻¹ := by
  obtain ⟨r, hr⟩ := classMap_surjective (Modulus.one_dvd 𝔪) c⁻¹
  obtain ⟨𝔞, rfl⟩ := idealClass_surjective 𝔪 r
  exact ⟨𝔞, by rwa [← classMap_idealClass (Modulus.one_dvd 𝔪) 𝔞]⟩

/-- Chosen integral ideal coprime to `𝔪` representing the inverse of an ideal class `c`. -/
def rayClassIdealRep (𝔪 : Modulus K) (c : RayClassGroup (Modulus.one K)) :
    integralIdealsPrimeTo 𝔪 :=
  (exists_primeTo_classRep 𝔪 c).choose

/-- The ideal class of `rayClassIdealRep 𝔪 c` is `c⁻¹`. -/
theorem rayClassIdealRep_spec (𝔪 : Modulus K) (c : RayClassGroup (Modulus.one K)) :
    idealClass (Modulus.one K)
      (integralIdealsPrimeToInclusion (Modulus.one_dvd 𝔪) (rayClassIdealRep 𝔪 c)) = c⁻¹ :=
  (exists_primeTo_classRep 𝔪 c).choose_spec

/-- Partial Mellin kernel for a primitive ray class character `χ`, unit fundamental domain `D`,
and prime-to-`χ.conductor` integral ideal `𝔞`. -/
def rayClassPartialKernel (χ : PrimitiveRayClassCharacter K) (D : Set (realSpace K))
    (𝔞 : integralIdealsPrimeTo χ.conductor) (u : ℝ) : ℂ :=
  ((2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ)) *
    ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
    ∫ x in Subtype.val ⁻¹' D,
      rayClassIdealTheta χ 𝔞 (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u))
        ∂surfaceHaar K

theorem rayClassPartialKernel_def (χ : PrimitiveRayClassCharacter K) (D : Set (realSpace K))
    (𝔞 : integralIdealsPrimeTo χ.conductor) (u : ℝ) :
    rayClassPartialKernel χ D 𝔞 u =
      ((2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ)) *
        ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
        ∫ x in Subtype.val ⁻¹' D,
          rayClassIdealTheta χ 𝔞 (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u))
            ∂surfaceHaar K := by rfl

/-- Constant term of `rayClassPartialKernel χ D 𝔞` as `u → ∞`. -/
def rayClassPartialKernelConst (χ : PrimitiveRayClassCharacter K) (D : Set (realSpace K))
    (𝔞 : integralIdealsPrimeTo χ.conductor) : ℂ :=
  ((2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ)) *
    ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
    (((surfaceHaar K (Subtype.val ⁻¹' D)).toReal : ℝ) : ℂ) *
    rayClassIdealThetaConst χ

theorem rayClassPartialKernelConst_def (χ : PrimitiveRayClassCharacter K) (D : Set (realSpace K))
    (𝔞 : integralIdealsPrimeTo χ.conductor) :
    rayClassPartialKernelConst χ D 𝔞 =
      ((2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ)) *
        ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
        (((surfaceHaar K (Subtype.val ⁻¹' D)).toReal : ℝ) : ℂ) *
        rayClassIdealThetaConst χ := by rfl

private theorem rayClassPartialKernel_eq_of_isUnitFundamentalDomain
    (χ : PrimitiveRayClassCharacter K) {D₁ D₂ : Set (realSpace K)}
    (hD₁ : IsUnitFundamentalDomain K D₁) (hD₂ : IsUnitFundamentalDomain K D₂)
    (𝔞 : integralIdealsPrimeTo χ.conductor) (u : ℝ) :
    rayClassPartialKernel χ D₁ 𝔞 u = rayClassPartialKernel χ D₂ 𝔞 u := by
  simp only [rayClassPartialKernel_def]; congr 1
  refine setIntegral_eq_of_isUnitFundamentalDomain hD₁ hD₂ fun v x ↦ ?_
  have hsc : surfaceScale (unitScale v (x : realSpace K)) (rayClassScaleConst χ 𝔞 * u) =
      unitScale v (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u)) := by
    ext w; simp [surfaceScale_apply, unitScale_apply]; ring
  rw [hsc, rayClassIdealTheta_unitScale]

private theorem continuousOn_rayClassPartialKernel (χ : PrimitiveRayClassCharacter K)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (𝔞 : integralIdealsPrimeTo χ.conductor) :
    ContinuousOn (rayClassPartialKernel χ D 𝔞) (Ioi 0) := by
  intro u₀ hu₀
  have hc_pos : 0 < rayClassScaleConst χ 𝔞 := rayClassScaleConst_pos χ 𝔞
  have hD_meas : MeasurableSet (Subtype.val ⁻¹' D : Set (normOneSurface K)) :=
    measurable_subtypeVal hD.measurableSet
  have hfin : IsFiniteMeasure ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) :=
    isFiniteMeasure_restrict.mpr (surfaceHaar_preimage_lt_top hD.isBounded).ne
  have hs₀ : 0 < rayClassScaleConst χ 𝔞 * (u₀ / 2) := mul_pos hc_pos (half_pos hu₀)
  obtain ⟨c, hc_pos', C, hC_nonneg, hbd⟩ :=
    exists_norm_rayClassIdealTheta_surfaceScale_sub_le χ 𝔞 hD.isBounded hD.subset hs₀
  have hcont_int : ContinuousAt
      (fun u : ℝ ↦ ∫ x in Subtype.val ⁻¹' D,
        rayClassIdealTheta χ 𝔞 (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u))
          ∂surfaceHaar K) u₀ := by
    refine continuousAt_of_dominated
      (bound := fun _ : normOneSurface K ↦ ‖rayClassIdealThetaConst χ‖ + C) ?_ ?_ ?_ ?_
    · filter_upwards [Ioi_mem_nhds (half_lt_self hu₀)] with u hu
      have hcu : 0 < rayClassScaleConst χ 𝔞 * u := mul_pos hc_pos ((half_pos hu₀).trans hu)
      have hcont_x : Continuous fun x : normOneSurface K ↦
          rayClassIdealTheta χ 𝔞 (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u)) :=
        continuous_iff_continuousAt.mpr fun x ↦
          ContinuousAt.comp (g := rayClassIdealTheta χ 𝔞)
            (continuousAt_rayClassIdealTheta χ 𝔞
              (surfaceScale_pos (mem_normOneSurface.mp x.property).1 hcu))
            ((continuous_surfaceScale.comp
              (continuous_subtypeVal.prodMk continuous_const)).continuousAt)
      exact hcont_x.aestronglyMeasurable
    · filter_upwards [Ioi_mem_nhds (half_lt_self hu₀)] with u hu
      refine (ae_restrict_iff' hD_meas).mpr (Eventually.of_forall fun x hx ↦ ?_)
      have hle : rayClassScaleConst χ 𝔞 * (u₀ / 2) ≤ rayClassScaleConst χ 𝔞 * u :=
        mul_le_mul_of_nonneg_left (le_of_lt hu) hc_pos.le
      have hsub := hbd x.val hx (rayClassScaleConst χ 𝔞 * u) hle
      have hexp :
          Real.exp (-c * (rayClassScaleConst χ 𝔞 * u) ^ (Module.finrank ℚ K : ℝ)⁻¹) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc_pos'.le)
          (Real.rpow_nonneg (mul_pos hc_pos ((half_pos hu₀).trans hu)).le _))
      have hnorm_sub : ‖rayClassIdealTheta χ 𝔞
            (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u)) -
          rayClassIdealThetaConst χ‖ ≤ C :=
        hsub.trans (by simpa using mul_le_mul_of_nonneg_left hexp hC_nonneg)
      calc ‖rayClassIdealTheta χ 𝔞
              (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u))‖
          = ‖rayClassIdealThetaConst χ +
              (rayClassIdealTheta χ 𝔞
                (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u)) -
                rayClassIdealThetaConst χ)‖ := by ring_nf
        _ ≤ ‖rayClassIdealThetaConst χ‖ +
              ‖rayClassIdealTheta χ 𝔞
                (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u)) -
                rayClassIdealThetaConst χ‖ := norm_add_le _ _
        _ ≤ ‖rayClassIdealThetaConst χ‖ + C := add_le_add_right hnorm_sub _
    · exact integrable_const _
    · refine Eventually.of_forall fun x ↦ ?_
      have hcu₀ : 0 < rayClassScaleConst χ 𝔞 * u₀ := mul_pos hc_pos hu₀
      exact ContinuousAt.comp (g := rayClassIdealTheta χ 𝔞)
        (continuousAt_rayClassIdealTheta χ 𝔞
          (surfaceScale_pos (mem_normOneSurface.mp x.property).1 hcu₀))
        ((continuous_surfaceScale.comp
          (continuous_const.prodMk (continuous_const.mul continuous_id))).continuousAt)
  exact (continuousAt_const.mul hcont_int).continuousWithinAt

private theorem exists_norm_rayClassPartialKernel_sub_le (χ : PrimitiveRayClassCharacter K)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (𝔞 : integralIdealsPrimeTo χ.conductor) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ c > 0, ∃ C ≥ 0, ∀ u : ℝ, s₀ ≤ u →
      ‖rayClassPartialKernel χ D 𝔞 u - rayClassPartialKernelConst χ D 𝔞‖ ≤
        C * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
  have hc_pos : 0 < rayClassScaleConst χ 𝔞 := rayClassScaleConst_pos χ 𝔞
  obtain ⟨c₁, hc₁, C₁, hC₁, hbd⟩ := exists_norm_rayClassIdealTheta_surfaceScale_sub_le χ 𝔞
    hD.isBounded hD.subset (mul_pos hc_pos hs₀)
  have hD_meas : MeasurableSet (Subtype.val ⁻¹' D : Set (normOneSurface K)) :=
    measurable_subtypeVal hD.measurableSet
  have hfin_lt : surfaceHaar K (Subtype.val ⁻¹' D) < ⊤ := surfaceHaar_preimage_lt_top hD.isBounded
  have hfin : IsFiniteMeasure ((surfaceHaar K).restrict (Subtype.val ⁻¹' D)) :=
    isFiniteMeasure_restrict.mpr hfin_lt.ne
  let c : ℝ := c₁ * (rayClassScaleConst χ 𝔞) ^ (Module.finrank ℚ K : ℝ)⁻¹
  let A : ℝ := ‖((2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ)) *
    ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹‖
  let V : ℝ := (surfaceHaar K (Subtype.val ⁻¹' D)).toReal
  refine ⟨c, mul_pos hc₁ (Real.rpow_pos_of_pos hc_pos _), A * (V * C₁),
    mul_nonneg (norm_nonneg _) (mul_nonneg ENNReal.toReal_nonneg hC₁), fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := lt_of_lt_of_le hs₀ hu
  have hcu : rayClassScaleConst χ 𝔞 * s₀ ≤ rayClassScaleConst χ 𝔞 * u :=
    mul_le_mul_of_nonneg_left hu hc_pos.le
  have hcu_pos : 0 < rayClassScaleConst χ 𝔞 * u := mul_pos hc_pos hu_pos
  have hcont_x : Continuous fun x : normOneSurface K ↦
      rayClassIdealTheta χ 𝔞 (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      ContinuousAt.comp (g := rayClassIdealTheta χ 𝔞)
        (continuousAt_rayClassIdealTheta χ 𝔞
          (surfaceScale_pos (mem_normOneSurface.mp x.property).1 hcu_pos))
        ((continuous_surfaceScale.comp
          (continuous_subtypeVal.prodMk continuous_const)).continuousAt)
  have hint_th : IntegrableOn (fun x : normOneSurface K ↦
      rayClassIdealTheta χ 𝔞 (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u)))
      (Subtype.val ⁻¹' D) (surfaceHaar K) := by
    refine Integrable.of_bound hcont_x.aestronglyMeasurable (‖rayClassIdealThetaConst χ‖ + C₁) ?_
    refine (ae_restrict_iff' hD_meas).mpr (Eventually.of_forall fun x hx ↦ ?_)
    have hsub := hbd x.val hx (rayClassScaleConst χ 𝔞 * u) hcu
    have hexp :
        Real.exp (-c₁ * (rayClassScaleConst χ 𝔞 * u) ^ (Module.finrank ℚ K : ℝ)⁻¹) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc₁.le)
        (Real.rpow_nonneg hcu_pos.le _))
    have h1 : ‖rayClassIdealTheta χ 𝔞
          (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u)) -
        rayClassIdealThetaConst χ‖ ≤ C₁ :=
      hsub.trans (by simpa using mul_le_mul_of_nonneg_left hexp hC₁)
    calc ‖rayClassIdealTheta χ 𝔞
            (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u))‖
        = ‖rayClassIdealThetaConst χ +
            (rayClassIdealTheta χ 𝔞
              (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u)) -
              rayClassIdealThetaConst χ)‖ := by ring_nf
      _ ≤ ‖rayClassIdealThetaConst χ‖ + C₁ := (norm_add_le _ _).trans (add_le_add_right h1 _)
  have hconst_eq : rayClassPartialKernelConst χ D 𝔞 =
      ((2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ)) *
        ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
        ∫ _ in Subtype.val ⁻¹' D, rayClassIdealThetaConst χ ∂surfaceHaar K := by
    rw [setIntegral_const, Measure.real, Complex.real_smul, rayClassPartialKernelConst_def,
      mul_assoc]
  rw [rayClassPartialKernel_def, hconst_eq, ← mul_sub,
    ← integral_sub hint_th (integrable_const _), norm_mul]
  have hpow_split : -c₁ * (rayClassScaleConst χ 𝔞 * u) ^ (Module.finrank ℚ K : ℝ)⁻¹ =
      -c * u ^ (Module.finrank ℚ K : ℝ)⁻¹ := by
    rw [Real.mul_rpow hc_pos.le hu_pos.le]; dsimp only [c]; ring
  have hint_le : ‖∫ x in Subtype.val ⁻¹' D,
      (rayClassIdealTheta χ 𝔞 (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u)) -
        rayClassIdealThetaConst χ) ∂surfaceHaar K‖ ≤
      V * (C₁ * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) := by
    calc _ ≤ ∫ x in Subtype.val ⁻¹' D,
          ‖rayClassIdealTheta χ 𝔞 (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u)) -
            rayClassIdealThetaConst χ‖ ∂surfaceHaar K := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Subtype.val ⁻¹' D,
          C₁ * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) ∂surfaceHaar K := by
          refine setIntegral_mono_on (hint_th.sub (integrable_const _)).norm
            (integrable_const _) hD_meas fun x hx ↦ ?_
          simpa only [hpow_split] using hbd x.val hx (rayClassScaleConst χ 𝔞 * u) hcu
      _ = V * (C₁ * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹)) := by
          rw [setIntegral_const, Measure.real, smul_eq_mul]
  calc A * _ ≤ A * (V * (C₁ * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹))) :=
        mul_le_mul_of_nonneg_left hint_le (norm_nonneg _)
    _ = A * (V * C₁) * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by ring

/-! ### 2. Summed kernel, decay, conjugation symmetry, and modular inversion -/

/-- Summed Hecke Mellin kernel of a primitive ray class character `χ`. -/
def rayClassKernel (χ : PrimitiveRayClassCharacter K) (u : ℝ) : ℂ :=
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  ∑ c : RayClassGroup (Modulus.one K),
    rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor c) u

theorem rayClassKernel_def (χ : PrimitiveRayClassCharacter K) (u : ℝ) :
    let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
    rayClassKernel χ u =
      ∑ c : RayClassGroup (Modulus.one K),
        rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor c) u := by
  rfl

/-- Constant term of `rayClassKernel χ` at infinity (`0` for nontrivial `χ`, and the class-number
residue constant for `χ = 1`). -/
def rayClassKernelConst (χ : PrimitiveRayClassCharacter K) : ℂ :=
  if χ = 1 then
    ((2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) * (regulator K : ℂ) *
      (Nat.card (RayClassGroup (Modulus.one K)) : ℂ) / (torsionOrder K : ℂ))
  else 0

theorem rayClassKernelConst_def (χ : PrimitiveRayClassCharacter K) :
    rayClassKernelConst χ =
      if χ = 1 then
        ((2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) * (regulator K : ℂ) *
          (Nat.card (RayClassGroup (Modulus.one K)) : ℂ) / (torsionOrder K : ℂ))
      else 0 := by rfl

@[simp]
theorem rayClassKernelConst_of_ne_one {χ : PrimitiveRayClassCharacter K} (hχ : χ ≠ 1) :
    rayClassKernelConst χ = 0 := by
  rw [rayClassKernelConst_def]; simp [hχ]

theorem rayClassKernelConst_one_ne_zero :
    rayClassKernelConst (1 : PrimitiveRayClassCharacter K) ≠ 0 := by
  rw [rayClassKernelConst_def]; simp only [↓reduceIte]
  have h2 : (2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hR : (regulator K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (regulator_pos K).ne'
  have hh : (Nat.card (RayClassGroup (Modulus.one K)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hw : (torsionOrder K : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (torsionOrder_ne_zero K)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h2 hR) hh) hw

/-- The sum of partial constant terms over ideal classes equals `rayClassKernelConst χ`. -/
theorem sum_rayClassPartialKernelConst_eq (χ : PrimitiveRayClassCharacter K) :
    let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
    ∑ c : RayClassGroup (Modulus.one K),
      rayClassPartialKernelConst χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor c) =
      rayClassKernelConst χ := by
  intro _
  have hvol_nonneg :
      0 ≤ (2 : ℝ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) * regulator K /
        (2 : ℝ) ^ nrComplexPlaces K :=
    div_nonneg (mul_nonneg (pow_nonneg zero_le_two _) (regulator_pos K).le)
      (pow_nonneg zero_le_two _)
  have hvol : (surfaceHaar K (Subtype.val ⁻¹' unitFundamentalDomain K)).toReal =
      (2 : ℝ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) * regulator K /
        (2 : ℝ) ^ nrComplexPlaces K := by
    rw [surfaceHaar_of_isUnitFundamentalDomain isUnitFundamentalDomain_unitFundamentalDomain,
      ENNReal.toReal_ofReal hvol_nonneg]
  have h2_ne : ((2 : ℂ) ^ nrComplexPlaces K) ≠ 0 := pow_ne_zero _ two_ne_zero
  by_cases hcond : χ.conductor.infinitePart = ∅ ∧ χ.conductor.finitePart = ⊤
  · have hmod : χ.conductor = Modulus.one K := by
      ext <;> simp [hcond.1, hcond.2]
    simp only [rayClassPartialKernelConst_def, rayClassIdealThetaConst_def, hcond, and_self,
      ↓reduceIte, mul_one, hvol]
    have hcoeff : ∀ c : RayClassGroup (Modulus.one K),
        ((2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ)) *
          ((χ.character.onIdeals (rayClassIdealRep χ.conductor c) : ℂˣ) : ℂ)⁻¹ *
          ((((2 : ℝ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) * regulator K /
            (2 : ℝ) ^ nrComplexPlaces K : ℝ) : ℂ)) =
        (((2 : ℂ) ^ (nrRealPlaces K + nrComplexPlaces K - 1) * (regulator K : ℂ) /
          (torsionOrder K : ℂ)) *
          ((χ.character.onIdeals (rayClassIdealRep χ.conductor c) : ℂˣ) : ℂ)⁻¹) := fun c ↦ by
      push_cast; field_simp
    simp_rw [hcoeff, ← Finset.mul_sum]
    by_cases h1 : χ = 1
    · subst h1
      have hterm : ∀ c : RayClassGroup (Modulus.one K),
          (((1 : PrimitiveRayClassCharacter K).character.onIdeals
            (rayClassIdealRep (1 : PrimitiveRayClassCharacter K).conductor c) : ℂˣ) : ℂ)⁻¹ = 1 :=
        fun c ↦ by simp [RayClassCharacter.onIdeals_apply]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← Nat.card_eq_fintype_card (α := RayClassGroup (Modulus.one K)), rayClassKernelConst_def]
      simp only [↓reduceIte]; ring
    · rw [rayClassKernelConst_of_ne_one h1]
      have hdvd1 : χ.conductor ∣ Modulus.one K := hmod ▸ Modulus.dvd_refl _
      have hdvd2 : Modulus.one K ∣ χ.conductor := Modulus.one_dvd χ.conductor
      let ψ : RayClassCharacter (Modulus.one K) :=
        χ.character.comp (classMap hdvd1)
      have hψ_ne : ψ ≠ 1 := by
        intro hψ1
        apply h1
        refine PrimitiveRayClassCharacter.eq_of_induced_eq hdvd1 (Modulus.dvd_refl _) ?_
        apply MonoidHom.ext; intro r
        simpa [ψ, RayClassCharacter.induced_apply, classMap_refl] using
          congrFun (congrArg DFunLike.coe hψ1) r
      have hsum_zero : ∑ c : RayClassGroup (Modulus.one K),
          ((χ.character.onIdeals (rayClassIdealRep χ.conductor c) : ℂˣ) : ℂ)⁻¹ = 0 := by
        have hrew : ∀ c : RayClassGroup (Modulus.one K),
            ((χ.character.onIdeals (rayClassIdealRep χ.conductor c) : ℂˣ) : ℂ)⁻¹ =
              ((ψ c : ℂˣ) : ℂ) := fun c ↦ by
          have hc := rayClassIdealRep_spec χ.conductor c
          rw [RayClassCharacter.onIdeals_apply]
          have hcm : classMap hdvd1 c⁻¹ =
              idealClass χ.conductor (rayClassIdealRep χ.conductor c) := by
            rw [← hc, ← classMap_idealClass hdvd2,
              ← MonoidHom.comp_apply, classMap_comp_classMap, classMap_refl, MonoidHom.id_apply]
          have hval : ψ c⁻¹ =
              χ.character (idealClass χ.conductor (rayClassIdealRep χ.conductor c)) := by
            simp [ψ, hcm]
          rw [← hval, map_inv, Units.val_inv_eq_inv_val, inv_inv]
        simp_rw [hrew]
        obtain ⟨g, hg⟩ : ∃ g : RayClassGroup (Modulus.one K), ((ψ g : ℂˣ) : ℂ) ≠ 1 := by
          by_contra hall; push Not at hall
          exact hψ_ne (MonoidHom.ext fun g ↦ Units.ext (hall g))
        have hshift : ((ψ g : ℂˣ) : ℂ) *
              ∑ c : RayClassGroup (Modulus.one K), ((ψ c : ℂˣ) : ℂ) =
            ∑ c : RayClassGroup (Modulus.one K), ((ψ c : ℂˣ) : ℂ) := by
          rw [Finset.mul_sum]
          refine Fintype.sum_equiv (Equiv.mulLeft g) _ _ fun c ↦ ?_
          simp [map_mul]
        have hmul0 : (((ψ g : ℂˣ) : ℂ) - 1) *
            ∑ c : RayClassGroup (Modulus.one K), ((ψ c : ℂˣ) : ℂ) = 0 := by
          linear_combination hshift
        exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hg)
      rw [hsum_zero, mul_zero]
  · have hne1 : χ ≠ 1 := by rintro rfl; exact hcond ⟨by simp, by simp⟩
    simp [rayClassPartialKernelConst_def, rayClassIdealThetaConst_def, hcond,
      rayClassKernelConst_of_ne_one hne1]

private theorem continuousOn_rayClassKernel (χ : PrimitiveRayClassCharacter K) :
    ContinuousOn (rayClassKernel χ) (Ioi 0) := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  have hsum : ∀ s : Finset (RayClassGroup (Modulus.one K)),
      ContinuousOn (fun u ↦ ∑ c ∈ s,
        rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor c) u)
        (Ioi 0) := by
    intro s
    refine Finset.induction_on s continuousOn_const fun c s hc ih ↦ ?_
    exact ((continuousOn_rayClassPartialKernel χ isUnitFundamentalDomain_unitFundamentalDomain
      (rayClassIdealRep χ.conductor c)).add ih).congr fun u _ ↦ by
      dsimp only [Pi.add_apply]; rw [Finset.sum_insert hc]
  exact hsum Finset.univ

private theorem exists_norm_rayClassKernel_sub_le (χ : PrimitiveRayClassCharacter K)
    {s₀ : ℝ} (hs₀ : 0 < s₀) :
    ∃ c > 0, ∃ C ≥ 0, ∀ u : ℝ, s₀ ≤ u →
      ‖rayClassKernel χ u - rayClassKernelConst χ‖ ≤
        C * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  have hpart : ∀ g : RayClassGroup (Modulus.one K), ∃ c > 0, ∃ C ≥ 0, ∀ u : ℝ, s₀ ≤ u →
      ‖rayClassPartialKernel χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor g) u -
        rayClassPartialKernelConst χ (unitFundamentalDomain K) (rayClassIdealRep χ.conductor g)‖ ≤
        C * Real.exp (-c * u ^ (Module.finrank ℚ K : ℝ)⁻¹) := fun g ↦
    exists_norm_rayClassPartialKernel_sub_le χ isUnitFundamentalDomain_unitFundamentalDomain
      (rayClassIdealRep χ.conductor g) hs₀
  choose cg hcg Cg hCg hbd using hpart
  have hne : (Finset.univ : Finset (RayClassGroup (Modulus.one K))).Nonempty :=
    ⟨1, Finset.mem_univ _⟩
  let c₀ : ℝ := Finset.univ.inf' hne cg
  have hc₀_pos : 0 < c₀ := (Finset.lt_inf'_iff hne).mpr fun g _ ↦ hcg g
  have hc₀_le (g : RayClassGroup (Modulus.one K)) : c₀ ≤ cg g :=
    Finset.inf'_le cg (Finset.mem_univ g)
  refine ⟨c₀, hc₀_pos, ∑ g : RayClassGroup (Modulus.one K), Cg g,
    Finset.sum_nonneg fun g _ ↦ hCg g, fun u hu ↦ ?_⟩
  have hu_pos : 0 < u := lt_of_lt_of_le hs₀ hu
  rw [rayClassKernel_def, ← sum_rayClassPartialKernelConst_eq χ, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun g _ ↦ ?_)
  have hexp : Real.exp (-cg g * u ^ (Module.finrank ℚ K : ℝ)⁻¹) ≤
      Real.exp (-c₀ * u ^ (Module.finrank ℚ K : ℝ)⁻¹) :=
    Real.exp_le_exp.mpr (by
      have h0 := Real.rpow_nonneg hu_pos.le (Module.finrank ℚ K : ℝ)⁻¹
      nlinarith [hc₀_le g])
  exact (hbd g u hu).trans (mul_le_mul_of_nonneg_left hexp (hCg g))

private theorem conj_rayClassKernel (χ : PrimitiveRayClassCharacter K) (u : ℝ) :
    starRingEnd ℂ (rayClassKernel χ u) = rayClassKernel χ⁻¹ u := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  rw [rayClassKernel_def, rayClassKernel_def, map_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have hch_inv :
      starRingEnd ℂ ((χ.character.onIdeals (rayClassIdealRep χ.conductor c) : ℂˣ) : ℂ)⁻¹ =
      ((χ⁻¹.character.onIdeals (rayClassIdealRep χ⁻¹.conductor c) : ℂˣ) : ℂ)⁻¹ := by
    have h1 := conj_rayClassChar_val χ.character
      (idealClass χ.conductor (rayClassIdealRep χ.conductor c))
    rw [map_inv₀, RayClassCharacter.onIdeals_apply, h1]
    change ((((χ.character (idealClass χ.conductor (rayClassIdealRep χ.conductor c)))⁻¹ : ℂˣ) :
      ℂ))⁻¹ = _
    rw [RayClassCharacter.onIdeals_apply, PrimitiveRayClassCharacter.character_inv]
    rfl
  simp only [rayClassPartialKernel_def, map_mul, map_div₀, map_pow, map_ofNat, map_natCast,
    ← integral_conj, hch_inv]
  congr 1
  refine setIntegral_congr_fun
    (measurable_subtypeVal isUnitFundamentalDomain_unitFundamentalDomain.measurableSet)
    fun x _ ↦ ?_
  have hsc_eq : rayClassScaleConst χ (rayClassIdealRep χ.conductor c) =
      rayClassScaleConst χ⁻¹ (rayClassIdealRep χ⁻¹.conductor c) := by
    rw [rayClassScaleConst_def, rayClassScaleConst_def]; rfl
  rw [conj_rayClassIdealTheta, hsc_eq]; rfl

private theorem inv_eq_one_iff_primitive (χ : PrimitiveRayClassCharacter K) :
    χ⁻¹ = 1 ↔ χ = 1 := by
  constructor
  · intro h
    calc χ = (χ⁻¹)⁻¹ := (inv_inv χ).symm
      _ = 1⁻¹ := by rw [h]
      _ = 1 := PrimitiveRayClassCharacter.inv_one
  · rintro rfl
    exact PrimitiveRayClassCharacter.inv_one

private theorem conj_rayClassKernelConst (χ : PrimitiveRayClassCharacter K) :
    starRingEnd ℂ (rayClassKernelConst χ) = rayClassKernelConst χ⁻¹ := by
  by_cases h1 : χ = 1
  · subst h1
    have h1' : (1 : PrimitiveRayClassCharacter K)⁻¹ = 1 :=
      (inv_eq_one_iff_primitive (1 : PrimitiveRayClassCharacter K)).mpr rfl
    rw [h1', rayClassKernelConst_def]
    simp [map_div₀, map_mul, map_pow, map_ofNat]
  · have h1' : χ⁻¹ ≠ 1 := mt (inv_eq_one_iff_primitive χ).mp h1
    rw [rayClassKernelConst_of_ne_one h1, rayClassKernelConst_of_ne_one h1', map_zero]

private theorem rayClassKernel_inv (χ : PrimitiveRayClassCharacter K) {u : ℝ} (hu : 0 < u) :
    rayClassKernel χ (1 / u) =
      rayClassRootNumber χ * (Real.sqrt u : ℂ) * rayClassKernel χ⁻¹ u := by
  let _ : Fintype (RayClassGroup (Modulus.one K)) := Fintype.ofFinite _
  let 𝔣 := χ.conductor.finitePart
  let D := unitFundamentalDomain K
  have hD : IsUnitFundamentalDomain K D := isUnitFundamentalDomain_unitFundamentalDomain
  let h𝔣𝔇 : 𝔣 * differentIdeal ℤ (𝓞 K) ≠ ⊥ :=
    mul_ne_zero χ.conductor.finitePart_ne_bot (differentIdeal_ne_bot (A := ℤ) (B := 𝓞 K))
  let c_fD : RayClassGroup (Modulus.one K) :=
    idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm
      ⟨𝔣 * differentIdeal ℤ (𝓞 K), mem_nonZeroDivisors_of_ne_zero h𝔣𝔇⟩)
  let eC : RayClassGroup (Modulus.one K) ≃ RayClassGroup (Modulus.one K) :=
    (Equiv.inv _).trans (Equiv.mulRight c_fD)
  have hterm (c : RayClassGroup (Modulus.one K)) :
      rayClassPartialKernel χ D (rayClassIdealRep χ.conductor c) (1 / u) =
        rayClassRootNumber χ * (Real.sqrt u : ℂ) *
          rayClassPartialKernel χ⁻¹ D (rayClassIdealRep χ⁻¹.conductor (eC c)) u := by
    let 𝔞 := rayClassIdealRep χ.conductor c
    let 𝔞' : integralIdealsPrimeTo χ.conductor := rayClassIdealRep χ.conductor (eC c)
    have hprod_nz : (𝔞 : Ideal (𝓞 K)) * (𝔞' : Ideal (𝓞 K)) * (𝔣 * differentIdeal ℤ (𝓞 K)) ∈
        (Ideal (𝓞 K))⁰ :=
      mem_nonZeroDivisors_of_ne_zero (mul_ne_zero
        (mul_ne_zero (Modulus.isCoprimeTo_iff_sup_eq_top.mp
          (Modulus.mem_integralIdealsPrimeTo.mp 𝔞.property)).1
          (Modulus.isCoprimeTo_iff_sup_eq_top.mp
            (Modulus.mem_integralIdealsPrimeTo.mp 𝔞'.property)).1) h𝔣𝔇)
    have hprod_one :
        idealClass (Modulus.one K) (integralIdealsPrimeToOneEquiv.symm ⟨_, hprod_nz⟩) = 1 := by
      have h1 : idealClass (Modulus.one K)
          (integralIdealsPrimeToInclusion (Modulus.one_dvd χ.conductor) 𝔞) = c⁻¹ :=
        rayClassIdealRep_spec χ.conductor c
      have h2 : idealClass (Modulus.one K)
          (integralIdealsPrimeToInclusion (Modulus.one_dvd χ.conductor) 𝔞') = (eC c)⁻¹ :=
        rayClassIdealRep_spec χ.conductor (eC c)
      have heq : integralIdealsPrimeToOneEquiv.symm ⟨_, hprod_nz⟩ =
          integralIdealsPrimeToInclusion (Modulus.one_dvd χ.conductor) 𝔞 *
          integralIdealsPrimeToInclusion (Modulus.one_dvd χ.conductor) 𝔞' *
          integralIdealsPrimeToOneEquiv.symm
            ⟨𝔣 * differentIdeal ℤ (𝓞 K), mem_nonZeroDivisors_of_ne_zero h𝔣𝔇⟩ := by
        apply Subtype.ext; simp [Submonoid.coe_mul]
      rw [heq, map_mul, map_mul, h1, h2]
      change c⁻¹ * (c⁻¹ * c_fD)⁻¹ * c_fD = 1
      rw [mul_inv, inv_inv, ← mul_assoc, inv_mul_cancel, one_mul, inv_mul_cancel]
    have hprinc : Submodule.IsPrincipal
        ((𝔞 : Ideal (𝓞 K)) * (𝔞' : Ideal (𝓞 K)) * (𝔣 * differentIdeal ℤ (𝓞 K))) := by
      simpa only [integralIdealsPrimeToOneEquiv_symm_apply_coe] using
        (idealClass_one_eq_one_iff_isPrincipal
          (integralIdealsPrimeToOneEquiv.symm ⟨_, hprod_nz⟩)).mp hprod_one
    obtain ⟨d, hd⟩ := hprinc
    have hd_ne : d ≠ 0 := by
      rintro rfl
      exact nonZeroDivisors.ne_zero hprod_nz (by simpa [Submodule.span_singleton_eq_bot] using hd)
    have hdK : algebraMap (𝓞 K) K d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K)).mpr hd_ne
    let z₀ : Kˣ := (Units.mk0 (algebraMap (𝓞 K) K d) hdK)⁻¹
    have hz₀ : FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K) *
        ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
        (𝔣 : FractionalIdeal (𝓞 K)⁰ K) *
        (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
      have hsp_d : FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K d) =
          ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
          (𝔣 : FractionalIdeal (𝓞 K)⁰ K) *
          (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [← FractionalIdeal.coeIdeal_span_singleton,
          show Ideal.span {d} = (𝓞 K ∙ d) from rfl, ← hd, FractionalIdeal.coeIdeal_mul,
          FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_mul]; ring
      rw [show FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K) *
            ((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
            ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
            (𝔣 : FractionalIdeal (𝓞 K)⁰ K) *
            (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K) =
          FractionalIdeal.spanSingleton (𝓞 K)⁰ (z₀ : K) *
            (((𝔞 : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
            ((𝔞' : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) *
            (𝔣 : FractionalIdeal (𝓞 K)⁰ K) *
            (differentIdeal ℤ (𝓞 K) : FractionalIdeal (𝓞 K)⁰ K)) by ring, ← hsp_d,
        ← map_mul (FractionalIdeal.spanSingleton (𝓞 K)⁰)]
      have hinv : (z₀ : K) * algebraMap (𝓞 K) K d = 1 := inv_mul_cancel₀ hdK
      rw [hinv, map_one]
    let tm : normOneSurface K :=
      ⟨surfacePart (dualPlaceMultiplier z₀),
        surfacePart_mem_normOneSurface (dualPlaceMultiplier_pos z₀)⟩
    let D' : Set (realSpace K) := (fun x ↦ tm.val * x) '' D⁻¹
    have hD' : IsUnitFundamentalDomain K D' := hD.inv.mul tm.property
    have hmp : MeasurePreserving (fun x : normOneSurface K ↦ surfaceMul tm (surfaceInv K x))
        (surfaceHaar K) (surfaceHaar K) :=
      (measurePreserving_surfaceMul tm).comp measurePreserving_surfaceInv
    have hpre :
        (fun x : normOneSurface K ↦ surfaceMul tm (surfaceInv K x)) '' (Subtype.val ⁻¹' D) =
        Subtype.val ⁻¹' D' := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, Set.mem_inv, D']
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨x.val⁻¹, by simpa using hx, by rw [surfaceMul_apply, surfaceInv_apply]⟩
      · rintro ⟨z, hz, hy⟩
        have hz' : z⁻¹ ∈ normOneSurface K := hD.subset hz
        refine ⟨⟨z⁻¹, hz'⟩, hz, Subtype.ext ?_⟩
        rw [surfaceMul_apply, surfaceInv_apply, inv_inv, hy]
    have hch := hmp.setIntegral_image_emb
      ((surfaceMul tm).toMeasurableEquiv.measurableEmbedding.comp
        (surfaceInv K).toMeasurableEquiv.measurableEmbedding)
      (fun y : normOneSurface K ↦
        rayClassIdealTheta χ⁻¹ 𝔞'
          (surfaceScale (y : realSpace K) (rayClassScaleConst χ⁻¹ 𝔞' * u)))
      (Subtype.val ⁻¹' D)
    rw [hpre] at hch
    rw [one_div, rayClassPartialKernel_def]
    have hsub_int :
        ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
          ∫ x in Subtype.val ⁻¹' D,
            rayClassIdealTheta χ 𝔞
              (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u⁻¹))
              ∂surfaceHaar K =
        (Real.sqrt u : ℂ) * rayClassRootNumber χ * ((χ⁻¹.character.onIdeals 𝔞' : ℂˣ) : ℂ)⁻¹ *
          ∫ y in Subtype.val ⁻¹' D',
            rayClassIdealTheta χ⁻¹ 𝔞'
              (surfaceScale (y : realSpace K) (rayClassScaleConst χ⁻¹ 𝔞' * u))
              ∂surfaceHaar K := by
      rw [hch, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_congr_fun (measurable_subtypeVal hD.measurableSet) fun x _ ↦ ?_
      have hpt := rayClassIdealTheta_inv χ 𝔞 𝔞' z₀ hz₀ x.property hu
      rw [surfaceMul_apply, surfaceInv_apply]
      exact hpt
    have hrew_D' :
        rayClassPartialKernel χ⁻¹ D' 𝔞' u = rayClassPartialKernel χ⁻¹ D 𝔞' u :=
      rayClassPartialKernel_eq_of_isUnitFundamentalDomain χ⁻¹ hD' hD 𝔞' u
    calc ((2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ)) *
            ((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
            ∫ x in Subtype.val ⁻¹' D,
              rayClassIdealTheta χ 𝔞
                (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u⁻¹))
                ∂surfaceHaar K
        = ((2 : ℂ) ^ nrComplexPlaces K / (torsionOrder K : ℂ)) *
            (((χ.character.onIdeals 𝔞 : ℂˣ) : ℂ)⁻¹ *
              ∫ x in Subtype.val ⁻¹' D,
                rayClassIdealTheta χ 𝔞
                  (surfaceScale (x : realSpace K) (rayClassScaleConst χ 𝔞 * u⁻¹))
                  ∂surfaceHaar K) := by ring
      _ = rayClassRootNumber χ * (Real.sqrt u : ℂ) * rayClassPartialKernel χ⁻¹ D' 𝔞' u := by
            rw [hsub_int, rayClassPartialKernel_def]; ring
      _ = rayClassRootNumber χ * (Real.sqrt u : ℂ) * rayClassPartialKernel χ⁻¹ D 𝔞' u := by
            rw [hrew_D']
      _ = _ := rfl
  rw [rayClassKernel_def, rayClassKernel_def]
  refine (Finset.sum_congr rfl fun c _ ↦ hterm c).trans ?_
  rw [← Finset.mul_sum]
  congr 1
  exact Fintype.sum_equiv eC _ _ fun _ ↦ rfl

/-! ### 3. `WeakFEPair`, reflection symmetry, Mellin reduction, and order-1 growth -/

private theorem isBigO_of_exp_neg_rpow {f : ℝ → ℂ} {f₀ : ℂ} {c C α : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hα : 0 < α)
    (hbd : ∀ u : ℝ, 1 ≤ u → ‖f u - f₀‖ ≤ C * Real.exp (-c * u ^ α)) (r : ℝ) :
    (fun u ↦ f u - f₀) =O[atTop] fun u ↦ u ^ r := by
  have hlo := (isLittleO_exp_neg_mul_rpow_atTop hc (r / α)).comp_tendsto (tendsto_rpow_atTop hα)
  have hlim : Tendsto (fun u : ℝ ↦ Real.exp (-c * u ^ α) / u ^ r) atTop (𝓝 0) := by
    refine hlo.tendsto_div_nhds_zero.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun u hu ↦ ?_)
    simp only [Function.comp_apply]
    rw [← Real.rpow_mul hu.le, mul_div_cancel₀ _ hα.ne', neg_mul]
  have h1 : ∀ᶠ u : ℝ in atTop, ‖Real.exp (-c * u ^ α) / u ^ r‖ ≤ 1 :=
    (hlim.norm.eventually (gt_mem_nhds (by simp))).mono fun _ h ↦ h.le
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℝ), h1] with u hu h1u
  have hupos : 0 < u ^ r := Real.rpow_pos_of_pos (zero_lt_one.trans_le hu) r
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.exp_pos _), abs_of_pos hupos,
    div_le_one hupos] at h1u
  rw [Real.norm_of_nonneg hupos.le]
  exact (hbd u hu).trans (mul_le_mul_of_nonneg_left h1u hC)

private theorem exists_norm_rayClassKernel_sq_sub_le (χ : PrimitiveRayClassCharacter K) :
    ∃ c > 0, ∃ C ≥ 0, ∀ u : ℝ, 1 ≤ u →
      ‖(2 : ℂ) * rayClassKernel χ (u ^ 2) - (2 : ℂ) * rayClassKernelConst χ‖ ≤
        C * Real.exp (-c * u ^ (2 / (Module.finrank ℚ K : ℝ))) := by
  obtain ⟨c, hc, C, hC, hbd⟩ := exists_norm_rayClassKernel_sub_le χ zero_lt_one
  refine ⟨c, hc, 2 * C, by positivity, fun u hu ↦ ?_⟩
  have hu2 : 1 ≤ u ^ 2 := one_le_pow₀ hu
  have hpow : (u ^ 2) ^ (Module.finrank ℚ K : ℝ)⁻¹ = u ^ (2 / (Module.finrank ℚ K : ℝ)) := by
    rw [← Real.rpow_natCast u 2, ← Real.rpow_mul (zero_le_one.trans hu), Nat.cast_ofNat,
      div_eq_mul_inv]
  rw [← mul_sub, norm_mul, Complex.norm_ofNat, ← hpow, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hbd (u ^ 2) hu2) zero_le_two

/-- The `WeakFEPair ℂ` associated with a primitive ray class character `χ` of `K`. -/
def rayClassFEPair (χ : PrimitiveRayClassCharacter K) : WeakFEPair ℂ where
  f u := 2 * rayClassKernel χ (u ^ 2)
  g u := 2 * rayClassKernel χ⁻¹ (u ^ 2)
  k := 1
  ε := rayClassRootNumber χ
  f₀ := 2 * rayClassKernelConst χ
  g₀ := 2 * rayClassKernelConst χ⁻¹
  hf_int :=
    (continuousOn_const.mul ((continuousOn_rayClassKernel χ).comp
      (continuous_pow 2).continuousOn (fun u hu ↦ pow_pos hu 2))).locallyIntegrableOn
      measurableSet_Ioi
  hg_int :=
    (continuousOn_const.mul ((continuousOn_rayClassKernel χ⁻¹).comp
      (continuous_pow 2).continuousOn (fun u hu ↦ pow_pos hu 2))).locallyIntegrableOn
      measurableSet_Ioi
  hk := zero_lt_one
  hε := rayClassRootNumber_ne_zero χ
  h_feq u hu := by
    have hu2 : 0 < u ^ 2 := pow_pos hu 2
    rw [div_pow, one_pow, rayClassKernel_inv χ hu2, Real.sqrt_sq hu.le, Real.rpow_one, smul_eq_mul]
    ring
  hf_top r := by
    obtain ⟨c, hc, C, hC, hbd⟩ := exists_norm_rayClassKernel_sq_sub_le χ
    exact isBigO_of_exp_neg_rpow hc hC (div_pos two_pos (Nat.cast_pos.mpr Module.finrank_pos))
      hbd r
  hg_top r := by
    obtain ⟨c, hc, C, hC, hbd⟩ := exists_norm_rayClassKernel_sq_sub_le χ⁻¹
    exact isBigO_of_exp_neg_rpow hc hC (div_pos two_pos (Nat.cast_pos.mpr Module.finrank_pos))
      hbd r

@[simp]
theorem rayClassFEPair_k (χ : PrimitiveRayClassCharacter K) : (rayClassFEPair χ).k = 1 := by rfl

@[simp]
theorem rayClassFEPair_ε (χ : PrimitiveRayClassCharacter K) :
    (rayClassFEPair χ).ε = rayClassRootNumber χ := by rfl

@[simp]
theorem rayClassFEPair_f₀ (χ : PrimitiveRayClassCharacter K) :
    (rayClassFEPair χ).f₀ = 2 * rayClassKernelConst χ := by rfl

@[simp]
theorem rayClassFEPair_g₀ (χ : PrimitiveRayClassCharacter K) :
    (rayClassFEPair χ).g₀ = 2 * rayClassKernelConst χ⁻¹ := by rfl

/-- Reflection symmetry: `(rayClassFEPair χ).symm.Λ s = conj ((rayClassFEPair χ).Λ (conj s))`. -/
theorem rayClassFEPair_symm_Λ (χ : PrimitiveRayClassCharacter K) (s : ℂ) :
    (rayClassFEPair χ).symm.Λ s = starRingEnd ℂ ((rayClassFEPair χ).Λ (starRingEnd ℂ s)) := by
  have hε_conj : starRingEnd ℂ (rayClassFEPair χ).ε = (rayClassFEPair χ).symm.ε := by
    change starRingEnd ℂ (rayClassRootNumber χ) = (rayClassRootNumber χ)⁻¹
    have hmul : rayClassRootNumber χ * starRingEnd ℂ (rayClassRootNumber χ) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_rayClassRootNumber, one_pow,
        Complex.ofReal_one]
    exact mul_left_cancel₀ (rayClassRootNumber_ne_zero χ)
      (hmul.trans (mul_inv_cancel₀ (rayClassRootNumber_ne_zero χ)).symm)
  have hf_conj (u : ℝ) :
      starRingEnd ℂ ((rayClassFEPair χ).f u) = (rayClassFEPair χ).symm.f u := by
    change starRingEnd ℂ (2 * rayClassKernel χ (u ^ 2)) = 2 * rayClassKernel χ⁻¹ (u ^ 2)
    rw [map_mul, map_ofNat, conj_rayClassKernel]
  have hf₀_conj : starRingEnd ℂ (rayClassFEPair χ).f₀ = (rayClassFEPair χ).symm.f₀ := by
    change starRingEnd ℂ (2 * rayClassKernelConst χ) = 2 * rayClassKernelConst χ⁻¹
    rw [map_mul, map_ofNat, conj_rayClassKernelConst]
  have hg₀_conj : starRingEnd ℂ (rayClassFEPair χ).g₀ = (rayClassFEPair χ).symm.g₀ := by
    change starRingEnd ℂ (2 * rayClassKernelConst χ⁻¹) = 2 * rayClassKernelConst χ
    rw [map_mul, map_ofNat, conj_rayClassKernelConst, inv_inv]
  have hΛ₀_conj : (rayClassFEPair χ).symm.Λ₀ s =
      starRingEnd ℂ ((rayClassFEPair χ).Λ₀ (starRingEnd ℂ s)) := by
    simp only [WeakFEPair.Λ₀, mellin, smul_eq_mul, ← integral_conj]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hpow : starRingEnd ℂ ((u : ℂ) ^ (starRingEnd ℂ s - 1)) = (u : ℂ) ^ (s - 1) := by
      have h1 := TauCeti.ofReal_cpow_conj hu.le (starRingEnd ℂ s - 1)
      have h2 : (u : ℂ) ^ (s - 1) = starRingEnd ℂ ((u : ℂ) ^ (starRingEnd ℂ s - 1)) := by
        simpa only [map_sub, map_one, Complex.conj_conj] using h1
      exact h2.symm
    rw [map_mul, hpow]; congr 1
    simp only [WeakFEPair.f_modif, Pi.add_apply, map_add, Set.indicator_apply]
    congr 1
    · split_ifs
      · rw [map_sub, hf_conj, hf₀_conj]
      · simp
    · split_ifs
      · rw [map_sub, hf_conj, smul_eq_mul, smul_eq_mul, map_mul, map_mul,
          hε_conj, Complex.conj_ofReal, hg₀_conj]; rfl
      · simp
  rw [WeakFEPair.Λ, WeakFEPair.Λ, map_sub, map_sub, hΛ₀_conj]
  simp only [smul_eq_mul, map_mul, map_div₀, map_one, map_sub, Complex.conj_ofReal,
    Complex.conj_conj, hf₀_conj, hg₀_conj, hε_conj, WeakFEPair.symm_k]

/-- On `Re s > 1`, `(rayClassFEPair χ).Λ s` equals the Mellin transform of
`rayClassKernel χ - rayClassKernelConst χ` at `s / 2`. -/
theorem rayClassFEPair_Λ_eq_mellin (χ : PrimitiveRayClassCharacter K) {s : ℂ} (hs : 1 < s.re) :
    (rayClassFEPair χ).Λ s =
      mellin (fun u ↦ rayClassKernel χ u - rayClassKernelConst χ) (s / 2) := by
  have hM := (rayClassFEPair χ).hasMellin (s := s) (by simpa [rayClassFEPair] using hs)
  rw [← hM.2]
  have hcongr : mellin (fun u ↦ (rayClassFEPair χ).f u - (rayClassFEPair χ).f₀) s =
      mellin (fun u ↦ (2 : ℂ) • (rayClassKernel χ (u ^ (2 : ℝ)) - rayClassKernelConst χ)) s := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
    simp only [rayClassFEPair, smul_eq_mul, Real.rpow_two]; ring
  rw [hcongr, mellin_const_smul,
    mellin_comp_rpow (fun u ↦ rayClassKernel χ u - rayClassKernelConst χ) s (2 : ℝ)]
  rw [abs_of_pos (two_pos : (0 : ℝ) < 2), Complex.real_smul, smul_eq_mul, ← mul_assoc,
    Complex.ofReal_inv, Complex.ofReal_ofNat, mul_inv_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0),
    one_mul]

/-- The entire part `(rayClassFEPair χ).Λ₀` has order at most `1`. -/
theorem orderLE_rayClassFEPair_Λ₀ (χ : PrimitiveRayClassCharacter K) :
    OrderLE (rayClassFEPair χ).Λ₀ 1 := by
  obtain ⟨c₁, hc₁, C₁, _, hbd₁⟩ := exists_norm_rayClassKernel_sq_sub_le χ
  obtain ⟨c₂, hc₂, C₂, _, hbd₂⟩ := exists_norm_rayClassKernel_sq_sub_le χ⁻¹
  have hα : 0 < 2 / (Module.finrank ℚ K : ℝ) :=
    div_pos two_pos (Nat.cast_pos.mpr Module.finrank_pos)
  refine (rayClassFEPair χ).orderLE_Λ₀ hc₁ hα hc₂ hα ?_ ?_
  · exact Asymptotics.isBigO_iff.mpr ⟨C₁, (eventually_ge_atTop (1 : ℝ)).mono fun u hu ↦ by
      simpa only [rayClassFEPair, Real.norm_of_nonneg (Real.exp_pos _).le] using hbd₁ u hu⟩
  · exact Asymptotics.isBigO_iff.mpr ⟨C₂, (eventually_ge_atTop (1 : ℝ)).mono fun u hu ↦ by
      simpa only [rayClassFEPair, Real.norm_of_nonneg (Real.exp_pos _).le] using hbd₂ u hu⟩

end TauCeti.LFunctions
