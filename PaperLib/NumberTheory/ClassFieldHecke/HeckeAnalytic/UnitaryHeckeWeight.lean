/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.GrossencharacterGamma
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.EulerProduct.Restrict
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.Ideal
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.InfinityType

import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.UnitCompatibility
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic

/-!
# Unitary ideal weights and archimedean parameters of unitary Hecke characters

For a unitary Hecke character `χ : HeckeCharacter K` (`χ.shift = 0`), this file:
1. Constructs its `UnitaryIdealWeight K` (`unitaryHeckeWeight χ hχ`), zero on ideals not coprime
   to `χ.finiteConductor` and equal to `χ.idealCharacter` on ideals coprime to `χ.finiteConductor`.
2. Proves the global principal-ideal identity expressing `χ.idealCharacter (x)` for any `x : Kˣ`
   coprime to `χ.finiteConductor` as the inverse product of conductor-prime finite components and
   archimedean components.
3. Extracts the normalized archimedean parameters `(p, m, v, t₀)` of `χ`, so that the shifted
   character `χ₀ = χ * normPow K (-(I * t₀))` satisfies `∑ w, mult w * v w = 0` and
   `(∏ w, χ₀.infiniteComponent w x)⁻¹ = archChar p m v (mixedEmbedding K x)`.
-/

public noncomputable section

open Complex IsDedekindDomain IsDedekindDomain.FiniteAdeleRing NumberField NumberField.InfinitePlace
  NumberField.InfinitePlace.Completion NumberField.mixedEmbedding
  TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
open scoped BigOperators ComplexConjugate NumberField nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Finite-conductor modulus and principal-ideal evaluation -/

/-- The purely finite modulus given by `χ.finiteConductor`. -/
abbrev finiteConductorModulus (χ : HeckeCharacter K) : Modulus K :=
  ⟨χ.finiteConductor, χ.finiteConductor_ne_bot, ∅⟩

theorem mem_support_finiteConductorModulus_iff (χ : HeckeCharacter K)
    (v : HeightOneSpectrum (𝓞 K)) :
    v ∈ (finiteConductorModulus χ).support ↔ v.asIdeal ∣ χ.finiteConductor :=
  Modulus.mem_support_iff (finiteConductorModulus χ) v

theorem exponent_finiteConductorModulus (χ : HeckeCharacter K) (v : HeightOneSpectrum (𝓞 K)) :
    (finiteConductorModulus χ).exponent v = χ.conductorExponent v := by
  rw [Modulus.exponent_def]
  exact χ.count_finiteConductor v

theorem norm_idealCharacter_apply {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (I : idealsPrimeTo (finiteConductorModulus χ)) :
    ‖(χ.idealCharacter I : ℂ)‖ = 1 := by
  obtain ⟨a, rfl⟩ := toIdealsAway_surjective (finiteConductorModulus χ).support I
  rw [idealCharacter_apply_toIdealsAway, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val,
    norm_inv, Units.coe_prod, norm_prod]
  have h1 : ‖(χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K
      (a : (FiniteAdeleRing (𝓞 K) K)ˣ))) : ℂ)‖ = 1 := by
    rw [HeckeCharacter.norm_apply_eq_rpow_shift, hχ, Real.rpow_zero]
  simp [h1, hχ]

/-- On any principal fractional ideal `(x)` prime to `χ.finiteConductor`, the ideal character
splits as the inverse product of the conductor-prime local components and the archimedean
components. -/
theorem idealCharacter_apply_toPrincipalIdeal_general (χ : HeckeCharacter K) (x : Kˣ)
    (hx : toPrincipalIdeal (𝓞 K) K x ∈ idealsPrimeTo (finiteConductorModulus χ)) :
    χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K x, hx⟩ =
      (∏ v ∈ (finiteConductorModulus χ).support,
        χ.finiteComponent v (Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x))⁻¹ *
      (∏ w : InfinitePlace K,
        χ.infiniteComponent w (Units.map (algebraMap K w.Completion).toMonoidHom x))⁻¹ := by
  let a : finiteIdelesAway K (finiteConductorModulus χ).support :=
    ⟨unitEmbedding (𝓞 K) K x, by
      rw [mem_finiteIdelesAway_iff]
      apply (toFractionalIdeal_mem_idealsAway_iff _ _).mp
      rw [toFractionalIdeal_unitEmbedding]
      exact hx⟩
  have hideal : toIdealsAway K (finiteConductorModulus χ).support a =
      ⟨toPrincipalIdeal (𝓞 K) K x, hx⟩ := by
    apply Subtype.ext
    rw [coe_toIdealsAway]
    exact toFractionalIdeal_unitEmbedding x
  have hcoord (v : HeightOneSpectrum (𝓞 K)) :
      v.ideleFiniteCoord (IdeleGroup.ofFiniteIdele (𝓞 K) K (a : (FiniteAdeleRing (𝓞 K) K)ˣ)) =
        Units.map (algebraMap K (v.adicCompletion K)).toMonoidHom x := by
    have h1 : IdeleGroup.toFiniteIdele (𝓞 K) K (IdeleGroup.unitEmbedding (𝓞 K) K x) =
        (a : (FiniteAdeleRing (𝓞 K) K)ˣ) := IdeleGroup.toFiniteIdele_unitEmbedding (𝓞 K) K x
    rw [← h1]
    have h2 := congrArg v.ideleFiniteCoord
      (IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele (IdeleGroup.unitEmbedding (𝓞 K) K x))
    simp only [map_mul, map_prod, HeightOneSpectrum.ideleFiniteCoord_ofCompletion,
      Finset.prod_const_one, one_mul] at h2
    rw [h2, HeightOneSpectrum.ideleFiniteCoord_unitEmbedding]
  have hprincipal :
      (QuotientGroup.mk (IdeleGroup.unitEmbedding (𝓞 K) K x) : IdeleClassGroup (𝓞 K) K) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr ⟨x, rfl⟩
  have hsplit := congrArg (fun z : IdeleGroup (𝓞 K) K ↦ χ (QuotientGroup.mk z))
    (IdeleGroup.prod_ofCompletion_mul_ofFiniteIdele (IdeleGroup.unitEmbedding (𝓞 K) K x))
  rw [QuotientGroup.mk_mul, map_mul, hprincipal, map_one,
    QuotientGroup.mk_prod, map_prod] at hsplit
  have hinf : (∏ w : InfinitePlace K,
      χ (QuotientGroup.mk (IdeleGroup.ofCompletion (𝓞 K) K w
        (w.ideleInfiniteCoord (IdeleGroup.unitEmbedding (𝓞 K) K x))))) =
      ∏ w : InfinitePlace K,
        χ.infiniteComponent w (Units.map (algebraMap K w.Completion).toMonoidHom x) := by
    simp only [infiniteComponent_apply, IdeleClassGroup.ofCompletion_apply,
      InfinitePlace.ideleInfiniteCoord_unitEmbedding]
  rw [hinf, IdeleGroup.toFiniteIdele_unitEmbedding] at hsplit
  have hfin_eq :
      χ (QuotientGroup.mk (IdeleGroup.ofFiniteIdele (𝓞 K) K (a : (FiniteAdeleRing (𝓞 K) K)ˣ))) =
      (∏ w : InfinitePlace K,
        χ.infiniteComponent w (Units.map (algebraMap K w.Completion).toMonoidHom x))⁻¹ :=
    eq_inv_of_mul_eq_one_right hsplit
  rw [← hideal, idealCharacter_apply_toIdealsAway, hfin_eq]
  simp_rw [hcoord]
  rw [mul_comm]

/-! ### 2. Unitary ideal weight of a unitary Hecke character -/

theorem coe_mk0_mem_idealsPrimeTo {χ : HeckeCharacter K} {I : Ideal (𝓞 K)}
    (hI : (finiteConductorModulus χ).IsCoprimeTo I) :
    FractionalIdeal.mk0 K ⟨I, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hI).1⟩ ∈
      idealsPrimeTo (finiteConductorModulus χ) := by
  have hmem : I ∈ integralIdealsPrimeTo (finiteConductorModulus χ) :=
    Modulus.mem_integralIdealsPrimeTo.mpr hI
  have hhom := (NumberFieldArithmetic.integralIdealsAwayHom K
    (finiteConductorModulus χ).support ⟨I, hmem⟩).property
  convert hhom using 1
  apply Units.ext
  exact (NumberFieldArithmetic.coe_integralIdealsAwayHom
    (finiteConductorModulus χ).support ⟨I, hmem⟩).symm

private theorem isCoprimeTo_asIdeal_of_not_dvd (χ : HeckeCharacter K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ χ.finiteConductor) :
    (finiteConductorModulus χ).IsCoprimeTo v.asIdeal := by
  rw [Modulus.isCoprimeTo_iff]
  refine ⟨v.ne_bot, fun w hw hdvd ↦ hv ?_⟩
  have heq : v = w := HeightOneSpectrum.ext (v.isMaximal.eq_of_le w.isPrime.ne_top
    (Ideal.le_of_dvd hdvd))
  exact heq ▸ (Modulus.mem_support_iff _ w).mp hw

/-- The completely multiplicative ideal weight of a Hecke character `χ`, vanishing on ideals not
coprime to `χ.finiteConductor` and equal to `χ.idealCharacter` on ideals coprime to
`χ.finiteConductor`. -/
def heckeMultiplicativeWeight (χ : HeckeCharacter K) : MultiplicativeIdealWeight K where
  toMonoidWithZeroHom :=
    { toFun := fun I ↦
        if hI : (finiteConductorModulus χ).IsCoprimeTo I then
          (χ.idealCharacter ⟨FractionalIdeal.mk0 K
            ⟨I, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hI).1⟩,
            coe_mk0_mem_idealsPrimeTo hI⟩ : ℂ)
        else 0
      map_zero' := by
        have hnot : ¬ (finiteConductorModulus χ).IsCoprimeTo (0 : Ideal (𝓞 K)) := by
          rw [Ideal.zero_eq_bot, Modulus.isCoprimeTo_iff]
          exact fun h ↦ h.1 rfl
        exact dite_eq_right hnot
      map_one' := by
        have h1 : (finiteConductorModulus χ).IsCoprimeTo (1 : Ideal (𝓞 K)) := by
          rw [Ideal.one_eq_top, Modulus.isCoprimeTo_iff]
          exact Ideal.isPrimeTo_iff.mp Ideal.isPrimeTo_top
        rw [dite_eq_left h1]
        have heq : (⟨FractionalIdeal.mk0 K
            ⟨1, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp h1).1⟩,
            coe_mk0_mem_idealsPrimeTo h1⟩ : idealsPrimeTo (finiteConductorModulus χ)) = 1 := by
          apply Subtype.ext; apply Units.ext; simp
        rw [heq, map_one, Units.val_one]
      map_mul' := fun I J ↦ by
        have hmul_iff : (finiteConductorModulus χ).IsCoprimeTo (I * J) ↔
            (finiteConductorModulus χ).IsCoprimeTo I ∧
              (finiteConductorModulus χ).IsCoprimeTo J := by
          simp only [Modulus.isCoprimeTo_iff, ne_eq, Ideal.mul_eq_bot]
          constructor
          · rintro ⟨hbot, hdiv⟩
            push Not at hbot
            exact ⟨⟨hbot.1, fun v hv h ↦ hdiv v hv (dvd_mul_of_dvd_left h J)⟩,
              ⟨hbot.2, fun v hv h ↦ hdiv v hv (dvd_mul_of_dvd_right h I)⟩⟩
          · rintro ⟨⟨hI0, hIdiv⟩, ⟨hJ0, hJdiv⟩⟩
            refine ⟨by tauto, fun v hv hdvd ↦ ?_⟩
            rcases v.isPrime.mul_le.mp (Ideal.le_of_dvd hdvd) with hle | hle
            · exact hIdiv v hv (Ideal.dvd_iff_le.mpr hle)
            · exact hJdiv v hv (Ideal.dvd_iff_le.mpr hle)
        by_cases hI : (finiteConductorModulus χ).IsCoprimeTo I
        · by_cases hJ : (finiteConductorModulus χ).IsCoprimeTo J
          · have hIJ : (finiteConductorModulus χ).IsCoprimeTo (I * J) := hmul_iff.mpr ⟨hI, hJ⟩
            rw [dite_eq_left hIJ, dite_eq_left hI, dite_eq_left hJ, ← Units.val_mul, ← map_mul]
            congr 2
            apply Subtype.ext; apply Units.ext; simp
          · have hIJ : ¬ (finiteConductorModulus χ).IsCoprimeTo (I * J) :=
              fun h ↦ hJ (hmul_iff.mp h).2
            rw [dite_eq_right hIJ, dite_eq_right hJ, mul_zero]
        · have hIJ : ¬ (finiteConductorModulus χ).IsCoprimeTo (I * J) :=
            fun h ↦ hI (hmul_iff.mp h).1
          rw [dite_eq_right hIJ, dite_eq_right hI, zero_mul] }
  finite_setOf_apply_eq_zero := by
    refine (finiteConductorModulus χ).support.finite_toSet.subset fun v hv ↦ ?_
    by_contra hv_not
    have hndvd : ¬ v.asIdeal ∣ χ.finiteConductor := fun h ↦
      hv_not ((Modulus.mem_support_iff _ v).mpr h)
    have hcop := isCoprimeTo_asIdeal_of_not_dvd χ hndvd
    change (if hI : (finiteConductorModulus χ).IsCoprimeTo v.asIdeal then _ else 0) = 0 at hv
    rw [dite_eq_left hcop] at hv
    exact Units.ne_zero _ hv

theorem heckeMultiplicativeWeight_apply_of_isCoprimeTo (χ : HeckeCharacter K) {I : Ideal (𝓞 K)}
    (hI : (finiteConductorModulus χ).IsCoprimeTo I) :
    heckeMultiplicativeWeight χ I =
      (χ.idealCharacter ⟨FractionalIdeal.mk0 K
        ⟨I, mem_nonZeroDivisors_of_ne_zero (Modulus.isCoprimeTo_iff.mp hI).1⟩,
        coe_mk0_mem_idealsPrimeTo hI⟩ : ℂ) :=
  dite_eq_left hI

theorem heckeMultiplicativeWeight_apply_of_not_isCoprimeTo (χ : HeckeCharacter K)
    {I : Ideal (𝓞 K)} (hI : ¬ (finiteConductorModulus χ).IsCoprimeTo I) :
    heckeMultiplicativeWeight χ I = 0 :=
  dite_eq_right hI

theorem heckeMultiplicativeWeight_apply_prime (χ : HeckeCharacter K)
    {v : HeightOneSpectrum (𝓞 K)} (hv : ¬ v.asIdeal ∣ χ.finiteConductor)
    (u : (v.adicCompletion K)ˣ) (hu : Valued.v (u : v.adicCompletion K) = WithZero.exp (-1)) :
    heckeMultiplicativeWeight χ v.asIdeal = (χ.finiteComponent v u : ℂ) := by
  have hcop := isCoprimeTo_asIdeal_of_not_dvd χ hv
  rw [heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop]
  congr 1
  exact χ.idealCharacter_apply_prime _ v (by simp) u hu

/-- The `UnitaryIdealWeight K` attached to a unitary Hecke character (`χ.shift = 0`). -/
def unitaryHeckeWeight (χ : HeckeCharacter K) (hχ : χ.shift = 0) : UnitaryIdealWeight K :=
  ⟨heckeMultiplicativeWeight χ, fun v hv ↦ by
    have hne : heckeMultiplicativeWeight χ v.asIdeal ≠ 0 := by
      rwa [MultiplicativeIdealWeight.mem_badPrimes] at hv
    have hcop : (finiteConductorModulus χ).IsCoprimeTo v.asIdeal := by
      by_contra h
      exact hne (heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ h)
    rw [heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop]
    exact norm_idealCharacter_apply hχ _⟩

@[simp]
theorem val_unitaryHeckeWeight (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    (unitaryHeckeWeight χ hχ).val = heckeMultiplicativeWeight χ := (rfl)

theorem badPrimes_unitaryHeckeWeight (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    (unitaryHeckeWeight χ hχ).val.badPrimes =
      ((finiteConductorModulus χ).support : Set (HeightOneSpectrum (𝓞 K))) := by
  ext v
  simp only [MultiplicativeIdealWeight.mem_badPrimes, val_unitaryHeckeWeight,
    Finset.mem_coe, mem_support_finiteConductorModulus_iff]
  constructor
  · intro h0
    by_contra hndvd
    have hcop := isCoprimeTo_asIdeal_of_not_dvd χ hndvd
    rw [heckeMultiplicativeWeight_apply_of_isCoprimeTo χ hcop] at h0
    exact Units.ne_zero _ h0
  · intro hdvd
    refine heckeMultiplicativeWeight_apply_of_not_isCoprimeTo χ fun hcop ↦ ?_
    exact (Modulus.isCoprimeTo_iff.mp hcop).2 v ((Modulus.mem_support_iff _ v).mpr hdvd) dvd_rfl

theorem unitaryHeckeWeight_one :
    unitaryHeckeWeight (1 : HeckeCharacter K) HeckeCharacter.shift_one = 1 := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  have hndvd : ¬ v.asIdeal ∣ (1 : HeckeCharacter K).finiteConductor := by
    rw [HeckeCharacter.finiteConductor_one]
    exact fun h ↦ v.isPrime.ne_top (top_unique (Ideal.le_of_dvd h))
  obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
  have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
  rw [val_unitaryHeckeWeight, heckeMultiplicativeWeight_apply_prime _ hndvd u hu',
    HeckeCharacter.finiteComponent_one]
  simpa using v.ne_bot

theorem shift_mul_normPow_I_mul {χ : HeckeCharacter K} (hχ : χ.shift = 0) (t : ℝ) :
    (χ * HeckeCharacter.normPow K (Complex.I * t)).shift = 0 := by
  rw [HeckeCharacter.shift_mul, hχ, HeckeCharacter.shift_normPow]
  simp

theorem finiteConductor_normPow (s : ℂ) :
    (HeckeCharacter.normPow K s).finiteConductor = ⊤ :=
  HeckeCharacter.finiteConductor_normPow s

theorem finiteConductor_mul_normPow (χ : HeckeCharacter K) (s : ℂ) :
    (χ * HeckeCharacter.normPow K s).finiteConductor = χ.finiteConductor := by
  have heq (v : HeightOneSpectrum (𝓞 K)) :
      (χ * HeckeCharacter.normPow K s).conductorExponent v = χ.conductorExponent v := by
    apply le_antisymm
    · calc (χ * HeckeCharacter.normPow K s).conductorExponent v
          ≤ max (χ.conductorExponent v) ((HeckeCharacter.normPow K s).conductorExponent v) :=
            HeckeCharacter.conductorExponent_mul_le _ _ v
        _ = χ.conductorExponent v := by
            simp [HeckeCharacter.conductorExponent_normPow]
    · have hinv : χ = (χ * HeckeCharacter.normPow K s) * HeckeCharacter.normPow K (-s) := by
        rw [mul_assoc, ← HeckeCharacter.normPow_add, add_neg_cancel, HeckeCharacter.normPow_zero,
          mul_one]
      conv_lhs => rw [hinv]
      calc ((χ * HeckeCharacter.normPow K s) * HeckeCharacter.normPow K (-s)).conductorExponent v
          ≤ max ((χ * HeckeCharacter.normPow K s).conductorExponent v)
              ((HeckeCharacter.normPow K (-s)).conductorExponent v) :=
            HeckeCharacter.conductorExponent_mul_le _ _ v
        _ = (χ * HeckeCharacter.normPow K s).conductorExponent v := by
            simp [HeckeCharacter.conductorExponent_normPow]
  rw [HeckeCharacter.finiteConductor_def, HeckeCharacter.finiteConductor_def]
  simp_rw [heq]

theorem unitaryHeckeWeight_mul_normPow (χ : HeckeCharacter K) (hχ : χ.shift = 0) (t : ℝ) :
    unitaryHeckeWeight (χ * HeckeCharacter.normPow K (Complex.I * t))
        (shift_mul_normPow_I_mul hχ t) =
      UnitaryIdealWeight.normTwist (Complex.I * t) (by simp) (unitaryHeckeWeight χ hχ) := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  rw [val_unitaryHeckeWeight, UnitaryIdealWeight.val_normTwist,
    MultiplicativeIdealWeight.normTwist_apply, val_unitaryHeckeWeight]
  by_cases hv : v.asIdeal ∣ χ.finiteConductor
  · have hv' : v.asIdeal ∣ (χ * HeckeCharacter.normPow K (Complex.I * t)).finiteConductor := by
      rwa [finiteConductor_mul_normPow]
    have h1 : ¬ (finiteConductorModulus χ).IsCoprimeTo v.asIdeal := fun hc ↦
      (Modulus.isCoprimeTo_iff.mp hc).2 v ((Modulus.mem_support_iff _ v).mpr hv) dvd_rfl
    have h2 : ¬ (finiteConductorModulus (χ * HeckeCharacter.normPow K (Complex.I * t))).IsCoprimeTo
        v.asIdeal := fun hc ↦
      (Modulus.isCoprimeTo_iff.mp hc).2 v ((Modulus.mem_support_iff _ v).mpr hv') dvd_rfl
    rw [heckeMultiplicativeWeight_apply_of_not_isCoprimeTo _ h1,
      heckeMultiplicativeWeight_apply_of_not_isCoprimeTo _ h2, zero_mul]
  · have hv' : ¬ v.asIdeal ∣ (χ * HeckeCharacter.normPow K (Complex.I * t)).finiteConductor := by
      rwa [finiteConductor_mul_normPow]
    obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
    rw [heckeMultiplicativeWeight_apply_prime _ hv' u hu',
      heckeMultiplicativeWeight_apply_prime _ hv u hu',
      HeckeCharacter.finiteComponent_mul, _root_.mul_apply, Units.val_mul]
    congr 1
    have harg : (v.asIdeal.absNorm : ℂ).arg ≠ Real.pi := by
      rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm
    rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.normPow_apply,
      IdeleClassGroup.ofAdicCompletion_apply, ideleClassNorm_mk,
      coe_ideleNorm_ofAdicCompletion_of_valued_eq_exp_neg_one v hu']
    simp [Complex.inv_cpow _ _ harg, Complex.cpow_neg]

theorem unitaryHeckeWeight_inv (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeWeight χ⁻¹ (by simp [hχ]) = (unitaryHeckeWeight χ hχ).conj := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  rw [val_unitaryHeckeWeight, UnitaryIdealWeight.val_conj,
    MultiplicativeIdealWeight.conj_apply, val_unitaryHeckeWeight]
  by_cases hv : v.asIdeal ∣ χ.finiteConductor
  · have hv' : v.asIdeal ∣ χ⁻¹.finiteConductor := by rwa [HeckeCharacter.finiteConductor_inv]
    have h1 : ¬ (finiteConductorModulus χ).IsCoprimeTo v.asIdeal := fun hc ↦
      (Modulus.isCoprimeTo_iff.mp hc).2 v ((Modulus.mem_support_iff _ v).mpr hv) dvd_rfl
    have h2 : ¬ (finiteConductorModulus χ⁻¹).IsCoprimeTo v.asIdeal := fun hc ↦
      (Modulus.isCoprimeTo_iff.mp hc).2 v ((Modulus.mem_support_iff _ v).mpr hv') dvd_rfl
    rw [heckeMultiplicativeWeight_apply_of_not_isCoprimeTo _ h1,
      heckeMultiplicativeWeight_apply_of_not_isCoprimeTo _ h2, map_zero]
  · have hv' : ¬ v.asIdeal ∣ χ⁻¹.finiteConductor := by rwa [HeckeCharacter.finiteConductor_inv]
    obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
    rw [heckeMultiplicativeWeight_apply_prime _ hv' u hu',
      heckeMultiplicativeWeight_apply_prime _ hv u hu',
      HeckeCharacter.finiteComponent_inv]
    change (((χ.finiteComponent v u)⁻¹ : ℂˣ) : ℂ) = conj (χ.finiteComponent v u : ℂ)
    rw [Units.val_inv_eq_inv_val]
    have hnorm : ‖(χ.finiteComponent v u : ℂ)‖ = 1 := by
      rw [HeckeCharacter.finiteComponent_apply, HeckeCharacter.norm_apply_eq_rpow_shift, hχ,
        Real.rpow_zero]
    exact Complex.inv_eq_conj hnorm

theorem unitaryHeckeWeight_sq_eq_restrictAway (χ : HeckeCharacter K) (hχ : χ.shift = 0) :
    unitaryHeckeWeight χ hχ ^ 2 =
      (unitaryHeckeWeight (χ ^ 2) (by rw [sq, HeckeCharacter.shift_mul, hχ, add_zero])).restrictAway
        ((finiteConductorModulus χ).support : Set (HeightOneSpectrum (𝓞 K)))
        (finiteConductorModulus χ).support.finite_toSet := by
  refine Subtype.ext (MultiplicativeIdealWeight.ext_heightOneSpectrum fun v ↦ ?_)
  rw [UnitaryIdealWeight.val_pow, MultiplicativeIdealWeight.pow_apply _ two_ne_zero,
    val_unitaryHeckeWeight, UnitaryIdealWeight.val_restrictAway,
    MultiplicativeIdealWeight.restrictAway_apply, val_unitaryHeckeWeight]
  by_cases hv : v.asIdeal ∣ χ.finiteConductor
  · have hv_mem : v ∈ ((finiteConductorModulus χ).support : Set (HeightOneSpectrum (𝓞 K))) := by
      simpa [mem_support_finiteConductorModulus_iff] using hv
    have h1 : ¬ (finiteConductorModulus χ).IsCoprimeTo v.asIdeal := fun hc ↦
      (Modulus.isCoprimeTo_iff.mp hc).2 v ((Modulus.mem_support_iff _ v).mpr hv) dvd_rfl
    rw [heckeMultiplicativeWeight_apply_of_not_isCoprimeTo _ h1, zero_pow two_ne_zero]
    simp [hv_mem]
  · have hv_not : v ∉ ((finiteConductorModulus χ).support : Set (HeightOneSpectrum (𝓞 K))) := by
      simpa [mem_support_finiteConductorModulus_iff] using hv
    have hv2 : ¬ v.asIdeal ∣ (χ ^ 2).finiteConductor := by
      intro hdvd
      have hne : (χ ^ 2).conductorExponent v ≠ 0 :=
        (HeckeCharacter.dvd_finiteConductor_iff (χ ^ 2) v).mp hdvd
      have h0 : χ.conductorExponent v = 0 := by
        by_contra h0'
        exact hv ((HeckeCharacter.dvd_finiteConductor_iff χ v).mpr h0')
      have hle : (χ ^ 2).conductorExponent v ≤ 0 := by
        rw [sq]
        exact (HeckeCharacter.conductorExponent_mul_le χ χ v).trans (by simp [h0])
      omega
    obtain ⟨u, hu⟩ := TauCeti.exists_isUniformizer (v.adicCompletion K)
    have hu' := v.isUniformizer_iff_valued_eq_exp_neg_one.mp hu
    have hprimeTo : v.asIdeal.IsPrimeTo
        ((finiteConductorModulus χ).support : Set (HeightOneSpectrum (𝓞 K))) :=
      Ideal.isPrimeTo_asIdeal_iff.mpr hv_not
    rw [ite_eq_left hprimeTo,
      heckeMultiplicativeWeight_apply_prime _ hv u hu',
      heckeMultiplicativeWeight_apply_prime _ hv2 u hu',
      HeckeCharacter.finiteComponent_pow]
    change (χ.finiteComponent v u : ℂ) ^ 2 = ((χ.finiteComponent v u ^ 2 : ℂˣ) : ℂ)
    rw [Units.val_pow_eq_pow_val]

/-! ### 3. Archimedean parameters and `archChar` matching -/

/-- The real parity tuple `p` of a Hecke character `χ`. -/
def heckeRealParity (χ : HeckeCharacter K) (w : {w : InfinitePlace K // w.IsReal}) : Bool :=
  decide (χ.infinityType.realParity w ≠ 0)

/-- The negated complex angular frequency tuple `m` of `χ`, chosen to match `(χ_w)⁻¹`. -/
def heckeComplexFreq (χ : HeckeCharacter K) (w : {w : InfinitePlace K // w.IsComplex}) : ℤ :=
  -χ.infinityType.complexAngularFrequency w

/-- Raw per-place imaginary exponent of a Hecke character `χ` (scaled by `1/2` at complex
places). -/
def heckeRawIm (χ : HeckeCharacter K) (w : InfinitePlace K) : ℝ :=
  if hw : w.IsReal then
    (χ.infinityType.realExponent ⟨w, hw⟩).im
  else
    (χ.infinityType.complexExponent ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩).im / 2

/-- The average imaginary shift `t₀ = (∑ w, mult w * heckeRawIm χ w) / [K : ℚ]`. -/
def heckeAvgImShift (χ : HeckeCharacter K) : ℝ :=
  (∑ w : InfinitePlace K, (mult w : ℝ) * heckeRawIm χ w) / (Module.finrank ℚ K : ℝ)

/-- The normalized imaginary exponents `v w = -heckeRawIm (χ * normPow K (-(I * t₀))) w`. -/
def heckeImagExp (χ : HeckeCharacter K) (w : InfinitePlace K) : ℝ :=
  heckeAvgImShift χ - heckeRawIm χ w

theorem heckeRealParity_def (χ : HeckeCharacter K) (w : {w : InfinitePlace K // w.IsReal}) :
    heckeRealParity χ w = decide (χ.infinityType.realParity w ≠ 0) := (rfl)

theorem heckeComplexFreq_def (χ : HeckeCharacter K) (w : {w : InfinitePlace K // w.IsComplex}) :
    heckeComplexFreq χ w = -χ.infinityType.complexAngularFrequency w := (rfl)

theorem heckeRawIm_def (χ : HeckeCharacter K) (w : InfinitePlace K) :
    heckeRawIm χ w =
      if hw : w.IsReal then
        (χ.infinityType.realExponent ⟨w, hw⟩).im
      else
        (χ.infinityType.complexExponent ⟨w, InfinitePlace.not_isReal_iff_isComplex.mp hw⟩).im / 2 :=
  (rfl)

theorem heckeAvgImShift_def (χ : HeckeCharacter K) :
    heckeAvgImShift χ =
      (∑ w : InfinitePlace K, (mult w : ℝ) * heckeRawIm χ w) / (Module.finrank ℚ K : ℝ) := (rfl)

theorem heckeImagExp_def (χ : HeckeCharacter K) (w : InfinitePlace K) :
    heckeImagExp χ w = heckeAvgImShift χ - heckeRawIm χ w := (rfl)

theorem sum_mult_eq_finrank :
    (∑ w : InfinitePlace K, (mult w : ℝ)) = (Module.finrank ℚ K : ℝ) := by
  have hnat : (∑ w : InfinitePlace K, mult w) = Module.finrank ℚ K := by
    have hsplit := Fintype.sum_subtype_add_sum_subtype (fun w : InfinitePlace K ↦ w.IsReal)
      (fun w : InfinitePlace K ↦ mult w)
    have hr : (∑ w : {w : InfinitePlace K // w.IsReal}, mult w.val) = nrRealPlaces K := by
      have h1 : (∑ w : {w : InfinitePlace K // w.IsReal}, mult w.val) =
          ∑ _ : {w : InfinitePlace K // w.IsReal}, 1 :=
        Finset.sum_congr rfl fun w _ ↦ by simp [mult, w.property]
      rw [h1, Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, nrRealPlaces]
    have hc : (∑ w : {w : InfinitePlace K // ¬ w.IsReal}, mult w.val) = 2 * nrComplexPlaces K := by
      have heq : (∑ w : {w : InfinitePlace K // ¬ w.IsReal}, mult w.val) =
          ∑ w : {w : InfinitePlace K // w.IsComplex}, mult w.val :=
        Fintype.sum_equiv (Equiv.subtypeEquivRight fun w ↦ InfinitePlace.not_isReal_iff_isComplex)
          _ _ fun _ ↦ rfl
      rw [heq]
      have h1 : (∑ w : {w : InfinitePlace K // w.IsComplex}, mult w.val) =
          ∑ _ : {w : InfinitePlace K // w.IsComplex}, 2 :=
        Finset.sum_congr rfl fun w _ ↦ by
          simp [mult, InfinitePlace.not_isReal_iff_isComplex.mpr w.property]
      rw [h1, Finset.sum_const, smul_eq_mul, Finset.card_univ, nrComplexPlaces, mul_comm]
    rw [hr, hc] at hsplit
    rw [← hsplit, ← card_add_two_mul_card_eq_rank]
  exact_mod_cast hnat

theorem sum_mult_heckeImagExp_eq_zero (χ : HeckeCharacter K) :
    ∑ w : InfinitePlace K, (mult w : ℝ) * heckeImagExp χ w = 0 := by
  simp only [heckeImagExp, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    sum_mult_eq_finrank, heckeAvgImShift]
  have hdeg : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  field_simp [hdeg]
  ring

theorem heckeRealParity_mul_normPow (χ : HeckeCharacter K) (s : ℂ) :
    heckeRealParity (χ * HeckeCharacter.normPow K s) = heckeRealParity χ := by
  funext w
  simp [heckeRealParity, HeckeCharacter.infinityType_mul, HeckeCharacter.infinityType_normPow]

theorem heckeComplexFreq_mul_normPow (χ : HeckeCharacter K) (s : ℂ) :
    heckeComplexFreq (χ * HeckeCharacter.normPow K s) = heckeComplexFreq χ := by
  funext w
  simp [heckeComplexFreq, HeckeCharacter.infinityType_mul, HeckeCharacter.infinityType_normPow]

theorem heckeRawIm_mul_normPow_I_mul (χ : HeckeCharacter K) (t : ℝ) (w : InfinitePlace K) :
    heckeRawIm (χ * HeckeCharacter.normPow K (Complex.I * t)) w = heckeRawIm χ w + t := by
  unfold heckeRawIm
  split_ifs with hw
  · simp [HeckeCharacter.infinityType_mul, HeckeCharacter.infinityType_normPow]
  · simp [HeckeCharacter.infinityType_mul, HeckeCharacter.infinityType_normPow]
    ring

theorem heckeAvgImShift_mul_normPow_neg (χ : HeckeCharacter K) :
    heckeAvgImShift (χ * HeckeCharacter.normPow K (-(Complex.I * heckeAvgImShift χ))) = 0 := by
  have hcast : -(Complex.I * (heckeAvgImShift χ : ℂ)) =
      Complex.I * ((-heckeAvgImShift χ : ℝ) : ℂ) := by
    push_cast; ring
  rw [heckeAvgImShift, hcast]
  simp_rw [heckeRawIm_mul_normPow_I_mul, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
    sum_mult_eq_finrank]
  have hdeg : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [heckeAvgImShift]
  field_simp [hdeg]
  ring

@[simp]
theorem heckeAvgImShift_one : heckeAvgImShift (1 : HeckeCharacter K) = 0 := by
  simp [heckeAvgImShift, heckeRawIm]

/-- For a unitary Hecke character `χ` with zero average imaginary shift (`heckeAvgImShift χ = 0`),
the inverse product of archimedean components on any `x : Kˣ` equals `archChar` at
`mixedEmbedding K x`. -/
theorem prod_infiniteComponent_inv_eq_archChar {χ : HeckeCharacter K} (hχ : χ.shift = 0)
    (havg : heckeAvgImShift χ = 0) (x : Kˣ) :
    (((∏ w : InfinitePlace K,
        χ.infiniteComponent w (Units.map (algebraMap K w.Completion).toMonoidHom x))⁻¹ : ℂˣ) : ℂ) =
      archChar (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
        (mixedEmbedding K (x : K)) := by
  set p := heckeRealParity χ
  set m := heckeComplexFreq χ
  set v := heckeImagExp χ
  have hv (w : InfinitePlace K) : v w = -heckeRawIm χ w := by
    simp [v, heckeImagExp, havg]
  have hreal (w : {w : InfinitePlace K // w.IsReal}) :
      ((χ.infiniteComponent w.val (Units.map
          (algebraMap K w.val.Completion).toMonoidHom x) : ℂ)⁻¹) =
        ((mixedEmbedding K (x : K)).1 w : ℂ) ^ (if p w then 1 else 0) *
          (normAtPlace w.val (mixedEmbedding K (x : K)) : ℂ) ^
            (-(harmonicPlaceDeg p m w.val : ℂ) + Complex.I * (mult w.val : ℂ) * (v w.val : ℂ)) := by
    have htr : χ.infiniteComponent w.val (Units.map (algebraMap K w.val.Completion).toMonoidHom x) =
        χ.realComponent w (Units.map
            (InfinitePlace.embedding_of_isReal w.property).toMonoidHom x) := by
      rw [HeckeCharacter.realComponent_apply]
      congr 1
      apply (Units.mapContinuousMulEquiv (continuousMulEquivRealOfIsReal w.property)).injective
      rw [ContinuousMulEquiv.apply_symm_apply]
      apply Units.ext
      exact (continuousMulEquivRealOfIsReal_apply w.property _).trans
        (by simp [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply])
    rw [htr, HeckeCharacter.realComponent_eq, coe_realUnitsCharacter_apply]
    set rx : ℝ := InfinitePlace.embedding_of_isReal w.property (x : K)
    have hrx_eq : (mixedEmbedding K (x : K)).1 w = rx := rfl
    have hrx0 : rx ≠ 0 := by
      simp [rx]
    have hnorm_eq : normAtPlace w.val (mixedEmbedding K (x : K)) = |rx| := by
      rw [normAtPlace_apply_of_isReal w.property, hrx_eq, Real.norm_eq_abs]
    have hexp : χ.infinityType.realExponent w = Complex.I * (heckeRawIm χ w.val : ℂ) := by
      apply Complex.ext
      · simp [hχ]
      · simp [heckeRawIm, w.property]
    have hmult : (mult w.val : ℂ) = 1 := by simp [mult, w.property]
    have hdeg : harmonicPlaceDeg p m w.val = if p w then 1 else 0 :=
      harmonicPlaceDeg_isReal p m w
    rw [hrx_eq, hnorm_eq, hdeg, hmult, hexp, hv w.val]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    have habs_pos : 0 < |rx| := abs_pos.mpr hrx0
    have habs0 : ((|rx| : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr habs_pos.ne'
    have hε : (SignType.sign rx : ℂ) ^ (χ.infinityType.realParity w).val =
        (rx : ℂ) ^ (if p w then 1 else 0) *
          ((|rx| : ℝ) : ℂ) ^ (-(if p w then (1 : ℂ) else 0)) := by
      have hp_iff : p w = true ↔ (χ.infinityType.realParity w).val = 1 := by
        simp only [p, heckeRealParity, decide_eq_true_eq, ne_eq, ← ZMod.val_eq_zero]
        have hlt := ZMod.val_lt (χ.infinityType.realParity w)
        omega
      by_cases hp : p w = true
      · rw [ite_eq_left hp, ite_eq_left hp, hp_iff.mp hp, pow_one, pow_one, Complex.cpow_neg_one]
        rcases lt_or_gt_of_ne hrx0 with hneg | hpos
        · rw [sign_neg hneg, abs_of_neg hneg]
          have hrx0' : (rx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrx0
          push_cast; field_simp [hrx0']; norm_num
        · rw [sign_pos hpos, abs_of_pos hpos]
          have hrx0' : (rx : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrx0
          field_simp [hrx0']; norm_num
      · have hp' : (χ.infinityType.realParity w).val = 0 := by
          have h1 : χ.infinityType.realParity w = 0 := by
            simpa [p, heckeRealParity] using hp
          simp [h1]
        rw [ite_eq_right hp, ite_eq_right hp, hp', pow_zero, pow_zero, neg_zero, Complex.cpow_zero,
          mul_one]
    have hsign_inv : ((SignType.sign rx : ℂ) ^ (χ.infinityType.realParity w).val)⁻¹ =
        (SignType.sign rx : ℂ) ^ (χ.infinityType.realParity w).val := by
      rcases lt_or_gt_of_ne hrx0 with hneg | hpos
      · rw [sign_neg hneg, SignType.coe_neg, SignType.coe_one, ← inv_pow, inv_neg, inv_one]
      · rw [sign_pos hpos]; simp
    have hite_cast : ((if p w then (1 : ℕ) else 0 : ℕ) : ℂ) = if p w then 1 else 0 := by
      split_ifs <;> simp
    rw [mul_inv, hsign_inv, hε, ← Complex.cpow_neg, hite_cast]
    rw [mul_comm (((|rx| : ℝ) : ℂ) ^ _), mul_assoc, ← Complex.cpow_add _ _ habs0]
    congr 2; push_cast; ring
  have hcomplex (w : {w : InfinitePlace K // w.IsComplex}) :
      ((χ.infiniteComponent w.val (Units.map
          (algebraMap K w.val.Completion).toMonoidHom x) : ℂ)⁻¹) =
        (if 0 ≤ m w then ((mixedEmbedding K (x : K)).2 w) ^ (m w).natAbs
          else conj ((mixedEmbedding K (x : K)).2 w) ^ (m w).natAbs) *
          (normAtPlace w.val (mixedEmbedding K (x : K)) : ℂ) ^
            (-(harmonicPlaceDeg p m w.val : ℂ) + Complex.I * (mult w.val : ℂ) * (v w.val : ℂ)) := by
    have htr : χ.infiniteComponent w.val (Units.map (algebraMap K w.val.Completion).toMonoidHom x) =
        χ.complexComponent w (Units.map w.val.embedding.toMonoidHom x) := by
      rw [HeckeCharacter.complexComponent_apply]
      congr 1
      apply (Units.mapContinuousMulEquiv
          (continuousMulEquivComplexOfIsComplex w.property)).injective
      rw [ContinuousMulEquiv.apply_symm_apply]
      apply Units.ext
      exact (continuousMulEquivComplexOfIsComplex_apply w.property _).trans
        (by simp [AbsoluteValue.Completion.algebraMap_def, WithAbs.algebraMap_right_apply])
    rw [htr, HeckeCharacter.complexComponent_eq, coe_complexUnitsCharacter_apply]
    set z : ℂ := w.val.embedding (x : K)
    have hz_eq : (mixedEmbedding K (x : K)).2 w = z := rfl
    have hz0 : z ≠ 0 := by simp [z]
    have hnorm_eq : normAtPlace w.val (mixedEmbedding K (x : K)) = ‖z‖ := by
      rw [normAtPlace_apply_of_isComplex w.property, hz_eq]
    have hnot_real : ¬ w.val.IsReal := InfinitePlace.not_isReal_iff_isComplex.mpr w.property
    have hexp : χ.infinityType.complexExponent w = 2 * Complex.I * (heckeRawIm χ w.val : ℂ) := by
      apply Complex.ext
      · simp [hχ]
      · simp [heckeRawIm, hnot_real]; ring
    have hmult : (mult w.val : ℂ) = 2 := by simp [mult, hnot_real]
    have hdeg : harmonicPlaceDeg p m w.val = (m w).natAbs := harmonicPlaceDeg_isComplex p m w
    rw [hz_eq, hnorm_eq, hdeg, hmult, hexp, hv w.val]
    simp only [Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass]
    have hnz : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hz0).ne'
    have hang : ((z / (‖z‖ : ℂ)) ^ (χ.infinityType.complexAngularFrequency w))⁻¹ =
        (if 0 ≤ m w then z ^ (m w).natAbs else conj z ^ (m w).natAbs) *
          (‖z‖ : ℂ) ^ (-((m w).natAbs : ℂ)) := by
      rw [← zpow_neg]
      have hm_eq : -χ.infinityType.complexAngularFrequency w = m w := rfl
      rw [hm_eq]
      by_cases hm : 0 ≤ m w
      · rw [ite_eq_left hm]
        have hnat : m w = ((m w).natAbs : ℤ) := (Int.natAbs_of_nonneg hm).symm
        conv_lhs => rw [hnat]
        rw [zpow_natCast, div_pow, Complex.cpow_neg, Complex.cpow_natCast, div_eq_mul_inv]
      · rw [ite_eq_right hm]
        have hneg : m w = -((m w).natAbs : ℤ) := by
          have := Int.ofNat_natAbs_of_nonpos (le_of_not_ge hm); omega
        conv_lhs => rw [hneg]
        rw [zpow_neg, zpow_natCast, ← inv_pow]
        have hinv : (z / (‖z‖ : ℂ))⁻¹ = conj z / (‖z‖ : ℂ) := by
          rw [inv_div]
          have hmul : z * conj z = (‖z‖ : ℂ) ^ 2 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          field_simp [hz0, hnz]
          linear_combination -hmul
        rw [hinv, div_pow, Complex.cpow_neg, Complex.cpow_natCast, div_eq_mul_inv]
    rw [mul_inv, hang, ← Complex.cpow_neg]
    rw [mul_comm ((‖z‖ : ℂ) ^ _), mul_assoc, ← Complex.cpow_add _ _ hnz]
    congr 2; push_cast; ring
  rw [Units.val_inv_eq_inv_val, Units.coe_prod, ← Finset.prod_inv_distrib]
  have hsplit := Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K ↦ w.IsReal)
    (fun w : InfinitePlace K ↦
      ((χ.infiniteComponent w (Units.map (algebraMap K w.Completion).toMonoidHom x) : ℂ)⁻¹))
  have hsplit_arch := Fintype.prod_subtype_mul_prod_subtype (fun w : InfinitePlace K ↦ w.IsReal)
    (fun w : InfinitePlace K ↦
      (normAtPlace w (mixedEmbedding K (x : K)) : ℂ) ^
        (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)))
  rw [← hsplit, archChar_def, harmonicPoly_def, ← hsplit_arch]
  have hcomp_eq (f : InfinitePlace K → ℂ) :
      (∏ w : {w : InfinitePlace K // ¬ w.IsReal}, f w.val) =
        ∏ w : {w : InfinitePlace K // w.IsComplex}, f w.val :=
    Fintype.prod_equiv (Equiv.subtypeEquivRight fun w ↦ InfinitePlace.not_isReal_iff_isComplex)
      _ _ fun _ ↦ rfl
  rw [hcomp_eq (fun w : InfinitePlace K ↦
      ((χ.infiniteComponent w (Units.map (algebraMap K w.Completion).toMonoidHom x) : ℂ)⁻¹)),
    hcomp_eq (fun w : InfinitePlace K ↦
      (normAtPlace w (mixedEmbedding K (x : K)) : ℂ) ^
        (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)))]
  have h1 : (∏ w : {w : InfinitePlace K // w.IsReal},
      ((χ.infiniteComponent w.val (Units.map
          (algebraMap K w.val.Completion).toMonoidHom x) : ℂ)⁻¹)) =
      (∏ w : {w : InfinitePlace K // w.IsReal},
        if p w then ((mixedEmbedding K (x : K)).1 w : ℂ) else 1) *
      ∏ w : {w : InfinitePlace K // w.IsReal},
        (normAtPlace w.val (mixedEmbedding K (x : K)) : ℂ) ^
          (-(harmonicPlaceDeg p m w.val : ℂ) + Complex.I * (mult w.val : ℂ) * (v w.val : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [hreal w]
    split_ifs <;> simp
  have h2 : (∏ w : {w : InfinitePlace K // w.IsComplex},
      ((χ.infiniteComponent w.val (Units.map
          (algebraMap K w.val.Completion).toMonoidHom x) : ℂ)⁻¹)) =
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        if 0 ≤ m w then ((mixedEmbedding K (x : K)).2 w) ^ (m w).natAbs
        else conj ((mixedEmbedding K (x : K)).2 w) ^ (m w).natAbs) *
      ∏ w : {w : InfinitePlace K // w.IsComplex},
        (normAtPlace w.val (mixedEmbedding K (x : K)) : ℂ) ^
          (-(harmonicPlaceDeg p m w.val : ℂ) + Complex.I * (mult w.val : ℂ) * (v w.val : ℂ)) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun w _ ↦ hcomplex w
  rw [h1, h2]
  ring

end TauCeti.LFunctions
