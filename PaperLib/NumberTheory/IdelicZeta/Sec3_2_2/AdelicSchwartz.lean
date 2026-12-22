/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import PaperLib.NumberTheory.IdelicZeta.Sec3_2_2.QuasiChar
public import TauCeti.NumberTheory.LFunctions.Theta.Gaussian
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Basic
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.PoissonSummation.Pi
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual
public import TauCeti.NumberTheory.NumberField.Global.Adeles.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.FiniteIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralIdeal
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Topology

import Mathlib.Analysis.Normed.Field.UnitBall
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.RingTheory.DedekindDomain.Different
import TauCeti.NumberTheory.LFunctions.Theta.Inversion
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.IdealLattice
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic

/-!
# Global Adelic Schwartz–Bruhat Space, Self-Dual Fourier Transform, and Additive Character

This module constructs the canonical global adelic Schwartz–Bruhat space `AdelicSchwartz K` on
`AdeleRing (𝓞 K) K` of a number field `K`, the canonical locally constant finite-adelic additive
character `finiteAddChar`, and the self-dual global adelic Fourier transform
`AdelicSchwartz.fourier`.

## Main declarations

- `NumberField.IdelicZeta.finiteIdeleNormReal`,
  `NumberField.IdelicZeta.finiteIdeleNormReal_eq_inv_absNorm`,
  `NumberField.IdelicZeta.ideleNormReal_eq_mixedNorm_mul_finite`: finite-idele norm arithmetic.
- `NumberField.IdelicZeta.algebraMap_mem_mul_integralAdeles_iff`,
  `NumberField.IdelicZeta.differentFiniteIdele`,
  `NumberField.IdelicZeta.exists_sub_algebraMap_mem_mul_integralAdeles`: strong approximation
  modulo fractional-ideal open subgroups and the inverse different idele.
- `NumberField.IdelicZeta.finiteAddChar`: the canonical locally constant unitary additive character
  on `FiniteAdeleRing (𝓞 K) K` satisfying `finiteAddChar (algebraMap q) = exp(2πi Tr_{K/ℚ}(q))`.
- `NumberField.IdelicZeta.archFourierSchwartz`: self-dual archimedean trace Fourier transform on
  `𝓢(mixedSpace K, ℂ)`.
- `NumberField.IdelicZeta.AdelicBasisElem`, `NumberField.IdelicZeta.AdelicSchwartz`,
  `NumberField.IdelicZeta.AdelicSchwartz.fourier`,
  `NumberField.IdelicZeta.AdelicSchwartz.fourier_fourier_apply`,
  `NumberField.IdelicZeta.AdelicSchwartz.mulAct`,
  `NumberField.IdelicZeta.AdelicSchwartz.gaussian`: the global adelic Schwartz–Bruhat space,
  self-dual Fourier transform, idelic dilation action, and canonical Gaussian witness.
-/

public section

noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding Set TauCeti TauCeti.GlobalNumberFields
  TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators ComplexConjugate ENNReal FourierTransform NNReal NumberField
  Pointwise Real SchwartzMap nonZeroDivisors

namespace NumberField.IdelicZeta

variable {K : Type*} [Field K] [NumberField K]

/-! ### 1. Finite-Idele Norm and Fractional-Ideal Arithmetic Helpers -/

/-- The finite-idele norm `∏'_v ‖b_v‖_v` as a positive real number, equal to
`ideleNormReal K (IdeleGroup.ofFiniteIdele (𝓞 K) K b)`. -/
@[expose] def finiteIdeleNormReal (b : (FiniteAdeleRing (𝓞 K) K)ˣ) : ℝ :=
  ideleNormReal K (IdeleGroup.ofFiniteIdele (𝓞 K) K b)

theorem finiteIdeleNormReal_pos (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    0 < finiteIdeleNormReal b :=
  ideleNormReal_pos _

@[simp, grind =]
theorem finiteIdeleNormReal_one : finiteIdeleNormReal (1 : (FiniteAdeleRing (𝓞 K) K)ˣ) = 1 := by
  simp [finiteIdeleNormReal]

@[simp, grind =]
theorem finiteIdeleNormReal_mul (a b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finiteIdeleNormReal (a * b) = finiteIdeleNormReal a * finiteIdeleNormReal b := by
  simp [finiteIdeleNormReal]

@[simp, grind =]
theorem finiteIdeleNormReal_inv (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finiteIdeleNormReal b⁻¹ = (finiteIdeleNormReal b)⁻¹ := by
  simp [finiteIdeleNormReal]

/-- The finite-idele norm equals the inverse of the absolute norm of its fractional ideal:
`|b|_fin = N(I_b)⁻¹`. -/
theorem finiteIdeleNormReal_eq_inv_absNorm (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    finiteIdeleNormReal b = ((FractionalIdeal.absNorm
      (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)⁻¹ := by
  classical
  have hnorm_lhs : finiteIdeleNormReal b =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖((b : FiniteAdeleRing (𝓞 K) K) v)‖ := by
    rw [finiteIdeleNormReal, ideleNormReal_def, coe_ideleNorm]
    have hinf : (∏ w : InfinitePlace K,
        completionNormalizedAbsValue w (w.ideleInfiniteCoord
          (IdeleGroup.ofFiniteIdele (𝓞 K) K b))) = 1 :=
      Finset.prod_eq_one fun w _ ↦ by simp
    rw [hinf, one_mul]
    refine finprod_congr fun v ↦ ?_
    rw [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofFiniteIdele]
  have hnorm_rhs : ((FractionalIdeal.absNorm
      (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ((Ideal.absNorm v.asIdeal : ℝ) ^ FiniteAdeleRing.adicOrd b v) := by
    have hI := FiniteAdeleRing.toFractionalIdeal_apply b
    have hsupp := FiniteAdeleRing.hasFiniteMulSupport_unitOfPrime_zpow_adicOrd b
    have hfin : ((FractionalIdeal.absNorm
        (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) =
        ∏ v ∈ hsupp.toFinset,
          ((FractionalIdeal.absNorm
            ((v.unitOfPrime K ^ FiniteAdeleRing.adicOrd b v : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) := by
      have hmap : ((FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K)) =
          ∏ v ∈ hsupp.toFinset,
            ((v.unitOfPrime K ^ FiniteAdeleRing.adicOrd b v : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
              FractionalIdeal (𝓞 K)⁰ K) := by
        rw [hI, finprod_eq_prod _ hsupp]
        exact map_prod (Units.coeHom (FractionalIdeal (𝓞 K)⁰ K)) _ _
      rw [hmap, map_prod, Rat.cast_prod]
    have hsub_supp : Function.mulSupport (fun v : HeightOneSpectrum (𝓞 K) ↦
        (Ideal.absNorm v.asIdeal : ℝ) ^ FiniteAdeleRing.adicOrd b v) ⊆ hsupp.toFinset := by
      intro v hv
      rw [Finset.mem_coe, Set.Finite.mem_toFinset]
      intro h1
      apply hv
      have hord : FiniteAdeleRing.adicOrd b v = 0 := by
        have hcount := congrArg (fun u : (FractionalIdeal (𝓞 K)⁰ K)ˣ ↦
          FractionalIdeal.count K v (u : FractionalIdeal (𝓞 K)⁰ K)) h1
        rw [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime,
          FractionalIdeal.count_zpow, FractionalIdeal.count_self, mul_one,
          Units.val_one, FractionalIdeal.count_one] at hcount
        exact hcount
      simp [hord]
    rw [hfin, finprod_eq_prod_of_mulSupport_subset _ hsub_supp]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    simp only [Units.val_zpow_eq_zpow_val, HeightOneSpectrum.coe_unitOfPrime, map_zpow₀,
      FractionalIdeal.coeIdeal_absNorm, Rat.cast_zpow, Rat.cast_natCast]
  rw [hnorm_lhs, hnorm_rhs]
  have hfin_prod :
      (∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖((b : FiniteAdeleRing (𝓞 K) K) v)‖) =
      (∏ᶠ v : HeightOneSpectrum (𝓞 K),
        ((Ideal.absNorm v.asIdeal : ℝ) ^ FiniteAdeleRing.adicOrd b v)⁻¹) := by
    refine finprod_congr fun v ↦ ?_
    have hne : ((b : FiniteAdeleRing (𝓞 K) K) v) ≠ 0 :=
      FiniteAdeleRing.coe_units_apply_ne_zero b v
    rw [FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hne, FiniteAdeleRing.adicOrd_def,
      zpow_neg, inv_inv]
  rw [hfin_prod, finprod_inv_distrib]

/-- For an idele `g : IdeleGroup (𝓞 K) K`, its idelic norm factors as
`|g|_K = mixedEmbedding.norm (ringEquiv_mixedSpace K g.1) * |toFiniteIdele g|_fin`. -/
theorem ideleNormReal_eq_mixedNorm_mul_finite (g : IdeleGroup (𝓞 K) K) :
    ideleNormReal K g =
      mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K (g : AdeleRing (𝓞 K) K).1) *
        finiteIdeleNormReal (IdeleGroup.toFiniteIdele (𝓞 K) K g) := by
  rw [ideleNormReal_def, coe_ideleNorm, finiteIdeleNormReal, ideleNormReal_def, coe_ideleNorm]
  have hinf1 : (∏ w : InfinitePlace K,
      completionNormalizedAbsValue w (w.ideleInfiniteCoord
        (IdeleGroup.ofFiniteIdele (𝓞 K) K (IdeleGroup.toFiniteIdele (𝓞 K) K g)))) = 1 :=
    Finset.prod_eq_one fun w _ ↦ by simp
  rw [hinf1, one_mul]
  congr 1
  · rw [InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
      InfiniteAdeleRing.mixedEmbedding_norm_ringEquiv_mixedSpace, InfiniteAdeleRing.norm_def]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    simp [completionNormalizedAbsValue_apply, InfinitePlace.coe_ideleInfiniteCoord]
  · refine finprod_congr fun v ↦ ?_
    rw [HeightOneSpectrum.coe_ideleFiniteCoord, HeightOneSpectrum.coe_ideleFiniteCoord,
      IdeleGroup.coe_ofFiniteIdele, IdeleGroup.coe_toFiniteIdele]

/-- For a finite idele `b`, the elements `q ∈ K` whose diagonal finite adele lies in
`b * integralAdeles` are precisely the elements of the fractional ideal `toFractionalIdeal b`. -/
theorem algebraMap_mem_mul_integralAdeles_iff (b : (FiniteAdeleRing (𝓞 K) K)ˣ) (q : K) :
    (b⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * algebraMap K (FiniteAdeleRing (𝓞 K) K) q ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K ↔
      q ∈ (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) := by
  by_cases hq : q = 0
  · subst hq
    simp only [map_zero, mul_zero]
    exact ⟨fun _ ↦ FractionalIdeal.zero_mem _, fun _ ↦ zero_mem _⟩
  · let u : Kˣ := Units.mk0 q hq
    have hmul : (b⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * algebraMap K (FiniteAdeleRing (𝓞 K) K) q =
        ((b⁻¹ * FiniteAdeleRing.unitEmbedding (𝓞 K) K u : (FiniteAdeleRing (𝓞 K) K)ˣ) :
          FiniteAdeleRing (𝓞 K) K) := rfl
    rw [hmul, ← FiniteAdeleRing.toFractionalIdeal_le_one_iff, map_mul, map_inv,
      FiniteAdeleRing.toFractionalIdeal_unitEmbedding, Units.val_mul, Units.val_inv_eq_inv_val]
    have hI : (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 :=
      (FiniteAdeleRing.toFractionalIdeal b).ne_zero
    have hle_iff :
        (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
            (toPrincipalIdeal (𝓞 K) K u : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 ↔
          (toPrincipalIdeal (𝓞 K) K u : FractionalIdeal (𝓞 K)⁰ K) ≤
            (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) := by
      constructor
      · intro h
        calc (toPrincipalIdeal (𝓞 K) K u : FractionalIdeal (𝓞 K)⁰ K)
            = (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) *
                ((FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
                  (toPrincipalIdeal (𝓞 K) K u : FractionalIdeal (𝓞 K)⁰ K)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hI, one_mul]
          _ ≤ (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) * 1 :=
              mul_le_mul_right h _
          _ = (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) := mul_one _
      · intro h
        calc (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
              (toPrincipalIdeal (𝓞 K) K u : FractionalIdeal (𝓞 K)⁰ K)
            ≤ (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K)⁻¹ *
                (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) :=
              mul_le_mul_right h _
          _ = 1 := inv_mul_cancel₀ hI
    rw [hle_iff, coe_toPrincipalIdeal, Units.val_mk0, FractionalIdeal.spanSingleton_le_iff_mem]

variable (K) in
/-- The fractional ideal `dual ℤ ℚ 1` (inverse different) is nonzero. -/
theorem dual_one_ne_zero :
    FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
  intro h0
  have h1 : (1 : K) ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [FractionalIdeal.mem_dual one_ne_zero]
    intro a ha
    rw [FractionalIdeal.mem_one_iff] at ha
    obtain ⟨b, rfl⟩ := ha
    rw [Algebra.traceForm_apply, one_mul]
    exact IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_trace b.property)
  rw [h0] at h1
  simp at h1

variable (K) in
/-- The absolute norm of the inverse different `dual ℤ ℚ 1` equals `|d_K|⁻¹`. -/
theorem absNorm_dual_one :
    ((FractionalIdeal.absNorm
      (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) : ℚ) : ℝ) =
      (|(discr K : ℝ)|)⁻¹ := by
  let I : (FractionalIdeal (𝓞 K)⁰ K)ˣ := 1
  let J : (FractionalIdeal (𝓞 K)⁰ K)ˣ := Units.mk0 _ (dual_one_ne_zero K)
  have hcov := covolume_idealLattice_dual (I := I) (J := J) rfl
  rw [covolume_idealLattice, covolume_idealLattice] at hcov
  have hI : ((FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ) = 1 := by
    simp [I]
  have hD_pos : 0 < Real.sqrt |(discr K : ℝ)| :=
    Real.sqrt_pos.mpr (abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K)))
  have h2_pos : 0 < (2 : ℝ) ^ nrComplexPlaces K := pow_pos two_pos _
  have h4 : (4 ^ nrComplexPlaces K : ℝ) = (2 ^ nrComplexPlaces K : ℝ) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  rw [hI, one_mul] at hcov
  set a : ℝ := ((FractionalIdeal.absNorm (J : FractionalIdeal (𝓞 K)⁰ K) : ℚ) : ℝ)
  set c : ℝ := (2 : ℝ) ^ nrComplexPlaces K
  set s : ℝ := Real.sqrt |(discr K : ℝ)|
  have hc_ne : c ≠ 0 := h2_pos.ne'
  have hs_ne : s ≠ 0 := hD_pos.ne'
  have hcov' : a * c⁻¹ * s = (c ^ 2)⁻¹ * (c⁻¹ * s)⁻¹ := by
    simpa only [a, c, s, h4, inv_pow] using hcov
  have ha_eq : a = (s ^ 2)⁻¹ := by
    have hmul : a * (c⁻¹ * s) = (c ^ 2)⁻¹ * (c⁻¹ * s)⁻¹ := by linarith
    have h1 : a = (c ^ 2)⁻¹ * (c⁻¹ * s)⁻¹ * (c⁻¹ * s)⁻¹ := by
      rw [← hmul, mul_assoc, mul_inv_cancel₀ (mul_ne_zero (inv_ne_zero hc_ne) hs_ne), mul_one]
    rw [h1]
    field_simp [hc_ne, hs_ne]
  have hs2 : s ^ 2 = |(discr K : ℝ)| := Real.sq_sqrt (abs_nonneg _)
  have hJval : (J : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) := rfl
  rw [← hJval]
  simpa only [a, hs2] using ha_eq

variable (K) in
/-- A fixed finite idele `differentFiniteIdele K` whose fractional ideal is the inverse different
`FractionalIdeal.dual ℤ ℚ 1`. -/
def differentFiniteIdele : (FiniteAdeleRing (𝓞 K) K)ˣ :=
  (FiniteAdeleRing.toFractionalIdeal_surjective
    (Units.mk0 _ (dual_one_ne_zero K))).choose

variable (K) in
theorem toFractionalIdeal_differentFiniteIdele :
    (FiniteAdeleRing.toFractionalIdeal (differentFiniteIdele K) : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) :=
  congrArg Units.val (FiniteAdeleRing.toFractionalIdeal_surjective
    (Units.mk0 _ (dual_one_ne_zero K))).choose_spec

variable (K) in
/-- The finite idele norm of `differentFiniteIdele K` is `|d_K|`. -/
theorem finiteIdeleNormReal_differentFiniteIdele :
    finiteIdeleNormReal (differentFiniteIdele K) = |(discr K : ℝ)| := by
  rw [finiteIdeleNormReal_eq_inv_absNorm, toFractionalIdeal_differentFiniteIdele,
    absNorm_dual_one, inv_inv]

/-- The dual fractional ideal of `toFractionalIdeal b` is
`toFractionalIdeal (differentFiniteIdele K * b⁻¹)`. -/
theorem toFractionalIdeal_different_mul_inv (b : (FiniteAdeleRing (𝓞 K) K)ˣ) :
    (FiniteAdeleRing.toFractionalIdeal (differentFiniteIdele K * b⁻¹) :
        FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ
        (FiniteAdeleRing.toFractionalIdeal b : FractionalIdeal (𝓞 K)⁰ K) := by
  rw [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val,
    toFractionalIdeal_differentFiniteIdele]
  exact (FractionalIdeal.dual_eq_mul_inv ℤ ℚ _).symm

/-! ### 2. Strong Approximation and Canonical Finite-Adelic Additive Character -/

/-- Strong approximation modulo `b · 𝒪̂_K`: for any finite idele `b` and any finite adele `x`,
there exists `q ∈ K` such that `b⁻¹ * (x - algebraMap K 𝔸_K^fin q) ∈ 𝒪̂_K`. -/
theorem exists_sub_algebraMap_mem_mul_integralAdeles (b : (FiniteAdeleRing (𝓞 K) K)ˣ)
    (x : FiniteAdeleRing (𝓞 K) K) :
    ∃ q : K, (b⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        (x - algebraMap K (FiniteAdeleRing (𝓞 K) K) q) ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  classical
  have hfb : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      Valued.v ((b : FiniteAdeleRing (𝓞 K) K) v) = 1 :=
    FiniteAdeleRing.eventually_valued_coe_units_apply_eq_one b
  have hfx : ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite,
      x v ∈ v.adicCompletionIntegers K := x.property
  let S : Finset (HeightOneSpectrum (𝓞 K)) :=
    ((Filter.eventually_cofinite.mp hfb).union (Filter.eventually_cofinite.mp hfx)).toFinset
  let n : HeightOneSpectrum (𝓞 K) → ℕ := fun v ↦
    Int.toNat (max 0 (FiniteAdeleRing.adicOrd b v))
  obtain ⟨q, hqS, hqall⟩ :=
    FiniteAdeleRing.exists_forall_valued_sub_le_and_forall_valued_sub_le_one x S n
  refine ⟨q, FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ ?_⟩
  rw [HeightOneSpectrum.mem_adicCompletionIntegers, FiniteAdeleRing.mul_apply, map_mul,
    FiniteAdeleRing.valued_coe_units_inv_apply, FiniteAdeleRing.sub_apply]
  have halg : (algebraMap K (FiniteAdeleRing (𝓞 K) K) q) v =
      algebraMap K (v.adicCompletion K) q := rfl
  rw [halg]
  have hsub : Valued.v (x v - algebraMap K (v.adicCompletion K) q) =
      Valued.v (algebraMap K (v.adicCompletion K) q - x v) := by
    rw [← Valuation.map_neg, neg_sub]
  rw [hsub]
  have hbv : Valued.v ((b : FiniteAdeleRing (𝓞 K) K) v) ≠ 0 :=
    FiniteAdeleRing.valued_coe_units_apply_ne_zero b v
  have hlog_b : Valued.v ((b : FiniteAdeleRing (𝓞 K) K) v) =
      WithZero.exp (-FiniteAdeleRing.adicOrd b v) := by
    rw [FiniteAdeleRing.adicOrd_def, neg_neg, WithZero.exp_log hbv]
  by_cases hv : v ∈ S
  · have h1 := hqS v hv
    have h2 : WithZero.exp (-(n v : ℤ)) ≤ WithZero.exp (-FiniteAdeleRing.adicOrd b v) := by
      rw [WithZero.exp_le_exp]
      dsimp only [n]
      omega
    calc (Valued.v ((b : FiniteAdeleRing (𝓞 K) K) v))⁻¹ *
            Valued.v (algebraMap K (v.adicCompletion K) q - x v)
        ≤ (Valued.v ((b : FiniteAdeleRing (𝓞 K) K) v))⁻¹ *
            WithZero.exp (-(n v : ℤ)) := mul_le_mul_right h1 _
      _ ≤ (Valued.v ((b : FiniteAdeleRing (𝓞 K) K) v))⁻¹ *
            Valued.v ((b : FiniteAdeleRing (𝓞 K) K) v) := by
          rw [hlog_b]; exact mul_le_mul_right h2 _
      _ = 1 := inv_mul_cancel₀ hbv
  · have hv1 : Valued.v ((b : FiniteAdeleRing (𝓞 K) K) v) = 1 := by
      by_contra hne
      exact hv ((Set.Finite.mem_toFinset _).mpr (Or.inl hne))
    rw [hv1, inv_one, one_mul]
    exact hqall v

/-- The canonical unitary additive character `ψ_fin : 𝔸_K^fin → ℂ` on the finite adeles of `K`.
It is locally constant (trivial on the compact open subgroup `differentFiniteIdele K * 𝒪̂_K`) and
satisfies `ψ_fin (algebraMap K 𝔸_K^fin q) = exp (2πi Tr_{K/ℚ}(q))` for every `q ∈ K`. -/
def finiteAddChar (x : FiniteAdeleRing (𝓞 K) K) : ℂ :=
  let q : K := (exists_sub_algebraMap_mem_mul_integralAdeles (differentFiniteIdele K) x).choose
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Algebra.trace ℚ K q : ℂ))

/-- Any element `r ∈ FractionalIdeal.dual ℤ ℚ 1` has integer trace `Tr_{K/ℚ}(r) ∈ ℤ`. -/
theorem exists_int_trace_of_mem_dual_one {r : K}
    (hr : r ∈ FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K)) :
    ∃ m : ℤ, Algebra.trace ℚ K r = m := by
  have h := (FractionalIdeal.mem_dual one_ne_zero).mp hr 1 (FractionalIdeal.one_mem_one _)
  rw [Algebra.traceForm_apply, mul_one] at h
  obtain ⟨m, hm⟩ := h
  exact ⟨m, by simpa using hm.symm⟩

/-- `finiteAddChar x` is independent of the choice of strong-approximation representative `q ∈ K`
with `x - algebraMap q ∈ differentFiniteIdele K * 𝒪̂_K`. -/
theorem finiteAddChar_eq_of_sub_mem {x : FiniteAdeleRing (𝓞 K) K} {q : K}
    (hq : ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        (x - algebraMap K (FiniteAdeleRing (𝓞 K) K) q) ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K) :
    finiteAddChar x =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Algebra.trace ℚ K q : ℂ)) := by
  set q₀ := (exists_sub_algebraMap_mem_mul_integralAdeles (differentFiniteIdele K) x).choose
  have hq₀ :=
    (exists_sub_algebraMap_mem_mul_integralAdeles (differentFiniteIdele K) x).choose_spec
  have hdiff : ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
      algebraMap K (FiniteAdeleRing (𝓞 K) K) (q₀ - q) ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K := by
    have heq : ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        algebraMap K (FiniteAdeleRing (𝓞 K) K) (q₀ - q) =
        ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (x - algebraMap K (FiniteAdeleRing (𝓞 K) K) q) -
        ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (x - algebraMap K (FiniteAdeleRing (𝓞 K) K) q₀) := by
      rw [map_sub]; ring
    rw [heq]
    exact sub_mem hq hq₀
  rw [algebraMap_mem_mul_integralAdeles_iff, toFractionalIdeal_differentFiniteIdele] at hdiff
  obtain ⟨m, hm⟩ := exists_int_trace_of_mem_dual_one hdiff
  change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Algebra.trace ℚ K q₀ : ℂ)) =
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Algebra.trace ℚ K q : ℂ))
  have htr : (Algebra.trace ℚ K q₀ : ℂ) = (Algebra.trace ℚ K q : ℂ) + (m : ℂ) := by
    have : Algebra.trace ℚ K q₀ - Algebra.trace ℚ K q = (m : ℚ) := by
      rw [← map_sub, hm]
    have hq_eq : Algebra.trace ℚ K q₀ = Algebra.trace ℚ K q + (m : ℚ) := by linarith
    exact_mod_cast hq_eq
  rw [htr, mul_add, Complex.exp_add]
  have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (m : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) =
      (m : ℂ) * (2 * Real.pi * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [hexp1, mul_one]

@[simp, grind =]
theorem finiteAddChar_algebraMap (q : K) :
    finiteAddChar (algebraMap K (FiniteAdeleRing (𝓞 K) K) q) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (Algebra.trace ℚ K q : ℂ)) :=
  finiteAddChar_eq_of_sub_mem (by simp)

@[simp, grind =]
theorem finiteAddChar_zero : finiteAddChar (0 : FiniteAdeleRing (𝓞 K) K) = 1 := by
  simpa using finiteAddChar_algebraMap (K := K) 0

theorem finiteAddChar_add (x y : FiniteAdeleRing (𝓞 K) K) :
    finiteAddChar (x + y) = finiteAddChar x * finiteAddChar y := by
  obtain ⟨q₁, hq₁⟩ := exists_sub_algebraMap_mem_mul_integralAdeles (differentFiniteIdele K) x
  obtain ⟨q₂, hq₂⟩ := exists_sub_algebraMap_mem_mul_integralAdeles (differentFiniteIdele K) y
  have h12 : ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
      ((x + y) - algebraMap K (FiniteAdeleRing (𝓞 K) K) (q₁ + q₂)) ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K := by
    have heq : ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        ((x + y) - algebraMap K (FiniteAdeleRing (𝓞 K) K) (q₁ + q₂)) =
        ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (x - algebraMap K (FiniteAdeleRing (𝓞 K) K) q₁) +
        ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (y - algebraMap K (FiniteAdeleRing (𝓞 K) K) q₂) := by
      rw [map_add]; ring
    rw [heq]
    exact add_mem hq₁ hq₂
  rw [finiteAddChar_eq_of_sub_mem h12, finiteAddChar_eq_of_sub_mem hq₁,
    finiteAddChar_eq_of_sub_mem hq₂, map_add, Rat.cast_add, mul_add, Complex.exp_add]

theorem finiteAddChar_eq_one_of_mem_different {x : FiniteAdeleRing (𝓞 K) K}
    (hx : ((differentFiniteIdele K)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * x ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K) :
    finiteAddChar x = 1 := by
  have h := finiteAddChar_eq_of_sub_mem (x := x) (q := 0) (by simpa using hx)
  simpa using h

theorem norm_finiteAddChar (x : FiniteAdeleRing (𝓞 K) K) : ‖finiteAddChar x‖ = 1 := by
  obtain ⟨q, hq⟩ := exists_sub_algebraMap_mem_mul_integralAdeles (differentFiniteIdele K) x
  rw [finiteAddChar_eq_of_sub_mem hq, Complex.norm_exp]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * (Algebra.trace ℚ K q : ℂ)).re = 0 := by
    simp [Complex.mul_re]
  rw [hre, Real.exp_zero]

/-- `finiteAddChar` is locally constant (hence continuous) on `FiniteAdeleRing (𝓞 K) K`. -/
theorem isLocallyConstant_finiteAddChar :
    IsLocallyConstant (finiteAddChar (K := K)) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  let d := differentFiniteIdele K
  let U : Set (FiniteAdeleRing (𝓞 K) K) :=
    (fun y ↦ (d⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y - x)) ⁻¹'
      (FiniteAdeleRing.integralAdeles (𝓞 K) K : Set (FiniteAdeleRing (𝓞 K) K))
  have hU_open : IsOpen U :=
    (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage
      (continuous_const.mul (continuous_id.sub continuous_const))
  have hxU : x ∈ U := by
    change (d⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (x - x) ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K
    simp
  filter_upwards [hU_open.mem_nhds hxU] with y hy
  have hyx : y = x + (y - x) := by abel
  rw [hyx, finiteAddChar_add, finiteAddChar_eq_one_of_mem_different hy, mul_one]

theorem continuous_finiteAddChar : Continuous (finiteAddChar (K := K)) :=
  isLocallyConstant_finiteAddChar.continuous

/-! ### 3. Self-Dual Archimedean Trace Fourier Transform -/

/-- Multiplication in `mixedSpace K` is symmetric for the trace pairing
`mixedInner K x (traceToEuclidean K y)`. -/
theorem mixedInner_mul_traceToEuclidean (u x y : mixedSpace K) :
    mixedInner K (u * x) (traceToEuclidean K y) =
      mixedInner K x (traceToEuclidean K (u * y)) := by
  rw [mixedInner_def, mixedInner_def]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp [mul_assoc, mul_left_comm]
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Prod.snd_mul, Pi.mul_apply, traceToEuclidean_apply_isComplex, map_mul,
      Complex.conj_ofNat, Complex.conj_conj]
    congr 1
    ring

section
attribute [local instance 10] Classical.propDecidable

/-- Scaling an archimedean Schwartz function by a unit `u : (InfiniteAdeleRing K)ˣ`:
`x ↦ φ (ringEquiv_mixedSpace K u * x)`. -/
def scaleMixedSchwartz (u : (InfiniteAdeleRing K)ˣ) (φ : 𝓢(mixedSpace K, ℂ)) :
    𝓢(mixedSpace K, ℂ) :=
  let u_mixed : mixedSpace K :=
    InfiniteAdeleRing.ringEquiv_mixedSpace K (u : InfiniteAdeleRing K)
  let u_inv : mixedSpace K :=
    InfiniteAdeleRing.ringEquiv_mixedSpace K
      ((u⁻¹ : (InfiniteAdeleRing K)ˣ) : InfiniteAdeleRing K)
  let e : mixedSpace K ≃L[ℝ] mixedSpace K :=
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun x ↦ u_mixed * x
        invFun := fun x ↦ u_inv * x
        map_add' := fun x y ↦ mul_add _ _ _
        map_smul' := fun r x ↦ by simp [Algebra.smul_def, mul_left_comm]
        left_inv := fun x ↦ by
          dsimp only [u_mixed, u_inv]
          rw [← mul_assoc, ← map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, map_one,
            one_mul]
        right_inv := fun x ↦ by
          dsimp only [u_mixed, u_inv]
          rw [← mul_assoc, ← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one,
            one_mul] }
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ

@[simp, grind =]
theorem scaleMixedSchwartz_apply (u : (InfiniteAdeleRing K)ˣ) (φ : 𝓢(mixedSpace K, ℂ))
    (x : mixedSpace K) :
    scaleMixedSchwartz u φ x =
      φ (InfiniteAdeleRing.ringEquiv_mixedSpace K (u : InfiniteAdeleRing K) * x) := by rfl

/-- The self-dual archimedean Fourier transform on `𝓢(mixedSpace K, ℂ)`:
`(archFourierSchwartz φ)(y) = 2^{r₂} * mixedFourier K φ (traceToEuclidean K y)`. -/
def archFourierSchwartz (φ : 𝓢(mixedSpace K, ℂ)) : 𝓢(mixedSpace K, ℂ) :=
  let c : ℂ := ((2 : ℝ) ^ nrComplexPlaces K : ℝ)
  let e := euclidean.toMixed K
  let φ_euc : 𝓢(euclidean.mixedSpace K, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ
  let fhat_euc : 𝓢(euclidean.mixedSpace K, ℂ) :=
    SchwartzMap.fourierTransformCLM ℂ φ_euc
  let fhat_mixed : 𝓢(mixedSpace K, ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e.symm fhat_euc
  c • SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (traceToEuclidean K) fhat_mixed

theorem archFourierSchwartz_apply (φ : 𝓢(mixedSpace K, ℂ)) (y : mixedSpace K) :
    archFourierSchwartz φ y =
      ((2 : ℝ) ^ nrComplexPlaces K : ℂ) * mixedFourier K φ (traceToEuclidean K y) := by
  classical
  unfold archFourierSchwartz
  simp only [_root_.smul_apply, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    SchwartzMap.fourierTransformCLM_apply]
  push_cast
  congr 1
  have h := mixedFourier_toMixed K (⇑φ) ((euclidean.toMixed K).symm (traceToEuclidean K y))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  rw [h]
  rfl

/-- `archFourierSchwartz` is additive. -/
theorem archFourierSchwartz_add (φ ψ : 𝓢(mixedSpace K, ℂ)) :
    archFourierSchwartz (φ + ψ) = archFourierSchwartz φ + archFourierSchwartz ψ := by
  classical
  ext y
  rw [_root_.add_apply, archFourierSchwartz_apply, archFourierSchwartz_apply,
    archFourierSchwartz_apply, ← mul_add]
  congr 1
  rw [mixedFourier_apply, mixedFourier_apply, mixedFourier_apply]
  have hadd : (fun x : mixedSpace K ↦ 𝐞 (-mixedInner K x (traceToEuclidean K y)) •
      (φ + ψ) x) = fun x ↦ 𝐞 (-mixedInner K x (traceToEuclidean K y)) • φ x +
        𝐞 (-mixedInner K x (traceToEuclidean K y)) • ψ x :=
    funext fun x ↦ by rw [_root_.add_apply, smul_add]
  rw [hadd]
  have hint : ∀ f : 𝓢(mixedSpace K, ℂ),
      Integrable (fun x : mixedSpace K ↦
        𝐞 (-mixedInner K x (traceToEuclidean K y)) • f x) volume := fun f ↦ by
    have hnorm : ∀ x : mixedSpace K,
        ‖𝐞 (-mixedInner K x (traceToEuclidean K y)) • f x‖ = ‖f x‖ := fun x ↦ by
      rw [Circle.smul_def, smul_eq_mul, norm_mul, Circle.norm_coe, one_mul]
    refine (f.integrable.norm).mono' ?_ (Filter.Eventually.of_forall fun x ↦ (hnorm x).le)
    have hcont : Continuous fun x : mixedSpace K ↦
        𝐞 (-mixedInner K x (traceToEuclidean K y)) • f x := by
      have hlin : Continuous fun x : mixedSpace K ↦ mixedInner K x (traceToEuclidean K y) :=
        ((mixedInnerBilin K).flip (traceToEuclidean K y)).continuous_of_finiteDimensional.congr
          fun x ↦ by simp [LinearMap.flip_apply, mixedInnerBilin_apply]
      exact (Real.continuous_fourierChar.comp hlin.neg).smul f.continuous
    exact hcont.aestronglyMeasurable
  exact integral_add (hint φ) (hint ψ)

/-- `archFourierSchwartz` is `ℂ`-homogeneous. -/
theorem archFourierSchwartz_smul (c : ℂ) (φ : 𝓢(mixedSpace K, ℂ)) :
    archFourierSchwartz (c • φ) = c • archFourierSchwartz φ := by
  classical
  ext y
  rw [_root_.smul_apply, smul_eq_mul, archFourierSchwartz_apply, archFourierSchwartz_apply,
    mixedFourier_apply, mixedFourier_apply]
  have hsmul : (fun x : mixedSpace K ↦ 𝐞 (-mixedInner K x (traceToEuclidean K y)) • (c • φ) x) =
      fun x ↦ c • (𝐞 (-mixedInner K x (traceToEuclidean K y)) • φ x) :=
    funext fun x ↦ by rw [_root_.smul_apply, smul_comm]
  rw [hsmul, integral_smul, smul_eq_mul]
  ring

/-- Self-duality of `archFourierSchwartz`: applying it twice evaluates to `φ (-x)`. -/
theorem archFourierSchwartz_archFourierSchwartz (φ : 𝓢(mixedSpace K, ℂ)) (x : mixedSpace K) :
    archFourierSchwartz (archFourierSchwartz φ) x = φ (-x) := by
  classical
  rw [archFourierSchwartz_apply]
  have hfun : (⇑(archFourierSchwartz φ) : mixedSpace K → ℂ) =
      fun y ↦ ((2 : ℝ) ^ nrComplexPlaces K : ℂ) *
        mixedFourier K (⇑φ) (traceToEuclidean K y) :=
    funext (archFourierSchwartz_apply φ)
  rw [hfun, mixedFourier_apply]
  simp_rw [Circle.smul_def, smul_eq_mul, ← mul_assoc,
    mul_comm ((𝐞 _ : Circle) : ℂ) ((2 : ℝ) ^ nrComplexPlaces K : ℂ), mul_assoc]
  rw [integral_const_mul, ← mul_assoc]
  let T : mixedSpace K ≃L[ℝ] mixedSpace K := traceToEuclidean K
  have hdet_abs : |LinearMap.det (T : mixedSpace K →ₗ[ℝ] mixedSpace K)| = 4 ^ nrComplexPlaces K :=
    abs_det_traceToEuclidean K
  have hdet_ne : LinearMap.det (T : mixedSpace K →ₗ[ℝ] mixedSpace K) ≠ 0 := by
    rw [← abs_ne_zero, hdet_abs]
    positivity
  have hT_self : ∀ y : mixedSpace K,
      mixedInner K y (T x) = mixedInner K (T y) x := fun y ↦ by
    change mixedInner K y (traceToEuclidean K x) = mixedInner K (traceToEuclidean K y) x
    rw [mixedInner_comm K (traceToEuclidean K y) x, mixedInner_def, mixedInner_def]
    congr 1
    · refine Finset.sum_congr rfl fun w _ ↦ by simp [mul_comm]
    · refine Finset.sum_congr rfl fun w _ ↦ by
        simp only [traceToEuclidean_apply_isComplex, map_mul, Complex.conj_ofNat,
          Complex.conj_conj]
        congr 1
        ring
  have hcov : ∫ y : mixedSpace K,
      ((𝐞 (-mixedInner K y (T x)) : Circle) : ℂ) * mixedFourier K (⇑φ) (T y) =
      ((4 ^ nrComplexPlaces K : ℝ)⁻¹ : ℝ) •
        ∫ z : mixedSpace K, ((𝐞 (-mixedInner K z x) : Circle) : ℂ) * mixedFourier K (⇑φ) z := by
    have hmap : Measure.map T volume =
        ENNReal.ofReal ((4 ^ nrComplexPlaces K : ℝ)⁻¹) • (volume : Measure (mixedSpace K)) := by
      have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
        (μ := (volume : Measure (mixedSpace K))) hdet_ne
      rwa [abs_inv, hdet_abs] at h
    have hch := T.toHomeomorph.measurableEmbedding.integral_map
      (μ := (volume : Measure (mixedSpace K)))
      (fun z : mixedSpace K ↦ ((𝐞 (-mixedInner K z x) : Circle) : ℂ) * mixedFourier K (⇑φ) z)
    have hT_coe : (⇑T.toHomeomorph : mixedSpace K → mixedSpace K) = ⇑T := rfl
    rw [hT_coe, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) _))] at hch
    have heq : (fun y : mixedSpace K ↦
          ((𝐞 (-mixedInner K y (T x)) : Circle) : ℂ) * mixedFourier K (⇑φ) (T y)) =
        fun y : mixedSpace K ↦
          ((𝐞 (-mixedInner K (T y) x) : Circle) : ℂ) * mixedFourier K (⇑φ) (T y) :=
      funext fun y ↦ by rw [hT_self y]
    rw [heq]
    exact hch.symm
  rw [hcov, Complex.real_smul]
  have hinv_fourier :
      ∫ z : mixedSpace K, ((𝐞 (-mixedInner K z x) : Circle) : ℂ) * mixedFourier K (⇑φ) z =
        φ (-x) := by
    let e := euclidean.toMixed K
    obtain ⟨u, rfl⟩ := e.surjective x
    have hv := (euclidean.volumePreserving_toMixed K).integral_comp
      e.toHomeomorph.measurableEmbedding
      (fun z : mixedSpace K ↦ ((𝐞 (-mixedInner K z (e u)) : Circle) : ℂ) * mixedFourier K (⇑φ) z)
    rw [← hv]
    have hstep : (fun y : euclidean.mixedSpace K ↦
        ((𝐞 (-mixedInner K (e y) (e u)) : Circle) : ℂ) * mixedFourier K (⇑φ) (e y)) =
        fun y ↦ 𝐞 (-(inner ℝ y u)) • 𝓕 (fun w ↦ φ (e w)) y := funext fun y ↦ by
      rw [mixedInner_toMixed, mixedFourier_toMixed]; rfl
    rw [hstep]
    have hF : ∫ y : euclidean.mixedSpace K, 𝐞 (-(inner ℝ y u)) • 𝓕 (fun w ↦ φ (e w)) y =
        𝓕 (𝓕 (fun w ↦ φ (e w))) u := by
      rw [Real.fourier_eq]
    rw [hF]
    let φ_euc : 𝓢(euclidean.mixedSpace K, ℂ) :=
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ e φ
    have hφ_eq : (fun w ↦ φ (e w)) = ⇑φ_euc := rfl
    have hff : 𝓕 (𝓕 (fun w ↦ φ (e w))) u = φ_euc (-u) := by
      rw [hφ_eq]
      have h1 : (FourierTransformInv.fourierInv (𝓕 (⇑φ_euc)) : euclidean.mixedSpace K → ℂ) =
          ⇑φ_euc :=
        φ_euc.continuous.fourierInv_fourier_eq φ_euc.integrable (𝓕 φ_euc).integrable
      have h2 := congrFun h1 (-u)
      have h3 : (FourierTransformInv.fourierInv (𝓕 (⇑φ_euc)) : euclidean.mixedSpace K → ℂ) (-u) =
          𝓕 (𝓕 (⇑φ_euc)) u := by
        rw [Real.fourierInv_eq_fourier_neg, neg_neg]
      rw [← h3]
      exact h2
    simpa [φ_euc, map_neg] using hff
  rw [hinv_fourier]
  have hconst : ((2 : ℝ) ^ nrComplexPlaces K : ℂ) * ((2 : ℝ) ^ nrComplexPlaces K : ℂ) *
      (((4 ^ nrComplexPlaces K : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    have h4 : (4 : ℝ) ^ nrComplexPlaces K =
        (2 : ℝ) ^ nrComplexPlaces K * (2 : ℝ) ^ nrComplexPlaces K := by
      rw [← mul_pow]; norm_num
    have hne : ((2 : ℝ) ^ nrComplexPlaces K : ℝ) ≠ 0 := by positivity
    push_cast [h4]
    field_simp [Complex.ofReal_ne_zero.mpr hne]
  rw [← mul_assoc, hconst, one_mul]

/-! ### 4. Global Adelic Schwartz–Bruhat Space $\mathcal{S}(\mathbb{A}_K)$ -/

variable (K) in
/-- Pure-tensor generator `(arch, finCenter, finScale, finFreq)` for the global adelic
Schwartz–Bruhat space `AdelicSchwartz K`, evaluating at `(x_∞, x_fin)` to
`arch (ringEquiv_mixedSpace K x_∞) * finiteAddChar (finFreq * x_fin)` on
`finCenter + finScale · 𝒪̂_K` and `0` elsewhere. -/
structure AdelicBasisElem where
  /-- Archimedean Schwartz factor. -/
  arch : 𝓢(mixedSpace K, ℂ)
  /-- Finite-adelic coset center `c ∈ 𝔸_K^fin`. -/
  finCenter : FiniteAdeleRing (𝓞 K) K
  /-- Finite-adelic lattice scale `b ∈ (𝔸_K^fin)ˣ`. -/
  finScale : (FiniteAdeleRing (𝓞 K) K)ˣ
  /-- Finite-adelic frequency `ξ ∈ 𝔸_K^fin` giving the phase `finiteAddChar (ξ * x_fin)`. -/
  finFreq : FiniteAdeleRing (𝓞 K) K

/-- Evaluation of an `AdelicBasisElem` at an adele `x : AdeleRing (𝓞 K) K`, written via
`Set.indicator` on the clopen coset `finCenter + finScale · 𝒪̂_K`. -/
def AdelicBasisElem.eval (e : AdelicBasisElem K) (x : AdeleRing (𝓞 K) K) : ℂ :=
  let _ := Classical.propDecidable
  Set.indicator
    {y : AdeleRing (𝓞 K) K |
      ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - e.finCenter)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K}
    (fun y ↦ e.arch (InfiniteAdeleRing.ringEquiv_mixedSpace K y.1) *
      finiteAddChar (e.finFreq * y.2)) x

theorem AdelicBasisElem.eval_def (e : AdelicBasisElem K) (x : AdeleRing (𝓞 K) K) :
    e.eval x =
      let _ := Classical.propDecidable
      Set.indicator
        {y : AdeleRing (𝓞 K) K |
          ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - e.finCenter)) ∈
            FiniteAdeleRing.integralAdeles (𝓞 K) K}
        (fun y ↦ e.arch (InfiniteAdeleRing.ringEquiv_mixedSpace K y.1) *
          finiteAddChar (e.finFreq * y.2)) x := by rfl

/-- Evaluation of an `AdelicBasisElem` is continuous on `AdeleRing (𝓞 K) K`. -/
theorem AdelicBasisElem.continuous_eval (e : AdelicBasisElem K) : Continuous e.eval := by
  classical
  let S : Set (AdeleRing (𝓞 K) K) :=
    {y : AdeleRing (𝓞 K) K |
      ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - e.finCenter)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K}
  have hS_open : IsOpen S :=
    (FiniteAdeleRing.isOpen_integralAdeles (𝓞 K) K).preimage
      (continuous_const.mul (continuous_snd.sub continuous_const))
  have hS_closed : IsClosed S :=
    (FiniteAdeleRing.isClosed_integralAdeles (𝓞 K) K).preimage
      (continuous_const.mul (continuous_snd.sub continuous_const))
  have hbody : Continuous fun x : AdeleRing (𝓞 K) K ↦
      e.arch (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
        finiteAddChar (e.finFreq * x.2) :=
    (e.arch.continuous.comp
      ((InfiniteAdeleRing.continuous_ringEquiv_mixedSpace K).comp continuous_fst)).mul
      (continuous_finiteAddChar.comp (continuous_const.mul continuous_snd))
  have hfront : frontier S = ∅ := by
    rw [frontier_eq_closure_inter_closure, hS_closed.closure_eq,
      hS_open.isClosed_compl.closure_eq, Set.inter_compl_self]
  exact continuous_indicator (by rw [hfront]; intro _ h; exact h.elim) hbody.continuousOn

/-- The self-dual adelic Fourier transform of an `AdelicBasisElem`. -/
def AdelicBasisElem.fourier (e : AdelicBasisElem K) : AdelicBasisElem K where
  arch :=
    (((finiteIdeleNormReal e.finScale / Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) *
        finiteAddChar (e.finCenter * e.finFreq)) •
      archFourierSchwartz e.arch
  finCenter := -e.finFreq
  finScale := differentFiniteIdele K * e.finScale⁻¹
  finFreq := e.finCenter

/-- Evaluation of `e.fourier` at an adele `y`. -/
theorem AdelicBasisElem.eval_fourier (e : AdelicBasisElem K) (y : AdeleRing (𝓞 K) K) :
    e.fourier.eval y =
      Set.indicator
        {z : AdeleRing (𝓞 K) K |
          (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
            (z.2 + e.finFreq)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}
        (fun z ↦
          (((finiteIdeleNormReal e.finScale / Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) *
            finiteAddChar (e.finCenter * (e.finFreq + z.2))) *
          archFourierSchwartz e.arch (InfiniteAdeleRing.ringEquiv_mixedSpace K z.1)) y := by
  rw [AdelicBasisElem.eval_def]
  dsimp only [AdelicBasisElem.fourier]
  by_cases hy : (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
      (y.2 + e.finFreq)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K
  · have hy' : y ∈ {z : AdeleRing (𝓞 K) K |
        (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (z.2 - -e.finFreq)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
      simpa only [Set.mem_ofPred_eq, sub_neg_eq_add] using hy
    have hy0 : y ∈ {z : AdeleRing (𝓞 K) K |
        (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (z.2 + e.finFreq)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} := hy
    rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy0, _root_.smul_apply, smul_eq_mul,
      mul_add, finiteAddChar_add]
    ring
  · have hy' : y ∉ {z : AdeleRing (𝓞 K) K |
        (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (z.2 - -e.finFreq)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
      simpa only [Set.mem_ofPred_eq, sub_neg_eq_add] using hy
    have hy0 : y ∉ {z : AdeleRing (𝓞 K) K |
        (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (z.2 + e.finFreq)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K} := hy
    rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy0]

/-- Self-duality on generators: `e.fourier.fourier.eval x = e.eval (-x)`. -/
theorem AdelicBasisElem.eval_fourier_fourier (e : AdelicBasisElem K) (x : AdeleRing (𝓞 K) K) :
    e.fourier.fourier.eval x = e.eval (-x) := by
  rw [AdelicBasisElem.eval_fourier, AdelicBasisElem.eval_def]
  have hscale :
      differentFiniteIdele K * (differentFiniteIdele K * e.finScale⁻¹)⁻¹ = e.finScale := by
    rw [mul_inv_rev, inv_inv, mul_comm e.finScale, ← mul_assoc, mul_inv_cancel, one_mul]
  have hmem_iff :
      (((differentFiniteIdele K * e.fourier.finScale⁻¹)⁻¹ :
          (FiniteAdeleRing (𝓞 K) K)ˣ).val * (x.2 + e.fourier.finFreq)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K ↔
      ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * ((-x).2 - e.finCenter)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K := by
    change (((differentFiniteIdele K * (differentFiniteIdele K * e.finScale⁻¹)⁻¹)⁻¹ :
        (FiniteAdeleRing (𝓞 K) K)ˣ).val * (x.2 + e.finCenter)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K ↔
      ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * ((-x).2 - e.finCenter)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K
    rw [hscale]
    have hneg : (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * ((-x).2 - e.finCenter) =
        -((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (x.2 + e.finCenter)) := by
      change (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (-x.2 - e.finCenter) = _
      ring
    rw [hneg]
    exact ⟨fun h ↦ neg_mem h, fun h ↦ by simpa using neg_mem h⟩
  by_cases h1 : x ∈ {z : AdeleRing (𝓞 K) K |
      (((differentFiniteIdele K * e.fourier.finScale⁻¹)⁻¹ :
        (FiniteAdeleRing (𝓞 K) K)ˣ).val * (z.2 + e.fourier.finFreq)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K}
  · have h2 : (-x) ∈ {y : AdeleRing (𝓞 K) K |
        ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - e.finCenter)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K} := hmem_iff.mp h1
    rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
    dsimp only [AdelicBasisElem.fourier]
    rw [archFourierSchwartz_smul, _root_.smul_apply, smul_eq_mul,
      archFourierSchwartz_archFourierSchwartz]
    have hnorm : finiteIdeleNormReal (differentFiniteIdele K * e.finScale⁻¹) =
        |(discr K : ℝ)| * (finiteIdeleNormReal e.finScale)⁻¹ := by
      rw [finiteIdeleNormReal_mul, finiteIdeleNormReal_differentFiniteIdele,
        finiteIdeleNormReal_inv]
    have hD_pos : 0 < |(discr K : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero K))
    have hb_pos : 0 < finiteIdeleNormReal e.finScale := finiteIdeleNormReal_pos e.finScale
    have hscalar :
        (((finiteIdeleNormReal (differentFiniteIdele K * e.finScale⁻¹) /
            Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) *
          (((finiteIdeleNormReal e.finScale / Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) = 1 := by
      rw [hnorm, ← Complex.ofReal_mul]
      have hreal : |(discr K : ℝ)| * (finiteIdeleNormReal e.finScale)⁻¹ /
            Real.sqrt |(discr K : ℝ)| *
          (finiteIdeleNormReal e.finScale / Real.sqrt |(discr K : ℝ)|) = 1 := by
        have hsq : Real.sqrt |(discr K : ℝ)| ^ 2 = |(discr K : ℝ)| :=
          Real.sq_sqrt hD_pos.le
        have hsqrt_ne : Real.sqrt |(discr K : ℝ)| ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
        field_simp [hb_pos.ne', hsqrt_ne]
        exact hsq.symm
      rw [hreal, Complex.ofReal_one]
    have hchar :
        finiteAddChar (-e.finFreq * (e.finCenter + x.2)) *
          finiteAddChar (e.finCenter * e.finFreq) =
        finiteAddChar (e.finFreq * (-x).2) := by
      rw [← finiteAddChar_add]
      congr 1
      change -e.finFreq * (e.finCenter + x.2) + e.finCenter * e.finFreq = e.finFreq * -x.2
      ring
    have harch : e.arch (-InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) =
        e.arch (InfiniteAdeleRing.ringEquiv_mixedSpace K (-x).1) := by
      congr 1
      exact (map_neg (InfiniteAdeleRing.ringEquiv_mixedSpace K) x.1).symm
    rw [harch]
    calc (((finiteIdeleNormReal (differentFiniteIdele K * e.finScale⁻¹) /
            Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) *
            finiteAddChar (-e.finFreq * (e.finCenter + x.2))) *
          ((((finiteIdeleNormReal e.finScale / Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) *
            finiteAddChar (e.finCenter * e.finFreq)) *
            e.arch (InfiniteAdeleRing.ringEquiv_mixedSpace K (-x).1))
        = ((((finiteIdeleNormReal (differentFiniteIdele K * e.finScale⁻¹) /
            Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) *
            ((finiteIdeleNormReal e.finScale / Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ))) *
          (finiteAddChar (-e.finFreq * (e.finCenter + x.2)) *
            finiteAddChar (e.finCenter * e.finFreq)) *
          e.arch (InfiniteAdeleRing.ringEquiv_mixedSpace K (-x).1) := by ring
      _ = e.arch (InfiniteAdeleRing.ringEquiv_mixedSpace K (-x).1) *
            finiteAddChar (e.finFreq * (-x).2) := by rw [hscalar, hchar, one_mul, mul_comm]
  · have h2 : (-x) ∉ {y : AdeleRing (𝓞 K) K |
        ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - e.finCenter)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K} := mt hmem_iff.mpr h1
    rw [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2]

variable (K) in
/-- The global adelic Schwartz–Bruhat space $\mathcal{S}(\mathbb{A}_K)$ represented by finite
lists of `AdelicBasisElem K` generators. -/
structure AdelicSchwartz where
  /-- Finite list of pure-tensor adelic Schwartz–Bruhat generators. -/
  terms : List (AdelicBasisElem K)

namespace AdelicSchwartz

/-- Evaluation of `f : AdelicSchwartz K` at an adele `x : AdeleRing (𝓞 K) K`. -/
def eval (f : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) : ℂ :=
  (f.terms.map fun e ↦ e.eval x).sum

instance : CoeFun (AdelicSchwartz K) (fun _ ↦ AdeleRing (𝓞 K) K → ℂ) :=
  ⟨AdelicSchwartz.eval⟩

theorem eval_eq_sum (f : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) :
    f x = (f.terms.map fun e ↦ e.eval x).sum := by rfl

/-- Single pure-tensor element in `AdelicSchwartz K`. -/
def ofBasis (e : AdelicBasisElem K) : AdelicSchwartz K := ⟨[e]⟩

@[simp, grind =]
theorem ofBasis_apply (e : AdelicBasisElem K) (x : AdeleRing (𝓞 K) K) :
    ofBasis e x = e.eval x := by
  simp [ofBasis, eval]

/-- Zero adelic Schwartz–Bruhat function. -/
def zero : AdelicSchwartz K := ⟨[]⟩

instance : Zero (AdelicSchwartz K) := ⟨zero⟩

@[simp, grind =]
theorem zero_apply (x : AdeleRing (𝓞 K) K) : (0 : AdelicSchwartz K) x = 0 := by rfl

/-- Addition of adelic Schwartz–Bruhat functions. -/
def add (f g : AdelicSchwartz K) : AdelicSchwartz K := ⟨f.terms ++ g.terms⟩

instance : Add (AdelicSchwartz K) := ⟨add⟩

@[simp, grind =]
theorem add_apply (f g : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) :
    (f + g) x = f x + g x := by
  change ((f.terms ++ g.terms).map fun e ↦ e.eval x).sum = _
  rw [List.map_append, List.sum_append]
  rfl

/-- Scalar multiplication of an `AdelicBasisElem` by `c : ℂ`. -/
def smulBasis (c : ℂ) (e : AdelicBasisElem K) : AdelicBasisElem K :=
  { e with arch := c • e.arch }

/-- Scalar multiplication of an `AdelicSchwartz` function by `c : ℂ`. -/
def smul (c : ℂ) (f : AdelicSchwartz K) : AdelicSchwartz K :=
  ⟨f.terms.map (smulBasis c)⟩

instance : SMul ℂ (AdelicSchwartz K) := ⟨smul⟩

@[simp, grind =]
theorem smul_apply (c : ℂ) (f : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) :
    (c • f) x = c * f x := by
  change ((f.terms.map (smulBasis c)).map fun e ↦ e.eval x).sum =
    c * (f.terms.map fun e ↦ e.eval x).sum
  induction f.terms with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]
    congr 1
    rw [AdelicBasisElem.eval_def, AdelicBasisElem.eval_def]
    dsimp only [smulBasis]
    by_cases hx : x ∈ {y : AdeleRing (𝓞 K) K |
        ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - e.finCenter)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, _root_.smul_apply, smul_eq_mul,
        mul_assoc]
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

/-- Negation of an `AdelicSchwartz` function. -/
def neg (f : AdelicSchwartz K) : AdelicSchwartz K := (-1 : ℂ) • f

instance : Neg (AdelicSchwartz K) := ⟨neg⟩

@[simp, grind =]
theorem neg_apply (f : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) :
    (-f) x = -f x := by
  change ((-1 : ℂ) • f) x = -f x
  rw [smul_apply]
  ring

/-- Subtraction of `AdelicSchwartz` functions. -/
def sub (f g : AdelicSchwartz K) : AdelicSchwartz K := f + (-g)

instance : Sub (AdelicSchwartz K) := ⟨sub⟩

@[simp, grind =]
theorem sub_apply (f g : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) :
    (f - g) x = f x - g x := by
  change (f + (-g)) x = f x - g x
  rw [add_apply, neg_apply, sub_eq_add_neg]

/-- Every `f : AdelicSchwartz K` is continuous on `AdeleRing (𝓞 K) K`. -/
theorem continuous (f : AdelicSchwartz K) : Continuous (f : AdeleRing (𝓞 K) K → ℂ) := by
  change Continuous fun x ↦ (f.terms.map fun e ↦ e.eval x).sum
  induction f.terms with
  | nil => simpa using continuous_const
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons]
    exact e.continuous_eval.add ih

/-- The self-dual global adelic Fourier transform $\hat{f} \in \mathcal{S}(\mathbb{A}_K)$. -/
def fourier (f : AdelicSchwartz K) : AdelicSchwartz K :=
  ⟨f.terms.map AdelicBasisElem.fourier⟩

theorem fourier_terms (f : AdelicSchwartz K) :
    f.fourier.terms = f.terms.map AdelicBasisElem.fourier := by rfl

@[simp, grind =]
theorem fourier_ofBasis (e : AdelicBasisElem K) :
    (ofBasis e).fourier = ofBasis e.fourier := by rfl

@[simp, grind =]
theorem fourier_zero : (0 : AdelicSchwartz K).fourier = 0 := by rfl

@[simp, grind =]
theorem fourier_add (f g : AdelicSchwartz K) :
    (f + g).fourier = f.fourier + g.fourier := by
  change AdelicSchwartz.mk ((f.terms ++ g.terms).map AdelicBasisElem.fourier) = _
  rw [List.map_append]
  rfl

@[simp, grind =]
theorem fourier_smul (c : ℂ) (f : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) :
    (c • f).fourier x = c * f.fourier x := by
  change (((f.terms.map (smulBasis c)).map AdelicBasisElem.fourier).map fun e ↦ e.eval x).sum =
    c * ((f.terms.map AdelicBasisElem.fourier).map fun e ↦ e.eval x).sum
  induction f.terms with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, mul_add]
    congr 1
    rw [AdelicBasisElem.eval_fourier, AdelicBasisElem.eval_fourier]
    dsimp only [smulBasis]
    by_cases hx : x ∈ {z : AdeleRing (𝓞 K) K |
        (((differentFiniteIdele K * e.finScale⁻¹)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (z.2 + e.finFreq)) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K}
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, archFourierSchwartz_smul,
        _root_.smul_apply, smul_eq_mul]
      ring
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]

/-- Self-duality of the global adelic Fourier transform: $\hat{\hat{f}}(x) = f(-x)$. -/
theorem fourier_fourier_apply (f : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) :
    f.fourier.fourier x = f (-x) := by
  change (((f.terms.map AdelicBasisElem.fourier).map AdelicBasisElem.fourier).map
      fun e ↦ e.eval x).sum = (f.terms.map fun e ↦ e.eval (-x)).sum
  induction f.terms with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, ih, AdelicBasisElem.eval_fourier_fourier]

/-- Multiplicative dilation of an `AdelicBasisElem` by an idele `g`: `(g • e)(x) = e(g * x)`. -/
def mulActBasis (g : IdeleGroup (𝓞 K) K) (e : AdelicBasisElem K) : AdelicBasisElem K where
  arch := scaleMixedSchwartz (Units.map (MonoidHom.fst _ _) g) e.arch
  finCenter :=
    ((IdeleGroup.toFiniteIdele (𝓞 K) K g)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * e.finCenter
  finScale := (IdeleGroup.toFiniteIdele (𝓞 K) K g)⁻¹ * e.finScale
  finFreq := (IdeleGroup.toFiniteIdele (𝓞 K) K g).val * e.finFreq

/-- Multiplicative dilation of `f : AdelicSchwartz K` by an idele `g`:
`(mulAct g f)(x) = f(g * x)`. -/
def mulAct (g : IdeleGroup (𝓞 K) K) (f : AdelicSchwartz K) : AdelicSchwartz K :=
  ⟨f.terms.map (mulActBasis g)⟩

@[simp, grind =]
theorem mulAct_apply (g : IdeleGroup (𝓞 K) K) (f : AdelicSchwartz K) (x : AdeleRing (𝓞 K) K) :
    f.mulAct g x = f ((g : AdeleRing (𝓞 K) K) * x) := by
  change ((f.terms.map (mulActBasis g)).map fun e ↦ e.eval x).sum =
    (f.terms.map fun e ↦ e.eval ((g : AdeleRing (𝓞 K) K) * x)).sum
  induction f.terms with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    congr 1
    rw [AdelicBasisElem.eval_def, AdelicBasisElem.eval_def]
    dsimp only [mulActBasis]
    set gf := IdeleGroup.toFiniteIdele (𝓞 K) K g
    have h2 : ((g : AdeleRing (𝓞 K) K) * x).2 = (gf : FiniteAdeleRing (𝓞 K) K) * x.2 := by
      rw [IdeleGroup.coe_toFiniteIdele]; rfl
    have hmem : (((gf⁻¹ * e.finScale)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
        (x.2 - (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * e.finCenter)) =
        (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (((g : AdeleRing (𝓞 K) K) * x).2 - e.finCenter) := by
      have h1 : (((gf⁻¹ * e.finScale)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val) =
          (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (gf : FiniteAdeleRing (𝓞 K) K) := by
        rw [mul_inv_rev, inv_inv, Units.val_mul]
      have hcancel : (gf : FiniteAdeleRing (𝓞 K) K) *
          ((gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val) = 1 := by
        rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      rw [h1, h2]
      calc (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (gf : FiniteAdeleRing (𝓞 K) K) *
              (x.2 - (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * e.finCenter)
          = (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * ((gf : FiniteAdeleRing
              (𝓞 K) K) * x.2) -
            (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
              (((gf : FiniteAdeleRing (𝓞 K) K) * (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val) *
                e.finCenter) := by ring
        _ = (e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
              ((gf : FiniteAdeleRing (𝓞 K) K) * x.2 - e.finCenter) := by
            rw [hcancel, one_mul, mul_sub]
    by_cases hx : x ∈ {y : AdeleRing (𝓞 K) K |
        (((gf⁻¹ * e.finScale)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (y.2 - (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * e.finCenter)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K}
    · have hx' : ((g : AdeleRing (𝓞 K) K) * x) ∈ {y : AdeleRing (𝓞 K) K |
          ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - e.finCenter)) ∈
            FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
        change ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (((g : AdeleRing (𝓞 K) K) * x).2 - e.finCenter)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K
        rw [← hmem]
        exact hx
      rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx', scaleMixedSchwartz_apply]
      congr 1
      · congr 1
        rw [AdeleRing.fst_mul, map_mul]
        rfl
      · congr 1
        rw [h2]
        ring
    · have hx' : ((g : AdeleRing (𝓞 K) K) * x) ∉ {y : AdeleRing (𝓞 K) K |
          ((e.finScale⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - e.finCenter)) ∈
            FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
        intro h
        apply hx
        change (((gf⁻¹ * e.finScale)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val *
          (x.2 - (gf⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * e.finCenter)) ∈
          FiniteAdeleRing.integralAdeles (𝓞 K) K
        rw [hmem]
        exact h
      rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx']

variable (K) in
/-- The canonical Gaussian–integral-adele Schwartz–Bruhat function:
`archGaussianSchwartz 1` at `∞` times `1_{𝒪̂_K}` at the finite places. -/
def gaussian : AdelicSchwartz K :=
  ofBasis
    { arch := TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one)
      finCenter := 0
      finScale := 1
      finFreq := 0 }

variable (K) in
theorem gaussian_def :
    gaussian K = ofBasis
      { arch := TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one)
        finCenter := 0
        finScale := 1
        finFreq := 0 } := by rfl

theorem mulAct_ofBasis (g : IdeleGroup (𝓞 K) K) (e : AdelicBasisElem K) :
    (ofBasis e).mulAct g = ofBasis (mulActBasis g e) := by rfl

theorem mk_cons_eq_ofBasis_add (e : AdelicBasisElem K) (rest : List (AdelicBasisElem K)) :
    (⟨e :: rest⟩ : AdelicSchwartz K) = ofBasis e + ⟨rest⟩ := by rfl

theorem fourier_ofBasis_eq_smul (e : AdelicBasisElem K) :
    (ofBasis e).fourier =
      ((((finiteIdeleNormReal e.finScale / Real.sqrt |(discr K : ℝ)| : ℝ) : ℂ) *
        finiteAddChar (e.finCenter * e.finFreq))) •
      ofBasis ⟨archFourierSchwartz e.arch, -e.finFreq, differentFiniteIdele K * e.finScale⁻¹,
        e.finCenter⟩ := by rfl

theorem mulActBasis_arch (g : IdeleGroup (𝓞 K) K) (e : AdelicBasisElem K) :
    (mulActBasis g e).arch = scaleMixedSchwartz (Units.map (MonoidHom.fst _ _) g) e.arch := by rfl

theorem mulActBasis_finCenter (g : IdeleGroup (𝓞 K) K) (e : AdelicBasisElem K) :
    (mulActBasis g e).finCenter =
      ((IdeleGroup.toFiniteIdele (𝓞 K) K g)⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * e.finCenter := by
  rfl

theorem mulActBasis_finScale (g : IdeleGroup (𝓞 K) K) (e : AdelicBasisElem K) :
    (mulActBasis g e).finScale = (IdeleGroup.toFiniteIdele (𝓞 K) K g)⁻¹ * e.finScale := by rfl

theorem mulActBasis_finFreq (g : IdeleGroup (𝓞 K) K) (e : AdelicBasisElem K) :
    (mulActBasis g e).finFreq = (IdeleGroup.toFiniteIdele (𝓞 K) K g).val * e.finFreq := by rfl

@[simp, grind =]
theorem gaussian_apply_zero : gaussian K (0 : AdeleRing (𝓞 K) K) = 1 := by
  rw [gaussian, ofBasis_apply, AdelicBasisElem.eval_def]
  have h01 : ((0 : AdeleRing (𝓞 K) K)).1 = 0 := rfl
  have h02 : ((0 : AdeleRing (𝓞 K) K)).2 = 0 := rfl
  have hmem : (0 : AdeleRing (𝓞 K) K) ∈ {y : AdeleRing (𝓞 K) K |
      ((1⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * (y.2 - 0)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
    change ((1⁻¹ : (FiniteAdeleRing (𝓞 K) K)ˣ).val * ((0 : AdeleRing (𝓞 K) K).2 - 0)) ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K
    rw [h02]; simp
  rw [Set.indicator_of_mem hmem, h01, h02, map_zero, mul_zero, finiteAddChar_zero, mul_one,
    TauCeti.LFunctions.archGaussianSchwartz_apply, TauCeti.LFunctions.archGaussian_one]
  have hm0 : mixedInner K (0 : mixedSpace K) 0 = 0 := by
    rw [← mixedInnerBilin_apply, map_zero]
  simp [hm0]

/-- The Fourier transform of `gaussian K` at `0` equals `2^{r₂} / √|d_K|`. -/
theorem gaussian_fourier_apply_zero :
    (gaussian K).fourier (0 : AdeleRing (𝓞 K) K) =
      ((2 : ℝ) ^ nrComplexPlaces K / Real.sqrt |(discr K : ℝ)| : ℂ) := by
  rw [gaussian, fourier_ofBasis, ofBasis_apply, AdelicBasisElem.eval_fourier]
  have h01 : ((0 : AdeleRing (𝓞 K) K)).1 = 0 := rfl
  have h02 : ((0 : AdeleRing (𝓞 K) K)).2 = 0 := rfl
  have hmem : (0 : AdeleRing (𝓞 K) K) ∈ {z : AdeleRing (𝓞 K) K |
      (((differentFiniteIdele K * (1 : (FiniteAdeleRing (𝓞 K) K)ˣ)⁻¹)⁻¹ :
        (FiniteAdeleRing (𝓞 K) K)ˣ).val * (z.2 + 0)) ∈
        FiniteAdeleRing.integralAdeles (𝓞 K) K} := by
    change (((differentFiniteIdele K * (1 : (FiniteAdeleRing (𝓞 K) K)ˣ)⁻¹)⁻¹ :
      (FiniteAdeleRing (𝓞 K) K)ˣ).val * ((0 : AdeleRing (𝓞 K) K).2 + 0)) ∈
      FiniteAdeleRing.integralAdeles (𝓞 K) K
    rw [h02]; simp
  rw [Set.indicator_of_mem hmem, h01, h02, add_zero, mul_zero, finiteAddChar_zero, mul_one,
    map_zero, finiteIdeleNormReal_one, one_div, archFourierSchwartz_apply, map_zero]
  have hF : mixedFourier K
      (⇑(TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one))) 0 = 1 := by
    have hfun : (⇑(TauCeti.LFunctions.archGaussianSchwartz (K := K) 1 (fun _ ↦ zero_lt_one))) =
        TauCeti.LFunctions.archGaussian (K := K) 1 :=
      funext (TauCeti.LFunctions.archGaussianSchwartz_apply 1 (fun _ ↦ zero_lt_one))
    rw [hfun, TauCeti.LFunctions.mixedFourier_archGaussian_one,
      TauCeti.LFunctions.archGaussian_one]
    have hm0 : mixedInner K (0 : mixedSpace K) 0 = 0 := by
      rw [← mixedInnerBilin_apply, map_zero]
    simp [hm0]
  rw [hF, mul_one, Complex.ofReal_inv]
  ring

end AdelicSchwartz

end

end NumberField.IdelicZeta
