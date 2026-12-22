/-
Copyright (c) 2026 The PaperLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.MellinShift
public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.TuranPowerSum

import PaperLib.NumberTheory.ClassFieldHecke.ArtinCharacter
import PaperLib.NumberTheory.ClassFieldHecke.DedekindZeta
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.SelbergRatio
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.StarkBound
import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeZetaAux
import PaperLib.NumberTheory.NumberField.RootDiscriminant
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.NumberTheory.NumberField.Discriminant.Basic
import TauCeti.NumberTheory.ArithmeticDirichletSeries.HigherPrimePowers
import TauCeti.NumberTheory.ArithmeticDirichletSeries.NormCoeff
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Basic
import TauCeti.NumberTheory.LFunctions.Hecke.Primitive.Rat
import TauCeti.NumberTheory.NumberField.DedekindZeta
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Quadratic-Extension Reduction and Selberg Dyadic Prime Upper Bound

This module provides the sieve and effective lower bound infrastructure for the Deuring–Heilbronn
zero-repulsion theorem:

1. **Conductor lower bound** (`two_le_modulusAnalyticConductor_of_real_zero`): if a ray class
   `L`-function for `(K, 𝔪)` has a real zero `β₁ ∈ (0, 1)`, then
   `2 ≤ |d_K| * N(𝔪_f) * [K : ℚ]^[K : ℚ]`.
2. **Dyadic prime upper bound** (`deuring_prime_dyadic_bound`): combining `hecke_mellin_bounds`,
   `stark_effective_siegel_bound`, `SelbergRatio`, and the Selberg upper-bound sieve from
   `TuranPowerSum` applied to `ζ_K` (if `χ₁ = 1`) or `ζ_E` (if `χ₁ ≠ 1`, via the quadratic
   extension `E/K` cut out by `ker χ₁`), yields an explicit cutoff `Y₀ ≥ max 2 Q` with
   `Y₀ ^ (-1/8) ≤ 1 - β₁` and `log Y₀ ≤ A_Y * log Q + C_Y` above which every dyadic prime sum
   satisfies `∑_{U < N(𝔭) ≤ 2 U} r(𝔭) ≤ 160 * (1 - β₁) * U`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory Set Topology UniqueFactorizationMonoid
open scoped BigOperators nonZeroDivisors NumberField Real

attribute [local instance] Classical.propDecidable

namespace TauCeti.LFunctions

open PaperLib.LSeries

/-! ### 1. Conductor Lower Bound and Quadratic-Extension Reduction -/

private abbrev HeckeTateSpecDS (K : Type) [Field K] [NumberField K]
    (χ : PrimitiveRayClassCharacter K) (d : AnalyticLFunctionData) : Prop :=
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
  (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)

private lemma heckeLFunctionC_one_eq_dedekindZetaC_ds (K : Type) [Field K] [NumberField K]
    (𝔪 : GlobalNumberFields.Modulus K) :
    heckeLFunctionC (PrimitiveRayClassCharacter.of
      (1 : GlobalNumberFields.RayClassCharacter 𝔪)).character = dedekindZetaC K := by
  rw [PrimitiveRayClassCharacter.of_one, PrimitiveRayClassCharacter.character_one,
    heckeLFunctionC_def, dedekindZetaC_def,
    GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one]
  congr 1; funext s
  exact (TauCeti.dedekindZeta_eq_LSeries_normCoeff_one K s).symm

/-- If a ray class `L`-function for `(K, 𝔪)` has a real zero `β₁ ∈ (0, 1)`, then the analytic
conductor `Q = |d_K| * N(𝔪_f) * [K : ℚ]^[K : ℚ]` is at least `2`. -/
theorem two_le_modulusAnalyticConductor_of_real_zero
    (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
    (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ : ℝ)
    (hβ0 : 0 < β₁) (hβ1 : β₁ < 1)
    (hzero : heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0) :
    2 ≤ (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
      (Module.finrank ℚ K) ^ (Module.finrank ℚ K) := by
  set Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
    (Module.finrank ℚ K) ^ (Module.finrank ℚ K)
  have hd_pos : 0 < (NumberField.discr K).natAbs :=
    Int.natAbs_pos.mpr (NumberField.discr_ne_zero K)
  have hm_pos : 0 < Ideal.absNorm 𝔪.finitePart :=
    Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot)
  have hn_pos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hQ_pos : 0 < Q := Nat.mul_pos (Nat.mul_pos hd_pos hm_pos) (Nat.pow_pos hn_pos)
  by_contra hlt
  have hQ1 : Q = 1 := by omega
  have hdm1 : (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart = 1 :=
    Nat.eq_one_of_mul_eq_one_right hQ1
  have hd1 : (NumberField.discr K).natAbs = 1 := Nat.eq_one_of_mul_eq_one_right hdm1
  have hm1 : Ideal.absNorm 𝔪.finitePart = 1 := Nat.eq_one_of_mul_eq_one_left hdm1
  have hn1 : Module.finrank ℚ K = 1 := by
    by_contra hne
    have hpow2 : 2 ≤ (Module.finrank ℚ K) ^ (Module.finrank ℚ K) :=
      le_trans (by omega : 2 ≤ Module.finrank ℚ K) (Nat.le_self_pow hn_pos.ne' _)
    have hpow1 : (Module.finrank ℚ K) ^ (Module.finrank ℚ K) = 1 :=
      Nat.eq_one_of_mul_eq_one_left hQ1
    omega
  have hm_top : 𝔪.finitePart = ⊤ := Ideal.absNorm_eq_one_iff.mp hm1
  set L := ClassFieldTheory.rayClassField 𝔪
  have hrel : TauCeti.relDiscr (𝓞 K) (𝓞 L) = ⊤ := by
    rw [ClassFieldTheory.relDiscr_rayClassField_eq_finprod_finitePart_conductor 𝔪]
    have hall : ∀ η : GlobalNumberFields.RayClassCharacter 𝔪, η.conductor.finitePart = ⊤ := by
      intro η
      have hdvd : η.conductor.finitePart ∣ 𝔪.finitePart :=
        (GlobalNumberFields.Modulus.dvd_iff.mp η.conductor_dvd).1
      rw [hm_top, ← Ideal.one_eq_top] at hdvd
      exact Ideal.isUnit_iff.mp (isUnit_of_dvd_one hdvd)
    simp [hall, ← Ideal.one_eq_top]
  have hdiscrL : (NumberField.discr L).natAbs = 1 := by
    rw [NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr K L, hd1, one_pow, one_mul, hrel,
      ← Ideal.one_eq_top, map_one]
  have hfinL : Module.finrank ℚ L = 1 := by
    by_contra hne
    have hposL : 0 < Module.finrank ℚ L := Module.finrank_pos
    have h3 := ClassFieldTheory.three_le_natAbs_discr_of_one_lt_finrank (K := L) (by omega)
    omega
  have hfinKL : Module.finrank K L = 1 := by
    have hmul := Module.finrank_mul_finrank ℚ K L; rw [hn1, one_mul, hfinL] at hmul; exact hmul
  have hsub : Subsingleton (GlobalNumberFields.RayClassGroup 𝔪) :=
    (Nat.card_eq_one_iff_unique.mp (by rw [← ClassFieldTheory.finrank_rayClassField 𝔪, hfinKL])).1
  have hχ1 : χ₁ = 1 := MonoidHom.ext fun g ↦ by rw [Subsingleton.elim g 1, map_one, map_one]
  rw [hχ1, heckeLFunctionC_one_eq_dedekindZetaC_ds] at hzero
  have hsurj : Function.Surjective (Algebra.linearMap ℚ K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := Algebra.linearMap ℚ K)
      (by rw [Module.finrank_self, hn1])).mp (algebraMap ℚ K).injective
  let eQK : ℚ ≃ₐ[ℚ] K := AlgEquiv.ofBijective (Algebra.ofId ℚ K)
    ⟨(algebraMap ℚ K).injective, hsurj⟩
  exact dedekindZetaC_rat_ne_zero_of_Ioo hβ0 hβ1
    (by rw [dedekindZetaC_eq_of_ringEquiv eQK.toRingEquiv]; exact hzero)

private lemma heckeLFunctionC_eq_lFunction_ds {K : Type} [Field K] [NumberField K]
    {ψ : PrimitiveRayClassCharacter K} {d : AnalyticLFunctionData}
    (hspec : HeckeTateSpecDS K ψ d) : heckeLFunctionC ψ.character = lFunction d := by
  have hp_gt (s : ℂ) (hs : 1 < s.re) : d.polarOrder s = 0 := by
    by_cases h1 : ψ.character = 1
    · have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
      have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
      simp [hspec.2.2.2.2.2.2.1 h1, Ne.symm hs0, Ne.symm hs1]
    · simp [hspec.2.2.2.2.2.1 h1]
  have hγ_gt (s : ℂ) (hs : 1 < s.re) : d.gammaFactor s ≠ 0 :=
    gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (zero_lt_one.trans hs)
  rw [heckeLFunctionC_def, ← hspec.2.2.1]
  exact (HasDirichletAgreement.lFunction_eq_meromorphicContinuation hspec.2.2.2.2.2.2.2.1
    hspec.2.2.2.2.2.2.2.2.1 hp_gt hγ_gt).symm

private lemma dedekindZetaC_eq_lFunction_ds {K : Type} [Field K] [NumberField K]
    {d : AnalyticLFunctionData} (hspec : HeckeTateSpecDS K 1 d) :
    dedekindZetaC K = lFunction d := by
  have h := heckeLFunctionC_eq_lFunction_ds hspec
  rw [← PrimitiveRayClassCharacter.of_one (𝔪 := GlobalNumberFields.Modulus.one K),
    heckeLFunctionC_one_eq_dedekindZetaC_ds] at h
  exact h

private lemma dedekindZeta_eq_lFunction_of_one_lt_re_ds {K : Type} [Field K] [NumberField K]
    {d : AnalyticLFunctionData} (hspec : HeckeTateSpecDS K 1 d) {s : ℂ} (hs : 1 < s.re) :
    dedekindZetaC K s = NumberField.dedekindZeta K s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  have hs1 : s ≠ 1 := by rintro rfl; norm_num at hs
  have hpol : d.polarOrder s = 0 := by
    simp [hspec.2.2.2.2.2.2.1 PrimitiveRayClassCharacter.character_one, Ne.symm hs0, Ne.symm hs1]
  rw [dedekindZetaC_eq_lFunction_ds hspec,
    HasDirichletAgreement.lFunction_eq_LSeries hspec.2.2.2.2.2.2.2.1
      hspec.2.2.2.2.2.2.2.2.1 hs hpol
      (gammaFactor_ne_zero_of_re_pos hspec.2.2.2.1 hspec.2.2.2.2.1 (by linarith)),
    hspec.2.2.1, PrimitiveRayClassCharacter.character_one,
    GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
    TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
    TauCeti.dedekindZeta_eq_LSeries_normCoeff_one]

private lemma primeOver_absNorm_eq_of_split {K E : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]
    {𝔪 : GlobalNumberFields.Modulus K} (hadm : ClassFieldTheory.IsAdmissibleModulus K E 𝔪)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hcp : Ideal.IsPrimeTo 𝔭.asIdeal 𝔪.support)
    (hsplit : ClassFieldTheory.rayClassArtinMap 𝔪 hadm (GlobalNumberFields.idealClass 𝔪
      ⟨𝔭.asIdeal, NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
        (Ideal.isPrimeTo_iff.mp hcp)⟩) = 1)
    (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver 𝔭.asIdeal] :
    Ideal.absNorm Q = Ideal.absNorm 𝔭.asIdeal := by
  let I : GlobalNumberFields.integralIdealsPrimeTo 𝔪 :=
    ⟨𝔭.asIdeal, NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr (Ideal.isPrimeTo_iff.mp hcp)⟩
  have hord : Q.inertiaDeg (𝓞 K) = 1 := by
    rw [← ClassFieldTheory.orderOf_rayClassArtinMap_idealClass hadm I Q, hsplit, orderOf_one]
  have hpow := Ideal.absNorm_pow_inertiaDeg 𝔭.asIdeal Q
  rw [hord, pow_one] at hpow; exact hpow.symm

private lemma card_primesOver_eq_two_of_split {K E : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]
    {𝔪 : GlobalNumberFields.Modulus K} (hadm : ClassFieldTheory.IsAdmissibleModulus K E 𝔪)
    (hfinKE : Module.finrank K E = 2)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (hcp : Ideal.IsPrimeTo 𝔭.asIdeal 𝔪.support)
    (hsplit : ClassFieldTheory.rayClassArtinMap 𝔪 hadm (GlobalNumberFields.idealClass 𝔪
      ⟨𝔭.asIdeal, NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr
        (Ideal.isPrimeTo_iff.mp hcp)⟩) = 1)
    {U : ℝ} (hlo : U < (Ideal.absNorm 𝔭.asIdeal : ℝ))
    (hhi : (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U) :
    2 ≤ ((TauCeti.primesLE E (2 * U)).filter fun 𝔓 ↦
      U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ 𝔓.under (𝓞 K) = 𝔭).card := by
  let I : GlobalNumberFields.integralIdealsPrimeTo 𝔪 :=
    ⟨𝔭.asIdeal, NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr (Ideal.isPrimeTo_iff.mp hcp)⟩
  have hncard : (𝔭.asIdeal.primesOver (𝓞 E)).ncard = 2 :=
    ((ClassFieldTheory.ncard_primesOver_eq_finrank_iff_rayClassArtinMap_idealClass_eq_one
      hadm I).mpr hsplit).trans hfinKE
  have hfin : (𝔭.asIdeal.primesOver (𝓞 E)).Finite := Set.finite_of_ncard_ne_zero (by omega)
  let T : Finset (Ideal (𝓞 E)) := hfin.toFinset
  have hTcard : T.card = 2 := by rw [Set.ncard_eq_toFinset_card _ hfin] at hncard; exact hncard
  let target : Finset (HeightOneSpectrum (𝓞 E)) :=
    (TauCeti.primesLE E (2 * U)).filter fun 𝔓 ↦
      U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ 𝔓.under (𝓞 K) = 𝔭
  have hsub : T ⊆ target.image (fun 𝔓 ↦ 𝔓.asIdeal) := fun Q hQ ↦ by
    have ⟨hQprime, hQlies⟩ := hfin.mem_toFinset.mp hQ
    have hQne : Q ≠ ⊥ := fun hbot ↦ 𝔭.ne_bot (by
      rw [hQlies.over, hbot]; exact Ideal.under_bot (A := 𝓞 K) (B := 𝓞 E))
    let 𝔓 : HeightOneSpectrum (𝓞 E) := ⟨Q, hQprime, hQne⟩
    have hnorm : Ideal.absNorm 𝔓.asIdeal = Ideal.absNorm 𝔭.asIdeal :=
      @primeOver_absNorm_eq_of_split K E _ _ _ _ _ _ 𝔪 hadm 𝔭 hcp hsplit Q hQprime hQlies
    refine Finset.mem_image.mpr ⟨𝔓, Finset.mem_filter.mpr
      ⟨by rw [TauCeti.primesLE, TauCeti.mem_normLE]; simpa [hnorm] using hhi,
       by rw [hnorm]; exact hlo, HeightOneSpectrum.ext hQlies.over.symm⟩, rfl⟩
  exact hTcard ▸ (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma dyadic_dom_of_quadratic_split {K E : Type} [Field K] [NumberField K]
    [Field E] [NumberField E] [Algebra K E] [IsAbelianGalois K E]
    {𝔪 : GlobalNumberFields.Modulus K} (hadm : ClassFieldTheory.IsAdmissibleModulus K E 𝔪)
    {χ₁ : GlobalNumberFields.RayClassCharacter 𝔪} (hsq : χ₁ ^ 2 = 1)
    (ψ₁ : Gal(E/K) →* ℂˣ) (hψ₁_inj : Function.Injective ψ₁)
    (hartin_eq : ClassFieldTheory.artinRayClassCharacter hadm ψ₁ = χ₁)
    (hfinKE : Module.finrank K E = 2) {U : ℝ} (hUm : (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ U) :
    ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
      (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
        1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re else 0) ≤
    ∑' 𝔓 : HeightOneSpectrum (𝓞 E),
      (if U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * U then
        (1 : ℝ) else 0) := by
  let PK := (TauCeti.primesLE K (2 * U)).filter fun 𝔭 ↦ U < (Ideal.absNorm 𝔭.asIdeal : ℝ)
  let PE := (TauCeti.primesLE E (2 * U)).filter fun 𝔓 ↦ U < (Ideal.absNorm 𝔓.asIdeal : ℝ)
  have hmemK (𝔭 : HeightOneSpectrum (𝓞 K)) :
      𝔭 ∈ TauCeti.primesLE K (2 * U) ↔ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U := by
    rw [TauCeti.primesLE, TauCeti.mem_normLE]
  have hmemE (𝔓 : HeightOneSpectrum (𝓞 E)) :
      𝔓 ∈ TauCeti.primesLE E (2 * U) ↔ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * U := by
    rw [TauCeti.primesLE, TauCeti.mem_normLE]
  have hlhs_fin : ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
          1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re else 0) =
      ∑ 𝔭 ∈ PK, (1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re) := by
    rw [tsum_eq_sum (s := PK) fun 𝔭 h𝔭 ↦ ite_eq_right fun ⟨h1, h2⟩ ↦
      h𝔭 (Finset.mem_filter.mpr ⟨(hmemK 𝔭).mpr h2, h1⟩)]
    exact Finset.sum_congr rfl fun 𝔭 h𝔭 ↦
      ite_eq_left ⟨(Finset.mem_filter.mp h𝔭).2, (hmemK 𝔭).mp (Finset.mem_filter.mp h𝔭).1⟩
  have hrhs_fin : ∑' 𝔓 : HeightOneSpectrum (𝓞 E),
        (if U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * U then
          (1 : ℝ) else 0) = (PE.card : ℝ) := by
    rw [tsum_eq_sum (s := PE) fun 𝔓 h𝔓 ↦ ite_eq_right fun ⟨h1, h2⟩ ↦
        h𝔓 (Finset.mem_filter.mpr ⟨(hmemE 𝔓).mpr h2, h1⟩),
      Finset.sum_congr rfl fun 𝔓 h𝔓 ↦
        ite_eq_left ⟨(Finset.mem_filter.mp h𝔓).2, (hmemE 𝔓).mp (Finset.mem_filter.mp h𝔓).1⟩,
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hlhs_fin, hrhs_fin]
  have hprimeTo (𝔭 : HeightOneSpectrum (𝓞 K)) (h𝔭 : 𝔭 ∈ PK) :
      Ideal.IsPrimeTo 𝔭.asIdeal 𝔪.support := by
    rw [Ideal.isPrimeTo_asIdeal_iff]; intro hmem
    have hle : (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ (Ideal.absNorm 𝔪.finitePart : ℝ) := by
      exact_mod_cast Nat.le_of_dvd
        (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot))
        (map_dvd Ideal.absNorm ((𝔪.mem_support_iff 𝔭).mp hmem))
    linarith [(Finset.mem_filter.mp h𝔭).2]
  let PS := PK.filter fun 𝔭 ↦ χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal = 1
  have hlhs_PS : ∑ 𝔭 ∈ PK, (1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re) =
      2 * (PS.card : ℝ) := by
    have hsum_eq : ∑ 𝔭 ∈ PK, (1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re) =
        ∑ _𝔭 ∈ PS, (2 : ℝ) := by
      conv_rhs => dsimp only [PS]; rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun 𝔭 h𝔭 ↦ ?_
      have hcp := hprimeTo 𝔭 h𝔭
      have hmem : 𝔭.asIdeal ∈ GlobalNumberFields.integralIdealsPrimeTo 𝔪 :=
        NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr (Ideal.isPrimeTo_iff.mp hcp)
      have hval : χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal =
          ((χ₁ (GlobalNumberFields.idealClass 𝔪 ⟨𝔭.asIdeal, hmem⟩) : ℂˣ) : ℂ) := by
        rw [GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
          _ hcp, GlobalNumberFields.RayClassCharacter.onIdeals_apply]
      have hsq_val : (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal) ^ 2 = 1 := by
        rw [hval]
        simpa [MonoidHom.pow_apply] using congrArg (fun f : GlobalNumberFields.RayClassCharacter 𝔪 ↦
          ((f (GlobalNumberFields.idealClass 𝔪 ⟨𝔭.asIdeal, hmem⟩) : ℂˣ) : ℂ)) hsq
      rcases sq_eq_one_iff.mp hsq_val with h1 | hneg <;> [rw [h1]; rw [hneg]] <;> norm_num
    rw [hsum_eq, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hlhs_PS]
  let fib (𝔭 : HeightOneSpectrum (𝓞 K)) := PE.filter fun 𝔓 ↦ 𝔓.under (𝓞 K) = 𝔭
  have hdisj : (PS : Set (HeightOneSpectrum (𝓞 K))).PairwiseDisjoint fib :=
    fun _ _ _ _ hne ↦ Finset.disjoint_left.mpr fun _ h1 h2 ↦
      hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hsub_PE : PS.biUnion fib ⊆ PE := fun _ h𝔓 ↦
    (Finset.mem_filter.mp (Finset.mem_biUnion.mp h𝔓).choose_spec.2).1
  have hcard_le : 2 * PS.card ≤ PE.card := by
    calc 2 * PS.card = ∑ _𝔭 ∈ PS, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ 𝔭 ∈ PS, (fib 𝔭).card := Finset.sum_le_sum fun 𝔭 h𝔭 ↦ by
          rcases Finset.mem_filter.mp h𝔭 with ⟨hPK, hχval⟩
          have hcp := hprimeTo 𝔭 hPK
          have hmem : 𝔭.asIdeal ∈ GlobalNumberFields.integralIdealsPrimeTo 𝔪 :=
            NumberFieldArithmetic.mem_integralIdealsAway_iff.mpr (Ideal.isPrimeTo_iff.mp hcp)
          have hsplit : ClassFieldTheory.rayClassArtinMap 𝔪 hadm
              (GlobalNumberFields.idealClass 𝔪 ⟨𝔭.asIdeal, hmem⟩) = 1 := by
            apply hψ₁_inj
            rw [map_one, ← ClassFieldTheory.artinRayClassCharacter_apply hadm ψ₁, hartin_eq]
            apply Units.ext
            rw [← GlobalNumberFields.RayClassCharacter.onIdeals_apply,
              ← GlobalNumberFields.RayClassCharacter.toMultiplicativeIdealWeight_apply_of_isPrimeTo
                _ hcp, hχval]; rfl
          have hle2 := card_primesOver_eq_two_of_split hadm hfinKE hcp hsplit
            (Finset.mem_filter.mp hPK).2 ((hmemK 𝔭).mp (Finset.mem_filter.mp hPK).1)
          rwa [show fib 𝔭 = (TauCeti.primesLE E (2 * U)).filter fun 𝔓 ↦
              U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ 𝔓.under (𝓞 K) = 𝔭 by
            ext 𝔓; simp only [fib, PE, Finset.mem_filter, and_assoc]]
      _ = (PS.biUnion fib).card := (Finset.card_biUnion hdisj).symm
      _ ≤ PE.card := Finset.card_le_card hsub_PE
  exact_mod_cast hcard_le

private lemma quadratic_extension_of_realChar_aux
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateSpecDS K χ d)
    {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
    [Algebra K E] [IsAbelianGalois K E]
    {𝔪 : GlobalNumberFields.Modulus K} (hadm : ClassFieldTheory.IsAdmissibleModulus K E 𝔪)
    {χ₁ : GlobalNumberFields.RayClassCharacter 𝔪} (hχ₁ : χ₁ ≠ 1) (hsq : χ₁ ^ 2 = 1)
    (ψ₁ : Gal(E/K) →* ℂˣ) (hψ₁_inj : Function.Injective ψ₁)
    (hψ₁_sq : ψ₁ ^ 2 = 1) (hψ₁_ne : ψ₁ ≠ 1)
    (hartin_eq : ClassFieldTheory.artinRayClassCharacter hadm ψ₁ = χ₁)
    (hprim_eq : ClassFieldTheory.primitiveArtinCharacter K E ψ₁ =
      PrimitiveRayClassCharacter.of χ₁)
    {β₁ : ℝ} (hβ1 : β₁ < 1)
    (hzero : heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0) :
    Module.finrank ℚ E = 2 * Module.finrank ℚ K ∧
    (NumberField.discr E).natAbs ≤ (NumberField.discr K).natAbs ^ 2 * Ideal.absNorm 𝔪.finitePart ∧
    dedekindZetaC E (β₁ : ℂ) = 0 ∧
    ∀ U : ℝ, (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ U →
      ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
          1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re else 0) ≤
      ∑' 𝔓 : HeightOneSpectrum (𝓞 E),
        (if U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * U then
          (1 : ℝ) else 0) := by
  have hψ₁_pm : ∀ g : Gal(E/K), ψ₁ g = 1 ∨ ψ₁ g = -1 := fun g ↦ by
    have h2 : ((ψ₁ g : ℂˣ) : ℂ) ^ 2 = 1 := by
      simpa [MonoidHom.pow_apply] using congrArg (fun f : Gal(E/K) →* ℂˣ ↦ ((f g : ℂˣ) : ℂ)) hψ₁_sq
    exact (sq_eq_one_iff.mp h2).imp Units.ext Units.ext
  obtain ⟨g₀, hg₀_ne⟩ : ∃ g₀ : Gal(E/K), ψ₁ g₀ ≠ 1 := by
    by_contra hall; push Not at hall; exact hψ₁_ne (MonoidHom.ext hall)
  have hg₀_neg : ψ₁ g₀ = -1 := (hψ₁_pm g₀).resolve_left hg₀_ne
  have hgal_eq : ∀ g : Gal(E/K), g = 1 ∨ g = g₀ := fun g ↦
    (hψ₁_pm g).imp (fun h1 ↦ hψ₁_inj (h1.trans (map_one ψ₁).symm))
      (fun hneg ↦ hψ₁_inj (hneg.trans hg₀_neg.symm))
  have hg₀_ne1 : g₀ ≠ 1 := fun h ↦ hg₀_ne (h ▸ map_one ψ₁)
  have hcard_gal : Fintype.card Gal(E/K) = 2 := by
    have hu : (Finset.univ : Finset Gal(E/K)) = {1, g₀} := by ext g; simp [hgal_eq g]
    rw [← Finset.card_univ, hu, Finset.card_pair hg₀_ne1.symm]
  have hfinKE : Module.finrank K E = 2 := by
    rw [← IsGalois.card_aut_eq_finrank K E, Nat.card_eq_fintype_card, hcard_gal]
  have hfinQE : Module.finrank ℚ E = 2 * Module.finrank ℚ K := by
    rw [← Module.finrank_mul_finrank ℚ K E, hfinKE, mul_comm]
  have hg₀_sq : g₀ ^ 2 = 1 := hψ₁_inj (by rw [map_pow, hg₀_neg, map_one]; norm_num)
  have hchar_eq : ∀ ξ : Gal(E/K) →* ℂˣ, ξ = 1 ∨ ξ = ψ₁ := fun ξ ↦ by
    have h2 : ((ξ g₀ : ℂˣ) : ℂ) ^ 2 = 1 := by
      have h := congrArg (fun x : ℂˣ ↦ (x : ℂ)) (map_pow ξ g₀ 2)
      rw [hg₀_sq, map_one] at h; simpa using h.symm
    rcases sq_eq_one_iff.mp h2 with h1 | hneg
    · left; ext g; rcases hgal_eq g with rfl | rfl <;> [simp; simpa using h1]
    · right; ext g; rcases hgal_eq g with rfl | rfl <;> [simp; (rw [hg₀_neg]; simpa using hneg)]
  have hchar_univ : (Finset.univ : Finset (Gal(E/K) →* ℂˣ)) = {1, ψ₁} := by
    ext ξ; simp [hchar_eq ξ]
  have hdiscrE : (NumberField.discr E).natAbs ≤
      (NumberField.discr K).natAbs ^ 2 * Ideal.absNorm 𝔪.finitePart := by
    rw [NumberField.natAbs_discr_eq_pow_mul_absNorm_relDiscr K E, hfinKE]
    refine Nat.mul_le_mul_left _ ?_
    have hrel :=
      ClassFieldTheory.relDiscr_eq_prod_finiteConductor_artinHeckeCharacter (K := K) (L := E)
    rw [hchar_univ, Finset.prod_pair hψ₁_ne.symm, map_one,
      GlobalNumberFields.HeckeCharacter.finiteConductor_one, ← Ideal.one_eq_top, one_mul] at hrel
    have hcond_eq : (ClassFieldTheory.artinHeckeCharacter K E ψ₁).finiteConductor =
        χ₁.conductor.finitePart := by
      have h2 := congrArg (fun p : PrimitiveRayClassCharacter K ↦ p.conductor.finitePart) hprim_eq
      rw [ClassFieldTheory.conductor_primitiveArtinCharacter,
        PrimitiveRayClassCharacter.conductor_of] at h2
      exact (ClassFieldTheory.finiteConductor_artinHeckeCharacter ψ₁).trans h2
    rw [hrel, hcond_eq]
    exact Nat.le_of_dvd (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot))
      (map_dvd Ideal.absNorm (GlobalNumberFields.Modulus.dvd_iff.mp χ₁.conductor_dvd).1)
  obtain ⟨dE, hspecE⟩ := hHT E 1
  obtain ⟨dK, hspecK⟩ := hHT K 1
  obtain ⟨d1, hspec1⟩ := hHT K (PrimitiveRayClassCharacter.of χ₁)
  have hψχ₁_ne : (PrimitiveRayClassCharacter.of χ₁).character ≠ 1 := fun h1 ↦
    hχ₁ (by rw [← PrimitiveRayClassCharacter.induced_character_of χ₁, h1, map_one])
  have hanaE : AnalyticOnNhd ℂ (dedekindZetaC E) ({(1 : ℂ)}ᶜ) := fun s hs ↦ by
    rw [dedekindZetaC_eq_lFunction_ds hspecE]
    exact hspecE.2.2.2.2.2.2.2.2.2.2.2.2 PrimitiveRayClassCharacter.character_one s hs
  have hanaK : AnalyticOnNhd ℂ (dedekindZetaC K) ({(1 : ℂ)}ᶜ) := fun s hs ↦ by
    rw [dedekindZetaC_eq_lFunction_ds hspecK]
    exact hspecK.2.2.2.2.2.2.2.2.2.2.2.2 PrimitiveRayClassCharacter.character_one s hs
  have hana1 : AnalyticOnNhd ℂ
      (heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character) ({(1 : ℂ)}ᶜ) := fun s _ ↦ by
    rw [heckeLFunctionC_eq_lFunction_ds hspec1]
    exact (hspec1.2.2.2.2.2.2.2.2.2.2.2.1 hψχ₁_ne).analyticAt s
  have heq_gt1 : Set.EqOn (dedekindZetaC E)
      (fun s ↦ dedekindZetaC K s *
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character s) {s : ℂ | 1 < s.re} := by
    intro s hs; have hs' : 1 < s.re := hs
    have h1_eq : heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character s =
        LSeries (TauCeti.normCoeff K
          ((PrimitiveRayClassCharacter.of χ₁).character.toUnitaryIdealWeight
            |>.toIdealArithmeticFunction)) s := by
      rw [heckeLFunctionC_eq_lFunction_ds hspec1,
        HasDirichletAgreement.lFunction_eq_LSeries hspec1.2.2.2.2.2.2.2.1
          hspec1.2.2.2.2.2.2.2.2.1 hs'
          (by rw [hspec1.2.2.2.2.2.1 hψχ₁_ne]; simp)
          (gammaFactor_ne_zero_of_re_pos hspec1.2.2.2.1 hspec1.2.2.2.2.1 (by linarith)),
        hspec1.2.2.1]
    have hfac := ClassFieldTheory.dedekindZeta_eq_prod_LSeries_primitiveArtinCharacter K E hs'
    rw [hchar_univ, Finset.prod_pair hψ₁_ne.symm, ClassFieldTheory.primitiveArtinCharacter_one,
      PrimitiveRayClassCharacter.character_one,
      GlobalNumberFields.RayClassCharacter.toUnitaryIdealWeight_one,
      TauCeti.UnitaryIdealWeight.toIdealArithmeticFunction_one,
      ← TauCeti.dedekindZeta_eq_LSeries_normCoeff_one, hprim_eq] at hfac
    dsimp only
    rw [dedekindZeta_eq_lFunction_of_one_lt_re_ds hspecE hs',
      dedekindZeta_eq_lFunction_of_one_lt_re_ds hspecK hs', h1_eq, hfac]
  have hpre : IsPreconnected ({(1 : ℂ)}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (show 1 < Module.rank ℝ ℂ by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hident : Set.EqOn (dedekindZetaC E)
      (fun s ↦ dedekindZetaC K s *
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character s) ({(1 : ℂ)}ᶜ) :=
    hanaE.eqOn_of_preconnected_of_eventuallyEq (hanaK.mul hana1) hpre
      (show (2 : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) by norm_num)
      (Filter.eventually_of_mem ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by norm_num : (1 : ℝ) < (2 : ℂ).re)) heq_gt1)
  have hzeroE : dedekindZetaC E (β₁ : ℂ) = 0 := by
    have hval := hident (show (β₁ : ℂ) ∈ ({(1 : ℂ)}ᶜ : Set ℂ) from fun h ↦ by
      have hre := congrArg Complex.re h; simp at hre; linarith)
    dsimp only at hval; rw [hval, hzero, mul_zero]
  exact ⟨hfinQE, hdiscrE, hzeroE,
    fun U hUm ↦ dyadic_dom_of_quadratic_split hadm hsq ψ₁ hψ₁_inj hartin_eq hfinKE hUm⟩

private lemma exists_quadratic_extension_of_realChar
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateSpecDS K χ d)
    {K : Type} [Field K] [NumberField K] {𝔪 : GlobalNumberFields.Modulus K}
    {χ₁ : GlobalNumberFields.RayClassCharacter 𝔪} (hχ₁ : χ₁ ≠ 1) (hsq : χ₁ ^ 2 = 1)
    {β₁ : ℝ} (hβ1 : β₁ < 1)
    (hzero : heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0) :
    ∃ (E : Type) (_ : Field E) (_ : NumberField E),
      Module.finrank ℚ E = 2 * Module.finrank ℚ K ∧
      (NumberField.discr E).natAbs ≤ (NumberField.discr K).natAbs ^ 2 * Ideal.absNorm 𝔪.finitePart ∧
      dedekindZetaC E (β₁ : ℂ) = 0 ∧
      ∀ U : ℝ, (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ U →
        ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
          (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
            1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re else 0) ≤
        ∑' 𝔓 : HeightOneSpectrum (𝓞 E),
          (if U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * U then
            (1 : ℝ) else 0) := by
  let L := ClassFieldTheory.rayClassField 𝔪
  let ψ_L : Gal(L/K) →* ℂˣ := (ClassFieldTheory.rayClassFieldCharEquiv 𝔪).symm χ₁
  let E := IntermediateField.fixedField ψ_L.ker
  let ψ₁ : Gal(E/K) →* ℂˣ := ClassFieldTheory.descendToFixedFieldKer ψ_L
  have hcomp_eq : ψ₁.comp (AlgEquiv.restrictNormalHom E) = ψ_L :=
    ClassFieldTheory.descendToFixedFieldKer_comp_restrictNormalHom ψ_L
  have hcomp_val : ψ₁.comp E.val.restrictNormalHom = ψ_L := by
    rw [IntermediateField.restrictNormalHom_val]; exact hcomp_eq
  have hψ₁_inj : Function.Injective ψ₁ := ClassFieldTheory.descendToFixedFieldKer_injective ψ_L
  have hψL_sq : ψ_L ^ 2 = 1 := by rw [← map_pow, hsq, map_one]
  have hψ₁_sq : ψ₁ ^ 2 = 1 := MonoidHom.ext fun τ ↦ by
    obtain ⟨σ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
    have h1 : ψ₁ (AlgEquiv.restrictNormalHom E σ) = ψ_L σ :=
      ClassFieldTheory.descendToFixedFieldKer_restrictNormalHom_apply ψ_L σ
    simp only [MonoidHom.pow_apply, h1, MonoidHom.one_apply]
    exact congrArg (fun f : Gal(L/K) →* ℂˣ ↦ f σ) hψL_sq
  have hψ₁_ne : ψ₁ ≠ 1 := fun h1 ↦ hχ₁ <| by
    have hL1 : ψ_L = 1 := by rw [← hcomp_eq, h1]; rfl
    exact (ClassFieldTheory.rayClassFieldCharEquiv 𝔪).symm.injective (hL1.trans (map_one _).symm)
  have hadm_E : ClassFieldTheory.IsAdmissibleModulus K E 𝔪 :=
    (ClassFieldTheory.isAdmissibleModulus_rayClassField 𝔪).of_algHom E.val
  have hartin_eq : ClassFieldTheory.artinRayClassCharacter hadm_E ψ₁ = χ₁ := by
    have h1 := ClassFieldTheory.artinRayClassCharacter_comp_restrictNormalHom
      E.val (ClassFieldTheory.isAdmissibleModulus_rayClassField 𝔪) ψ₁
    rw [hcomp_val, ← ClassFieldTheory.rayClassFieldCharEquiv_eq_artinRayClassCharacter] at h1
    rw [← h1]; exact (ClassFieldTheory.rayClassFieldCharEquiv 𝔪).apply_symm_apply χ₁
  have hprim_eq : ClassFieldTheory.primitiveArtinCharacter K E ψ₁ =
      PrimitiveRayClassCharacter.of χ₁ := by
    rw [ClassFieldTheory.primitiveArtinCharacter_descendToFixedFieldKer ψ_L,
      ClassFieldTheory.primitiveArtinCharacter_rayClassFieldCharEquiv_symm 𝔪 χ₁]
  exact ⟨E, inferInstance, inferInstance,
    quadratic_extension_of_realChar_aux hHT hadm_E hχ₁ hsq ψ₁ hψ₁_inj hψ₁_sq hψ₁_ne
      hartin_eq hprim_eq hβ1 hzero⟩

/-! ### 2. Dedekind-Zeta Selberg Sieve and Dyadic Prime Upper Bound -/

private lemma normCoeff_one_im (K : Type) [Field K] [NumberField K] (m : ℕ) :
    (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).im = 0 := by
  rw [TauCeti.normCoeff_eq_sum_absNormFiber]; simp

private lemma normCoeff_one_nonneg (K : Type) [Field K] [NumberField K] (m : ℕ) :
    0 ≤ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re := by
  rw [TauCeti.normCoeff_eq_sum_absNormFiber, Complex.re_sum]
  exact Finset.sum_nonneg fun _ _ ↦ by simp

section DedekindSieve

variable {K : Type} [Field K] [NumberField K]

private lemma tsum_ideal_one_eq_tsum_normCoeff (F : ℕ → ℝ) (hF : ∀ n, 0 ≤ F n)
    (hsumN : Summable fun n : ℕ ↦
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n).re * F n) :
    Summable (fun A : (Ideal (𝓞 K))⁰ ↦ F (Ideal.absNorm (A : Ideal (𝓞 K)))) ∧
    ∑' A : (Ideal (𝓞 K))⁰, F (Ideal.absNorm (A : Ideal (𝓞 K))) =
      ∑' n : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n).re * F n := by
  have hsumA : Summable fun A : (Ideal (𝓞 K))⁰ ↦ F (Ideal.absNorm (A : Ideal (𝓞 K))) := by
    refine summable_of_sum_le (f := fun A : (Ideal (𝓞 K))⁰ ↦ F (Ideal.absNorm (A : Ideal (𝓞 K))))
      (c := ∑' n : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n).re * F n)
      (fun _ ↦ hF _) fun s ↦ ?_
    let ns : Finset ℕ := s.image fun A : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (A : Ideal (𝓞 K))
    have hsub : s ⊆ ns.biUnion (Ideal.absNormFiber (𝓞 K)) := fun A hA ↦
      Finset.mem_biUnion.mpr ⟨Ideal.absNorm (A : Ideal (𝓞 K)),
        Finset.mem_image_of_mem _ hA, Ideal.mem_absNormFiber.mpr rfl⟩
    have hdisj : (ns : Set ℕ).PairwiseDisjoint (Ideal.absNormFiber (𝓞 K)) := fun m _ n _ hmn ↦
      Finset.disjoint_left.mpr fun A hAm hAn ↦
        hmn ((Ideal.mem_absNormFiber.mp hAm).symm.trans (Ideal.mem_absNormFiber.mp hAn))
    calc ∑ A ∈ s, F (Ideal.absNorm (A : Ideal (𝓞 K)))
        ≤ ∑ A ∈ ns.biUnion (Ideal.absNormFiber (𝓞 K)), F (Ideal.absNorm (A : Ideal (𝓞 K))) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hF _
      _ = ∑ n ∈ ns, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n).re * F n := by
          rw [Finset.sum_biUnion hdisj]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [TauCeti.normCoeff_eq_sum_absNormFiber, Complex.re_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun A hA ↦ by rw [Ideal.mem_absNormFiber.mp hA]; simp
      _ ≤ ∑' n : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) n).re * F n :=
          hsumN.sum_le_tsum ns fun n _ ↦ mul_nonneg (normCoeff_one_nonneg K n) (hF n)
  refine ⟨hsumA, ?_⟩
  have hfib := hsumA.hasSum.tsum_fiberwise
    (fun A : (Ideal (𝓞 K))⁰ ↦ Ideal.absNorm (A : Ideal (𝓞 K)))
  rw [← hfib.tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [← Ideal.coe_absNormFiber,
    Finset.tsum_subtype' (Ideal.absNormFiber (𝓞 K) n)
      (fun A ↦ F (Ideal.absNorm (A : Ideal (𝓞 K)))),
    TauCeti.normCoeff_eq_sum_absNormFiber, Complex.re_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun A hA ↦ by rw [Ideal.mem_absNormFiber.mp hA]; simp

private lemma tsum_dvd_one_exp_eq {𝔩 : Ideal (𝓞 K)} (h𝔩0 : 𝔩 ≠ ⊥) {Y : ℝ} (hY : 0 < Y) :
    ∑' A : (Ideal (𝓞 K))⁰, (if 𝔩 ∣ (A : Ideal (𝓞 K)) then
        Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / Y) else 0) =
      ∑' A : (Ideal (𝓞 K))⁰,
        Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / (Y / (Ideal.absNorm 𝔩 : ℝ))) := by
  let L : (Ideal (𝓞 K))⁰ := ⟨𝔩, mem_nonZeroDivisors_of_ne_zero h𝔩0⟩
  have hmul_inj : Function.Injective (fun C : (Ideal (𝓞 K))⁰ ↦ L * C) := fun C₁ C₂ h ↦
    Subtype.ext (mul_left_cancel₀ h𝔩0 (congrArg Subtype.val h))
  have hsupp : Function.support (fun A : (Ideal (𝓞 K))⁰ ↦
      if 𝔩 ∣ (A : Ideal (𝓞 K)) then
        Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / Y) else 0) ⊆
      Set.range (fun C ↦ L * C) := by
    intro A hA
    have hdvd : 𝔩 ∣ (A : Ideal (𝓞 K)) := by
      by_contra hnot; exact hA (ite_eq_right hnot)
    obtain ⟨I, hI⟩ := hdvd
    have hI0 : I ≠ ⊥ := fun h ↦ nonZeroDivisors.coe_ne_zero A (by rw [hI, h, Ideal.mul_bot]; rfl)
    exact ⟨⟨I, mem_nonZeroDivisors_of_ne_zero hI0⟩, Subtype.ext hI.symm⟩
  rw [← Function.Injective.tsum_eq hmul_inj hsupp]
  refine tsum_congr fun C ↦ ?_
  rw [ite_eq_left ⟨(C : Ideal (𝓞 K)), rfl⟩]
  have hNpos : (0 : ℝ) < (Ideal.absNorm 𝔩 : ℝ) :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp h𝔩0))
  congr 1; simp only [L, Submonoid.coe_mul, map_mul, Nat.cast_mul]
  field_simp [hY.ne', hNpos.ne']

private lemma one_div_three_mul_le_real_Gamma {x : ℝ} (hx0 : 0 < x) :
    (3 * x)⁻¹ ≤ Real.Gamma x := by
  have hG : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx0.ne'
  have h13 : (1 / 3 : ℝ) ≤ Real.Gamma (x + 1) := by
    rw [Real.Gamma_eq_integral (by linarith)]
    have hint : IntegrableOn (fun t : ℝ ↦ Real.exp (-t) * t ^ (x + 1 - 1)) (Ioi 0) :=
      Real.GammaIntegral_convergent (by linarith)
    have hsub : IntegrableOn (fun t : ℝ ↦ Real.exp (-t)) (Ioi 1) :=
      (integrableOn_exp_mul_Ioi (show (-1 : ℝ) < 0 by norm_num) 1).congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioi
    have hle1 : ∫ t in Ioi (1 : ℝ), Real.exp (-t) ≤
        ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x + 1 - 1) :=
      setIntegral_mono_on hsub (hint.mono_set (Ioi_subset_Ioi zero_le_one)) measurableSet_Ioi
        fun t ht ↦ by
          rw [add_sub_cancel_right]
          exact le_mul_of_one_le_right (Real.exp_nonneg _)
            (Real.one_le_rpow (le_of_lt ht) hx0.le)
    have hle2 : ∫ t in Ioi (1 : ℝ), Real.exp (-t) * t ^ (x + 1 - 1) ≤
        ∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ (x + 1 - 1) :=
      setIntegral_mono_set hint
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦
          mul_nonneg (Real.exp_nonneg _) (Real.rpow_nonneg (le_of_lt ht) _))
        (Eventually.of_forall (Ioi_subset_Ioi zero_le_one))
    have heval : ∫ t in Ioi (1 : ℝ), Real.exp (-t) = Real.exp (-1) := by
      simpa using integral_exp_mul_Ioi (a := -1) (by norm_num) (1 : ℝ)
    have hexp : (1 / 3 : ℝ) ≤ Real.exp (-1) := by
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ (Real.exp_pos 1) (le_trans Real.exp_one_lt_d9.le (by norm_num))
    linarith
  have hGpos := Real.Gamma_pos_of_pos hx0
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  nlinarith

private lemma dedekind_ratio_le_eighteen_mul_sub {β₁ z R E : ℝ}
    (hβ1 : β₁ < 1) (h1β24 : 1 - β₁ < 1 / 24)
    (hz1 : 1 ≤ z) (hz_pow : z ^ (1 - β₁) ≤ 2) (hRnn : 0 ≤ R)
    (hE_le : E * z ^ (1 / 2 - β₁) ≤ 1 / 4)
    (hSumZ : Summable fun m : ℕ ↦
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * Real.exp (-(m : ℝ) / z))
    (hBdZ : (∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / z)) ≤ R * z + E * z ^ (1 / 2 : ℝ))
    (hSumβ : Summable fun m : ℕ ↦
      (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z))
    (hBdβ : R * Real.Gamma (1 - β₁) * z ^ (1 - β₁) - 1 / 4 ≤
      ∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z)) :
    R / selbergG K z ≤ 18 * (1 - β₁) := by
  have hzpos : 0 < z := by linarith
  have h1β_pos : 0 < 1 - β₁ := by linarith
  let Nz : ℕ := Nat.floor z
  have hlo : ∑ m ∈ Finset.range (Nz + 1),
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) ≤ 2 * selbergG K z := by
    have hterm_le (m : ℕ) (hm : m ∈ Finset.range (Nz + 1)) :
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) ≤
          2 * ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * (m : ℝ)⁻¹) := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp
      · have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hm0)
        have hm_le_z : (m : ℝ) ≤ z :=
          le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
            (Nat.floor_le hzpos.le)
        have hmpow : (m : ℝ) ^ (-β₁) ≤ 2 * (m : ℝ)⁻¹ := by
          have h1 : (m : ℝ) ^ (1 - β₁) ≤ 2 :=
            (Real.rpow_le_rpow hmpos.le hm_le_z h1β_pos.le).trans hz_pow
          rw [show (m : ℝ) ^ (-β₁) = (m : ℝ) ^ (1 - β₁) * (m : ℝ)⁻¹ by
            rw [Real.rpow_sub hmpos, Real.rpow_one, Real.rpow_neg hmpos.le]; field_simp [hmpos.ne']]
          exact mul_le_mul_of_nonneg_right h1 (by positivity)
        have hexp1 : Real.exp (-(m : ℝ) / z) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by rw [neg_div]; linarith [div_nonneg hmpos.le hzpos.le])
        calc _ ≤ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
                (m : ℝ) ^ (-β₁) * 1 :=
              mul_le_mul_of_nonneg_left hexp1
                (mul_nonneg (normCoeff_one_nonneg K m) (by positivity))
          _ ≤ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
                (2 * (m : ℝ)⁻¹) := by
              rw [mul_one]; exact mul_le_mul_of_nonneg_left hmpow (normCoeff_one_nonneg K m)
          _ = _ := by ring
    refine (Finset.sum_le_sum hterm_le).trans ?_
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ zero_le_two
    have hdisj : (Finset.range (Nz + 1) : Set ℕ).PairwiseDisjoint (Ideal.absNormFiber (𝓞 K)) :=
      fun _ _ _ _ hmk ↦ Finset.disjoint_left.mpr fun _ hm hk ↦
        hmk ((Ideal.mem_absNormFiber.mp hm).symm.trans (Ideal.mem_absNormFiber.mp hk))
    have hsum_bi : ∑ m ∈ Finset.range (Nz + 1),
          (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re * (m : ℝ)⁻¹ =
        ∑ A ∈ (Finset.range (Nz + 1)).biUnion (Ideal.absNormFiber (𝓞 K)),
          (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ)⁻¹ := by
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [TauCeti.normCoeff_eq_sum_absNormFiber, Complex.re_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun A hA ↦ by rw [Ideal.mem_absNormFiber.mp hA]; simp
    have hfiber_eq : ∑ A ∈ (Finset.range (Nz + 1)).biUnion (Ideal.absNormFiber (𝓞 K)),
          (Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ)⁻¹ =
        ∑ 𝔞 ∈ idealNormLeFinset K z, (Ideal.absNorm 𝔞 : ℝ)⁻¹ := by
      refine Finset.sum_bij (fun A _ ↦ (A : Ideal (𝓞 K))) ?_ (fun _ _ _ _ h ↦ Subtype.ext h)
        ?_ (fun _ _ ↦ rfl)
      · intro A hA; obtain ⟨m, hm, hAm⟩ := Finset.mem_biUnion.mp hA
        refine mem_idealNormLeFinset.mpr ⟨nonZeroDivisors.coe_ne_zero A, ?_⟩
        rw [Ideal.mem_absNormFiber.mp hAm]
        exact le_trans (by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))
          (Nat.floor_le hzpos.le)
      · intro 𝔞 h𝔞; have ⟨h𝔞0, h𝔞z⟩ := mem_idealNormLeFinset.mp h𝔞
        exact ⟨⟨𝔞, mem_nonZeroDivisors_of_ne_zero h𝔞0⟩,
          Finset.mem_biUnion.mpr ⟨Ideal.absNorm 𝔞,
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor h𝔞z)),
            Ideal.mem_absNormFiber.mpr rfl⟩, rfl⟩
    rw [hsum_bi, hfiber_eq]; exact sum_inv_absNorm_le_selbergG hz1
  have hhi : ∑' m : ℕ, (if Nz + 1 ≤ m then
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) else 0) ≤ R * z ^ (1 - β₁) + 1 / 4 := by
    have hpt (m : ℕ) : (if Nz + 1 ≤ m then
          (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) else 0) ≤
        z ^ (-β₁) * ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          Real.exp (-(m : ℝ) / z)) := by
      split_ifs with hm
      · have hz_lt : z < (m : ℝ) := lt_of_lt_of_le (Nat.lt_floor_add_one z) (by exact_mod_cast hm)
        rw [show (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) = (m : ℝ) ^ (-β₁) *
            ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
              Real.exp (-(m : ℝ) / z)) by ring]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hzpos hz_lt.le (by linarith))
          (mul_nonneg (normCoeff_one_nonneg K m) (Real.exp_nonneg _))
      · exact mul_nonneg (by positivity) (mul_nonneg (normCoeff_one_nonneg K m) (Real.exp_nonneg _))
    have hsum_hi : Summable fun m : ℕ ↦ if Nz + 1 ≤ m then
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) else 0 :=
      (hSumZ.mul_left (z ^ (-β₁))).of_nonneg_of_le (fun m ↦ by
        split_ifs
        · exact mul_nonneg (mul_nonneg (normCoeff_one_nonneg K m) (by positivity))
            (Real.exp_nonneg _)
        · exact le_rfl) hpt
    calc _ ≤ ∑' m, z ^ (-β₁) * ((TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            Real.exp (-(m : ℝ) / z)) := hsum_hi.tsum_le_tsum hpt (hSumZ.mul_left _)
      _ = z ^ (-β₁) * ∑' m, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            Real.exp (-(m : ℝ) / z) := tsum_mul_left
      _ ≤ z ^ (-β₁) * (R * z + E * z ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hBdZ (by positivity)
      _ = R * z ^ (1 - β₁) + E * z ^ (1 / 2 - β₁) := by
          have h1 : z ^ (-β₁) * z = z ^ (1 - β₁) := by rw [← Real.rpow_add_one hzpos.ne']; ring_nf
          have h2 : z ^ (-β₁) * z ^ (1 / 2 : ℝ) = z ^ (1 / 2 - β₁) := by
            rw [← Real.rpow_add hzpos]; ring_nf
          linear_combination R * h1 + E * h2
      _ ≤ R * z ^ (1 - β₁) + 1 / 4 := by linarith
  have hdecomp : ∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) =
      (∑ m ∈ Finset.range (Nz + 1),
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z)) +
      ∑' m : ℕ, (if Nz + 1 ≤ m then
        (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) else 0) := by
    rw [← hSumβ.sum_add_tsum_compl (s := Finset.range (Nz + 1))]; congr 1
    rw [(tsum_subtype_eq_of_support_subset (s := (Finset.range (Nz + 1) : Set ℕ)ᶜ) fun m hm ↦ by
      simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range, not_lt]
      by_contra h; exact hm (ite_eq_right h)).symm]
    refine tsum_congr fun m ↦ (ite_eq_left (by
      have hm := m.property; simp only [Set.mem_compl_iff, Finset.mem_coe, Finset.mem_range,
          not_lt] at hm
      exact hm)).symm
  have hGamma_ge : (6 * (1 - β₁))⁻¹ ≤ Real.Gamma (1 - β₁) - 1 := by
    have h1 := one_div_three_mul_le_real_Gamma h1β_pos
    have h2 : (1 : ℝ) ≤ (6 * (1 - β₁))⁻¹ := by rw [one_le_inv₀ (by positivity)]; linarith
    have h3 : (3 * (1 - β₁))⁻¹ = 2 * (6 * (1 - β₁))⁻¹ := by field_simp [h1β_pos.ne']; ring
    linarith
  have hG1 : 1 ≤ selbergG K z := one_le_selbergG hz1
  have hz_ge1 : 1 ≤ z ^ (1 - β₁) := Real.one_le_rpow hz1 h1β_pos.le
  have hR_le : R / (6 * (1 - β₁)) ≤ 3 * selbergG K z := by
    calc R / (6 * (1 - β₁)) = R * (6 * (1 - β₁))⁻¹ * 1 := by ring
      _ ≤ R * (Real.Gamma (1 - β₁) - 1) * z ^ (1 - β₁) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hGamma_ge hRnn) hz_ge1 zero_le_one
            (mul_nonneg hRnn (le_trans (by positivity) hGamma_ge))
      _ ≤ 3 * selbergG K z := by linarith
  rw [div_le_iff₀ (by linarith)]
  linarith [(div_le_iff₀ (by positivity : 0 < 6 * (1 - β₁))).mp hR_le]

private lemma dedekind_selberg_quad_bound {z U R E : ℝ}
    (hz1 : 1 ≤ z) (hUpos : 0 < U) (hEnn : 0 ≤ E)
    (hMel_one : ∀ Y : ℝ, 0 < Y →
      Summable (fun m : ℕ ↦ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / Y)) ∧
      |(∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          Real.exp (-(m : ℝ) / Y)) - R * Y| ≤ E * Y ^ (1 / 2 : ℝ)) :
    ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
      selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ *
        ∑' A : (Ideal (𝓞 K))⁰, (if 𝔡₁ ⊓ 𝔡₂ ∣ (A : Ideal (𝓞 K)) then
          Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) else 0) ≤
    R * U / selbergG K z + ((selbergDivisors K z).card : ℝ) ^ 2 * (E * U ^ (1 / 2 : ℝ)) := by
  have hterm_bd (𝔡₁ : Ideal (𝓞 K)) (h1 : 𝔡₁ ∈ selbergDivisors K z)
      (𝔡₂ : Ideal (𝓞 K)) (h2 : 𝔡₂ ∈ selbergDivisors K z) :
      selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ *
        ∑' A : (Ideal (𝓞 K))⁰, (if 𝔡₁ ⊓ 𝔡₂ ∣ (A : Ideal (𝓞 K)) then
          Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) else 0) ≤
      R * U * (selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ /
        (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) + E * U ^ (1 / 2 : ℝ) := by
    have h10 := (mem_selbergDivisors.mp h1).1; have h20 := (mem_selbergDivisors.mp h2).1
    have hinf0 : 𝔡₁ ⊓ 𝔡₂ ≠ ⊥ := fun hbot ↦
      mul_ne_zero h10 h20 (le_bot_iff.mp (hbot ▸ Ideal.mul_le_inf))
    have hNpos : (0 : ℝ) < (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hinf0))
    have hN1 : (1 : ℝ) ≤ (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ) :=
      Nat.one_le_cast.mpr (Nat.pos_of_ne_zero (mt Ideal.absNorm_eq_zero_iff.mp hinf0))
    obtain ⟨hsumN', hbd'⟩ := hMel_one (U / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) (div_pos hUpos hNpos)
    obtain ⟨_, htsumA'⟩ := tsum_ideal_one_eq_tsum_normCoeff
      (fun m ↦ Real.exp (-(m : ℝ) / (U / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ))))
      (fun _ ↦ Real.exp_nonneg _) hsumN'
    rw [tsum_dvd_one_exp_eq hinf0 hUpos, htsumA']
    have herr_le := hbd'.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (div_nonneg hUpos.le hNpos.le) (div_le_self hUpos.le hN1) (by norm_num))
      hEnn)
    have hwt : |selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul (abs_selbergWeight_le_one hz1 𝔡₁) (abs_selbergWeight_le_one hz1 𝔡₂)
        (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
    have hdiff : selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ *
          ((∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
            Real.exp (-(m : ℝ) / (U / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)))) -
            R * (U / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ))) ≤ E * U ^ (1 / 2 : ℝ) :=
      (le_abs_self _).trans <| by
        rw [abs_mul]
        exact (mul_le_mul hwt herr_le (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    linarith [show selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ *
        (R * (U / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ))) =
      R * U * (selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ /
        (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) by ring]
  calc _ ≤ ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
          (R * U * (selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ /
            (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) + E * U ^ (1 / 2 : ℝ)) :=
        Finset.sum_le_sum fun 𝔡₁ h1 ↦ Finset.sum_le_sum fun 𝔡₂ h2 ↦ hterm_bd 𝔡₁ h1 𝔡₂ h2
    _ = R * U * (∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
          selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ / (Ideal.absNorm (𝔡₁ ⊓ 𝔡₂) : ℝ)) +
        ((selbergDivisors K z).card : ℝ) ^ 2 * (E * U ^ (1 / 2 : ℝ)) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]; ring
    _ = R * U / selbergG K z + ((selbergDivisors K z).card : ℝ) ^ 2 * (E * U ^ (1 / 2 : ℝ)) := by
        rw [sum_selbergWeight_sq_div_absNorm_inf hz1]; ring

private lemma tsum_selberg_sq_expand {z U : ℝ}
    (hsumA : Summable fun A : (Ideal (𝓞 K))⁰ ↦
      Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U)) :
    ∑' A : (Ideal (𝓞 K))⁰,
        (∑ 𝔡 ∈ selbergDivisors K z, if 𝔡 ∣ (A : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
          Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) =
      ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
        selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ *
          ∑' A : (Ideal (𝓞 K))⁰, (if 𝔡₁ ⊓ 𝔡₂ ∣ (A : Ideal (𝓞 K)) then
            Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) else 0) := by
  have hpt (A : (Ideal (𝓞 K))⁰) :
      (∑ 𝔡 ∈ selbergDivisors K z, if 𝔡 ∣ (A : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
        Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) =
      ∑ 𝔡₁ ∈ selbergDivisors K z, ∑ 𝔡₂ ∈ selbergDivisors K z,
        selbergWeight K z 𝔡₁ * selbergWeight K z 𝔡₂ *
          (if 𝔡₁ ⊓ 𝔡₂ ∣ (A : Ideal (𝓞 K)) then
            Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) else 0) := by
    rw [sq, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun 𝔡₁ _ ↦ ?_
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun 𝔡₂ _ ↦ ?_
    have hiff : 𝔡₁ ∣ (A : Ideal (𝓞 K)) ∧ 𝔡₂ ∣ (A : Ideal (𝓞 K)) ↔
        𝔡₁ ⊓ 𝔡₂ ∣ (A : Ideal (𝓞 K)) := by simp only [Ideal.dvd_iff_le, le_inf_iff]
    by_cases h1 : 𝔡₁ ∣ (A : Ideal (𝓞 K)) <;> by_cases h2 : 𝔡₂ ∣ (A : Ideal (𝓞 K))
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hiff.mp ⟨h1, h2⟩)]
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h ↦ h2 (hiff.mpr h).2)]; ring
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h).1)]; ring
    · rw [ite_eq_right h1, ite_eq_right (fun h ↦ h1 (hiff.mpr h).1)]; ring
  have hterm_sum (𝔡₁ 𝔡₂ : Ideal (𝓞 K)) : Summable fun A : (Ideal (𝓞 K))⁰ ↦
      if 𝔡₁ ⊓ 𝔡₂ ∣ (A : Ideal (𝓞 K)) then
        Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) else 0 :=
    hsumA.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
  rw [tsum_congr hpt, Summable.tsum_finsetSum (fun 𝔡₁ _ ↦
    summable_sum fun 𝔡₂ _ ↦ (hterm_sum 𝔡₁ 𝔡₂).mul_left _)]
  refine Finset.sum_congr rfl fun 𝔡₁ _ ↦ ?_
  rw [Summable.tsum_finsetSum (fun 𝔡₂ _ ↦ (hterm_sum 𝔡₁ 𝔡₂).mul_left _)]
  exact Finset.sum_congr rfl fun 𝔡₂ _ ↦ tsum_mul_left

private lemma tsum_prime_exp_le_selberg {z U : ℝ} (hz1 : 1 ≤ z)
    (hsumA : Summable fun A : (Ideal (𝓞 K))⁰ ↦
      Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U)) :
    Summable (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then
        Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0) ∧
    (∑' 𝔭 : HeightOneSpectrum (𝓞 K),
      if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then
        Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0) ≤
    ∑' A : (Ideal (𝓞 K))⁰,
      (∑ 𝔡 ∈ selbergDivisors K z, if 𝔡 ∣ (A : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2 *
        Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) := by
  have hinj : Function.Injective (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      (⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ : (Ideal (𝓞 K))⁰)) :=
    fun _ _ h ↦ HeightOneSpectrum.ext (congrArg Subtype.val h)
  have hsum_pr : Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then
        Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0 :=
    (hsumA.comp_injective hinj).of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity)
      (fun _ ↦ by
        dsimp only [Function.comp_apply]
        split_ifs <;> [exact le_rfl; exact Real.exp_nonneg _])
  let S_wt : (Ideal (𝓞 K))⁰ → ℝ := fun A ↦
    (∑ 𝔡 ∈ selbergDivisors K z, if 𝔡 ∣ (A : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0) ^ 2
  have hS_bd (A : (Ideal (𝓞 K))⁰) : S_wt A ≤ ((selbergDivisors K z).card : ℝ) ^ 2 := by
    have habs : |∑ 𝔡 ∈ selbergDivisors K z,
          if 𝔡 ∣ (A : Ideal (𝓞 K)) then selbergWeight K z 𝔡 else 0| ≤
        ((selbergDivisors K z).card : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans <|
        (Finset.sum_le_sum fun 𝔡 _ ↦ by
          split_ifs
          · exact abs_selbergWeight_le_one hz1 𝔡
          · simp).trans (by simp)
    dsimp only [S_wt]; rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsum_Swt : Summable fun A : (Ideal (𝓞 K))⁰ ↦
      S_wt A * Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U) :=
    (hsumA.mul_left (((selbergDivisors K z).card : ℝ) ^ 2)).of_nonneg_of_le
      (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _))
      (fun A ↦ mul_le_mul_of_nonneg_right (hS_bd A) (Real.exp_nonneg _))
  refine ⟨hsum_pr, ?_⟩
  have h1 : (∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then
          Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0) ≤
      ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        S_wt ⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ *
          Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) :=
    hsum_pr.tsum_le_tsum (fun 𝔭 ↦ by
      split_ifs with hgt
      · dsimp only [S_wt]; rw [selbergSieveWeight_prime_eq_one hz1 hgt, one_pow, one_mul]
      · exact mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) (hsum_Swt.comp_injective hinj)
  refine h1.trans ?_
  let fA : (Ideal (𝓞 K))⁰ → ℝ := fun A ↦
    S_wt A * Real.exp (-(Ideal.absNorm (A : Ideal (𝓞 K)) : ℝ) / U)
  have h2 : (∑' A : Set.range (fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
        (⟨𝔭.asIdeal, mem_nonZeroDivisors_of_ne_zero 𝔭.ne_bot⟩ : (Ideal (𝓞 K))⁰)), fA A.val) ≤
      ∑' A : (Ideal (𝓞 K))⁰, fA A :=
    Summable.tsum_subtype_le fA _ (fun _ ↦ mul_nonneg (sq_nonneg _) (Real.exp_nonneg _)) hsum_Swt
  rwa [tsum_range fA hinj] at h2

private lemma tsum_dyadic_le_eight_mul_prime_exp {z U B : ℝ} (hzU : z ≤ U) (hUpos : 0 < U)
    (hsum_pr : Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then
        Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0)
    (hsm : (∑' 𝔭 : HeightOneSpectrum (𝓞 K), if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then
        Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0) ≤ B) :
    ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
      (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
        (1 : ℝ) else 0) ≤ 8 * B := by
  have he1 : Real.exp 1 ≤ (28 / 10 : ℝ) := Real.exp_one_lt_d9.le.trans (by norm_num)
  have he2 : Real.exp 2 ≤ 8 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    exact (mul_le_mul he1 he1 (Real.exp_nonneg 1) (by norm_num)).trans (by norm_num)
  have hpt (𝔭 : HeightOneSpectrum (𝓞 K)) :
      (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
        (1 : ℝ) else 0) ≤
      Real.exp 2 * (if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then
        Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0) := by
    split_ifs with h1 h2
    · rw [← Real.exp_add]; refine Real.one_le_exp ?_
      have hdiv : (Ideal.absNorm 𝔭.asIdeal : ℝ) / U ≤ 2 := (div_le_iff₀ hUpos).mpr h1.2
      rw [neg_div]; linarith
    · exact absurd (lt_of_le_of_lt hzU h1.1) h2
    · exact mul_nonneg (Real.exp_nonneg 2) (Real.exp_nonneg _)
    · simp
  have hsum_dyad : Summable fun 𝔭 : HeightOneSpectrum (𝓞 K) ↦
      if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
        (1 : ℝ) else 0 :=
    (hsum_pr.mul_left (Real.exp 2)).of_nonneg_of_le (fun _ ↦ by split_ifs <;> norm_num) hpt
  have hnn : 0 ≤ ∑' 𝔭 : HeightOneSpectrum (𝓞 K), if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then
      Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0 :=
    tsum_nonneg fun _ ↦ by split_ifs <;> [exact Real.exp_nonneg _; exact le_rfl]
  have h1 : (∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
          (1 : ℝ) else 0) ≤
      Real.exp 2 * ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
        (if z < (Ideal.absNorm 𝔭.asIdeal : ℝ) then
          Real.exp (-(Ideal.absNorm 𝔭.asIdeal : ℝ) / U) else 0) := by
    rw [← tsum_mul_left]; exact hsum_dyad.tsum_le_tsum hpt (hsum_pr.mul_left _)
  exact h1.trans (mul_le_mul he2 hsm hnn (by norm_num))

private lemma dedekind_selberg_dyadic_bound {z U R E : ℝ}
    (hz1 : 1 ≤ z) (hzU : z ≤ U) (hUpos : 0 < U) (hEnn : 0 ≤ E)
    (hMel_one : ∀ Y : ℝ, 0 < Y →
      Summable (fun m : ℕ ↦ (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
        Real.exp (-(m : ℝ) / Y)) ∧
      |(∑' m : ℕ, (TauCeti.normCoeff K (1 : TauCeti.IdealArithmeticFunction K) m).re *
          Real.exp (-(m : ℝ) / Y)) - R * Y| ≤ E * Y ^ (1 / 2 : ℝ)) :
    ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
      (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
        (1 : ℝ) else 0) ≤
    8 * (R * U / selbergG K z + ((selbergDivisors K z).card : ℝ) ^ 2 * (E * U ^ (1 / 2 : ℝ))) := by
  obtain ⟨hsumA, _⟩ := tsum_ideal_one_eq_tsum_normCoeff
    (fun m ↦ Real.exp (-(m : ℝ) / U)) (fun _ ↦ Real.exp_nonneg _) (hMel_one U hUpos).1
  obtain ⟨hsum_pr, hpr_le_all⟩ := tsum_prime_exp_le_selberg hz1 hsumA
  exact tsum_dyadic_le_eight_mul_prime_exp hzU hUpos hsum_pr
    (hpr_le_all.trans ((tsum_selberg_sq_expand hsumA).le.trans
      (dedekind_selberg_quad_bound hz1 hUpos hEnn hMel_one)))

private lemma stark_poly_lower_bound
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateSpecDS K χ d) :
    ∃ c_eff : ℝ, 0 < c_eff ∧
      ∀ (E : Type) [Field E] [NumberField E] (β₁ : ℝ),
        0 < β₁ → β₁ < 1 → dedekindZetaC E (β₁ : ℂ) = 0 →
        c_eff * (((NumberField.discr E).natAbs *
          (Module.finrank ℚ E) ^ (Module.finrank ℚ E) : ℕ) : ℝ) ^ (-(2 : ℝ)) ≤ 1 - β₁ := by
  obtain ⟨c_Stark, hc_pos, hStark⟩ := stark_effective_siegel_bound.{0} hHT
  refine ⟨c_Stark / 3, by positivity, fun E _ _ β₁ hβ0 hβ1 hzero ↦ ?_⟩
  set nE : ℕ := Module.finrank ℚ E
  set dE : ℕ := (NumberField.discr E).natAbs
  set QE : ℕ := dE * nE ^ nE
  have hd1 : (1 : ℝ) ≤ (dE : ℝ) :=
    Nat.one_le_cast.mpr (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E))
  have hn1 : (1 : ℝ) ≤ (nE : ℝ) := Nat.one_le_cast.mpr Module.finrank_pos
  have hQpos : (0 : ℝ) < (QE : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos
    (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)) (Nat.pow_pos Module.finrank_pos))
  have hfac : (Nat.factorial nE : ℝ) ≤ ((nE ^ nE : ℕ) : ℝ) := by
    exact_mod_cast Nat.factorial_le_pow nE
  have hrpow : (dE : ℝ) ^ (1 / (nE : ℝ)) ≤ (dE : ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hd1 (div_le_one_of_le₀ hn1 (by positivity))).trans_eq
      (Real.rpow_one _)
  have hlog : Real.log (max (dE : ℝ) 3) ≤ 3 * (dE : ℝ) :=
    ((Real.log_le_sub_one_of_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))).trans
      (by linarith)).trans (max_le (by linarith) (by linarith))
  have hden_le : (Nat.factorial nE : ℝ) * (dE : ℝ) ^ (1 / (nE : ℝ)) *
      Real.log (max (dE : ℝ) 3) ≤ 3 * (QE : ℝ) ^ 2 := by
    have hQE_eq : (QE : ℝ) = (dE : ℝ) * ((nE ^ nE : ℕ) : ℝ) := by push_cast [QE]; ring
    have hd_le_Q : (dE : ℝ) ≤ (QE : ℝ) := by
      rw [hQE_eq]; exact le_mul_of_one_le_right (by linarith)
        (by exact_mod_cast Nat.one_le_pow nE nE Module.finrank_pos)
    calc (Nat.factorial nE : ℝ) * (dE : ℝ) ^ (1 / (nE : ℝ)) * Real.log (max (dE : ℝ) 3)
        ≤ ((nE ^ nE : ℕ) : ℝ) * (dE : ℝ) * (3 * (dE : ℝ)) := by
          gcongr; exact Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
      _ = 3 * (QE : ℝ) * (dE : ℝ) := by rw [hQE_eq]; ring
      _ ≤ 3 * (QE : ℝ) * (QE : ℝ) := by gcongr
      _ = 3 * (QE : ℝ) ^ 2 := by ring
  have hden_pos : 0 < (Nat.factorial nE : ℝ) * (dE : ℝ) ^ (1 / (nE : ℝ)) *
      Real.log (max (dE : ℝ) 3) := by
    have h1 : 0 < Real.log (max (dE : ℝ) 3) :=
      Real.log_pos (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    positivity
  refine le_trans ?_ (hStark E β₁ hβ0 hβ1 hzero)
  rw [show c_Stark / 3 * (QE : ℝ) ^ (-(2 : ℝ)) = c_Stark / (3 * (QE : ℝ) ^ 2) by
    rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQpos.le,
      Real.rpow_natCast]; ring]
  exact div_le_div_of_nonneg_left hc_pos.le hden_pos hden_le

private lemma dedekind_dyadic_params {C_mel C_card c_eff Q β₁ : ℝ}
    (hCmel1 : 1 ≤ C_mel) (hCcard1 : 1 ≤ C_card) (hceff_pos : 0 < c_eff)
    (hQ2 : 2 ≤ Q) (hβ34 : 3 / 4 < β₁) (hβ1 : β₁ < 1)
    (heff : c_eff * Q ^ (-(2 : ℝ)) ≤ 1 - β₁)
    (hsmall : (1 - β₁) * Real.log Q ≤
      Real.log 2 / (24 + 4 * Real.log (108 * C_mel) / Real.log 2)) :
    ∃ z Y₀ : ℝ, 1 ≤ z ∧ 2 ≤ Y₀ ∧ Q ≤ Y₀ ∧ z ≤ Y₀ ∧
      z ^ (1 - β₁) ≤ 2 ∧ z ^ (1 / 2 - β₁) ≤ (108 * C_mel * Q ^ 6)⁻¹ ∧
      Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁ ∧
      Real.log Y₀ ≤ 544 * Real.log Q +
        max 0 (8 * Real.log (((27 * C_mel * C_card ^ 2 + 100) * (108 * C_mel) ^ 8) / c_eff)) ∧
      27 * C_mel * C_card ^ 2 * Q ^ 18 * z ^ 2 ≤ (1 - β₁) * Real.sqrt Y₀ := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ1 : 1 ≤ Q := by linarith
  have hQpos : 0 < Q := by linarith
  have h1β_pos : 0 < 1 - β₁ := by linarith
  have hlogQ_ge : Real.log 2 ≤ Real.log Q := Real.log_le_log (by norm_num) hQ2
  let Cz : ℝ := 24 + 4 * Real.log (108 * C_mel) / Real.log 2
  have hCz_pos : 0 < Cz := by
    have hnn : 0 ≤ Real.log (108 * C_mel) := Real.log_nonneg (by linarith); positivity
  let K₀ : ℝ := (27 * C_mel * C_card ^ 2 + 100) * (108 * C_mel) ^ 8
  have hK₀_ge : 100 ≤ K₀ := by
    have h1 : (1 : ℝ) ≤ (108 * C_mel) ^ 8 := one_le_pow₀ (by linarith)
    nlinarith [show 0 ≤ 27 * C_mel * C_card ^ 2 by positivity]
  let z : ℝ := (108 * C_mel * Q ^ 6) ^ 4
  have hz1 : 1 ≤ z := one_le_pow₀ (by nlinarith [one_le_pow₀ hQ1 (n := 6)])
  have hzpos : 0 < z := by linarith
  have hlogz_le : Real.log z ≤ Cz * Real.log Q := by
    have hlz : Real.log z = 4 * (Real.log (108 * C_mel) + 6 * Real.log Q) := by
      dsimp only [z]
      rw [Real.log_pow, Real.log_mul (by linarith) (pow_pos hQpos 6).ne', Real.log_pow]
      push_cast; ring
    have hrat : Real.log (108 * C_mel) ≤ (Real.log (108 * C_mel) / Real.log 2) * Real.log Q := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2_pos]
      exact mul_le_mul_of_nonneg_left hlogQ_ge (Real.log_nonneg (by linarith))
    have heq : 4 * (Real.log (108 * C_mel) / Real.log 2 * Real.log Q) =
        4 * Real.log (108 * C_mel) / Real.log 2 * Real.log Q := by ring
    rw [hlz]; dsimp only [Cz]; linarith
  have hz_pow_le2 : z ^ (1 - β₁) ≤ 2 := by
    rw [Real.rpow_def_of_pos hzpos, ← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log z * (1 - β₁) = (1 - β₁) * Real.log z := mul_comm _ _
      _ ≤ (1 - β₁) * (Cz * Real.log Q) := mul_le_mul_of_nonneg_left hlogz_le h1β_pos.le
      _ = Cz * ((1 - β₁) * Real.log Q) := by ring
      _ ≤ Cz * (Real.log 2 / Cz) := mul_le_mul_of_nonneg_left hsmall hCz_pos.le
      _ = Real.log 2 := mul_div_cancel₀ _ hCz_pos.ne'
  have hz_half_sub : z ^ (1 / 2 - β₁) ≤ (108 * C_mel * Q ^ 6)⁻¹ := by
    refine (Real.rpow_le_rpow_of_exponent_le hz1 (by linarith : 1 / 2 - β₁ ≤ -(1 / 4 : ℝ))).trans ?_
    dsimp only [z]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    push_cast; rw [show (4 : ℝ) * -(1 / 4) = -1 by norm_num, Real.rpow_neg_one]
  let B₀ : ℝ := K₀ * Q ^ 66 / (1 - β₁)
  let Y₀ : ℝ := B₀ ^ 8
  have hB₀_ge : 100 * Q ^ 66 ≤ B₀ := by
    dsimp only [B₀]; rw [le_div_iff₀ h1β_pos]
    nlinarith [pow_pos hQpos 66,
      mul_le_of_le_one_right (show 0 ≤ 100 * Q ^ 66 by positivity) (by linarith : 1 - β₁ ≤ 1)]
  have hB₀_ge1 : 1 ≤ B₀ := le_trans (by nlinarith [one_le_pow₀ hQ1 (n := 66)]) hB₀_ge
  have hY₀_ge2 : 2 ≤ Y₀ :=
    le_trans (le_trans (by nlinarith [one_le_pow₀ hQ1 (n := 66)]) hB₀_ge)
      (le_self_pow₀ hB₀_ge1 (by norm_num))
  have hY₀_geQ : Q ≤ Y₀ :=
    le_trans (le_trans (by nlinarith [le_self_pow₀ hQ1 (show 66 ≠ 0 by norm_num)]) hB₀_ge)
      (le_self_pow₀ hB₀_ge1 (by norm_num))
  have hY₀_ge_z : z ≤ Y₀ := by
    have hK_ge : (108 * C_mel) ^ 4 ≤ K₀ := by
      have h4_8 : (108 * C_mel) ^ 4 ≤ (108 * C_mel) ^ 8 :=
        pow_le_pow_right₀ (by linarith) (by norm_num)
      dsimp only [K₀]
      nlinarith [pow_pos (show 0 < 108 * C_mel by linarith) 4,
        show 0 ≤ 27 * C_mel * C_card ^ 2 by positivity]
    have hb : z ≤ B₀ := by
      rw [show z = (108 * C_mel) ^ 4 * Q ^ 24 by dsimp only [z]; ring]
      dsimp only [B₀]; rw [le_div_iff₀ h1β_pos]
      nlinarith [mul_le_mul hK_ge (pow_le_pow_right₀ hQ1 (show 24 ≤ 66 by norm_num))
        (by positivity) (by positivity)]
    exact le_trans hb (le_self_pow₀ hB₀_ge1 (by norm_num))
  have hY₀_m8 : Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁ := by
    dsimp only [Y₀]; rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    push_cast; rw [show (8 : ℝ) * -(1 / 8) = -1 by norm_num, Real.rpow_neg_one]
    dsimp only [B₀]; rw [inv_div]
    exact div_le_self h1β_pos.le (by nlinarith [one_le_pow₀ hQ1 (n := 66)])
  have hlogY₀ : Real.log Y₀ ≤ 544 * Real.log Q + max 0 (8 * Real.log (K₀ / c_eff)) := by
    have hB₀_le : B₀ ≤ (K₀ / c_eff) * Q ^ 68 := by
      dsimp only [B₀]; rw [div_le_iff₀ h1β_pos]
      have h2 : Q ^ (-(2 : ℝ)) * Q ^ 68 = Q ^ 66 := by
        rw [show -(2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hQpos.le, Real.rpow_natCast]
        field_simp [hQpos.ne']
      calc K₀ * Q ^ 66 = (K₀ / c_eff) * (c_eff * (Q ^ (-(2 : ℝ)) * Q ^ 68)) := by
            rw [h2]; field_simp [hceff_pos.ne']
        _ = (K₀ / c_eff) * Q ^ 68 * (c_eff * Q ^ (-(2 : ℝ))) := by ring
        _ ≤ (K₀ / c_eff) * Q ^ 68 * (1 - β₁) := mul_le_mul_of_nonneg_left heff (by positivity)
    dsimp only [Y₀]; rw [Real.log_pow]; push_cast
    have hlog_le := Real.log_le_log (by linarith) hB₀_le
    rw [Real.log_mul (div_pos (by linarith) hceff_pos).ne' (pow_pos hQpos _).ne',
      Real.log_pow] at hlog_le
    push_cast at hlog_le; linarith [le_max_right (0 : ℝ) (8 * Real.log (K₀ / c_eff))]
  have hY₀_sqrt : 27 * C_mel * C_card ^ 2 * Q ^ 18 * z ^ 2 ≤ (1 - β₁) * Real.sqrt Y₀ := by
    have hz2 : z ^ 2 = (108 * C_mel) ^ 8 * Q ^ 48 := by dsimp only [z]; ring
    have hsqrt_ge : B₀ ≤ Real.sqrt Y₀ := by
      dsimp only [Y₀]
      rw [show B₀ ^ 8 = (B₀ ^ 4) ^ 2 by ring, Real.sqrt_sq (pow_nonneg (by linarith) 4)]
      exact le_self_pow₀ hB₀_ge1 (by norm_num)
    have h1 : 27 * C_mel * C_card ^ 2 * Q ^ 18 * z ^ 2 ≤ K₀ * Q ^ 66 := by
      rw [hz2, show 27 * C_mel * C_card ^ 2 * Q ^ 18 * ((108 * C_mel) ^ 8 * Q ^ 48) =
          (27 * C_mel * C_card ^ 2) * ((108 * C_mel) ^ 8 * Q ^ 66) by ring,
        show K₀ * Q ^ 66 = (27 * C_mel * C_card ^ 2 + 100) * ((108 * C_mel) ^ 8 * Q ^ 66) by
          dsimp only [K₀]; ring]
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc _ ≤ K₀ * Q ^ 66 := h1
      _ = (1 - β₁) * B₀ := by dsimp only [B₀]; field_simp [h1β_pos.ne']
      _ ≤ (1 - β₁) * Real.sqrt Y₀ := mul_le_mul_of_nonneg_left hsqrt_ge h1β_pos.le
  exact ⟨z, Y₀, hz1, hY₀_ge2, hY₀_geQ, hY₀_ge_z, hz_pow_le2, hz_half_sub, hY₀_m8, hlogY₀, hY₀_sqrt⟩

private lemma dedekind_prime_dyadic_bound
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData, HeckeTateSpecDS K χ d) :
    ∃ (c₀ A_Y C_Y : ℝ), 0 < c₀ ∧ 1 ≤ A_Y ∧ 0 ≤ C_Y ∧
      ∀ (E : Type) [Field E] [NumberField E] (β₁ : ℝ),
        3 / 4 < β₁ → β₁ < 1 → 1 - β₁ < 1 / 24 → dedekindZetaC E (β₁ : ℂ) = 0 →
        (1 - β₁) * Real.log (((NumberField.discr E).natAbs *
          (Module.finrank ℚ E) ^ (Module.finrank ℚ E) : ℕ) : ℝ) ≤ c₀ →
        ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧
          (((NumberField.discr E).natAbs *
            (Module.finrank ℚ E) ^ (Module.finrank ℚ E) : ℕ) : ℝ) ≤ Y₀ ∧
          Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁ ∧
          Real.log Y₀ ≤ A_Y * Real.log (((NumberField.discr E).natAbs *
            (Module.finrank ℚ E) ^ (Module.finrank ℚ E) : ℕ) : ℝ) + C_Y ∧
          ∀ U : ℝ, Y₀ ≤ U →
            ∑' 𝔓 : HeightOneSpectrum (𝓞 E),
              (if U < (Ideal.absNorm 𝔓.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔓.asIdeal : ℝ) ≤ 2 * U then
                (1 : ℝ) else 0) ≤ 160 * (1 - β₁) * U := by
  obtain ⟨C_mel0, hCmel0_pos, hMel⟩ := hecke_mellin_bounds hHT
  have hMel1_hyp : MellinPart1Hyp C_mel0 := fun K _ _ 𝔪 ↦ (hMel K 𝔪).1
  obtain ⟨C_card0, _, hCard⟩ := idealNormLeFinset_card_le hCmel0_pos hMel1_hyp
  obtain ⟨c_eff, hceff_pos, hEff⟩ := stark_poly_lower_bound hHT
  let C_mel : ℝ := max C_mel0 1
  let C_card : ℝ := max C_card0 1
  have hCmel1 : 1 ≤ C_mel := le_max_right _ _
  have hCmel_ge : C_mel0 ≤ C_mel := le_max_left _ _
  have hCcard1 : 1 ≤ C_card := le_max_right _ _
  have hCcard_ge : C_card0 ≤ C_card := le_max_left _ _
  have hCz_pos : 0 < 24 + 4 * Real.log (108 * C_mel) / Real.log 2 := by
    have hnn : 0 ≤ Real.log (108 * C_mel) := Real.log_nonneg (by linarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num); positivity
  refine ⟨Real.log 2 / (24 + 4 * Real.log (108 * C_mel) / Real.log 2), 544,
    max 0 (8 * Real.log (((27 * C_mel * C_card ^ 2 + 100) * (108 * C_mel) ^ 8) / c_eff)),
    div_pos (Real.log_pos (by norm_num)) hCz_pos, by norm_num, le_max_left _ _,
    fun E _ _ β₁ hβ34 hβ1 h1β24 hzero hsmall ↦ ?_⟩
  let n : ℕ := Module.finrank ℚ E
  let Q : ℕ := (NumberField.discr E).natAbs * n ^ n
  have hQ2 : 2 ≤ Q := by
    have h := two_le_modulusAnalyticConductor_of_real_zero E (GlobalNumberFields.Modulus.one E)
      1 β₁ (by linarith) hβ1 (by rwa [heckeLFunctionC_one_eq_dedekindZetaC_ds])
    simpa [GlobalNumberFields.Modulus.one_finitePart, Ideal.absNorm_top, Q, n] using h
  have hQ2r : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  have hQ1r : (1 : ℝ) ≤ (Q : ℝ) := by linarith
  have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
  have h1β_pos : 0 < 1 - β₁ := by linarith
  obtain ⟨z, Y₀, hz1, hY₀_ge2, hY₀_geQ, hY₀_ge_z, hz_pow_le2, hz_half_sub, hY₀_m8, hlogY₀,
      hY₀_sqrt⟩ := dedekind_dyadic_params hCmel1 hCcard1 hceff_pos hQ2r hβ34 hβ1
        (hEff E β₁ (by linarith) hβ1 hzero) hsmall
  have hzpos : 0 < z := by linarith
  have hsq_card : ((selbergDivisors E z).card : ℝ) ^ 2 ≤ C_card ^ 2 * (Q : ℝ) ^ 12 * z ^ 2 := by
    have hsub : selbergDivisors E z ⊆ idealNormLeFinset E z := fun 𝔡 h𝔡 ↦
      mem_idealNormLeFinset.mpr ⟨(mem_selbergDivisors.mp h𝔡).1, (mem_selbergDivisors.mp h𝔡).2.2⟩
    have hcard : ((selbergDivisors E z).card : ℝ) ≤ C_card * (Q : ℝ) ^ 6 * z :=
      (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans <| (hCard E z hz1).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCcard_ge (pow_nonneg hQpos.le 6))
          hzpos.le)
    exact (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard 2).trans_eq (by ring)
  let R : ℝ := NumberField.dedekindZeta_residue E
  have hRpos : 0 < R := NumberField.dedekindZeta_residue_pos E
  have hMel_one (Y : ℝ) (hY : 0 < Y) :
      Summable (fun m : ℕ ↦ (TauCeti.normCoeff E (1 : TauCeti.IdealArithmeticFunction E) m).re *
        Real.exp (-(m : ℝ) / Y)) ∧
      |(∑' m : ℕ, (TauCeti.normCoeff E (1 : TauCeti.IdealArithmeticFunction E) m).re *
          Real.exp (-(m : ℝ) / Y)) - R * Y| ≤ 27 * C_mel * (Q : ℝ) ^ 6 * Y ^ (1 / 2 : ℝ) := by
    obtain ⟨hsum, hbd⟩ := mellin_one_real_bound hMel1_hyp E Y hY
    exact ⟨hsum, hbd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hCmel_ge (by norm_num)) (pow_nonneg hQpos.le 6))
      (Real.rpow_nonneg hY.le _))⟩
  have hQ_mod_eq : (NumberField.discr E).natAbs *
      Ideal.absNorm (GlobalNumberFields.Modulus.one E).finitePart * n ^ n = Q := by
    rw [GlobalNumberFields.Modulus.one_finitePart, Ideal.absNorm_top, mul_one]
  obtain ⟨hsum3, hbd3⟩ :=
    (hMel E (GlobalNumberFields.Modulus.one E)).2.2.1 β₁ z hβ34 hβ1 hzpos hzero
  have hfn3 (m : ℕ) : Complex.reCLM (TauCeti.normCoeff E (1 : TauCeti.IdealArithmeticFunction E) m *
        ((m : ℝ) ^ (-β₁) : ℝ) * (Real.exp (-(m : ℝ) / z) : ℂ)) =
      (TauCeti.normCoeff E (1 : TauCeti.IdealArithmeticFunction E) m).re *
        (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) := by
    simp only [Complex.reCLM_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      normCoeff_one_im E m, mul_zero, sub_zero]
  have hre3 := (Complex.abs_re_le_norm _).trans hbd3
  have hmain_re : ((R : ℂ) * Complex.Gamma (1 - (β₁ : ℂ)) * (z : ℂ) ^ (1 - (β₁ : ℂ))).re =
      R * Real.Gamma (1 - β₁) * z ^ (1 - β₁) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.Gamma_ofReal,
      ← Complex.ofReal_cpow hzpos.le, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  rw [Complex.sub_re, ← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum3,
    tsum_congr hfn3, hQ_mod_eq, hmain_re] at hre3
  have hsum3_re : Summable fun m : ℕ ↦
      (TauCeti.normCoeff E (1 : TauCeti.IdealArithmeticFunction E) m).re *
        (m : ℝ) ^ (-β₁) * Real.exp (-(m : ℝ) / z) := by
    convert hsum3.map Complex.reCLM Complex.reCLM.continuous using 1
    ext m; exact (hfn3 m).symm
  have hRG : R / selbergG E z ≤ 18 * (1 - β₁) :=
    dedekind_ratio_le_eighteen_mul_sub hβ1 h1β24 hz1 hz_pow_le2 hRpos.le
      (by
        calc 27 * C_mel * (Q : ℝ) ^ 6 * z ^ (1 / 2 - β₁)
            ≤ 27 * C_mel * (Q : ℝ) ^ 6 * (108 * C_mel * (Q : ℝ) ^ 6)⁻¹ :=
              mul_le_mul_of_nonneg_left hz_half_sub (by positivity)
          _ = 1 / 4 := by field_simp [hQpos.ne', (show 0 < C_mel by linarith).ne']; ring)
      (hMel_one z hzpos).1 (by linarith [(abs_le.mp (hMel_one z hzpos).2).2]) hsum3_re
      (by
        have h1 : C_mel0 * (Q : ℝ) ^ 5 * z ^ (1 / 2 - β₁) ≤
            C_mel * (Q : ℝ) ^ 6 * (108 * C_mel * (Q : ℝ) ^ 6)⁻¹ :=
          mul_le_mul (mul_le_mul hCmel_ge (pow_le_pow_right₀ hQ1r (by norm_num))
            (pow_nonneg hQpos.le 5) (by linarith)) hz_half_sub (Real.rpow_nonneg hzpos.le _)
            (by positivity)
        have h2 : C_mel * (Q : ℝ) ^ 6 * (108 * C_mel * (Q : ℝ) ^ 6)⁻¹ = 1 / 108 := by
          field_simp [hQpos.ne', (show 0 < C_mel by linarith).ne']
        linarith [(abs_le.mp hre3).1])
  refine ⟨Y₀, hY₀_ge2, hY₀_geQ, hY₀_m8, hlogY₀, fun U hU ↦ ?_⟩
  have hUpos : 0 < U := by linarith
  have hsel := dedekind_selberg_dyadic_bound hz1 (hY₀_ge_z.trans hU) hUpos (by positivity) hMel_one
  have hmain_bd : R * U / selbergG E z ≤ 18 * (1 - β₁) * U := by
    rw [show R * U / selbergG E z = (R / selbergG E z) * U by ring]
    exact mul_le_mul_of_nonneg_right hRG hUpos.le
  have herr_bd : ((selbergDivisors E z).card : ℝ) ^ 2 *
      (27 * C_mel * (Q : ℝ) ^ 6 * U ^ (1 / 2 : ℝ)) ≤ (1 - β₁) * U := by
    have hsqrtU : Real.sqrt Y₀ ≤ U ^ (1 / 2 : ℝ) := by
      rw [Real.sqrt_eq_rpow]; exact Real.rpow_le_rpow (by linarith) hU (by norm_num)
    have hUeq : U ^ (1 / 2 : ℝ) * U ^ (1 / 2 : ℝ) = U := by rw [← Real.rpow_add hUpos]; norm_num
    calc _ ≤ (C_card ^ 2 * (Q : ℝ) ^ 12 * z ^ 2) * (27 * C_mel * (Q : ℝ) ^ 6 * U ^ (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hsq_card (by positivity)
      _ = (27 * C_mel * C_card ^ 2 * (Q : ℝ) ^ 18 * z ^ 2) * U ^ (1 / 2 : ℝ) := by ring
      _ ≤ ((1 - β₁) * U ^ (1 / 2 : ℝ)) * U ^ (1 / 2 : ℝ) :=
          mul_le_mul_of_nonneg_right (hY₀_sqrt.trans (mul_le_mul_of_nonneg_left hsqrtU h1β_pos.le))
            (by positivity)
      _ = (1 - β₁) * U := by rw [mul_assoc, hUeq]
  exact hsel.trans (by nlinarith [mul_pos h1β_pos hUpos])

/-- **Deuring–Heilbronn Selberg dyadic prime upper bound**: from `hHT`, there exist absolute
constants `c₀ > 0`, `A_Y ≥ 1`, `C_Y ≥ 0` such that whenever a real ray class character `χ₁`
(`χ₁ ^ 2 = 1`) has a real zero `β₁ ∈ (3/4, 1)` with `1 - β₁ < 1/24` and
`(1 - β₁) * log Q ≤ c₀`, there is a cutoff `Y₀ ≥ max 2 Q` with `Y₀ ^ (-1/8) ≤ 1 - β₁` and
`log Y₀ ≤ A_Y * log Q + C_Y` such that for all `U ≥ Y₀`,
`∑_{U < N(𝔭) ≤ 2 U} r(𝔭) ≤ 160 * (1 - β₁) * U`, where `r(𝔭) = 1` if `χ₁ = 1` and
`r(𝔭) = 1 + Re(χ₁(𝔭))` if `χ₁ ≠ 1`. -/
theorem deuring_prime_dyadic_bound
    (hHT : ∀ (K : Type) [Field K] [NumberField K] (χ : PrimitiveRayClassCharacter K),
      ∃ d : AnalyticLFunctionData,
        d.degree = Module.finrank ℚ K ∧
        (d.conductor : ℕ) = (NumberField.discr K).natAbs * Ideal.absNorm χ.conductor.finitePart ∧
        d.coeff = TauCeti.normCoeff K χ.character.toUnitaryIdealWeight.toIdealArithmeticFunction ∧
        (∀ μ ∈ d.gammaR, μ = 0 ∨ μ = 1) ∧ (∀ ν ∈ d.gammaC, ν = 0) ∧
        (χ.character ≠ 1 → d.polarOrder = 0) ∧
        (χ.character = 1 → d.polarOrder = Finsupp.single 0 1 + Finsupp.single 1 1) ∧
        d.HasDirichletAgreement ∧ d.HasMeromorphicContinuation ∧
        d.HasFunctionalEquation ∧ d.IsFiniteOrder ∧
        (χ.character ≠ 1 → Differentiable ℂ (lFunction d)) ∧
        (χ.character = 1 → ∀ s : ℂ, s ≠ 1 → AnalyticAt ℂ (lFunction d) s)) :
    ∃ (c₀ A_Y C_Y : ℝ), 0 < c₀ ∧ 1 ≤ A_Y ∧ 0 ≤ C_Y ∧
      ∀ (K : Type) [Field K] [NumberField K] (𝔪 : GlobalNumberFields.Modulus K)
        (χ₁ : GlobalNumberFields.RayClassCharacter 𝔪) (β₁ : ℝ),
        χ₁ ^ 2 = 1 → 3 / 4 < β₁ → β₁ < 1 → 1 - β₁ < 1 / 24 →
        heckeLFunctionC (PrimitiveRayClassCharacter.of χ₁).character (β₁ : ℂ) = 0 →
        (1 - β₁) * Real.log (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
          (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ≤ c₀ →
        ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧
          (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) ≤ Y₀ ∧
          Y₀ ^ (-(1 / 8 : ℝ)) ≤ 1 - β₁ ∧
          Real.log Y₀ ≤ A_Y * Real.log (((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart *
            (Module.finrank ℚ K) ^ (Module.finrank ℚ K) : ℕ) : ℝ) + C_Y ∧
          ∀ U : ℝ, Y₀ ≤ U →
            ∑' 𝔭 : HeightOneSpectrum (𝓞 K),
              (if U < (Ideal.absNorm 𝔭.asIdeal : ℝ) ∧ (Ideal.absNorm 𝔭.asIdeal : ℝ) ≤ 2 * U then
                (if χ₁ = 1 then (1 : ℝ) else 1 + (χ₁.toMultiplicativeIdealWeight 𝔭.asIdeal).re)
              else 0) ≤ 160 * (1 - β₁) * U := by
  obtain ⟨c₀_D, A_D, C_D, hcD_pos, hAD1, hCD0, hDed⟩ := dedekind_prime_dyadic_bound hHT
  refine ⟨c₀_D / 10, 10 * A_D, C_D, by positivity, by linarith, hCD0,
    fun K _ _ 𝔪 χ₁ β₁ hsq hβ34 hβ1 h1β24 hzero hsmall ↦ ?_⟩
  let n : ℕ := Module.finrank ℚ K
  let Q : ℕ := (NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart * n ^ n
  have hQ2 : 2 ≤ Q := two_le_modulusAnalyticConductor_of_real_zero K 𝔪 χ₁ β₁ (by linarith) hβ1 hzero
  have hQ2r : (2 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ2
  have hQpos : (0 : ℝ) < (Q : ℝ) := by linarith
  have hlogQ_nn : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (by linarith)
  have hd_pos : 1 ≤ (NumberField.discr K).natAbs :=
    Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero K))
  have hm_pos : 1 ≤ Ideal.absNorm 𝔪.finitePart :=
    Nat.one_le_iff_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp 𝔪.finitePart_ne_bot)
  have hnn_pos : 1 ≤ n ^ n := Nat.one_le_pow n n Module.finrank_pos
  have h1β_pos : 0 < 1 - β₁ := by linarith
  by_cases hχ1 : χ₁ = 1
  · subst hχ1; simp only [↓reduceIte]
    rw [heckeLFunctionC_one_eq_dedekindZetaC_ds] at hzero
    let QK : ℕ := (NumberField.discr K).natAbs * n ^ n
    have hQK_le : QK ≤ Q := by
      dsimp only [QK, Q]
      calc (NumberField.discr K).natAbs * n ^ n
          = (NumberField.discr K).natAbs * 1 * n ^ n := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_pos)
    have hlogQK_le : Real.log (QK : ℝ) ≤ Real.log (Q : ℝ) :=
      Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hd_pos hnn_pos)) (by exact_mod_cast hQK_le)
    obtain ⟨Y₀K, hY2, _, hYm8, hlogYK, hbdK⟩ := hDed K β₁ hβ34 hβ1 h1β24 hzero
      (by nlinarith [mul_le_mul_of_nonneg_left hlogQK_le h1β_pos.le])
    let Y₀ : ℝ := max Y₀K (Q : ℝ)
    refine ⟨Y₀, le_trans hY2 (le_max_left _ _), le_max_right _ _,
      (Real.rpow_le_rpow_of_nonpos (by linarith) (le_max_left _ _) (by norm_num)).trans hYm8, ?_,
      fun U hU ↦ hbdK U (le_trans (le_max_left _ _) hU)⟩
    have hlogY : Real.log Y₀ = max (Real.log Y₀K) (Real.log (Q : ℝ)) := by
      dsimp only [Y₀]
      rcases le_total Y₀K (Q : ℝ) with hle | hle
      · rw [max_eq_right hle, max_eq_right (Real.log_le_log (by linarith) hle)]
      · rw [max_eq_left hle, max_eq_left (Real.log_le_log hQpos hle)]
    have hlogYK_nn : 0 ≤ Real.log (QK : ℝ) :=
      Real.log_nonneg (by exact_mod_cast Nat.mul_pos hd_pos hnn_pos)
    rw [hlogY]; exact max_le (by nlinarith) (by nlinarith)
  · simp only [ite_eq_right hχ1]
    obtain ⟨E, _, _, hfinQE, hdiscrE, hzeroE, hdom⟩ :=
      exists_quadratic_extension_of_realChar hHT hχ1 hsq hβ1 hzero
    let QE : ℕ := (NumberField.discr E).natAbs * Module.finrank ℚ E ^ Module.finrank ℚ E
    have hQE_pos : (0 : ℝ) < (QE : ℝ) := Nat.cast_pos.mpr (Nat.mul_pos
      (Int.natAbs_pos.mpr (NumberField.discr_ne_zero E)) (Nat.pow_pos Module.finrank_pos))
    have hQE_le : QE ≤ Q ^ 10 := by
      have h4n : 4 ^ n ≤ Q ^ 6 := by
        by_cases h4 : 4 ≤ n
        · exact ((Nat.pow_le_pow_left h4 n).trans
            (le_mul_of_one_le_left (Nat.zero_le _) (Nat.mul_le_mul hd_pos hm_pos))).trans
            (Nat.le_self_pow (by norm_num) Q)
        · have hn0 : 0 < n := Module.finrank_pos
          have hlt : n < 4 := by omega
          exact (show 4 ^ n ≤ 2 ^ 6 by interval_cases n <;> norm_num).trans
            (Nat.pow_le_pow_left hQ2 6)
      have h2n : (2 * n) ^ (2 * n) = 4 ^ n * (n ^ n) ^ 2 := by
        rw [mul_pow, pow_mul, show (2 : ℕ) ^ 2 = 4 by norm_num, mul_comm 2 n, pow_mul]
      have hd_le_Q : (NumberField.discr K).natAbs ≤ Q := by
        dsimp only [Q]; calc (NumberField.discr K).natAbs
            = (NumberField.discr K).natAbs * 1 * 1 := by ring
          _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hm_pos) hnn_pos
      have hdiscrE_le : (NumberField.discr E).natAbs ≤ Q ^ 2 := by
        calc (NumberField.discr E).natAbs
            ≤ (NumberField.discr K).natAbs *
                ((NumberField.discr K).natAbs * Ideal.absNorm 𝔪.finitePart) := by
              simpa [sq, mul_assoc] using hdiscrE
          _ ≤ Q * Q := Nat.mul_le_mul hd_le_Q (Nat.le_mul_of_pos_right _ hnn_pos)
          _ = Q ^ 2 := by ring
      dsimp only [QE]; rw [hfinQE, h2n]
      calc (NumberField.discr E).natAbs * (4 ^ n * (n ^ n) ^ 2)
          ≤ Q ^ 2 * (Q ^ 6 * Q ^ 2) := Nat.mul_le_mul hdiscrE_le (Nat.mul_le_mul h4n
            (Nat.pow_le_pow_left
              (le_mul_of_one_le_left (Nat.zero_le _) (Nat.mul_le_mul hd_pos hm_pos)) 2))
        _ = Q ^ 10 := by ring
    have hlogQE_le : Real.log (QE : ℝ) ≤ 10 * Real.log (Q : ℝ) := by
      simpa [Real.log_pow] using
        Real.log_le_log hQE_pos (by exact_mod_cast hQE_le : (QE : ℝ) ≤ (Q : ℝ) ^ 10)
    obtain ⟨Y₀E, hY2, _, hYm8, hlogYE, hbdE⟩ := hDed E β₁ hβ34 hβ1 h1β24 hzeroE
      (by nlinarith [mul_le_mul_of_nonneg_left hlogQE_le h1β_pos.le])
    let Y₀ : ℝ := max Y₀E (Q : ℝ)
    have hm_le_Q : (Ideal.absNorm 𝔪.finitePart : ℝ) ≤ (Q : ℝ) := by
      have h1 : Ideal.absNorm 𝔪.finitePart = 1 * Ideal.absNorm 𝔪.finitePart * 1 := by ring
      exact_mod_cast h1.trans_le (Nat.mul_le_mul (Nat.mul_le_mul_right _ hd_pos) hnn_pos)
    refine ⟨Y₀, le_trans hY2 (le_max_left _ _), le_max_right _ _,
      (Real.rpow_le_rpow_of_nonpos (by linarith) (le_max_left _ _) (by norm_num)).trans hYm8, ?_,
      fun U hU ↦ (hdom U (hm_le_Q.trans ((le_max_right Y₀E (Q : ℝ)).trans hU))).trans
        (hbdE U (le_trans (le_max_left _ _) hU))⟩
    have hlogY : Real.log Y₀ = max (Real.log Y₀E) (Real.log (Q : ℝ)) := by
      dsimp only [Y₀]; rcases le_total Y₀E (Q : ℝ) with hle | hle
      · rw [max_eq_right hle, max_eq_right (Real.log_le_log (by linarith) hle)]
      · rw [max_eq_left hle, max_eq_left (Real.log_le_log hQpos hle)]
    rw [hlogY]; exact max_le (by nlinarith) (by nlinarith)

end DedekindSieve

end TauCeti.LFunctions
