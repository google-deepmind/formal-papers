/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.PowerSeries.Basic
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldIdelic
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldReciprocity
public import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldTwist

import Mathlib.FieldTheory.Finite.Basic
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor
import PaperLib.NumberTheory.ClassFieldHecke.FunctionFieldRay

/-!
# Hecke $L$-Series Definitions, Local Gauss Sums, and Unramified Top-Degree Norm

Basic definitions of the divisor character `heckeDivisorValue`, complete $L$-series
`heckeCompleteLSeries`, $L$-polynomial `heckeCompleteLPoly`, analytic $L$-functions
`heckeCompleteL` and `heckeFiniteL`, primitive local Gauss sum orthogonality, and the unramified
polynomiality and leading coefficient norm theorem for idelic Hecke characters on global function
fields.

## Main declarations

* `TauCeti.FunctionField.heckeDivisorValue`, `TauCeti.FunctionField.heckeLSeriesCoeff`,
  `TauCeti.FunctionField.heckeCompleteLSeries`, `TauCeti.FunctionField.heckeLDegree`,
  `TauCeti.FunctionField.heckeCompleteLPoly`, `TauCeti.FunctionField.heckeCompleteL`,
  `TauCeti.FunctionField.heckeFiniteL`.
* `TauCeti.FunctionField.norm_sq_localGaussSum`,
  `TauCeti.FunctionField.heckeLSeriesCoeff_unramified`.
-/

@[expose] public section

open TauCeti AlgebraicGeometry Polynomial
open scoped BigOperators WithZero

namespace TauCeti.FunctionField

/-! ### 1. Divisor character, formal complete $L$-series, and analytic $L$-functions -/

section Definitions

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]

/-- Multiplicative divisor value $\xi(D) = \prod_{P \in \mathrm{supp}\, D} \chi(P)^{D(P)}$
for an effective divisor $D \ge 0$ (extending `heckePlaceValue`, vanishing whenever $D$ meets a
ramified place of $\xi$). -/
noncomputable def heckeDivisorValue (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (D : Divisor Fq K) : ℂ :=
  ∏ P ∈ D.support, heckePlaceValue hK ξ P ^ (D.coeff P).toNat

lemma heckeDivisorValue_def (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (D : Divisor Fq K) :
    heckeDivisorValue hK ξ D =
      ∏ P ∈ D.support, heckePlaceValue hK ξ P ^ (D.coeff P).toNat := rfl

@[simp, grind =] lemma heckeDivisorValue_zero (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) :
    heckeDivisorValue hK ξ 0 = 1 := by
  simp [heckeDivisorValue_def]

@[simp, grind =] lemma heckeDivisorValue_ofPoint (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (P : Place Fq K) :
    heckeDivisorValue hK ξ (WeilDivisor.ofPoint P) = heckePlaceValue hK ξ P := by
  rw [heckeDivisorValue_def]
  have hsupp : (WeilDivisor.ofPoint P).support = {P} := by
    ext Q; rw [Finset.mem_singleton, WeilDivisor.mem_support_iff]
    constructor
    · intro hQ; by_contra hne; exact hQ (WeilDivisor.coeff_ofPoint_of_ne hne)
    · rintro rfl; rw [WeilDivisor.coeff_ofPoint_self]; exact one_ne_zero
  rw [hsupp, Finset.prod_singleton, WeilDivisor.coeff_ofPoint_self]; simp

lemma heckeDivisorValue_eq_zero_of_ramified (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) {D : Divisor Fq K} (hD : 0 ≤ D)
    {P : Place Fq K} (hDP : D.coeff P ≠ 0) (hram : localConductorExp hK ξ P ≠ 0) :
    heckeDivisorValue hK ξ D = 0 := by
  rw [heckeDivisorValue_def]
  refine Finset.prod_eq_zero (WeilDivisor.mem_support_iff.mpr hDP) ?_
  rw [heckePlaceValue_of_ramified hK ξ hram]
  have hpos : 0 < (D.coeff P).toNat := by
    have h0 := WeilDivisor.coeff_nonneg hD P; omega
  exact zero_pow hpos.ne'

lemma heckeDivisorValue_add (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) {D₁ D₂ : Divisor Fq K}
    (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂) :
    heckeDivisorValue hK ξ (D₁ + D₂) =
      heckeDivisorValue hK ξ D₁ * heckeDivisorValue hK ξ D₂ := by
  classical
  have hprod_sub : ∀ (D : Divisor Fq K) (T : Finset (Place Fq K)), D.support ⊆ T →
      heckeDivisorValue hK ξ D = ∏ P ∈ T, heckePlaceValue hK ξ P ^ (D.coeff P).toNat :=
    fun D T hT ↦ by
      rw [heckeDivisorValue_def]
      exact Finset.prod_subset hT fun P _ hPn ↦ by
        rw [show D.coeff P = 0 from Finsupp.notMem_support_iff.mp hPn, Int.toNat_zero, pow_zero]
  let T := D₁.support ∪ D₂.support
  rw [hprod_sub (D₁ + D₂) T Finsupp.support_add, hprod_sub D₁ T Finset.subset_union_left,
    hprod_sub D₂ T Finset.subset_union_right, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  rw [WeilDivisor.coeff_add, ← pow_add]
  congr 1
  have h1 := WeilDivisor.coeff_nonneg hD₁ P
  have h2 := WeilDivisor.coeff_nonneg hD₂ P
  omega

lemma heckeDivisorValue_inv (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (D : Divisor Fq K) :
    heckeDivisorValue hK ξ⁻¹ D = starRingEnd ℂ (heckeDivisorValue hK ξ D) := by
  rw [heckeDivisorValue_def, heckeDivisorValue_def, map_prod]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  rw [map_pow]; congr 1
  have hcond : localConductorExp hK ξ⁻¹ P = localConductorExp hK ξ P := by
    rw [localConductorExp_def, localConductorExp_def,
      show localComponent ξ⁻¹ P = (localComponent ξ P)⁻¹ from MonoidHom.ext fun _ ↦ rfl,
      localCharConductorExp_inv]
  rw [heckePlaceValue_def, heckePlaceValue_def, hcond]
  split_ifs with h
  · let _ := isNonarchimedeanLocalField_completion hK P
    change ((ξ⁻¹ (ofPlaceCompletionUnits P (exists_isUniformizer P.Completion).choose) :
        Circle) : ℂ) =
      starRingEnd ℂ ((ξ (ofPlaceCompletionUnits P (exists_isUniformizer P.Completion).choose) :
        Circle) : ℂ)
    rw [MonoidHom.inv_apply, Circle.coe_inv_eq_conj]
  · simp

lemma localConductorExp_mul_normTwist (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) (t : ℝ) (P : Place Fq K) :
    localConductorExp hK (ξ * normTwistChar Fq K t) P = localConductorExp hK ξ P := by
  have hnt : localConductorExp hK (normTwistChar Fq K t) P = 0 := by
    rw [← isUnramifiedAt_def,
      isUnramifiedAt_iff hK (isIdelicHeckeChar_normTwistChar Fq K hK t).continuous P]
    let _ := isNonarchimedeanLocalField_completion hK P
    dsimp only; rw [le_iff_mem_imp_mem]; intro u hu
    rw [MonoidHom.mem_ker, localComponent_apply, normTwistChar_apply,
      ideleDegree_ofPlaceCompletionUnits,
      (mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mp hu]; simp
  have hle1 : localConductorExp hK (ξ * normTwistChar Fq K t) P ≤ localConductorExp hK ξ P := by
    rw [localConductorExp_le_iff hK
      (hξ.mul (isIdelicHeckeChar_normTwistChar Fq K hK t).continuous) P]
    let _ := isNonarchimedeanLocalField_completion hK P
    dsimp only; rw [le_iff_mem_imp_mem]; intro u hu
    have h1 := unitFiltration_localConductorExp_le_ker hK hξ P hu
    have h2 := (isUnramifiedAt_iff hK (isIdelicHeckeChar_normTwistChar Fq K hK t).continuous P).mp
      hnt (unitFiltration_antitone (Nat.zero_le _) hu)
    rw [MonoidHom.mem_ker, localComponent_apply] at h1 h2 ⊢
    change ξ _ * normTwistChar Fq K t _ = 1; rw [h1, h2, one_mul]
  have hle2 : localConductorExp hK ξ P ≤ localConductorExp hK (ξ * normTwistChar Fq K t) P := by
    rw [localConductorExp_le_iff hK hξ P]
    let _ := isNonarchimedeanLocalField_completion hK P
    dsimp only; rw [le_iff_mem_imp_mem]; intro u hu
    have h1 := unitFiltration_localConductorExp_le_ker hK
      (hξ.mul (isIdelicHeckeChar_normTwistChar Fq K hK t).continuous) P hu
    have h2 := (isUnramifiedAt_iff hK (isIdelicHeckeChar_normTwistChar Fq K hK t).continuous P).mp
      hnt (unitFiltration_antitone (Nat.zero_le _) hu)
    rw [MonoidHom.mem_ker, localComponent_apply] at h1 h2 ⊢
    change ξ _ * normTwistChar Fq K t _ = 1 at h1; rw [h2, mul_one] at h1; exact h1
  exact le_antisymm hle1 hle2

lemma heckeDivisorValue_mul_normTwist (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) (t : ℝ)
    {D : Divisor Fq K} (hD : 0 ≤ D) :
    heckeDivisorValue hK (ξ * normTwistChar Fq K t) D =
      heckeDivisorValue hK ξ D *
        (Circle.exp (-(t * Real.log (Nat.card Fq))) : ℂ) ^ (Divisor.degree D).toNat := by
  have hplace : ∀ P : Place Fq K,
      heckePlaceValue hK (ξ * normTwistChar Fq K t) P =
        heckePlaceValue hK ξ P * (Circle.exp (-(t * Real.log (Nat.card Fq))) : ℂ) ^ P.degree := by
    intro P
    rw [heckePlaceValue_def, heckePlaceValue_def, localConductorExp_mul_normTwist hK hξ t P]
    split_ifs with h
    · let _ := isNonarchimedeanLocalField_completion hK P
      let ϖ := (exists_isUniformizer P.Completion).choose
      have hϖ_ord : P.completionPlace.ord (ϖ : P.Completion) = 1 := by
        have hu := (isUniformizer_def ϖ).mp (exists_isUniformizer P.Completion).choose_spec
        rw [← toAdd_normalizedValuation_completion, hu, toAdd_ofAdd]
      change ((ξ (ofPlaceCompletionUnits P ϖ) *
        normTwistChar Fq K t (ofPlaceCompletionUnits P ϖ) : Circle) : ℂ) = _
      rw [Circle.coe_mul, normTwistChar_apply, ideleDegree_ofPlaceCompletionUnits, hϖ_ord,
        mul_one, ← Circle.coe_pow]
      congr 2; rw [← Circle.exp_nsmul]; congr 1; push_cast; ring
    · simp
  rw [heckeDivisorValue_def, heckeDivisorValue_def]
  have hdeg : (Divisor.degree D).toNat = ∑ P ∈ D.support, (D.coeff P).toNat * P.degree := by
    have hd : Divisor.degree D = ((∑ P ∈ D.support, (D.coeff P).toNat * P.degree : ℕ) : ℤ) := by
      rw [Divisor.degree_eq_sum_support, Nat.cast_sum]
      refine Finset.sum_congr rfl fun P _ ↦ ?_
      change D.coeff P * (P.degree : ℤ) = ((D.coeff P).toNat * P.degree : ℕ)
      rw [Nat.cast_mul, Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg hD P)]
    rw [hd, Int.toNat_natCast]
  rw [hdeg, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun P _ ↦ ?_
  rw [hplace P, mul_pow, ← pow_mul, mul_comm P.degree]

/-- Degree-$n$ coefficient $a_n(\xi) = \sum_{D \ge 0, \deg D = n} \xi(D)$ of the complete Hecke
$L$-series. -/
noncomputable def heckeLSeriesCoeff (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (n : ℕ) : ℂ :=
  have _ : Finite (Divisor.effectiveDivisorsOfDegree Fq K n) :=
    (Divisor.finite_effectiveDivisorsOfDegree hK n).to_subtype
  let _ : Fintype (Divisor.effectiveDivisorsOfDegree Fq K n) := Fintype.ofFinite _
  ∑ D : Divisor.effectiveDivisorsOfDegree Fq K n, heckeDivisorValue hK ξ D.val

lemma heckeLSeriesCoeff_def (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (n : ℕ) :
    heckeLSeriesCoeff hK ξ n =
      have _ : Finite (Divisor.effectiveDivisorsOfDegree Fq K n) :=
        (Divisor.finite_effectiveDivisorsOfDegree hK n).to_subtype
      let _ : Fintype (Divisor.effectiveDivisorsOfDegree Fq K n) := Fintype.ofFinite _
      ∑ D : Divisor.effectiveDivisorsOfDegree Fq K n, heckeDivisorValue hK ξ D.val := rfl

@[simp, grind =] lemma heckeLSeriesCoeff_zero (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) :
    heckeLSeriesCoeff hK ξ 0 = 1 := by
  classical
  have _ : Finite (Divisor.effectiveDivisorsOfDegree Fq K 0) :=
    (Divisor.finite_effectiveDivisorsOfDegree hK 0).to_subtype
  let _ : Fintype (Divisor.effectiveDivisorsOfDegree Fq K 0) := Fintype.ofFinite _
  rw [heckeLSeriesCoeff_def]
  let d₀ : Divisor.effectiveDivisorsOfDegree Fq K 0 := ⟨0, le_rfl, Divisor.degree_zero⟩
  have huniq : Unique (Divisor.effectiveDivisorsOfDegree Fq K 0) :=
    ⟨⟨d₀⟩, fun D ↦ Subtype.ext <| by
      have hmem : D.val ∈ ({0} : Set (Divisor Fq K)) :=
        (Divisor.effectiveDivisorsOfDegree_zero hK) ▸ D.property
      exact Set.mem_singleton_iff.mp hmem⟩
  rw [Fintype.sum_unique, show (default : Divisor.effectiveDivisorsOfDegree Fq K 0).val = 0 from
    congrArg Subtype.val (huniq.uniq d₀).symm]
  exact heckeDivisorValue_zero hK ξ

lemma heckeLSeriesCoeff_inv (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (n : ℕ) :
    heckeLSeriesCoeff hK ξ⁻¹ n = starRingEnd ℂ (heckeLSeriesCoeff hK ξ n) := by
  rw [heckeLSeriesCoeff_def, heckeLSeriesCoeff_def, map_sum]
  exact Finset.sum_congr rfl fun D _ ↦ heckeDivisorValue_inv hK ξ D.val

lemma heckeLSeriesCoeff_mul_normTwist (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) (t : ℝ) (n : ℕ) :
    heckeLSeriesCoeff hK (ξ * normTwistChar Fq K t) n =
      heckeLSeriesCoeff hK ξ n * (Circle.exp (-(t * Real.log (Nat.card Fq))) : ℂ) ^ n := by
  rw [heckeLSeriesCoeff_def, heckeLSeriesCoeff_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun D _ ↦ ?_
  rw [heckeDivisorValue_mul_normTwist hK hξ t D.property.1, D.property.2, Int.toNat_natCast]

/-- Formal complete Hecke $L$-series $\Lambda_{\mathrm{ser}}(u, \xi) =
\sum_{n = 0}^\infty a_n(\xi)\, u^n \in \mathbb{C}\llbracket u \rrbracket$. -/
noncomputable def heckeCompleteLSeries (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) : PowerSeries ℂ :=
  PowerSeries.mk (heckeLSeriesCoeff hK ξ)

lemma heckeCompleteLSeries_def (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) :
    heckeCompleteLSeries hK ξ = PowerSeries.mk (heckeLSeriesCoeff hK ξ) := rfl

@[simp, grind =] lemma coeff_heckeCompleteLSeries (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (n : ℕ) :
    PowerSeries.coeff n (heckeCompleteLSeries hK ξ) = heckeLSeriesCoeff hK ξ n :=
  PowerSeries.coeff_mk n _

/-- Conductor degree $N(\xi) = \max(0, 2g - 2 + \deg \mathfrak{m}(\xi)) \in \mathbb{N}$. -/
noncomputable def heckeLDegree (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) : ℕ :=
  (2 * (genus Fq K : ℤ) - 2 + Divisor.degree (conductorDivisor hK ξ)).toNat

lemma heckeLDegree_def (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) :
    heckeLDegree hK ξ =
      (2 * (genus Fq K : ℤ) - 2 + Divisor.degree (conductorDivisor hK ξ)).toNat := rfl

lemma heckeLDegree_inv (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) :
    heckeLDegree hK ξ⁻¹ = heckeLDegree hK ξ := by
  have hcd : conductorDivisor hK ξ⁻¹ = conductorDivisor hK ξ := WeilDivisor.ext fun P ↦ by
    rw [coeff_conductorDivisor hK hξ.inv P, coeff_conductorDivisor hK hξ P,
      localConductorExp_def, localConductorExp_def,
      show localComponent ξ⁻¹ P = (localComponent ξ P)⁻¹ from MonoidHom.ext fun _ ↦ rfl,
      localCharConductorExp_inv]
  rw [heckeLDegree_def, heckeLDegree_def, hcd]

lemma heckeLDegree_mul_normTwist (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : Continuous ξ) (t : ℝ) :
    heckeLDegree hK (ξ * normTwistChar Fq K t) = heckeLDegree hK ξ := by
  have hcd : conductorDivisor hK (ξ * normTwistChar Fq K t) = conductorDivisor hK ξ :=
    WeilDivisor.ext fun P ↦ by
      rw [coeff_conductorDivisor hK
          (hξ.mul (isIdelicHeckeChar_normTwistChar Fq K hK t).continuous) P,
        coeff_conductorDivisor hK hξ P, localConductorExp_mul_normTwist hK hξ t P]
  rw [heckeLDegree_def, heckeLDegree_def, hcd]

/-- Complete Hecke $L$-polynomial
$\Lambda_{\mathrm{poly}}(u, \xi) = \sum_{n=0}^{N(\xi)} a_n(\xi)\, u^n \in \mathbb{C}[u]$. -/
noncomputable def heckeCompleteLPoly (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) : Polynomial ℂ :=
  ∑ n ∈ Finset.range (heckeLDegree hK ξ + 1),
    Polynomial.monomial n (heckeLSeriesCoeff hK ξ n)

lemma heckeCompleteLPoly_def (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) :
    heckeCompleteLPoly hK ξ =
      ∑ n ∈ Finset.range (heckeLDegree hK ξ + 1),
        Polynomial.monomial n (heckeLSeriesCoeff hK ξ n) := rfl

@[simp, grind =] lemma coeff_heckeCompleteLPoly (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (n : ℕ) :
    (heckeCompleteLPoly hK ξ).coeff n =
      if n ≤ heckeLDegree hK ξ then heckeLSeriesCoeff hK ξ n else 0 := by
  rw [heckeCompleteLPoly_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial_apply, Finset.sum_ite_eq, Finset.mem_range,
    Nat.lt_succ_iff]

/-- Analytic complete Hecke $L$-function
$\Lambda(s, \xi) = \Lambda_{\mathrm{poly}}(q^{-s}, \xi)$. -/
noncomputable def heckeCompleteL (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (s : ℂ) : ℂ :=
  (heckeCompleteLPoly hK ξ).eval ((Nat.card Fq : ℂ) ^ (-s))

lemma heckeCompleteL_def (hK : IsFunctionField Fq K)
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (s : ℂ) :
    heckeCompleteL hK ξ s = (heckeCompleteLPoly hK ξ).eval ((Nat.card Fq : ℂ) ^ (-s)) := rfl

/-- Finite Hecke $L$-function $L(s, \xi) = \Lambda(s, \xi) \prod_{w \in S_\infty}
(1 - \chi(w) q^{-d_w s})$ relative to an affine Dedekind model $\mathcal{O}$. -/
noncomputable def heckeFiniteL (hK : IsFunctionField Fq K) (O : Type*) [CommRing O] [Algebra O K]
    [Algebra Fq O] [IsScalarTower Fq O K] [Algebra.FiniteType Fq O]
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (s : ℂ) : ℂ :=
  heckeCompleteL hK ξ s *
    ∏ w ∈ infinitePlacesFinset Fq K O hK,
      (1 - heckePlaceValue hK ξ w * (Nat.card Fq : ℂ) ^ (-(w.degree : ℂ) * s))

lemma heckeFiniteL_def (hK : IsFunctionField Fq K) (O : Type*) [CommRing O] [Algebra O K]
    [Algebra Fq O] [IsScalarTower Fq O K] [Algebra.FiniteType Fq O]
    (ξ : FunctionFieldIdeleGroup Fq K →* Circle) (s : ℂ) :
    heckeFiniteL hK O ξ s =
      heckeCompleteL hK ξ s *
        ∏ w ∈ infinitePlacesFinset Fq K O hK,
          (1 - heckePlaceValue hK ξ w * (Nat.card Fq : ℂ) ^ (-(w.degree : ℂ) * s)) := rfl

end Definitions

/-! ### 2. Primitive local Gauss sums and unramified top-degree norm -/

section UnramifiedAndGauss

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]

/-- Primitive local Gauss sum orthogonality on a finite commutative ring $R$:
if $\chi : R^\times \to^* \mathbb{T}$ fixes every non-unit by a nontrivial unit and
$\psi : (R, +) \to \mathbb{T}$ is nondegenerate, then
$\left|\sum_{u \in R^\times} \chi(u) \psi(u)\right|^2 = |R|$. -/
theorem norm_sq_localGaussSum {R : Type*} [CommRing R] [Finite R] [Fintype Rˣ]
    (χ : Rˣ →* Circle)
    (hχ_prim : ∀ a : R, ¬ IsUnit a → ∃ w : Rˣ, a * (w : R) = a ∧ χ w ≠ 1)
    (ψ : AddChar R ℂ) (hψ_norm : ∀ x : R, ‖ψ x‖ = 1)
    (hψ_prim : ∀ a : R, a ≠ 0 → ∃ y : R, ψ (a * y) ≠ 1) :
    ‖∑ u : Rˣ, (χ u : ℂ) * ψ (u : R)‖ ^ 2 = (Nat.card R : ℝ) := by
  classical
  let _ : Fintype R := Fintype.ofFinite R
  have hψ_neg (x : R) : starRingEnd ℂ (ψ x) = ψ (-x) := by
    have hmul : ψ x * ψ (-x) = 1 := by
      rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
    have hconj : ψ x * starRingEnd ℂ (ψ x) = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hψ_norm x]; norm_num
    exact mul_left_cancel₀ (fun h0 ↦ by rw [h0, zero_mul] at hmul; exact zero_ne_one hmul)
      (hconj.trans hmul.symm)
  have hψ_sum (a : R) : ∑ y : R, ψ (a * y) = if a = 0 then (Fintype.card R : ℂ) else 0 := by
    split_ifs with ha
    · subst ha; simp
    · obtain ⟨y₀, hy₀⟩ := hψ_prim a ha
      have hshift : ψ (a * y₀) * ∑ y : R, ψ (a * y) = ∑ y : R, ψ (a * y) := by
        rw [Finset.mul_sum]
        refine Fintype.sum_equiv (Equiv.addLeft y₀) _ _ fun y ↦ ?_
        change ψ (a * y₀) * ψ (a * y) = ψ (a * (y₀ + y))
        rw [mul_add, AddChar.map_add_eq_mul]
      have hzero : (ψ (a * y₀) - 1) * ∑ y : R, ψ (a * y) = 0 := by
        rw [sub_mul, one_mul, hshift, sub_self]
      exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hy₀)
  have hvanish_nonunit (a : R) (ha : ¬ IsUnit a) :
      ∑ v : Rˣ, (χ v : ℂ) * ψ (a * (v : R)) = 0 := by
    obtain ⟨w, haw, hχw⟩ := hχ_prim a ha
    have hshift : (χ w : ℂ) * ∑ v : Rˣ, (χ v : ℂ) * ψ (a * (v : R)) =
        ∑ v : Rˣ, (χ v : ℂ) * ψ (a * (v : R)) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.mulLeft w) _ _ fun v ↦ ?_
      change (χ w : ℂ) * ((χ v : ℂ) * ψ (a * (v : R))) =
        (χ (w * v) : ℂ) * ψ (a * ((w * v : Rˣ) : R))
      rw [map_mul χ, Circle.coe_mul, Units.val_mul, ← mul_assoc, ← mul_assoc a, haw]
    have hzero : ((χ w : ℂ) - 1) * ∑ v : Rˣ, (χ v : ℂ) * ψ (a * (v : R)) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr (fun h ↦ hχw (Subtype.ext h)))
  set G : ℂ := ∑ u : Rˣ, (χ u : ℂ) * ψ (u : R)
  have hG_unit (a : Rˣ) :
      ∑ v : Rˣ, (χ v : ℂ) * ψ ((a : R) * (v : R)) = (χ a⁻¹ : ℂ) * G := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun v ↦ ?_
    change (χ v : ℂ) * ψ ((a : R) * (v : R)) =
      (χ a⁻¹ : ℂ) * ((χ (a * v) : ℂ) * ψ ((a * v : Rˣ) : R))
    rw [Units.val_mul, ← mul_assoc]; congr 1
    rw [← Circle.coe_mul, ← map_mul, ← mul_assoc, inv_mul_cancel, one_mul]
  have hL : ∑ a : R, (∑ v : Rˣ, (χ v : ℂ) * ψ (a * (v : R))) *
        starRingEnd ℂ (∑ v : Rˣ, (χ v : ℂ) * ψ (a * (v : R))) =
      (Fintype.card Rˣ : ℂ) * (G * starRingEnd ℂ G) := by
    have hfilt (a : R) : (∑ v : Rˣ, (χ v : ℂ) * ψ (a * (v : R))) *
          starRingEnd ℂ (∑ v : Rˣ, (χ v : ℂ) * ψ (a * (v : R))) =
        if IsUnit a then G * starRingEnd ℂ G else 0 := by
      split_ifs with ha
      · obtain ⟨u, rfl⟩ := ha
        rw [hG_unit u, map_mul]
        have h1 : (χ u⁻¹ : ℂ) * starRingEnd ℂ (χ u⁻¹ : ℂ) = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
        calc (χ u⁻¹ : ℂ) * G * (starRingEnd ℂ (χ u⁻¹ : ℂ) * starRingEnd ℂ G)
            = ((χ u⁻¹ : ℂ) * starRingEnd ℂ (χ u⁻¹ : ℂ)) * (G * starRingEnd ℂ G) := by ring
          _ = G * starRingEnd ℂ G := by rw [h1, one_mul]
      · rw [hvanish_nonunit a ha, zero_mul]
    simp_rw [hfilt, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    congr 1; norm_cast
    let eU : Rˣ ≃ {a : R // a ∈ Finset.univ.filter IsUnit} :=
      Equiv.ofBijective (fun u ↦ ⟨(u : R), Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.isUnit⟩⟩)
        ⟨fun _ _ h ↦ Units.ext (congrArg Subtype.val h),
         fun ⟨_, ha⟩ ↦ let ⟨u, hu⟩ := (Finset.mem_filter.mp ha).2; ⟨u, Subtype.ext hu⟩⟩
    exact (Fintype.card_coe _).symm.trans (Fintype.card_congr eU).symm
  have hR : ∑ a : R, (∑ v : Rˣ, (χ v : ℂ) * ψ (a * (v : R))) *
        starRingEnd ℂ (∑ v : Rˣ, (χ v : ℂ) * ψ (a * (v : R))) =
      (Fintype.card Rˣ : ℂ) * (Fintype.card R : ℂ) := by
    have hexpand (a : R) : (∑ v : Rˣ, (χ v : ℂ) * ψ (a * (v : R))) *
          starRingEnd ℂ (∑ v : Rˣ, (χ v : ℂ) * ψ (a * (v : R))) =
        ∑ v : Rˣ, ∑ w : Rˣ, ((χ v : ℂ) * starRingEnd ℂ (χ w : ℂ)) *
          ψ (((v : R) - (w : R)) * a) := by
      rw [map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [map_mul (starRingEnd ℂ), hψ_neg,
        show ((v : R) - (w : R)) * a = a * (v : R) + -(a * (w : R)) by ring,
        AddChar.map_add_eq_mul]
      ring
    simp_rw [hexpand]
    rw [Finset.sum_comm]
    calc ∑ v : Rˣ, ∑ a : R, ∑ w : Rˣ,
          ((χ v : ℂ) * starRingEnd ℂ (χ w : ℂ)) * ψ (((v : R) - (w : R)) * a)
        = ∑ v : Rˣ, ∑ w : Rˣ,
            ((χ v : ℂ) * starRingEnd ℂ (χ w : ℂ)) * ∑ a : R, ψ (((v : R) - (w : R)) * a) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun w _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ v : Rˣ, (Fintype.card R : ℂ) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          simp_rw [hψ_sum, sub_eq_zero]
          rw [Finset.sum_eq_single v
            (fun w _ hne ↦ by rw [ite_eq_right (fun h ↦ hne (Units.ext h.symm)), mul_zero])
            (fun hv ↦ absurd (Finset.mem_univ v) hv), ite_eq_left rfl]
          have h1 : (χ v : ℂ) * starRingEnd ℂ (χ v : ℂ) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
          rw [h1, one_mul]
      _ = (Fintype.card Rˣ : ℂ) * (Fintype.card R : ℂ) := by simp [nsmul_eq_mul]
  have hux_ne : (Fintype.card Rˣ : ℂ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := Rˣ)).ne'
  have hre := congrArg Complex.re (mul_left_cancel₀ hux_ne (hL.symm.trans hR))
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hre
  simp only [Complex.ofReal_re, Complex.natCast_re, ← Nat.card_eq_fintype_card] at hre
  exact hre

/-- Every non-norm-twist character has nontrivial restriction to degree-$0$ ideles. -/
lemma exists_ne_one_of_not_isNormTwist (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hnot : ¬ IsNormTwist Fq K ξ) :
    ∃ x : FunctionFieldIdeleGroup Fq K, ideleDegree x = 0 ∧ ξ x ≠ 1 := by
  by_contra h; push Not at h
  exact hnot ((isNormTwist_iff_forall_ideleDegree_eq_zero Fq K hK ξ).mpr h)

/-- An unramified idelic Hecke character factors through $\mathrm{Cl}(K)$. -/
private lemma exists_classGroupChar_of_unramified (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ)
    (hunram : ∀ P : Place Fq K, localConductorExp hK ξ P = 0) :
    ∃ ψ : Multiplicative (Place.orderSystem hK).ClassGroup →* Circle,
      (∀ D : Divisor Fq K, 0 ≤ D →
        heckeDivisorValue hK ξ D =
          ((ψ (Multiplicative.ofAdd ((Place.orderSystem hK).divisorClass D)) : Circle) : ℂ)) ∧
      (∀ z : FunctionFieldIdeleGroup Fq K,
        ∃ D : Divisor Fq K, Divisor.degree D = ideleDegree z ∧
          ξ z = ψ (Multiplicative.ofAdd ((Place.orderSystem hK).divisorClass D))) := by
  classical
  let raw : Place Fq K → Circle := fun P ↦
    let _ := isNonarchimedeanLocalField_completion hK P
    localComponent ξ P (exists_isUniformizer P.Completion).choose
  let φ : Multiplicative (Divisor Fq K) →* Circle :=
    { toFun := fun D ↦ ∏ P ∈ (Multiplicative.toAdd D).support,
        raw P ^ (Multiplicative.toAdd D).coeff P
      map_one' := by simp
      map_mul' := fun A B ↦ by
        have hsub : ∀ (X : Divisor Fq K) (T : Finset (Place Fq K)), X.support ⊆ T →
            ∏ P ∈ X.support, raw P ^ X.coeff P = ∏ P ∈ T, raw P ^ X.coeff P := fun X T hT ↦
          Finset.prod_subset hT fun P _ hPn ↦ by
            rw [show X.coeff P = 0 from Finsupp.notMem_support_iff.mp hPn, zpow_zero]
        let A' := Multiplicative.toAdd A; let B' := Multiplicative.toAdd B
        rw [show Multiplicative.toAdd (A * B) = A' + B' from rfl,
          hsub (A' + B') (A'.support ∪ B'.support) Finsupp.support_add,
          hsub A' (A'.support ∪ B'.support) Finset.subset_union_left,
          hsub B' (A'.support ∪ B'.support) Finset.subset_union_right, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun P _ ↦ by rw [WeilDivisor.coeff_add, zpow_add] }
  have hidele (z : FunctionFieldIdeleGroup Fq K) :
      ∃ D : Divisor Fq K, (∀ P, D.coeff P = P.completionPlace.ord (z.val P)) ∧
        Divisor.degree D = ideleDegree z ∧ ξ z = φ (Multiplicative.ofAdd D) := by
    obtain ⟨S, hSout, hprod⟩ := idelic_eq_prod_localComponent hK hξ.continuous z
    let D : Divisor Fq K := Finsupp.ofSupportFinite
      (fun P : Place Fq K ↦ P.completionPlace.ord (z.val P))
      (S.finite_toSet.subset fun P hP ↦ by_contra fun hnot ↦
        hP (ord_eq_zero_of_idele_mem_integers (hSout P hnot).2.1 (hSout P hnot).2.2))
    have hDsupp : D.support ⊆ S := fun P hP ↦ by_contra fun hnot ↦
      (Finsupp.mem_support_iff.mp hP)
        (ord_eq_zero_of_idele_mem_integers (hSout P hnot).2.1 (hSout P hnot).2.2)
    have hDdeg : Divisor.degree D = ideleDegree z := by
      rw [Divisor.degree_eq_sum_support, ideleDegree_def,
        finsum_eq_sum _ (hasFiniteSupport_completionOrd_mul_degree z)]
      refine (Finset.sum_subset (fun P hP ↦ (Set.Finite.mem_toFinset _).mpr fun h0 ↦ ?_)
        (fun P _ hPn ↦ by rw [Finsupp.notMem_support_iff.mp hPn, zero_mul])).trans
        (Finset.sum_congr rfl fun P _ ↦ mul_comm _ _)
      have hpos : (P.degree : ℤ) ≠ 0 := by
        have := P.one_le_degree_of_isFunctionField hK; omega
      exact (Finsupp.mem_support_iff.mp hP) ((mul_eq_zero.mp h0).resolve_left hpos)
    refine ⟨D, fun _ ↦ rfl, hDdeg, ?_⟩
    rw [hprod]
    change ∏ P ∈ S, localComponent ξ P (ideleCoordUnit P z) = ∏ P ∈ D.support, raw P ^ D.coeff P
    have hloc (P : Place Fq K) : localComponent ξ P (ideleCoordUnit P z) = raw P ^ D.coeff P := by
      let _ := isNonarchimedeanLocalField_completion hK P
      have hϖ : P.completionPlace.ord ((exists_isUniformizer P.Completion).choose : P.Completion) =
          1 := by
        have hu := (isUniformizer_def _).mp (exists_isUniformizer P.Completion).choose_spec
        rw [← toAdd_normalizedValuation_completion, hu, toAdd_ofAdd]
      rw [localComponent_eq_uniformizer_zpow_of_unramified hK hξ.continuous (hunram P) hϖ,
        coe_ideleCoordUnit]; rfl
    simp_rw [hloc]
    exact (Finset.prod_subset hDsupp fun P _ hPn ↦ by
      rw [show D.coeff P = 0 from Finsupp.notMem_support_iff.mp hPn, zpow_zero]).symm
  have hprinc (α : Kˣ) : φ (Multiplicative.ofAdd (Divisor.principal hK α)) = 1 := by
    obtain ⟨D, hDcoeff, _, hξα⟩ := hidele (functionFieldPrincipalIdeleHom hK α)
    have hDeq : D = Divisor.principal hK α := WeilDivisor.ext fun P ↦ by
      rw [hDcoeff, Divisor.coeff_principal]; exact P.ord_completionEmbedding (α : K)
    rw [← hDeq, ← hξα, hξ.map_principal]
  have hrel : ∀ A B : Divisor Fq K,
      (QuotientAddGroup.leftRel (Place.orderSystem hK).principalSubgroup) A B →
        φ (Multiplicative.ofAdd A) = φ (Multiplicative.ofAdd B) := fun A B hAB ↦ by
    have hlin : (Place.orderSystem hK).LinearlyEquivalent A B :=
      (Place.orderSystem hK).divisorClass_eq_iff.mp <| by
        rw [(Place.orderSystem hK).divisorClass_eq_mk', (Place.orderSystem hK).divisorClass_eq_mk']
        exact Quotient.sound' hAB
    have hsub0 : (Place.orderSystem hK).divisorClass (A - B) = 0 := by
      rw [map_sub, sub_eq_zero]; exact (Place.orderSystem hK).divisorClass_eq_iff.mpr hlin
    obtain ⟨α, hα⟩ := (Divisor.divisorClass_eq_zero_iff hK (D := A - B)).mp hsub0
    rw [show A = B + Divisor.principal hK α by rw [hα]; abel, ofAdd_add, map_mul, hprinc, mul_one]
  let ψ : Multiplicative (Place.orderSystem hK).ClassGroup →* Circle :=
    { toFun := fun c ↦ Quotient.liftOn' (Multiplicative.toAdd c)
        (fun D ↦ φ (Multiplicative.ofAdd D)) hrel
      map_one' := by change φ (Multiplicative.ofAdd 0) = 1; exact map_one φ
      map_mul' := fun c₁ c₂ ↦ by
        obtain ⟨D₁, hD₁⟩ := (Place.orderSystem hK).divisorClass_surjective (Multiplicative.toAdd c₁)
        obtain ⟨D₂, hD₂⟩ := (Place.orderSystem hK).divisorClass_surjective (Multiplicative.toAdd c₂)
        have hψ_mk (D : Divisor Fq K) :
            Quotient.liftOn' ((Place.orderSystem hK).divisorClass D)
              (fun X ↦ φ (Multiplicative.ofAdd X)) hrel = φ (Multiplicative.ofAdd D) := by
          rw [(Place.orderSystem hK).divisorClass_eq_mk']; rfl
        have hc₁ : c₁ = Multiplicative.ofAdd ((Place.orderSystem hK).divisorClass D₁) := by
          rw [hD₁]; rfl
        have hc₂ : c₂ = Multiplicative.ofAdd ((Place.orderSystem hK).divisorClass D₂) := by
          rw [hD₂]; rfl
        rw [hc₁, hc₂, ← ofAdd_add, ← map_add]
        change Quotient.liftOn' ((Place.orderSystem hK).divisorClass (D₁ + D₂)) _ hrel =
          Quotient.liftOn' ((Place.orderSystem hK).divisorClass D₁) _ hrel *
          Quotient.liftOn' ((Place.orderSystem hK).divisorClass D₂) _ hrel
        rw [hψ_mk, hψ_mk, hψ_mk, ofAdd_add, map_mul] }
  have hψ_eval (D : Divisor Fq K) :
      ψ (Multiplicative.ofAdd ((Place.orderSystem hK).divisorClass D)) =
        φ (Multiplicative.ofAdd D) := by
    change Quotient.liftOn' ((Place.orderSystem hK).divisorClass D) _ hrel = _
    rw [(Place.orderSystem hK).divisorClass_eq_mk']; rfl
  refine ⟨ψ, fun D hD ↦ ?_, fun z ↦ ?_⟩
  · rw [hψ_eval, heckeDivisorValue_def]
    change ∏ P ∈ D.support, heckePlaceValue hK ξ P ^ (D.coeff P).toNat =
      ((∏ P ∈ D.support, raw P ^ D.coeff P : Circle) : ℂ)
    rw [show ((∏ P ∈ D.support, raw P ^ D.coeff P : Circle) : ℂ) =
      ∏ P ∈ D.support, ((raw P ^ D.coeff P : Circle) : ℂ) from map_prod (Submonoid.subtype _) _ _]
    refine Finset.prod_congr rfl fun P _ ↦ ?_
    rw [heckePlaceValue_def, ite_eq_left (hunram P),
      show D.coeff P = ((D.coeff P).toNat : ℤ) from
        (Int.toNat_of_nonneg (WeilDivisor.coeff_nonneg hD P)).symm, zpow_natCast, Circle.coe_pow]
    rfl
  · obtain ⟨D, _, hDdeg, hξz⟩ := hidele z
    exact ⟨D, hDdeg, by rw [hψ_eval]; exact hξz⟩

omit [Finite Fq] in
/-- If `Divisor.degree D = 0` and `Divisor.dim D ≥ 1`, then `divisorClass D = 0`. -/
lemma divisorClass_eq_zero_of_deg_zero_dim_pos (hK : IsFunctionField Fq K)
    {D : Divisor Fq K} (hdeg : Divisor.degree D = 0) (hdim : 1 ≤ Divisor.dim D) :
    (Place.orderSystem hK).divisorClass D = 0 := by
  obtain ⟨f, hfmem, hf0⟩ := (Submodule.ne_bot_iff _).mp
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hK D).mp hdim)
  have heff : 0 ≤ D + Divisor.principal hK (Units.mk0 f hf0) := fun P ↦ by
    change 0 ≤ (D + Divisor.principal hK (Units.mk0 f hf0)).coeff P
    rw [WeilDivisor.coeff_add, Divisor.coeff_principal, Units.val_mk0]
    have hord := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfmem P; omega
  have hdeg0 : Divisor.degree (D + Divisor.principal hK (Units.mk0 f hf0)) = 0 := by
    rw [map_add, Divisor.degree_principal, hdeg, add_zero]
  have hzero : D + Divisor.principal hK (Units.mk0 f hf0) = 0 := by
    have hmem : D + Divisor.principal hK (Units.mk0 f hf0) ∈ ({0} : Set (Divisor Fq K)) := by
      rw [← Divisor.effectiveDivisorsOfDegree_zero hK]; exact ⟨heff, hdeg0⟩
    exact Set.mem_singleton_iff.mp hmem
  exact (Divisor.divisorClass_eq_zero_iff hK).mpr ⟨(Units.mk0 f hf0)⁻¹, by
    rw [Divisor.principal_inv]; exact (eq_neg_of_add_eq_zero_left hzero).symm⟩

/-- Unramified polynomiality and top-degree leading coefficient norm: for any unramified
non-norm-twist idelic Hecke character $\xi$ on $K/\mathbb{F}_q$, $g \ge 1$, $a_n(\xi) = 0$ for
$n > 2g - 2$, and $\|a_{2g-2}(\xi)\| = q^{g-1}$. -/
theorem heckeLSeriesCoeff_unramified (hK : IsFunctionField Fq K)
    (hex : IsIntegrallyClosedIn Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (hnot : ¬ IsNormTwist Fq K ξ)
    (hunram : ∀ P : Place Fq K, localConductorExp hK ξ P = 0) :
    1 ≤ genus Fq K ∧
    (∀ n : ℕ, 2 * genus Fq K - 2 < n → heckeLSeriesCoeff hK ξ n = 0) ∧
    ‖heckeLSeriesCoeff hK ξ (2 * genus Fq K - 2)‖ = (Nat.card Fq : ℝ) ^ (genus Fq K - 1) := by
  classical
  obtain ⟨ψ, hψ_div, hψ_idele⟩ := exists_classGroupChar_of_unramified hK hξ hunram
  have hψ_ker_ne : ∃ c : (Divisor.degreeClass hK).ker, ψ (Multiplicative.ofAdd c.val) ≠ 1 := by
    obtain ⟨z, hz0, hξz⟩ := exists_ne_one_of_not_isNormTwist hK hnot
    obtain ⟨D, hDdeg, hDz⟩ := hψ_idele z
    exact ⟨⟨(Place.orderSystem hK).divisorClass D, by
      rw [AddMonoidHom.mem_ker, Divisor.degreeClass_divisorClass, hDdeg, hz0]⟩, by rwa [← hDz]⟩
  have hD₁ := exists_divisor_degree_one hK hex
  have hg1 : 1 ≤ genus Fq K := by
    by_contra h0; have hg0 : genus Fq K = 0 := by omega
    obtain ⟨⟨c, hc0⟩, hcne⟩ := hψ_ker_ne
    obtain ⟨D, hD⟩ := (Place.orderSystem hK).divisorClass_surjective c
    have hdegD : Divisor.degree D = 0 := by
      rw [← Divisor.degreeClass_divisorClass hK D, hD, AddMonoidHom.mem_ker.mp hc0]
    have hdim := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hex
      (by rw [hdegD, hg0]; omega)
    have hc_eq : c = 0 := hD.symm.trans
      (divisorClass_eq_zero_of_deg_zero_dim_pos hK hdegD (by rw [hdegD, hg0] at hdim; omega))
    exact hcne (by change ψ (Multiplicative.ofAdd c) = 1; rw [hc_eq]; exact map_one ψ)
  have _ : Finite (Divisor.degreeClass hK).ker := Divisor.finite_ker_degreeClass hK
  let _ : Fintype (Divisor.degreeClass hK).ker := Fintype.ofFinite _
  have hsum_ker_zero :
      ∑ x : (Divisor.degreeClass hK).ker, ((ψ (Multiplicative.ofAdd x.val) : Circle) : ℂ) = 0 := by
    obtain ⟨a, ha⟩ := hψ_ker_ne
    have hmul : ((ψ (Multiplicative.ofAdd a.val) : Circle) : ℂ) *
        ∑ x : (Divisor.degreeClass hK).ker, ((ψ (Multiplicative.ofAdd x.val) : Circle) : ℂ) =
        ∑ x : (Divisor.degreeClass hK).ker, ((ψ (Multiplicative.ofAdd x.val) : Circle) : ℂ) := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addLeft a) _ _ fun x ↦ ?_
      change ((ψ (Multiplicative.ofAdd a.val) : Circle) : ℂ) * _ =
        ((ψ (Multiplicative.ofAdd (a.val + x.val)) : Circle) : ℂ)
      rw [ofAdd_add, map_mul, Circle.coe_mul]
    have hz : (((ψ (Multiplicative.ofAdd a.val) : Circle) : ℂ) - 1) *
        ∑ x : (Divisor.degreeClass hK).ker, ((ψ (Multiplicative.ofAdd x.val) : Circle) : ℂ) =
            0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr fun h ↦ ha (Subtype.ext h))
  have hq_sub_one_mul (n : ℕ) :
      have _ := Divisor.finite_degreeClass_eq hK (n : ℤ)
      let _ := Fintype.ofFinite {c : (Place.orderSystem hK).ClassGroup //
        Divisor.degreeClass hK c = (n : ℤ)}
      ((Nat.card Fq : ℂ) - 1) * heckeLSeriesCoeff hK ξ n =
        ∑ c : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)},
          (((Nat.card Fq : ℂ) ^ Divisor.classDim hK c.val - 1) *
            ((ψ (Multiplicative.ofAdd c.val) : Circle) : ℂ)) := by
    have _ := Divisor.finite_degreeClass_eq hK (n : ℤ)
    let _ := Fintype.ofFinite {c : (Place.orderSystem hK).ClassGroup //
      Divisor.degreeClass hK c = (n : ℤ)}
    dsimp only
    have _ : Finite (Divisor.effectiveDivisorsOfDegree Fq K n) :=
      (Divisor.finite_effectiveDivisorsOfDegree hK n).to_subtype
    let _ : Fintype (Divisor.effectiveDivisorsOfDegree Fq K n) := Fintype.ofFinite _
    let fiber (c : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)}) :=
      Divisor.classCompleteLinearSystem hK c.val
    have _ (c : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)}) :
        Finite (fiber c) := (Divisor.finite_classCompleteLinearSystem hK hex c.val).to_subtype
    let _ (c : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)}) :
        Fintype (fiber c) := Fintype.ofFinite _
    let eSig : Divisor.effectiveDivisorsOfDegree Fq K n ≃
        Σ c : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)},
          fiber c :=
      { toFun := fun D ↦ ⟨⟨(Place.orderSystem hK).divisorClass D.val, by
          rw [Divisor.degreeClass_divisorClass, D.property.2]⟩, ⟨D.val, D.property.1, rfl⟩⟩
        invFun := fun p ↦ ⟨p.2.val, p.2.property.1, by
          rw [← Divisor.degreeClass_divisorClass hK p.2.val, p.2.property.2, p.1.property]⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, _⟩, ⟨_, _, hDc⟩⟩ ↦ by cases hDc; rfl }
    rw [heckeLSeriesCoeff_def, Finset.mul_sum]
    trans ∑ p : Σ c : {c : (Place.orderSystem hK).ClassGroup //
          Divisor.degreeClass hK c = (n : ℤ)}, fiber c,
        ((Nat.card Fq : ℂ) - 1) * ((ψ (Multiplicative.ofAdd p.1.val) : Circle) : ℂ)
    · exact Fintype.sum_equiv eSig _ _ fun D ↦ by rw [hψ_div D.val D.property.1]; rfl
    · rw [Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      change ∑ _y : fiber c,
          ((Nat.card Fq : ℂ) - 1) * ((ψ (Multiplicative.ofAdd c.val) : Circle) : ℂ) = _
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_comm (Fintype.card _ : ℂ), ← Nat.card_eq_fintype_card]
      congr 1
      have hcard := congrArg (Int.cast : ℤ → ℂ)
        (Divisor.intCast_card_sub_one_mul_card_classCompleteLinearSystem hK hex c.val)
      push_cast at hcard; exact hcard
  have hsum_deg_zero (n : ℕ) :
      have _ := Divisor.finite_degreeClass_eq hK (n : ℤ)
      let _ := Fintype.ofFinite {c : (Place.orderSystem hK).ClassGroup //
        Divisor.degreeClass hK c = (n : ℤ)}
      ∑ c : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)},
        ((ψ (Multiplicative.ofAdd c.val) : Circle) : ℂ) = 0 := by
    have _ := Divisor.finite_degreeClass_eq hK (n : ℤ)
    let _ := Fintype.ofFinite {c : (Place.orderSystem hK).ClassGroup //
      Divisor.degreeClass hK c = (n : ℤ)}
    dsimp only
    obtain ⟨D₁, hD₁⟩ := hD₁
    let c₀ : (Place.orderSystem hK).ClassGroup := (n : ℤ) • (Place.orderSystem hK).divisorClass D₁
    have hc₀ : Divisor.degreeClass hK c₀ = (n : ℤ) := by
      simp [c₀, Divisor.degreeClass_divisorClass, hD₁]
    let eShift : (Divisor.degreeClass hK).ker ≃
        {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (n : ℤ)} :=
      { toFun := fun x ↦ ⟨c₀ +
          x.val, by rw [map_add, hc₀, AddMonoidHom.mem_ker.mp x.property, add_zero]⟩
        invFun := fun c ↦ ⟨c.val -
            c₀, by rw [AddMonoidHom.mem_ker, map_sub, c.property, hc₀, sub_self]⟩
        left_inv := fun x ↦ Subtype.ext (add_sub_cancel_left c₀ x.val)
        right_inv := fun c ↦ Subtype.ext (add_sub_cancel c₀ c.val) }
    rw [← Fintype.sum_equiv eShift _ _ fun _ ↦ rfl]
    have hfac (x : (Divisor.degreeClass hK).ker) :
        ((ψ (Multiplicative.ofAdd (eShift x).val) : Circle) : ℂ) =
          ((ψ (Multiplicative.ofAdd c₀) : Circle) : ℂ) *
            ((ψ (Multiplicative.ofAdd x.val) : Circle) : ℂ) := by
      simp only [eShift, Equiv.coe_fn_mk, ofAdd_add, map_mul, Circle.coe_mul]
    simp_rw [hfac, ← Finset.mul_sum, hsum_ker_zero, mul_zero]
  have hq1_ne : (Nat.card Fq : ℂ) - 1 ≠ 0 := by
    have hlt : (1 : ℝ) < (Nat.card Fq : ℝ) := by exact_mod_cast Finite.one_lt_card (α := Fq)
    intro h0; have hre := congrArg Complex.re h0; simp at hre; linarith
  refine ⟨hg1, fun n hn ↦ ?_, ?_⟩
  · have hmul := hq_sub_one_mul n; dsimp only at hmul
    have _ := Divisor.finite_degreeClass_eq hK (n : ℤ)
    let _ := Fintype.ofFinite {c : (Place.orderSystem hK).ClassGroup //
      Divisor.degreeClass hK c = (n : ℤ)}
    have hconst (c : {c : (Place.orderSystem hK).ClassGroup //
        Divisor.degreeClass hK c = (n : ℤ)}) :
        Divisor.classDim hK c.val = n + 1 - genus Fq K := by
      obtain ⟨D, hD⟩ := (Place.orderSystem hK).divisorClass_surjective c.val
      have hdegD : Divisor.degree D = (n : ℤ) := by
        rw [← Divisor.degreeClass_divisorClass hK D, hD, c.property]
      have hRR := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree hK hex
        (by rw [hdegD]; omega)
      rw [← hD, Divisor.classDim_divisorClass]; omega
    simp_rw [hconst, ← Finset.mul_sum] at hmul
    rw [hsum_deg_zero n, mul_zero] at hmul
    exact (mul_eq_zero.mp hmul).resolve_left hq1_ne
  · set N := 2 * genus Fq K - 2
    have hmul := hq_sub_one_mul N; dsimp only at hmul
    have _ := Divisor.finite_degreeClass_eq hK (N : ℤ)
    let _ := Fintype.ofFinite {c : (Place.orderSystem hK).ClassGroup //
      Divisor.degreeClass hK c = (N : ℤ)}
    let cW : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (N : ℤ)} :=
      ⟨canonicalClass hK hex, by rw [degreeClass_canonicalClass hK hex]; omega⟩
    have hdim_eq (c : {c : (Place.orderSystem hK).ClassGroup //
        Divisor.degreeClass hK c = (N : ℤ)}) :
        Divisor.classDim hK c.val = if c = cW then genus Fq K else genus Fq K - 1 := by
      obtain ⟨D, hD⟩ := (Place.orderSystem hK).divisorClass_surjective c.val
      have hdegD : Divisor.degree D = 2 * (genus Fq K : ℤ) - 2 := by
        rw [← Divisor.degreeClass_divisorClass hK D, hD, c.property]; omega
      obtain ⟨W, hWclass⟩ := (Place.orderSystem hK).divisorClass_surjective (canonicalClass hK hex)
      have hW := isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hK hex hWclass
      have hRR := Divisor.isRiemannRochDivisor_iff.mp hW D
      rw [← hD, Divisor.classDim_divisorClass]
      split_ifs with heq
      · exact (isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hK hex
          (hD.trans (congrArg Subtype.val heq))).dim_eq hK hex
      · have hdim_WD : Divisor.dim (W - D) = 0 := by
          by_contra hne
          have hcl := divisorClass_eq_zero_of_deg_zero_dim_pos hK (D := W - D)
            (by rw [map_sub, hW.degree_eq hK hex, hdegD]; omega) (by omega)
          rw [map_sub, sub_eq_zero, hWclass, hD] at hcl
          exact heq (Subtype.ext hcl.symm)
        rw [hdim_WD, hdegD] at hRR; omega
    have hsum_eval :
        ∑ c : {c : (Place.orderSystem hK).ClassGroup // Divisor.degreeClass hK c = (N : ℤ)},
          (((Nat.card Fq : ℂ) ^ Divisor.classDim hK c.val - 1) *
            ((ψ (Multiplicative.ofAdd c.val) : Circle) : ℂ)) =
        ((Nat.card Fq : ℂ) - 1) * (Nat.card Fq : ℂ) ^ (genus Fq K - 1) *
          ((ψ (Multiplicative.ofAdd cW.val) : Circle) : ℂ) := by
      have hterm (c : {c : (Place.orderSystem hK).ClassGroup //
          Divisor.degreeClass hK c = (N : ℤ)}) :
          ((Nat.card Fq : ℂ) ^ Divisor.classDim hK c.val - 1) *
            ((ψ (Multiplicative.ofAdd c.val) : Circle) : ℂ) =
          ((Nat.card Fq : ℂ) ^ (genus Fq K - 1) - 1) *
            ((ψ (Multiplicative.ofAdd c.val) : Circle) : ℂ) +
          if c = cW then
            ((Nat.card Fq : ℂ) - 1) * (Nat.card Fq : ℂ) ^ (genus Fq K - 1) *
              ((ψ (Multiplicative.ofAdd c.val) : Circle) : ℂ)
          else 0 := by
        rw [hdim_eq c]; split_ifs
        · have hgpow : (Nat.card Fq : ℂ) ^ genus Fq K =
              (Nat.card Fq : ℂ) * (Nat.card Fq : ℂ) ^ (genus Fq K - 1) := by
            rw [← pow_succ', Nat.sub_add_cancel hg1]
          rw [hgpow]; ring
        · ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hsum_deg_zero N, mul_zero, zero_add, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ cW)]
    rw [hsum_eval, mul_assoc] at hmul
    have haN := mul_left_cancel₀ hq1_ne hmul
    rw [haN, norm_mul, norm_pow, Complex.norm_natCast, Circle.norm_coe, mul_one]

end UnramifiedAndGauss

/-! ### 3. Local quotient ring and multiplicative character helpers for ramified conductors -/

section LocalModChar

variable {Fq K : Type*} [Field Fq] [Finite Fq] [Field K] [Algebra Fq K]

omit [Finite Fq] in
/-- Valuation of a nonzero constant in `Fq` is `1`. -/
lemma place_valuation_algebraMap (P : Place Fq K) {c : Fq} (hc : c ≠ 0) :
    P.valuation (algebraMap Fq K c) = 1 :=
  P.valuation_eq_one_of_isAlgebraic (isAlgebraic_algebraMap c)
    (fun h ↦ hc ((algebraMap Fq K).injective (by simpa using h)))

/-- Local quotient ring `O_P / m_P^n` is finite of cardinality `q^{n * deg P}`. -/
lemma card_integers_quot_pow (hK : IsFunctionField Fq K) (P : Place Fq K) (n : ℕ) :
    Finite (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ n)) ∧
    Nat.card (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ n)) =
      Nat.card Fq ^ (n * P.degree) := by
  classical
  have _ : Module.Finite Fq P.ResidueField := P.finiteDimensional_residueField hK
  have _ : FiniteDimensional Fq
      (↥(P.filtration 0) ⧸ (P.filtration n).submoduleOf (P.filtration 0)) :=
    Place.finiteDimensional_quotient_filtration P 0 n
  have _ : Finite (↥(P.filtration 0) ⧸ (P.filtration n).submoduleOf (P.filtration 0)) :=
    Module.finite_of_finite Fq
  let _ : Fintype Fq := Fintype.ofFinite Fq
  let _ : Fintype (↥(P.filtration 0) ⧸ (P.filtration n).submoduleOf (P.filtration 0)) :=
    Fintype.ofFinite _
  let φ : ↥(P.filtration 0) ⧸ (P.filtration n).submoduleOf (P.filtration 0) →
      P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ n) :=
    Quotient.lift (fun x : P.filtration 0 ↦
      Ideal.Quotient.mk _ ⟨x.val, P.mem_filtration_zero_iff.mp x.property⟩) (fun x y hxy ↦ by
      have hmem : (x.val : K) - (y.val : K) ∈ P.filtration n := by
        have h := (Submodule.quotientRel_def _).mp hxy
        simpa [Submodule.submoduleOf] using h
      exact Ideal.Quotient.eq.mpr ((P.mem_maximalIdeal_pow_iff_coe_mem_filtration n _).mpr hmem))
  have hφ_bij : Function.Bijective φ :=
    ⟨fun a b hab ↦ by
        induction a using Submodule.Quotient.induction_on with | _ x =>
        induction b using Submodule.Quotient.induction_on with | _ y =>
        rw [Submodule.Quotient.eq]
        change Ideal.Quotient.mk _ _ = Ideal.Quotient.mk _ _ at hab
        exact (P.mem_maximalIdeal_pow_iff_coe_mem_filtration n _).mp (Ideal.Quotient.eq.mp hab),
      fun y ↦ by
        obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective y
        exact ⟨Submodule.Quotient.mk ⟨z.val, P.mem_filtration_zero_iff.mpr z.property⟩, rfl⟩⟩
  let e := Equiv.ofBijective φ hφ_bij
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := Fq),
    ← Nat.card_eq_fintype_card]
  have hfr := Place.finrank_quotient_filtration_add P 0 n
  rw [zero_add] at hfr; rw [hfr]

omit [Finite Fq] in
lemma isUnit_mk_integers_quot_iff (P : Place Fq K) {m : ℕ} (hm : 1 ≤ m) (x : P.integers) :
    IsUnit (Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.integers ^ m) x) ↔
      P.valuation (x : K) = 1 := by
  constructor
  · rintro ⟨v, hv⟩
    obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective (v⁻¹ : _ˣ).val
    have hxy : x * y - 1 ∈ IsLocalRing.maximalIdeal P.integers ^ m := by
      rw [← Ideal.Quotient.eq, map_mul, map_one, ← hv, hy]; exact v.mul_inv
    rw [P.mem_maximalIdeal_pow_iff_coe_mem_filtration] at hxy
    have hvlt : P.valuation ((x : K) * (y : K) - 1) < 1 :=
      P.mem_filtration_one_iff.mp (P.filtration_antitone (by exact_mod_cast hm) hxy)
    have hv1 : P.valuation ((x : K) * (y : K)) = 1 := by
      rw [show (x : K) * (y : K) = 1 + ((x : K) * (y : K) - 1) by ring,
        P.valuation.map_one_add_of_lt hvlt]
    rw [map_mul] at hv1
    by_contra hne
    have hlt : P.valuation (x : K) < 1 := lt_of_le_of_ne (P.mem_integers_iff.mp x.property) hne
    exact (lt_of_le_of_lt (mul_le_mul_right (P.mem_integers_iff.mp y.property) _)
      (by simpa using hlt)).ne hv1
  · intro hv1
    have hx0 : (x : K) ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hv1; exact zero_ne_one hv1
    have hinv : (x : K)⁻¹ ∈ P.integers := by rw [P.mem_integers_iff, map_inv₀, hv1, inv_one]
    exact (isUnit_iff_exists_inv.mpr ⟨⟨(x : K)⁻¹, hinv⟩,
      Subtype.ext (mul_inv_cancel₀ hx0)⟩).map (Ideal.Quotient.mk _)

lemma localComponent_eq_of_mk_quot_eq (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ) (P : Place Fq K)
    (hm : 1 ≤ localConductorExp hK ξ P) (x y : P.integers) (hx : P.valuation (x : K) = 1)
    (hy : P.valuation (y : K) = 1)
    (hxy : Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.integers ^ localConductorExp hK ξ P) x =
      Ideal.Quotient.mk _ y) :
    localComponent ξ P (Units.map P.completionEmbedding.toMonoidHom
      (Units.mk0 (x : K) (fun h0 ↦ by rw [h0, map_zero] at hx; exact zero_ne_one hx))) =
    localComponent ξ P (Units.map P.completionEmbedding.toMonoidHom
      (Units.mk0 (y : K) (fun h0 ↦ by rw [h0, map_zero] at hy; exact zero_ne_one hy))) := by
  let m := localConductorExp hK ξ P
  let _ := isNonarchimedeanLocalField_completion hK P
  have hx0 : (x : K) ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hx; exact zero_ne_one hx
  have hy0 : (y : K) ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hy; exact zero_ne_one hy
  let ux := Units.map P.completionEmbedding.toMonoidHom (Units.mk0 (x : K) hx0)
  let uy := Units.map P.completionEmbedding.toMonoidHom (Units.mk0 (y : K) hy0)
  have hdiff : (x : K) - (y : K) ∈ P.filtration m :=
    (P.mem_maximalIdeal_pow_iff_coe_mem_filtration _ _).mp (Ideal.Quotient.eq.mp hxy)
  have hyinv : (y : K)⁻¹ ∈ P.filtration 0 := by
    rw [P.mem_filtration_zero_iff, P.mem_integers_iff, map_inv₀, hy, inv_one]
  have hquot : (x : K) * (y : K)⁻¹ - 1 ∈ P.filtration m := by
    rw [show (x : K) * (y : K)⁻¹ - 1 = ((x : K) - (y : K)) * (y : K)⁻¹ by field_simp [hy0]]
    simpa only [add_zero] using P.mul_mem_filtration hdiff hyinv
  have hmemU : ux * uy⁻¹ ∈ unitFiltration P.Completion m := by
    rw [mem_unitFiltration_completion_iff_sub_one_mem_filtration_of_ne_zero P (by omega)]
    have hv : ((ux * uy⁻¹ : P.Completionˣ) : P.Completion) - 1 =
        P.completionEmbedding ((x : K) * (y : K)⁻¹ - 1) := by
      simp [ux, uy, map_sub, map_mul, map_inv₀, map_one]
    rw [hv, P.completionEmbedding_mem_filtration_iff]; exact hquot
  have hker := unitFiltration_localConductorExp_le_ker hK hξ.continuous P hmemU
  rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hker; exact hker

/-- Induced primitive multiplicative character on $(\mathcal{O}_P / \mathfrak{m}_P^{c_P})^\times$
sending $x \bmod \mathfrak{m}_P^{c_P} \mapsto \xi_P(x)^{-1}$. -/
noncomputable def localModChar (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ) (P : Place Fq K)
    (hm : 1 ≤ localConductorExp hK ξ P) :
    (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ localConductorExp hK ξ P))ˣ →* Circle where
  toFun u :=
    let x := (Ideal.Quotient.mk_surjective u.val).choose
    have hx : P.valuation (x : K) = 1 := (isUnit_mk_integers_quot_iff P hm x).mp <| by
      rw [(Ideal.Quotient.mk_surjective u.val).choose_spec]; exact u.isUnit
    (localComponent ξ P (Units.map P.completionEmbedding.toMonoidHom
      (Units.mk0 (x : K) (fun h0 ↦ by rw [h0, map_zero] at hx; exact zero_ne_one hx))))⁻¹
  map_one' := by
    dsimp only
    have hx1 : P.valuation ((1 : P.integers) : K) = 1 := by simp
    have hx0 : P.valuation ((Ideal.Quotient.mk_surjective (1 : P.integers ⧸ _)).choose : K) = 1 :=
      (isUnit_mk_integers_quot_iff P hm _).mp <| by
        rw [(Ideal.Quotient.mk_surjective (1 : P.integers ⧸ _)).choose_spec]; exact isUnit_one
    rw [localComponent_eq_of_mk_quot_eq hK hξ P hm _ 1 hx0 hx1
        (by rw [(Ideal.Quotient.mk_surjective _).choose_spec]; rfl),
      show Units.map P.completionEmbedding.toMonoidHom
        (Units.mk0 ((1 : P.integers) : K) _) = 1 from Units.ext (by simp),
      map_one, inv_one]
  map_mul' u v := by
    dsimp only
    set xu := (Ideal.Quotient.mk_surjective u.val).choose
    set xv := (Ideal.Quotient.mk_surjective v.val).choose
    set xuv := (Ideal.Quotient.mk_surjective (u * v).val).choose
    have hxu : P.valuation (xu : K) = 1 := (isUnit_mk_integers_quot_iff P hm xu).mp <| by
      rw [(Ideal.Quotient.mk_surjective u.val).choose_spec]; exact u.isUnit
    have hxv : P.valuation (xv : K) = 1 := (isUnit_mk_integers_quot_iff P hm xv).mp <| by
      rw [(Ideal.Quotient.mk_surjective v.val).choose_spec]; exact v.isUnit
    have hxuv : P.valuation (xuv : K) = 1 := (isUnit_mk_integers_quot_iff P hm xuv).mp <| by
      rw [(Ideal.Quotient.mk_surjective (u * v).val).choose_spec]; exact (u * v).isUnit
    have hmul_val : P.valuation ((xu * xv : P.integers) : K) = 1 := by
      change P.valuation ((xu : K) * (xv : K)) = 1; rw [map_mul, hxu, hxv, mul_one]
    have hmk : Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.integers ^ localConductorExp hK ξ P)
        xuv = Ideal.Quotient.mk _ (xu * xv) := by
      rw [map_mul, (Ideal.Quotient.mk_surjective (u * v).val).choose_spec,
        (Ideal.Quotient.mk_surjective u.val).choose_spec,
        (Ideal.Quotient.mk_surjective v.val).choose_spec, Units.val_mul]
    rw [localComponent_eq_of_mk_quot_eq hK hξ P hm xuv (xu * xv) hxuv hmul_val hmk,
      show Units.map P.completionEmbedding.toMonoidHom (Units.mk0 ((xu * xv : P.integers) : K) _) =
        Units.map P.completionEmbedding.toMonoidHom (Units.mk0 (xu : K) _) *
        Units.map P.completionEmbedding.toMonoidHom (Units.mk0 (xv : K) _) from
          Units.ext (by
            change P.completionEmbedding ((xu : K) * (xv : K)) =
              P.completionEmbedding (xu : K) * P.completionEmbedding (xv : K)
            exact map_mul P.completionEmbedding (xu : K) (xv : K)),
      map_mul, mul_inv]

lemma localModChar_eval (hK : IsFunctionField Fq K) {ξ : FunctionFieldIdeleGroup Fq K →* Circle}
    (hξ : IsIdelicHeckeChar hK ξ) (P : Place Fq K) (hm : 1 ≤ localConductorExp hK ξ P)
    (x : P.integers) (hx : P.valuation (x : K) = 1)
    (u : (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ localConductorExp hK ξ P))ˣ)
    (hu : (u : P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ localConductorExp hK ξ P)) =
      Ideal.Quotient.mk _ x) :
    localModChar hK hξ P hm u =
      (localComponent ξ P (Units.map P.completionEmbedding.toMonoidHom
        (Units.mk0 (x : K) (fun h0 ↦ by rw [h0, map_zero] at hx; exact zero_ne_one hx))))⁻¹ := by
  set y := (Ideal.Quotient.mk_surjective u.val).choose
  have hy_spec : Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.integers ^ localConductorExp hK ξ P)
      y = u.val := (Ideal.Quotient.mk_surjective u.val).choose_spec
  have hy : P.valuation (y : K) = 1 :=
    (isUnit_mk_integers_quot_iff P hm y).mp (by rw [hy_spec]; exact u.isUnit)
  change (localComponent ξ P (Units.map P.completionEmbedding.toMonoidHom
    (Units.mk0 (y : K) _)))⁻¹ = _
  rw [localComponent_eq_of_mk_quot_eq hK hξ P hm y x hy hx (hy_spec.trans hu)]

lemma localModChar_primitive (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ) (P : Place Fq K)
    (hm : 1 ≤ localConductorExp hK ξ P)
    (a : P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ localConductorExp hK ξ P))
    (ha : ¬ IsUnit a) :
    ∃ w : (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ localConductorExp hK ξ P))ˣ,
      a * (w : P.integers ⧸ _) = a ∧ localModChar hK hξ P hm w ≠ 1 := by
  let m := localConductorExp hK ξ P
  have hnot_le : ¬ (let _ := isNonarchimedeanLocalField_completion hK P
      unitFiltration P.Completion (m - 1) ≤ (localComponent ξ P).ker) := fun hle ↦ by
    have hle' : m ≤ m - 1 := (localConductorExp_le_iff hK hξ.continuous P (m - 1)).mpr hle
    omega
  let _ := isNonarchimedeanLocalField_completion hK P
  rw [le_iff_mem_imp_mem] at hnot_le; push Not at hnot_le
  obtain ⟨u_c, hu_mem, hu_ne⟩ := hnot_le
  obtain ⟨z, hz⟩ := P.exists_sub_completionEmbedding_mem_filtration (u_c : P.Completion) m
  have huc_val : P.completionPlace.valuation (u_c : P.Completion) = 1 := by
    have hu0 := (mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mp
      (unitFiltration_antitone (Nat.zero_le _) hu_mem)
    rw [P.completionPlace.valuation_eq_exp_neg_ord u_c.ne_zero, hu0, neg_zero, WithZero.exp_zero]
  have hdiff_lt :
      P.completionPlace.valuation ((u_c : P.Completion) - P.completionEmbedding z) < 1 :=
    P.completionPlace.mem_filtration_one_iff.mp
      (P.completionPlace.filtration_antitone (by exact_mod_cast hm) hz)
  have hz_val : P.valuation z = 1 := by
    rw [← P.valuation_completionEmbedding, ← P.completionPlace_valuation,
      show P.completionEmbedding z = (u_c : P.Completion) -
        ((u_c : P.Completion) - P.completionEmbedding z) by ring,
      Valuation.map_sub_eq_of_lt_left _ (huc_val.symm ▸ hdiff_lt), huc_val]
  have hz0 : z ≠ 0 := fun h0 ↦ by rw [h0, map_zero] at hz_val; exact zero_ne_one hz_val
  have hz_int : z ∈ P.integers := P.mem_integers_iff.mpr hz_val.le
  let w : (P.integers ⧸ (IsLocalRing.maximalIdeal P.integers ^ m))ˣ :=
    ((isUnit_mk_integers_quot_iff P hm ⟨z, hz_int⟩).mpr hz_val).unit
  have hχw_ne : localModChar hK hξ P hm w ≠ 1 := by
    rw [localModChar_eval hK hξ P hm ⟨z, hz_int⟩ hz_val w rfl]
    intro h1; rw [inv_eq_one] at h1; apply hu_ne; rw [MonoidHom.mem_ker]
    let uz := Units.map P.completionEmbedding.toMonoidHom (Units.mk0 z hz0)
    have hrat : u_c * uz⁻¹ ∈ unitFiltration P.Completion m := by
      rw [mem_unitFiltration_completion_iff_sub_one_mem_filtration_of_ne_zero P (by omega)]
      have huz_inv : ((uz⁻¹ : P.Completionˣ) : P.Completion) ∈ P.completionPlace.filtration 0 := by
        rw [P.completionPlace.mem_filtration_zero_iff, P.completionPlace.mem_integers_iff,
          Units.val_inv_eq_inv_val, map_inv₀]
        change (P.completionPlace.valuation (P.completionEmbedding z))⁻¹ ≤ 1
        rw [P.completionPlace_valuation, P.valuation_completionEmbedding, hz_val, inv_one]
      have hsub : ((u_c * uz⁻¹ : P.Completionˣ) : P.Completion) - 1 =
          ((u_c : P.Completion) - P.completionEmbedding z) *
            ((uz⁻¹ : P.Completionˣ) : P.Completion) := by
        have hne : P.completionEmbedding z ≠ 0 := (_root_.map_ne_zero _).mpr hz0
        rw [Units.val_mul, Units.val_inv_eq_inv_val]
        change (u_c : P.Completion) * (P.completionEmbedding z)⁻¹ - 1 =
          ((u_c : P.Completion) - P.completionEmbedding z) * (P.completionEmbedding z)⁻¹
        field_simp [hne]
      rw [hsub]; simpa only [add_zero] using P.completionPlace.mul_mem_filtration hz huz_inv
    have hker := unitFiltration_localConductorExp_le_ker hK hξ.continuous P hrat
    rw [MonoidHom.mem_ker, map_mul, map_inv, mul_inv_eq_one] at hker
    exact hker.trans h1
  refine ⟨w, ?_, hχw_ne⟩
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hx_lt : P.valuation (x : K) < 1 :=
    lt_of_le_of_ne (P.mem_integers_iff.mp x.property)
      (fun h1 ↦ ha ((isUnit_mk_integers_quot_iff P hm x).mpr h1))
  have hx_f1 : (x : K) ∈ P.filtration 1 := P.mem_filtration_one_iff.mpr hx_lt
  have hsub_eq : (Ideal.Quotient.mk (IsLocalRing.maximalIdeal P.integers ^ m) x) *
      (w : P.integers ⧸ _) - Ideal.Quotient.mk _ x =
      Ideal.Quotient.mk _ (x * (⟨z, hz_int⟩ - 1)) := by
    change Ideal.Quotient.mk _ x * Ideal.Quotient.mk _ ⟨z, hz_int⟩ - Ideal.Quotient.mk _ x = _
    rw [← map_mul, ← map_sub]; congr 1; ring
  rw [← sub_eq_zero, hsub_eq, Ideal.Quotient.eq_zero_iff_mem,
    P.mem_maximalIdeal_pow_iff_coe_mem_filtration]
  change (x : K) * (z - 1) ∈ P.filtration (m : ℤ)
  have hz_sub : z - 1 ∈ P.filtration ((m - 1 : ℕ) : ℤ) := by
    by_cases hm1 : m = 1
    · rw [hm1, Nat.sub_self, Nat.cast_zero, P.mem_filtration_zero_iff]
      exact P.integers.sub_mem hz_int (one_mem _)
    · have hm1_pos : m - 1 ≠ 0 := by omega
      have huc_sub : (u_c : P.Completion) - 1 ∈ P.completionPlace.filtration ((m - 1 : ℕ) : ℤ) :=
        (mem_unitFiltration_completion_iff_sub_one_mem_filtration_of_ne_zero P hm1_pos).mp hu_mem
      rw [← P.completionEmbedding_mem_filtration_iff, map_sub, map_one,
        show P.completionEmbedding z - 1 =
          ((u_c : P.Completion) - 1) - ((u_c : P.Completion) - P.completionEmbedding z) by ring]
      exact (P.completionPlace.filtration _).sub_mem huc_sub
        (P.completionPlace.filtration_antitone (by omega) hz)
  have hprod := P.mul_mem_filtration hx_f1 hz_sub
  rwa [show (1 : ℤ) + ((m - 1 : ℕ) : ℤ) = (m : ℤ) by omega] at hprod

lemma prod_localModChar_const (hK : IsFunctionField Fq K)
    {ξ : FunctionFieldIdeleGroup Fq K →* Circle} (hξ : IsIdelicHeckeChar hK ξ)
    (S : Finset (Place Fq K))
    (hS_iff : ∀ P : Place Fq K, P ∈ S ↔ localConductorExp hK ξ P ≠ 0) (c : Fqˣ) :
    ∏ P : S, localModChar hK hξ P.val (Nat.pos_of_ne_zero ((hS_iff P.val).mp P.property))
      (((isUnit_mk_integers_quot_iff P.val (Nat.pos_of_ne_zero ((hS_iff P.val).mp P.property))
        ⟨algebraMap Fq K c,
          P.val.mem_integers_iff.mpr (place_valuation_algebraMap P.val c.ne_zero).le⟩).mpr
        (place_valuation_algebraMap P.val c.ne_zero)).unit) = 1 := by
  classical
  let α : Kˣ := Units.map (algebraMap Fq K).toMonoidHom c
  obtain ⟨S', hS'out, hprod⟩ := idelic_eq_prod_localComponent hK hξ.continuous
    (functionFieldPrincipalIdeleHom hK α)
  rw [hξ.map_principal α] at hprod
  have hterm_out (P : Place Fq K) (hPn : P ∉ S) :
      localComponent ξ P (ideleCoordUnit P (functionFieldPrincipalIdeleHom hK α)) = 1 := by
    let _ := isNonarchimedeanLocalField_completion hK P
    have hc0 : localConductorExp hK ξ P = 0 := by by_contra hne; exact hPn ((hS_iff P).mpr hne)
    have hord0 : P.completionPlace.ord
        ((ideleCoordUnit P (functionFieldPrincipalIdeleHom hK α) : P.Completionˣ) :
          P.Completion) = 0 := by
      rw [coe_ideleCoordUnit]
      change P.completionPlace.ord (P.completionEmbedding (algebraMap Fq K c)) = 0
      rw [P.ord_completionEmbedding]
      have hne0 : (algebraMap Fq K (c : Fq)) ≠ 0 := (map_ne_zero (algebraMap Fq K)).mpr c.ne_zero
      have he := P.valuation_eq_exp_neg_ord hne0
      rw [place_valuation_algebraMap P c.ne_zero, ← WithZero.exp_zero] at he
      have := WithZero.exp_injective he; omega
    exact (isUnramifiedAt_iff hK hξ.continuous P).mp hc0
      ((mem_unitFiltration_zero_completion_iff_ord_eq_zero P).mpr hord0)
  have h1 : ∏ P ∈ S', localComponent ξ P (ideleCoordUnit P (functionFieldPrincipalIdeleHom hK α)) =
      ∏ P ∈ S ∪ S', localComponent ξ P (ideleCoordUnit P (functionFieldPrincipalIdeleHom hK α)) :=
    Finset.prod_subset Finset.subset_union_right fun P _ hPn ↦ hterm_out P fun hPS ↦
      ((hS_iff P).mp hPS) (hS'out P hPn).1
  have h2 : ∏ P ∈ S, localComponent ξ P (ideleCoordUnit P (functionFieldPrincipalIdeleHom hK α)) =
      ∏ P ∈ S ∪ S', localComponent ξ P (ideleCoordUnit P (functionFieldPrincipalIdeleHom hK α)) :=
    Finset.prod_subset Finset.subset_union_left fun P _ hPn ↦ hterm_out P hPn
  have hprod_S : ∏ P : S, localComponent ξ P.val
      (ideleCoordUnit P.val (functionFieldPrincipalIdeleHom hK α)) = 1 := by
    rw [Finset.prod_coe_sort S (fun P ↦ localComponent ξ P
      (ideleCoordUnit P (functionFieldPrincipalIdeleHom hK α))), h2, ← h1, ← hprod]
  have hmatch (P : S) : localModChar hK hξ P.val (Nat.pos_of_ne_zero ((hS_iff P.val).mp P.property))
      (((isUnit_mk_integers_quot_iff P.val (Nat.pos_of_ne_zero ((hS_iff P.val).mp P.property))
        ⟨algebraMap Fq K c,
          P.val.mem_integers_iff.mpr (place_valuation_algebraMap P.val c.ne_zero).le⟩).mpr
        (place_valuation_algebraMap P.val c.ne_zero)).unit) =
      (localComponent ξ P.val (ideleCoordUnit P.val (functionFieldPrincipalIdeleHom hK α)))⁻¹ := by
    rw [localModChar_eval hK hξ P.val _ _ (place_valuation_algebraMap P.val c.ne_zero) _ rfl]
    congr 2; exact Units.ext rfl
  simp_rw [hmatch, Finset.prod_inv_distrib, hprod_S, inv_one]

end LocalModChar

end TauCeti.FunctionField
