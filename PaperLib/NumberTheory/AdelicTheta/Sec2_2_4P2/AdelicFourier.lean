/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.FundamentalCone
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Adeles.RatFundamentalDomain
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Place

import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.DistribChar
import Mathlib.Topology.Algebra.Group.Compact
import TauCeti.MeasureTheory.Group.LocalFieldScaling
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.MulVolume
import TauCeti.NumberTheory.NumberField.FinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Global.Adeles.BaseChange
import TauCeti.NumberTheory.NumberField.LocalGlobal.Semilocal.Basic
import TauCeti.RingTheory.NormTrace.BaseChange
import TauCeti.Topology.Algebra.Module.ModuleTopology
import TauCeti.Topology.Algebra.RestrictedProduct.Away.Decomposition

/-!
# Global additive Tamagawa measure, standard character, and adelic Fourier transform

This file develops additive harmonic analysis on `AdeleRing (𝓞 F) F` for a number field `F`:

1. Topology, countability, second-countability, and `adeleProdHomeomorph F : 𝔸_F ≃ₜ F_∞ × 𝔸_F^f`.
2. Normalized local additive Haar measures `localAddHaar F v`, the normalized finite-adele Haar
   measure `normalizedFiniteAddHaar F`, its away-from-`S` product factorization
   `integral_finiteAdele_awayDecomposition`, and finite-idele scaling
   `normalizedFiniteAddHaar_image_mul_units` / `integral_finiteAdele_comp_mul_left`.
3. The global additive Tamagawa measure `adeleTamagawaMeasure F` (archimedean factor `2^{r₂}`,
   finite factor `|D_F|^{-1/2}`), its Fubini product formula `integral_adeleTamagawa_prod_mul`,
   and the idelic scaling law `integral_adeleTamagawa_comp_mul_left`.
4. The standard global additive character `stdAddChar F` built from `stdAddCharRat` via
   `adeleTrace F`, its splitting into archimedean and finite components, triviality on `F` and on
   `∏_v 𝒪_v`, and placewise finite factorization via `localPlaceAddChar`.
5. The global adelic Fourier transform `adelicFourier F` with linearity, idelic scaling
   (`adelicFourier_mulTranslate`), and infinite-times-finite factorization
   (`adelicFourier_prod_mul`).

## Main declarations

* `TauCeti.GlobalNumberFields.adeleProdHomeomorph`, `countable_ringOfIntegers`,
  `secondCountableTopology_infiniteAdeleRing`, `secondCountableTopology_finiteAdeleRing`
* `TauCeti.GlobalNumberFields.integralAdelesPositiveCompacts`, `localAddHaar`,
  `normalizedFiniteAddHaar`, `finiteIdeleNorm`, `normalizedFiniteAddHaar_image_mul_units`,
  `integral_finiteAdele_comp_mul_left`, `integral_finiteAdele_awayDecomposition`
* `TauCeti.GlobalNumberFields.tamagawaFiniteAddHaar`, `tamagawaInfiniteAddHaar`,
  `adeleTamagawaMeasure`, `integral_adeleTamagawa_prod_mul`,
  `integral_adeleTamagawa_comp_mul_left`
* `TauCeti.GlobalNumberFields.ratFiniteAddChar`, `stdAddCharRat`, `adeleTrace`,
  `archStdAddChar`, `finiteStdAddChar`, `stdAddChar`, `localPlaceAddChar`, `adelicFourier`

## Source correspondence

Foundational adelic harmonic analysis for Tate's thesis and adelic theta functions on number fields.
-/

public section
noncomputable section

open IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace Topology
open scoped ENNReal NNReal Pointwise RestrictedProduct TensorProduct ValuativeRel WithZero
open scoped AdeleExtension InfiniteAdeleExtension FiniteAdeleExtension AdicCompletionExtension

namespace TauCeti.GlobalNumberFields

attribute [local instance] Classical.propDecidable

private local instance instFiniteQuotientPrime {F : Type*} [Field F] [NumberField F]
    (v : HeightOneSpectrum (𝓞 F)) : Finite (𝓞 F ⧸ v.asIdeal) :=
  Ring.HasFiniteQuotients.finiteQuotient v.ne_bot

private def mulUnitsHomeomorph {R : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    (u : Rˣ) : R ≃ₜ R where
  toFun x := (u : R) * x
  invFun x := ((u⁻¹ : Rˣ) : R) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

private theorem isAddHaarMeasure_map_continuousAddEquiv {G H : Type*}
    [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [MeasurableSpace G] [BorelSpace G] [AddCommGroup H] [TopologicalSpace H]
    [IsTopologicalAddGroup H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
    (e : G ≃ₜ+ H) (μ : Measure G) [μ.IsAddHaarMeasure] : (μ.map e).IsAddHaarMeasure := by
  have : (μ.map e).IsAddLeftInvariant :=
    isAddLeftInvariant_map e.toAddMonoidHom.toAddHom e.continuous.measurable e.surjective
  have hcont : Continuous ⇑e := e.continuous
  have : (μ.map e).IsOpenPosMeasure := ⟨fun U hU hne ↦ by
    rw [Measure.map_apply hcont.measurable hU.measurableSet]
    exact (hU.preimage hcont).measure_ne_zero μ (hne.preimage e.surjective)⟩
  have : IsFiniteMeasureOnCompacts (μ.map e) := ⟨fun K hK ↦ by
    rw [Measure.map_apply hcont.measurable hK.isClosed.measurableSet]
    exact (e.toHomeomorph.isCompact_preimage.mpr hK).measure_lt_top⟩
  exact ⟨⟩

/-! ### Section 1: Topology, countability, and product homeomorphism -/

section Topology

variable (F : Type*) [Field F] [NumberField F]

/-- Canonical homeomorphism identifying `𝔸_F` with `F_∞ × 𝔸_F^f`. -/
def adeleProdHomeomorph :
    AdeleRing (𝓞 F) F ≃ₜ InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F :=
  Homeomorph.refl _

variable {F} in
@[simp, grind =]
theorem adeleProdHomeomorph_apply (a : AdeleRing (𝓞 F) F) :
    adeleProdHomeomorph F a = (a.1, a.2) := by rfl

variable {F} in
@[simp, grind =]
theorem adeleProdHomeomorph_symm_apply
    (p : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) :
    (adeleProdHomeomorph F).symm p = ((p.1, p.2) : AdeleRing (𝓞 F) F) := by rfl

/-- The ring of integers of a number field is countable. -/
theorem countable_ringOfIntegers : Countable (𝓞 F) := Countable.of_moduleFinite (R := ℤ)

/-- The set of finite places of a number field is countable. -/
theorem countable_heightOneSpectrum : Countable (HeightOneSpectrum (𝓞 F)) := by
  have : Countable (𝓞 F) := countable_ringOfIntegers F
  have hsurj : Function.Surjective (fun s : Finset (𝓞 F) ↦ Ideal.span (s : Set (𝓞 F))) :=
    fun I ↦ IsNoetherian.noetherian I
  have : Countable (Ideal (𝓞 F)) := hsurj.countable
  exact Function.Injective.countable (fun _ _ h ↦ HeightOneSpectrum.asIdeal_injective h)

/-- The infinite adele ring of a number field is second-countable. -/
theorem secondCountableTopology_infiniteAdeleRing :
    SecondCountableTopology (InfiniteAdeleRing F) :=
  (InfiniteAdeleRing.homeomorphMixedSpace F).secondCountableTopology

/-- The finite adele ring of a number field is second-countable. -/
theorem secondCountableTopology_finiteAdeleRing :
    SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) := by
  have : Countable (𝓞 F) := countable_ringOfIntegers F
  have : Countable (HeightOneSpectrum (𝓞 F)) := countable_heightOneSpectrum F
  have : SecondCountableTopology (∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) :=
    inferInstance
  let eInt : (∀ v : HeightOneSpectrum (𝓞 F), v.adicCompletionIntegers F) ≃ₜ
      (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) :=
    { toFun x := ⟨⟨fun v ↦ (x v : v.adicCompletion F),
      Filter.Eventually.of_forall fun v ↦ (x v).property⟩,
        FiniteAdeleRing.mem_integralAdeles.mpr fun v ↦ (x v).property⟩
      invFun y v := ⟨y.val v, FiniteAdeleRing.mem_integralAdeles.mp y.property v⟩
      left_inv _ := rfl, right_inv _ := Subtype.ext (FiniteAdeleRing.ext F fun _ ↦ rfl)
      continuous_toFun := continuous_induced_rng.mpr
        (RestrictedProduct.isEmbedding_structureMap).continuous
      continuous_invFun := continuous_pi fun v ↦ continuous_induced_rng.mpr <|
        (RestrictedProduct.continuous_eval v).comp continuous_subtypeVal }
  have : SecondCountableTopology
      (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) :=
    eInt.symm.secondCountableTopology
  let uOf (b : nonZeroDivisors (𝓞 F)) : (FiniteAdeleRing (𝓞 F) F)ˣ :=
    Units.map (algebraMap F (FiniteAdeleRing (𝓞 F) F)).toMonoidHom
      (Units.mk0 (algebraMap (𝓞 F) F b.val)⁻¹
        (inv_ne_zero (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := F) b.property)))
  let U (b : nonZeroDivisors (𝓞 F)) : Set (FiniteAdeleRing (𝓞 F) F) :=
    mulUnitsHomeomorph (uOf b) ''
      (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F))
  have (b : nonZeroDivisors (𝓞 F)) : SecondCountableTopology (U b) :=
    ((mulUnitsHomeomorph (uOf b)).image _).symm.secondCountableTopology
  refine TopologicalSpace.secondCountableTopology_of_countable_cover (U := U)
    (fun b ↦ (mulUnitsHomeomorph (uOf b)).isOpenMap _
      (FiniteAdeleRing.isOpen_integralAdeles _ _)) ?_
  refine Set.eq_univ_of_forall fun a ↦ Set.mem_iUnion.mpr ?_
  obtain ⟨b, hb0, hb⟩ := FiniteAdeleRing.mul_nonZeroDivisor_mem_integralAdeles a
  have hb' : algebraMap (𝓞 F) F b ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := F) hb0
  rw [IsScalarTower.algebraMap_apply (𝓞 F) F] at hb
  refine ⟨⟨b, hb0⟩, _, hb, ?_⟩
  change algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F b)⁻¹ *
    (a * algebraMap F (FiniteAdeleRing (𝓞 F) F) (algebraMap (𝓞 F) F b)) = a
  rw [mul_left_comm, ← map_mul, inv_mul_cancel₀ hb', map_one, mul_one]

end Topology

/-! ### Section 2: Normalized local and finite-adele Haar measures and finite-idele scaling -/

section FiniteHaar

variable (F : Type*) [Field F] [NumberField F]

/-- The local ring of integers `𝒪_v` as a positive compact set of `v.adicCompletion F`. -/
def localIntegersPositiveCompacts (v : HeightOneSpectrum (𝓞 F)) :
    TopologicalSpace.PositiveCompacts (v.adicCompletion F) where
  carrier := (v.adicCompletionIntegers F : Set (v.adicCompletion F))
  isCompact' :=
    isCompact_iff_compactSpace.mpr (HeightOneSpectrum.compactSpace_adicCompletionIntegers v)
  interior_nonempty' := by
    have hopen : IsOpen (v.adicCompletionIntegers F : Set (v.adicCompletion F)) :=
      Valued.isOpen_valuationSubring (v.adicCompletion F)
    rw [hopen.interior_eq]; exact ⟨0, zero_mem _⟩

/-- The normalized additive Haar measure on `v.adicCompletion F` giving mass `1` to `𝒪_v`. -/
def localAddHaar (v : HeightOneSpectrum (𝓞 F)) [MeasurableSpace (v.adicCompletion F)]
    [BorelSpace (v.adicCompletion F)] : Measure (v.adicCompletion F) :=
  Measure.addHaarMeasure (localIntegersPositiveCompacts F v)

/-- Definitional characterization of `localAddHaar`. -/
theorem localAddHaar_def (v : HeightOneSpectrum (𝓞 F)) [MeasurableSpace (v.adicCompletion F)]
    [BorelSpace (v.adicCompletion F)] :
    localAddHaar F v = Measure.addHaarMeasure (localIntegersPositiveCompacts F v) := by rfl

/-- The normalized local additive Haar measure assigns mass `1` to `𝒪_v`. -/
@[simp, grind =]
theorem localAddHaar_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    localAddHaar F v (v.adicCompletionIntegers F : Set (v.adicCompletion F)) = 1 :=
  Measure.addHaarMeasure_self

/-- The normalized local additive Haar measure is an additive Haar measure. -/
theorem isAddHaarMeasure_localAddHaar (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)] :
    (localAddHaar F v).IsAddHaarMeasure := by rw [localAddHaar_def]; infer_instance

/-- The integral finite adeles `∏_v 𝒪_v` as a positive compact set of `FiniteAdeleRing (𝓞 F) F`. -/
def integralAdelesPositiveCompacts :
    TopologicalSpace.PositiveCompacts (FiniteAdeleRing (𝓞 F) F) where
  carrier := (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F))
  isCompact' := FiniteAdeleRing.isCompact_integralAdeles
  interior_nonempty' := by
    rw [(FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F).interior_eq]; exact ⟨0, zero_mem _⟩

/-- The normalized additive Haar measure on `FiniteAdeleRing (𝓞 F) F` giving mass `1` to
`∏_v 𝒪_v`. -/
def normalizedFiniteAddHaar [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)] : Measure (FiniteAdeleRing (𝓞 F) F) :=
  Measure.addHaarMeasure (integralAdelesPositiveCompacts F)

/-- Definitional characterization of `normalizedFiniteAddHaar`. -/
theorem normalizedFiniteAddHaar_def [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)] :
    normalizedFiniteAddHaar F = Measure.addHaarMeasure (integralAdelesPositiveCompacts F) := by rfl

/-- The normalized finite-adele additive Haar measure gives mass `1` to `∏_v 𝒪_v`. -/
@[simp, grind =]
theorem normalizedFiniteAddHaar_integralAdeles [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)] :
    normalizedFiniteAddHaar F
      (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) = 1 :=
  Measure.addHaarMeasure_self

/-- The normalized finite-adele measure is an additive Haar measure. -/
theorem isAddHaarMeasure_normalizedFiniteAddHaar [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)] :
    (normalizedFiniteAddHaar F).IsAddHaarMeasure := by
  rw [normalizedFiniteAddHaar_def]; infer_instance

/-- The normalized finite-adele additive Haar measure is regular. -/
theorem regular_normalizedFiniteAddHaar [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)] :
    (normalizedFiniteAddHaar F).Regular := by rw [normalizedFiniteAddHaar_def]; infer_instance

/-- The normalized finite-adele additive Haar measure is `σ`-finite. -/
theorem sigmaFinite_normalizedFiniteAddHaar [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)] : SigmaFinite (normalizedFiniteAddHaar F) := by
  have : Countable (𝓞 F) := countable_ringOfIntegers F
  have : (normalizedFiniteAddHaar F).IsAddHaarMeasure := isAddHaarMeasure_normalizedFiniteAddHaar F
  infer_instance

private theorem localAddHaar_image_mul (v : HeightOneSpectrum (𝓞 F))
    [MeasurableSpace (v.adicCompletion F)] [BorelSpace (v.adicCompletion F)]
    {a : v.adicCompletion F} (ha : a ≠ 0) (s : Set (v.adicCompletion F)) :
    localAddHaar F v ((a * ·) '' s) = ENNReal.ofReal ‖a‖ * localAddHaar F v s := by
  have hle_case : ∀ {c : v.adicCompletion F}, c ≠ 0 → c ∈ v.adicCompletionIntegers F →
      ∀ t : Set (v.adicCompletion F),
        localAddHaar F v ((c * ·) '' t) = ENNReal.ofReal ‖c‖ * localAddHaar F v t := by
    intro c hc0 hcint t
    let eUnit : (Unit → v.adicCompletion F) ≃ₜ+ v.adicCompletion F :=
      { toFun f := f (), invFun x _ := x, left_inv f := funext fun () ↦ rfl, right_inv _ := rfl,
        map_add' _ _ := rfl, continuous_toFun := continuous_apply (),
        continuous_invFun := continuous_pi fun _ ↦ continuous_id }
    have : (localAddHaar F v).IsAddHaarMeasure := isAddHaarMeasure_localAddHaar F v
    let ν : Measure (Unit → v.adicCompletion F) := (localAddHaar F v).map eUnit.symm
    have : ν.IsAddHaarMeasure := isAddHaarMeasure_map_continuousAddEquiv eUnit.symm _
    have hmem_int (x : v.adicCompletion F) :
        x ∈ 𝒪[v.adicCompletion F] ↔ x ∈ v.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.integer_eq_adicCompletionIntegers]; rfl
    have hcO : c ∈ 𝒪[v.adicCompletion F] := (hmem_int c).mpr hcint
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[v.adicCompletion F]
    obtain ⟨k, hk⟩ := IsDiscreteValuationRing.associated_pow_irreducible
      (show (⟨c, hcO⟩ : 𝒪[v.adicCompletion F]) ≠ 0 from fun h ↦ hc0 (congrArg Subtype.val h)) hϖ
    have hν_apply (w : Set (v.adicCompletion F)) : ν (eUnit.symm '' w) = localAddHaar F v w := by
      change (localAddHaar F v).map eUnit.symm.toHomeomorph (eUnit.symm.toHomeomorph '' w) = _
      rw [← eUnit.symm.toHomeomorph.toMeasurableEquiv_coe, MeasurableEquiv.map_apply,
        eUnit.symm.toHomeomorph.toMeasurableEquiv_coe,
        Set.preimage_image_eq w eUnit.symm.toHomeomorph.injective]
    have hbox : eUnit.symm '' (v.adicCompletionIntegers F : Set _) =
        TauCeti.integerBox (v.adicCompletion F) Unit := Set.ext fun f ↦
      ⟨fun ⟨_, hx, h⟩ ↦ h ▸ TauCeti.mem_integerBox.mpr fun () ↦ (hmem_int _).mpr hx,
      fun hf ↦ ⟨f (), (hmem_int _).mp (TauCeti.mem_integerBox.mp hf ()), funext fun () ↦ rfl⟩⟩
    have hcomp_mul : ((Matrix.of fun _ _ : Unit ↦ ⟨c, hcO⟩).map
        (algebraMap 𝒪[v.adicCompletion F] (v.adicCompletion F))).mulVec ∘ eUnit.symm =
        eUnit.symm ∘ (c * ·) := funext fun _ ↦ funext fun () ↦ by
      simp [eUnit, Matrix.mulVec, dotProduct]; rfl
    have hbox_scale := Measure.measure_image_mulVec_integerBox ν hϖ
      (A := Matrix.of fun _ _ : Unit ↦ ⟨c, hcO⟩) (k := k) (by simpa [Matrix.det_unique] using hk)
    rw [← hbox, ← Set.image_comp, hcomp_mul, Set.image_comp, hν_apply, hν_apply,
      localAddHaar_adicCompletionIntegers, mul_one] at hbox_scale
    have hnorm : ENNReal.ofReal ‖c‖ = 1 / (Nat.card 𝓀[v.adicCompletion F] : ℝ≥0∞) ^ k := by
      rw [HeightOneSpectrum.natCard_residueField_adicCompletion_eq_absNorm,
        FinitePlace.norm_adicCompletion_eq_absNorm_zpow v hc0]
      obtain ⟨u, hu⟩ := hk.symm
      have hϖ_unif : Valued.v (ϖ : v.adicCompletion F) = WithZero.exp (-1) :=
        (HeightOneSpectrum.isUniformizer_iff_valued_eq_exp_neg_one v).mp <|
          (TauCeti.isUniformizer_iff_exists_irreducible (v.adicCompletion F)
            (Units.mk0 (ϖ : v.adicCompletion F) (by exact_mod_cast hϖ.ne_zero))).mpr ⟨ϖ, hϖ, rfl⟩
      have hu_val : Valued.v (u : v.adicCompletion F) = 1 :=
        (ValuativeRel.isEquiv (ValuativeRel.valuation (v.adicCompletion F))
          (Valued.v : Valuation (v.adicCompletion F) ℤᵐ⁰)).eq_one_iff_eq_one.mp <|
            (Valuation.integer.integers
              (ValuativeRel.valuation (v.adicCompletion F))).valuation_unit u
      have hc_eq : c = (ϖ : v.adicCompletion F) ^ k * (u : v.adicCompletion F) := by
        simpa using congrArg Subtype.val hu.symm
      have hlog : WithZero.log (Valued.v c) = -(k : ℤ) := by
        rw [hc_eq, map_mul, map_pow, hϖ_unif, hu_val, mul_one, ← WithZero.exp_nsmul,
          WithZero.log_exp, smul_neg, nsmul_eq_mul, mul_one]
      have habs_pos : (0 : ℝ) < (Ideal.absNorm v.asIdeal : ℝ) := Nat.cast_pos.mpr <|
        Nat.pos_of_ne_zero ((Ideal.absNorm_ne_zero_iff v.asIdeal).mpr inferInstance)
      rw [hlog, zpow_neg, zpow_natCast, ENNReal.ofReal_inv_of_pos (pow_pos habs_pos k),
        ENNReal.ofReal_pow habs_pos.le, ENNReal.ofReal_natCast, one_div]
    let u : (v.adicCompletion F)ˣ := Units.mk0 c hc0
    have hu_smul (w : Set (v.adicCompletion F)) : u • w = (c * ·) '' w :=
      Set.ext fun _ ↦ by simp [u, Set.mem_smul_set, Units.smul_def]
    have h0 := MeasureTheory.distribHaarChar_mul (localAddHaar F v) u (v.adicCompletionIntegers F)
    rw [localAddHaar_adicCompletionIntegers, mul_one, hu_smul, hbox_scale] at h0
    rw [hnorm, ← hu_smul, ← MeasureTheory.distribHaarChar_mul (localAddHaar F v) u t, h0]
  by_cases hint : a ∈ v.adicCompletionIntegers F
  · exact hle_case ha hint s
  · have hinv_int : a⁻¹ ∈ v.adicCompletionIntegers F := by
      rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hint ⊢
      push Not at hint; rw [map_inv₀]; exact inv_le_one_of_one_le₀ hint.le
    have h := hle_case (inv_ne_zero ha) hinv_int ((a * ·) '' s)
    have hcomp : (a⁻¹ * ·) '' ((a * ·) '' s) = s := by
      ext x; simp only [Set.mem_image]
      exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa [inv_mul_cancel_left₀ ha] using hy,
        fun hx ↦ ⟨a * x, ⟨x, hx, rfl⟩, inv_mul_cancel_left₀ ha x⟩⟩
    rw [hcomp, norm_inv, ENNReal.ofReal_inv_of_pos (norm_pos_iff.mpr ha)] at h
    have hne0 : ENNReal.ofReal ‖a‖ ≠ 0 := (ENNReal.ofReal_pos.mpr (norm_pos_iff.mpr ha)).ne'
    calc localAddHaar F v ((a * ·) '' s)
        = ENNReal.ofReal ‖a‖ * ((ENNReal.ofReal ‖a‖)⁻¹ * localAddHaar F v ((a * ·) '' s)) := by
          rw [← mul_assoc, ENNReal.mul_inv_cancel hne0 ENNReal.ofReal_ne_top, one_mul]
      _ = ENNReal.ofReal ‖a‖ * localAddHaar F v s := by rw [← h]

private abbrev finiteAdeleRefFamily :
    ∀ v : HeightOneSpectrum (𝓞 F), AddSubgroup (v.adicCompletion F) :=
  fun v ↦ (v.adicCompletionIntegers F).toAddSubgroup

private abbrev FiniteAdeleAway (S : Finset (HeightOneSpectrum (𝓞 F))) : Type _ :=
  TauCeti.RestrictedProductAddGroupAway (S : Set (HeightOneSpectrum (𝓞 F)))
    (finiteAdeleRefFamily F)

private def finiteAdeleAwayEquiv (S : Finset (HeightOneSpectrum (𝓞 F))) :
    FiniteAdeleRing (𝓞 F) F ≃ₜ+
      ((∀ v : S, v.val.adicCompletion F) × FiniteAdeleAway F S) :=
  let toRP : FiniteAdeleRing (𝓞 F) F ≃ₜ+
      TauCeti.RestrictedProductAddGroup (finiteAdeleRefFamily F) :=
    { toFun x := ⟨x.val, x.property⟩, invFun x := ⟨x.val, x.property⟩, left_inv _ :=
      rfl, right_inv _ := rfl,
      map_add' _ _ := rfl, continuous_toFun := continuous_id, continuous_invFun := continuous_id }
  toRP.trans
    { toAddEquiv := TauCeti.addAwayDecomposition (S : Set _) S.finite_toSet (finiteAdeleRefFamily F)
      continuous_toFun := TauCeti.continuous_addAwayDecomposition _ S.finite_toSet _
      continuous_invFun := TauCeti.continuous_addAwayDecomposition_symm _ S.finite_toSet _
        fun v _ ↦ Valued.isOpen_valuationSubring (v.adicCompletion F) }

private theorem finiteAdeleAwayEquiv_fst (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : FiniteAdeleRing (𝓞 F) F) (v : S) : (finiteAdeleAwayEquiv F S x).1 v = x v.val := by
  exact TauCeti.addAwayDecomposition_fst (S : Set _) S.finite_toSet (finiteAdeleRefFamily F)
    ⟨x.val, x.property⟩ v

private theorem finiteAdeleAwayEquiv_snd (S : Finset (HeightOneSpectrum (𝓞 F)))
    (x : FiniteAdeleRing (𝓞 F) F) (v : {v : HeightOneSpectrum (𝓞 F) // v ∉ (S : Set _)}) :
    (finiteAdeleAwayEquiv F S x).2 v = x v.val := by
  exact TauCeti.addAwayDecomposition_snd (S : Set _) S.finite_toSet (finiteAdeleRefFamily F)
    ⟨x.val, x.property⟩ v

private theorem awayIntegral_eq_snd_image (S : Finset (HeightOneSpectrum (𝓞 F))) :
    (TauCeti.integralAddSubgroup
      (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ (S : Set _)} ↦
        finiteAdeleRefFamily F v.val) : Set (FiniteAdeleAway F S)) =
      Prod.snd '' (finiteAdeleAwayEquiv F S ''
        (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F))) := by
  ext y; simp only [SetLike.mem_coe, TauCeti.mem_integralAddSubgroup, Set.mem_image]
  refine ⟨fun hy ↦ ⟨(0, y), ⟨(finiteAdeleAwayEquiv F S).symm (0, y), ?_,
    (finiteAdeleAwayEquiv F S).apply_symm_apply _⟩, rfl⟩,
    by rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩ v; rw [finiteAdeleAwayEquiv_snd]
       exact FiniteAdeleRing.mem_integralAdeles.mp hx v.val⟩
  rw [FiniteAdeleRing.mem_integralAdeles]
  intro v; by_cases hv : v ∈ S
  · change (TauCeti.addAwayDecomposition (S : Set _) S.finite_toSet _).symm (0, y) v ∈ _
    rw [TauCeti.addAwayDecomposition_symm_apply_of_mem _ _ _ _ v hv]; exact zero_mem _
  · change (TauCeti.addAwayDecomposition (S : Set _) S.finite_toSet _).symm (0, y) v ∈ _
    rw [TauCeti.addAwayDecomposition_symm_apply_of_notMem _ _ _ _ v hv]; exact hy ⟨v, hv⟩

private def awayIntegralPositiveCompacts (S : Finset (HeightOneSpectrum (𝓞 F))) :
    TopologicalSpace.PositiveCompacts (FiniteAdeleAway F S) where
  carrier := (TauCeti.integralAddSubgroup
    (fun v : {v : HeightOneSpectrum (𝓞 F) // v ∉ (S : Set _)} ↦
      finiteAdeleRefFamily F v.val) : Set (FiniteAdeleAway F S))
  isCompact' := by
    rw [awayIntegral_eq_snd_image]
    exact (FiniteAdeleRing.isCompact_integralAdeles.image
      (finiteAdeleAwayEquiv F S).continuous).image continuous_snd
  interior_nonempty' := by
    have hopen : IsOpen (Prod.snd '' (finiteAdeleAwayEquiv F S ''
        (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)))) :=
      isOpenMap_snd _ ((finiteAdeleAwayEquiv F S).toHomeomorph.isOpenMap _
        (FiniteAdeleRing.isOpen_integralAdeles (𝓞 F) F))
    rw [awayIntegral_eq_snd_image, hopen.interior_eq, ← awayIntegral_eq_snd_image]
    exact ⟨0, zero_mem _⟩

private theorem mem_awayIntegralPositiveCompacts_iff (S : Finset (HeightOneSpectrum (𝓞 F)))
    (y : FiniteAdeleAway F S) :
    y ∈ awayIntegralPositiveCompacts F S ↔
      ∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ (S : Set _)},
        y v ∈ v.val.adicCompletionIntegers F := by
  change y ∈ TauCeti.integralAddSubgroup _ ↔ _
  rw [TauCeti.mem_integralAddSubgroup]; rfl

private theorem secondCountableTopology_finiteAdeleAway (S : Finset (HeightOneSpectrum (𝓞 F))) :
    SecondCountableTopology (FiniteAdeleAway F S) := by
  have : SecondCountableTopology (FiniteAdeleRing (𝓞 F) F) :=
    secondCountableTopology_finiteAdeleRing F
  have : SecondCountableTopology
      ((∀ v : S, v.val.adicCompletion F) × FiniteAdeleAway F S) :=
    (finiteAdeleAwayEquiv F S).symm.toHomeomorph.secondCountableTopology
  exact (IsEmbedding.of_leftInverse (f := Prod.snd)
    (g := fun y : FiniteAdeleAway F S ↦ ((0 : ∀ v : S, v.val.adicCompletion F), y))
    (fun _ ↦ rfl) continuous_snd
    (continuous_const.prodMk continuous_id)).secondCountableTopology

private local instance instFactOpenAway {F : Type*} [Field F] [NumberField F]
    (S : Finset (HeightOneSpectrum (𝓞 F))) :
    Fact (∀ v : {v : HeightOneSpectrum (𝓞 F) // v ∉ (S : Set _)},
      IsOpen ((finiteAdeleRefFamily F v.val : AddSubgroup (v.val.adicCompletion F)) :
        Set (v.val.adicCompletion F))) :=
  ⟨fun v ↦ Valued.isOpen_valuationSubring (v.val.adicCompletion F)⟩

private theorem normalizedFiniteAddHaar_map_awayDecomposition
    (S : Finset (HeightOneSpectrum (𝓞 F)))
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
    [MeasurableSpace (FiniteAdeleAway F S)] [BorelSpace (FiniteAdeleAway F S)] :
    (normalizedFiniteAddHaar F).map (finiteAdeleAwayEquiv F S) =
      (Measure.pi fun v : S ↦ localAddHaar F v.val).prod
        (Measure.addHaarMeasure (awayIntegralPositiveCompacts F S)) := by
  have : SecondCountableTopology (FiniteAdeleAway F S) :=
    secondCountableTopology_finiteAdeleAway F S
  have : LocallyCompactSpace (FiniteAdeleAway F S) :=
    (awayIntegralPositiveCompacts F S).locallyCompactSpace_of_addGroup
  let μ₁ := (normalizedFiniteAddHaar F).map (finiteAdeleAwayEquiv F S)
  let μS := Measure.pi fun v : S ↦ localAddHaar F v.val
  let μA := Measure.addHaarMeasure (awayIntegralPositiveCompacts F S)
  let μ₂ := μS.prod μA
  have : (normalizedFiniteAddHaar F).IsAddHaarMeasure :=
    isAddHaarMeasure_normalizedFiniteAddHaar F
  have (v : S) : (localAddHaar F v.val).IsAddHaarMeasure := isAddHaarMeasure_localAddHaar F v.val
  have : μ₁.IsAddHaarMeasure := isAddHaarMeasure_map_continuousAddEquiv (finiteAdeleAwayEquiv F S) _
  have : IsFiniteMeasureOnCompacts μ₂ := ⟨fun K hK ↦ by
    have hsub : K ⊆ (Prod.fst '' K) ×ˢ (Prod.snd '' K) :=
      fun p hp ↦ ⟨⟨p, hp, rfl⟩, ⟨p, hp, rfl⟩⟩
    exact (measure_mono hsub).trans_lt <| by
      rw [Measure.prod_prod]
      exact ENNReal.mul_lt_top (hK.image continuous_fst).measure_lt_top
        (hK.image continuous_snd).measure_lt_top⟩
  have hsmul := Measure.isAddLeftInvariant_eq_smul μ₂ μ₁
  let O_S : Set (∀ v : S, v.val.adicCompletion F) :=
    Set.univ.pi fun v : S ↦ (v.val.adicCompletionIntegers F : Set (v.val.adicCompletion F))
  let O_A : Set (FiniteAdeleAway F S) := (awayIntegralPositiveCompacts F S : Set _)
  have hpre : (finiteAdeleAwayEquiv F S) ⁻¹' (O_S ×ˢ O_A) =
      (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F)) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, O_S, O_A, Set.mem_pi, Set.mem_univ, forall_true_left,
      mem_awayIntegralPositiveCompacts_iff, SetLike.mem_coe, FiniteAdeleRing.mem_integralAdeles]
    exact ⟨fun ⟨h1, h2⟩ v ↦ if hv : v ∈ S then by simpa [finiteAdeleAwayEquiv_fst] using h1 ⟨v, hv⟩
        else by simpa [finiteAdeleAwayEquiv_snd] using h2 ⟨v, hv⟩,
      fun hx ↦ ⟨fun v ↦ by simpa [finiteAdeleAwayEquiv_fst] using hx v.val,
        fun v ↦ by simpa [finiteAdeleAwayEquiv_snd] using hx v.val⟩⟩
  have hO_S_open : IsOpen O_S :=
    isOpen_set_pi Set.finite_univ fun v _ ↦ Valued.isOpen_valuationSubring (v.val.adicCompletion F)
  have hμ₁_O : μ₁ (O_S ×ˢ O_A) = 1 := by
    change (normalizedFiniteAddHaar F).map (finiteAdeleAwayEquiv F S) (O_S ×ˢ O_A) = 1
    rw [Measure.map_apply
      (show Continuous ⇑(finiteAdeleAwayEquiv F S) from
        (finiteAdeleAwayEquiv F S).continuous).measurable
      (hO_S_open.measurableSet.prod
        (awayIntegralPositiveCompacts F S).isCompact.isClosed.measurableSet),
      hpre, normalizedFiniteAddHaar_integralAdeles]
  have hμ₂_O : μ₂ (O_S ×ˢ O_A) = 1 := by
    change (μS.prod μA) (O_S ×ˢ O_A) = 1
    rw [Measure.prod_prod, Measure.pi_pi]
    have hA : μA O_A = 1 := Measure.addHaarMeasure_self
    simp only [localAddHaar_adicCompletionIntegers, Finset.prod_const_one, hA, mul_one]
  have hc : Measure.addHaarScalarFactor μ₂ μ₁ = 1 := by
    have h := congrArg (fun m : Measure _ ↦ m (O_S ×ˢ O_A)) hsmul
    rw [hμ₂_O, _root_.smul_apply, hμ₁_O, ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact_mod_cast h.symm
  rw [hc, one_smul] at hsmul; exact hsmul.symm

/-- **Away-from-`S` product factorization for integration on `FiniteAdeleRing (𝓞 F) F`**:
integrating a function supported on `y_v ∈ 𝒪_v` for `v ∉ S` and factoring as `∏_{v ∈ S} φ_v(y_v)`
yields the product of the local integrals over `v ∈ S`. -/
theorem integral_finiteAdele_awayDecomposition (S : Finset (HeightOneSpectrum (𝓞 F)))
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    [∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F)]
    [∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F)]
    (φ : ∀ v : S, v.val.adicCompletion F → ℂ) :
    ∫ y, (if ∀ v ∉ S, y v ∈ v.adicCompletionIntegers F then ∏ v : S, φ v (y v.val) else 0)
        ∂(normalizedFiniteAddHaar F) =
      ∏ v : S, ∫ y_v, φ v y_v ∂(localAddHaar F v.val) := by
  let : MeasurableSpace (FiniteAdeleAway F S) := borel _
  have : BorelSpace (FiniteAdeleAway F S) := ⟨rfl⟩
  have : SecondCountableTopology (FiniteAdeleAway F S) :=
    secondCountableTopology_finiteAdeleAway F S
  have : LocallyCompactSpace (FiniteAdeleAway F S) :=
    (awayIntegralPositiveCompacts F S).locallyCompactSpace_of_addGroup
  let O_A : Set (FiniteAdeleAway F S) := (awayIntegralPositiveCompacts F S : Set _)
  let g : ((∀ v : S, v.val.adicCompletion F) × FiniteAdeleAway F S) → ℂ :=
    fun p ↦ (∏ v : S, φ v (p.1 v)) * O_A.indicator (fun _ ↦ (1 : ℂ)) p.2
  have hcomp (y : FiniteAdeleRing (𝓞 F) F) :
      (if ∀ v ∉ S, y v ∈ v.adicCompletionIntegers F then ∏ v : S, φ v (y v.val) else 0) =
        g (finiteAdeleAwayEquiv F S y) := by
    have hmem : (finiteAdeleAwayEquiv F S y).2 ∈ O_A ↔
        ∀ v ∉ S, y v ∈ v.adicCompletionIntegers F := by
      rw [SetLike.mem_coe, mem_awayIntegralPositiveCompacts_iff]
      exact ⟨fun h v hv ↦ by simpa [finiteAdeleAwayEquiv_snd] using h ⟨v, hv⟩,
        fun h v ↦ by simpa [finiteAdeleAwayEquiv_snd] using h v.val v.property⟩
    simp only [g, Set.indicator, hmem, finiteAdeleAwayEquiv_fst]
    split_ifs <;> simp
  simp_rw [hcomp]
  have hmap := (finiteAdeleAwayEquiv F S).toHomeomorph.measurableEmbedding.integral_map
    (μ := normalizedFiniteAddHaar F) g
  change ∫ y, g ((finiteAdeleAwayEquiv F S).toHomeomorph y) ∂(normalizedFiniteAddHaar F) = _
  rw [← hmap]
  change ∫ p, g p ∂((normalizedFiniteAddHaar F).map (finiteAdeleAwayEquiv F S)) = _
  rw [normalizedFiniteAddHaar_map_awayDecomposition F S]
  have (v : S) : SigmaFinite (localAddHaar F v.val) := by
    have := isAddHaarMeasure_localAddHaar F v.val; infer_instance
  rw [integral_prod_mul (f := fun u : ∀ v : S, v.val.adicCompletion F ↦ ∏ v : S, φ v (u v))
    (g := O_A.indicator (fun _ ↦ (1 : ℂ))), integral_fintype_prod_eq_prod]
  have hind : ∫ w, O_A.indicator (fun _ ↦ (1 : ℂ)) w
      ∂(Measure.addHaarMeasure (awayIntegralPositiveCompacts F S)) = 1 := by
    rw [integral_indicator (awayIntegralPositiveCompacts F S).isCompact.isClosed.measurableSet,
      setIntegral_const, Complex.real_smul, mul_one, Measure.real, Measure.addHaarMeasure_self]
    simp
  rw [hind, mul_one]

/-- The finite-idele norm `∏'_v ‖u_v‖_v` of a unit of `FiniteAdeleRing (𝓞 F) F`. -/
def finiteIdeleNorm (u : (FiniteAdeleRing (𝓞 F) F)ˣ) : ℝ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖((u : FiniteAdeleRing (𝓞 F) F) v)‖

variable {F} in
/-- Definitional characterization of `finiteIdeleNorm`. -/
theorem finiteIdeleNorm_def (u : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    finiteIdeleNorm F u =
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), ‖((u : FiniteAdeleRing (𝓞 F) F) v)‖ := by rfl

private theorem hasFiniteMulSupport_norm_finiteIdele (u : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    Function.HasFiniteMulSupport
      fun v : HeightOneSpectrum (𝓞 F) ↦ ‖((u : FiniteAdeleRing (𝓞 F) F) v)‖ := by
  refine Filter.eventually_cofinite.mp ?_
  filter_upwards [(FiniteAdeleRing.isUnit_iff.mp u.isUnit).2] with v hv
  rw [FinitePlace.norm_def, hv]; simp

private theorem finiteIdele_coord_ne_zero (u : (FiniteAdeleRing (𝓞 F) F)ˣ)
    (v : HeightOneSpectrum (𝓞 F)) : ((u : FiniteAdeleRing (𝓞 F) F) v) ≠ 0 :=
  left_ne_zero_of_mul_eq_one (congrArg (fun x : FiniteAdeleRing (𝓞 F) F ↦ x v) u.mul_inv)

/-- The finite-idele norm is strictly positive. -/
theorem finiteIdeleNorm_pos (u : (FiniteAdeleRing (𝓞 F) F)ˣ) : 0 < finiteIdeleNorm F u := by
  rw [finiteIdeleNorm_def, finprod_eq_prod _ (hasFiniteMulSupport_norm_finiteIdele F u)]
  exact Finset.prod_pos fun v _ ↦ norm_pos_iff.mpr (finiteIdele_coord_ne_zero F u v)

/-- The finite-idele norm of `1` is `1`. -/
@[simp, grind =]
theorem finiteIdeleNorm_one : finiteIdeleNorm F 1 = 1 := by simp [finiteIdeleNorm_def]

/-- The finite-idele norm is multiplicative. -/
@[simp, grind =]
theorem finiteIdeleNorm_mul (u v : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    finiteIdeleNorm F (u * v) = finiteIdeleNorm F u * finiteIdeleNorm F v := by
  simp only [finiteIdeleNorm_def, Units.val_mul, FiniteAdeleRing.mul_apply, norm_mul]
  exact finprod_mul_distrib (hasFiniteMulSupport_norm_finiteIdele F u)
    (hasFiniteMulSupport_norm_finiteIdele F v)

/-- The finite-idele norm of an inverse is the inverse of the finite-idele norm. -/
@[simp, grind =]
theorem finiteIdeleNorm_inv (u : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    finiteIdeleNorm F u⁻¹ = (finiteIdeleNorm F u)⁻¹ := by
  have h := finiteIdeleNorm_mul F u u⁻¹
  rw [mul_inv_cancel, finiteIdeleNorm_one] at h; exact eq_inv_of_mul_eq_one_right h.symm

/-- **Finite-idele scaling of `normalizedFiniteAddHaar`**: left multiplication by a finite idele
`u` scales `normalizedFiniteAddHaar F` by `finiteIdeleNorm F u`. -/
theorem normalizedFiniteAddHaar_image_mul_units [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    (u : (FiniteAdeleRing (𝓞 F) F)ˣ) (s : Set (FiniteAdeleRing (𝓞 F) F)) :
    normalizedFiniteAddHaar F (((u : FiniteAdeleRing (𝓞 F) F) * ·) '' s) =
      ENNReal.ofReal (finiteIdeleNorm F u) * normalizedFiniteAddHaar F s := by
  classical
  let hfin := (FiniteAdeleRing.isUnit_iff.mp u.isUnit).2
  let S : Finset (HeightOneSpectrum (𝓞 F)) := (Filter.eventually_cofinite.mp hfin).toFinset
  have hv_notin {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) :
      Valued.v ((u : FiniteAdeleRing (𝓞 F) F) v) = 1 := by
    by_contra hne
    exact hv ((Filter.eventually_cofinite.mp hfin).mem_toFinset.mpr hne)
  let : ∀ v : HeightOneSpectrum (𝓞 F), MeasurableSpace (v.adicCompletion F) := fun _ ↦ borel _
  have : ∀ v : HeightOneSpectrum (𝓞 F), BorelSpace (v.adicCompletion F) := fun _ ↦ ⟨rfl⟩
  let : MeasurableSpace (FiniteAdeleAway F S) := borel _
  have : BorelSpace (FiniteAdeleAway F S) := ⟨rfl⟩
  have : SecondCountableTopology (FiniteAdeleAway F S) :=
    secondCountableTopology_finiteAdeleAway F S
  have : (normalizedFiniteAddHaar F).IsAddHaarMeasure :=
    isAddHaarMeasure_normalizedFiniteAddHaar F
  have : (normalizedFiniteAddHaar F).Regular := regular_normalizedFiniteAddHaar F
  let mulU := mulUnitsHomeomorph u
  let ν : Measure (FiniteAdeleRing (𝓞 F) F) := (normalizedFiniteAddHaar F).map mulU.symm
  have hν_apply (t : Set (FiniteAdeleRing (𝓞 F) F)) :
      ν t = normalizedFiniteAddHaar F (((u : FiniteAdeleRing (𝓞 F) F) * ·) '' t) := by
    change (normalizedFiniteAddHaar F).map mulU.symm t = _
    rw [← mulU.symm.toMeasurableEquiv_coe, MeasurableEquiv.map_apply,
      mulU.symm.toMeasurableEquiv_coe, ← mulU.symm.image_symm]; rfl
  have : ν.IsAddLeftInvariant :=
    isAddLeftInvariant_map
      (DistribSMul.toAddMonoidHom (FiniteAdeleRing (𝓞 F) F)
        ((u⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F)).toAddHom
      mulU.symm.continuous.measurable mulU.symm.surjective
  have : ν.Regular := Measure.Regular.map mulU.symm
  have hsmul := Measure.isAddLeftInvariant_eq_smul_of_regular ν (normalizedFiniteAddHaar F)
  let O := (FiniteAdeleRing.integralAdeles (𝓞 F) F : Set (FiniteAdeleRing (𝓞 F) F))
  let O_S : Set (∀ v : S, v.val.adicCompletion F) :=
    Set.univ.pi fun v : S ↦
      (((u : FiniteAdeleRing (𝓞 F) F) v.val) * ·) ''
        (v.val.adicCompletionIntegers F : Set (v.val.adicCompletion F))
  let O_A : Set (FiniteAdeleAway F S) := (awayIntegralPositiveCompacts F S : Set _)
  have hpre : finiteAdeleAwayEquiv F S ⁻¹' (O_S ×ˢ O_A) =
      ((u : FiniteAdeleRing (𝓞 F) F) * ·) '' O := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, O_S, O_A, Set.mem_pi, Set.mem_univ,
      forall_true_left, mem_awayIntegralPositiveCompacts_iff, Set.mem_image, O, SetLike.mem_coe,
      FiniteAdeleRing.mem_integralAdeles]
    refine ⟨fun ⟨h1, h2⟩ ↦
      ⟨((u⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) * x, fun v ↦ ?_,
        by simp [← mul_assoc]⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · have h1u : (((u⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) v) *
          ((u : FiniteAdeleRing (𝓞 F) F) v) = 1 :=
        congrArg (fun z : FiniteAdeleRing (𝓞 F) F ↦ z v) u.inv_mul
      by_cases hv : v ∈ S
      · obtain ⟨y, hy, hxy⟩ := h1 ⟨v, hv⟩
        rw [finiteAdeleAwayEquiv_fst] at hxy
        change (((u⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) v) * x v ∈ _
        rw [← hxy, ← mul_assoc, h1u, one_mul]; exact hy
      · have hxv : x v ∈ v.adicCompletionIntegers F := by
          simpa [finiteAdeleAwayEquiv_snd] using h2 ⟨v, hv⟩
        have huinv : Valued.v (((u⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
            FiniteAdeleRing (𝓞 F) F) v) = 1 := by
          have hm := congrArg Valued.v h1u; rwa [map_mul, hv_notin hv, mul_one, map_one] at hm
        rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hxv ⊢
        change Valued.v ((((u⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) :
          FiniteAdeleRing (𝓞 F) F) v) * x v) ≤ 1
        rw [map_mul, huinv, one_mul]; exact hxv
    · subst hyx
      refine ⟨fun v ↦ ⟨y v.val, hy v.val, by rw [finiteAdeleAwayEquiv_fst]; rfl⟩, fun v ↦ ?_⟩
      rw [finiteAdeleAwayEquiv_snd]
      change ((u : FiniteAdeleRing (𝓞 F) F) v.val) * y v.val ∈ v.val.adicCompletionIntegers F
      rw [HeightOneSpectrum.mem_adicCompletionIntegers, map_mul, hv_notin v.property, one_mul]
      exact (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 F) (K := F) v.val).mp (hy v.val)
  have hO_S_meas : MeasurableSet O_S := MeasurableSet.univ_pi fun v ↦
    ((mulUnitsHomeomorph (Units.mk0 _ (finiteIdele_coord_ne_zero F u v.val))).isOpenMap _
      (Valued.isOpen_valuationSubring (v.val.adicCompletion F))).measurableSet
  have (v : S) : SigmaFinite (localAddHaar F v.val) := by
    have := isAddHaarMeasure_localAddHaar F v.val; infer_instance
  have hfactor : normalizedFiniteAddHaar F (((u : FiniteAdeleRing (𝓞 F) F) * ·) '' O) =
      ENNReal.ofReal (finiteIdeleNorm F u) := by
    calc normalizedFiniteAddHaar F (((u : FiniteAdeleRing (𝓞 F) F) * ·) '' O)
        = (normalizedFiniteAddHaar F).map (finiteAdeleAwayEquiv F S) (O_S ×ˢ O_A) := by
          rw [Measure.map_apply (show Continuous ⇑(finiteAdeleAwayEquiv F S) from
              (finiteAdeleAwayEquiv F S).continuous).measurable
            (hO_S_meas.prod (awayIntegralPositiveCompacts F S).isCompact.isClosed.measurableSet),
            hpre]
      _ = ((Measure.pi fun v : S ↦ localAddHaar F v.val).prod
            (Measure.addHaarMeasure (awayIntegralPositiveCompacts F S))) (O_S ×ˢ O_A) := by
          rw [normalizedFiniteAddHaar_map_awayDecomposition F S]
      _ = ∏ v : S, ENNReal.ofReal ‖((u : FiniteAdeleRing (𝓞 F) F) v.val)‖ := by
          rw [Measure.prod_prod, Measure.pi_pi, Measure.addHaarMeasure_self, mul_one]
          exact Finset.prod_congr rfl fun v _ ↦ by
            rw [localAddHaar_image_mul F v.val (finiteIdele_coord_ne_zero F u v.val),
              localAddHaar_adicCompletionIntegers, mul_one]
      _ = ENNReal.ofReal (∏ v ∈ S, ‖((u : FiniteAdeleRing (𝓞 F) F) v)‖) := by
          rw [Finset.prod_coe_sort (s := S)
            (f := fun v ↦ ENNReal.ofReal ‖((u : FiniteAdeleRing (𝓞 F) F) v)‖),
            ← ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
      _ = ENNReal.ofReal (finiteIdeleNorm F u) := by
          congr 1; rw [finiteIdeleNorm_def, finprod_eq_prod_of_mulSupport_subset _ (s := S)]
          intro v hv; by_contra hnotin
          rw [Function.mem_mulSupport, FinitePlace.norm_def, hv_notin hnotin] at hv; simp at hv
  have hc : (Measure.addHaarScalarFactor ν (normalizedFiniteAddHaar F) : ℝ≥0∞) =
      ENNReal.ofReal (finiteIdeleNorm F u) := by
    have h := congrArg (fun m : Measure _ ↦ m O) hsmul
    rw [hν_apply, hfactor, _root_.smul_apply, normalizedFiniteAddHaar_integralAdeles,
      ENNReal.smul_def, smul_eq_mul, mul_one] at h
    exact h.symm
  rw [← hν_apply, hsmul, _root_.smul_apply, ENNReal.smul_def, smul_eq_mul, hc]

/-- Pushforward of `normalizedFiniteAddHaar F` under left multiplication by a finite idele `u`. -/
theorem normalizedFiniteAddHaar_map_mul_left [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)] (u : (FiniteAdeleRing (𝓞 F) F)ˣ) :
    (normalizedFiniteAddHaar F).map ((u : FiniteAdeleRing (𝓞 F) F) * ·) =
      ENNReal.ofReal (finiteIdeleNorm F u)⁻¹ • normalizedFiniteAddHaar F := by
  ext s hs
  rw [Measure.map_apply
      (show Continuous ((u : FiniteAdeleRing (𝓞 F) F) * ·) from
        continuous_const.mul continuous_id).measurable hs,
    _root_.smul_apply, smul_eq_mul]
  have hpre : ((u : FiniteAdeleRing (𝓞 F) F) * ·) ⁻¹' s =
      (((u⁻¹ : (FiniteAdeleRing (𝓞 F) F)ˣ) : FiniteAdeleRing (𝓞 F) F) * ·) '' s := by
    ext x; simp only [Set.mem_preimage, Set.mem_image]
    exact ⟨fun hx ↦ ⟨(u : FiniteAdeleRing (𝓞 F) F) * x, hx, by simp [← mul_assoc]⟩,
      by rintro ⟨y, hy, rfl⟩; simpa [← mul_assoc] using hy⟩
  rw [hpre, normalizedFiniteAddHaar_image_mul_units, finiteIdeleNorm_inv]

/-- **Change of variables for finite-idele multiplication on `FiniteAdeleRing (𝓞 F) F`**:
substituting `y ↦ u * y` divides an integral against `normalizedFiniteAddHaar F` by
`finiteIdeleNorm F u`. -/
theorem integral_finiteAdele_comp_mul_left [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    (u : (FiniteAdeleRing (𝓞 F) F)ˣ) (g : FiniteAdeleRing (𝓞 F) F → ℂ) :
    ∫ y, g ((u : FiniteAdeleRing (𝓞 F) F) * y) ∂(normalizedFiniteAddHaar F) =
      (finiteIdeleNorm F u)⁻¹ • ∫ y, g y ∂(normalizedFiniteAddHaar F) := by
  have h := (mulUnitsHomeomorph u).measurableEmbedding.integral_map
    (μ := normalizedFiniteAddHaar F) g
  have hmul : ⇑(mulUnitsHomeomorph u) = ((u : FiniteAdeleRing (𝓞 F) F) * ·) := rfl
  rw [hmul, normalizedFiniteAddHaar_map_mul_left, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (finiteIdeleNorm_pos F u).le)] at h
  exact h.symm

end FiniteHaar

/-! ### Section 3: Global additive Tamagawa measure and idelic Haar scaling -/

section TamagawaMeasure

variable (F : Type*) [Field F] [NumberField F]

/-- The Tamagawa-normalized finite-adele Haar measure, scaled by `|D_F|^{-1/2}`. -/
def tamagawaFiniteAddHaar [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)] : Measure (FiniteAdeleRing (𝓞 F) F) :=
  ENNReal.ofReal (Real.sqrt |(discr F : ℝ)|)⁻¹ • normalizedFiniteAddHaar F

/-- Definitional characterization of `tamagawaFiniteAddHaar`. -/
theorem tamagawaFiniteAddHaar_def [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)] :
    tamagawaFiniteAddHaar F =
      ENNReal.ofReal (Real.sqrt |(discr F : ℝ)|)⁻¹ • normalizedFiniteAddHaar F := by rfl

/-- The Tamagawa-normalized infinite-adele Haar measure, `2^{r₂}` times mixed-space Lebesgue. -/
def tamagawaInfiniteAddHaar [MeasurableSpace (InfiniteAdeleRing F)] :
    Measure (InfiniteAdeleRing F) :=
  (2 : ℝ≥0∞) ^ nrComplexPlaces F •
    Measure.map (InfiniteAdeleRing.homeomorphMixedSpace F).symm volume

/-- Definitional characterization of `tamagawaInfiniteAddHaar`. -/
theorem tamagawaInfiniteAddHaar_def [MeasurableSpace (InfiniteAdeleRing F)] :
    tamagawaInfiniteAddHaar F =
      (2 : ℝ≥0∞) ^ nrComplexPlaces F •
        Measure.map (InfiniteAdeleRing.homeomorphMixedSpace F).symm volume := by rfl

/-- Global additive Tamagawa measure on `AdeleRing (𝓞 F) F`. -/
def adeleTamagawaMeasure
    [MeasurableSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] :
    Measure (AdeleRing (𝓞 F) F) :=
  Measure.map (adeleProdHomeomorph F).symm
    ((tamagawaInfiniteAddHaar F).prod (tamagawaFiniteAddHaar F))

/-- Definitional characterization of `adeleTamagawaMeasure`. -/
theorem adeleTamagawaMeasure_def
    [MeasurableSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] :
    adeleTamagawaMeasure F =
      Measure.map (adeleProdHomeomorph F).symm
        ((tamagawaInfiniteAddHaar F).prod (tamagawaFiniteAddHaar F)) := by rfl

private theorem sigmaFinite_tamagawaFiniteAddHaar [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)]
    [BorelSpace (FiniteAdeleRing (𝓞 F) F)] : SigmaFinite (tamagawaFiniteAddHaar F) := by
  have : SigmaFinite (normalizedFiniteAddHaar F) := sigmaFinite_normalizedFiniteAddHaar F
  rw [tamagawaFiniteAddHaar_def]
  change SigmaFinite (((Real.sqrt |(discr F : ℝ)|)⁻¹.toNNReal : ℝ≥0) • normalizedFiniteAddHaar F)
  infer_instance

private theorem sigmaFinite_tamagawaInfiniteAddHaar [MeasurableSpace (InfiniteAdeleRing F)]
    [BorelSpace (InfiniteAdeleRing F)] : SigmaFinite (tamagawaInfiniteAddHaar F) := by
  have : SigmaFinite (Measure.map (InfiniteAdeleRing.homeomorphMixedSpace F).symm volume) :=
    (InfiniteAdeleRing.homeomorphMixedSpace F).symm.measurableEmbedding.sigmaFinite_map
  rw [tamagawaInfiniteAddHaar_def]
  have h : (2 : ℝ≥0∞) ^ nrComplexPlaces F •
      Measure.map (InfiniteAdeleRing.homeomorphMixedSpace F).symm volume =
      ((2 : ℝ≥0) ^ nrComplexPlaces F : ℝ≥0) •
        Measure.map (InfiniteAdeleRing.homeomorphMixedSpace F).symm volume := by
    simp [ENNReal.smul_def]
  rw [h]; infer_instance

/-- **Infinite-times-finite Fubini formula for `adeleTamagawaMeasure`**: the integral of a
factorizable function `a ↦ fInf (a_∞) * fFin (a_f)` splits into `2^{r₂} |D_F|^{-1/2}` times the
product of the mixed-space and normalized finite-adele integrals. -/
theorem integral_adeleTamagawa_prod_mul
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (fInf : mixedEmbedding.mixedSpace F → ℂ) (fFin : FiniteAdeleRing (𝓞 F) F → ℂ) :
    ∫ a, fInf (InfiniteAdeleRing.homeomorphMixedSpace F a.1) * fFin a.2
        ∂(adeleTamagawaMeasure F) =
      (((2 : ℝ) ^ nrComplexPlaces F * (Real.sqrt |(discr F : ℝ)|)⁻¹ : ℝ) : ℂ) *
        (∫ x : mixedEmbedding.mixedSpace F, fInf x) *
        (∫ y, fFin y ∂(normalizedFiniteAddHaar F)) := by
  have : SecondCountableTopology (InfiniteAdeleRing F) :=
    secondCountableTopology_infiniteAdeleRing F
  have : SigmaFinite (tamagawaFiniteAddHaar F) := sigmaFinite_tamagawaFiniteAddHaar F
  have : SigmaFinite (tamagawaInfiniteAddHaar F) := sigmaFinite_tamagawaInfiniteAddHaar F
  rw [adeleTamagawaMeasure_def, (adeleProdHomeomorph F).symm.measurableEmbedding.integral_map]
  simp only [adeleProdHomeomorph_symm_apply]
  rw [integral_prod_mul (f := fun z : InfiniteAdeleRing F ↦
      fInf (InfiniteAdeleRing.homeomorphMixedSpace F z)) (g := fFin),
    tamagawaInfiniteAddHaar_def, tamagawaFiniteAddHaar_def,
    integral_smul_measure, integral_smul_measure,
    (InfiniteAdeleRing.homeomorphMixedSpace F).symm.measurableEmbedding.integral_map]
  simp only [Homeomorph.apply_symm_apply, ENNReal.toReal_pow, ENNReal.toReal_ofNat,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (Real.sqrt_nonneg _)), Complex.real_smul]
  push_cast; ring

private theorem tamagawaInfiniteAddHaar_map_mul_left
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    (g : InfiniteAdeleRing F) (hg : IsUnit g) :
    (tamagawaInfiniteAddHaar F).map (g * ·) =
      ENNReal.ofReal (mixedEmbedding.norm (InfiniteAdeleRing.homeomorphMixedSpace F g))⁻¹ •
        tamagawaInfiniteAddHaar F := by
  let e := InfiniteAdeleRing.homeomorphMixedSpace F
  have hnorm_ne : mixedEmbedding.norm (e g) ≠ 0 := by
    rw [← TauCeti.NumberField.mixedEmbedding.isUnit_iff_norm_ne_zero,
      InfiniteAdeleRing.homeomorphMixedSpace_apply]
    exact hg.map (InfiniteAdeleRing.ringEquiv_mixedSpace F).toRingHom
  have hdet : LinearMap.det (Algebra.lmul ℝ (mixedEmbedding.mixedSpace F) (e g)) ≠ 0 := by
    rw [← Algebra.norm_apply, ← abs_ne_zero, mixedEmbedding.abs_algebraNorm]; exact hnorm_ne
  have hvol : Measure.map (e g * ·) (volume : Measure (mixedEmbedding.mixedSpace F)) =
      ENNReal.ofReal (mixedEmbedding.norm (e g))⁻¹ • volume := by
    have h := Measure.map_linearMap_addHaar_eq_smul_addHaar
      (volume : Measure (mixedEmbedding.mixedSpace F)) hdet
    rwa [abs_inv, ← Algebra.norm_apply, mixedEmbedding.abs_algebraNorm] at h
  have hcomm : (g * ·) ∘ e.symm = e.symm ∘ (e g * ·) := funext fun x ↦ e.injective <| by
    simp only [Function.comp_apply, e, InfiniteAdeleRing.homeomorphMixedSpace_apply,
      InfiniteAdeleRing.homeomorphMixedSpace_symm_apply, map_mul, RingEquiv.apply_symm_apply]
  have hg_meas : Measurable (g * ·) := (continuous_const.mul continuous_id).measurable
  have heg_meas : Measurable (e g * ·) := (continuous_const.mul continuous_id).measurable
  rw [tamagawaInfiniteAddHaar_def, Measure.map_smul _ hg_meas.aemeasurable,
    Measure.map_map (g := (g * ·)) (f := e.symm) hg_meas e.symm.continuous.measurable,
    hcomm, ← Measure.map_map (g := e.symm) (f := (e g * ·))
      e.symm.continuous.measurable heg_meas,
    hvol, Measure.map_smul _ e.symm.continuous.measurable.aemeasurable, smul_comm]

/-- **Idelic scaling of `adeleTamagawaMeasure`**: substituting `y ↦ g * y` for an idele
`g : IdeleGroup (𝓞 F) F` divides an adelic Tamagawa integral by `ideleNorm g`. -/
theorem integral_adeleTamagawa_comp_mul_left
    [MeasurableSpace (InfiniteAdeleRing F)] [BorelSpace (InfiniteAdeleRing F)]
    [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
    [MeasurableSpace (AdeleRing (𝓞 F) F)] [BorelSpace (AdeleRing (𝓞 F) F)]
    (g : IdeleGroup (𝓞 F) F) (f : AdeleRing (𝓞 F) F → ℂ) :
    ∫ y, f ((g : AdeleRing (𝓞 F) F) * y) ∂(adeleTamagawaMeasure F) =
      ((ideleNorm g : ℝ≥0) : ℝ)⁻¹ • ∫ y, f y ∂(adeleTamagawaMeasure F) := by
  have : SecondCountableTopology (InfiniteAdeleRing F) :=
    secondCountableTopology_infiniteAdeleRing F
  have : SigmaFinite (tamagawaFiniteAddHaar F) := sigmaFinite_tamagawaFiniteAddHaar F
  have : SigmaFinite (tamagawaInfiniteAddHaar F) := sigmaFinite_tamagawaInfiniteAddHaar F
  let gInf : InfiniteAdeleRing F := (g : AdeleRing (𝓞 F) F).1
  let gFin : (FiniteAdeleRing (𝓞 F) F)ˣ := IdeleGroup.toFiniteIdele (𝓞 F) F g
  have hinf_meas : Measurable (gInf * ·) := (continuous_const.mul continuous_id).measurable
  have hfin_meas : Measurable ((gFin : FiniteAdeleRing (𝓞 F) F) * ·) :=
    (continuous_const.mul continuous_id).measurable
  have hinf_map := tamagawaInfiniteAddHaar_map_mul_left F gInf
    (g.isUnit.map (RingHom.fst (InfiniteAdeleRing F) (FiniteAdeleRing (𝓞 F) F)))
  have hfin_map : (tamagawaFiniteAddHaar F).map ((gFin : FiniteAdeleRing (𝓞 F) F) * ·) =
      ENNReal.ofReal (finiteIdeleNorm F gFin)⁻¹ • tamagawaFiniteAddHaar F := by
    rw [tamagawaFiniteAddHaar_def, Measure.map_smul _ hfin_meas.aemeasurable,
      normalizedFiniteAddHaar_map_mul_left, smul_comm]
  have hnorm_eq :
      mixedEmbedding.norm (InfiniteAdeleRing.homeomorphMixedSpace F gInf) *
        finiteIdeleNorm F gFin = ((ideleNorm g : ℝ≥0) : ℝ) := by
    rw [coe_ideleNorm, InfiniteAdeleRing.homeomorphMixedSpace_apply,
      InfiniteAdeleRing.ringEquiv_mixedSpace_apply,
      InfiniteAdeleRing.mixedEmbedding_norm_ringEquiv_mixedSpace,
      InfiniteAdeleRing.norm_def, finiteIdeleNorm_def]
    congr 1
    · refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [completionNormalizedAbsValue_apply, InfinitePlace.coe_ideleInfiniteCoord]
    · exact finprod_congr fun v ↦ by
        rw [HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_toFiniteIdele]
  let mulG := mulUnitsHomeomorph g
  have hcomm : (mulG : AdeleRing (𝓞 F) F → AdeleRing (𝓞 F) F) ∘ (adeleProdHomeomorph F).symm =
      (adeleProdHomeomorph F).symm ∘
        Prod.map (gInf * ·) ((gFin : FiniteAdeleRing (𝓞 F) F) * ·) :=
    funext fun ⟨_, _⟩ ↦ Prod.ext rfl (by
      simp only [Function.comp_apply, Prod.map_apply, adeleProdHomeomorph_symm_apply, mulG,
        mulUnitsHomeomorph, gFin, IdeleGroup.coe_toFiniteIdele]; rfl)
  have hmap : (adeleTamagawaMeasure F).map mulG =
      ENNReal.ofReal ((ideleNorm g : ℝ≥0) : ℝ)⁻¹ • adeleTamagawaMeasure F := by
    rw [adeleTamagawaMeasure_def,
      Measure.map_map (g := mulG) (f := (adeleProdHomeomorph F).symm)
        mulG.continuous.measurable (adeleProdHomeomorph F).symm.continuous.measurable,
      hcomm, ← Measure.map_map (g := (adeleProdHomeomorph F).symm)
        (f := Prod.map (gInf * ·) ((gFin : FiniteAdeleRing (𝓞 F) F) * ·))
        (adeleProdHomeomorph F).symm.continuous.measurable (hinf_meas.prodMap hfin_meas),
      ← Measure.map_prod_map _ _ hinf_meas hfin_meas,
      hinf_map, hfin_map, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (mixedEmbedding.norm_nonneg _)), ← mul_inv, hnorm_eq,
      Measure.map_smul _ (adeleProdHomeomorph F).symm.continuous.measurable.aemeasurable]
  have h := mulG.measurableEmbedding.integral_map (μ := adeleTamagawaMeasure F) f
  rw [hmap, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr (NNReal.coe_nonneg _))] at h
  exact h.symm

end TamagawaMeasure

/-! ### Section 4: Standard global additive character -/

section StandardAddChar

private def ratModIntAddChar : AddChar (ℚ ⧸ (1 : Submodule (𝓞 ℚ) ℚ)) Circle :=
  let φ : ℚ →+ Additive Circle :=
    (Real.fourierChar.compAddMonoidHom (Rat.castHom ℝ).toAddMonoidHom).toAddMonoidHom
  AddChar.toAddMonoidHomEquiv.symm <|
    QuotientAddGroup.lift (1 : Submodule (𝓞 ℚ) ℚ).toAddSubgroup φ fun q hq ↦ by
      rw [Submodule.mem_toAddSubgroup, Submodule.mem_one] at hq; obtain ⟨a, rfl⟩ := hq
      have hcast : ((algebraMap (𝓞 ℚ) ℚ a : ℚ) : ℝ) = ((Rat.ringOfIntegersEquiv a : ℤ) : ℝ) := by
        have h1 := Rat.ringOfIntegersEquiv_symm_apply_coe (Rat.ringOfIntegersEquiv a)
        rw [RingEquiv.symm_apply_apply] at h1; change ((a : ℚ) : ℝ) = _; exact_mod_cast h1
      apply Additive.toMul.injective
      change Real.fourierChar ((algebraMap (𝓞 ℚ) ℚ a : ℚ) : ℝ) = 1
      rw [hcast]; ext
      simp only [Real.fourierChar_apply, Circle.coe_one, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_intCast]
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        Complex.exp_int_mul_two_pi_mul_I (Rat.ringOfIntegersEquiv a)

private theorem ratModIntAddChar_mk (q : ℚ) :
    ratModIntAddChar (Submodule.Quotient.mk q) = Real.fourierChar (q : ℝ) := by rfl

/-- The finite-adele standard additive character over `ℚ`. -/
def ratFiniteAddChar : AddChar (FiniteAdeleRing (𝓞 ℚ) ℚ) ℂ :=
  let e := (FiniteAdeleRing.quotientEquivQuotientIntegralAdeles (𝓞 ℚ) ℚ).toAddEquiv.symm
  let qm := (Subalgebra.toSubmodule (FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ)).mkQ.toAddMonoidHom
  Circle.coeHom.compAddChar (ratModIntAddChar.compAddMonoidHom (e.toAddMonoidHom.comp qm))

/-- The finite-adele character over `ℚ` takes values on the unit circle. -/
@[simp, grind =]
theorem norm_ratFiniteAddChar (a : FiniteAdeleRing (𝓞 ℚ) ℚ) : ‖ratFiniteAddChar a‖ = 1 :=
  Circle.norm_coe _

/-- The finite-adele character over `ℚ` is trivial on integral finite adeles. -/
theorem ratFiniteAddChar_eq_one_of_mem_integralAdeles {a : FiniteAdeleRing (𝓞 ℚ) ℚ}
    (ha : a ∈ FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ) : ratFiniteAddChar a = 1 := by
  have hmk : (Subalgebra.toSubmodule (FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ)).mkQ a = 0 :=
    (Submodule.Quotient.mk_eq_zero _).mpr ha
  change ((ratModIntAddChar
    ((FiniteAdeleRing.quotientEquivQuotientIntegralAdeles (𝓞 ℚ) ℚ).symm
      ((Subalgebra.toSubmodule (FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ)).mkQ a)) : Circle) : ℂ) = 1
  rw [hmk, map_zero, AddChar.map_zero_eq_one, Circle.coe_one]

/-- On a diagonal rational `q`, `ratFiniteAddChar` equals `Real.fourierChar (q : ℝ)`. -/
theorem ratFiniteAddChar_algebraMap (q : ℚ) :
    ratFiniteAddChar (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) q) =
      (Real.fourierChar (q : ℝ) : ℂ) := by
  change ((ratModIntAddChar
    ((FiniteAdeleRing.quotientEquivQuotientIntegralAdeles (𝓞 ℚ) ℚ).symm
      (Submodule.Quotient.mk (algebraMap ℚ (FiniteAdeleRing (𝓞 ℚ) ℚ) q))) : Circle) : ℂ) = _
  rw [← FiniteAdeleRing.quotientEquivQuotientIntegralAdeles_mk, LinearEquiv.symm_apply_apply,
    ratModIntAddChar_mk]

/-- The finite-adele character over `ℚ` is locally constant, hence continuous. -/
@[continuity, fun_prop]
theorem continuous_ratFiniteAddChar : Continuous ratFiniteAddChar := by
  refine IsLocallyConstant.continuous ?_
  rw [IsLocallyConstant.iff_eventually_eq]
  intro a
  have hmem : {y : FiniteAdeleRing (𝓞 ℚ) ℚ | y - a ∈ FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ} ∈
      nhds a :=
    (continuous_id.sub continuous_const).continuousAt.preimage_mem_nhds <|
      (FiniteAdeleRing.isOpen_integralAdeles (𝓞 ℚ) ℚ).mem_nhds (by simp)
  filter_upwards [hmem] with y hy
  rw [← add_sub_cancel a y, AddChar.map_add_eq_mul,
    ratFiniteAddChar_eq_one_of_mem_integralAdeles hy, mul_one]

/-- The standard global additive character `ψ_ℚ(a) = exp(-2πi a_∞) * ratFiniteAddChar a_f`. -/
def stdAddCharRat : AddChar (AdeleRing (𝓞 ℚ) ℚ) ℂ where
  toFun a := (Real.fourierChar (-AdeleRing.ratRealComponent a) : ℂ) * ratFiniteAddChar a.2
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    have hfst : AdeleRing.ratRealComponent (a + b) =
        AdeleRing.ratRealComponent a + AdeleRing.ratRealComponent b := map_add _ a b
    have hsnd : (a + b).2 = a.2 + b.2 := rfl
    rw [hfst, hsnd, neg_add, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, Circle.coe_mul]; ring

/-- Definitional formula for `stdAddCharRat`. -/
theorem stdAddCharRat_def (a : AdeleRing (𝓞 ℚ) ℚ) :
    stdAddCharRat a =
      (Real.fourierChar (-AdeleRing.ratRealComponent a) : ℂ) * ratFiniteAddChar a.2 := by rfl

/-- The standard additive character over `ℚ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_stdAddCharRat : Continuous stdAddCharRat := by
  have hreal : Continuous AdeleRing.ratRealComponent := by
    rw [show ⇑AdeleRing.ratRealComponent = fun a : AdeleRing (𝓞 ℚ) ℚ ↦
      InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (a.1 Rat.infinitePlace) from funext AdeleRing.ratRealComponent_apply]
    exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      Rat.isReal_infinitePlace).continuous.comp
        ((continuous_apply Rat.infinitePlace).comp continuous_fst)
  exact (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp hreal.neg)).mul
    (continuous_ratFiniteAddChar.comp continuous_snd)

/-- The standard additive character over `ℚ` has norm `1` everywhere. -/
@[simp, grind =]
theorem norm_stdAddCharRat (a : AdeleRing (𝓞 ℚ) ℚ) : ‖stdAddCharRat a‖ = 1 := by
  rw [stdAddCharRat_def, norm_mul, Circle.norm_coe, norm_ratFiniteAddChar, mul_one]

/-- The standard additive character over `ℚ` is trivial on the diagonal copy of `ℚ`. -/
@[simp, grind =]
theorem stdAddCharRat_algebraMap (q : ℚ) :
    stdAddCharRat (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) q) = 1 := by
  rw [stdAddCharRat_def, AdeleRing.algebraMap_snd_def, ratFiniteAddChar_algebraMap]
  have hreal : AdeleRing.ratRealComponent (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) q) = (q : ℝ) := by
    simp [RingHom.map_rat_algebraMap]
  rw [hreal, ← Circle.coe_mul, ← AddChar.map_add_eq_mul, neg_add_cancel,
    AddChar.map_zero_eq_one, Circle.coe_one]

/-! #### Adelic trace maps -/

variable (F : Type*) [Field F] [NumberField F]

/-- The infinite-adele trace `F_∞ →+ ℚ_∞`. -/
def infiniteAdeleTrace : InfiniteAdeleRing F →+ InfiniteAdeleRing ℚ :=
  (Algebra.trace (InfiniteAdeleRing ℚ) (InfiniteAdeleRing ℚ ⊗[ℚ] F)).toAddMonoidHom.comp
    (infiniteAdeleBaseChangeAlgEquiv ℚ F).symm.toAddMonoidHom

/-- The finite-adele trace `𝔸_F^f →+ 𝔸_ℚ^f`. -/
def finiteAdeleTrace : FiniteAdeleRing (𝓞 F) F →+ FiniteAdeleRing (𝓞 ℚ) ℚ :=
  (Algebra.trace (FiniteAdeleRing (𝓞 ℚ) ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F)).toAddMonoidHom.comp
    (finiteAdeleBaseChangeAlgEquiv ℚ F).symm.toAddMonoidHom

/-- The global adelic trace `𝔸_F →+ 𝔸_ℚ`. -/
def adeleTrace : AdeleRing (𝓞 F) F →+ AdeleRing (𝓞 ℚ) ℚ :=
  (Algebra.trace (AdeleRing (𝓞 ℚ) ℚ) (AdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F)).toAddMonoidHom.comp
    (adeleBaseChangeAlgEquiv ℚ F).symm.toAddMonoidHom

private theorem continuous_trace_comp_symm {A B : Type*} [CommRing A] [CommRing B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalRing A] [Algebra ℚ A] [Algebra A B]
    [TopologicalSpace (A ⊗[ℚ] F)] [IsModuleTopology A (A ⊗[ℚ] F)]
    (e : (A ⊗[ℚ] F) ≃ₐ[A] B) (eTop : (A ⊗[ℚ] F) ≃A[A] B) (he : eTop.toAlgEquiv = e) :
    Continuous ((Algebra.trace A (A ⊗[ℚ] F)).toAddMonoidHom.comp e.symm.toAddMonoidHom) := by
  have hsymm : ⇑eTop.symm = ⇑e.symm := funext fun x ↦ e.injective <| by
    rw [AlgEquiv.apply_symm_apply, ← he]; exact eTop.apply_symm_apply x
  exact (IsModuleTopology.continuous_of_linearMap (Algebra.trace A (A ⊗[ℚ] F))).comp
    (eTop.symm.continuous.congr (congrFun hsymm))

/-- The infinite-adele trace is continuous. -/
@[continuity, fun_prop]
theorem continuous_infiniteAdeleTrace : Continuous (infiniteAdeleTrace F) := by
  let : TopologicalSpace (InfiniteAdeleRing ℚ ⊗[ℚ] F) := moduleTopology (InfiniteAdeleRing ℚ) _
  have : IsModuleTopology (InfiniteAdeleRing ℚ) (InfiniteAdeleRing ℚ ⊗[ℚ] F) := ⟨rfl⟩
  exact continuous_trace_comp_symm F (infiniteAdeleBaseChangeAlgEquiv ℚ F)
    (infiniteAdeleBaseChangeEquiv ℚ F) (infiniteAdeleBaseChangeEquiv_toAlgEquiv ℚ F)

/-- The finite-adele trace is continuous. -/
@[continuity, fun_prop]
theorem continuous_finiteAdeleTrace : Continuous (finiteAdeleTrace F) := by
  let : TopologicalSpace (FiniteAdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F) :=
    moduleTopology (FiniteAdeleRing (𝓞 ℚ) ℚ) _
  have : IsModuleTopology (FiniteAdeleRing (𝓞 ℚ) ℚ) (FiniteAdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F) := ⟨rfl⟩
  exact continuous_trace_comp_symm F (finiteAdeleBaseChangeAlgEquiv ℚ F)
    (finiteAdeleBaseChangeEquiv ℚ F) (finiteAdeleBaseChangeEquiv_toAlgEquiv ℚ F)

/-- The global adelic trace is continuous. -/
@[continuity, fun_prop]
theorem continuous_adeleTrace : Continuous (adeleTrace F) := by
  let : TopologicalSpace (AdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F) := moduleTopology (AdeleRing (𝓞 ℚ) ℚ) _
  have : IsModuleTopology (AdeleRing (𝓞 ℚ) ℚ) (AdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F) := ⟨rfl⟩
  exact continuous_trace_comp_symm F (adeleBaseChangeAlgEquiv ℚ F)
    (adeleBaseChangeEquiv ℚ F) (adeleBaseChangeEquiv_toAlgEquiv ℚ F)

/-- On the diagonal copy of `F`, `adeleTrace F` agrees with the field trace `Algebra.trace ℚ F`. -/
@[simp, grind =]
theorem adeleTrace_algebraMap (x : F) :
    adeleTrace F (algebraMap F (AdeleRing (𝓞 F) F) x) =
      algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) (Algebra.trace ℚ F x) := by
  change Algebra.trace (AdeleRing (𝓞 ℚ) ℚ) (AdeleRing (𝓞 ℚ) ℚ ⊗[ℚ] F)
      ((adeleBaseChangeAlgEquiv ℚ F).symm (algebraMap F (AdeleRing (𝓞 F) F) x)) = _
  rw [adeleBaseChangeAlgEquiv_symm_algebraMap, TauCeti.Algebra.trace_baseChange_tmul]

private theorem trace_tmul_eq {K L A : Type*} [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] [CommRing A] [Algebra K A] (a : A) (x : L) :
    Algebra.trace A (A ⊗[K] L) (a ⊗ₜ[K] x) = a * algebraMap K A (Algebra.trace K L x) := by
  have h : a ⊗ₜ[K] x = a • ((1 : A) ⊗ₜ[K] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  rw [h, map_smul, TauCeti.Algebra.trace_baseChange_tmul, smul_eq_mul]

/-- The infinite component of `adeleTrace F a` is `infiniteAdeleTrace F a.1`. -/
@[simp, grind =]
theorem adeleTrace_fst (a : AdeleRing (𝓞 F) F) :
    (adeleTrace F a).1 = infiniteAdeleTrace F a.1 := by
  obtain ⟨t, rfl⟩ := (adeleBaseChangeAlgEquiv ℚ F).surjective a
  induction t using TensorProduct.inductionOn with
  | tmul c x =>
    have hL : adeleTrace F (adeleBaseChangeAlgEquiv ℚ F (c ⊗ₜ[ℚ] x)) =
        c * algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) (Algebra.trace ℚ F x) := by
      change Algebra.trace (AdeleRing (𝓞 ℚ) ℚ) _
        ((adeleBaseChangeAlgEquiv ℚ F).symm (adeleBaseChangeAlgEquiv ℚ F (c ⊗ₜ[ℚ] x))) = _
      rw [AlgEquiv.symm_apply_apply, trace_tmul_eq]
    have h1 : (adeleBaseChangeAlgEquiv ℚ F (c ⊗ₜ[ℚ] x)).1 =
        infiniteAdeleBaseChangeAlgEquiv ℚ F (c.1 ⊗ₜ[ℚ] x) := by
      rw [← AlgEquiv.coe_toAlgHom, adeleBaseChangeAlgEquiv_toAlgHom, adeleBaseChangeHom_fst,
        ← infiniteAdeleBaseChangeAlgEquiv_toAlgHom, AlgEquiv.coe_toAlgHom]; rfl
    rw [hL, h1]
    change c.1 * (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) (Algebra.trace ℚ F x)).1 =
      Algebra.trace (InfiniteAdeleRing ℚ) _
        ((infiniteAdeleBaseChangeAlgEquiv ℚ F).symm
          (infiniteAdeleBaseChangeAlgEquiv ℚ F (c.1 ⊗ₜ[ℚ] x)))
    rw [AlgEquiv.symm_apply_apply, trace_tmul_eq, AdeleRing.algebraMap_fst_def]
  | add t u ht hu =>
    have hf1 (x y : AdeleRing (𝓞 F) F) : (x + y).1 = x.1 + y.1 := rfl
    have hf2 (x y : AdeleRing (𝓞 ℚ) ℚ) : (x + y).1 = x.1 + y.1 := rfl
    rw [map_add, map_add, hf2, hf1, map_add, ht, hu]

/-- The finite component of `adeleTrace F a` is `finiteAdeleTrace F a.2`. -/
@[simp, grind =]
theorem adeleTrace_snd (a : AdeleRing (𝓞 F) F) :
    (adeleTrace F a).2 = finiteAdeleTrace F a.2 := by
  obtain ⟨t, rfl⟩ := (adeleBaseChangeAlgEquiv ℚ F).surjective a
  induction t using TensorProduct.inductionOn with
  | tmul c x =>
    have hL : adeleTrace F (adeleBaseChangeAlgEquiv ℚ F (c ⊗ₜ[ℚ] x)) =
        c * algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) (Algebra.trace ℚ F x) := by
      change Algebra.trace (AdeleRing (𝓞 ℚ) ℚ) _
        ((adeleBaseChangeAlgEquiv ℚ F).symm (adeleBaseChangeAlgEquiv ℚ F (c ⊗ₜ[ℚ] x))) = _
      rw [AlgEquiv.symm_apply_apply, trace_tmul_eq]
    have h2 : (adeleBaseChangeAlgEquiv ℚ F (c ⊗ₜ[ℚ] x)).2 =
        finiteAdeleBaseChangeAlgEquiv ℚ F (c.2 ⊗ₜ[ℚ] x) := by
      rw [← AlgEquiv.coe_toAlgHom, adeleBaseChangeAlgEquiv_toAlgHom, adeleBaseChangeHom_snd,
        ← finiteAdeleBaseChangeAlgEquiv_toAlgHom, AlgEquiv.coe_toAlgHom]; rfl
    rw [hL, h2]
    change c.2 * (algebraMap ℚ (AdeleRing (𝓞 ℚ) ℚ) (Algebra.trace ℚ F x)).2 =
      Algebra.trace (FiniteAdeleRing (𝓞 ℚ) ℚ) _
        ((finiteAdeleBaseChangeAlgEquiv ℚ F).symm
          (finiteAdeleBaseChangeAlgEquiv ℚ F (c.2 ⊗ₜ[ℚ] x)))
    rw [AlgEquiv.symm_apply_apply, trace_tmul_eq, AdeleRing.algebraMap_snd_def]
  | add t u ht hu =>
    have hs1 (x y : AdeleRing (𝓞 F) F) : (x + y).2 = x.2 + y.2 := rfl
    have hs2 (x y : AdeleRing (𝓞 ℚ) ℚ) : (x + y).2 = x.2 + y.2 := rfl
    rw [map_add, map_add, hs2, hs1, map_add, ht, hu]

private theorem finiteAdeleTrace_mem_integralAdeles_gen {K L : Type*} [Field K] [NumberField K]
    [Field L] [NumberField L] [Algebra K L] {a : FiniteAdeleRing (𝓞 L) L}
    (ha : a ∈ FiniteAdeleRing.integralAdeles (𝓞 L) L) :
    Algebra.trace (FiniteAdeleRing (𝓞 K) K) (FiniteAdeleRing (𝓞 K) K ⊗[K] L)
        ((finiteAdeleBaseChangeAlgEquiv K L).symm a) ∈ FiniteAdeleRing.integralAdeles (𝓞 K) K := by
  rw [FiniteAdeleRing.mem_integralAdeles]; intro p
  have happly : ∀ b : FiniteAdeleRing (𝓞 L) L,
      Algebra.trace (FiniteAdeleRing (𝓞 K) K) (FiniteAdeleRing (𝓞 K) K ⊗[K] L)
          ((finiteAdeleBaseChangeAlgEquiv K L).symm b) p =
        Algebra.trace (p.adicCompletion K) (p.adicCompletion K ⊗[K] L)
          ((p.adicCompletionSemilocalEquiv K (𝓞 L) L).symm fun w ↦ b w.val) := by
    intro b; obtain ⟨t, rfl⟩ := (finiteAdeleBaseChangeAlgEquiv K L).surjective b
    induction t using TensorProduct.inductionOn with
    | tmul c x =>
      have hsemi : (p.adicCompletionSemilocalEquiv K (𝓞 L) L).symm
          (fun w ↦ finiteAdeleBaseChangeAlgEquiv K L (c ⊗ₜ[K] x) w.val) = c p ⊗ₜ[K] x := by
        apply (p.adicCompletionSemilocalEquiv K (𝓞 L) L).injective
        rw [AlgEquiv.apply_symm_apply]; funext w
        rw [← AlgEquiv.coe_toAlgHom, finiteAdeleBaseChangeAlgEquiv_toAlgHom,
          finiteAdeleBaseChangeHom_apply K L (c ⊗ₜ[K] x) p w]; simp
      rw [AlgEquiv.symm_apply_apply, trace_tmul_eq, hsemi, FiniteAdeleRing.mul_apply,
        trace_tmul_eq]; rfl
    | add t u ht hu =>
      rw [map_add, map_add, map_add, FiniteAdeleRing.add_apply, ht, hu, ← map_add, ← map_add]
      rfl
  rw [happly a]
  have haw : ∀ w : {w : HeightOneSpectrum (𝓞 L) // w.asIdeal.LiesOver p.asIdeal},
      a w.val ∈ w.val.adicCompletionIntegers L :=
        fun w ↦ FiniteAdeleRing.mem_integralAdeles.mp ha w.val
  obtain ⟨ζ, hζ⟩ := (p.adicCompletionIntegersSemilocalEquiv K (𝓞 L) L).surjective
    fun w ↦ ⟨a w.val, haw w⟩
  have hfield : (p.adicCompletionSemilocalEquiv K (𝓞 L) L).symm (fun w ↦ a w.val) =
      p.adicCompletionIntegersSemilocalToField K (𝓞 L) L ζ := by
    apply (p.adicCompletionSemilocalEquiv K (𝓞 L) L).injective
    rw [AlgEquiv.apply_symm_apply, p.adicCompletionIntegersSemilocalEquiv_fieldCompatibility, hζ]
  rw [hfield]; clear hζ hfield
  induction ζ using TensorProduct.inductionOn with
  | tmul r y =>
    have htr := p.trace_adicCompletionIntegersSemilocalToField_tmul_mul
      (K := K) (B := 𝓞 L) (L := L) r y 1
    simp only [mul_one] at htr
    have hone : (1 : p.adicCompletion K) ⊗ₜ[K] (1 : L) = 1 := rfl
    rw [hone, mul_one] at htr; rw [htr]
    have hy_int : IsIntegral (𝓞 K) (algebraMap (𝓞 L) L y) :=
      IsIntegral.tower_top (RingOfIntegers.isIntegral_coe y)
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp
      (Algebra.isIntegral_trace (L := K) hy_int)
    exact mul_mem r.property (by rw [← hn]; exact p.coe_mem_adicCompletionIntegers n)
  | add ζ₁ ζ₂ h₁ h₂ => rw [map_add, map_add]; exact add_mem h₁ h₂

/-- The finite-adele trace carries integral finite adeles of `F` into integral finite adeles
of `ℚ`. -/
theorem finiteAdeleTrace_mem_integralAdeles {a : FiniteAdeleRing (𝓞 F) F}
    (ha : a ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) :
    finiteAdeleTrace F a ∈ FiniteAdeleRing.integralAdeles (𝓞 ℚ) ℚ :=
  finiteAdeleTrace_mem_integralAdeles_gen ha

/-! #### Standard additive character on `AdeleRing (𝓞 F) F` and its components -/

/-- The archimedean component of the standard global additive character of `F`. -/
def archStdAddChar : AddChar (InfiniteAdeleRing F) ℂ :=
  let ratArch : AddChar (InfiniteAdeleRing ℚ) ℂ :=
    { toFun z := (Real.fourierChar (-AdeleRing.ratRealComponent (z, 0)) : ℂ)
      map_zero_eq_one' := by
        have hz : ((0 : InfiniteAdeleRing ℚ), (0 : FiniteAdeleRing (𝓞 ℚ) ℚ)) =
            (0 : AdeleRing (𝓞 ℚ) ℚ) := rfl
        rw [hz, map_zero, neg_zero, AddChar.map_zero_eq_one, Circle.coe_one]
      map_add_eq_mul' x y := by
        have h : ((x + y, (0 : FiniteAdeleRing (𝓞 ℚ) ℚ)) : AdeleRing (𝓞 ℚ) ℚ) =
            (x, 0) + (y, 0) := Prod.ext rfl (add_zero 0).symm
        rw [h, map_add, neg_add, AddChar.map_add_eq_mul, Circle.coe_mul] }
  ratArch.compAddMonoidHom (infiniteAdeleTrace F)

/-- The finite-adele component of the standard global additive character of `F`. -/
def finiteStdAddChar : AddChar (FiniteAdeleRing (𝓞 F) F) ℂ :=
  ratFiniteAddChar.compAddMonoidHom (finiteAdeleTrace F)

/-- The standard global additive character `ψ_F = ψ_ℚ ∘ Tr_{𝔸_F/𝔸_ℚ}`. -/
def stdAddChar : AddChar (AdeleRing (𝓞 F) F) ℂ :=
  stdAddCharRat.compAddMonoidHom (adeleTrace F)

/-- Definitional formula for `stdAddChar`. -/
theorem stdAddChar_def (a : AdeleRing (𝓞 F) F) :
    stdAddChar F a = stdAddCharRat (adeleTrace F a) := by rfl

/-- `stdAddChar F` factors into its archimedean and finite components. -/
theorem stdAddChar_apply_eq_mul (a : AdeleRing (𝓞 F) F) :
    stdAddChar F a = archStdAddChar F a.1 * finiteStdAddChar F a.2 := by
  rw [stdAddChar_def, stdAddCharRat_def, adeleTrace_snd]; congr 1
  change (Real.fourierChar (-AdeleRing.ratRealComponent (adeleTrace F a)) : ℂ) =
    (Real.fourierChar (-AdeleRing.ratRealComponent (infiniteAdeleTrace F a.1, 0)) : ℂ)
  rw [AdeleRing.ratRealComponent_apply, AdeleRing.ratRealComponent_apply, adeleTrace_fst]

/-- The archimedean standard additive character is continuous. -/
@[continuity, fun_prop]
theorem continuous_archStdAddChar : Continuous (archStdAddChar F) := by
  have hreal : Continuous fun z : InfiniteAdeleRing ℚ ↦ AdeleRing.ratRealComponent (z, 0) := by
    rw [show (fun z : InfiniteAdeleRing ℚ ↦ AdeleRing.ratRealComponent (z, 0)) = fun z ↦
      InfinitePlace.Completion.extensionEmbeddingOfIsReal Rat.isReal_infinitePlace
        (z Rat.infinitePlace) from funext fun z ↦ AdeleRing.ratRealComponent_apply (z, 0)]
    exact (InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal
      Rat.isReal_infinitePlace).continuous.comp (continuous_apply Rat.infinitePlace)
  exact (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp hreal.neg)).comp
    (continuous_infiniteAdeleTrace F)

/-- The finite-adele standard additive character is continuous. -/
@[continuity, fun_prop]
theorem continuous_finiteStdAddChar : Continuous (finiteStdAddChar F) :=
  continuous_ratFiniteAddChar.comp (continuous_finiteAdeleTrace F)

/-- The global standard additive character is continuous. -/
@[continuity, fun_prop]
theorem continuous_stdAddChar : Continuous (stdAddChar F) :=
  continuous_stdAddCharRat.comp (continuous_adeleTrace F)

/-- The archimedean standard additive character has norm `1`. -/
@[simp, grind =]
theorem norm_archStdAddChar (z : InfiniteAdeleRing F) : ‖archStdAddChar F z‖ = 1 :=
  Circle.norm_coe _

/-- The finite-adele standard additive character has norm `1`. -/
@[simp, grind =]
theorem norm_finiteStdAddChar (a : FiniteAdeleRing (𝓞 F) F) : ‖finiteStdAddChar F a‖ = 1 :=
  norm_ratFiniteAddChar _

/-- The global standard additive character has norm `1`. -/
@[simp, grind =]
theorem norm_stdAddChar (a : AdeleRing (𝓞 F) F) : ‖stdAddChar F a‖ = 1 := norm_stdAddCharRat _

/-- The global standard additive character is trivial on the diagonal copy of `F`. -/
@[simp, grind =]
theorem stdAddChar_algebraMap (x : F) :
    stdAddChar F (algebraMap F (AdeleRing (𝓞 F) F) x) = 1 := by
  rw [stdAddChar_def, adeleTrace_algebraMap, stdAddCharRat_algebraMap]

/-- The finite-adele standard additive character is trivial on integral finite adeles. -/
theorem finiteStdAddChar_eq_one_of_mem_integralAdeles {a : FiniteAdeleRing (𝓞 F) F}
    (ha : a ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F) : finiteStdAddChar F a = 1 :=
  ratFiniteAddChar_eq_one_of_mem_integralAdeles (finiteAdeleTrace_mem_integralAdeles F ha)

/-- The local additive character `ψ_v : F_v → ℂ` at a finite place `v`. -/
def localPlaceAddChar (v : HeightOneSpectrum (𝓞 F)) : AddChar (v.adicCompletion F) ℂ :=
  (finiteStdAddChar F).compAddMonoidHom (FiniteAdeleRing.single F v).toLinearMap.toAddMonoidHom

/-- Definitional formula for `localPlaceAddChar`. -/
theorem localPlaceAddChar_def (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    localPlaceAddChar F v x = finiteStdAddChar F (FiniteAdeleRing.single F v x) := by rfl

/-- The local additive character at `v` is continuous. -/
@[continuity, fun_prop]
theorem continuous_localPlaceAddChar (v : HeightOneSpectrum (𝓞 F)) :
    Continuous (localPlaceAddChar F v) :=
  (continuous_finiteStdAddChar F).comp (FiniteAdeleRing.single F v).continuous

/-- The local additive character at `v` has norm `1`. -/
@[simp, grind =]
theorem norm_localPlaceAddChar (v : HeightOneSpectrum (𝓞 F)) (x : v.adicCompletion F) :
    ‖localPlaceAddChar F v x‖ = 1 := norm_finiteStdAddChar F _

/-- The local additive character at `v` is trivial on `𝒪_v`. -/
theorem localPlaceAddChar_eq_one_of_mem_adicCompletionIntegers (v : HeightOneSpectrum (𝓞 F))
    {x : v.adicCompletion F} (hx : x ∈ v.adicCompletionIntegers F) :
    localPlaceAddChar F v x = 1 := by
  rw [localPlaceAddChar_def]
  exact finiteStdAddChar_eq_one_of_mem_integralAdeles F
    (FiniteAdeleRing.mem_integralAdeles.mpr
      ((FiniteAdeleRing.single_mem_integralAdeles_iff v).mpr hx))

/-- **Placewise factorization of `finiteStdAddChar`**: the finite-adele character is the finite
product of the local additive characters over all finite places. -/
theorem finiteStdAddChar_eq_finprod_localPlaceAddChar (a : FiniteAdeleRing (𝓞 F) F) :
    finiteStdAddChar F a =
      ∏ᶠ v : HeightOneSpectrum (𝓞 F), localPlaceAddChar F v (a v) := by
  let S : Finset (HeightOneSpectrum (𝓞 F)) := (FiniteAdeleRing.finite_valued_one_lt a).toFinset
  have hnotin {v : HeightOneSpectrum (𝓞 F)} (hv : v ∉ S) : a v ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    by_contra hlt; push Not at hlt
    exact hv ((FiniteAdeleRing.finite_valued_one_lt a).mem_toFinset.mpr hlt)
  let aS : FiniteAdeleRing (𝓞 F) F := ∑ v ∈ S, FiniteAdeleRing.single F v (a v)
  have hsub_int : a - aS ∈ FiniteAdeleRing.integralAdeles (𝓞 F) F := by
    rw [FiniteAdeleRing.mem_integralAdeles]
    intro v
    have hcoord : aS v = if v ∈ S then a v else 0 := by
      have hsum : aS v = ∑ w ∈ S, FiniteAdeleRing.single F w (a w) v := by
        simpa only [aS, FiniteAdeleRing.proj_apply] using
          map_sum (FiniteAdeleRing.proj F v) (fun w ↦ FiniteAdeleRing.single F w (a w)) S
      rw [hsum]
      split_ifs with hv
      · rw [Finset.sum_eq_single v
          (fun w _ hw ↦ FiniteAdeleRing.single_apply_of_ne hw.symm _)
          (fun h ↦ (h hv).elim), FiniteAdeleRing.single_apply_self]
      · exact Finset.sum_eq_zero fun w hw ↦
          FiniteAdeleRing.single_apply_of_ne (ne_of_mem_of_not_mem hw hv).symm _
    change a v - aS v ∈ v.adicCompletionIntegers F
    rw [hcoord]; split_ifs with hv
    · rw [sub_self]; exact zero_mem _
    · rw [sub_zero]; exact hnotin hv
  have hmap_sum : ∀ T : Finset (HeightOneSpectrum (𝓞 F)),
      finiteStdAddChar F (∑ v ∈ T, FiniteAdeleRing.single F v (a v)) =
        ∏ v ∈ T, localPlaceAddChar F v (a v) := fun T ↦ by
    induction T using Finset.induction_on with
    | empty => simp
    | @insert v T hv ih =>
      rw [Finset.sum_insert hv, AddChar.map_add_eq_mul, Finset.prod_insert hv, ih,
        localPlaceAddChar_def]
  calc finiteStdAddChar F a
      = finiteStdAddChar F (aS + (a - aS)) := by rw [add_sub_cancel]
    _ = finiteStdAddChar F aS * finiteStdAddChar F (a - aS) := AddChar.map_add_eq_mul _ _ _
    _ = ∏ v ∈ S, localPlaceAddChar F v (a v) := by
        rw [finiteStdAddChar_eq_one_of_mem_integralAdeles F hsub_int, mul_one, hmap_sum]
    _ = ∏ᶠ v : HeightOneSpectrum (𝓞 F), localPlaceAddChar F v (a v) := by
        symm; rw [finprod_eq_prod_of_mulSupport_subset _ (s := S)]
        intro v hv; by_contra hnv
        rw [Function.mem_mulSupport,
          localPlaceAddChar_eq_one_of_mem_adicCompletionIntegers F v (hnotin hnv)] at hv
        exact hv rfl

end StandardAddChar

/-! ### Section 5: Global adelic Fourier transform -/

section AdelicFourierTransform

variable (F : Type*) [Field F] [NumberField F]
  [MeasurableSpace (InfiniteAdeleRing F)]
  [MeasurableSpace (FiniteAdeleRing (𝓞 F) F)] [BorelSpace (FiniteAdeleRing (𝓞 F) F)]
  [MeasurableSpace (AdeleRing (𝓞 F) F)]

/-- The global adelic Fourier transform of `f : 𝔸_F → ℂ` with respect to `stdAddChar F` and
`adeleTamagawaMeasure F`. -/
def adelicFourier (f : AdeleRing (𝓞 F) F → ℂ) (x : AdeleRing (𝓞 F) F) : ℂ :=
  ∫ y, f y * stdAddChar F (x * y) ∂(adeleTamagawaMeasure F)

/-- Definitional formula for `adelicFourier`. -/
theorem adelicFourier_def (f : AdeleRing (𝓞 F) F → ℂ) (x : AdeleRing (𝓞 F) F) :
    adelicFourier F f x = ∫ y, f y * stdAddChar F (x * y) ∂(adeleTamagawaMeasure F) := by rfl

/-- The adelic Fourier transform of the zero function is `0`. -/
@[simp, grind =]
theorem adelicFourier_zero (x : AdeleRing (𝓞 F) F) : adelicFourier F 0 x = 0 := by
  simp [adelicFourier_def]

/-- The adelic Fourier transform is additive on integrable functions. -/
theorem adelicFourier_add [BorelSpace (AdeleRing (𝓞 F) F)] {f g : AdeleRing (𝓞 F) F → ℂ}
    (hf : Integrable f (adeleTamagawaMeasure F)) (hg : Integrable g (adeleTamagawaMeasure F))
    (x : AdeleRing (𝓞 F) F) :
    adelicFourier F (f + g) x = adelicFourier F f x + adelicFourier F g x := by
  have hchar_meas : AEStronglyMeasurable (fun y ↦ stdAddChar F (x * y))
      (adeleTamagawaMeasure F) :=
    ((continuous_stdAddChar F).comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  have hmul {h : AdeleRing (𝓞 F) F → ℂ} (hh : Integrable h (adeleTamagawaMeasure F)) :
      Integrable (fun y ↦ h y * stdAddChar F (x * y)) (adeleTamagawaMeasure F) := by
    simpa only [mul_comm] using
      hh.bdd_mul hchar_meas (Filter.Eventually.of_forall fun y ↦ by rw [norm_stdAddChar])
  simp only [adelicFourier_def, Pi.add_apply, add_mul]
  exact integral_add (hmul hf) (hmul hg)

/-- The adelic Fourier transform is homogeneous with respect to complex scalar multiplication. -/
@[simp, grind =]
theorem adelicFourier_smul (c : ℂ) (f : AdeleRing (𝓞 F) F → ℂ) (x : AdeleRing (𝓞 F) F) :
    adelicFourier F (c • f) x = c * adelicFourier F f x := by
  simp only [adelicFourier_def, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

/-- Evaluating the adelic Fourier transform at `0` recovers the global Tamagawa integral. -/
@[simp, grind =]
theorem adelicFourier_eval_zero (f : AdeleRing (𝓞 F) F → ℂ) :
    adelicFourier F f 0 = ∫ y, f y ∂(adeleTamagawaMeasure F) := by
  simp [adelicFourier_def]

/-- **Idelic scaling of the adelic Fourier transform**: dilating the argument by an idele `g`
divides the Fourier transform by `ideleNorm g` and dilates the frequency by `g⁻¹`. -/
theorem adelicFourier_mulTranslate [BorelSpace (InfiniteAdeleRing F)]
    [BorelSpace (AdeleRing (𝓞 F) F)] (g : IdeleGroup (𝓞 F) F)
    (f : AdeleRing (𝓞 F) F → ℂ) (x : AdeleRing (𝓞 F) F) :
    adelicFourier F (fun y ↦ f ((g : AdeleRing (𝓞 F) F) * y)) x =
      ((ideleNorm g : ℝ≥0) : ℝ)⁻¹ •
        adelicFourier F f (((g⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) * x) := by
  rw [adelicFourier_def, adelicFourier_def]
  let hfun : AdeleRing (𝓞 F) F → ℂ :=
    fun z ↦ f z * stdAddChar F ((((g⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) * x) * z)
  have hrew (y : AdeleRing (𝓞 F) F) :
      f ((g : AdeleRing (𝓞 F) F) * y) * stdAddChar F (x * y) =
        hfun ((g : AdeleRing (𝓞 F) F) * y) := by
    dsimp only [hfun]; congr 2
    calc x * y = 1 * (x * y) := (one_mul _).symm
      _ = (((g⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) * (g : AdeleRing (𝓞 F) F)) *
            (x * y) := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
      _ = (((g⁻¹ : IdeleGroup (𝓞 F) F) : AdeleRing (𝓞 F) F) * x) *
            ((g : AdeleRing (𝓞 F) F) * y) := by ring
  simp_rw [hrew]; exact integral_adeleTamagawa_comp_mul_left F g hfun

/-- **Infinite-times-finite factorization of the adelic Fourier transform**: the Fourier
transform of a product function splits into `2^{r₂} |D_F|^{-1/2}` times the product of the
archimedean and finite-adele Fourier integrals. -/
theorem adelicFourier_prod_mul [BorelSpace (InfiniteAdeleRing F)]
    [BorelSpace (AdeleRing (𝓞 F) F)] (fInf : mixedEmbedding.mixedSpace F → ℂ)
    (fFin : FiniteAdeleRing (𝓞 F) F → ℂ) (x : AdeleRing (𝓞 F) F) :
    adelicFourier F
        (fun a ↦ fInf (InfiniteAdeleRing.homeomorphMixedSpace F a.1) * fFin a.2) x =
      (((2 : ℝ) ^ nrComplexPlaces F * (Real.sqrt |(discr F : ℝ)|)⁻¹ : ℝ) : ℂ) *
        (∫ u : mixedEmbedding.mixedSpace F,
          fInf u * archStdAddChar F (x.1 * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u)) *
        (∫ y, fFin y * finiteStdAddChar F (x.2 * y) ∂(normalizedFiniteAddHaar F)) := by
  rw [adelicFourier_def]
  have hfun (a : AdeleRing (𝓞 F) F) :
      fInf (InfiniteAdeleRing.homeomorphMixedSpace F a.1) * fFin a.2 * stdAddChar F (x * a) =
        (fun u ↦ fInf u *
          archStdAddChar F (x.1 * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u))
          (InfiniteAdeleRing.homeomorphMixedSpace F a.1) *
        (fFin a.2 * finiteStdAddChar F (x.2 * a.2)) := by
    dsimp only; rw [stdAddChar_apply_eq_mul, Homeomorph.symm_apply_apply]
    change fInf _ * fFin a.2 * (archStdAddChar F (x.1 * a.1) * finiteStdAddChar F (x.2 * a.2)) = _
    ring
  simp_rw [hfun]
  exact integral_adeleTamagawa_prod_mul F
    (fun u ↦ fInf u * archStdAddChar F (x.1 * (InfiniteAdeleRing.homeomorphMixedSpace F).symm u))
    (fun y ↦ fFin y * finiteStdAddChar F (x.2 * y))

end AdelicFourierTransform

end TauCeti.GlobalNumberFields
