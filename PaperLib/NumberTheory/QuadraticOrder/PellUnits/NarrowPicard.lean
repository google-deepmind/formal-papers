module

public import Mathlib.NumberTheory.NumberField.QuadraticField.Basic
public import TauCeti.NumberTheory.Multiquadratic.FundamentalDiscriminant.Character
public import TauCeti.NumberTheory.NumberField.Global.Orders.ClassNumber
public import TauCeti.NumberTheory.NumberField.Global.Orders.IntAddMulOrder
public import TauCeti.NumberTheory.QuadraticOrder.Field

import PaperLib.NumberTheory.QuadraticOrder.PellUnits.OrderUnits
import TauCeti.NumberTheory.Multiquadratic.Quadratic.Discriminant
import TauCeti.NumberTheory.NumberField.Global.Orders.NarrowPic.Kernel
import TauCeti.NumberTheory.NumberField.Global.Orders.NarrowPic.RayClass
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.NarrowPic
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.NumberField.InfinitePlace.Basic
import TauCeti.NumberTheory.NumberField.Quadratic.Conjugation.NarrowClassGroup
import TauCeti.NumberTheory.NumberField.Quadratic.Norm
import TauCeti.RingTheory.Localization.FiniteFree

/-!
# Negative-Norm Units, Narrow-to-Wide Picard Dichotomy, and Quadratic Unit Index Finiteness

This module defines `TauCeti.GlobalNumberFields.NumberFieldOrder.HasNegOneNormUnit` for orders in
number fields, establishes the narrow-to-wide Picard group dichotomy for orders in quadratic number
fields, proves overorder relative unit-index parity and same-field separation witnesses in `ℚ(√5)`,
and establishes finiteness and conductor-totient divisibility of the quadratic unit index
`[(𝓞 K)ˣ : O_fˣ]`.

## Main declarations

* `TauCeti.GlobalNumberFields.NumberFieldOrder.HasNegOneNormUnit`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.coe_norm_toSubalgebra`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.norm_rat_unit_eq_one_or_neg_one`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.hasNegOneNormUnit_iff_norm_int`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.unitsToRingOfIntegers`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.hasNegOneNormUnit_congr`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.not_hasNegOneNormUnit_of_isTotallyComplex`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.narrowToPic_bijective_of_isTotallyComplex`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.HasNegOneNormUnit.mono`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.two_dvd_relIndex_units_of_hasNegOneNormUnit`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.hasNegOneNormUnit_iff_of_odd_relIndex_units`:
  negative-norm units in general number-field orders and overorder unit-index parity.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.narrowToPicMulEquivOfDiscrNeg`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.card_narrowPic_eq_card_pic_of_discr_lt_zero`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.card_ker_narrowToPic_le_two`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.ker_narrowToPic_eq_bot_iff_hasNegOneNormUnit`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.narrowToPic_bijective_iff_hasNegOneNormUnit`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.narrowToPicMulEquivOfHasNegOneNormUnit`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.card_ker_narrowToPic_of_discr_pos`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.card_narrowPic_eq_card_pic_iff_hasNegOneNormUnit`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.card_narrowPic_eq_two_mul_card_pic`:
  narrow-to-wide Picard group dichotomy for orders in quadratic number fields.
* `TauCeti.QuadraticOrder.hasNegOneNormUnit_numberFieldOrder_five`,
  `TauCeti.QuadraticOrder.not_hasNegOneNormUnit_numberFieldOrder_fortyFive`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.exists_hasNegOneNormUnit_and_not_same_field`:
  positive and negative witnesses separating `ℤ[(1 + √5) / 2]` and `ℤ + 3 ℤ[(1 + √5) / 2]`.
* `TauCeti.GlobalNumberFields.NumberFieldOrder.finiteIndex_units`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.finiteIndex_units_intAddMulOrder`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.card_classGroup_dvd_card_pic_intAddMulOrder`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.unitIndex_intAddMulOrder_dvd_quotient_div_totient`,
  `TauCeti.GlobalNumberFields.NumberFieldOrder.unitIndex_intAddMulOrder_dvd_prod`:
  finiteness and conductor-totient divisibility of the quadratic unit index.

## References

* Malik Amir, Yang-Hui He, Kyu-Hwan Lee, Thomas Oliver, Eldar Sultanow, *Machine Learning Class
  Numbers of Real Quadratic Fields*, arXiv:2209.09283 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open NumberField
open scoped nonZeroDivisors
open TauCeti.Multiquadratic (fundamentalDiscriminantChar)

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

section GeneralOrder

variable {K : Type*} [Field K] [NumberField K]

/-- An order `O` in a number field `K` has a unit of negative norm if there exists `ε ∈ Oˣ` whose
field norm `N_{K/ℚ}(ε)` equals `-1`. -/
def HasNegOneNormUnit (O : NumberFieldOrder K) : Prop :=
  ∃ ε : O.toSubalgebraˣ, Algebra.norm ℚ ((ε : O.toSubalgebra) : K) = -1

/-- Definitional characterization of `O.HasNegOneNormUnit`. -/
@[simp, grind =]
lemma hasNegOneNormUnit_iff (O : NumberFieldOrder K) :
    O.HasNegOneNormUnit ↔ ∃ ε : O.toSubalgebraˣ, Algebra.norm ℚ ((ε : O.toSubalgebra) : K) = -1 :=
  Iff.rfl

/-- The rational field norm on `O` equals the cast of `Algebra.norm ℤ` on `O.toSubalgebra`. -/
theorem coe_norm_toSubalgebra (O : NumberFieldOrder K) (x : O.toSubalgebra) :
    Algebra.norm ℚ (x : K) = (Algebra.norm ℤ x : ℚ) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid O.toSubalgebra ℤ⁰) K :=
    (IsFractionRing.isLocalization_algebraMapSubmonoid_iff ℤ K).mpr inferInstance
  exact (Algebra.norm_localization ℤ ℤ⁰ (Rₘ := ℚ) (Sₘ := K) x).trans (eq_intCast _ _)

private lemma norm_int_unit_eq_one_or_neg_one (O : NumberFieldOrder K) (ε : O.toSubalgebraˣ) :
    Algebra.norm ℤ (ε : O.toSubalgebra) = 1 ∨ Algebra.norm ℤ (ε : O.toSubalgebra) = -1 :=
  Int.isUnit_iff.mp (ε.isUnit.map (Algebra.norm ℤ : O.toSubalgebra →* ℤ))

/-- Every unit of an order `O` has rational field norm `1` or `-1`. -/
theorem norm_rat_unit_eq_one_or_neg_one (O : NumberFieldOrder K) (ε : O.toSubalgebraˣ) :
    Algebra.norm ℚ ((ε : O.toSubalgebra) : K) = 1 ∨
      Algebra.norm ℚ ((ε : O.toSubalgebra) : K) = -1 := by
  rw [O.coe_norm_toSubalgebra]
  rcases norm_int_unit_eq_one_or_neg_one O ε with h | h <;> simp [h]

/-- `O.HasNegOneNormUnit` holds iff some `ε ∈ O.toSubalgebraˣ` has `Algebra.norm ℤ ε = -1`. -/
theorem hasNegOneNormUnit_iff_norm_int (O : NumberFieldOrder K) :
    O.HasNegOneNormUnit ↔ ∃ ε : O.toSubalgebraˣ, Algebra.norm ℤ (ε : O.toSubalgebra) = -1 := by
  rw [hasNegOneNormUnit_iff]
  refine exists_congr fun ε ↦ ?_
  rw [O.coe_norm_toSubalgebra]; exact_mod_cast Iff.rfl

/-- Canonical embedding of `O.toSubalgebraˣ` into `(𝓞 K)ˣ`. -/
noncomputable def unitsToRingOfIntegers (O : NumberFieldOrder K) : O.toSubalgebraˣ →* (𝓞 K)ˣ :=
  (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).comp
    (Units.mapEquiv O.toRingOfIntegersEquiv.symm.toMulEquiv).toMonoidHom

/-- Coercing `O.unitsToRingOfIntegers ε` to `K` agrees with the coercion of `ε`. -/
@[simp]
lemma coe_unitsToRingOfIntegers (O : NumberFieldOrder K) (ε : O.toSubalgebraˣ) :
    ((O.unitsToRingOfIntegers ε : 𝓞 K) : K) = (ε : O.toSubalgebra) := by
  simp [unitsToRingOfIntegers]

/-- The range of `O.unitsToRingOfIntegers` equals the range of the canonical unit map from
`O.toRingOfIntegersˣ` to `(𝓞 K)ˣ`. -/
lemma range_unitsToRingOfIntegers (O : NumberFieldOrder K) :
    O.unitsToRingOfIntegers.range =
      (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range := by
  ext u
  simp only [unitsToRingOfIntegers, MonoidHom.mem_range, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom]
  refine ⟨fun ⟨ε, hε⟩ ↦ ⟨_, hε⟩, fun ⟨w, hw⟩ ↦ ?_⟩
  refine ⟨Units.mapEquiv O.toRingOfIntegersEquiv.toMulEquiv w, ?_⟩
  rwa [show Units.mapEquiv O.toRingOfIntegersEquiv.symm.toMulEquiv
      (Units.mapEquiv O.toRingOfIntegersEquiv.toMulEquiv w) = w from
    Units.ext (O.toRingOfIntegersEquiv.symm_apply_apply _)]

/-- `O.HasNegOneNormUnit` holds iff `(𝓞 K)ˣ` has a norm-`-1` unit in the unit subgroup of `O`. -/
theorem hasNegOneNormUnit_iff_mem_range_unitsMap (O : NumberFieldOrder K) :
    O.HasNegOneNormUnit ↔
      ∃ u ∈ (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range,
        Algebra.norm ℤ (u : 𝓞 K) = -1 := by
  rw [← O.range_unitsToRingOfIntegers, hasNegOneNormUnit_iff]
  constructor
  · rintro ⟨ε, hε⟩
    refine ⟨O.unitsToRingOfIntegers ε, ⟨ε, rfl⟩, ?_⟩
    have hq : (Algebra.norm ℤ (O.unitsToRingOfIntegers ε : 𝓞 K) : ℚ) = -1 := by
      rw [Algebra.coe_norm_int, coe_unitsToRingOfIntegers, hε]
    exact_mod_cast hq
  · rintro ⟨u, ⟨ε, rfl⟩, hu⟩
    exact ⟨ε, by rw [← coe_unitsToRingOfIntegers, ← Algebra.coe_norm_int, hu]; norm_num⟩

/-- Invariance of `HasNegOneNormUnit` under a field isomorphism carrying `O` onto `O'`. -/
theorem HasNegOneNormUnit.map_algEquiv {L : Type*} [Field L] [NumberField L]
    {O : NumberFieldOrder K} {O' : NumberFieldOrder L} (e : K ≃ₐ[ℚ] L)
    (hO : O.toSubalgebra.map (e.toAlgHom.restrictScalars ℤ) = O'.toSubalgebra)
    (h : O.HasNegOneNormUnit) : O'.HasNegOneNormUnit := by
  obtain ⟨ε, hε⟩ := h
  let φ : O.toSubalgebra ≃ₐ[ℤ] O'.toSubalgebra :=
    (O.toSubalgebra.equivMapOfInjective (e.toAlgHom.restrictScalars ℤ) e.injective).trans
      (Subalgebra.equivOfEq _ _ hO)
  exact ⟨Units.map φ.toMonoidHom ε,
    (Algebra.norm_eq_of_algEquiv e ((ε : O.toSubalgebra) : K)).trans hε⟩

/-- Equivalence form of `HasNegOneNormUnit.map_algEquiv`. -/
theorem hasNegOneNormUnit_congr {L : Type*} [Field L] [NumberField L]
    {O : NumberFieldOrder K} {O' : NumberFieldOrder L} (e : K ≃ₐ[ℚ] L)
    (hO : O.toSubalgebra.map (e.toAlgHom.restrictScalars ℤ) = O'.toSubalgebra) :
    O.HasNegOneNormUnit ↔ O'.HasNegOneNormUnit := by
  refine ⟨HasNegOneNormUnit.map_algEquiv e hO, HasNegOneNormUnit.map_algEquiv e.symm ?_⟩
  rw [← hO]; ext x
  simp only [Subalgebra.mem_map, AlgHom.restrictScalars_apply, AlgEquiv.toAlgHom_apply]
  refine ⟨?_, fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
  rintro ⟨y, ⟨z, hz, rfl⟩, hyx⟩
  rwa [← hyx, e.symm_apply_apply]

/-- No order in a totally complex number field has a unit of norm `-1`. -/
theorem not_hasNegOneNormUnit_of_isTotallyComplex [IsTotallyComplex K] (O : NumberFieldOrder K) :
    ¬ O.HasNegOneNormUnit := by
  rintro ⟨ε, hε⟩
  have hpos : 0 < Algebra.norm ℚ ((ε : O.toSubalgebra) : K) :=
    norm_pos_of_isTotallyPositive ((ε.isUnit.map (algebraMap O.toSubalgebra K)).ne_zero)
      (isTotallyPositive_iff.mpr fun w hw ↦ absurd hw (not_isReal_of_isTotallyComplex w))
  linarith

/-- For any order `O` in a totally complex number field, `O.narrowToPic` is bijective. -/
theorem narrowToPic_bijective_of_isTotallyComplex [IsTotallyComplex K] (O : NumberFieldOrder K) :
    Function.Bijective O.narrowToPic := by
  refine ⟨(MonoidHom.ker_eq_bot_iff O.narrowToPic).mp ?_, O.narrowToPic_surjective⟩
  rw [O.narrowToPic_ker, Subgroup.eq_bot_iff_forall]
  rintro _ ⟨x, rfl⟩
  exact NarrowPic.mkPrincipal_eq_one_of_isTotallyPositive O
    (isTotallyPositive_iff.mpr fun w hw ↦ absurd hw (not_isReal_of_isTotallyComplex w))

/-- Overorder monotonicity: if `O ⊆ O'` and `O` has a unit of norm `-1`, then `O'` does too. -/
theorem HasNegOneNormUnit.mono {O O' : NumberFieldOrder K}
    (hle : O.toSubalgebra ≤ O'.toSubalgebra) (h : O.HasNegOneNormUnit) :
    O'.HasNegOneNormUnit :=
  let ⟨ε, hε⟩ := h; ⟨Units.map (Subalgebra.inclusion hle).toMonoidHom ε, hε⟩

/-- If `O` has a unit of norm `-1`, then `maximalNumberFieldOrder K` has a unit of norm `-1`. -/
theorem HasNegOneNormUnit.maximal_of_order {O : NumberFieldOrder K} (h : O.HasNegOneNormUnit) :
    (maximalNumberFieldOrder K).HasNegOneNormUnit :=
  h.mono (O.le_ringOfIntegers.trans_eq (maximalNumberFieldOrder_toSubalgebra K).symm)

/-- Relative unit-index parity: if `O'` contains a unit of norm `-1` while `O` does not, then
`2` divides `[O'ˣ : (O ∩ O')ˣ]` (in particular `2 ∣ [O'ˣ : Oˣ]` whenever `O ⊆ O'`). -/
theorem two_dvd_relIndex_units_of_hasNegOneNormUnit {O O' : NumberFieldOrder K}
    (hO' : O'.HasNegOneNormUnit) (hO : ¬ O.HasNegOneNormUnit) :
    2 ∣ (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range.relIndex
      (Units.map (O'.toRingOfIntegers.val : O'.toRingOfIntegers →* 𝓞 K)).range := by
  set U := (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range
  set U' := (Units.map (O'.toRingOfIntegers.val : O'.toRingOfIntegers →* 𝓞 K)).range
  set N1 := (TauCeti.Algebra.normUnits ℤ : (𝓞 K)ˣ →* ℤˣ).ker
  have hUN1 : U ≤ N1 := fun u hu ↦ by
    rw [MonoidHom.mem_ker, Units.ext_iff, TauCeti.Algebra.coe_normUnits, Units.val_one]
    exact (Int.isUnit_iff.mp (u.isUnit.map (Algebra.norm ℤ : 𝓞 K →* ℤ))).resolve_right fun h1 ↦
      hO ((O.hasNegOneNormUnit_iff_mem_range_unitsMap).mpr ⟨u, hu, h1⟩)
  have hrel : N1.relIndex U' = 2 := by
    rw [Subgroup.relIndex_eq_two_iff_exists_notMem_and]
    obtain ⟨u₀, hu₀, hnorm₀⟩ := (O'.hasNegOneNormUnit_iff_mem_range_unitsMap).mp hO'
    refine ⟨u₀, hu₀, ?_, fun b _ ↦ ?_⟩
    · rw [MonoidHom.mem_ker, Units.ext_iff, TauCeti.Algebra.coe_normUnits, Units.val_one, hnorm₀]
      decide
    · rcases Int.isUnit_iff.mp (b.isUnit.map (Algebra.norm ℤ : 𝓞 K →* ℤ)) with hb | hb
      · right; rw [MonoidHom.mem_ker, Units.ext_iff, TauCeti.Algebra.coe_normUnits, Units.val_one]
        exact hb
      · left; rw [MonoidHom.mem_ker, Units.ext_iff, TauCeti.Algebra.coe_normUnits, Units.val_one,
          Units.val_mul, map_mul, hb, hnorm₀]; rfl
  exact hrel ▸ Subgroup.relIndex_dvd_of_le_left U' hUN1

/-- If `𝓞 K` has a unit of norm `-1` while `O` does not, then `2 ∣ [(𝓞 K)ˣ : Oˣ]`. -/
theorem two_dvd_index_units_of_maximal_hasNegOneNormUnit {O : NumberFieldOrder K}
    (hmax : (maximalNumberFieldOrder K).HasNegOneNormUnit) (hO : ¬ O.HasNegOneNormUnit) :
    2 ∣ (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range.index := by
  have hdvd := two_dvd_relIndex_units_of_hasNegOneNormUnit hmax hO
  have htop : (Units.map ((maximalNumberFieldOrder K).toRingOfIntegers.val :
      (maximalNumberFieldOrder K).toRingOfIntegers →* 𝓞 K)).range = ⊤ := by
    rw [← intAddMulOrder_one, ← Subgroup.index_eq_one]
    exact index_range_unitsMap_intAddMulOrder_one K
  rwa [htop, Subgroup.relIndex_top_right] at hdvd

/-- Whenever `O ⊆ O'` and `[O'ˣ : Oˣ]` is odd, `O.HasNegOneNormUnit ↔ O'.HasNegOneNormUnit`. -/
theorem hasNegOneNormUnit_iff_of_odd_relIndex_units {O O' : NumberFieldOrder K}
    (hle : O.toSubalgebra ≤ O'.toSubalgebra)
    (hodd : Odd ((Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range.relIndex
      (Units.map (O'.toRingOfIntegers.val : O'.toRingOfIntegers →* 𝓞 K)).range)) :
    O.HasNegOneNormUnit ↔ O'.HasNegOneNormUnit :=
  ⟨fun h ↦ h.mono hle, fun hO' ↦ Classical.byContradiction fun hO ↦
    Nat.not_even_iff_odd.mpr hodd
      (even_iff_two_dvd.mpr (two_dvd_relIndex_units_of_hasNegOneNormUnit hO' hO))⟩

end GeneralOrder

section QuadraticDichotomy

variable {K : Type*} [Field K] [NumberField K]

/-- An imaginary quadratic field (`discr K < 0`) has no real infinite places. -/
theorem nrRealPlaces_eq_zero_of_discr_lt_zero (hK : Module.finrank ℚ K = 2)
    (hneg : NumberField.discr K < 0) : InfinitePlace.nrRealPlaces K = 0 := by
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero hneg hK
  exact IsTotallyComplex.nrRealPlaces_eq_zero K

/-- No order in an imaginary quadratic field (`discr K < 0`) has a unit of norm `-1`. -/
theorem not_hasNegOneNormUnit_of_discr_lt_zero (hK : Module.finrank ℚ K = 2)
    (hneg : NumberField.discr K < 0) (O : NumberFieldOrder K) : ¬ O.HasNegOneNormUnit := by
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero hneg hK
  exact O.not_hasNegOneNormUnit_of_isTotallyComplex

/-- In an imaginary quadratic field (`discr K < 0`), `O.narrowToPic` is bijective. -/
theorem narrowToPic_bijective_of_discr_lt_zero (hK : Module.finrank ℚ K = 2)
    (hneg : NumberField.discr K < 0) (O : NumberFieldOrder K) :
    Function.Bijective O.narrowToPic := by
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero hneg hK
  exact O.narrowToPic_bijective_of_isTotallyComplex

/-- Bundled isomorphism `NarrowPic O ≃* Pic O` for any order in an imaginary quadratic field. -/
noncomputable def narrowToPicMulEquivOfDiscrNeg (hK : Module.finrank ℚ K = 2)
    (hneg : NumberField.discr K < 0) (O : NumberFieldOrder K) : NarrowPic O ≃* Pic O :=
  MulEquiv.ofBijective O.narrowToPic (narrowToPic_bijective_of_discr_lt_zero hK hneg O)

/-- Applying `narrowToPicMulEquivOfDiscrNeg` coincides with `O.narrowToPic`. -/
@[simp]
theorem narrowToPicMulEquivOfDiscrNeg_apply (hK : Module.finrank ℚ K = 2)
    (hneg : NumberField.discr K < 0) (O : NumberFieldOrder K) (c : NarrowPic O) :
    narrowToPicMulEquivOfDiscrNeg hK hneg O c = O.narrowToPic c := rfl

/-- Applying `O.narrowToPic` after the inverse of `narrowToPicMulEquivOfDiscrNeg` is the identity.
-/
@[simp]
theorem narrowToPic_narrowToPicMulEquivOfDiscrNeg_symm (hK : Module.finrank ℚ K = 2)
    (hneg : NumberField.discr K < 0) (O : NumberFieldOrder K) (c : Pic O) :
    O.narrowToPic ((narrowToPicMulEquivOfDiscrNeg hK hneg O).symm c) = c :=
  (narrowToPicMulEquivOfDiscrNeg hK hneg O).apply_symm_apply c

/-- In an imaginary quadratic field (`discr K < 0`), `Nat.card (NarrowPic O) = Nat.card (Pic O)`. -/
theorem card_narrowPic_eq_card_pic_of_discr_lt_zero (hK : Module.finrank ℚ K = 2)
    (hneg : NumberField.discr K < 0) (O : NumberFieldOrder K) :
    Nat.card (NarrowPic O) = Nat.card (Pic O) :=
  Nat.card_congr (narrowToPicMulEquivOfDiscrNeg hK hneg O).toEquiv

/-- For any order `O` in a quadratic number field `K`, `Nat.card (ker O.narrowToPic) ≤ 2`. -/
theorem card_ker_narrowToPic_le_two (hK : Module.finrank ℚ K = 2) (O : NumberFieldOrder K) :
    Nat.card (MonoidHom.ker O.narrowToPic) ≤ 2 := by
  obtain ⟨θ, d, hmin, hgen, -⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  let uθ : Kˣ := Units.mk0 (θ : K) (coe_gen_ne_zero hmin)
  set c := NarrowPic.mkPrincipal O uθ with hc
  have hle : MonoidHom.ker O.narrowToPic ≤ Subgroup.zpowers c := by
    rw [O.narrowToPic_ker]
    rintro _ ⟨x, rfl⟩
    have hnx := (Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ K)).mpr x.ne_zero
    rcases hnx.lt_or_gt with hlt | hgt
    · have hθn : Algebra.norm ℚ (uθ : K) = -(d : ℚ) := by
        simp [uθ, NumberField.norm_gen_eq_neg_radicand hmin hgen]
      have hdpos : 0 < d := by
        by_contra hnp
        rcases lt_or_eq_of_le (not_lt.mp hnp) with hdneg | rfl
        · linarith [NumberField.norm_pos_of_radicand_neg hmin hgen hdneg x.ne_zero]
        · exact not_isSquare_radicand hmin ⟨0, by norm_num⟩
      have hprod : 0 < Algebra.norm ℚ ((uθ * x : Kˣ) : K) := by
        rw [Units.val_mul, map_mul, hθn]; have hdq : (0 : ℚ) < d := by exact_mod_cast hdpos
        nlinarith
      have hm1 := NarrowPic.mkPrincipal_eq_one_of_norm_pos O hK hprod
      rw [map_mul] at hm1
      have hsq := NarrowPic.mkPrincipal_sq O uθ; rw [pow_two] at hsq
      have heq : NarrowPic.mkPrincipal O x = c := by
        calc NarrowPic.mkPrincipal O x
            = c * (c * NarrowPic.mkPrincipal O x) := by rw [← mul_assoc, hc, hsq, one_mul]
          _ = c := by rw [hc, hm1, mul_one]
      exact heq ▸ Subgroup.mem_zpowers c
    · rw [NarrowPic.mkPrincipal_eq_one_of_norm_pos O hK hgt]; exact one_mem _
  refine (Nat.card_le_card_of_injective (Subgroup.inclusion hle)
    (Subgroup.inclusion_injective hle)).trans ?_
  rw [Nat.card_zpowers]
  exact Nat.le_of_dvd two_pos (orderOf_dvd_of_pow_eq_one (NarrowPic.mkPrincipal_sq O uθ))

/-- In a real quadratic field (`0 < discr K`), `ker O.narrowToPic = ⊥ ↔ O.HasNegOneNormUnit`. -/
theorem ker_narrowToPic_eq_bot_iff_hasNegOneNormUnit (hK : Module.finrank ℚ K = 2)
    (hpos : 0 < NumberField.discr K) (O : NumberFieldOrder K) :
    MonoidHom.ker O.narrowToPic = ⊥ ↔ O.HasNegOneNormUnit := by
  obtain ⟨θ, d, hmin, hgen, hsf⟩ := exists_minpoly_eq_X_sq_sub_C_and_adjoin_eq_top hK
  have hd : 0 < d := by
    have hdisc := TauCeti.Multiquadratic.discr_eq_fundamentalDiscriminant hmin hgen hsf
    rw [TauCeti.Multiquadratic.fundamentalDiscriminant_def] at hdisc
    split_ifs at hdisc <;> omega
  constructor
  · intro hker
    by_contra hno
    have hunit : ∀ u : O.toSubalgebraˣ, 0 < Algebra.norm ℚ ((u : O.toSubalgebra) : K) :=
      fun u ↦ by
        rcases O.norm_rat_unit_eq_one_or_neg_one u with h1 | h1
        · rw [h1]; norm_num
        · exact absurd ⟨u, h1⟩ hno
    let uθ : Kˣ := Units.mk0 (θ : K) (coe_gen_ne_zero hmin)
    have hθneg : Algebra.norm ℚ (uθ : K) < 0 := by
      rw [Units.val_mk0, NumberField.norm_gen_eq_neg_radicand hmin hgen]
      exact_mod_cast neg_neg_of_pos hd
    have hmem : NarrowPic.mkPrincipal O uθ ∈ MonoidHom.ker O.narrowToPic :=
      O.narrowToPic_mkPrincipal uθ
    rw [hker, Subgroup.mem_bot] at hmem
    exact NarrowPic.mkPrincipal_ne_one_of_norm_neg O hunit hθneg hmem
  · rintro ⟨ε, hε⟩
    rw [O.narrowToPic_ker, Subgroup.eq_bot_iff_forall]
    rintro _ ⟨x, rfl⟩
    rw [NarrowPic.mkPrincipal_eq_one_iff]
    rcases ((Algebra.norm_ne_zero_iff_of_basis (Module.finBasis ℚ K)).mpr x.ne_zero).lt_or_gt with
      hlt | hgt
    · have hεx : 0 < Algebra.norm ℚ (ε • (x : K)) := by
        rw [show ε • (x : K) = ((ε : O.toSubalgebra) : K) * (x : K) by
          rw [Units.smul_def, Algebra.smul_def, Subalgebra.algebraMap_apply], map_mul, hε]
        linarith
      rcases isTotallyPositive_or_isTotallyPositive_neg_of_norm_pos hmin hgen hεx with h | h
      · exact ⟨ε, h⟩
      · exact ⟨-ε, by simpa [Units.smul_def, Algebra.smul_def] using h⟩
    · rcases isTotallyPositive_or_isTotallyPositive_neg_of_norm_pos hmin hgen hgt with h | h
      · exact ⟨1, by simpa using h⟩
      · exact ⟨-1, by simpa [Units.smul_def, Algebra.smul_def] using h⟩

/-- In a real quadratic field (`0 < discr K`), `O.narrowToPic` is injective iff
`O.HasNegOneNormUnit`. -/
theorem narrowToPic_injective_iff_hasNegOneNormUnit (hK : Module.finrank ℚ K = 2)
    (hpos : 0 < NumberField.discr K) (O : NumberFieldOrder K) :
    Function.Injective O.narrowToPic ↔ O.HasNegOneNormUnit := by
  rw [← MonoidHom.ker_eq_bot_iff, ker_narrowToPic_eq_bot_iff_hasNegOneNormUnit hK hpos]

/-- In a real quadratic field (`0 < discr K`), `O.narrowToPic` is bijective iff
`O.HasNegOneNormUnit`. -/
theorem narrowToPic_bijective_iff_hasNegOneNormUnit (hK : Module.finrank ℚ K = 2)
    (hpos : 0 < NumberField.discr K) (O : NumberFieldOrder K) :
    Function.Bijective O.narrowToPic ↔ O.HasNegOneNormUnit := by
  rw [Function.Bijective, and_iff_left O.narrowToPic_surjective,
    narrowToPic_injective_iff_hasNegOneNormUnit hK hpos]

/-- Bundled isomorphism `NarrowPic O ≃* Pic O` when `O.HasNegOneNormUnit` in a quadratic field. -/
noncomputable def narrowToPicMulEquivOfHasNegOneNormUnit (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (h : O.HasNegOneNormUnit) : NarrowPic O ≃* Pic O :=
  MulEquiv.ofBijective O.narrowToPic <|
    (lt_trichotomy (NumberField.discr K) 0).elim
      (fun hneg ↦ narrowToPic_bijective_of_discr_lt_zero hK hneg O) fun h0 ↦
        h0.elim (fun h0 ↦ absurd h0 (NumberField.discr_ne_zero K)) fun hpos ↦
          (narrowToPic_bijective_iff_hasNegOneNormUnit hK hpos O).mpr h

/-- Applying `narrowToPicMulEquivOfHasNegOneNormUnit` coincides with `O.narrowToPic`. -/
@[simp]
theorem narrowToPicMulEquivOfHasNegOneNormUnit_apply (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (h : O.HasNegOneNormUnit) (c : NarrowPic O) :
    narrowToPicMulEquivOfHasNegOneNormUnit hK O h c = O.narrowToPic c := rfl

/-- Applying `O.narrowToPic` after the inverse of `narrowToPicMulEquivOfHasNegOneNormUnit` is the
identity. -/
@[simp]
theorem narrowToPic_narrowToPicMulEquivOfHasNegOneNormUnit_symm (hK : Module.finrank ℚ K = 2)
    (O : NumberFieldOrder K) (h : O.HasNegOneNormUnit) (c : Pic O) :
    O.narrowToPic ((narrowToPicMulEquivOfHasNegOneNormUnit hK O h).symm c) = c :=
  (narrowToPicMulEquivOfHasNegOneNormUnit hK O h).apply_symm_apply c

/-- In a real quadratic field (`0 < discr K`) without a norm-`-1` unit in `O`,
`Nat.card (MonoidHom.ker O.narrowToPic) = 2`. -/
theorem card_ker_narrowToPic_eq_two_of_no_negOneNormUnit (hK : Module.finrank ℚ K = 2)
    (hpos : 0 < NumberField.discr K) (O : NumberFieldOrder K) (h : ¬ O.HasNegOneNormUnit) :
    Nat.card (MonoidHom.ker O.narrowToPic) = 2 :=
  le_antisymm (card_ker_narrowToPic_le_two hK O)
    ((Subgroup.one_lt_card_iff_ne_bot _).mpr
      (mt (ker_narrowToPic_eq_bot_iff_hasNegOneNormUnit hK hpos O).mp h))

/-- In a real quadratic field (`0 < discr K`), `Nat.card (MonoidHom.ker O.narrowToPic)` equals `1`
if `O.HasNegOneNormUnit` and `2` otherwise. -/
theorem card_ker_narrowToPic_of_discr_pos [DecidablePred (HasNegOneNormUnit (K := K))]
    (hK : Module.finrank ℚ K = 2) (hpos : 0 < NumberField.discr K) (O : NumberFieldOrder K) :
    Nat.card (MonoidHom.ker O.narrowToPic) = if O.HasNegOneNormUnit then 1 else 2 := by
  split_ifs with h
  · rw [(ker_narrowToPic_eq_bot_iff_hasNegOneNormUnit hK hpos O).mpr h, Subgroup.card_bot]
  · exact card_ker_narrowToPic_eq_two_of_no_negOneNormUnit hK hpos O h

/-- In a real quadratic field (`0 < discr K`), `Nat.card (NarrowPic O) = Nat.card (Pic O)` iff
`O.HasNegOneNormUnit`. -/
theorem card_narrowPic_eq_card_pic_iff_hasNegOneNormUnit (hK : Module.finrank ℚ K = 2)
    (hpos : 0 < NumberField.discr K) (O : NumberFieldOrder K) :
    Nat.card (NarrowPic O) = Nat.card (Pic O) ↔ O.HasNegOneNormUnit := by
  rw [O.card_narrowPic, Subgroup.index_eq_card,
    Nat.card_congr O.narrowSignQuotientEquivKerNarrowToPic.toEquiv]
  have hpic : 0 < Nat.card (Pic O) := Nat.card_pos
  by_cases h : O.HasNegOneNormUnit
  · rw [(ker_narrowToPic_eq_bot_iff_hasNegOneNormUnit hK hpos O).mpr h, Subgroup.card_bot, mul_one]
    exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · rw [card_ker_narrowToPic_eq_two_of_no_negOneNormUnit hK hpos O h]
    exact ⟨fun heq ↦ by omega, fun hh ↦ absurd hh h⟩

/-- In a real quadratic field (`0 < discr K`) without a norm-`-1` unit in `O`,
`Nat.card (NarrowPic O) = 2 * Nat.card (Pic O)`. -/
theorem card_narrowPic_eq_two_mul_card_pic (hK : Module.finrank ℚ K = 2)
    (hpos : 0 < NumberField.discr K) (O : NumberFieldOrder K) (h : ¬ O.HasNegOneNormUnit) :
    Nat.card (NarrowPic O) = 2 * Nat.card (Pic O) := by
  rw [O.card_narrowPic, Subgroup.index_eq_card,
    Nat.card_congr O.narrowSignQuotientEquivKerNarrowToPic.toEquiv,
    card_ker_narrowToPic_eq_two_of_no_negOneNormUnit hK hpos O h, mul_comm]

/-- For `g ∣ f` (`f, g ≥ 1`) in a quadratic field `K`,
`(intAddMulOrder K f).HasNegOneNormUnit → (intAddMulOrder K g).HasNegOneNormUnit`. -/
theorem HasNegOneNormUnit.intAddMulOrder_of_dvd (hK : Module.finrank ℚ K = 2) {f g : ℕ}
    [NeZero f] [NeZero g] (hdvd : g ∣ f) (h : (intAddMulOrder K f).HasNegOneNormUnit) :
    (intAddMulOrder K g).HasNegOneNormUnit :=
  h.mono ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr hdvd)

/-- If `O_g` has a unit of norm `-1` while `O_f` does not, then `2 ∣ [O_gˣ : (O_f ∩ O_g)ˣ]`. -/
theorem two_dvd_relIndex_units_intAddMulOrder_of_dvd {f g : ℕ} [NeZero f] [NeZero g]
    (hg : (intAddMulOrder K g).HasNegOneNormUnit)
    (hf : ¬ (intAddMulOrder K f).HasNegOneNormUnit) :
    2 ∣ (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
          (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.relIndex
        (Units.map ((intAddMulOrder K g).toRingOfIntegers.val :
          (intAddMulOrder K g).toRingOfIntegers →* 𝓞 K)).range :=
  two_dvd_relIndex_units_of_hasNegOneNormUnit hg hf

/-- For `g ∣ f` in a quadratic field `K`, if `[O_gˣ : O_fˣ]` is odd, then `O_f` has a unit of norm
`-1` iff `O_g` does. -/
theorem hasNegOneNormUnit_intAddMulOrder_iff_of_odd (hK : Module.finrank ℚ K = 2) {f g : ℕ}
    [NeZero f] [NeZero g] (hdvd : g ∣ f)
    (hodd : Odd ((Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
          (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.relIndex
        (Units.map ((intAddMulOrder K g).toRingOfIntegers.val :
          (intAddMulOrder K g).toRingOfIntegers →* 𝓞 K)).range)) :
    (intAddMulOrder K f).HasNegOneNormUnit ↔ (intAddMulOrder K g).HasNegOneNormUnit :=
  hasNegOneNormUnit_iff_of_odd_relIndex_units
    ((intAddMulOrder_le_intAddMulOrder_iff (by omega)).mpr hdvd) hodd

end QuadraticDichotomy

end TauCeti.GlobalNumberFields.NumberFieldOrder

namespace TauCeti.QuadraticOrder

/-- `Fact (¬ IsSquare (5 : ℤ))` instance. -/
scoped instance instFactNotIsSquareFive : Fact (¬ IsSquare (5 : ℤ)) :=
  ⟨(Int.prime_iff_natAbs_prime.mpr (by decide)).not_isSquare⟩

/-- `Fact (¬ IsSquare (45 : ℤ))` instance. -/
scoped instance instFactNotIsSquareFortyFive : Fact (¬ IsSquare (45 : ℤ)) :=
  ⟨fun ⟨k, hk⟩ ↦ (by decide : ∀ a : ZMod 7, a * a ≠ 45) (k : ZMod 7)
    (by exact_mod_cast congrArg (Int.cast : ℤ → ZMod 7) hk.symm)⟩

/-- Positive witness: `ℤ[(1 + √5) / 2]` (`D = 5`) contains the norm-`-1` unit `(1 + √5) / 2`. -/
theorem hasNegOneNormUnit_numberFieldOrder_five :
    (numberFieldOrder 5 (Or.inr rfl)).HasNegOneNormUnit := by
  rw [GlobalNumberFields.NumberFieldOrder.hasNegOneNormUnit_iff_norm_int]
  let ε := negPellFourEquivNegOneNormUnits 5 (Or.inr rfl) ⟨(1, 1), by decide⟩
  let e := Subalgebra.equivOfEq _ _ (numberFieldOrder_toSubalgebra 5 (Or.inr rfl)).symm
  exact ⟨Units.map e.toMonoidHom ε.val,
      (_root_.Algebra.norm_eq_of_algEquiv e ε.val).trans ε.property⟩

/-- Negative witness: `ℤ + 3 ℤ[(1 + √5) / 2]` (`D = 45`) contains no unit of norm `-1`. -/
theorem not_hasNegOneNormUnit_numberFieldOrder_fortyFive :
    ¬ (numberFieldOrder 45 (Or.inr rfl)).HasNegOneNormUnit := by
  rw [GlobalNumberFields.NumberFieldOrder.hasNegOneNormUnit_iff_norm_int]
  rintro ⟨ε, hε⟩
  let e := Subalgebra.equivOfEq _ _ (numberFieldOrder_toSubalgebra 45 (Or.inr rfl))
  have hε' : _root_.Algebra.norm ℤ (Units.map e.toMonoidHom ε : toSubalgebra 45 (Or.inr rfl)) =
      -1 := (_root_.Algebra.norm_eq_of_algEquiv e ε).trans hε
  let p := (negPellFourEquivNegOneNormUnits 45 (Or.inr rfl)).symm ⟨Units.map e.toMonoidHom ε, hε'⟩
  have hz3 : ∀ a b : ZMod 3, a ^ 2 - 45 * b ^ 2 ≠ -4 := by decide
  exact hz3 (p.val.1 : ZMod 3) (p.val.2 : ZMod 3)
    (by exact_mod_cast congrArg (Int.cast : ℤ →
        ZMod 3) (Pell.isNegSignedPellFourSol_iff.mp p.property))

end TauCeti.QuadraticOrder

namespace TauCeti.GlobalNumberFields.NumberFieldOrder

open scoped TauCeti.QuadraticOrder in
/-- Same-field separation witness: inside `ℚ(√5)`, the maximal order `O₁ = ℤ[(1 + √5) / 2]` has a
unit of norm `-1` while its conductor-`3` suborder `O₃ = ℤ + 3 ℤ[(1 + √5) / 2]` (`D = 45`) has no
unit of norm `-1`. -/
theorem exists_hasNegOneNormUnit_and_not_same_field :
    ∃ (K : Type) (_ : Field K) (_ : NumberField K) (O₁ O₃ : NumberFieldOrder K),
      Module.finrank ℚ K = 2 ∧ O₃.toSubalgebra ≤ O₁.toSubalgebra ∧
        O₁.HasNegOneNormUnit ∧ ¬ O₃.HasNegOneNormUnit := by
  have hK : Module.finrank ℚ (QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0) = 2 :=
    QuadraticAlgebra.finrank_eq_two _ _
  let O₁ : NumberFieldOrder (QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0) :=
    TauCeti.QuadraticOrder.numberFieldOrder 5 (Or.inr rfl)
  let δ : QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0 := ⟨0, 3⟩
  have hδ : δ ^ 2 = ((45 : ℤ) : QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0) := by
    rw [sq]; ext <;> norm_num [δ]
  let O₃ : NumberFieldOrder (QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0) :=
    TauCeti.QuadraticOrder.numberFieldOrderOfSqrt 45 (Or.inr rfl) δ hδ hK
  refine ⟨QuadraticAlgebra ℚ ((5 : ℤ) : ℚ) 0, inferInstance, inferInstance, O₁, O₃,
    hK, ?_, TauCeti.QuadraticOrder.hasNegOneNormUnit_numberFieldOrder_five, ?_⟩
  · have hsf5 : Squarefree (5 : ℤ) := (Int.prime_iff_natAbs_prime.mpr (by decide)).squarefree
    rw [eq_maximal_of_squarefree_discr O₁
        (by rw [TauCeti.QuadraticOrder.numberFieldOrder_discr]; exact hsf5),
      maximalNumberFieldOrder_toSubalgebra]
    exact O₃.le_ringOfIntegers
  · have hmap : (TauCeti.QuadraticOrder.numberFieldOrder 45 (Or.inr rfl)).toSubalgebra.map
        ((TauCeti.QuadraticOrder.algEquivOfSqrt 45 δ hδ hK).toAlgHom.restrictScalars ℤ) =
        O₃.toSubalgebra := by
      rw [TauCeti.QuadraticOrder.numberFieldOrder_toSubalgebra,
        TauCeti.QuadraticOrder.numberFieldOrderOfSqrt_toSubalgebra]
    exact mt (hasNegOneNormUnit_congr
      (TauCeti.QuadraticOrder.algEquivOfSqrt 45 δ hδ hK) hmap).mpr
      TauCeti.QuadraticOrder.not_hasNegOneNormUnit_numberFieldOrder_fortyFive

/-! ### Finiteness and conductor-totient divisibility of the quadratic unit index -/

section UnitIndexFiniteness

variable {K : Type*} [Field K] [NumberField K]

/-- Unconditional `FiniteIndex` on `Oˣ ≤ (𝓞 K)ˣ` for every order `O` in any number field `K`. -/
instance finiteIndex_units (O : NumberFieldOrder K) :
    (Units.map (O.toRingOfIntegers.val : O.toRingOfIntegers →* 𝓞 K)).range.FiniteIndex :=
  ⟨O.index_range_unitsMap_ne_zero⟩

/-- `FiniteIndex` on `O_fˣ ≤ (𝓞 K)ˣ` for `O_f = ℤ + f 𝓞 K` (`f ≥ 1`). -/
theorem finiteIndex_units_intAddMulOrder (f : ℕ) [NeZero f] :
    (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
      (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.FiniteIndex :=
  inferInstance

private lemma card_pic_eq_card_classGroup_mul_ker (O : NumberFieldOrder K) :
    Nat.card (Pic O) = Nat.card (ClassGroup (𝓞 K)) * Nat.card O.picToClassGroup.ker := by
  rw [mul_comm, ← O.picToClassGroup.ker.card_mul_index, Subgroup.index_ker,
    MonoidHom.range_eq_top.mpr O.picToClassGroup_surjective, Subgroup.card_top]

/-- `h_K = Nat.card (ClassGroup (𝓞 K))` divides `Nat.card (Pic O)` for every order `O`. -/
theorem card_classGroup_dvd_card_pic (O : NumberFieldOrder K) :
    Nat.card (ClassGroup (𝓞 K)) ∣ Nat.card (Pic O) :=
  ⟨Nat.card O.picToClassGroup.ker, card_pic_eq_card_classGroup_mul_ker O⟩

/-- `Nat.card (ClassGroup (𝓞 K)) ∣ Nat.card (Pic (intAddMulOrder K f))` (`f ≥ 1`). -/
theorem card_classGroup_dvd_card_pic_intAddMulOrder (f : ℕ) [NeZero f] :
    Nat.card (ClassGroup (𝓞 K)) ∣ Nat.card (Pic (intAddMulOrder K f)) :=
  (intAddMulOrder K f).card_classGroup_dvd_card_pic

/-- For any quadratic number field `K` and `f ≥ 1`, `φ(f)` divides `#(𝓞 K ⧸ f 𝓞 K)ˣ`. -/
theorem totient_dvd_card_units_quotient_span_natCast (hK : Module.finrank ℚ K = 2) (f : ℕ)
    [NeZero f] : f.totient ∣ Nat.card (𝓞 K ⧸ Ideal.span {(f : 𝓞 K)})ˣ := by
  have hdvd : Nat.card (intAddMulOrder K f).orderResidueUnits ∣
      Nat.card (𝓞 K ⧸ (intAddMulOrder K f).conductor)ˣ := Subgroup.card_subgroup_dvd_card _
  rwa [(intAddMulOrder K f).card_orderResidueUnits,
    card_units_quotient_conductor_intAddMulOrder hK f, conductor_intAddMulOrder hK f] at hdvd

/-- Factorization `Nat.card O_f.picToClassGroup.ker * [(𝓞 K)ˣ : O_fˣ] = #(𝓞 K ⧸ f 𝓞 K)ˣ / φ(f)`. -/
theorem card_ker_picToClassGroup_mul_unitIndex_eq (hK : Module.finrank ℚ K = 2) (f : ℕ)
    [NeZero f] :
    Nat.card (intAddMulOrder K f).picToClassGroup.ker *
        (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
          (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index =
      Nat.card (𝓞 K ⧸ Ideal.span {(f : 𝓞 K)})ˣ / f.totient := by
  have hform := card_pic_intAddMulOrder_mul_index_mul_totient hK f
  have hpic := card_pic_eq_card_classGroup_mul_ker (intAddMulOrder K f)
  rw [hpic, mul_assoc, mul_assoc] at hform
  have hcancel := Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := ClassGroup (𝓞 K))) hform
  have htot_pos : 0 < f.totient := Nat.totient_pos.mpr (Nat.pos_of_neZero f)
  exact Nat.eq_div_of_mul_eq_right htot_pos.ne' (by linarith)

/-- For any quadratic number field `K` and `f ≥ 1`, `[(𝓞 K)ˣ : O_fˣ]` divides
`#(𝓞 K ⧸ f 𝓞 K)ˣ / φ(f)`. -/
theorem unitIndex_intAddMulOrder_dvd_quotient_div_totient (hK : Module.finrank ℚ K = 2) (f : ℕ)
    [NeZero f] :
    (Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index ∣
      Nat.card (𝓞 K ⧸ Ideal.span {(f : 𝓞 K)})ˣ / f.totient :=
  ⟨Nat.card (intAddMulOrder K f).picToClassGroup.ker,
    by rw [mul_comm, card_ker_picToClassGroup_mul_unitIndex_eq hK f]⟩

/-- For any quadratic number field `K` of discriminant `D_K` and `f ≥ 1`,
`([(𝓞 K)ˣ : O_fˣ] : ℤ)` divides `∏_{p ∣ f} p ^ (v_p(f) - 1) * (p - χ_{D_K}(p))`. -/
theorem unitIndex_intAddMulOrder_dvd_prod (hK : Module.finrank ℚ K = 2) (f : ℕ) [NeZero f] :
    ((Units.map ((intAddMulOrder K f).toRingOfIntegers.val :
        (intAddMulOrder K f).toRingOfIntegers →* 𝓞 K)).range.index : ℤ) ∣
      ∏ p ∈ f.primeFactors, (p : ℤ) ^ (f.factorization p - 1) *
        ((p : ℤ) - fundamentalDiscriminantChar (NumberField.discr K)
          (@QuadraticField.isFundamentalDiscr_discr K _ _ ⟨hK⟩) p) := by
  have hform := card_pic_intAddMulOrder_mul_index_eq hK f
  have hpic := card_pic_eq_card_classGroup_mul_ker (intAddMulOrder K f)
  rw [hpic, Nat.cast_mul, mul_assoc] at hform
  have hhK : (Nat.card (ClassGroup (𝓞 K)) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.card_pos (α := ClassGroup (𝓞 K))).ne'
  exact ⟨Nat.card (intAddMulOrder K f).picToClassGroup.ker,
    by rw [mul_comm, mul_left_cancel₀ hhK hform]⟩

end UnitIndexFiniteness

end TauCeti.GlobalNumberFields.NumberFieldOrder
